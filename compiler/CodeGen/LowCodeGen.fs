/// Code generator for Low IR
module Js.IR.LowCodeGen

// Machine first: the IR names (Width W8..W64, CmpOp Eq..Ge) shadow Machine's.
open Js.Asm
open Js.Asm.Machine
open Js.IR.Types
open Js.IR.CompileTarget
open Js.IR.LowIR
open Js.IR.JitConvention
open Js.IR.HeapCodegen
open Js.Asm.StructuredAsm
open Js.Asm.BackendInterface
open System.Runtime.InteropServices

// Re-export CallAddr from StructuredAsm for direct calls
// CallAddr is already available via open Js.Asm.StructuredAsm

// ============================================================================
// Libm function address resolution (for float intrinsics)
// ============================================================================

/// Lazily loaded libm handle
let private libmCandidates () =
    if Js.Asm.Target.isMacOS then [ "libm.dylib"; "/usr/lib/libSystem.B.dylib" ]
    else [ "libm.so.6"; "libm"; "libc.so.6" ]

let private libmHandle = lazy (
    let rec load names =
        match names with
        | [ last ] -> NativeLibrary.Load(last: string)
        | name :: rest ->
            match NativeLibrary.TryLoad(name: string) with
            | true, handle -> handle
            | _ -> load rest
        | [] -> invalidOp "no libm candidates"
    load (libmCandidates ())
)

/// Resolve a libm function address by name
let private getLibmAddr (name: string) : int64 =
    int64 (NativeLibrary.GetExport(libmHandle.Value, name))

/// Lazily resolved libm function addresses
let private libmSin   = lazy (getLibmAddr "sin")
let private libmCos   = lazy (getLibmAddr "cos")
let private libmTan   = lazy (getLibmAddr "tan")
let private libmLog   = lazy (getLibmAddr "log")
let private libmLog2  = lazy (getLibmAddr "log2")
let private libmLog10 = lazy (getLibmAddr "log10")
let private libmExp   = lazy (getLibmAddr "exp")
let private libmCbrt  = lazy (getLibmAddr "cbrt")
let private libmPow   = lazy (getLibmAddr "pow")
let private libmAtan2 = lazy (getLibmAddr "atan2")
let private libmHypot = lazy (getLibmAddr "hypot")
let private libmAsin  = lazy (getLibmAddr "asin")
let private libmAcos  = lazy (getLibmAddr "acos")
let private libmAtan  = lazy (getLibmAddr "atan")
let private libmSinh  = lazy (getLibmAddr "sinh")
let private libmCosh  = lazy (getLibmAddr "cosh")
let private libmTanh  = lazy (getLibmAddr "tanh")
let private libmLog1p = lazy (getLibmAddr "log1p")
let private libmExpm1 = lazy (getLibmAddr "expm1")
let private libmAsinh = lazy (getLibmAddr "asinh")
let private libmAcosh = lazy (getLibmAddr "acosh")
let private libmAtanh = lazy (getLibmAddr "atanh")

let private libmExportNames =
    [| "sin"; "cos"; "tan"; "log"; "log2"; "log10"; "exp"; "cbrt"; "pow"; "atan2"; "hypot";
       "asin"; "acos"; "atan"; "sinh"; "cosh"; "tanh"; "log1p"; "expm1"; "asinh"; "acosh"; "atanh" |]

let private libmSnapshotKey name = "libm:" + name

/// Process-local native call targets embedded by LowCodeGen.
/// Snapshot reload must patch these immediates because ASLR can give libm a
/// different address in the next process even when the JIT segment is fixed.
let snapshotExternalCallTargets () : (string * int64)[] =
    libmExportNames
    |> Array.choose (fun name ->
        try Some(libmSnapshotKey name, getLibmAddr name)
        with _ -> None)

let tryResolveSnapshotExternalCallTarget (key: string) : int64 option =
    let prefix = "libm:"
    if key.StartsWith(prefix, System.StringComparison.Ordinal) then
        let name = key.Substring(prefix.Length)
        try Some(getLibmAddr name)
        with _ -> None
    else
        None

/// A native call to a libm export through its import slot (load the slot, call
/// it): the code holds the slot's fixed address, never libm's process-local one.
/// Arguments in `Abi.farg i`, result in `Abi.fret ()`; clobbers R0 and every
/// native caller-saved register. The caller keeps SP aligned for the call.
let mutable private externalImportSlot : (string -> int64) option = None
let private libmCall (name: string) (funcAddr: System.Lazy<int64>) : S list =
    let key = libmSnapshotKey name
    let slot =
        match externalImportSlot with
        | Some resolve -> resolve key
        | None -> Js.Asm.Memory.ImportSlots.bind key funcAddr.Value
    [ Instr(Mc.movImm Reg.R0 slot)
      Instr(Mc.ld64 Reg.R0 Reg.R0 0)
      Instr(Mc.callReg Reg.R0) ]

/// Register allocation: VReg -> physical location
type Location =
    | InReg of Reg          // Physical GPR
    | InFReg of FReg        // Physical FP register (64-bit IEEE-754 Double)
    | Stack of int          // Stack offset from FP
    | RematConst of int64   // Rematerialized 64-bit constant (zero stack slot)
    | RematFrameAddr of int // Rematerialized [FP + offset] stack-alloc address (zero stack slot)

/// Per-parameter transfer location for internal direct-register-passing ABI.
type DirectArgLoc =
    | ArgGpr of Reg
    | ArgFpr of FReg
    | ArgStack of overflowIndex: int

/// Internal direct-call calling convention signature for a known function.
type DirectCallSig = {
    ArgLocs: DirectArgLoc[]
    OverflowCount: int
    ReturnsFloat: bool
}

type private GcStackMap = {
    RootHomes: (Location * int) array
    BaseOffset: int
    SlotCount: int
    BitmapWords: uint64 array
    RootSlotCount: int
    /// The function reads its caller-pushed JS argument area (`LetArgsBase`), so
    /// every root frame it pushes is preceded by an argument-area frame.
    ArgsArea: bool
}

/// A set of live registers of one function: a bitset over the function's dense
/// register indices (LiveIndex), split into chunks of LiveIndex.ChunkWords words
/// (about the square root of the function's word count). A null chunk is all clear.
/// A set that has been stored (a node's free registers, a label's live-in) is
/// shared and never written, nor are its chunks: a set derived from it copies the
/// chunk array and the chunks it changes and shares the others, so one change costs
/// O(sqrt n) words, not n bits, in a function with n registers.
type LiveRegSet = uint64 array array

/// Dense numbering of one function's registers: index d <-> register, in ascending
/// order of the register's number, so a set of indices iterates registers in the
/// order of their numbers. Built once per function (labelLiveInsForEdges); every
/// liveness set of that function is a LiveRegSet over these indices.
[<Sealed>]
type LiveIndex private (regs: VReg array, table: int array, tableBase: int,
                        dict: System.Collections.Generic.Dictionary<int, int>) =
    let words = (regs.Length + 63) >>> 6
    let shift =
        if words <= 1 then 0
        else int (System.Math.Round(System.Math.Log2(System.Math.Sqrt(float words))))
    let chunkWords = 1 <<< shift
    let chunks = (words + chunkWords - 1) >>> shift
    let empty: LiveRegSet = Array.zeroCreate chunks
    member _.Count = regs.Length
    member _.Words = words
    member _.ChunkShift = shift
    member _.ChunkWords = chunkWords
    member _.Chunks = chunks
    /// The all-clear set of this function (shared: never written).
    member _.Empty = empty
    member _.Item with get (d: int) = regs.[d]
    /// The dense index of a register number, -1 if no node of the function names it.
    member _.Dense(id: int) =
        if isNull dict then
            let k = id - tableBase
            if uint k < uint table.Length then table.[k] else -1
        else
            match dict.TryGetValue id with
            | true, d -> d
            | _ -> -1
    member _.Has(s: LiveRegSet, d: int) =
        if d < 0 then false
        else
            let w = d >>> 6
            let c = s.[w >>> shift]
            not (isNull c) && (c.[w &&& (chunkWords - 1)] >>> (d &&& 63)) &&& 1UL <> 0UL
    /// A new, all-clear set the caller owns (and may write until it stores it).
    member _.NewSet() : LiveRegSet = Array.zeroCreate chunks
    /// Set bit d of a set the caller owns.
    member _.SetBit(s: LiveRegSet, d: int) =
        let w = d >>> 6
        let ci = w >>> shift
        let mutable c = s.[ci]
        if isNull c then
            c <- Array.zeroCreate chunkWords
            s.[ci] <- c
        c.[w &&& (chunkWords - 1)] <- c.[w &&& (chunkWords - 1)] ||| (1UL <<< (d &&& 63))
    /// Clear bit d of a set the caller owns.
    member _.ClearBit(s: LiveRegSet, d: int) =
        let w = d >>> 6
        let c = s.[w >>> shift]
        if not (isNull c) then
            c.[w &&& (chunkWords - 1)] <- c.[w &&& (chunkWords - 1)] &&& ~~~(1UL <<< (d &&& 63))
    static member Create(registers: System.Collections.Generic.Dictionary<int, VReg>) =
        let regs = Array.zeroCreate<VReg> registers.Count
        let mutable i = 0
        for KeyValue(_, v) in registers do
            regs.[i] <- v
            i <- i + 1
        System.Array.Sort(regs, System.Comparison(fun (a: VReg) (b: VReg) -> compare a.Id b.Id))
        if regs.Length = 0 then LiveIndex(regs, [||], 0, null)
        else
            let lo = regs.[0].Id
            let span = int64 regs.[regs.Length - 1].Id - int64 lo + 1L
            if span <= 4L * int64 regs.Length + 1024L then
                let table = Array.create (int span) -1
                for d = 0 to regs.Length - 1 do table.[regs.[d].Id - lo] <- d
                LiveIndex(regs, table, lo, null)
            else
                let dict = System.Collections.Generic.Dictionary<int, int>(regs.Length)
                for d = 0 to regs.Length - 1 do dict.[regs.[d].Id] <- d
                LiveIndex(regs, [||], 0, dict)

module private LiveBits =
    let count (s: LiveRegSet) =
        let mutable n = 0
        for c in s do
            if not (isNull c) then
                for w in c do n <- n + System.Numerics.BitOperations.PopCount w
        n
    let isEmpty (s: LiveRegSet) =
        let mutable empty = true
        let mutable ci = 0
        while empty && ci < s.Length do
            let c = s.[ci]
            if not (isNull c) then
                for w in c do if w <> 0UL then empty <- false
            ci <- ci + 1
        empty
    /// Every index of `s` in ascending order.
    let inline iter ([<InlineIfLambda>] f: int -> unit) (s: LiveRegSet) =
        for ci = 0 to s.Length - 1 do
            let c = s.[ci]
            if not (isNull c) then
                let first = ci * c.Length
                for j = 0 to c.Length - 1 do
                    let mutable bits = c.[j]
                    while bits <> 0UL do
                        f (((first + j) <<< 6) + System.Numerics.BitOperations.TrailingZeroCount bits)
                        bits <- bits &&& (bits - 1UL)
    /// a ∪ b as a new set (sharing the chunks of a or b where one side is clear).
    let union (a: LiveRegSet) (b: LiveRegSet) : LiveRegSet =
        if obj.ReferenceEquals(a, b) then a
        else
            let r = Array.copy a
            for ci = 0 to r.Length - 1 do
                let bc = b.[ci]
                let ac = a.[ci]
                if not (isNull bc) && not (obj.ReferenceEquals(ac, bc)) then
                    if isNull ac then r.[ci] <- bc
                    else
                        let c = Array.zeroCreate<uint64> ac.Length
                        for j = 0 to c.Length - 1 do c.[j] <- ac.[j] ||| bc.[j]
                        r.[ci] <- c
            r
    /// a without the bits of b, as a new set.
    let difference (a: LiveRegSet) (b: LiveRegSet) : LiveRegSet =
        let r = Array.copy a
        for ci = 0 to r.Length - 1 do
            let ac = a.[ci]
            let bc = b.[ci]
            if not (isNull ac) && not (isNull bc) then
                let mutable overlap = false
                for j = 0 to ac.Length - 1 do
                    if ac.[j] &&& bc.[j] <> 0UL then overlap <- true
                if overlap then
                    let c = Array.zeroCreate<uint64> ac.Length
                    for j = 0 to c.Length - 1 do c.[j] <- ac.[j] &&& ~~~bc.[j]
                    r.[ci] <- c
        r

type private LabelLiveness = {
    LiveIns: Map<string, LiveRegSet>
    Registers: LiveIndex
}

let private atomDense (ix: LiveIndex) (atom: Atom) =
    match atom with
    | Vreg v -> ix.Dense v.Id
    | Lit _ -> -1

let private liveHasReg (ix: LiveIndex) (live: LiveRegSet) (v: VReg) =
    ix.Has(live, ix.Dense v.Id)

/// The registers of `live`, ascending by number.
let private typedLiveRegs (registers: LiveIndex) (live: LiveRegSet) : VReg array =
    let result = Array.zeroCreate<VReg> (LiveBits.count live)
    let mutable i = 0
    for ci = 0 to live.Length - 1 do
        let c = live.[ci]
        if not (isNull c) then
            let first = ci * c.Length
            for j = 0 to c.Length - 1 do
                let mutable bits = c.[j]
                while bits <> 0UL do
                    result.[i] <- registers.[((first + j) <<< 6) + System.Numerics.BitOperations.TrailingZeroCount bits]
                    i <- i + 1
                    bits <- bits &&& (bits - 1UL)
    result

let private typedLiveArray (registers: LiveIndex) (live: LiveRegSet) = typedLiveRegs registers live

/// The registers of (`live` without `removed`) ∪ `uses`, ascending by number.
let private liveArrayWith (registers: LiveIndex) (live: LiveRegSet) (removed: VReg) (uses: Atom list) =
    let removedIndex = registers.Dense removed.Id
    let indices = ResizeArray<int>()
    for ci = 0 to live.Length - 1 do
        let c = live.[ci]
        if not (isNull c) then
            let first = ci * c.Length
            for j = 0 to c.Length - 1 do
                let mutable bits = c.[j]
                while bits <> 0UL do
                    let d = ((first + j) <<< 6) + System.Numerics.BitOperations.TrailingZeroCount bits
                    if d <> removedIndex then indices.Add d
                    bits <- bits &&& (bits - 1UL)
    let present = indices.Count
    for a in uses do
        match a with
        | Vreg v ->
            let d = registers.Dense v.Id
            if d >= 0 && (d = removedIndex || not (registers.Has(live, d))) &&
               indices.IndexOf(d, present) < 0 then
                indices.Add d
        | Lit _ -> ()
    if indices.Count > present then indices.Sort()
    let result = Array.zeroCreate<VReg> indices.Count
    for i = 0 to result.Length - 1 do result.[i] <- registers.[indices.[i]]
    result

/// The registers of `live` without `removed`, ascending by number.
let private liveArrayWithout (registers: LiveIndex) (live: LiveRegSet) (removed: VReg) =
    liveArrayWith registers live removed []

type private ExprReferenceComparer() =
    interface System.Collections.Generic.IEqualityComparer<Expr> with
        member _.Equals(left, right) =
            obj.ReferenceEquals(box left, box right)

        member _.GetHashCode(value) =
            System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(box value)

let private emptyFreeVRegsCache () =
    System.Collections.Generic.Dictionary<Expr, LiveRegSet>(ExprReferenceComparer())

type private SafepointKeyComparer() =
    interface System.Collections.Generic.IEqualityComparer<struct (VReg * Expr)> with
        member _.Equals(struct (leftV, leftBody), struct (rightV, rightBody)) =
            leftV = rightV && obj.ReferenceEquals(leftBody, rightBody)
        member _.GetHashCode(struct (v, body)) =
            (System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(body) * 397) ^^^ v.GetHashCode()

/// Allocation context
/// The live roots at each safepoint of a function, computed before code
/// generation. Looked up by the node that is being compiled - the vreg it binds
/// and its body (the continuation, the same object when a node is rewritten, e.g.
/// `LetPrim AllocPtr` into `LetAllocPtr`) - never by position: the order in which
/// the code generator reaches the safepoints is not the order of the pre-pass
/// (a block after a join label), and a map taken by position belonged to another
/// safepoint (gc-stress/proto-method-read-on-fresh-objects-across-collections on
/// the HL tier: the global object held across `Promise.resolve`'s call was in no
/// root set).
type SafepointRootTable =
    { Entries: VReg array array
      ByKey: System.Collections.Generic.Dictionary<struct (VReg * Expr), VReg array> }
    static member Build (pairs: (Expr * VReg array) array) =
        let byKey = System.Collections.Generic.Dictionary<struct (VReg * Expr), VReg array>(SafepointKeyComparer())
        for (node, roots) in pairs do
            match SafepointRootTable.KeyOf node with
            | Some (v, body) ->
                byKey.TryAdd(struct (v, body), roots) |> ignore
            | None -> ()
        { Entries = pairs |> Array.map snd; ByKey = byKey }
    static member KeyOf (node: Expr) : (VReg * Expr) option =
        match node with
        | LetPrim(v, _, _, b)
        | LetAllocPtr(v, b)
        | LetJsNewArray(v, _, b)
        | LetHeapRecord(v, _, _, b)
        | Call(v, _, _, b)
        | CallDirect(v, _, _, b)
        | CallIndirect(v, _, _, b)
        | JsCall(v, _, _, _, b)
        | JsCallIndirect(v, _, _, _, b) -> Some (v, b)
        | _ -> None
    member this.TryFind (key: (VReg * Expr) option) : VReg array option =
        match key with
        | Some (v, body) ->
            match this.ByKey.TryGetValue(struct (v, body)) with
            | true, roots -> Some roots
            | _ -> None
        | None -> None

/// A register is a GC root when its kind is a JS value or a heap reference (ValueKind.isRoot):
/// the kind its creator stated is the whole decision.
let private isRootReg (v: VReg) = ValueKind.isRoot v.Kind

/// A color acquires a frame offset on its first spill. Traced and raw spills
/// have distinct slots; a register's GC home is always private.
type SpillColors = {
    Colors: System.Collections.Generic.Dictionary<VReg, int>
    Offsets: int array
    RegisterBindings: System.Collections.Generic.HashSet<VReg>
    PeakLive: int
}

[<Struct>]
type SmiBounds = { Lo: int64; Hi: int64 }

type AllocCtx = {
    mutable FreeRegs: Reg list
    mutable FreeFRegs: FReg list
    mutable FreeStackSlots: int list
    mutable FreeRootStackSlots: int list
    mutable SpillColors: SpillColors option
    /// Per-function GPR pools (base 9, plus ARM64/PPC64 R16..R25, plus R12/R14/R2 in heap-free functions).
    CallerSavedRegs: Reg list
    CalleeSavedRegs: Reg list
    AllocatableRegs: Reg list
    CallerSavedRegSet: System.Collections.Generic.HashSet<Reg>
    CalleeSavedRegSet: Set<Reg>
    CallerSavedRegMask: int
    /// Per-function FP register pools (empty when FP RA is disabled or function has catch frames).
    CallerSavedFRegs: FReg list
    CalleeSavedFRegs: FReg list
    AllocatableFRegs: FReg list
    CallerSavedFRegSet: Set<FReg>
    CalleeSavedFRegSet: Set<FReg>
    /// VRegs whose kind is ValueKind.Float and are strictly 64-bit IEEE-754 Double (never Float32*).
    DoubleFloatVRegs: System.Collections.Generic.HashSet<VReg>
    /// True when the function (and all transitive callees) never touches heap/context/GC/exceptions.
    IsHeapFree: bool
    /// True when the function returns a Double float directly in FReg.F0 under DirectRegCallSig.
    ReturnsFloat: bool
    LocalRaEnabled: bool
    ZeroDeadRefSlots: bool
    DirectCompareBranchEnabled: bool
    DirectCompareBranchW32Enabled: bool
    DirectPrimBranchEnabled: bool
    /// Environment switches consulted per node, read once per function.
    AsciiPredicateBranchEnabled: bool
    LiveCallerSavesEnabled: bool
    CallRootFramesEnabled: bool
    InlineUnreferencedMultiLabelEntryEnabled: bool
    VRegLoc: System.Collections.Generic.Dictionary<VReg, Location>
    /// Number of active bindings at each location, including copy aliases.
    LocUsers: System.Collections.Generic.Dictionary<Location, int>
    VRegBindCounts: System.Collections.Generic.Dictionary<VReg, int>
    /// Registers whose low word is provably not a heap reference on every definition.
    /// A known Smi also carries its signed payload bounds.
    NonReferenceWords: System.Collections.Generic.Dictionary<VReg, SmiBounds voption>
    KnownAllocPtrs: System.Collections.Generic.HashSet<VReg>
    KnownFreshHeapRefs: System.Collections.Generic.HashSet<VReg>
    KnownYoungHeapRefs: System.Collections.Generic.HashSet<VReg>
    GcHomes: System.Collections.Generic.Dictionary<VReg, int>
    ReleaseProtected: System.Collections.Generic.HashSet<VReg>
    LabelLiveIns: Map<string, LiveRegSet>
    LiveRegisters: LiveIndex
    FreeVRegsCache: System.Collections.Generic.Dictionary<Expr, LiveRegSet>
    LabelRefCounts: System.Collections.Generic.Dictionary<string, int>
    FunctionMaySafepoints: Map<string, bool>
    DirectRegCallSigs: Map<string, DirectCallSig>
    AllocSafepointRoots: SafepointRootTable
    mutable NextAllocSafepoint: int
    JsCallSafepointRoots: SafepointRootTable
    mutable NextJsCallSafepoint: int
    mutable StackOffset: int
    InitialStackOffset: int
    ExnChainSlot: int option
    /// True for main entry point (saves R12 to heapState on return)
    /// False for internal functions (R12 is preserved across calls)
    IsMainEntry: bool
    /// Track which caller-saved registers have been allocated (avoids O(n) scan of VRegLoc)
    AllocatedCallerSaved: System.Collections.Generic.HashSet<Reg>
    /// Callee-saved allocatable registers actually assigned in this function (non-main only).
    UsedCalleeSaved: System.Collections.Generic.HashSet<Reg>
    /// Track which caller-saved FP registers have been allocated.
    AllocatedCallerSavedFRegs: System.Collections.Generic.HashSet<FReg>
    /// Callee-saved FP registers actually assigned in this function.
    UsedCalleeSavedFRegs: System.Collections.Generic.HashSet<FReg>
    /// VRegs live across at least one call / IC / potentially-calling primop.
    VRegsLiveAcrossCalls: System.Collections.Generic.HashSet<VReg>
    /// Number of call / IC / potentially-calling primop sites each VReg is live across.
    CallCrossings: System.Collections.Generic.Dictionary<VReg, int>
    /// VRegs defined inside a try body and live in its catch handler (must stay on Stack).
    ForceStackVRegs: System.Collections.Generic.HashSet<VReg>
    /// FP-relative stack save slots allocated for UsedCalleeSaved after body compilation.
    CalleeSaveSlots: System.Collections.Generic.Dictionary<Reg, int>
    /// FP-relative stack save slots allocated for UsedCalleeSavedFRegs after body compilation.
    CalleeSaveFSlots: System.Collections.Generic.Dictionary<FReg, int>
    /// Rematerialized stack-alloc base offsets (allocated in prologue or at LetStackAlloc).
    RematFrameAddrs: System.Collections.Generic.Dictionary<VReg, int>
    /// Shared epilogue block (JIT direct-CFG path, non-main functions).
    mutable EpilogueBlock: int option
    /// Wave 3: Sibling tail-call trampolines (trampBlock -> calleeEntryBlock) populated
    /// with restoreCalleeRegs + Frame.leave + CJmp callee once callee-save slots are finalized.
    TailCallTrampolines: ResizeArray<int * int>
    /// Wave 31B: Indirect sibling tail-jump trampolines (target addr arrives in Reg.R0)
    /// populated with restoreCalleeRegs + Frame.leave + jumpReg R0 once callee-save slots are finalized.
    TailJumpTrampolines: ResizeArray<int>
    /// The function reads the caller-pushed JS argument area at run time
    /// (`LetArgsBase`: variadic runtime functions). Its declared parameters are
    /// copied into rooted vregs by the prologue like everyone's, but the rest of the
    /// area is re-read from the stack whenever the body asks, so the area itself has
    /// to be a GC root for as long as the function can reach a safepoint: every root
    /// frame this function pushes is preceded by an argument-area frame, which the
    /// collector updates in place. The invariant on both tiers: the caller pushes
    /// copies and keeps nothing alive for the callee; a callee roots whatever it
    /// reads after its first safepoint in its own frame.
    ArgsAreaRoot: bool
    mutable GcStackMapCount: int
    mutable GcStackMapRootSlots: int
    mutable GcStackMapBitmapWords: int
    mutable LocalRaReleases: int
    mutable LocalRaRegReuses: int
    mutable LocalRaStackReuses: int
}

// Entry context pointer register for generated entrypoints.
// This is part of the engine's internal calling contract and is OS-independent.
let private entryContextReg = entryContext ()
// through one internal register convention.

let private boxValueOffset = Js.IR.LowerToLowIR.BoxLayout.ValueOffset

/// Available registers for allocation
/// We reserve:
///   RAX - results and scratch in binary ops
///   RCX - scratch for binary ops (shifts use CL)
///   RDX - cqo/idiv clobber, comparison scratch
///   R12 - allocation pointer (callee-saved, pinned)
///   R14 - heap base + context base (callee-saved, pinned)
///   RBP - frame pointer
///   RSP - stack pointer
/// Allocatable (caller-saved):
///   R8, R9, R10, R11 - original set
///   RSI, RDI - caller-saved in the engine's fixed internal calling contract
/// Allocatable (callee-saved inside internal functions; saved/restored in prologue/epilogue when used):
///   RBX (R3), R13, R15 - callee-saved in internal functions and system ABIs (RBX first: shortest encoding)
let callerSavedAllocatableRegs = [Reg.R8; Reg.R9; Reg.R10; Reg.R11; Reg.R6; Reg.R7]
/// Allocatable (callee-saved inside internal functions; saved/restored in prologue/epilogue when used).
let calleeSavedAllocatableRegs = [Reg.R3; Reg.R13; Reg.R15]
let allocatableRegs = callerSavedAllocatableRegs @ calleeSavedAllocatableRegs

// IMPORTANT: keep one internal JIT calling convention across platforms.
// Do not introduce OS-specific ABI code generation paths.

let private localRaEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_CODEGEN_LOCAL_RA") with
    | "0" -> false
    | _ -> true

/// Local register-allocation counters of the compilations on this thread (each thread
/// compiles its own programs; several may compile at once).
[<AbstractClass; Sealed>]
type private LocalRaDiag =
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private releases: int
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private regReuses: int
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private stackReuses: int
    static member Releases with get () = LocalRaDiag.releases and set v = LocalRaDiag.releases <- v
    static member RegReuses with get () = LocalRaDiag.regReuses and set v = LocalRaDiag.regReuses <- v
    static member StackReuses with get () = LocalRaDiag.stackReuses and set v = LocalRaDiag.stackReuses <- v

let private insertFreeReg (ctx: AllocCtx) (reg: Reg) =
    if List.contains reg ctx.AllocatableRegs && not (List.contains reg ctx.FreeRegs) then
        ctx.FreeRegs <-
            reg :: ctx.FreeRegs
            |> List.sortBy (fun r ->
                ctx.AllocatableRegs
                |> List.tryFindIndex ((=) r)
                |> Option.defaultValue System.Int32.MaxValue)

let private insertFreeFReg (ctx: AllocCtx) (freg: FReg) =
    if List.contains freg ctx.AllocatableFRegs && not (List.contains freg ctx.FreeFRegs) then
        ctx.FreeFRegs <-
            freg :: ctx.FreeFRegs
            |> List.sortBy (fun f ->
                ctx.AllocatableFRegs
                |> List.tryFindIndex ((=) f)
                |> Option.defaultValue System.Int32.MaxValue)

let private insertFreeStackSlot (ctx: AllocCtx) (isRoot: bool) (offset: int) =
    if ctx.ZeroDeadRefSlots && isRoot then
        if not (List.contains offset ctx.FreeRootStackSlots) then
            ctx.FreeRootStackSlots <- (offset :: ctx.FreeRootStackSlots) |> List.sortDescending
    else
        if not (List.contains offset ctx.FreeStackSlots) then
            // Prefer near-RBP slots first; those usually encode with shorter disp8 forms.
            ctx.FreeStackSlots <- (offset :: ctx.FreeStackSlots) |> List.sortDescending

let private noteLocBinding (ctx: AllocCtx) (loc: Location) =
    match ctx.LocUsers.TryGetValue loc with
    | true, count -> ctx.LocUsers.[loc] <- count + 1
    | false, _ -> ctx.LocUsers.Add(loc, 1)

let private releaseLocBinding (ctx: AllocCtx) (loc: Location) =
    let remaining = ctx.LocUsers.[loc] - 1
    if remaining = 0 then
        ctx.LocUsers.Remove loc |> ignore
        false
    else
        ctx.LocUsers.[loc] <- remaining
        true

let private releaseVReg (ctx: AllocCtx) (vr: VReg) =
    if ctx.LocalRaEnabled && not (ctx.ReleaseProtected.Contains vr) then
        match ctx.VRegLoc.TryGetValue vr with
        | true, loc ->
            let releasable =
                match ctx.SpillColors with
                | Some plan -> plan.RegisterBindings.Remove vr
                | None -> true
            if releasable then
                ctx.VRegLoc.Remove vr |> ignore
                ctx.KnownAllocPtrs.Remove vr |> ignore
                ctx.KnownFreshHeapRefs.Remove vr |> ignore
                ctx.KnownYoungHeapRefs.Remove vr |> ignore
                let isRoot = isRootReg vr
                if not (releaseLocBinding ctx loc) then
                    match loc with
                    | InReg reg -> insertFreeReg ctx reg
                    | InFReg freg -> insertFreeFReg ctx freg
                    | Stack offset -> insertFreeStackSlot ctx isRoot offset
                    | RematConst _ | RematFrameAddr _ -> ()
                match ctx.GcHomes.TryGetValue vr with
                | true, home ->
                    ctx.GcHomes.Remove vr |> ignore
                    insertFreeStackSlot ctx true home
                | false, _ -> ()
                ctx.LocalRaReleases <- ctx.LocalRaReleases + 1
                LocalRaDiag.Releases <- LocalRaDiag.Releases + 1
        | false, _ -> ()

let private protectCurrentlyAllocated (ctx: AllocCtx) =
    let added = ResizeArray<VReg>()
    let keys : seq<VReg> =
        match ctx.SpillColors with
        | Some plan -> plan.RegisterBindings
        | None -> ctx.VRegLoc.Keys
    for vr in keys do
        if ctx.ReleaseProtected.Add vr then
            added.Add vr
    fun () ->
        for vr in added do
            ctx.ReleaseProtected.Remove vr |> ignore


/// Allocation pointer register (pinned). Role defined in JitConvention.
let allocPtrReg = allocPtr

/// Heap base register (pinned). Role defined in JitConvention:
/// all JS heap pointers are 32-bit offsets from this base, and the
/// RuntimeContext lives at negative displacements below it.
let heapBaseReg = heapBase

let contextSize = Context.size

/// Options controlling relocatable AOT compilation via `compileProgramToAotModule`.
type AotCompileOptions = {
    Target: CompileTarget
    ExportedSymbols: Set<string>
    ExternalBuiltinSymbols: Map<string, string>
    GcTrampolineSymbol: string option
    HeapExhaustedSymbol: string option
    OldAllocSymbol: string option
    DropUnreachableFunctions: bool
    NoAllocSysVExports: Js.Asm.AotObject.NoAllocSysVSpec list
}

type private AotSafepointEntry = {
    Id: int
    FuncName: string
    Map: GcStackMap
}

type private AotEmitState = {
    Options: AotCompileOptions
    mutable NextSafepointId: int
    Safepoints: System.Collections.Generic.List<AotSafepointEntry>
    FuncFrameSizes: System.Collections.Generic.Dictionary<string, int>
}

/// A safepoint recorded during JIT compilation (code offset relative to buffer start).
type JitSafepointRecord = {
    CodeOffset: int
    BaseOffset: int
    SlotCount: int
    BitmapWords: uint64[]
    ArgsArea: bool
}

type private JitSafepointState = {
    mutable NextSafepointId: int
    Safepoints: System.Collections.Generic.List<AotSafepointEntry>
}

/// Optional guard range for indirect call targets [start, end).
/// When unset (start >= end), indirect calls are emitted without range checks.
let mutable private indirectCallGuardStart = 0L
let mutable private indirectCallGuardEnd = 0L
let mutable private indirectCallValidatorAddr = 0L
/// Map from IC data address to property hash (for diagnostics). Written under its own lock:
/// programs may be compiled on several threads at once.
let icPropHashes = System.Collections.Generic.Dictionary<int64, int64>()
let mutable private diagGcStackMapsBuilt = 0
let mutable private diagGcStackMapFrames = 0
let mutable private diagGcStackMapRootSlots = 0
let mutable private diagGcStackMapBitmapWords = 0
let mutable private diagGcStackMapMaxRootSlots = 0
let mutable private diagGcStackMapMaxBitmapWords = 0

/// The state of the compilation running on this thread: label and site counters (labels
/// need only be unique within one program), the function being compiled, and the
/// per-function diagnostic counters. Each thread has its own, so independent programs
/// can be compiled on several threads at once.
[<AbstractClass; Sealed>]
type private CodegenThread =
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private guardLabelCounter: int
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private icGetCounter: int
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private twuSiteCounter: int
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private diagLetHeapLoad: int
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private diagHeapStore: int
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private diagLetAllocPtr: int
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private diagCallIndirect: int
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private diagJsCallIndirect: int
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private diagCopyCoalesced: int
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private diagFlattenSFallback: int
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private diagFlattenSCalls: int
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private currentCompileFuncName: string
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private currentRootTraceFilter: string option
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private aotState: AotEmitState option
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private jitSafepoints: JitSafepointState option
    static member GuardLabelCounter with get () = CodegenThread.guardLabelCounter and set v = CodegenThread.guardLabelCounter <- v
    static member IcGetCounter with get () = CodegenThread.icGetCounter and set v = CodegenThread.icGetCounter <- v
    static member TwuSiteCounter with get () = CodegenThread.twuSiteCounter and set v = CodegenThread.twuSiteCounter <- v
    static member DiagLetHeapLoad with get () = CodegenThread.diagLetHeapLoad and set v = CodegenThread.diagLetHeapLoad <- v
    static member DiagHeapStore with get () = CodegenThread.diagHeapStore and set v = CodegenThread.diagHeapStore <- v
    static member DiagLetAllocPtr with get () = CodegenThread.diagLetAllocPtr and set v = CodegenThread.diagLetAllocPtr <- v
    static member DiagCallIndirect with get () = CodegenThread.diagCallIndirect and set v = CodegenThread.diagCallIndirect <- v
    static member DiagJsCallIndirect with get () = CodegenThread.diagJsCallIndirect and set v = CodegenThread.diagJsCallIndirect <- v
    static member DiagCopyCoalesced with get () = CodegenThread.diagCopyCoalesced and set v = CodegenThread.diagCopyCoalesced <- v
    static member DiagFlattenSFallback with get () = CodegenThread.diagFlattenSFallback and set v = CodegenThread.diagFlattenSFallback <- v
    static member DiagFlattenSCalls with get () = CodegenThread.diagFlattenSCalls and set v = CodegenThread.diagFlattenSCalls <- v
    static member CurrentCompileFuncName
        with get () = match CodegenThread.currentCompileFuncName with null -> "" | name -> name
        and set (v: string) = CodegenThread.currentCompileFuncName <- v
    static member CurrentRootTraceFilter with get () = CodegenThread.currentRootTraceFilter and set v = CodegenThread.currentRootTraceFilter <- v
    static member AotState with get () = CodegenThread.aotState and set v = CodegenThread.aotState <- v
    static member JitSafepoints with get () = CodegenThread.jitSafepoints and set v = CodegenThread.jitSafepoints <- v

/// Raise `cell` to at least `value` (diagnostic maxima shared by all compiling threads).
let private atomicMax (cell: byref<int>, value: int) =
    let mutable current = System.Threading.Volatile.Read(&cell)
    while value > current &&
          System.Threading.Interlocked.CompareExchange(&cell, value, current) <> current do
        current <- System.Threading.Volatile.Read(&cell)
/// JS_DEBUG_VREG_MAP_FUNC, read at each compile.
let private vregMapFuncSetting () = System.Environment.GetEnvironmentVariable("JS_DEBUG_VREG_MAP_FUNC")
/// JS_GC_ROOT_TRACE_FUNC, read at each compile.
let private rootTraceFuncSetting () = System.Environment.GetEnvironmentVariable("JS_GC_ROOT_TRACE_FUNC")


let private shouldTraceGcRoots () =
    match CodegenThread.CurrentRootTraceFilter with
    | Some s when s <> "" -> CodegenThread.CurrentCompileFuncName.Contains(s)
    | _ -> false

let configureIndirectCallGuard (startAddr: int64) (endAddr: int64) =
    indirectCallGuardStart <- startAddr
    indirectCallGuardEnd <- endAddr

let configureIndirectCallValidator (validatorAddr: int64) =
    indirectCallValidatorAddr <- validatorAddr

let resetGcStackMapDiagnostics () =
    diagGcStackMapsBuilt <- 0
    diagGcStackMapFrames <- 0
    diagGcStackMapRootSlots <- 0
    diagGcStackMapBitmapWords <- 0
    diagGcStackMapMaxRootSlots <- 0
    diagGcStackMapMaxBitmapWords <- 0
    LocalRaDiag.Releases <- 0
    LocalRaDiag.RegReuses <- 0
    LocalRaDiag.StackReuses <- 0

let getGcStackMapDiagnostics () =
    (diagGcStackMapsBuilt,
     diagGcStackMapFrames,
     diagGcStackMapRootSlots,
     diagGcStackMapBitmapWords,
     diagGcStackMapMaxRootSlots,
     diagGcStackMapMaxBitmapWords)

let freshGuardLabel (prefix: string) =
    CodegenThread.GuardLabelCounter <- CodegenThread.GuardLabelCounter + 1
    sprintf "%s_%d" prefix CodegenThread.GuardLabelCounter

let compactArrayFieldDisp (index: int64) =
    if index < 0L || index > int64 ((System.Int32.MaxValue - 8) / 4) then
        failwithf "compact field index out of range: %d" index
    int32 (8L + index * 4L)

/// Load a field from RuntimeContext into a register. See JitConvention.Context.
let loadContextField (dest: Reg) (offset: int) : S = Context.loadField dest offset

let private loadContextFieldBytes (dest: Reg) (offset: int) = Context.loadFieldBytes dest offset

/// Store a value to a RuntimeContext field. See JitConvention.Context.
let storeContextField (offset: int) (src: Reg) : S = Context.storeField offset src

let private storeContextFieldBytes (offset: int) (src: Reg) = Context.storeFieldBytes offset src

/// Conditionally set EntryRBP in context: only if it's currently 0.
/// When called from managed code, EntryRBP is 0 and we set it to RBP.
/// When called from JIT code (e.g., builtin called from user program),
/// EntryRBP is already set to the outermost JIT frame — leave it alone
/// so GC scans the entire JIT stack, not just the innermost frame.
/// Uses RAX as scratch (safe at entry before any other code).
let conditionalSetEntryRBP () : S =
    seqList [
        loadContextField Reg.R0 Context.EntryRBP   // RAX = current EntryRBP
        Instr(Mc.select (CZero Reg.R0) Reg.R0 framePtr Reg.R0)  // if zero, R0 = frame pointer
        storeContextField Context.EntryRBP Reg.R0  // store (either RBP or old value)
    ]

/// GC trampoline address — called when R12 >= AllocEnd
/// Signature: (stackTop: int64, stackBottom: int64) -> int64
/// Set during GC initialization before any code runs
let mutable private gcTrampolineAddr : int64 = 0L

/// Set the GC trampoline address
let mutable gcCheckCount = 0
let setGcTrampoline (addr: int64) =
    gcTrampolineAddr <- addr

let getGcTrampoline () = gcTrampolineAddr

/// Address of `gc_heap_exhausted(reason)` (0 = none): called when an allocation
/// does not fit even right after a collection. It does not return.
let mutable private heapExhaustedAddr : int64 = 0L
/// gc_old_alloc: a block larger than the nursery. 0 until the collector is compiled.
let mutable private oldAllocAddr = 0L
let setOldAllocHandler (addr: int64) = oldAllocAddr <- addr
let getOldAllocHandler () = oldAllocAddr
let mutable private exhaustedObjectAddr = 0L
let setExhaustedObjectAddr (addr: int64) = exhaustedObjectAddr <- addr
let setHeapExhaustedHandler (addr: int64) = heapExhaustedAddr <- addr
let getHeapExhaustedHandler () = heapExhaustedAddr

/// IC slow path function address (compiled native code) - monomorphic
/// Set by calling setICSlowPath after compiling the slow path intrinsic
/// Signature: (obj: int64, propHash: int64, icDataAddr: int64) -> int64
let mutable private icSlowPathAddr : int64 = 0L

/// Set the IC slow path address after compiling it to native code
let setICSlowPath (addr: int64) =
    icSlowPathAddr <- addr

/// Get the IC slow path address
let getICSlowPath () = icSlowPathAddr

/// TypeError throw stub address (compiled native code)
/// Called when property access is attempted on null/undefined
let mutable private typeErrorThrowAddr : int64 = 0L

/// Set the TypeError throw stub address
let setTypeErrorThrow (addr: int64) = typeErrorThrowAddr <- addr

/// Get the TypeError throw stub address
let getTypeErrorThrow () = typeErrorThrowAddr

/// Diagnostic record written by TypeError throw paths.  The native buffer is
/// addressed through this layout so emitted code does not duplicate slot math.
[<Struct; StructLayout(LayoutKind.Sequential)>]
type TypeErrorDiagRecord =
    val mutable RetAddr: int64
    val mutable PropHash: int64
    val mutable Reason: int64
    val mutable Aux: int64
    val mutable FtIdx: int64
    val mutable CallSite: int64

module private TypeErrorDiagLayout =
    let size = Marshal.SizeOf<TypeErrorDiagRecord>()
    let offset (fieldName: string) = Marshal.OffsetOf<TypeErrorDiagRecord>(fieldName)

/// Diagnostic: pinned buffer where typeErrorThrow writes its throw metadata.
/// Use StableAlloc so the buffer's address survives snapshot reload (the
/// address is baked as an int64 immediate in compiled-builtin JIT bytes).
let private localRuntime = not (Js.Asm.Target.hasExternalRuntime ())
let private diagnosticBuffer address size =
    if localRuntime then Js.Asm.Memory.StableAlloc.allocFixed address size
    else nativeint address

let typeErrorDiagBuf = diagnosticBuffer Js.Asm.Memory.StableAlloc.TypeErrorDiagAddress TypeErrorDiagLayout.size

let private typeErrorDiagFieldPtr fieldName =
    typeErrorDiagBuf + TypeErrorDiagLayout.offset fieldName

let private typeErrorDiagRetAddrPtr = typeErrorDiagFieldPtr "RetAddr"
let private typeErrorDiagPropHashPtr = typeErrorDiagFieldPtr "PropHash"
let private typeErrorDiagReasonPtr = typeErrorDiagFieldPtr "Reason"
let private typeErrorDiagAuxPtr = typeErrorDiagFieldPtr "Aux"
let private typeErrorDiagFtIdxPtr = typeErrorDiagFieldPtr "FtIdx"
let private typeErrorDiagCallSitePtr = typeErrorDiagFieldPtr "CallSite"

let mutable typeErrorDiagRetAddrAddr = uint64 typeErrorDiagRetAddrPtr
let mutable typeErrorDiagPropHashAddr = uint64 typeErrorDiagPropHashPtr
let mutable typeErrorDiagReasonAddr = uint64 typeErrorDiagReasonPtr
let mutable typeErrorDiagAuxAddr = uint64 typeErrorDiagAuxPtr
let mutable typeErrorDiagFtIdxAddr = uint64 typeErrorDiagFtIdxPtr
let mutable typeErrorDiagCallSiteAddr = uint64 typeErrorDiagCallSitePtr

/// Rebind emitted addresses for a new target without mapping its memory.
let configureExternalRuntime (diagBase: uint64) (importSlot: string -> int64) =
    if localRuntime then invalidOp "The code generator was initialized for local execution"
    externalImportSlot <- Some importSlot
    let addr ptr = diagBase + uint64 (ptr - typeErrorDiagBuf)
    typeErrorDiagRetAddrAddr <- addr typeErrorDiagRetAddrPtr
    typeErrorDiagPropHashAddr <- addr typeErrorDiagPropHashPtr
    typeErrorDiagReasonAddr <- addr typeErrorDiagReasonPtr
    typeErrorDiagAuxAddr <- addr typeErrorDiagAuxPtr
    typeErrorDiagFtIdxAddr <- addr typeErrorDiagFtIdxPtr
    typeErrorDiagCallSiteAddr <- addr typeErrorDiagCallSitePtr

let private clearTypeErrorDiagRecord () =
    Marshal.WriteInt64(typeErrorDiagRetAddrPtr, 0L)
    Marshal.WriteInt64(typeErrorDiagPropHashPtr, 0L)
    Marshal.WriteInt64(typeErrorDiagReasonPtr, 0L)
    Marshal.WriteInt64(typeErrorDiagAuxPtr, 0L)
    Marshal.WriteInt64(typeErrorDiagFtIdxPtr, 0L)
    Marshal.WriteInt64(typeErrorDiagCallSitePtr, 0L)

do if localRuntime then clearTypeErrorDiagRecord ()

/// Read the last TypeError return address (for debugging)
let getTypeErrorRetAddr () = Marshal.ReadInt64(typeErrorDiagRetAddrPtr)
/// Read the last TypeError property hash (for debugging)
let getTypeErrorPropHash () = Marshal.ReadInt64(typeErrorDiagPropHashPtr)
let getTypeErrorReason () = Marshal.ReadInt64(typeErrorDiagReasonPtr)
let getTypeErrorAux () = Marshal.ReadInt64(typeErrorDiagAuxPtr)
let getTypeErrorFtIdx () = Marshal.ReadInt64(typeErrorDiagFtIdxPtr)
let getTypeErrorCallSite () = Marshal.ReadInt64(typeErrorDiagCallSitePtr)

/// Pinned counter for raw JIT increment from the TypeError throw stub.
let private typeErrorDiagCountBuf = diagnosticBuffer Js.Asm.Memory.StableAlloc.TypeErrorDiagCountAddress 8
do if localRuntime then Marshal.WriteInt64(typeErrorDiagCountBuf, 0L)
let typeErrorDiagCountPtr = typeErrorDiagCountBuf
let getTypeErrorDiagCountRaw () = Marshal.ReadInt64(typeErrorDiagCountBuf)

/// Pinned counter for uncaught TypeError aborts from the TypeError throw stub.
let private typeErrorAbortCountBuf = diagnosticBuffer Js.Asm.Memory.StableAlloc.TypeErrorAbortCountAddress 8
do if localRuntime then Marshal.WriteInt64(typeErrorAbortCountBuf, 0L)
let typeErrorAbortCountPtr = typeErrorAbortCountBuf
let getTypeErrorAbortCountRaw () = Marshal.ReadInt64(typeErrorAbortCountBuf)

/// Counter for IC abort fallthroughs (pinned memory for JIT access)
let private icAbortFallthroughCountBuf = diagnosticBuffer Js.Asm.Memory.StableAlloc.IcAbortFallthroughCountAddress 8
do if localRuntime then Marshal.WriteInt64(icAbortFallthroughCountBuf, 0L)
let getIcAbortFallthroughCount () = Marshal.ReadInt64(icAbortFallthroughCountBuf)

/// Counter for ThrowWithUnwind instruction (raw, pinned for JIT)
let private throwWithUnwindCountBuf = diagnosticBuffer Js.Asm.Memory.StableAlloc.ThrowWithUnwindCountAddress 48  // [count:8][lastValue:8][lastIP:8][lastSiteId:8][lastChain:8][tookAbort:8]
do if localRuntime then
       for i in 0..5 do Marshal.WriteInt64(throwWithUnwindCountBuf + nativeint (i * 8), 0L)
let throwWithUnwindCountPtr = throwWithUnwindCountBuf
let getThrowWithUnwindCount () = Marshal.ReadInt64(throwWithUnwindCountBuf)
let getThrowWithUnwindTookAbort () = Marshal.ReadInt64(throwWithUnwindCountBuf + 40n)

/// Trap code of an exception no catch frame takes, in AOT code.
[<Literal>]
let UncaughtExceptionTrap = 0x52

/// An AOT throw that finds no catch frame. There is no host activation to return the exception
/// to (a JIT entry's epilogue): the exception value is already in Context.ExceptionValue, and
/// the CPU traps, so a kernel reports it rather than running on with a made-up value.
let private aotUncaughtThrow () : S = Instr(Js.Asm.Masm.trap UncaughtExceptionTrap)

let private smiLit (n: int) : Atom =
    Lit (int64 ((n <<< 3) ||| 1))

let smiBits (n: int) : int64 =
    int64 ((n <<< 3) ||| 1)

let private shiftCountImm (n: int64) =
    byte (int n &&& 0xFF)

let private tryImm32 (n: int64) =
    if n >= int64 System.Int32.MinValue && n <= int64 System.Int32.MaxValue then
        Some(int32 n)
    else
        None

let private align8 (value: int) =
    (value + 7) &&& ~~~7

let private smallArrayLengthSentinel = 0xFFFF

let private smallArrayCapacity (length: int) =
    if length = 0 then 4 else length

let private smallArrayAllocSize (length: int) =
    align8 (8 + smallArrayCapacity length * 4)

[<Literal>]
let private heapMagicStandard = 0x42
[<Literal>]
let private heapMagicCallMeta = 0x43
[<Literal>]
let private jsArrayTag = 4
[<Literal>]
let private jsArrayHeaderOffset = 0
[<Literal>]
let private jsArrayCapacityOffset = 4
[<Literal>]
let private jsArrayElementsOffset = 8

let private smallArrayHeader (length: int) =
    int64 (jsArrayTag ||| (heapMagicStandard <<< 8) ||| (length <<< 16))

let heapRecordTag = int Js.QuoteLang.TypedPtr.Offsets.HeapRecordTag
let heapRecordDataOffset = int Js.QuoteLang.TypedPtr.Offsets.HeapRecordData

let private heapRecordHeaderWith (magic: int) (fieldCount: int) =
    let gcSlotCount = fieldCount + 1
    if gcSlotCount >= smallArrayLengthSentinel then
        failwithf "heap record has too many fields for compact header: %d" fieldCount
    int64 (heapRecordTag ||| (magic <<< 8) ||| (gcSlotCount <<< 16))

let private heapRecordHeader (fieldCount: int) = heapRecordHeaderWith heapMagicStandard fieldCount

let private heapRecordAllRootMask = 0xFFFFFFFFL

let private heapRecordRootMask (record: HeapRecord) (fieldCount: int) =
    match record.RootMask with
    | Some mask -> mask
    | None when fieldCount >= 32 -> heapRecordAllRootMask
    | None -> (1L <<< fieldCount) - 1L

/// The constant-size allocation of a heap record of `operandCount` operands: its size in bytes,
/// header word, the word at +4 (a record's root mask, a block's length) and the width of an
/// element (4 for slots). A block's elements start at the same offset as a record's fields.
let private heapRecordLayout (record: HeapRecord) (operandCount: int) =
    // Every operand slot starts at +8, including the companion of a closure.
    match record.Kind with
    | BuiltinMetadata.RecordSlots ->
        align8 (heapRecordDataOffset + operandCount * 4),
        heapRecordHeader operandCount,
        heapRecordRootMask record operandCount,
        4
    | BuiltinMetadata.ClosureSlots smiFunctionIndex ->
        align8 (heapRecordDataOffset + operandCount * 4),
        Js.IR.LowerToLowIR.ClosureLayout.header (operandCount + 1),
        smiFunctionIndex,
        4
    | BuiltinMetadata.WeakKeyRecord ->
        if operandCount < 2 then failwithf "weak-key record of %d fields: it needs the key and the link" operandCount
        // The collector traces neither the weak first field nor its own link, whatever the mask says.
        let mask = heapRecordRootMask record operandCount &&& ~~~1L &&& ~~~(1L <<< (operandCount - 1))
        if operandCount > 32 then failwithf "weak-key record of %d fields: at most 32" operandCount
        align8 (heapRecordDataOffset + operandCount * 4),
        heapRecordHeaderWith (int Js.QuoteLang.TypedPtr.Offsets.WeakRecordMagic) operandCount,
        mask,
        4
    | BuiltinMetadata.SlotsBlock ->
        align8 (Block.dataOffset + operandCount * 4),
        Js.QuoteLang.TypedPtr.Offsets.SlotsBlockHeader,
        int64 operandCount,
        4
    | BuiltinMetadata.BytesBlock width ->
        if width <> 1 && width <> 4 then
            failwithf "constant bytes block of element width %d: only 1 and 4 are stored inline" width
        align8 (Block.dataOffset + operandCount * width),
        Js.QuoteLang.TypedPtr.Offsets.bytesBlockHeader (int64 width),
        int64 operandCount,
        width

/// Which constructor operands of a heap record are JS values / references: the
/// fields the collector traces (the constructor's root mask). The others are raw
/// slots - an int, a char, half a float - and an operand stored there is not a JS
/// value: it must not become a GC root because of the store. `raise (ParseFailure(i,
/// "five"))` made the loop counter `i` a root of the whole function, and the first
/// collection that found i = 56 "forwarded" it (heap offset 56 is an object).
/// A slots block traces every slot, a bytes block none.
let private heapRecordOperandRoots (record: HeapRecord) (operandCount: int) : bool array =
    match record.Kind with
    | BuiltinMetadata.BytesBlock _ -> Array.create operandCount false
    | BuiltinMetadata.SlotsBlock | BuiltinMetadata.ClosureSlots _ -> Array.create operandCount true
    | BuiltinMetadata.RecordSlots ->
        let mask = heapRecordRootMask record operandCount
        Array.init operandCount (fun i -> mask = heapRecordAllRootMask || i >= 32 || ((mask >>> i) &&& 1L) <> 0L)
    | BuiltinMetadata.WeakKeyRecord ->
        // The weak key is a reference until it is stored (the allocation can collect); the link is raw.
        let mask = heapRecordRootMask record operandCount
        Array.init operandCount (fun i -> i = 0 || (i < operandCount - 1 && ((mask >>> i) &&& 1L) <> 0L))

let private directCompareBranchEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_CODEGEN_DIRECT_COMPARE_BRANCH") with
    | "0" | "false" | "FALSE" -> false
    | _ -> true

let private directCompareBranchW32Enabled () =
    match System.Environment.GetEnvironmentVariable("JS_CODEGEN_DIRECT_COMPARE_BRANCH_W32") with
    | "0" | "false" | "FALSE" -> false
    | _ -> true

let private directPrimBranchEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_CODEGEN_DIRECT_PRIM_BRANCH") with
    | "0" | "false" | "FALSE" -> false
    | _ -> true

let private asciiPredicateBranchEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_CODEGEN_ASCII_PRED_BRANCH") with
    | "0" | "false" | "FALSE" -> false
    | _ -> true

let private directCallRegisterArgsEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_CODEGEN_DIRECT_CALL_REG_ARGS") with
    | "0" | "false" | "FALSE" -> false
    | _ -> true

let private directCallRegisterEnvArgsEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_CODEGEN_DIRECT_REG_ENV") with
    | "0" | "false" | "FALSE" -> false
    | _ -> true

let private fpRegAllocEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_CODEGEN_FP_RA") with
    | "0" | "false" | "FALSE" -> false
    | _ -> true

let private unlockRegsEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_CODEGEN_UNLOCK_REGS") with
    | "0" | "false" | "FALSE" -> false
    | _ -> true

let private coalesceRaEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_CODEGEN_COALESCE_RA") with
    | "0" | "false" | "FALSE" -> false
    | _ -> true

/// Wave 4 codegen & RegAlloc diagnostic counters (used by tests and before-vs-after benchmarks).
let mutable diagWave4RegCallSites : int64 = 0L
let mutable diagWave4FpRegVRegs : int64 = 0L
let mutable diagWave4FpDirectOps : int64 = 0L
let mutable diagWave4MovqCrossDomain : int64 = 0L
let mutable diagWave4CoalescedMoves : int64 = 0L
let mutable diagWave4RematVRegs : int64 = 0L
let mutable diagWave4SpilledVRegs : int64 = 0L
let mutable diagWave4UnlockedRegVRegs : int64 = 0L
let mutable diagWave4SplitHotVRegs : int64 = 0L

let resetWave4CodegenDiagCounters () =
    diagWave4RegCallSites <- 0L
    diagWave4FpRegVRegs <- 0L
    diagWave4FpDirectOps <- 0L
    diagWave4MovqCrossDomain <- 0L
    diagWave4CoalescedMoves <- 0L
    diagWave4RematVRegs <- 0L
    diagWave4SpilledVRegs <- 0L
    diagWave4UnlockedRegVRegs <- 0L
    diagWave4SplitHotVRegs <- 0L

/// Wave 5 backend idiom ISel toggles & diagnostic counters.
let private wave5IselEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_CODEGEN_WAVE5_ISEL") with
    | "0" | "false" | "FALSE" -> false
    | _ -> true

let private wave5SelectEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_CODEGEN_WAVE5_SELECT") with
    | "0" | "false" | "FALSE" -> false
    | _ -> wave5IselEnabled ()

let mutable diagWave5SelectsEmitted : int64 = 0L
let mutable diagWave5LeaFused : int64 = 0L
let mutable diagWave5AndnBicEmitted : int64 = 0L
let mutable diagWave5MaddMsubEmitted : int64 = 0L
let mutable diagWave5ShiftedAluEmitted : int64 = 0L

let resetWave5CodegenDiagCounters () =
    diagWave5SelectsEmitted <- 0L
    diagWave5LeaFused <- 0L
    diagWave5AndnBicEmitted <- 0L
    diagWave5MaddMsubEmitted <- 0L
    diagWave5ShiftedAluEmitted <- 0L

let private isUnlockedExtraReg (r: Reg) =
    r = Reg.R12 || r = Reg.R14 || r = Reg.R2 || int r >= int Reg.R16

let private coalesceAllocsEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_CODEGEN_COALESCE_ALLOCS") with
    | "0" | "false" | "FALSE" -> false
    | _ -> true

let resetTypeErrorDiagnostics () =
    clearTypeErrorDiagRecord ()
    Marshal.WriteInt64(typeErrorDiagCountBuf, 0L)
    Marshal.WriteInt64(typeErrorAbortCountBuf, 0L)
    Marshal.WriteInt64(icAbortFallthroughCountBuf, 0L)
    for i in 0..5 do Marshal.WriteInt64(throwWithUnwindCountBuf + nativeint (i * 8), 0L)

/// fn_apply builtin address (for calling getter functions from IC accessor path)
let mutable private fnApplyAddr : int64 = 0L
let setFnApply (addr: int64) = fnApplyAddr <- addr
let getFnApply () = fnApplyAddr

/// Live function table for direct calls; zero for relocatable code.
let mutable private funcTableBaseAddr : int64 = 0L
let setFuncTableBase (addr: int64) = funcTableBaseAddr <- addr

/// Shape ID of Proxy objects (0 when not configured / pure F# worlds)
let mutable private proxyShapeId : int64 = 0L
let setProxyShapeId (shapeId: int64) = proxyShapeId <- shapeId
let getProxyShapeId () = proxyShapeId

/// A page tier is compiled one function at a time. Its runtime can intern
/// position-independent leaves and framed slow paths across those units.
/// Snapshot and standalone compilation keep all dependencies in the unit.
type SharedRoutine =
    | ReadProbe of proxyShape: int64
    | ReadMiss of proxyShape: int64 * slow: int64 * named: int64 * apply: int64 * alloc: int64
    | WriteProbe of proxyShape: int64 * dyn: bool
    | WriteMiss of setter: int64 * dynamicSet: int64 * populate: int64
    | LooseEqualityProbe
    | PrepareCall of table: int64 * arity: int
    | EnterAndPrepareCall of table: int64 * arity: int
    | EnterRuntime
    | LeaveRuntime
    | BinaryMiss of builtin: int64
    | Compare of Machine.Cmp
    | GlobalReceiver

[<AbstractClass; Sealed>]
type private RoutineScope =
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private intern: (SharedRoutine -> (unit -> S) -> int64) option
    static member Intern with get () = RoutineScope.intern and set value = RoutineScope.intern <- value

let withSharedRoutines intern compile =
    let previous = RoutineScope.Intern
    RoutineScope.Intern <- Some intern
    try compile ()
    finally RoutineScope.Intern <- previous

/// Pass R0 and R1 intact. Shared helpers never need their own address in R0.
let private sharedProbe key bytes =
    match RoutineScope.Intern with
    | None -> CallLeaf bytes
    | Some intern ->
        CallRelative(intern key (fun () -> seqList [Instr bytes; Ret]))

/// Permanent old-space string offsets for inline JsTypeOf fast path (None = always call js_typeof).
type TypeofStrings = {
    Undefined: int64
    Object: int64
    Boolean: int64
    Number: int64
    String: int64
    Function: int64
    Symbol: int64
}
let mutable private typeofStrings : TypeofStrings option = None
let setTypeofStrings (s: TypeofStrings) = typeofStrings <- Some s
let clearTypeofStrings () = typeofStrings <- None

/// to_primitive_string builtin address (for toString lookup in JsAdd slow path)
let mutable private toPrimStrAddr : int64 = 0L
let setToPrimStr (addr: int64) = toPrimStrAddr <- addr
let getToPrimStr () = toPrimStrAddr

/// to_primitive_number builtin address (for valueOf lookup in JsAdd slow path)
let mutable private toPrimNumAddr : int64 = 0L
let setToPrimNum (addr: int64) = toPrimNumAddr <- addr
let getToPrimNum () = toPrimNumAddr

/// Whether to use polymorphic IC (default: true)
/// DISABLED for debugging Math.min crash

/// Offsets the inline-cache fast path reads: in the IC data block (as
/// js/Runtime ic_slow_get writes it) and in an ordinary object.
module private IcLayout =
    let entryCount = 0         // number of populated polymorphic entries (0..4)
    let state = 4              // 0=uninit, 1=mono, 2=poly, 3=mega
    let entrySize = 16         // bytes per PolyICEntry
    let entryShapeOffset i = 8 + i * entrySize
    let entryProto32Offset i = 12 + i * entrySize
    let entryByteOffset i = 16 + i * entrySize
    let entryProtoOffset i = 20 + i * entrySize
    let objShape = 4           // the object's shape id (after the header)
    let objSlots = 8           // the object's slots-block reference
    let objDynMapRef = int Js.QuoteLang.TypedPtr.Offsets.ObjDynMapRef
    let dynMapTag = int Js.QuoteLang.TypedPtr.Offsets.DynMapTag
    let dynMapLiveCountSmiDisp = int (System.Runtime.InteropServices.Marshal.OffsetOf<Js.QuoteLang.TypedPtr.JsDynMapHeader>("Reserved0"))
    let slotFromEnd = -4       // the slot sits 4 bytes below slots + slotOffset
    let nameStrOffset = 72     // Context.ICDataNameStrOffset
    let nameMagicOffset = 76   // Context.ICDataNameMagicOffset
    let nameMagicValue = 0x344E4943
    let ownAccessorGuardId = 0x4F574101
    let inheritedAccessorFlag = 0x40000000
    let inheritedCellMask = 0x3FFFFFFF
    let validityCellBaseOffset = 144 // ContextOffsets.ValidityCellBase
    let shapeTableBaseOffset = 16    // ContextOffsets.ShapeTableBase
    let shapeDescriptorLog2 = 10     // log2(1024 = ShapeBlockSize)
    let validityCellIdxOffset = 12   // ShapeHeader.ValidityCellIdx
    let propsArrayTag = int Js.QuoteLang.TypedPtr.Offsets.PropsArrayTag
    let ownDynMapGuardId = 0x444D5901
    let arraySizeGuardId = 0x41535A01
    let propHashOffset = 80
    let megaPropCacheOffset = int RuntimeContextLayout.MegaPropCacheOffset
    let megaPropCacheMask = int RuntimeContextLayout.MegaPropCacheMask
    let writeTransitionFlag = 0x40000000
    let writeTransitionCellMask = 0x3FFFFFFF

/// Load 32-bit shape ID from [rax+4]: mov ecx, [rax+4] (after uniform header)
let icLoadShapeRax () = Mc.ld32 Reg.R1 Reg.R0 IcLayout.objShape

/// Load 32-bit value from [rdx]: mov edx, [rdx]
let icLoadDwordRdx () = Mc.ld32 Reg.R2 Reg.R2 0

/// Load 32-bit value from [r8]: mov r8d, [r8]
let icLoadDwordR8 () = Mc.ld32 Reg.R8 Reg.R8 0

/// Load 32-bit value from [r8+disp8]: mov r11d, [r8+disp8]
let icLoadR11FromR8Disp8 (disp: int8) = Mc.ld32 Reg.R11 Reg.R8 (int disp)

/// Caller-saved registers that need save/restore around calls
let private callerSavedRegSet = System.Collections.Generic.HashSet([Reg.R8; Reg.R9; Reg.R10; Reg.R11; Reg.R6; Reg.R7; Reg.R2])

/// Internal direct-call argument registers (target-specific: 6 GPRs on x64/PPC, 8 GPRs on ARM64).
/// RDX is deliberately excluded because generated function prologues use it before parameters are loaded.
let private directCallArgRegs () = Js.Asm.Abi.internalArgRegs ()
let private directCallFArgRegs () = Js.Asm.Abi.internalFArgRegs ()

type private CallArgSource =
    | CallArgReg of Reg
    | CallArgAtom of Atom

type private CallArgMove = {
    Dest: Reg
    mutable Source: CallArgSource
}

type private FCallArgSource =
    | FCallArgFReg of FReg
    | FCallArgAtom of Atom

type private FCallArgMove = {
    Dest: FReg
    mutable Source: FCallArgSource
}

let private allocateHome (ctx: AllocCtx) (vr: VReg) stackOnly : Location =
    // Check if already allocated (for loop variable reassignment)
    match ctx.VRegLoc.TryGetValue(vr) with
    | true, loc -> loc  // Reuse existing location
    | false, _ ->
        // First-class FP register allocation (`RegClass = FP`) for 64-bit IEEE-754 Double VRegs.
        let pickedFP =
            if stackOnly || ctx.ForceStackVRegs.Contains vr || not (ctx.DoubleFloatVRegs.Contains vr) || List.isEmpty ctx.FreeFRegs then None
            else
                let wantCallee = ctx.VRegsLiveAcrossCalls.Contains vr
                let preferred =
                    if wantCallee then
                        ctx.FreeFRegs |> List.tryFind (fun f -> ctx.CalleeSavedFRegSet.Contains f)
                    else
                        ctx.FreeFRegs |> List.tryFind (fun f -> ctx.CallerSavedFRegSet.Contains f)
                match preferred with
                | Some f -> Some(f, ctx.FreeFRegs |> List.filter ((<>) f))
                | None when not wantCallee -> Some(ctx.FreeFRegs.Head, ctx.FreeFRegs.Tail)
                | None -> None
        match pickedFP with
        | Some(freg, rest) ->
            ctx.FreeFRegs <- rest
            let loc = InFReg freg
            ctx.VRegLoc.[vr] <- loc
            noteLocBinding ctx loc
            match ctx.SpillColors with Some plan -> plan.RegisterBindings.Add vr |> ignore | None -> ()
            if ctx.CallerSavedFRegSet.Contains freg then
                ctx.AllocatedCallerSavedFRegs.Add freg |> ignore
            elif ctx.CalleeSavedFRegSet.Contains freg then
                ctx.UsedCalleeSavedFRegs.Add freg |> ignore
            System.Threading.Interlocked.Increment(&diagWave4FpRegVRegs) |> ignore
            loc
        | None ->
        // Allocate new GPR location: prefer callee-saved for vregs live across calls,
        // and caller-saved otherwise (falling back to callee-saved to avoid spilling).
        let picked =
            if stackOnly || ctx.ForceStackVRegs.Contains vr || List.isEmpty ctx.FreeRegs then None
            else
                let wantCallee = ctx.VRegsLiveAcrossCalls.Contains vr
                let preferred =
                    if wantCallee then
                        ctx.FreeRegs |> List.tryFind (fun r -> ctx.CalleeSavedRegSet.Contains r)
                    else
                        ctx.FreeRegs |> List.tryFind (fun r -> List.contains r ctx.CallerSavedRegs)
                match preferred with
                | Some r -> Some(r, ctx.FreeRegs |> List.filter ((<>) r))
                | None -> Some(ctx.FreeRegs.Head, ctx.FreeRegs.Tail)
        match picked with
        | Some(reg, rest) ->
            ctx.FreeRegs <- rest
            let loc = InReg reg
            ctx.VRegLoc.[vr] <- loc
            noteLocBinding ctx loc
            match ctx.SpillColors with Some plan -> plan.RegisterBindings.Add vr |> ignore | None -> ()
            if ctx.CallerSavedRegSet.Contains(reg) then
                ctx.AllocatedCallerSaved.Add(reg) |> ignore
            elif not ctx.IsMainEntry && ctx.CalleeSavedRegSet.Contains reg then
                ctx.UsedCalleeSaved.Add(reg) |> ignore
            if isUnlockedExtraReg reg then
                System.Threading.Interlocked.Increment(&diagWave4UnlockedRegVRegs) |> ignore
            loc
        | None ->
            let offset =
                match ctx.SpillColors with
                | Some plan when plan.Colors.ContainsKey vr ->
                    let color = plan.Colors.[vr]
                    let home = plan.Offsets.[color]
                    if home <> 0 then
                        ctx.LocalRaStackReuses <- ctx.LocalRaStackReuses + 1
                        LocalRaDiag.StackReuses <- LocalRaDiag.StackReuses + 1
                        home
                    else
                        let fresh = ctx.StackOffset
                        ctx.StackOffset <- fresh - 8
                        plan.Offsets.[color] <- fresh
                        fresh
                | _ when ctx.ZeroDeadRefSlots && isRootReg vr && not ctx.FreeRootStackSlots.IsEmpty ->
                    let slot, rest = ctx.FreeRootStackSlots.Head, ctx.FreeRootStackSlots.Tail
                    ctx.FreeRootStackSlots <- rest
                    ctx.LocalRaStackReuses <- ctx.LocalRaStackReuses + 1
                    LocalRaDiag.StackReuses <- LocalRaDiag.StackReuses + 1
                    slot
                | _ when not ctx.ZeroDeadRefSlots || not (isRootReg vr) ->
                    match ctx.FreeStackSlots with
                    | slot :: rest ->
                        ctx.FreeStackSlots <- rest
                        ctx.LocalRaStackReuses <- ctx.LocalRaStackReuses + 1
                        LocalRaDiag.StackReuses <- LocalRaDiag.StackReuses + 1
                        slot
                    | [] ->
                        let fresh = ctx.StackOffset
                        ctx.StackOffset <- ctx.StackOffset - 8
                        fresh
                | _ ->
                    let fresh = ctx.StackOffset
                    ctx.StackOffset <- ctx.StackOffset - 8
                    fresh
            let loc = Stack offset
            ctx.VRegLoc.[vr] <- loc
            noteLocBinding ctx loc
            System.Threading.Interlocked.Increment(&diagWave4SpilledVRegs) |> ignore
            loc

/// Get or allocate location for a vreg
let allocate (ctx: AllocCtx) (vr: VReg) = allocateHome ctx vr false

let movImmBest (dst: Reg) (value: int64) =
    if value = 0L then
        Mc.zero dst
    elif value >= 0L && value <= int64 System.UInt32.MaxValue then
        Mc.movImm dst (int64 (uint32 value))
    else
        Mc.movImmFixed dst (uint64 value)

let private loadUndefinedRax () = movImmBest Reg.R0 3L

let private movImmBestU64 (dst: Reg) (value: uint64) =
    if value = 0UL then
        Mc.zero dst
    elif value <= uint64 System.UInt32.MaxValue then
        Mc.movImm dst (int64 (uint32 value))
    else
        Mc.movImmFixed dst value

/// Preserve spill identity until CFG emission, before branch sizing.
let private spillLoad (dst: Reg) (offset: int) =
    SpillLoad(dst, offset)

let private spillStore (offset: int) (src: Reg) =
    SpillStore(offset, src)

/// Legacy compatibility flag: when false (default), referencing an unallocated VReg in
/// `loadAtom`/`loadAtomTo` throws a hard internal compiler error instead of silently allocating
/// an uninitialized stack slot. Set `RBT_ALLOW_UNALLOCATED_VREG=1` only for legacy debugging.
let mutable allowUnallocatedVRegFallback =
    match System.Environment.GetEnvironmentVariable("RBT_ALLOW_UNALLOCATED_VREG") with
    | "1" | "true" | "TRUE" -> true
    | _ -> false

/// Post-RA & calling-convention verifier toggle (enabled by default; set `RBT_POST_RA_VERIFY=0` to disable).
let mutable postRaVerifyEnabled =
    match System.Environment.GetEnvironmentVariable("RBT_POST_RA_VERIFY") with
    | "0" | "false" | "FALSE" -> false
    | _ -> true

let private calleeSavedRegSet = Set.ofList calleeSavedAllocatableRegs
let private callerSavedRegSetForVerify = Set.ofList callerSavedAllocatableRegs

/// Load atom into RAX
let loadAtom (ctx: AllocCtx) (atom: Atom) : S =
    match atom with
    | Lit n -> Instr(movImmBest Reg.R0 n)
    | Vreg vr ->
        match ctx.VRegLoc.TryGetValue(vr) with
        | true, InReg reg ->
            if reg = Reg.R0 then Nil
            else Instr(Mc.mov Reg.R0 reg)
        | true, InFReg freg ->
            System.Threading.Interlocked.Increment(&diagWave4MovqCrossDomain) |> ignore
            Instr(Masm.fBitsToReg Machine.Double Reg.R0 freg)
        | true, Stack offset ->
            spillLoad Reg.R0 offset
        | true, RematConst k ->
            Instr(movImmBest Reg.R0 k)
        | true, RematFrameAddr off ->
            Instr(Masm.lea Reg.R0 (Mem.at framePtr off))
        | false, _ ->
            if not allowUnallocatedVRegFallback then
                failwithf "ICE [LowCodeGen]: VReg %O used before allocation in '%s' (loadAtom)" vr CodegenThread.CurrentCompileFuncName
            eprintfn "WARNING: VReg %O not allocated in loadAtom, allocating fallback" vr
            let loc = allocate ctx vr
            match loc with
            | InReg reg -> Instr(Mc.mov Reg.R0 reg)
            | InFReg freg ->
                System.Threading.Interlocked.Increment(&diagWave4MovqCrossDomain) |> ignore
                Instr(Masm.fBitsToReg Machine.Double Reg.R0 freg)
            | Stack offset ->
                spillLoad Reg.R0 offset
            | RematConst k -> Instr(movImmBest Reg.R0 k)
            | RematFrameAddr off -> Instr(Masm.lea Reg.R0 (Mem.at framePtr off))

let inline private loadAtomToWith nil instr move spill (ctx: AllocCtx) (atom: Atom) dest =
    match atom with
    | Lit n -> instr (movImmBest dest n)
    | Vreg vr ->
        match ctx.VRegLoc.TryGetValue(vr) with
        | true, InReg reg ->
            if reg = dest then nil
            else move dest reg
        | true, InFReg freg ->
            System.Threading.Interlocked.Increment(&diagWave4MovqCrossDomain) |> ignore
            instr (Masm.fBitsToReg Machine.Double dest freg)
        | true, Stack offset -> spill dest offset
        | true, RematConst k -> instr (movImmBest dest k)
        | true, RematFrameAddr off -> instr (Masm.lea dest (Mem.at framePtr off))
        | false, _ ->
            if not allowUnallocatedVRegFallback then
                failwithf "ICE [LowCodeGen]: VReg %O used before allocation in '%s' (loadAtomTo)" vr CodegenThread.CurrentCompileFuncName
            eprintfn "WARNING: VReg %O not allocated in loadAtomTo, allocating fallback" vr
            let loc = allocate ctx vr
            match loc with
            | InReg reg -> move dest reg
            | InFReg freg ->
                System.Threading.Interlocked.Increment(&diagWave4MovqCrossDomain) |> ignore
                instr (Masm.fBitsToReg Machine.Double dest freg)
            | Stack offset -> spill dest offset
            | RematConst k -> instr (movImmBest dest k)
            | RematFrameAddr off -> instr (Masm.lea dest (Mem.at framePtr off))

/// Load atom into a specific register.
let loadAtomTo ctx atom dest : S =
    loadAtomToWith Nil Instr (fun dst src -> Instr(Mc.mov dst src)) spillLoad ctx atom dest

/// Load a 64-bit IEEE-754 Double atom directly into `dstF` (avoiding GPR cross-domain bounces
/// whenever `atom` resides in an `InFReg` or `Stack` slot).
let private loadAtomToFReg (ctx: AllocCtx) (atom: Atom) (dstF: FReg) : S =
    match atom with
    | Lit bits ->
        System.Threading.Interlocked.Increment(&diagWave4MovqCrossDomain) |> ignore
        seqList [
            Instr(movImmBest Reg.R0 bits)
            Instr(Masm.regToFBits Machine.Double dstF Reg.R0)
        ]
    | Vreg vr ->
        match ctx.VRegLoc.TryGetValue(vr) with
        | true, InFReg freg ->
            if freg = dstF then Nil
            else Instr(Masm.fMov Machine.Double dstF freg)
        | true, Stack offset ->
            Instr(Masm.fLoad Machine.Double dstF (Mem.at framePtr offset))
        | true, InReg reg ->
            System.Threading.Interlocked.Increment(&diagWave4MovqCrossDomain) |> ignore
            Instr(Masm.regToFBits Machine.Double dstF reg)
        | true, RematConst bits ->
            System.Threading.Interlocked.Increment(&diagWave4MovqCrossDomain) |> ignore
            seqList [
                Instr(movImmBest Reg.R0 bits)
                Instr(Masm.regToFBits Machine.Double dstF Reg.R0)
            ]
        | true, RematFrameAddr off ->
            System.Threading.Interlocked.Increment(&diagWave4MovqCrossDomain) |> ignore
            seqList [
                Instr(Masm.lea Reg.R0 (Mem.at framePtr off))
                Instr(Masm.regToFBits Machine.Double dstF Reg.R0)
            ]
        | false, _ ->
            if not allowUnallocatedVRegFallback then
                failwithf "ICE [LowCodeGen]: VReg %O used before allocation in '%s' (loadAtomToFReg)" vr CodegenThread.CurrentCompileFuncName
            let loc = allocate ctx vr
            match loc with
            | InFReg freg -> if freg = dstF then Nil else Instr(Masm.fMov Machine.Double dstF freg)
            | Stack offset -> Instr(Masm.fLoad Machine.Double dstF (Mem.at framePtr offset))
            | InReg reg ->
                System.Threading.Interlocked.Increment(&diagWave4MovqCrossDomain) |> ignore
                Instr(Masm.regToFBits Machine.Double dstF reg)
            | RematConst bits ->
                seqList [ Instr(movImmBest Reg.R0 bits); Instr(Masm.regToFBits Machine.Double dstF Reg.R0) ]
            | RematFrameAddr off ->
                seqList [ Instr(Masm.lea Reg.R0 (Mem.at framePtr off)); Instr(Masm.regToFBits Machine.Double dstF Reg.R0) ]

/// Store 64-bit IEEE-754 Double value in `srcF` into `loc` without GPR bouncing when `loc` is FP/Stack.
let private storeFRegTo (loc: Location) (srcF: FReg) : S =
    match loc with
    | InFReg dstF ->
        if dstF = srcF then Nil
        else Instr(Masm.fMov Machine.Double dstF srcF)
    | Stack offset ->
        Instr(Masm.fStore Machine.Double (Mem.at framePtr offset) srcF)
    | InReg reg ->
        System.Threading.Interlocked.Increment(&diagWave4MovqCrossDomain) |> ignore
        Instr(Masm.fBitsToReg Machine.Double reg srcF)
    | RematConst _ | RematFrameAddr _ -> Nil

let private tryAtomInFReg (ctx: AllocCtx) (atom: Atom) : FReg option =
    match atom with
    | Vreg vr ->
        match ctx.VRegLoc.TryGetValue vr with
        | true, InFReg freg -> Some freg
        | _ -> None
    | Lit _ -> None

let private loadCallTargetTo (ctx: AllocCtx) (atom: Atom) (dest: Reg) : S =
    match atom with
    | Lit n -> MovAddrSlot(dest, n)
    | _ -> loadAtomTo ctx atom dest

let loadAtomToBytes (ctx: AllocCtx) (atom: Atom) (dest: Reg) =
    match loadAtomTo ctx atom dest with
    | Nil -> [||]
    | Instr bytes -> bytes
    | SpillLoad(reg, offset) -> spillLoadBytes reg offset
    | other -> failwithf "unexpected structured loadAtomTo result in raw fast path: %A" other

let private callArgSource (ctx: AllocCtx) (atom: Atom) =
    match atom with
    | Vreg vr ->
        match ctx.VRegLoc.TryGetValue vr with
        | true, InReg reg -> CallArgReg reg
        | _ -> CallArgAtom atom
    | Lit _ -> CallArgAtom atom

let private addArgMove (pending: ResizeArray<CallArgMove>) dest source =
    match source with
    | CallArgReg reg when reg = dest -> ()
    | _ -> pending.Add({ Dest = dest; Source = source })

// The managed and native argument banks both exclude R0. Emit readers
// before overwriting their sources, breaking each remaining cycle with R0.
let private emitArgMoves ctx (pending: ResizeArray<CallArgMove>) emit =
    while pending.Count > 0 do
        let mutable sources = 0
        for move in pending do
            match move.Source with
            | CallArgReg reg -> sources <- sources ||| (1 <<< int reg)
            | CallArgAtom _ -> ()
        let mutable i = 0
        while i < pending.Count && sources &&& (1 <<< int pending.[i].Dest) <> 0 do
            i <- i + 1
        if i < pending.Count then
            let move = pending.[i]
            match move.Source with
            | CallArgReg reg -> emit (Instr(Mc.mov move.Dest reg))
            | CallArgAtom atom -> emit (loadAtomTo ctx atom move.Dest)
            pending.RemoveAt i
        else
            // Every destination is a source; save one before rewriting it.
            let reg = pending.[0].Dest
            emit (Instr(Mc.mov Reg.R0 reg))
            for move in pending do
                match move.Source with
                | CallArgReg r when r = reg -> move.Source <- CallArgReg Reg.R0
                | _ -> ()

let private fCallArgSource (ctx: AllocCtx) (atom: Atom) =
    match atom with
    | Vreg vr ->
        match ctx.VRegLoc.TryGetValue vr with
        | true, InFReg freg -> FCallArgFReg freg
        | _ -> FCallArgAtom atom
    | Lit _ -> FCallArgAtom atom

let private addFArgMove (pending: ResizeArray<FCallArgMove>) dest source =
    match source with
    | FCallArgFReg freg when freg = dest -> ()
    | _ -> pending.Add({ Dest = dest; Source = source })

/// Parallel FP register transfer (all FP arg regs exclude F0, which serves as cycle-breaker).
let private emitFArgMoves ctx (pending: ResizeArray<FCallArgMove>) emit =
    while pending.Count > 0 do
        let mutable sources = 0
        for move in pending do
            match move.Source with
            | FCallArgFReg freg -> sources <- sources ||| (1 <<< int freg)
            | FCallArgAtom _ -> ()
        let mutable i = 0
        while i < pending.Count && sources &&& (1 <<< int pending.[i].Dest) <> 0 do
            i <- i + 1
        if i < pending.Count then
            let move = pending.[i]
            match move.Source with
            | FCallArgFReg freg -> emit (Instr(Masm.fMov Machine.Double move.Dest freg))
            | FCallArgAtom atom -> emit (loadAtomToFReg ctx atom move.Dest)
            pending.RemoveAt i
        else
            let freg = pending.[0].Dest
            emit (Instr(Masm.fMov Machine.Double FReg.F0 freg))
            for move in pending do
                match move.Source with
                | FCallArgFReg f when f = freg -> move.Source <- FCallArgFReg FReg.F0
                | _ -> ()

/// Store RAX to location
let storeTo (ctx: AllocCtx) (loc: Location) : S =
    match loc with
    | InReg reg ->
        if reg = Reg.R0 then Nil
        else Instr(Mc.mov reg Reg.R0)
    | InFReg freg ->
        System.Threading.Interlocked.Increment(&diagWave4MovqCrossDomain) |> ignore
        Instr(Masm.regToFBits Machine.Double freg Reg.R0)
    | Stack offset ->
        spillStore offset Reg.R0
    | RematConst _ | RematFrameAddr _ -> Nil

let private loadStackSlotToReg (offset: int) (dst: Reg) : S =
    spillLoad dst offset

let private storeRegToStackSlot (offset: int) (src: Reg) : S =
    spillStore offset src

let private directRegParamLoad (ctx: AllocCtx) (sig_: DirectCallSig) (pars: VReg list) =
    let stackStores = ResizeArray<S>()
    let gPending = ResizeArray<CallArgMove>()
    let fPending = ResizeArray<FCallArgMove>()
    let fToGpr = ResizeArray<S>()
    let gToFpr = ResizeArray<S>()
    let stackLoads = ResizeArray<S>()
    for (i, p) in List.indexed pars do
        match sig_.ArgLocs.[i] with
        | ArgGpr src ->
            // R1 is scratch: relocate the first parameter to R11; keep others in place where possible.
            let preferred = if src = Reg.R1 then Reg.R11 else src
            if ctx.LocalRaEnabled && not (ctx.VRegLoc.ContainsKey p) && List.contains preferred ctx.FreeRegs then
                ctx.FreeRegs <- preferred :: List.filter ((<>) preferred) ctx.FreeRegs
            let loc = allocate ctx p
            match loc with
            | Stack stackOffset ->
                stackStores.Add(storeRegToStackSlot stackOffset src)
            | InReg dest ->
                addArgMove gPending dest (CallArgReg src)
            | InFReg dstF ->
                System.Threading.Interlocked.Increment(&diagWave4MovqCrossDomain) |> ignore
                gToFpr.Add(Instr(Masm.regToFBits Machine.Double dstF src))
            | RematConst _ | RematFrameAddr _ -> ()
        | ArgFpr srcF ->
            if ctx.LocalRaEnabled && not (ctx.VRegLoc.ContainsKey p) && List.contains srcF ctx.FreeFRegs then
                ctx.FreeFRegs <- srcF :: List.filter ((<>) srcF) ctx.FreeFRegs
            let loc = allocate ctx p
            match loc with
            | Stack stackOffset ->
                stackStores.Add(Instr(Masm.fStore Machine.Double (Mem.at framePtr stackOffset) srcF))
            | InFReg dstF ->
                addFArgMove fPending dstF (FCallArgFReg srcF)
            | InReg dest ->
                System.Threading.Interlocked.Increment(&diagWave4MovqCrossDomain) |> ignore
                fToGpr.Add(Instr(Masm.fBitsToReg Machine.Double dest srcF))
            | RematConst _ | RematFrameAddr _ -> ()
        | ArgStack overflowIdx ->
            let offset = 16 + overflowIdx * 8
            let loc = allocate ctx p
            match loc with
            | InReg reg ->
                stackLoads.Add(Frame.loadSlot reg offset)
            | InFReg dstF ->
                stackLoads.Add(Instr(Masm.fLoad Machine.Double dstF (Mem.at framePtr offset)))
            | Stack stackOffset ->
                stackLoads.Add(seqList [ Frame.loadSlot Reg.R0 offset; storeTo ctx (Stack stackOffset) ])
            | RematConst _ | RematFrameAddr _ -> ()
    let items = ResizeArray<S>()
    for s in stackStores do items.Add s
    for s in gToFpr do items.Add s
    emitArgMoves ctx gPending items.Add
    for s in fToGpr do items.Add s
    emitFArgMoves ctx fPending items.Add
    for s in stackLoads do items.Add s
    items |> Seq.toList |> seqList

/// allocPtr := max(allocPtr, R1) (signed): context[AllocPtr] may be ahead of
/// the pinned register after a CPS builtin advanced it.
let private raiseAllocPtrToR1 () : S =
    Instr(Mc.select (CCmp(Machine.Gt, Machine.W64, Reg.R1, Rg allocPtrReg)) allocPtrReg Reg.R1 allocPtrReg)

/// Alignment padding of `bytes` (0, or 8 on x64 where pushes are 8 bytes) to
/// keep SP 16-aligned at a call: zero words pushed / released.
let private pushPadBytes (bytes: int) : byte[] =
    if bytes = 0 then [||] else pushWords (List.replicate (bytes / 8) (Imm 0L))

let private pushPad (bytes: int) : S = if bytes = 0 then Nil else Instr(pushPadBytes bytes)

/// Padding that makes `depthBytes` of pushed data 16-aligned at a call.
let private alignPadFor (depthBytes: int) = Js.Asm.Abi.callAlignPad depthBytes

let private storeImm32ToMemOffsetBest (baseReg: Reg) (offset: int) (value: int32) : S =
    if offset >= -128 && offset <= 127 then
        Instr(Mc.st32Imm baseReg (int (int8 offset)) (int64 value))
    else
        Instr(Mc.st32Imm baseReg offset (int64 value))

let private ensureGcHome (ctx: AllocCtx) (vr: VReg) =
    match ctx.GcHomes.TryGetValue(vr) with
    | true, offset -> offset
    | false, _ ->
        let offset = ctx.StackOffset
        ctx.StackOffset <- ctx.StackOffset - 8
        ctx.GcHomes.[vr] <- offset
        offset

let private currentRootVRegs (ctx: AllocCtx) =
    ctx.VRegLoc.Keys |> Seq.filter isRootReg |> Seq.toArray

let private buildGcStackMap (ctx: AllocCtx) (liveRoots: VReg array) =
    System.Threading.Interlocked.Increment(&diagGcStackMapsBuilt) |> ignore
    // Coalesced aliases in one physical register are one root. Publish
    // exactly one home and restore the relocated value only once.
    let mutable published = 0
    let rootHomes =
        liveRoots
        |> Array.choose (fun vr ->
            match ctx.VRegLoc.TryGetValue(vr) with
            | true, (InReg reg as loc) when isRootReg vr ->
                let bit = 1 <<< int reg
                if published &&& bit <> 0 then None
                else
                    published <- published ||| bit
                    Some(loc, ensureGcHome ctx vr)
            | true, (Stack offset as loc) when isRootReg vr -> Some(loc, offset)
            | _ -> None)

    let rootOffsets =
        rootHomes
        |> Array.map snd
        |> Array.distinct

    if rootOffsets.Length = 0 then
        { RootHomes = [||]
          BaseOffset = 0
          SlotCount = 0
          BitmapWords = [||]
          RootSlotCount = 0
          ArgsArea = ctx.ArgsAreaRoot }
    else
        let baseOffset = rootOffsets |> Array.max
        let minOffset = rootOffsets |> Array.min
        let slotCount = ((baseOffset - minOffset) / 8) + 1
        let bitmapWords = Array.zeroCreate<uint64> ((slotCount + 63) / 64)
        for offset in rootOffsets do
            let slotIndex = (baseOffset - offset) / 8
            let wordIndex = slotIndex / 64
            let bitIndex = slotIndex % 64
            bitmapWords.[wordIndex] <- bitmapWords.[wordIndex] ||| (1UL <<< bitIndex)
        ctx.GcStackMapCount <- ctx.GcStackMapCount + 1
        ctx.GcStackMapRootSlots <- ctx.GcStackMapRootSlots + rootOffsets.Length
        ctx.GcStackMapBitmapWords <- ctx.GcStackMapBitmapWords + bitmapWords.Length
        System.Threading.Interlocked.Increment(&diagGcStackMapFrames) |> ignore
        System.Threading.Interlocked.Add(&diagGcStackMapRootSlots, rootOffsets.Length) |> ignore
        System.Threading.Interlocked.Add(&diagGcStackMapBitmapWords, bitmapWords.Length) |> ignore
        atomicMax(&diagGcStackMapMaxRootSlots, rootOffsets.Length)
        atomicMax(&diagGcStackMapMaxBitmapWords, bitmapWords.Length)
        { RootHomes = rootHomes
          BaseOffset = baseOffset
          SlotCount = slotCount
          BitmapWords = bitmapWords
          RootSlotCount = rootOffsets.Length
          ArgsArea = ctx.ArgsAreaRoot }

let private formatRootMapDetails (ctx: AllocCtx) (liveRoots: VReg array) =
    let fmtLoc = function
        | InReg r -> sprintf "reg:%A" r
        | InFReg f -> sprintf "freg:%A" f
        | Stack off -> sprintf "stack:%d" off
        | RematConst k -> sprintf "remat-const:%d" k
        | RematFrameAddr off -> sprintf "remat-fp%+d" off
    liveRoots
    |> Array.truncate 24
    |> Array.map (fun vr ->
        let rootKind = isRootReg vr
        let loc =
            match ctx.VRegLoc.TryGetValue(vr) with
            | true, value -> fmtLoc value
            | false, _ -> "missing"
        sprintf "%O:%b:%s" vr rootKind loc)

/// Exact-root bitmap frame (root-frame kind -1), built at the stack top and
/// linked into RuntimeContext.GcRootSpillBase:
///   [0] prev  [8] -1  [16] framePtr  [24] baseOffset  [32] slotCount
///   [40] bitmap word count  [48 + 8i] bitmap word i
/// Its size is `Abi.pushSize` of its words (padding above the last word).
let private gcBitmapFrameHeaderWords = 6

/// Argument-area root frame: `[0] prev  [8] -2  [16] framePtr  [24] argument count`.
/// It tells the collector that the JS frame at `framePtr` re-reads what its caller
/// pushed - `this` at Frame.thisSlot and `argument count` values from
/// Frame.argSlot 0 upwards - and has it update those slots in place (gc_collect_minor,
/// root-frame kind -2). Four words: 32 bytes on every target.
let private gcArgsAreaFrameWords = 4
let private gcArgsAreaFrameBytes = 32

/// JIT-mode resolution of `Intrinsic.SymbolAddress` names (AOT code gets relocations instead).
let mutable private jitSymbolResolver : string -> int64 option = fun _ -> None
let setJitSymbolResolver (resolver: string -> int64 option) = jitSymbolResolver <- resolver
let getJitSymbolResolver () = jitSymbolResolver

let private hasGcTrampoline () =
    gcTrampolineAddr <> 0L
    || (CodegenThread.AotState |> Option.exists (fun a -> a.Options.GcTrampolineSymbol.IsSome))

let private hasHeapExhausted () =
    heapExhaustedAddr <> 0L
    || (CodegenThread.AotState |> Option.exists (fun a -> a.Options.HeapExhaustedSymbol.IsSome))

let private hasOldAlloc () =
    oldAllocAddr <> 0L
    || (CodegenThread.AotState |> Option.exists (fun a -> a.Options.OldAllocSymbol.IsSome))

let private emitGcTrampolineCall () =
    match CodegenThread.AotState |> Option.bind (fun a -> a.Options.GcTrampolineSymbol) with
    | Some sym -> CallExternalSym sym
    | None -> CallAddr gcTrampolineAddr

let private emitHeapExhaustedCall () =
    match CodegenThread.AotState |> Option.bind (fun a -> a.Options.HeapExhaustedSymbol) with
    | Some sym -> CallExternalSym sym
    | None -> CallAddr heapExhaustedAddr

/// A pre-built RangeError thrower the host does not define: not registered (JIT), or not mapped
/// to an external symbol (AOT), where a heap-exhausted handler stands in for it.
let private isUndefinedPrebuiltThrower (builtins: BuiltinRegistry) (name: string) =
    Array.contains name Js.QuoteLang.TypedPtr.PrebuiltRangeError.throwerNames
    && hasHeapExhausted ()
    && (match CodegenThread.AotState with
        | Some aot -> not (aot.Options.ExternalBuiltinSymbols.ContainsKey name)
        | None -> not (BuiltinRegistry.isRegistered builtins name))

let private emitOldAllocCall () =
    match CodegenThread.AotState |> Option.bind (fun a -> a.Options.OldAllocSymbol) with
    | Some sym -> CallExternalSym sym
    | None -> CallAddr oldAllocAddr

let private gcBitmapOnlyFrameBytesAlways (map: GcStackMap) =
    if map.RootSlotCount = 0 then 0
    else Js.Asm.Abi.pushSize (gcBitmapFrameHeaderWords + map.BitmapWords.Length)

let private gcBitmapOnlyFrameBytes (map: GcStackMap) =
    if (GcPolicy.current ()).SafepointMode = StaticStackMapTable then 0
    else gcBitmapOnlyFrameBytesAlways map

/// Bytes of root frames pushed at a safepoint with this map.
let private gcBitmapFrameBytes (map: GcStackMap) =
    if (GcPolicy.current ()).SafepointMode = StaticStackMapTable then 0
    else gcBitmapOnlyFrameBytes map + (if map.ArgsArea then gcArgsAreaFrameBytes else 0)

let private storeRootHomes (map: GcStackMap) =
    // Stack roots are normally their own homes and need no code. Build the
    // list backwards so that they cost no allocation either.
    let homes = map.RootHomes
    let mutable stores = []
    for i = homes.Length - 1 downto 0 do
        let loc, home = homes.[i]
        match loc with
        | InReg reg -> stores <- storeRegToStackSlot home reg :: stores
        | Stack offset when offset = home -> ()
        | Stack offset ->
            stores <- loadStackSlotToReg offset Reg.R2 :: storeRegToStackSlot home Reg.R2 :: stores
        | InFReg _ | RematConst _ | RematFrameAddr _ -> ()
    if stores.IsEmpty then Nil else seqList stores

let private reloadRootHomesExcept resultLoc (map: GcStackMap) =
    seqList [
        for loc, home in map.RootHomes do
            match loc with
            | InReg reg when ValueSome loc <> resultLoc -> yield loadStackSlotToReg home reg
            | _ -> ()
    ]

let private reloadRootHomes map = reloadRootHomesExcept ValueNone map

let private gcRootLeafCache (make: unit -> byte[]) =
    let cache = System.Collections.Concurrent.ConcurrentDictionary<Js.Asm.Target.Arch, Lazy<byte[]>>()
    fun () ->
        cache.GetOrAdd(
            Js.Asm.Target.current,
            fun _ -> lazy (make ())).Value

let private gcBitmap1FrameBytes () = Js.Asm.Abi.pushSize (gcBitmapFrameHeaderWords + 1)

/// Shared leaf: push an ArgsArea GC root frame (clobbers R0 on x64, R2 on all targets).
let private pushGcArgsAreaLeaf =
    gcRootLeafCache (fun () ->
        asmBytes (fun a ->
            if Js.Asm.Target.isX64 () then
                a.Emit(Mc.pop [Reg.R0])
            a.Emit(Mc.adjustSp (-gcArgsAreaFrameBytes))
            a.Emit(Frame.loadArgCountBytes Reg.R2)
            a.Emit(Mc.st64 Reg.SP 24 Reg.R2)
            a.Emit(Mc.st64 Reg.SP 16 framePtr)
            a.Emit(Mc.st64Imm Reg.SP 8 -2L)
            a.Emit(loadContextFieldBytes Reg.R2 Context.GcRootSpillBase)
            a.Emit(Mc.st64 Reg.SP 0 Reg.R2)
            a.Emit(Mc.mov Reg.R2 Reg.SP)
            a.Emit(storeContextFieldBytes Context.GcRootSpillBase Reg.R2)
            if Js.Asm.Target.isX64 () then
                a.Emit(Mc.jumpReg Reg.R0)))

/// Shared leaf: pop an ArgsArea GC root frame (clobbers R2 only).
let private popGcArgsAreaLeaf =
    gcRootLeafCache (fun () ->
        asmBytes (fun a ->
            if Js.Asm.Target.isX64 () then
                a.Emit(Mc.ld64 Reg.R2 Reg.SP 8)
                a.Emit(storeContextFieldBytes Context.GcRootSpillBase Reg.R2)
                a.Emit(Mc.pop [Reg.R2])
                a.Emit(Mc.adjustSp gcArgsAreaFrameBytes)
                a.Emit(Mc.jumpReg Reg.R2)
            else
                a.Emit(Mc.ld64 Reg.R2 Reg.SP 0)
                a.Emit(storeContextFieldBytes Context.GcRootSpillBase Reg.R2)
                a.Emit(Mc.adjustSp gcArgsAreaFrameBytes)))

/// Shared leaf: push a 1-word bitmap GC root frame (compact push-built header).
/// Inputs: R1 = bitmapWord0, R2 = (slotCount <<< 16) ||| ((-baseOffset) >>> 3).
/// Clobbers R0 (x64 retPC), R1, R2.
let private pushGcBitmap1Leaf =
    gcRootLeafCache (fun () ->
        let frameBytes = gcBitmap1FrameBytes ()
        asmBytes (fun a ->
            if Js.Asm.Target.isX64 () then
                a.Emit(Mc.pop [Reg.R0])
                a.Emit(pushWords [ Rg Reg.R1; Imm 1L ])
                a.Emit(Mc.mov Reg.R1 Reg.R2)
                a.Emit(Mc.shrImm Reg.R1 16)
                a.Emit(pushWords [ Rg Reg.R1 ])
                a.Emit(Mc.andImm Reg.R2 0xFFFF)
                a.Emit(Mc.shlImm Reg.R2 3)
                a.Emit(Mc.zero Reg.R1)
                a.Emit(Mc.sub Reg.R1 Reg.R2)
                a.Emit(loadContextFieldBytes Reg.R2 Context.GcRootSpillBase)
                a.Emit(pushWords [ Rg Reg.R1; Rg framePtr; Imm -1L; Rg Reg.R2 ])
                a.Emit(Mc.mov Reg.R2 Reg.SP)
                a.Emit(storeContextFieldBytes Context.GcRootSpillBase Reg.R2)
                a.Emit(Mc.jumpReg Reg.R0)
            else
                a.Emit(Mc.adjustSp (-frameBytes))
                a.Emit(Mc.st64 Reg.SP 48 Reg.R1)
                a.Emit(Mc.st64Imm Reg.SP 40 1L)
                a.Emit(Mc.mov Reg.R1 Reg.R2)
                a.Emit(Mc.shrImm Reg.R1 16)
                a.Emit(Mc.st64 Reg.SP 32 Reg.R1)
                a.Emit(Mc.andImm Reg.R2 0xFFFF)
                a.Emit(Mc.shlImm Reg.R2 3)
                a.Emit(Mc.zero Reg.R1)
                a.Emit(Mc.sub Reg.R1 Reg.R2)
                a.Emit(Mc.st64 Reg.SP 24 Reg.R1)
                a.Emit(Mc.st64 Reg.SP 16 framePtr)
                a.Emit(Mc.st64Imm Reg.SP 8 -1L)
                a.Emit(loadContextFieldBytes Reg.R2 Context.GcRootSpillBase)
                a.Emit(Mc.st64 Reg.SP 0 Reg.R2)
                a.Emit(Mc.mov Reg.R2 Reg.SP)
                a.Emit(storeContextFieldBytes Context.GcRootSpillBase Reg.R2)))

/// Shared leaf: pop a 1-word bitmap GC root frame (clobbers R2 only).
let private popGcBitmap1Leaf =
    gcRootLeafCache (fun () ->
        let frameBytes = gcBitmap1FrameBytes ()
        asmBytes (fun a ->
            if Js.Asm.Target.isX64 () then
                a.Emit(Mc.ld64 Reg.R2 Reg.SP 8)
                a.Emit(storeContextFieldBytes Context.GcRootSpillBase Reg.R2)
                a.Emit(Mc.pop [Reg.R2])
                a.Emit(Mc.adjustSp frameBytes)
                a.Emit(Mc.jumpReg Reg.R2)
            else
                a.Emit(Mc.ld64 Reg.R2 Reg.SP 0)
                a.Emit(storeContextFieldBytes Context.GcRootSpillBase Reg.R2)
                a.Emit(Mc.adjustSp frameBytes)))

let private canUseGcBitmap1Leaf (map: GcStackMap) =
    map.BitmapWords.Length = 1
    && map.SlotCount >= 0
    && map.SlotCount <= 64
    && map.BaseOffset <= 0
    && (-map.BaseOffset) % 8 = 0
    && ((-map.BaseOffset) >>> 3) <= 0xFFFF

let private canUseGcBitmapNLeaf (map: GcStackMap) =
    map.BitmapWords.Length >= 2
    && map.SlotCount >= 0
    && map.SlotCount <= 0xFFFF
    && map.BaseOffset <= 0
    && (-map.BaseOffset) % 8 = 0
    && ((-map.BaseOffset) >>> 3) <= 0xFFFF

/// Shared leaf: prepend the 6-word header onto `wordCount` bitmap words already pushed on stack.
/// Inputs: R1 = wordCount, R2 = (slotCount <<< 16) ||| ((-baseOffset) >>> 3).
/// Clobbers R0 (x64 retPC), R1, R2.
let private pushGcBitmapHeaderLeaf =
    gcRootLeafCache (fun () ->
        asmBytes (fun a ->
            if Js.Asm.Target.isX64 () then
                a.Emit(Mc.pop [Reg.R0])
                a.Emit(pushWords [ Rg Reg.R1 ])
                a.Emit(Mc.mov Reg.R1 Reg.R2)
                a.Emit(Mc.shrImm Reg.R1 16)
                a.Emit(pushWords [ Rg Reg.R1 ])
                a.Emit(Mc.andImm Reg.R2 0xFFFF)
                a.Emit(Mc.shlImm Reg.R2 3)
                a.Emit(Mc.zero Reg.R1)
                a.Emit(Mc.sub Reg.R1 Reg.R2)
                a.Emit(loadContextFieldBytes Reg.R2 Context.GcRootSpillBase)
                a.Emit(pushWords [ Rg Reg.R1; Rg framePtr; Imm -1L; Rg Reg.R2 ])
                a.Emit(Mc.mov Reg.R2 Reg.SP)
                a.Emit(storeContextFieldBytes Context.GcRootSpillBase Reg.R2)
                a.Emit(Mc.jumpReg Reg.R0)
            else
                a.Emit(Mc.adjustSp (-(Js.Asm.Abi.pushSize gcBitmapFrameHeaderWords)))
                a.Emit(Mc.st64 Reg.SP 40 Reg.R1)
                a.Emit(Mc.mov Reg.R1 Reg.R2)
                a.Emit(Mc.shrImm Reg.R1 16)
                a.Emit(Mc.st64 Reg.SP 32 Reg.R1)
                a.Emit(Mc.andImm Reg.R2 0xFFFF)
                a.Emit(Mc.shlImm Reg.R2 3)
                a.Emit(Mc.zero Reg.R1)
                a.Emit(Mc.sub Reg.R1 Reg.R2)
                a.Emit(Mc.st64 Reg.SP 24 Reg.R1)
                a.Emit(Mc.st64 Reg.SP 16 framePtr)
                a.Emit(Mc.st64Imm Reg.SP 8 -1L)
                a.Emit(loadContextFieldBytes Reg.R2 Context.GcRootSpillBase)
                a.Emit(Mc.st64 Reg.SP 0 Reg.R2)
                a.Emit(Mc.mov Reg.R2 Reg.SP)
                a.Emit(storeContextFieldBytes Context.GcRootSpillBase Reg.R2)))

/// Shared leaf: pop an N-word bitmap GC root frame (input: R1 = frameBytes, clobbers R2 only).
let private popGcBitmapNLeaf =
    gcRootLeafCache (fun () ->
        asmBytes (fun a ->
            if Js.Asm.Target.isX64 () then
                a.Emit(Mc.ld64 Reg.R2 Reg.SP 8)
                a.Emit(storeContextFieldBytes Context.GcRootSpillBase Reg.R2)
                a.Emit(Mc.pop [Reg.R2])
                a.Emit(Mc.add Reg.SP Reg.R1)
                a.Emit(Mc.jumpReg Reg.R2)
            else
                a.Emit(Mc.ld64 Reg.R2 Reg.SP 0)
                a.Emit(storeContextFieldBytes Context.GcRootSpillBase Reg.R2)
                a.Emit(Mc.add Reg.SP Reg.R1)))

/// Shared leaf: preemption-poll slow path (called after root frame is pushed).
/// Checks PreemptHandler, syncs AllocPtr, saves all allocatable regs (including R3, and LR on ARM64),
/// invokes PreemptHandler(framePtr, savedSp), restores regs and reloads AllocPtr.
let private preemptTrampolineLeaf =
    gcRootLeafCache (fun () ->
        let saved = allocatableRegs
        asmBytes (fun a ->
            let fin = a.NewLabel()
            a.Emit(loadContextFieldBytes Reg.R1 Context.PreemptHandler)
            a.Branch(Cond.CZero Reg.R1, fin, false)
            a.Emit(storeContextFieldBytes Context.AllocPtr allocPtrReg)
            if Js.Asm.Target.isArm64 () then
                a.Emit(Js.Asm.Arm64Asm.toBytes [| Js.Asm.Arm64Asm.stpX Js.Asm.Arm64Asm.PairMode.Pre Js.Asm.Arm64Asm.Regs.FP Js.Asm.Arm64Asm.Regs.LR 31 -16 |])
            elif Js.Asm.Target.isPpc () then
                a.Emit(Masm.enterFrame ())
            a.Emit(Mc.push saved)
            a.Emit(Mc.mov Reg.R3 Reg.SP)
            a.Emit(Mc.mov (Js.Asm.Abi.arg 0) framePtr)
            a.Emit(Mc.mov (Js.Asm.Abi.arg 1) Reg.R3)
            a.Emit(Mc.alignSp ())
            a.Emit(Masm.callReg Reg.R1)
            a.Emit(Mc.mov Reg.SP Reg.R3)
            a.Emit(Mc.pop saved)
            if Js.Asm.Target.isArm64 () then
                a.Emit(Js.Asm.Arm64Asm.toBytes [| Js.Asm.Arm64Asm.ldpX Js.Asm.Arm64Asm.PairMode.Post Js.Asm.Arm64Asm.Regs.FP Js.Asm.Arm64Asm.Regs.LR 31 16 |])
            elif Js.Asm.Target.isPpc () then
                a.Emit(Masm.leaveFrame ())
            a.Emit(loadContextFieldBytes allocPtrReg Context.AllocPtr)
            a.Bind fin))

let private pushGcArgsAreaRootFrame () : S =
    CallLeaf(pushGcArgsAreaLeaf ())

let private popGcArgsAreaRootFrame () : S =
    CallLeaf(popGcArgsAreaLeaf ())

let private pushGcArgsAreaRootFrameInline () : S =
    seqList [
        Instr(Mc.adjustSp -gcArgsAreaFrameBytes)
        Frame.loadArgCount Reg.R2
        Instr(Mc.st64 Reg.SP 24 Reg.R2)
        Instr(Mc.st64 Reg.SP 16 framePtr)
        Instr(Mc.st64Imm Reg.SP 8 -2L)
        loadContextField Reg.R2 Context.GcRootSpillBase
        Instr(Mc.st64 Reg.SP 0 Reg.R2)
        Instr(Mc.mov Reg.R2 Reg.SP)
        storeContextField Context.GcRootSpillBase Reg.R2
    ]

/// Inline variant that clobbers R2 only (preserves R0 and R1 for JS operator slow paths).
// Complete the link in a reserved word. The leaf preserves both JS
// operands in R0/R1 and never exposes a partially initialized frame.
let private linkBitmapLeaf =
    gcRootLeafCache (fun () ->
        let offset = if Js.Asm.Target.isX64 () then 8 else 0
        asmBytes (fun a ->
            a.Emit(loadContextFieldBytes Reg.R2 Context.GcRootSpillBase)
            a.Emit(Mc.st64 Reg.SP offset Reg.R2)
            a.Emit(Mc.lea Reg.R2 Reg.SP offset)
            a.Emit(storeContextFieldBytes Context.GcRootSpillBase Reg.R2)))

let private pushGcBitmapRootFrameInlineAlways (map: GcStackMap) =
    let frameBytes = gcBitmapOnlyFrameBytesAlways map
    seqList [
        if map.ArgsArea then yield (pushGcArgsAreaRootFrameInline ())
        if frameBytes <> 0 then
            let shared = RoutineScope.Intern.IsSome
            if not shared then yield loadContextField Reg.R2 Context.GcRootSpillBase
            yield Instr(pushWords [
                for i = map.BitmapWords.Length - 1 downto 0 do
                    yield Imm(int64 map.BitmapWords.[i])
                yield Imm(int64 map.BitmapWords.Length)
                yield Imm(int64 map.SlotCount)
                yield Imm(int64 map.BaseOffset)
                yield Rg framePtr
                yield Imm -1L
                yield Rg Reg.R2 ])
            if shared then yield CallLeaf(linkBitmapLeaf ())
            else
                yield Instr(Mc.mov Reg.R2 Reg.SP)
                yield storeContextField Context.GcRootSpillBase Reg.R2
    ]

let private pushGcBitmapRootFrameInline (map: GcStackMap) =
    if (GcPolicy.current ()).SafepointMode = StaticStackMapTable then Nil
    else pushGcBitmapRootFrameInlineAlways map

/// Push an explicit bitmap root frame unconditionally (ignoring SafepointMode).
/// Required for `pushCatchSavedRegs`: handler stack homes are live only for the
/// catch handler and are not covered by a call-site static stack map during
/// arbitrary collections inside the `try` block.
let private pushGcBitmapRootFrameAlways (map: GcStackMap) =
    if RoutineScope.Intern.IsSome then pushGcBitmapRootFrameInlineAlways map
    else
        let frameBytes = gcBitmapOnlyFrameBytesAlways map
        seqList [
            // The argument-area frame goes first (deeper), the bitmap frame links to it.
            if map.ArgsArea then yield (pushGcArgsAreaRootFrame ())
            if frameBytes <> 0 then
                if canUseGcBitmap1Leaf map then
                    let packed = (int64 map.SlotCount <<< 16) ||| (int64 ((-map.BaseOffset) >>> 3))
                    yield Instr(movImmBest Reg.R1 (int64 map.BitmapWords.[0]))
                    yield Instr(movImmBest Reg.R2 packed)
                    yield CallLeaf(pushGcBitmap1Leaf ())
                elif canUseGcBitmapNLeaf map then
                    let packed = (int64 map.SlotCount <<< 16) ||| (int64 ((-map.BaseOffset) >>> 3))
                    yield Instr(pushWords [
                        for i = map.BitmapWords.Length - 1 downto 0 do
                            yield Imm(int64 map.BitmapWords.[i]) ])
                    yield Instr(movImmBest Reg.R1 (int64 map.BitmapWords.Length))
                    yield Instr(movImmBest Reg.R2 packed)
                    yield CallLeaf(pushGcBitmapHeaderLeaf ())
                else
                    // One batch of words, last listed at [SP] (see the layout above).
                    yield loadContextField Reg.R2 Context.GcRootSpillBase
                    yield Instr(pushWords [
                        for i = map.BitmapWords.Length - 1 downto 0 do
                            yield Imm(int64 map.BitmapWords.[i])
                        yield Imm(int64 map.BitmapWords.Length)
                        yield Imm(int64 map.SlotCount)
                        yield Imm(int64 map.BaseOffset)
                        yield Rg framePtr
                        yield Imm -1L
                        yield Rg Reg.R2 ])
                    yield Instr(Mc.mov Reg.R2 Reg.SP)
                    yield storeContextField Context.GcRootSpillBase Reg.R2
        ]

let private pushGcBitmapRootFrame (map: GcStackMap) =
    if (GcPolicy.current ()).SafepointMode = StaticStackMapTable then Nil
    else pushGcBitmapRootFrameAlways map

let private popGcBitmapRootFrameAlways (map: GcStackMap) =
    let frameBytes = gcBitmapOnlyFrameBytesAlways map
    seqList [
        if frameBytes <> 0 then
            if canUseGcBitmap1Leaf map then
                yield CallLeaf(popGcBitmap1Leaf ())
            elif canUseGcBitmapNLeaf map then
                yield Instr(movImmBest Reg.R1 (int64 frameBytes))
                yield CallLeaf(popGcBitmapNLeaf ())
            else
                yield Instr(Mc.ld64 Reg.R2 Reg.SP 0)
                yield storeContextField Context.GcRootSpillBase Reg.R2
                yield Instr(Mc.adjustSp frameBytes)
        if map.ArgsArea then yield (popGcArgsAreaRootFrame ())
    ]

let private popGcBitmapRootFrame (map: GcStackMap) =
    if (GcPolicy.current ()).SafepointMode = StaticStackMapTable then
        Nil
    else
        popGcBitmapRootFrameAlways map

let private emptyGcStackMap (ctx: AllocCtx) : GcStackMap =
    { RootHomes = [||]
      BaseOffset = 0
      SlotCount = 0
      BitmapWords = [||]
      RootSlotCount = 0
      ArgsArea = ctx.ArgsAreaRoot }

let private recordSafepointMap (map: GcStackMap) : int option =
    match CodegenThread.AotState with
    | Some aot ->
        let id = aot.NextSafepointId
        aot.NextSafepointId <- id + 1
        let fnName =
            let cur = CodegenThread.CurrentCompileFuncName
            if System.String.IsNullOrEmpty cur then "<runtime>" else cur
        aot.Safepoints.Add({ Id = id; FuncName = fnName; Map = map })
        Some id
    | None ->
        match CodegenThread.JitSafepoints with
        | Some js ->
            let id = js.NextSafepointId
            js.NextSafepointId <- id + 1
            let fnName =
                let cur = CodegenThread.CurrentCompileFuncName
                if System.String.IsNullOrEmpty cur then "<runtime>" else cur
            js.Safepoints.Add({ Id = id; FuncName = fnName; Map = map })
            Some id
        | None -> None

let private maybeSafepointMark (map: GcStackMap) : S =
    match recordSafepointMap map with
    | Some id -> SafepointMark id
    | None -> Nil

let private maybeCallSafepointMark (ctx: AllocCtx) (maySafepoint: bool) (mapOpt: GcStackMap option) : S =
    if not maySafepoint then Nil
    else maybeSafepointMark (defaultArg mapOpt (emptyGcStackMap ctx))

/// The node the code generator is compiling (SafepointRootTable.KeyOf), set by
/// the linear loops before each node.
[<AbstractClass; Sealed>]
type private SafepointThread =
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private key: (VReg * Expr) option
    static member CurrentKey with get () = SafepointThread.key and set v = SafepointThread.key <- v

let private noteSafepointNode (node: Expr) =
    SafepointThread.CurrentKey <- SafepointRootTable.KeyOf node

/// Safepoints that found no pre-computed root set (JS_GC_ROOT_TRACE_FUNC prints them).
let mutable private diagSafepointRootMisses = 0

let private consumeAllocSafepointStackMap (ctx: AllocCtx) (kind: string) =
    ctx.NextAllocSafepoint <- ctx.NextAllocSafepoint + 1
    let liveRoots =
        match ctx.AllocSafepointRoots.TryFind SafepointThread.CurrentKey with
        | Some roots -> roots
        | None ->
            System.Threading.Interlocked.Increment(&diagSafepointRootMisses) |> ignore
            if shouldTraceGcRoots () then
                eprintfn "[gc-root-trace] func=%s kind=%s MISS (no pre-computed roots; all current roots used)" CodegenThread.CurrentCompileFuncName kind
            currentRootVRegs ctx
    let map = buildGcStackMap ctx liveRoots
    if shouldTraceGcRoots () then
        eprintfn "[gc-root-trace] func=%s kind=%s ap=%d liveRoots=%d stackRootSlots=%d bitmapWords=%d base=%d slots=%d sampleLive=%A"
            CodegenThread.CurrentCompileFuncName
            kind
            ctx.NextAllocSafepoint
            liveRoots.Length
            map.RootSlotCount
            map.BitmapWords.Length
            map.BaseOffset
            map.SlotCount
            (liveRoots |> Array.truncate 24)
        eprintfn "[gc-root-trace] func=%s kind=%s ap=%d rootDetails=%s"
            CodegenThread.CurrentCompileFuncName
            kind
            ctx.NextAllocSafepoint
            (formatRootMapDetails ctx liveRoots |> String.concat "; ")
    map

let private consumeCallSafepointStackMap (ctx: AllocCtx) (kind: string) =
    ctx.NextJsCallSafepoint <- ctx.NextJsCallSafepoint + 1
    let found, liveRoots =
        match ctx.JsCallSafepointRoots.TryFind SafepointThread.CurrentKey with
        | Some roots -> true, roots
        | None ->
            System.Threading.Interlocked.Increment(&diagSafepointRootMisses) |> ignore
            false, currentRootVRegs ctx
    let map = buildGcStackMap ctx liveRoots
    if shouldTraceGcRoots () then
        let sample = sprintf "%A" (liveRoots |> Array.truncate 24)
        eprintfn "%s" $"[gc-root-trace] func={CodegenThread.CurrentCompileFuncName} kind={kind} ap={ctx.NextJsCallSafepoint} found={found} liveRoots={liveRoots.Length} stackRootSlots={map.RootSlotCount} bitmapWords={map.BitmapWords.Length} base={map.BaseOffset} slots={map.SlotCount} sampleLive={sample}"
        eprintfn "[gc-root-trace] func=%s kind=%s ap=%d rootDetails=%s"
            CodegenThread.CurrentCompileFuncName
            kind
            ctx.NextJsCallSafepoint
            (formatRootMapDetails ctx liveRoots |> String.concat "; ")
    map

// ---------------------------------------------------------------------------
// try / catch and the collector
//
// A try saves the allocatable registers on the stack and its handler pops them:
// the handler runs with the register contents of the try's entry. Two things went
// wrong when a collection ran inside the try:
//   - the saved copies were raw stack words, so a register that held a reference
//     came back pointing at the object's old address;
//   - a throw abandons the frames between the thrower and the handler together
//     with the GC root frames they had pushed, and the context's root-frame chain
//     still pointed at them: the next collection walked dead stack.
// The saved registers are a root frame of their own. A second bitmap frame,
// when needed, covers live stack homes that the handler will read. Layout,
// from the try's entry (higher addresses first):
//     [saved allocatable registers: one Masm.push]      <- reg 0 is the saved frame's base
//     [pad, catchRootPad () bytes: 8 on x64, 0 on AArch64]
//     [saved-register root frame, 7 words: one push]
//     [optional stack-home root frame, variable size]
//     [alignment pad, when needed]
//     [saved-register frame SP, 1 word]                  <- bookmark
//     [catch frame, CatchFrame.size ()]
// Every group is a whole number of stack granules, and the total from the try's
// entry to the catch frame's base is a multiple of 16.
// The collector updates the saved copies and stack homes in place. Leaving
// the try restores RSP from the bookmark, unlinks the saved-register frame
// (which also drops the stack-home frame), and restores the seven registers.
// ---------------------------------------------------------------------------

let private catchRootFrameWords = 7
let private catchSavedRegsBytes () = Js.Asm.Abi.pushSize allocatableRegs.Length
/// Pad between the saved registers and their root frame so that saved registers,
/// pad, root frame and catch frame together are a multiple of 16 bytes.
let private catchRootPad () =
    let used = catchSavedRegsBytes () + Js.Asm.Abi.pushSize catchRootFrameWords + CatchFrame.size ()
    (16 - used % 16) % 16
let private restoreCatchSavedRegs () : S list = [ Instr(Mc.pop allocatableRegs) ]
/// Bit i: allocatableRegs.[i] holds a root live at the try's entry. VRegLoc
/// also contains values from earlier bindings; those registers may now hold
/// non-roots, so their kinds cannot determine the saved-register bitmap.
let private catchSavedRegsRootBitmap (ctx: AllocCtx) (liveAtEntry: LiveRegSet) : uint64 =
    let mutable bits = 0UL
    for vr in typedLiveRegs ctx.LiveRegisters liveAtEntry do
        if isRootReg vr then
            match ctx.VRegLoc.TryGetValue vr with
            | true, InReg reg ->
                match List.tryFindIndex (fun r -> r = reg) allocatableRegs with
                | Some i -> bits <- bits ||| (1UL <<< i)
                | None -> ()
            | _ -> ()
    if shouldTraceGcRoots () then
        eprintfn "[gc-root-trace] func=%s kind=try-saved-regs bitmap=0x%X regs=%s"
            CodegenThread.CurrentCompileFuncName bits
            (liveAtEntry
             |> typedLiveRegs ctx.LiveRegisters
             |> Seq.choose (fun vr ->
                match ctx.VRegLoc.TryGetValue vr with
                | true, InReg reg ->
                    Some (sprintf "%O:%A:root=%b" vr reg (isRootReg vr))
                | _ -> None)
             |> String.concat " ")
    bits

/// VRegs that are live in a catch handler but not yet allocated at the `try`
/// entry are defined inside the `try` body. Pin them to dedicated stack slots
/// so `restoreCatchSavedRegs` on unwind cannot overwrite them with stale
/// `try`-entry register values. Root slots in `ForceStackVRegs` are initialized
/// once in the function prologue (never on every entry to a `try` inside a loop).
let private ensureCatchBodyDefinedVRegsOnStack (ctx: AllocCtx) (handlerLive: LiveRegSet) : S =
    for v in typedLiveRegs ctx.LiveRegisters handlerLive do
        match ctx.VRegLoc.TryGetValue v with
        | false, _ ->
            let off = ctx.StackOffset
            ctx.StackOffset <- off - 8
            ctx.VRegLoc.[v] <- Stack off
            noteLocBinding ctx (Stack off)
            ctx.ReleaseProtected.Add v |> ignore
            ctx.ForceStackVRegs.Add v |> ignore
        | true, Stack _ when ctx.ForceStackVRegs.Contains v ->
            ctx.ReleaseProtected.Add v |> ignore
        | _ -> ()
    Nil

let private initForceStackRootSlots (ctx: AllocCtx) : S =
    if ctx.ZeroDeadRefSlots || ctx.ForceStackVRegs.Count = 0 then Nil
    else
        let rootSlots =
            [ for v in ctx.ForceStackVRegs do
                if isRootReg v then
                    match ctx.VRegLoc.TryGetValue v with
                    | true, Stack off -> yield off
                    | _ -> () ]
            |> List.distinct
        if rootSlots.IsEmpty then Nil
        else
            seqList [
                yield Instr(Mc.movImm Reg.R2 3L)
                for off in rootSlots do
                    yield storeRegToStackSlot off Reg.R2
            ]

/// Save the allocatable registers and link root frames for the saved copies
/// and for stack homes needed by the handler. The bitmap of stack homes must
/// come from the values live at try entry, not all historical VRegLoc entries.
let private pushCatchSavedRegs (ctx: AllocCtx) (liveAtEntry: LiveRegSet) : S list =
    let bitmap = catchSavedRegsRootBitmap ctx liveAtEntry
    let stackRoots =
        liveAtEntry
        |> typedLiveRegs ctx.LiveRegisters
        |> Seq.filter (fun vr ->
            isRootReg vr &&
            match ctx.VRegLoc.TryGetValue vr with
            | true, Stack _ -> true
            | _ -> false)
        |> Seq.toArray
    let stackMap = buildGcStackMap ctx stackRoots
    let stackMap = { stackMap with ArgsArea = false }
    let stackFrameBytes = gcBitmapOnlyFrameBytesAlways stackMap
    // The saved registers, their root frame and the catch frame are 16-byte
    // aligned together; the bookmark and the optional bitmap frame keep that.
    let bookmarkPad = Js.Asm.Abi.callAlignPad (stackFrameBytes + Js.Asm.Abi.pushSize 1)
    let n = allocatableRegs.Length
    [ yield Instr(Mc.push allocatableRegs)
      if catchRootPad () > 0 then yield Instr(Mc.adjustSp (-(catchRootPad ())))
      // base = address of the first saved register (slot i at base - 8i)
      yield Instr(Mc.lea Reg.R2 Reg.SP (catchRootPad () + 8 * (n - 1)))
      yield loadContextField Reg.R1 Context.GcRootSpillBase
      yield Instr(pushWords [ Imm(int64 bitmap); Imm 1L; Imm(int64 n); Imm 0L; Rg Reg.R2; Imm -1L; Rg Reg.R1 ])
      yield Instr(Mc.mov Reg.R2 Reg.SP)
      yield storeContextField Context.GcRootSpillBase Reg.R2
      // pushGcBitmapRootFrameAlways may clobber R0 on x64; recover the saved-register
      // root frame's address afterwards from SP + stackFrameBytes.
      if stackFrameBytes <> 0 then yield pushGcBitmapRootFrameAlways stackMap
      yield Instr(if stackFrameBytes <> 0 then Mc.lea Reg.R0 Reg.SP stackFrameBytes else Mc.mov Reg.R0 Reg.SP)
      if bookmarkPad > 0 then yield Instr(pushWords (List.replicate (bookmarkPad / 8) (Imm 0L)))
      yield Instr(Mc.push [Reg.R0]) ]

/// SP is at the bookmark: restore the saved-register frame, then restore the
/// root-frame chain and drop that frame and its pad. SP ends at saved registers.
let private unlinkCatchRootFrame () : S list =
    [ Instr(Mc.ld64 Reg.R2 Reg.SP 0)
      Instr(Mc.mov Reg.SP Reg.R2)
      Instr(Mc.ld64 Reg.R2 Reg.SP 0)
      storeContextField Context.GcRootSpillBase Reg.R2
      Instr(Mc.zero Reg.R2)
      storeContextField Context.GcRootSpillCount Reg.R2
      Instr(Mc.adjustSp (Js.Asm.Abi.pushSize catchRootFrameWords + catchRootPad ())) ]

/// Reserve a catch frame at the stack top and link it into the handler chain,
/// with the handler at `handlerLabel`. Clobbers R1, R2.
let private linkCatchFrame (handlerLabel: string) : S list =
    let exnChainOffset = Context.ExceptionHandlerChain
    [ Instr(CatchFrame.reserveBytes ())
      loadContextField Reg.R2 exnChainOffset
      CatchFrame.storeAtStackTop CatchFrame.prevSlot Reg.R2
      LeaLabel(Reg.R1, handlerLabel)
      CatchFrame.storeAtStackTop CatchFrame.handlerSlot Reg.R1
      CatchFrame.storeAtStackTop CatchFrame.savedFramePtrSlot framePtr
      Instr(Mc.mov Reg.R2 Reg.SP)
      storeContextField exnChainOffset Reg.R2 ]

/// SP at a catch frame: unlink it from the handler chain and release it. Clobbers R2.
let private unlinkCatchFrame () : S list =
    [ CatchFrame.loadFrom Reg.R2 Reg.SP CatchFrame.prevSlot
      storeContextField Context.ExceptionHandlerChain Reg.R2
      Instr(CatchFrame.releaseBytes ()) ]

/// Atomically increment the 64-bit counter at `addr` (diagnostics). Preserves
/// every register.
let private atomicIncQwordBytes (addr: uint64) : byte[] =
    Array.concat [
        Mc.push [ Reg.R1; Reg.R2; Reg.R6 ]
        Mc.movImmFixed Reg.R1 addr
        Mc.movImm Reg.R2 1L
        Js.Asm.Masm.atomicRmw AAdd Js.Asm.Machine.W64 Reg.R6 (Mem.at Reg.R1 0) Reg.R2
        Mc.pop [ Reg.R1; Reg.R2; Reg.R6 ]
    ]

let private packTwoU32ForTarget (word0: uint32) (word4: uint32) : uint64 =
    if Js.Asm.Target.isBigEndian () then
        ((uint64 word0) <<< 32) ||| (uint64 word4)
    else
        (uint64 word0) ||| ((uint64 word4) <<< 32)

/// The stores that fill a heap record allocated at RDX (after the allocation check): header,
/// the word at +4, then the operands.
let private heapRecordInitCode (ctx: AllocCtx) (record: HeapRecord) (elems: Atom list) : S list =
    let _, header, word4, width = heapRecordLayout record elems.Length
    let packedHeader = packTwoU32ForTarget (uint32 header) (uint32 word4)
    seqList [
        Instr(Mc.mov Reg.R2 allocPtrReg)
        Instr(Mc.movImmFixed Reg.R0 packedHeader)
        Instr(Mc.st64 Reg.R2 0 Reg.R0)
    ]
    :: (if width = 1 then
            [ let mutable offset = heapRecordDataOffset
              let mutable rest = elems
              while not rest.IsEmpty do
                  match rest with
                  | Lit a :: Lit b :: Lit c :: Lit d :: tail ->
                      let word =
                          if Js.Asm.Target.isBigEndian () then
                              (int (byte a) <<< 24) ||| (int (byte b) <<< 16) ||| (int (byte c) <<< 8) ||| int (byte d)
                          else
                              int (byte a) ||| (int (byte b) <<< 8) ||| (int (byte c) <<< 16) ||| (int (byte d) <<< 24)
                      yield storeImm32ToMemOffsetBest Reg.R2 offset word
                      offset <- offset + 4
                      rest <- tail
                  | elem :: tail ->
                      yield loadAtomTo ctx elem Reg.R1
                      yield Instr(Masm.alu Add Machine.W64 Reg.R0 Reg.R2 (Imm(int64 offset)))
                      yield Instr(Mc.st8 Reg.R0 0 Reg.R1)
                      offset <- offset + 1
                      rest <- tail
                  | [] -> () ]
        else
            elems |> List.mapi (fun i elem ->
                let offset = heapRecordDataOffset + i * 4
                match elem with
                | Lit n -> storeImm32ToMemOffsetBest Reg.R2 offset (int32 n)
                | _ ->
                    let store =
                        if offset <= 127 then Mc.st32 Reg.R2 (int (int8 offset)) Reg.R1
                        else Mc.st32 Reg.R2 offset Reg.R1
                    seqList [ loadAtomTo ctx elem Reg.R1; Instr store ]))

/// Initialize a freshly bump-allocated small JS array's header word (+0) and
/// explicit Smi-tagged capacity word (+4). Both `length` and `capacity` are
/// required so +4 capacity can never be omitted or left zero.
let private emitFreshJsArrayHeader (baseReg: Reg) (length: int) (capacity: int) : S =
    let packedHeader = packTwoU32ForTarget (uint32 (smallArrayHeader length)) (uint32 (smiBits capacity))
    seqList [
        Instr(Mc.movImmFixed Reg.R0 packedHeader)
        Instr(Mc.st64 baseReg jsArrayHeaderOffset Reg.R0)
    ]

/// The stores that fill a small JS array allocated at RDX (after the allocation check):
/// header, capacity Smi at +4, then the elements.
let private smallArrayInitCode (ctx: AllocCtx) (elems: Atom list) : S list =
    let cap = smallArrayCapacity elems.Length
    [ yield seqList [
          Instr(Mc.mov Reg.R2 allocPtrReg)
          emitFreshJsArrayHeader Reg.R2 elems.Length cap
      ]
      for i = 0 to elems.Length - 1 do
          yield seqList [
              loadAtomTo ctx elems.[i] Reg.R1
              Instr(Mc.st32 Reg.R2 (jsArrayElementsOffset + i * 4) Reg.R1)
          ] ]

/// Advance the bump pointer, optionally sync it to Context.AllocPtr, convert RDX to a
/// compressed heap reference, and store into `loc`.
let private finishInlineHeapAllocCode (ctx: AllocCtx) (loc: Location) (allocationBytes: int) (syncAllocPtr: bool) : S =
    seqList [
        yield Instr(Mc.addImm allocPtrReg (int allocationBytes))
        if syncAllocPtr then yield (Context.syncAllocPtr ())
        yield Instr(Masm.alu Sub Machine.W64 Reg.R0 Reg.R2 (Rg heapBaseReg))
        yield storeTo ctx loc
    ]

/// After the collection of an inline allocation of constant size: a block larger than
/// nurseryPostCollectionFitBytes is checked against the real end of the nursery (the limit checked
/// before is lower: the reserve, or the stress limit), RCX and RDX clobbered.
let private allocationRecheckNeeded (allocationBytes: int) =
    allocationBytes > nurseryPostCollectionFitBytes && hasHeapExhausted ()

let private allocationRecheckAfterCollection (allocationBytes: int) (lblOk: string) (lblFull: string) : S =
    if allocationRecheckNeeded allocationBytes then
        seqList [
            Instr(Masm.alu Add Machine.W64 Reg.R1 allocPtrReg (Imm(int64 allocationBytes)))
            loadContextField Reg.R2 Context.YoungFromBase
            Instr(Mc.sub Reg.R1 Reg.R2)
            loadContextField Reg.R2 Context.YoungSize
            Br(Cond.CLess(Reg.R1, Reg.R2), lblOk, lblFull)
        ]
    else
        Goto lblOk

/// An inline allocation of constant size that does not fit even an empty nursery: the process
/// ends with the heap-exhausted message (nothing has been written).
let private allocationDoesNotFitNursery (lblOk: string) : S =
    if hasHeapExhausted () then
        seqList [
            Instr(Mc.alignSp ())
            Instr(pushWords [ Imm 2L; Imm 2L ])
            emitHeapExhaustedCall ()
            Goto lblOk
        ]
    else
        Goto lblOk

let private structuredGcCheckForAllocation (ctx: AllocCtx) (callerSavedRegs: Reg list) (allocationBytes: int) : S =
    if not (hasGcTrampoline ()) then
        Nil
    else
        let gcPolicy = GcPolicy.current ()
        System.Threading.Interlocked.Increment(&gcCheckCount) |> ignore
        let lblGcCheck = freshGuardLabel "gc_alloc_c"
        let lblGcTrig = freshGuardLabel "gc_alloc_trig"
        let lblGcOk = freshGuardLabel "gc_alloc_ok"
        let lblGcFull = freshGuardLabel "gc_alloc_full"
        let stackMap = consumeAllocSafepointStackMap ctx "jit-inline-alloc"
        let saves =
            [ Instr(Mc.push (Reg.R3 :: callerSavedRegs)) ]
        seqList [
            if not gcPolicy.StressCollect then
                yield Instr(Masm.alu Add Machine.W64 Reg.R1 allocPtrReg (Imm(int64 allocationBytes)))
                yield loadContextField Reg.R2 Context.AllocEnd
            yield LabelBlock [
                if gcPolicy.StressCollect then
                    yield (lblGcCheck, Goto lblGcTrig)
                else
                    yield (lblGcCheck, Br(Cond.CLess(Reg.R1, Reg.R2), lblGcOk, lblGcTrig))
                yield (lblGcTrig, seqList [
                    yield (Context.syncAllocPtr ())
                    yield! saves
                    yield storeRootHomes stackMap
                    yield pushGcBitmapRootFrame stackMap
                    yield Instr(Mc.mov Reg.R3 Reg.SP)
                    yield Instr(Mc.mov (Js.Asm.Abi.arg 0) framePtr)
                    yield Instr(Mc.mov (Js.Asm.Abi.arg 1) Reg.R3)
                    yield Instr(Mc.alignSp ())
                    yield emitGcTrampolineCall ()
                    yield maybeSafepointMark stackMap
                    yield Instr(Mc.mov Reg.SP Reg.R3)
                    yield popGcBitmapRootFrame stackMap
                    yield Instr(Mc.pop (Reg.R3 :: callerSavedRegs))
                    yield reloadRootHomes stackMap
                    yield (Context.reloadAllocPtr ())
                    yield allocationRecheckAfterCollection allocationBytes lblGcOk lblGcFull
                ])
                if allocationRecheckNeeded allocationBytes then
                    yield (lblGcFull, allocationDoesNotFitNursery lblGcOk)
                yield (lblGcOk, Nil)
            ]
        ]

let private tryCoalesceCopy (ctx: AllocCtx) (dst: VReg) (src: VReg) : bool =
    let bindCount v =
        match ctx.VRegBindCounts.TryGetValue(v) with
        | true, count -> count
        | false, _ -> 0
    if dst = src then
        match ctx.VRegLoc.TryGetValue(src) with
        | true, _ ->
            if ctx.KnownAllocPtrs.Contains src then ctx.KnownAllocPtrs.Add dst |> ignore
            else ctx.KnownAllocPtrs.Remove dst |> ignore
            if ctx.KnownFreshHeapRefs.Contains src then ctx.KnownFreshHeapRefs.Add dst |> ignore
            else ctx.KnownFreshHeapRefs.Remove dst |> ignore
            if ctx.KnownYoungHeapRefs.Contains src then ctx.KnownYoungHeapRefs.Add dst |> ignore
            else ctx.KnownYoungHeapRefs.Remove dst |> ignore
            true
        | false, _ -> false
    elif bindCount dst <> 1 || bindCount src > 1 then
        false
    elif ctx.VRegLoc.ContainsKey dst then
        // A separately emitted predecessor or successor already uses that home.
        false
    else
        match ctx.VRegLoc.TryGetValue(src) with
        // Extending a colored home's lifetime to that of a different vreg
        // invalidates its interference proof (including for root aliases).
        | true, Stack _ when ctx.SpillColors |> Option.exists (fun plan -> plan.Colors.ContainsKey src) -> false
        | true, ((InReg _ | InFReg _) as loc) when ctx.SpillColors.IsSome && ctx.LocUsers.[loc] > 1 -> false
        | true, (InReg _ | InFReg _) when ctx.ForceStackVRegs.Contains dst -> false
        | true, (InFReg _) when not (ctx.DoubleFloatVRegs.Contains dst) -> false
        | true, (InReg _) when ctx.DoubleFloatVRegs.Contains dst && not ctx.AllocatableFRegs.IsEmpty -> false
        | true, loc ->
            ctx.VRegLoc.[dst] <- loc
            noteLocBinding ctx loc
            match ctx.SpillColors, loc with
            | Some plan, (InReg _ | InFReg _) -> plan.RegisterBindings.Add dst |> ignore
            | _ -> ()
            if ctx.KnownAllocPtrs.Contains src then ctx.KnownAllocPtrs.Add dst |> ignore
            else ctx.KnownAllocPtrs.Remove dst |> ignore
            if ctx.KnownFreshHeapRefs.Contains src then ctx.KnownFreshHeapRefs.Add dst |> ignore
            else ctx.KnownFreshHeapRefs.Remove dst |> ignore
            if ctx.KnownYoungHeapRefs.Contains src then ctx.KnownYoungHeapRefs.Add dst |> ignore
            else ctx.KnownYoungHeapRefs.Remove dst |> ignore
            CodegenThread.DiagCopyCoalesced <- CodegenThread.DiagCopyCoalesced + 1
            System.Threading.Interlocked.Increment(&diagWave4CoalescedMoves) |> ignore
            true
        | false, _ ->
            false

let private atomIsRoot (atom: Atom) : bool =
    match atom with
    | Lit _ -> false
    | Vreg vr -> isRootReg vr

let private atomIsKnownAllocPtr (ctx: AllocCtx) (atom: Atom) =
    match atom with
    | Vreg vr -> ctx.KnownAllocPtrs.Contains vr
    | Lit _ -> false

let private atomIsKnownFreshHeapRef (ctx: AllocCtx) (atom: Atom) =
    match atom with
    | Vreg vr -> ctx.KnownFreshHeapRefs.Contains vr
    | Lit _ -> false

let private atomIsKnownYoungHeapRef (ctx: AllocCtx) (atom: Atom) =
    match atom with
    | Vreg vr -> ctx.KnownYoungHeapRefs.Contains vr
    | Lit _ -> false

let private setKnownAllocPtr (ctx: AllocCtx) (vr: VReg) (isKnown: bool) =
    if isKnown then ctx.KnownAllocPtrs.Add vr |> ignore
    else ctx.KnownAllocPtrs.Remove vr |> ignore

let private setKnownFreshHeapRef (ctx: AllocCtx) (vr: VReg) (isKnown: bool) =
    if isKnown then ctx.KnownFreshHeapRefs.Add vr |> ignore
    else ctx.KnownFreshHeapRefs.Remove vr |> ignore

let private setKnownYoungHeapRef (ctx: AllocCtx) (vr: VReg) (isKnown: bool) =
    if isKnown then ctx.KnownYoungHeapRefs.Add vr |> ignore
    else ctx.KnownYoungHeapRefs.Remove vr |> ignore

let private clearKnownYoungHeapRefs (ctx: AllocCtx) =
    ctx.KnownYoungHeapRefs.Clear()

let private snapshotKnownYoungHeapRefs (ctx: AllocCtx) : VReg[] =
    if ctx.KnownYoungHeapRefs.Count = 0 then [||]
    else
        let arr = Array.zeroCreate<VReg> ctx.KnownYoungHeapRefs.Count
        ctx.KnownYoungHeapRefs.CopyTo arr
        arr

let private restoreKnownYoungHeapRefs (ctx: AllocCtx) (snapshot: VReg[]) =
    ctx.KnownYoungHeapRefs.Clear()
    for i = 0 to snapshot.Length - 1 do
        ctx.KnownYoungHeapRefs.Add snapshot.[i] |> ignore

let private trySmiLit32 (atom: Atom) : int32 option =
    match atom with
    | Lit v when (v &&& Value.tagMask) = Value.smiTag ->
        let w = int32 v
        if int64 w = v || int64 (uint32 w) = v then Some w else None
    | _ -> None

let private smiLow = int64 System.Int32.MinValue >>> Value.smiShift
let private smiHigh = int64 System.Int32.MaxValue >>> Value.smiShift

let private bounds lo hi =
    if lo < smiLow || hi > smiHigh then ValueNone
    else ValueSome { Lo = lo; Hi = hi }

let private registerBounds (facts: System.Collections.Generic.Dictionary<VReg, SmiBounds voption>) v =
    match facts.TryGetValue v with
    | true, range -> range
    | _ -> ValueNone

let private atomBounds facts atom =
    match atom with
    | Vreg v -> registerBounds facts v
    | Lit _ ->
        match trySmiLit32 atom with
        | Some w ->
            let n = int64 w >>> Value.smiShift
            bounds n n
        | _ -> ValueNone

let private smiBounds ctx atom = atomBounds ctx.NonReferenceWords atom
let private knownSmi ctx atom = (smiBounds ctx atom).IsSome

// Block/loop parameters, mutable slots and reassigned function inputs cannot
// acquire a fact from one predecessor. Immutable definitions need no rollback.
let private recordSmi (ctx: AllocCtx) (dst: VReg) range =
    match range with
    | ValueSome _ when ctx.VRegBindCounts.[dst] = 1 -> ctx.NonReferenceWords.[dst] <- range
    | _ -> ()

type private BitwiseOp =
    | BitAnd
    | BitOr
    | BitXor
    | BitShl
    | BitShr
    | BitUShr

[<return: Struct>]
let private (|BitwiseBuiltin|_|) = function
    | "js_bitand" -> ValueSome BitAnd
    | "js_bitor" -> ValueSome BitOr
    | "js_bitxor" -> ValueSome BitXor
    | "js_shl" -> ValueSome BitShl
    | "js_shr" -> ValueSome BitShr
    | "js_ushr" -> ValueSome BitUShr
    | _ -> ValueNone

// Facts must hold on *every* normal return, including coercing calls. A Smi
// mask forces the numeric operation (mixed BigInt throws), and the runtime
// boxes its int32 result as a Smi exactly when it fits. In particular, |0
// alone proves nothing, nor does the existence of a guarded fast path.
let private bitwiseBounds op a b =
    match op, a, b with
    | BitAnd, ValueSome x, ValueSome y when x.Lo >= 0L && y.Lo >= 0L -> bounds 0L (min x.Hi y.Hi)
    | (BitOr | BitXor), ValueSome x, ValueSome y when x.Lo >= 0L && y.Lo >= 0L ->
        // Neither operation can set a bit above the highest possible input bit.
        let limit = System.Numerics.BitOperations.RoundUpToPowerOf2(uint32 (max x.Hi y.Hi) + 1u)
        bounds 0L (int64 limit - 1L)
    | BitAnd, ValueSome x, _ when x.Lo >= 0L -> bounds 0L x.Hi
    | BitAnd, _, ValueSome y when y.Lo >= 0L -> bounds 0L y.Hi
    | BitOr, ValueSome x, _ when x.Hi < 0L -> bounds x.Lo -1L
    | BitOr, _, ValueSome y when y.Hi < 0L -> bounds y.Lo -1L
    | (BitAnd | BitOr | BitXor), ValueSome _, ValueSome _ -> bounds smiLow smiHigh
    | (BitShr | BitUShr), _, ValueSome y when y.Lo = y.Hi ->
        let count = int y.Lo &&& 31
        match op, a with
        | BitShr, ValueSome x -> bounds (x.Lo >>> count) (x.Hi >>> count)
        | BitShr, _ -> bounds (int64 System.Int32.MinValue >>> count) (int64 System.Int32.MaxValue >>> count)
        | _, ValueSome x when x.Lo >= 0L -> bounds (x.Lo >>> count) (x.Hi >>> count)
        | _ -> bounds 0L (int64 System.UInt32.MaxValue >>> count)
    | BitShr, ValueSome x, _ -> bounds (min x.Lo 0L) (max x.Hi 0L)
    | BitUShr, ValueSome x, _ when x.Lo >= 0L -> bounds 0L x.Hi
    | BitShl, ValueSome x, ValueSome y when y.Lo = y.Hi ->
        let count = int y.Lo &&& 31
        bounds (x.Lo <<< count) (x.Hi <<< count)
    | _ -> ValueNone

let private resultBounds facts primop args =
    match primop, args with
    | LowBuiltin (BitwiseBuiltin op), [a; b] -> bitwiseBounds op (atomBounds facts a) (atomBounds facts b)
    | LowBuiltin "js_bitnot", [a] ->
        match atomBounds facts a with
        | ValueSome x -> bounds (~~~x.Hi) (~~~x.Lo)
        | _ -> ValueNone
    | LowBuiltin ("to_number_runtime" | "to_numeric"), [a] -> atomBounds facts a
    | LowJsOp ((JsAdd | JsSub | JsMul) as op), [a; b] ->
        match atomBounds facts a, atomBounds facts b with
        | ValueSome x, ValueSome y ->
            match op with
            | JsAdd -> bounds (x.Lo + y.Lo) (x.Hi + y.Hi)
            | JsSub -> bounds (x.Lo - y.Hi) (x.Hi - y.Lo)
            | _ ->
                // A negative factor times zero produces a heap -0.
                let includesZero r = r.Lo <= 0L && r.Hi >= 0L
                if (x.Lo < 0L && includesZero y) || (y.Lo < 0L && includesZero x) then ValueNone
                else
                    let ll, lh, hl, hh = x.Lo * y.Lo, x.Lo * y.Hi, x.Hi * y.Lo, x.Hi * y.Hi
                    bounds (min (min ll lh) (min hl hh)) (max (max ll lh) (max hl hh))
        | _ -> ValueNone
    | _ -> ValueNone

let private setKnownFactsFromAtom (ctx: AllocCtx) (dst: VReg) (atom: Atom) =
    if dst.Kind = ValueKind.Value then recordSmi ctx dst (smiBounds ctx atom)
    setKnownAllocPtr ctx dst (atomIsKnownAllocPtr ctx atom)
    setKnownFreshHeapRef ctx dst (atomIsKnownFreshHeapRef ctx atom)
    setKnownYoungHeapRef ctx dst (atomIsKnownYoungHeapRef ctx atom)

let private setKnownFactsFromPrim (ctx: AllocCtx) (dst: VReg) (primop: Primop) (args: Atom list) =
    if dst.Kind = ValueKind.Value then recordSmi ctx dst (resultBounds ctx.NonReferenceWords primop args)
    setKnownAllocPtr ctx dst false
    setKnownFreshHeapRef ctx dst false
    setKnownYoungHeapRef ctx dst false
    match LowIR.primopBuiltinName primop, args with
    | Some "heap_ref_from_abs_ptr", [ptr] when atomIsKnownAllocPtr ctx ptr ->
        setKnownFreshHeapRef ctx dst true
    | _ -> ()

// The heap base and the allocation pointer read through the context.
//
// The older runtime builtins do not use the HeapBase / AllocPtr primitives: they
// read the two context fields with a plain 64-bit load from a literal address
// (`load64i(ctxAddr + heapBaseOffset)`, 316 sites in js/Runtime/Builtins.fs).
// To the address analysis below such a value would be an unknown integer, and
// `ref + hb` not an address, so it would not be rebuilt after a safepoint. When the
// host tells the backend where the context is, a W64 load of the HeapBase field IS
// the heap base and a W64 load of the AllocPtr field IS a read of the allocation
// pointer.
let mutable private runtimeContextAddress = 0L
/// The absolute address of the runtime context that compiled code reads through
/// literal addresses (the JS engine's; 0 = none, e.g. the F# compiler).
let setRuntimeContextAddress (addr: int64) =
    runtimeContextAddress <- addr
    RuntimeContextLayout.setContextAddress addr
/// Disposing a JIT unmaps its code, but these compile-time call targets outlive
/// that JIT. Clear them before loading/compiling another world so new code cannot
/// call a stale address that the next executable mapping may have reused.
/// Snapshot loading and cold initialization must install the new targets before
/// compiling code that uses them. The exhausted-object pointer and diagnostic
/// buffers are process-stable allocations, not JIT code.
let resetProcessLocalJitStateForTesting () =
    indirectCallGuardStart <- 0L
    indirectCallGuardEnd <- 0L
    indirectCallValidatorAddr <- 0L
    gcTrampolineAddr <- 0L
    heapExhaustedAddr <- 0L
    oldAllocAddr <- 0L
    icSlowPathAddr <- 0L
    typeErrorThrowAddr <- 0L
    fnApplyAddr <- 0L
    proxyShapeId <- 0L
    toPrimStrAddr <- 0L
    toPrimNumAddr <- 0L
    runtimeContextAddress <- 0L
    lock icPropHashes (fun () -> icPropHashes.Clear())


type private ContextLoadKind =
    | LoadsHeapBase
    | LoadsAllocPtr

/// Resolves the pointer atom of a load to a context field, given the single
/// literal definitions of the function (`v = lit`, `v = a + b` over those).
type private ContextLoadResolver() =
    let lits = System.Collections.Generic.Dictionary<VReg, int64>()
    let sums = System.Collections.Generic.Dictionary<VReg, Atom * Atom>()
    let defCount = System.Collections.Generic.Dictionary<VReg, int>()
    let count v = defCount.[v] <- (match defCount.TryGetValue v with | true, n -> n + 1 | _ -> 1)
    member _.Define(v: VReg) = count v
    member _.DefineLit(v: VReg, n: int64) = count v; lits.[v] <- n
    member _.DefineSum(v: VReg, a: Atom, b: Atom) = count v; sums.[v] <- (a, b)
    member this.Const(a: Atom, depth: int) : int64 option =
        match a with
        | Lit n -> Some n
        | Vreg v when depth < 8 && (match defCount.TryGetValue v with | true, 1 -> true | _ -> false) ->
            match lits.TryGetValue v with
            | true, n -> Some n
            | false, _ ->
                match sums.TryGetValue v with
                | true, (x, y) ->
                    match this.Const(x, depth + 1), this.Const(y, depth + 1) with
                    | Some m, Some n -> Some (m + n)
                    | _ -> None
                | false, _ -> None
        | Vreg _ -> None
    member this.Classify(width: Width, ptr: Atom) : ContextLoadKind option =
        if runtimeContextAddress = 0L || width <> W64 then None
        else
            match this.Const(ptr, 0) with
            | Some addr when addr = runtimeContextAddress + int64 Context.HeapBase -> Some LoadsHeapBase
            | Some addr when addr = runtimeContextAddress + int64 Context.AllocPtr -> Some LoadsAllocPtr
            | _ -> None

/// Offsets of the context fields that hold a JS value (the collector scans and
/// updates them): a 64-bit load of one states a JS value (RuntimeContextLayout.loadKindAt).
let declareContextRootSlots (offsets: int64 list) =
    RuntimeContextLayout.declareRootSlots offsets

let private builtinNameOfFunction (name: string) = BuiltinMetadata.builtinNameOfFunction name

let private canEmitEffectOnly =
    function
    | LowBuiltin name ->
        BuiltinMetadata.hasOnlyDummyResult name || (BuiltinMetadata.tryRawMemoryAccess name).IsSome
    | LowIntrinsic MemBarrier -> true
    | _ -> false

let private saveEntryExnChain (ctx: AllocCtx) : S =
    match ctx.ExnChainSlot with
    | Some slot ->
        seqList [
            loadContextField Reg.R2 112
            storeRegToStackSlot slot Reg.R2
        ]
    | None -> Nil

let private restoreEntryExnChain (ctx: AllocCtx) : S =
    match ctx.ExnChainSlot with
    | Some slot ->
        seqList [
            loadStackSlotToReg slot Reg.R2
            storeContextField Context.ExceptionHandlerChain Reg.R2
        ]
    | None -> Nil

let private exnChainSlotPruningEnabled () =
    System.Environment.GetEnvironmentVariable("JS_CODEGEN_PRUNE_EXN_CHAIN_SLOT") <> "0"

// Schedule children in source order without allocating a one-element list on
/// Wave 3 diagnostic counters (readable by tests/benchmarks).
let mutable diagTailCallsEmitted : int64 = 0L
let mutable diagSwitchJumpTablesEmitted : int64 = 0L
let mutable diagSwitchDecisionTreesEmitted : int64 = 0L
let mutable diagStackAllocsEmitted : int64 = 0L

let resetWave3CodegenDiagCounters () =
    diagTailCallsEmitted <- 0L
    diagSwitchJumpTablesEmitted <- 0L
    diagSwitchDecisionTreesEmitted <- 0L
    diagStackAllocsEmitted <- 0L

// each linear instruction. The stack is LIFO.
let inline private pushCodegenChildren push (node: Expr) =
    match node with
    | LetAtom(_, _, b) | LetPrim(_, _, _, b) | LetLoad(_, _, _, b) | Store(_, _, _, b)
    | LetPtrAdd(_, _, _, b) | LetHeapLoad(_, _, _, _, b) | HeapStore(_, _, _, _, b)
    | LetAllocPtr(_, b) | SetAllocPtr(_, b) | LetStackAlloc(_, _, b) | LetArgCount(_, b) | LetArgsBase(_, b)
    | LetJsNewArray(_, _, b) | LetHeapRecord(_, _, _, b) | LetICGet(_, _, _, _, b)
    | LetICSet(_, _, _, _, _, _, _, b)
    | Call(_, _, _, b) | CallIndirect(_, _, _, b) | CallDirect(_, _, _, b)
    | JsCall(_, _, _, _, b) | JsCallIndirect(_, _, _, _, b) | Label(_, b)
    | PushCatch(_, b) | PopCatch b | LetFuncAddr(_, _, b) -> push b
    | CaseTaggedBool(_, a, b) | CaseRawBool(_, a, b)
    | Loop(_, _, _, a, b) | PushCatchFrame(_, _, a, b) -> push b; push a
    | Switch(_, _, cases, def) ->
        push def
        for _, arm in List.rev cases do push arm
    | MultiLabel blocks -> for _, _, b in List.rev blocks do push b
    | LowIR.Return _ | TailCall _ | TailJump _ | LowIR.Goto _ | GotoArgs _ | Throw _ | ThrowWithUnwind _ -> ()

[<Struct>]
type private CodegenScanWork =
    | ScanNode of node: Expr
    | ScanLabels of remaining: (string * VReg list * Expr) list

let private existsCodegenNode predicate expr =
    let work = System.Collections.Generic.Stack<CodegenScanWork>()
    let visit node = work.Push(ScanNode node)
    let labels = function
        | [] -> ()
        | (_, _, body) :: tail ->
            if not tail.IsEmpty then work.Push(ScanLabels tail)
            visit body
    visit expr
    let mutable found = false
    while not found && work.Count <> 0 do
        match work.Pop() with
        | ScanLabels tail -> labels tail
        | ScanNode node ->
            found <- predicate node
            if not found then
                match node with
                | MultiLabel blocks -> labels blocks
                | _ -> pushCodegenChildren visit node
    found

let private mutatesExceptionChain expr =
    existsCodegenNode (function PushCatch _ | PopCatch _ | PushCatchFrame _ -> true | _ -> false) expr

let private exnChainSlotFor initialStackOffset expr =
    if exnChainSlotPruningEnabled() && not (mutatesExceptionChain expr) then
        None
    else
        Some initialStackOffset

let private stackOffsetAfterReservedSlots initialStackOffset exnChainSlot =
    match exnChainSlot with
    | Some _ -> initialStackOffset - 8
    | None -> initialStackOffset

let private collectLabelsInExpr (expr: Expr) : Set<string> =
    let mutable names = Set.empty
    let work = System.Collections.Generic.Stack<Expr>()
    work.Push expr
    while work.Count <> 0 do
        let node = work.Pop()
        match node with
        | Label(name, _) -> names <- Set.add name names
        | MultiLabel blocks -> for name, _, _ in blocks do names <- Set.add name names
        | _ -> ()
        pushCodegenChildren work.Push node
    names

/// JS_GC_ARGS_AREA_FRAME=0 switches the argument-area root frame off (to demonstrate
/// what it fixes: `[0].concat(a, b, c)` reads b and c from the caller-pushed area
/// after appending a has collected - conformance case
/// varargs-builtin-reads-arguments-after-a-collection).
let private argsAreaRootFrameEnabled =
    lazy (System.Environment.GetEnvironmentVariable "JS_GC_ARGS_AREA_FRAME" <> "0")

/// True if the body reads the caller-pushed JS argument area (see AllocCtx.ArgsAreaRoot).
let private exprReadsArgsArea expr =
    existsCodegenNode (function LetArgsBase _ -> true | _ -> false) expr

let private computeLabelRefCounts (expr: Expr) : System.Collections.Generic.Dictionary<string, int> =
    let counts = System.Collections.Generic.Dictionary<string, int>(System.StringComparer.Ordinal)
    let add name =
        match counts.TryGetValue name with
        | true, count -> counts.[name] <- count + 1
        | false, _ -> counts.[name] <- 1

    let work = System.Collections.Generic.Stack<Expr>()
    work.Push expr
    while work.Count > 0 do
        match work.Pop() with
        | LetAtom(_, _, body)
        | LetPrim(_, _, _, body)
        | LetLoad(_, _, _, body)
        | Store(_, _, _, body)
        | LetPtrAdd(_, _, _, body)
        | LetHeapLoad(_, _, _, _, body)
        | HeapStore(_, _, _, _, body)
        | LetAllocPtr(_, body)
        | SetAllocPtr(_, body)
        | LetStackAlloc(_, _, body)
        | LetFuncAddr(_, _, body)
        | LetArgCount(_, body)
        | LetArgsBase(_, body)
        | LetICGet(_, _, _, _, body)
        | LetICSet(_, _, _, _, _, _, _, body)
        | Call(_, _, _, body)
        | CallIndirect(_, _, _, body)
        | CallDirect(_, _, _, body)
        | JsCall(_, _, _, _, body)
        | JsCallIndirect(_, _, _, _, body)
        | Label(_, body)
        | PopCatch body
        | LetJsNewArray(_, _, body)
        | LetHeapRecord(_, _, _, body) ->
            work.Push body
        | PushCatch(handlerLabel, body) ->
            add handlerLabel
            work.Push body
        | PushCatchFrame(_, handlerLabel, body, afterBody) ->
            add handlerLabel
            work.Push afterBody
            work.Push body
        | Throw(contLabel, _) ->
            add contLabel
        | Js.IR.LowIR.Goto name ->
            add name
        | Js.IR.LowIR.GotoArgs(name, _) ->
            add name
        | CaseTaggedBool(_, thn, els)
        | CaseRawBool(_, thn, els) ->
            work.Push els
            work.Push thn
        | Switch(_, _, cases, def) ->
            work.Push def
            for _, arm in cases do work.Push arm
        | MultiLabel blocks ->
            blocks |> List.iter (fun (_, _, body) -> work.Push body)
        | Loop(_, _, _, body, after) ->
            work.Push after
            work.Push body
        | Return _
        | TailCall _
        | TailJump _
        | ThrowWithUnwind _ ->
            ()

    counts

let private labelRefCount (ctx: AllocCtx) name =
    match ctx.LabelRefCounts.TryGetValue name with
    | true, count -> count
    | _ -> 0

let private inlineUnreferencedMultiLabelEntryEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_CODEGEN_INLINE_MULTILABEL_ENTRY") with
    | "0" | "false" | "FALSE" -> false
    | _ -> true

/// Derives a node's free set from a stored one, copying the chunk array and a chunk
/// only on its first change, so a node that neither kills nor adds a register shares
/// its body's set, and one that does shares the chunks it leaves alone. One per
/// computation, reused for every node (Start ... Result).
[<Sealed>]
type private LiveBuilder(ix: LiveIndex) =
    let shift = ix.ChunkShift
    let mask = ix.ChunkWords - 1
    // ownedGen.[ci] = gen: chunk ci of `top` is a copy this derivation made.
    let ownedGen = Array.zeroCreate<int> ix.Chunks
    let mutable gen = 0
    let mutable top: LiveRegSet = null
    let mutable topOwned = false
    member private _.OwnChunk(ci: int) : uint64 array =
        if not topOwned then
            top <- Array.copy top
            topOwned <- true
        if ownedGen.[ci] <> gen then
            let c = top.[ci]
            top.[ci] <- (if isNull c then Array.zeroCreate ix.ChunkWords else Array.copy c)
            ownedGen.[ci] <- gen
        top.[ci]
    member _.Start(start: LiveRegSet) =
        top <- start
        topOwned <- false
        gen <- gen + 1
    member b.Add(d: int) =
        if d >= 0 && not (ix.Has(top, d)) then
            let w = d >>> 6
            let c = b.OwnChunk(w >>> shift)
            c.[w &&& mask] <- c.[w &&& mask] ||| (1UL <<< (d &&& 63))
    member b.Remove(d: int) =
        if d >= 0 && ix.Has(top, d) then
            let w = d >>> 6
            let c = b.OwnChunk(w >>> shift)
            c.[w &&& mask] <- c.[w &&& mask] &&& ~~~(1UL <<< (d &&& 63))
    member b.Union(other: LiveRegSet) =
        if not (obj.ReferenceEquals(top, other)) then
            for ci = 0 to other.Length - 1 do
                let o = other.[ci]
                let c = top.[ci]
                if not (isNull o) && not (obj.ReferenceEquals(o, c)) then
                    if isNull c then
                        // Share the other set's chunk; a later change copies it.
                        if not topOwned then
                            top <- Array.copy top
                            topOwned <- true
                        top.[ci] <- o
                    else
                        let mutable j = 0
                        while j < o.Length && (o.[j] &&& ~~~c.[j]) = 0UL do j <- j + 1
                        if j < o.Length then
                            let owned = b.OwnChunk ci
                            for k = j to o.Length - 1 do owned.[k] <- owned.[k] ||| o.[k]
    member _.Result() =
        let r = top
        top <- null
        r

let private freeVRegsWithLabelsCached
    (ix: LiveIndex)
    (cache: System.Collections.Generic.Dictionary<Expr, LiveRegSet>)
    (labelLiveIns: Map<string, LiveRegSet>)
    (expr: Expr) =
    match cache.TryGetValue expr with
    | true, live -> live
    | _ ->
        let work = System.Collections.Generic.Stack<struct (Expr * bool)>()
        let visit e = work.Push(struct (e, false))
        // The free sets of the visited continuations: a node's finish pops those
        // of its continuations, first continuation (exprStep order) on top.
        let results = System.Collections.Generic.Stack<LiveRegSet>()
        let live (_: Expr) = results.Pop()
        let label name = match Map.tryFind name labelLiveIns with Some l -> l | None -> ix.Empty
        let r = LiveBuilder(ix)
        let useAtom a = r.Add(atomDense ix a)
        let uses (args: Atom list) = for a in args do r.Add(atomDense ix a)
        let unbind (v: VReg) = r.Remove(ix.Dense v.Id)
        visit expr
        while work.Count > 0 do
            let struct (e, finish) = work.Pop()
            if finish then
                let free =
                    match e with
                    | LetAtom(v, a, b) | LetLoad(v, _, a, b) | LetHeapLoad(v, _, a, _, b)
                    | LetICGet(v, a, _, _, b) ->
                        r.Start(live b)
                        unbind v
                        useAtom a
                        r.Result()
                    | LetICSet(v, o, k, va, _, _, _, b) ->
                        r.Start(live b)
                        unbind v
                        useAtom o
                        useAtom k
                        useAtom va
                        r.Result()
                    | LetPrim(v, _, args, b) | CallDirect(v, _, args, b) | Call(v, _, args, b)
                    | LetJsNewArray(v, args, b) | LetHeapRecord(v, _, args, b) ->
                        r.Start(live b)
                        unbind v
                        uses args
                        r.Result()
                    | CallIndirect(v, a, args, b) | JsCall(v, _, a, args, b) ->
                        r.Start(live b)
                        unbind v
                        useAtom a
                        uses args
                        r.Result()
                    | JsCallIndirect(v, a, t, args, b) ->
                        r.Start(live b)
                        unbind v
                        useAtom a
                        useAtom t
                        uses args
                        r.Result()
                    | LetPtrAdd(v, a, offset, b) ->
                        r.Start(live b)
                        unbind v
                        useAtom a
                        useAtom offset
                        r.Result()
                    | LetAllocPtr(v, b) | LetStackAlloc(v, _, b) | LetFuncAddr(v, _, b) | LetArgCount(v, b) | LetArgsBase(v, b) ->
                        r.Start(live b)
                        unbind v
                        r.Result()
                    | CaseTaggedBool(c, t, f) | CaseRawBool(c, t, f) | PushCatchFrame(c, _, t, f) ->
                        r.Start(live t)
                        r.Union(live f)
                        useAtom c
                        r.Result()
                    | Switch(_, scrut, cases, def) ->
                        r.Start(live def)
                        for _, arm in cases do r.Union(live arm)
                        useAtom scrut
                        r.Result()
                    // Only the first block has an entry edge from here. Other
                    // blocks' live-ins arrive through their jumps.
                    | MultiLabel ((_, _, entry) :: rest) ->
                        let entryFree = live entry
                        for _ in rest do results.Pop() |> ignore
                        entryFree
                    | MultiLabel [] -> ix.Empty
                    | Loop(vars, init, c, b, after) ->
                        r.Start(live b)
                        for v in vars do unbind v
                        r.Union(live after)
                        useAtom c
                        uses init
                        r.Result()
                    | Label(_, b) | PopCatch b -> live b
                    | PushCatch(handler, b) ->
                        r.Start(live b)
                        r.Union(label handler)
                        r.Result()
                    | Store(_, ptr, v, b) | HeapStore(_, ptr, _, v, b) ->
                        r.Start(live b)
                        useAtom ptr
                        useAtom v
                        r.Result()
                    | SetAllocPtr(a, b) ->
                        r.Start(live b)
                        useAtom a
                        r.Result()
                    | Js.IR.LowIR.Return a ->
                        r.Start(ix.Empty)
                        useAtom a
                        r.Result()
                    | TailCall(_, args) ->
                        r.Start(ix.Empty)
                        uses args
                        r.Result()
                    | TailJump target ->
                        r.Start(ix.Empty)
                        useAtom target
                        r.Result()
                    | Throw(name, a) ->
                        r.Start(label name)
                        useAtom a
                        r.Result()
                    | ThrowWithUnwind(c, a) ->
                        r.Start(ix.Empty)
                        useAtom c
                        useAtom a
                        r.Result()
                    | Js.IR.LowIR.Goto name -> label name
                    | Js.IR.LowIR.GotoArgs(name, args) ->
                        r.Start(label name)
                        uses args
                        r.Result()
                cache.[e] <- free
                results.Push free
            else
                match cache.TryGetValue e with
                | true, free -> results.Push free
                | _ ->
                    work.Push(struct (e, true))
                    // Even though a MultiLabel enters through its first body,
                    // codegen also needs cached liveness for its other blocks.
                    iterExprSteps visit e
        results.Pop()

let private freeVRegsCached (ctx: AllocCtx) expr =
    freeVRegsWithLabelsCached ctx.LiveRegisters ctx.FreeVRegsCache ctx.LabelLiveIns expr

let private collectLabelDefs (registers: System.Collections.Generic.Dictionary<int, VReg>) (expr: Expr) =
    let record (v: VReg) = registers.TryAdd(v.Id, v) |> ignore
    let defs = ResizeArray<string * VReg list * Expr>()
    let work = System.Collections.Generic.Stack<Expr>()
    work.Push expr
    while work.Count > 0 do
        let mutable cur = work.Pop()
        let mutable linear = true
        while linear do
            LowIR.nodeRegisters cur record
            match cur with
            | Label(name, body) ->
                defs.Add(name, [], body)
                cur <- body
            | MultiLabel blocks ->
                for (name, pars, body) in blocks do
                    defs.Add(name, pars, body)
                    work.Push body
                linear <- false
            | CaseTaggedBool(_, thn, els)
            | CaseRawBool(_, thn, els) ->
                work.Push els
                cur <- thn
            | Switch(_, _, cases, def) ->
                work.Push def
                for _, arm in cases do work.Push arm
                linear <- false
            | Loop(_, _, _, body, after) ->
                work.Push after
                cur <- body
            | PushCatchFrame(_, _, body, afterBody) ->
                work.Push afterBody
                cur <- body
            | LetAtom(_, _, b) | LetPrim(_, _, _, b) | LetLoad(_, _, _, b) | Store(_, _, _, b)
            | LetPtrAdd(_, _, _, b) | LetHeapLoad(_, _, _, _, b) | HeapStore(_, _, _, _, b)
            | LetAllocPtr(_, b) | SetAllocPtr(_, b) | LetStackAlloc(_, _, b)
            | LetArgCount(_, b) | LetArgsBase(_, b)
            | LetJsNewArray(_, _, b) | LetHeapRecord(_, _, _, b)
            | LetICGet(_, _, _, _, b) | LetICSet(_, _, _, _, _, _, _, b)
            | Call(_, _, _, b) | CallIndirect(_, _, _, b) | CallDirect(_, _, _, b)
            | JsCall(_, _, _, _, b) | JsCallIndirect(_, _, _, _, b)
            | PushCatch(_, b) | PopCatch(b) | LetFuncAddr(_, _, b) ->
                cur <- b
            | Js.IR.LowIR.Return _ | TailCall _ | TailJump _ | Js.IR.LowIR.Goto _ | Js.IR.LowIR.GotoArgs _ | Throw _ | ThrowWithUnwind _ ->
                linear <- false
    defs |> Seq.toList

/// A label body is a transfer from successor live-ins to its own free vregs.
/// Keep only local uses and the referenced labels; the bound set at an edge
/// excludes values defined on the path before that edge. Persistent sets share
/// prefixes across branches, so fan-out does not copy the locals at every edge.
type private LabelEdgeKind =
    | ImplicitEntry
    | ExplicitJump

type private LabelFreeSummary = {
    Uses: LiveRegSet
    /// Target, the registers bound on the path to the edge (null: none), kind.
    Edges: struct (string * LiveRegSet * LabelEdgeKind) array
}

[<Struct>]
type private SummaryWork =
    | SummaryVisit of node: Expr
    | SummaryUnbind of index: int

let private summarizeLabelFree (ix: LiveIndex) (expr: Expr) : LabelFreeSummary =
    let uses = ix.NewSet()
    // The registers bound on the path from the label's entry to the node being
    // visited: set on entering a binder's scope, cleared after it.
    let bound = ix.NewSet()
    let mutable boundCount = 0
    // A copy of `bound` shared by consecutive edges while it does not change,
    // and copies of its chunks, shared by snapshots until the chunk changes.
    let mutable snapshot: LiveRegSet = null
    let chunkCopies: uint64 array array = Array.zeroCreate ix.Chunks
    let changed (d: int) =
        snapshot <- null
        chunkCopies.[(d >>> 6) >>> ix.ChunkShift] <- null
    let takeSnapshot () =
        let r = ix.NewSet()
        for ci = 0 to r.Length - 1 do
            let c = bound.[ci]
            if not (isNull c) then
                if isNull chunkCopies.[ci] && System.Array.Exists(c, fun w -> w <> 0UL) then
                    chunkCopies.[ci] <- Array.copy c
                r.[ci] <- chunkCopies.[ci]
        r
    let edges = ResizeArray<struct (string * LiveRegSet * LabelEdgeKind)>()
    let work = System.Collections.Generic.Stack<SummaryWork>()
    work.Push(SummaryVisit expr)
    let useAtom atom =
        let d = atomDense ix atom
        if d >= 0 && not (ix.Has(bound, d)) then ix.SetBit(uses, d)
    let useAtoms (atoms: Atom list) =
        for atom in atoms do useAtom atom
    // Bind before pushing the scope: the scope is visited before anything
    // pushed earlier, and the register is unbound once it has been.
    let bindIn (v: VReg) =
        let d = ix.Dense v.Id
        if d >= 0 && not (ix.Has(bound, d)) then
            ix.SetBit(bound, d)
            boundCount <- boundCount + 1
            changed d
            work.Push(SummaryUnbind d)
    let edge kind name =
        let b =
            if boundCount = 0 then null
            else
                if isNull snapshot then snapshot <- takeSnapshot ()
                snapshot
        edges.Add(struct (name, b, kind))
    let visit body = work.Push(SummaryVisit body)
    let bind (v: VReg) body =
        bindIn v
        visit body
    let visitNode node =
        match node with
        | LetAtom(v, atom, body) | LetLoad(v, _, atom, body)
        | LetHeapLoad(v, _, atom, _, body) | LetICGet(v, atom, _, _, body) ->
            useAtom atom
            bind v body
        | LetICSet(v, obj, keyStr, value, _, _, _, body) ->
            useAtom obj
            useAtom keyStr
            useAtom value
            bind v body
        | LetPrim(v, _, args, body) | Call(v, _, args, body)
        | CallDirect(v, _, args, body) | LetJsNewArray(v, args, body)
        | LetHeapRecord(v, _, args, body) ->
            useAtoms args
            bind v body
        | CallIndirect(v, addr, args, body) | JsCall(v, _, addr, args, body) ->
            useAtom addr
            useAtoms args
            bind v body
        | JsCallIndirect(v, addr, thisArg, args, body) ->
            useAtom addr
            useAtom thisArg
            useAtoms args
            bind v body
        | LetPtrAdd(v, ptr, offset, body) ->
            useAtom ptr
            useAtom offset
            bind v body
        | LetAllocPtr(v, body) | LetStackAlloc(v, _, body) | LetFuncAddr(v, _, body)
        | LetArgCount(v, body) | LetArgsBase(v, body) ->
            bind v body
        | Store(_, ptr, value, body) | HeapStore(_, ptr, _, value, body) ->
            useAtom ptr
            useAtom value
            visit body
        | SetAllocPtr(atom, body) ->
            useAtom atom
            visit body
        | CaseTaggedBool(cond, thn, els) | CaseRawBool(cond, thn, els)
        | PushCatchFrame(cond, _, thn, els) ->
            useAtom cond
            visit els
            visit thn
        | Switch(_, scrut, cases, def) ->
            useAtom scrut
            visit def
            for _, arm in List.rev cases do visit arm
        | MultiLabel ((name, _, _) :: _) -> edge ImplicitEntry name
        | MultiLabel [] -> ()
        | Loop(vars, init, cond, body, after) ->
            useAtoms init
            useAtom cond
            visit after
            for v in vars do bindIn v
            visit body
        | Label(name, _) ->
            // The nested label has its own summary and live-in worklist entry.
            edge ImplicitEntry name
        | PushCatch(handler, body) ->
            edge ExplicitJump handler
            visit body
        | PopCatch body -> visit body
        | Js.IR.LowIR.Return atom -> useAtom atom
        | TailCall(_, args) -> useAtoms args
        | TailJump target -> useAtom target
        | ThrowWithUnwind(ctxAddr, atom) ->
            useAtom ctxAddr
            useAtom atom
        | Throw(name, atom) ->
            useAtom atom
            edge ExplicitJump name
        | Js.IR.LowIR.Goto name -> edge ExplicitJump name
        | Js.IR.LowIR.GotoArgs(name, args) ->
            useAtoms args
            edge ExplicitJump name
    while work.Count <> 0 do
        match work.Pop() with
        | SummaryUnbind d ->
            ix.ClearBit(bound, d)
            boundCount <- boundCount - 1
            changed d
        | SummaryVisit node -> visitNode node
    { Uses = uses; Edges = edges.ToArray() }

/// Iterative Kosaraju walk: avoid recursion on generated functions with tens
/// of thousands of labels. Identity edges inside a component make every
/// member's raw live-in the same set, including on a reverse-ordered cycle.
let private identityComponents (forward: ResizeArray<int>[]) (reverse: ResizeArray<int>[]) =
    let n = forward.Length
    let visited = Array.zeroCreate<bool> n
    let finished = ResizeArray<int>(n)
    let walk = System.Collections.Generic.Stack<struct (int * bool)>()
    for root = 0 to n - 1 do
        if not visited.[root] then
            walk.Push(struct (root, false))
            while walk.Count <> 0 do
                let struct (v, doneVisit) = walk.Pop()
                if doneVisit then finished.Add v
                elif not visited.[v] then
                    visited.[v] <- true
                    walk.Push(struct (v, true))
                    let edges = forward.[v]
                    if not (isNull edges) then
                        for i = edges.Count - 1 downto 0 do
                            if not visited.[edges.[i]] then walk.Push(struct (edges.[i], false))

    let component = Array.create n -1
    let walkBack = System.Collections.Generic.Stack<int>()
    let mutable count = 0
    for i = finished.Count - 1 downto 0 do
        let root = finished.[i]
        if component.[root] < 0 then
            component.[root] <- count
            walkBack.Push root
            while walkBack.Count <> 0 do
                let v = walkBack.Pop()
                let edges = reverse.[v]
                if not (isNull edges) then
                    for next in edges do
                        if component.[next] < 0 then
                            component.[next] <- count
                            walkBack.Push next
            count <- count + 1
    component, count

let private labelLiveInsForEdges lowered (expr: Expr) : LabelLiveness =
    let registers = System.Collections.Generic.Dictionary<int, VReg>()
    let labelDefs = collectLabelDefs registers expr
    let ix = LiveIndex.Create registers
    // A label's parameters as a set (null: none).
    let paramSet (pars: VReg list) =
        if pars.IsEmpty then null
        else
            let bits = ix.NewSet()
            for v in pars do
                let d = ix.Dense v.Id
                if d >= 0 then ix.SetBit(bits, d)
            bits
    let defs =
        labelDefs
        |> List.map (fun (name, pars, body) -> name, paramSet pars, summarizeLabelFree ix body)
        |> List.rev
        |> List.toArray

    let byName = System.Collections.Generic.Dictionary<string, int>(defs.Length, System.StringComparer.Ordinal)
    for i = 0 to defs.Length - 1 do
        let name, _, _ = defs.[i]
        byName.[name] <- i

    // An unfiltered edge makes the source contain the target's entire raw
    // live-in. Every member of an identity-edge SCC therefore has the same
    // raw set; solve it once rather than materializing one set per label.
    let forward: ResizeArray<int>[] = Array.zeroCreate defs.Length
    let reverse: ResizeArray<int>[] = Array.zeroCreate defs.Length
    let mutable identityEdgeCount = 0
    for i = 0 to defs.Length - 1 do
        let _, _, summary = defs.[i]
        for struct (target, bound, kind) in summary.Edges do
            match byName.TryGetValue target with
            | true, targetIdx ->
                let _, targetParams, _ = defs.[targetIdx]
                if isNull bound && (lowered || kind = ImplicitEntry || isNull targetParams) then
                    if isNull forward.[i] then forward.[i] <- ResizeArray()
                    if isNull reverse.[targetIdx] then reverse.[targetIdx] <- ResizeArray()
                    forward.[i].Add targetIdx
                    reverse.[targetIdx].Add i
                    identityEdgeCount <- identityEdgeCount + 1
            | false, _ -> ()
    let component, componentCount =
        if identityEdgeCount = 0 then Array.init defs.Length id, defs.Length
        else identityComponents forward reverse

    // Reverse the remaining edges between components. Internal filtered edges
    // cannot add anything to the shared raw set and need not be propagated.
    // Each carries the registers it filters out (null: none).
    let dependents: ResizeArray<struct (int * LiveRegSet)>[] =
        Array.zeroCreate componentCount
    for i = 0 to defs.Length - 1 do
        let _, _, summary = defs.[i]
        for struct (target, bound, kind) in summary.Edges do
            match byName.TryGetValue target with
            | true, targetIdx ->
                let source = component.[i]
                let targetComponent = component.[targetIdx]
                if source <> targetComponent then
                    let _, targetParams, _ = defs.[targetIdx]
                    let blockedParams =
                        if lowered || kind = ImplicitEntry then null else targetParams
                    let blocked =
                        if isNull bound then blockedParams
                        elif isNull blockedParams then bound
                        else LiveBits.union bound blockedParams
                    if isNull dependents.[targetComponent] then
                        dependents.[targetComponent] <- ResizeArray()
                    dependents.[targetComponent].Add(struct (source, blocked))
            | false, _ -> ()

    // Propagate only newly discovered facts (the bits of `pending`). Queue
    // order changes scheduling, not the fixpoint.
    let facts: LiveRegSet[] = Array.zeroCreate componentCount
    let pending: LiveRegSet[] = Array.zeroCreate componentCount
    let queued = Array.zeroCreate<bool> componentCount
    let work = System.Collections.Generic.Queue<int>()
    let addFacts i (delta: LiveRegSet) (blocked: LiveRegSet) =
        let mutable added = false
        for ci = 0 to delta.Length - 1 do
            let dc = delta.[ci]
            if not (isNull dc) then
                let bc = if isNull blocked then null else blocked.[ci]
                let fc = if isNull facts.[i] then null else facts.[i].[ci]
                for j = 0 to dc.Length - 1 do
                    let mutable nb = dc.[j]
                    if nb <> 0UL then
                        if not (isNull bc) then nb <- nb &&& ~~~bc.[j]
                        if not (isNull fc) then nb <- nb &&& ~~~fc.[j]
                        if nb <> 0UL then
                            if isNull facts.[i] then
                                facts.[i] <- ix.NewSet()
                                pending.[i] <- ix.NewSet()
                            if isNull facts.[i].[ci] then
                                facts.[i].[ci] <- Array.zeroCreate dc.Length
                            if isNull pending.[i].[ci] then
                                pending.[i].[ci] <- Array.zeroCreate dc.Length
                            facts.[i].[ci].[j] <- facts.[i].[ci].[j] ||| nb
                            pending.[i].[ci].[j] <- pending.[i].[ci].[j] ||| nb
                            added <- true
        if added && not queued.[i] then
            queued.[i] <- true
            work.Enqueue i

    for i = 0 to defs.Length - 1 do
        let _, _, summary = defs.[i]
        addFacts component.[i] summary.Uses null

    while work.Count <> 0 do
        let i = work.Dequeue()
        let delta = pending.[i]
        let users = dependents.[i]
        if not (isNull users) then
            for struct (user, blocked) in users do
                addFacts user delta blocked
        for c in delta do
            if not (isNull c) then System.Array.Clear c
        queued.[i] <- false

    let mutable liveIns = Map.empty
    for i = 0 to defs.Length - 1 do
        let name, pars, _ = defs.[i]
        let raw = facts.[component.[i]]
        if not (isNull raw) then
            let exposed =
                if lowered || isNull pars then raw
                else LiveBits.difference raw pars
            if not (LiveBits.isEmpty exposed) then liveIns <- Map.add name exposed liveIns
    { LiveIns = liveIns; Registers = ix }

let private computeLabelLiveIns expr = labelLiveInsForEdges false expr

let private loopDepthRaDisabled =
    System.Environment.GetEnvironmentVariable("RBT_DISABLE_LOOP_DEPTH_RA") = "1"

type private SpillLifetime = {
    VReg: VReg
    mutable Join: bool
    mutable LoopDepth: int
    Ranges: ResizeArray<struct (int * int)>
    mutable Points: int
    CallCrossings: int
}

/// Computes per-VReg maximum natural-loop nesting depth using Rbt.Compiler.Core
/// Cfg.naturalLoops + Dominators.computeChk. Only bumps VRegs that are bound or
/// directly used inside a loop block (never live-through values untouched by the loop).
let private annotateLoopDepths (expr: Expr) (lifetimeOf: VReg -> SpillLifetime) =
    let defs = ResizeArray<string * VReg list * Expr>()
    let entryTargets = ResizeArray<string>()
    let work = System.Collections.Generic.Stack<struct (bool * Expr)>()
    work.Push(struct (true, expr))
    while work.Count > 0 do
        let struct (isTop, start) = work.Pop()
        let mutable cur = start
        let mutable linear = true
        while linear do
            match cur with
            | Label(name, body) ->
                defs.Add(name, [], body)
                if isTop then entryTargets.Add name
                cur <- body
            | MultiLabel blocks ->
                match blocks with
                | (firstName, _, _) :: _ when isTop -> entryTargets.Add firstName
                | _ -> ()
                for (name, pars, body) in blocks do
                    defs.Add(name, pars, body)
                    work.Push(struct (false, body))
                linear <- false
            | CaseTaggedBool(_, thn, els)
            | CaseRawBool(_, thn, els) ->
                work.Push(struct (isTop, els))
                cur <- thn
            | Switch(_, _, cases, def) ->
                work.Push(struct (isTop, def))
                for _, arm in cases do work.Push(struct (isTop, arm))
                linear <- false
            | Loop(_, _, _, body, after) ->
                work.Push(struct (false, after))
                cur <- body
            | PushCatchFrame(_, handler, body, afterBody) ->
                if isTop then entryTargets.Add handler
                work.Push(struct (false, afterBody))
                cur <- body
            | LetAtom(_, _, b) | LetPrim(_, _, _, b) | LetLoad(_, _, _, b) | Store(_, _, _, b)
            | LetPtrAdd(_, _, _, b) | LetHeapLoad(_, _, _, _, b) | HeapStore(_, _, _, _, b)
            | LetAllocPtr(_, b) | SetAllocPtr(_, b) | LetStackAlloc(_, _, b)
            | LetArgCount(_, b) | LetArgsBase(_, b)
            | LetJsNewArray(_, _, b) | LetHeapRecord(_, _, _, b)
            | LetICGet(_, _, _, _, b) | LetICSet(_, _, _, _, _, _, _, b)
            | Call(_, _, _, b) | CallIndirect(_, _, _, b) | CallDirect(_, _, _, b)
            | JsCall(_, _, _, _, b) | JsCallIndirect(_, _, _, _, b)
            | PushCatch(_, b) | PopCatch(b) | LetFuncAddr(_, _, b) ->
                cur <- b
            | Js.IR.LowIR.Goto target | Js.IR.LowIR.GotoArgs(target, _) | Throw(target, _) ->
                if isTop then entryTargets.Add target
                linear <- false
            | Js.IR.LowIR.Return _ | TailCall _ | TailJump _ | ThrowWithUnwind _ ->
                linear <- false
    if defs.Count > 0 then
        let idxByName = System.Collections.Generic.Dictionary<string, int>(defs.Count, System.StringComparer.Ordinal)
        for i = 0 to defs.Count - 1 do
            let name, _, _ = defs.[i]
            if not (idxByName.ContainsKey name) then idxByName.[name] <- i + 1
        let blockCount = defs.Count + 1
        let collectDirectSuccs (body: Expr) : Rbt.Compiler.Core.BlockId[] =
            let seen = System.Collections.Generic.HashSet<int>()
            let out = ResizeArray<Rbt.Compiler.Core.BlockId>()
            let st = System.Collections.Generic.Stack<Expr>()
            st.Push body
            while st.Count > 0 do
                let mutable node = st.Pop()
                let mutable walkLin = true
                while walkLin do
                    match node with
                    | Js.IR.LowIR.Goto t | Js.IR.LowIR.GotoArgs(t, _) | Throw(t, _) ->
                        match idxByName.TryGetValue t with
                        | true, bi when seen.Add bi -> out.Add(Rbt.Compiler.Core.BlockId.ofIndex bi)
                        | _ -> ()
                        walkLin <- false
                    | MultiLabel blocks ->
                        match blocks with
                        | (firstName, _, _) :: _ ->
                            match idxByName.TryGetValue firstName with
                            | true, bi when seen.Add bi -> out.Add(Rbt.Compiler.Core.BlockId.ofIndex bi)
                            | _ -> ()
                        | [] -> ()
                        walkLin <- false
                    | Label(name, b) ->
                        match idxByName.TryGetValue name with
                        | true, bi when seen.Add bi -> out.Add(Rbt.Compiler.Core.BlockId.ofIndex bi)
                        | _ -> ()
                        walkLin <- false
                    | CaseTaggedBool(_, thn, els) | CaseRawBool(_, thn, els) ->
                        st.Push els
                        node <- thn
                    | Switch(_, _, cases, def) ->
                        st.Push def
                        for _, arm in cases do st.Push arm
                        walkLin <- false
                    | Loop(_, _, _, b, after) ->
                        st.Push after
                        node <- b
                    | PushCatchFrame(_, handler, b, after) ->
                        match idxByName.TryGetValue handler with
                        | true, bi when seen.Add bi -> out.Add(Rbt.Compiler.Core.BlockId.ofIndex bi)
                        | _ -> ()
                        st.Push after
                        node <- b
                    | PushCatch(handler, b) ->
                        match idxByName.TryGetValue handler with
                        | true, bi when seen.Add bi -> out.Add(Rbt.Compiler.Core.BlockId.ofIndex bi)
                        | _ -> ()
                        node <- b
                    | LetAtom(_, _, b) | LetPrim(_, _, _, b) | LetLoad(_, _, _, b) | Store(_, _, _, b)
                    | LetPtrAdd(_, _, _, b) | LetHeapLoad(_, _, _, _, b) | HeapStore(_, _, _, _, b)
                    | LetAllocPtr(_, b) | SetAllocPtr(_, b) | LetStackAlloc(_, _, b)
                    | LetArgCount(_, b) | LetArgsBase(_, b)
                    | LetJsNewArray(_, _, b) | LetHeapRecord(_, _, _, b)
                    | LetICGet(_, _, _, _, b) | LetICSet(_, _, _, _, _, _, _, b)
                    | Call(_, _, _, b) | CallIndirect(_, _, _, b) | CallDirect(_, _, _, b)
                    | JsCall(_, _, _, _, b) | JsCallIndirect(_, _, _, _, b)
                    | PopCatch b | LetFuncAddr(_, _, b) ->
                        node <- b
                    | Js.IR.LowIR.Return _ | TailCall _ | TailJump _ | ThrowWithUnwind _ ->
                        walkLin <- false
            out.ToArray()
        let succsMap = Rbt.Compiler.Core.DenseMap.createForBlocks blockCount
        let entrySeen = System.Collections.Generic.HashSet<int>()
        let entrySuccs = ResizeArray<Rbt.Compiler.Core.BlockId>()
        for t in entryTargets do
            match idxByName.TryGetValue t with
            | true, bi when entrySeen.Add bi -> entrySuccs.Add(Rbt.Compiler.Core.BlockId.ofIndex bi)
            | _ -> ()
        Rbt.Compiler.Core.DenseMap.set succsMap (Rbt.Compiler.Core.BlockId.ofIndex 0) (entrySuccs.ToArray())
        for i = 0 to defs.Count - 1 do
            let _, _, body = defs.[i]
            Rbt.Compiler.Core.DenseMap.set succsMap (Rbt.Compiler.Core.BlockId.ofIndex (i + 1)) (collectDirectSuccs body)
        let cfg : Rbt.Compiler.Core.CfgView =
            { Entry = Rbt.Compiler.Core.BlockId.ofIndex 0
              BlockCount = blockCount
              Succs = succsMap }
        let dom = Rbt.Compiler.Core.Dominators.computeChk cfg
        let loops = Rbt.Compiler.Core.Cfg.naturalLoops cfg dom
        if loops.Length > 0 then
            let blockDepth = Array.zeroCreate<int> blockCount
            for lp in loops do
                for bi = 0 to blockCount - 1 do
                    if Rbt.Compiler.Core.DenseBitset.contains lp.Body (Rbt.Compiler.Core.BlockId.ofIndex bi) then
                        blockDepth.[bi] <- blockDepth.[bi] + 1
            for i = 0 to defs.Count - 1 do
                let d = blockDepth.[i + 1]
                if d > 0 then
                    let _, pars, body = defs.[i]
                    let bump (v: VReg) =
                        let lt = lifetimeOf v
                        if d > lt.LoopDepth then lt.LoopDepth <- d
                    for p in pars do bump p
                    let st = System.Collections.Generic.Stack<Expr>()
                    st.Push body
                    while st.Count > 0 do
                        let node = st.Pop()
                        LowIR.nodeRegisters node bump
                        match node with
                        | MultiLabel _ | Label _ -> ()
                        | _ -> LowIR.iterExprSteps (fun c -> st.Push c) node

/// Color potentially large frames and functions with many traced values:
/// even a sub-page frame can need a multiword root bitmap. Each binding is a write
/// point: its destination (even a dead result) and all live inputs must occupy
/// distinct colors there, except for a dying raw carry copied to another block.
/// This includes lowered parallel-copy temporaries,
/// successor live-ins on back edges, and call operands. Numbering the points
/// doesn't impose a linear lifetime: each vreg has as many ranges as needed.
let private planHomes globalRegisters (ctx: AllocCtx) (pars: VReg list) expr =
    // A label can be emitted before the block that defines a live-in. Keep
    // its chosen home stable across emission of all predecessors and siblings.
    for KeyValue(_, live) in ctx.LabelLiveIns do
        for v in typedLiveRegs ctx.LiveRegisters live do
            if not (isRootReg v) then ctx.ReleaseProtected.Add v |> ignore
    let bindings = ctx.VRegBindCounts.Count + pars.Length
    // Root bindings aren't released by the local allocator. Once a frame can
    // exceed one bitmap word, color it if roots alone can exhaust disp8 slots.
    let manyRoots () =
        let mutable roots = 0
        use iter = (ctx.VRegBindCounts.Keys :> seq<VReg>).GetEnumerator()
        while roots < 16 && iter.MoveNext() do
            if isRootReg iter.Current then roots <- roots + 1
        roots >= 16
    // The direct CFG emitter computes cross-call liveness first. Plan across
    // blocks as soon as bindings can exhaust the register bank, but leave
    // catch save/restore and its pinned homes entirely local.
    let globalHomes = globalRegisters && ctx.ExnChainSlot.IsNone
    let useCoalescing = coalesceRaEnabled ()
    let shouldPlan =
        ctx.LocalRaEnabled
        && ((globalHomes && (bindings > ctx.AllocatableRegs.Length
                             || (useCoalescing && (bindings > 2 || ctx.DoubleFloatVRegs.Count > 0 || not pars.IsEmpty))))
            || bindings > 4096 / sizeof<int64>
            || (bindings > 64 && manyRoots ()))
    if shouldPlan then
        freeVRegsCached ctx expr |> ignore
        // By dense index; `others` holds parameters no node names.
        let byIndex: SpillLifetime array = Array.zeroCreate ctx.LiveRegisters.Count
        let others = System.Collections.Generic.Dictionary<VReg, SpillLifetime>()
        let pinned = System.Collections.Generic.HashSet<VReg>()
        let mutable point = 0
        let mutable peak = 0
        let newLifetime v =
            let crossings =
                match ctx.CallCrossings.TryGetValue v with
                | true, c -> c
                | _ -> 0
            { VReg = v; Ranges = ResizeArray(); Points = 0; Join = false; LoopDepth = 0; CallCrossings = crossings }
        let lifetimeOf (v: VReg) =
            let d = ctx.LiveRegisters.Dense v.Id
            if d >= 0 then
                let mutable value = byIndex.[d]
                if isNull (box value) then
                    value <- newLifetime v
                    byIndex.[d] <- value
                value
            else
                match others.TryGetValue v with
                | true, value -> value
                | _ ->
                    let value = newLifetime v
                    others.Add(v, value)
                    value
        let occupy v =
            let lifetime = lifetimeOf v
            let ranges = lifetime.Ranges
            let last = ranges.Count - 1
            if last < 0 then
                ranges.Add(struct (point, point))
                lifetime.Points <- 1
            else
                let struct (first, finish) = ranges.[last]
                if finish <> point then
                    if finish + 1 = point then ranges.[last] <- struct (first, point)
                    else ranges.Add(struct (point, point))
                    lifetime.Points <- lifetime.Points + 1
        // The prologue loads even unused parameters. It may not clobber a
        // later-used parameter as it does so.
        List.iter occupy pars
        let occupyInput d = occupy ctx.LiveRegisters.[d]
        let mutable hasImplicitFallthrough = false
        let published = if globalHomes then Array.zeroCreate<bool> byIndex.Length else Array.empty
        let markPublished d = published.[d] <- true
        let copyPairs = ResizeArray<struct (VReg * VReg)>()
        let callArgPrefPairs = ResizeArray<struct (VReg * DirectArgLoc)>()
        let rematConstCandidates = System.Collections.Generic.Dictionary<VReg, int64>()
        let rematFrameAddrCandidates = System.Collections.Generic.HashSet<VReg>()
        let callPoints = ResizeArray<int>()
        let labelParams = System.Collections.Generic.Dictionary<string, VReg list>()
        let gotoEdges = ResizeArray<string * Atom list>()
        let bindCountOf (v: VReg) =
            match ctx.VRegBindCounts.TryGetValue v with
            | true, c -> c
            | false, _ -> 0
        for KeyValue(node, live) in ctx.FreeVRegsCache do
            peak <- max peak (LiveBits.count live)
            match node with
            | LetICGet(v, _, _, _, body)
            | LetICSet(v, _, _, _, _, _, _, body)
            | LetPrim(v, LowJsOp _, _, body) when globalHomes ->
                // These miss paths publish only live-through values in the
                // caller's bitmap. Don't force dying inputs into stack homes.
                let except = ctx.LiveRegisters.Dense v.Id
                LiveBits.iter (fun d -> if d <> except then markPublished d) (freeVRegsCached ctx body)
                callPoints.Add (point + 1)
            | Call(_, calleeName, args, _) when globalHomes ->
                LiveBits.iter markPublished live
                callPoints.Add (point + 1)
                match Map.tryFind calleeName ctx.DirectRegCallSigs with
                | Some sig_ when args.Length = sig_.ArgLocs.Length ->
                    args |> List.iteri (fun i a ->
                        match a with
                        | Vreg v when not (isRootReg v) -> callArgPrefPairs.Add(struct (v, sig_.ArgLocs.[i]))
                        | _ -> ())
                | _ -> ()
            | TailCall(calleeName, args) when globalHomes ->
                match Map.tryFind calleeName ctx.DirectRegCallSigs with
                | Some sig_ when args.Length = sig_.ArgLocs.Length ->
                    args |> List.iteri (fun i a ->
                        match a with
                        | Vreg v when not (isRootReg v) -> callArgPrefPairs.Add(struct (v, sig_.ArgLocs.[i]))
                        | _ -> ())
                | _ -> ()
            | TailJump _ -> ()
            | CallDirect(_, _, _, b) when globalHomes && (let rec isStub e = match e with TailJump _ -> true | LetPrim(_, _, _, nb) | LetLoad(_, _, _, nb) | LetAllocPtr(_, nb) | SetAllocPtr(_, nb) | Store(_, _, _, nb) -> isStub nb | _ -> false in isStub b) -> ()
            | CallDirect _ | CallIndirect _ | JsCall _ | JsCallIndirect _ when globalHomes ->
                LiveBits.iter markPublished live
                callPoints.Add (point + 1)
            | LetAtom(v, Lit k, _) when globalHomes && not (isRootReg v) && bindCountOf v = 1
                                        && not (ctx.ForceStackVRegs.Contains v) && not (ctx.ReleaseProtected.Contains v) ->
                rematConstCandidates.[v] <- k
            | LetStackAlloc(v, _, _) when globalHomes && not (isRootReg v) && bindCountOf v = 1
                                          && not (ctx.ForceStackVRegs.Contains v) && not (ctx.ReleaseProtected.Contains v) ->
                rematFrameAddrCandidates.Add v |> ignore
            | LetAtom(v, Vreg src, _) when globalHomes && v <> src && not (isRootReg v || isRootReg src) ->
                copyPairs.Add(struct (src, v))
            | GotoArgs(lbl, args) when globalHomes && not args.IsEmpty ->
                gotoEdges.Add(lbl, args)
            | Loop(loopVars, initValues, _, _, _) when globalHomes && loopVars.Length = initValues.Length ->
                List.iter2 (fun v a ->
                    match a with
                    | Vreg src when src <> v && not (isRootReg src || isRootReg v) ->
                        copyPairs.Add(struct (src, v))
                    | _ -> ()) loopVars initValues
            | PushCatch(handler, _) ->
                // The handler can run from a call in a different block. Keep
                // its stack inputs private throughout the frame, not just at
                // syntactic throws. Register restoration remains unchanged.
                match ctx.LabelLiveIns.TryFind handler with
                | Some live -> pinned.UnionWith(typedLiveRegs ctx.LiveRegisters live)
                | None -> ()
            | PushCatchFrame(_, _, _, handler) -> pinned.UnionWith(typedLiveRegs ctx.LiveRegisters (freeVRegsCached ctx handler))
            | MultiLabel [] -> hasImplicitFallthrough <- true
            | MultiLabel blocks when globalHomes ->
                // Prioritize the parameters of shared continuations. An
                // identity backedge counts even though it emits no copy.
                for name, parameters, _ in blocks do
                    if not parameters.IsEmpty then
                        labelParams.[name] <- parameters
                    if not parameters.IsEmpty && labelRefCount ctx name > 1 then
                        for v in parameters do
                            if not (isRootReg v) then (lifetimeOf v).Join <- true
            | _ -> ()
            match exprBinder node with
            | ValueSome v ->
                point <- point + 1
                // A split continuation can forward a carry under a fresh
                // parameter. At a scheduled copy, live-out plus the write
                // excludes only a dying source: later moves (including
                // cycle saves) and every other overlap still interfere.
                match node with
                | LetAtom(_, Vreg src, tail) when globalHomes &&
                        not (isRootReg v || isRootReg src) ->
                    LiveBits.iter occupyInput ctx.FreeVRegsCache.[tail]
                | _ -> LiveBits.iter occupyInput live
                occupy v
            | ValueNone -> ()
        // Empty groups fall through to the emitter continuation, which has no
        // explicit LowIR edge. Don't overlay slots without a liveness proof.
        if not hasImplicitFallthrough then
            if globalHomes && not loopDepthRaDisabled then
                annotateLoopDepths expr lifetimeOf
            let values =
                Seq.append (byIndex |> Seq.filter (fun v -> not (isNull (box v)))) others.Values
                |> Seq.filter (fun v -> not (pinned.Contains v.VReg)) |> Seq.toArray
            System.Array.Sort(values, System.Comparison(fun a b ->
                // Keep call-crossing and non-call-crossing values grouped by bank
                // (callee vs caller registers are disjoint), then pack from the end
                // so higher LoopDepth values claim registers before outer/cold ones.
                let aCalls = if a.CallCrossings > 0 then 1 else 0
                let bCalls = if b.CallCrossings > 0 then 1 else 0
                let byBank = compare aCalls bCalls
                if byBank <> 0 then byBank
                else
                    let byDepth = compare a.LoopDepth b.LoopDepth
                    if byDepth <> 0 then byDepth
                    else
                        let byCalls = compare a.CallCrossings b.CallCrossings
                        if byCalls <> 0 then byCalls
                        else
                            let byLength = if a.Join <> b.Join then compare a.Join b.Join else compare b.Points a.Points
                            if byLength <> 0 then byLength else compare a.VReg.Id b.VReg.Id))
            // A window (64 registers, or 32 homes per class) uses one word per
            // point, independent of the total number of colors. There is no
            // quadratic interference graph.
            let occupied = Array.zeroCreate<uint64> (point + 1)
            let colors = System.Collections.Generic.Dictionary<VReg, int>(values.Length)
            let conflictsAt (v: SpillLifetime) =
                let mutable conflicts = 0UL
                let mutable r = 0
                while r < v.Ranges.Count && conflicts <> System.UInt64.MaxValue do
                    let struct (first, finish) = v.Ranges.[r]
                    for p = first to finish do conflicts <- conflicts ||| occupied.[p]
                    r <- r + 1
                conflicts
            let reserve (v: SpillLifetime) bit =
                let mask = 1UL <<< bit
                for struct (first, finish) in v.Ranges do
                    for p = first to finish do occupied.[p] <- occupied.[p] ||| mask
            let mutable start = 0
            let mutable pending = values.Length
            if globalHomes then
                // Collect Goto -> MultiLabel phi/loop-backedge move-coalescing pairs
                for lbl, args in gotoEdges do
                    match labelParams.TryGetValue lbl with
                    | true, ps when ps.Length = args.Length ->
                        List.iter2 (fun a p ->
                            match a with
                            | Vreg src when src <> p && not (isRootReg src || isRootReg p) ->
                                copyPairs.Add(struct (src, p))
                            | _ -> ()) args ps
                    | _ -> ()
                let gprRegs = List.toArray ctx.AllocatableRegs
                let fprRegs = List.toArray ctx.AllocatableFRegs
                let hasFpr = fprRegs.Length > 0
                let fpClassOf (v: SpillLifetime) =
                    if not hasFpr || not (ctx.DoubleFloatVRegs.Contains v.VReg) || ctx.ForceStackVRegs.Contains v.VReg then 0
                    elif ctx.VRegsLiveAcrossCalls.Contains v.VReg then
                        if ctx.CalleeSavedFRegs.IsEmpty then 0 else 2
                    else 1
                let isFpCandidate (v: SpillLifetime) = fpClassOf v <> 0
                let isColorCandidate (includeSinglePoint: bool) (v: SpillLifetime) =
                    not (isRootReg v.VReg)
                    && not (ctx.ForceStackVRegs.Contains v.VReg)
                    && (includeSinglePoint || v.Points > 1 || isFpCandidate v || v.Join || rematConstCandidates.ContainsKey v.VReg || rematFrameAddrCandidates.Contains v.VReg)

                if useCoalescing && values.Length <= 512 then
                    // Wave 4: Multi-class coalescing, biased-coloring, rematerialization-aware
                    // Chaitin-Briggs allocator powered by Rbt.Compiler.Core.RegAlloc.colorCoalescingMultiInterval!
                    let includeSingles = values.Length <= 384
                    let candIdxByVReg = System.Collections.Generic.Dictionary<VReg, int>(values.Length)
                    let cands = ResizeArray<SpillLifetime>(values.Length)
                    let spilledSuffix = ResizeArray<SpillLifetime>(values.Length)
                    for i = 0 to values.Length - 1 do
                        let v = values.[i]
                        if isColorCandidate includeSingles v && v.Ranges.Count > 0 then
                            candIdxByVReg.[v.VReg] <- cands.Count
                            cands.Add v
                        else
                            spilledSuffix.Add v
                    let nCands = cands.Count
                    if nCands > 0 then
                        let coreRanges = Rbt.Compiler.Core.DenseMap.createForVRegs nCands
                        let multiIntervals = Array.zeroCreate<struct (int * int)[]> nCands
                        let coreCosts = Rbt.Compiler.Core.DenseMap.createForVRegs nCands
                        let corePre = Rbt.Compiler.Core.DenseMap.createForVRegs nCands
                        let coreRemat = Rbt.Compiler.Core.DenseMap.createForVRegs nCands
                        let regHintList = ResizeArray<Rbt.Compiler.Core.RegHint>()
                        let moveHintList = ResizeArray<Rbt.Compiler.Core.MoveHint>()
                        let hotIntervals = ResizeArray<struct (int * int)>()

                        let pow10 (d: int) : int64 =
                            let clamped = max 0 (min 5 d)
                            let mutable acc = 1L
                            for _ = 1 to clamped do acc <- acc * 10L
                            acc

                        for idx = 0 to nCands - 1 do
                            let sl = cands.[idx]
                            let vrId = Rbt.Compiler.Core.VRegId.ofIndex idx
                            let struct (minS, _) = sl.Ranges.[0]
                            let struct (_, maxE) = sl.Ranges.[sl.Ranges.Count - 1]
                            let regCls = fpClassOf sl
                            let lr : Rbt.Compiler.Core.LiveRange =
                                { VReg = vrId
                                  Start = Rbt.Compiler.Core.InstrId.ofIndex minS
                                  End = Rbt.Compiler.Core.InstrId.ofIndex (maxE + 1)
                                  RegClass = regCls }
                            Rbt.Compiler.Core.DenseMap.set coreRanges vrId lr
                            multiIntervals.[idx] <- sl.Ranges.ToArray()
                            let baseWeight = pow10 sl.LoopDepth
                            let joinBonus = if sl.Join then 3L else 1L
                            let cost = max 2L (baseWeight * joinBonus * int64 (max 1 sl.Points))
                            Rbt.Compiler.Core.DenseMap.set coreCosts vrId cost
                            if sl.LoopDepth > 0 && maxE > minS then
                                hotIntervals.Add(struct (minS, maxE + 1))

                            // Constant / frame-address rematerialization metadata
                            match rematConstCandidates.TryGetValue sl.VReg with
                            | true, k ->
                                let kind = if regCls <> 0 then Rbt.Compiler.Core.RematKind.RematConstFloat else Rbt.Compiler.Core.RematKind.RematConstInt
                                let spec : Rbt.Compiler.Core.RematSpec = { Kind = kind; Payload = k; Cost = 1L }
                                Rbt.Compiler.Core.DenseMap.set coreRemat vrId spec
                            | false, _ ->
                                if rematFrameAddrCandidates.Contains sl.VReg then
                                    let spec : Rbt.Compiler.Core.RematSpec = { Kind = Rbt.Compiler.Core.RematKind.RematFrameAddr; Payload = 0L; Cost = 1L }
                                    Rbt.Compiler.Core.DenseMap.set coreRemat vrId spec

                            // Bank preference hints: call-crossing VRegs prefer callee-saved regs so they need
                            // zero caller save/restore; non-call-crossing VRegs naturally prefer caller-saved regs
                            // (listed first in classConfigs).
                            if ctx.VRegsLiveAcrossCalls.Contains sl.VReg then
                                let w = 4L * int64 (max 1 sl.CallCrossings)
                                if regCls = 0 then
                                    for r in ctx.CalleeSavedRegs do
                                        regHintList.Add { VReg = vrId; Preferred = Rbt.Compiler.Core.PhysReg.ofIndex (int r); Weight = w }

                        // Incoming direct-register-call parameter hints
                        match Map.tryFind CodegenThread.CurrentCompileFuncName ctx.DirectRegCallSigs with
                        | Some sig_ when pars.Length = sig_.ArgLocs.Length ->
                            pars |> List.iteri (fun i p ->
                                match candIdxByVReg.TryGetValue p with
                                | true, idx ->
                                    let vrId = Rbt.Compiler.Core.VRegId.ofIndex idx
                                    match sig_.ArgLocs.[i] with
                                    | ArgGpr r when not (isFpCandidate cands.[idx]) ->
                                        let pref = if r = Reg.R1 then Reg.R11 else r
                                        if List.contains pref ctx.AllocatableRegs then
                                            regHintList.Add { VReg = vrId; Preferred = Rbt.Compiler.Core.PhysReg.ofIndex (int pref); Weight = 12L }
                                    | ArgFpr f when fpClassOf cands.[idx] = 1 ->
                                        regHintList.Add { VReg = vrId; Preferred = Rbt.Compiler.Core.PhysReg.ofIndex (int f); Weight = 12L }
                                    | _ -> ()
                                | false, _ -> ())
                        | _ -> ()

                        // Outgoing direct-call argument hints
                        for struct (v, argLoc) in callArgPrefPairs do
                            match candIdxByVReg.TryGetValue v with
                            | true, idx ->
                                let vrId = Rbt.Compiler.Core.VRegId.ofIndex idx
                                let w = max 6L (pow10 cands.[idx].LoopDepth)
                                match argLoc with
                                | ArgGpr r when r <> Reg.R1 && not (isFpCandidate cands.[idx]) && List.contains r ctx.AllocatableRegs ->
                                    regHintList.Add { VReg = vrId; Preferred = Rbt.Compiler.Core.PhysReg.ofIndex (int r); Weight = w }
                                | ArgFpr f when fpClassOf cands.[idx] = 1 ->
                                    regHintList.Add { VReg = vrId; Preferred = Rbt.Compiler.Core.PhysReg.ofIndex (int f); Weight = w }
                                | _ -> ()
                            | false, _ -> ()

                        // Copy / Phi (loop back-edge) move-coalescing hints
                        for struct (src, dst) in copyPairs do
                            match candIdxByVReg.TryGetValue src, candIdxByVReg.TryGetValue dst with
                            | (true, si), (true, di) when si <> di && fpClassOf cands.[si] = fpClassOf cands.[di] ->
                                let d = max cands.[si].LoopDepth cands.[di].LoopDepth
                                let w = 5L * pow10 d
                                moveHintList.Add
                                    { Src = Rbt.Compiler.Core.VRegId.ofIndex si
                                      Dst = Rbt.Compiler.Core.VRegId.ofIndex di
                                      Weight = w }
                            | _ -> ()

                        // Detect hot-loop / cold-call split candidates via Core's planLiveRangeSplits
                        let splitHotSet = System.Collections.Generic.HashSet<int>()
                        if callPoints.Count > 0 && hotIntervals.Count > 0 then
                            let splits =
                                Rbt.Compiler.Core.RegAlloc.planLiveRangeSplits
                                    nCands coreRanges (hotIntervals.ToArray()) (callPoints.ToArray())
                            for sp in splits do
                                splitHotSet.Add(Rbt.Compiler.Core.VRegId.index sp.OriginalVReg) |> ignore

                        let gprPhys = gprRegs |> Array.map (fun r -> Rbt.Compiler.Core.PhysReg.ofIndex (int r))
                        let callerFprPhys = ctx.CallerSavedFRegs |> List.toArray |> Array.map (fun f -> Rbt.Compiler.Core.PhysReg.ofIndex (int f))
                        let calleeFprPhys = ctx.CalleeSavedFRegs |> List.toArray |> Array.map (fun f -> Rbt.Compiler.Core.PhysReg.ofIndex (int f))
                        let classConfigs : Rbt.Compiler.Core.RegClassConfig[] =
                            if calleeFprPhys.Length > 0 then
                                [| { ClassId = 0; Regs = gprPhys; OccupancyTiers = [| gprPhys.Length |]; OccupancySpillThreshold = 0L }
                                   { ClassId = 1; Regs = callerFprPhys; OccupancyTiers = [| callerFprPhys.Length |]; OccupancySpillThreshold = 0L }
                                   { ClassId = 2; Regs = calleeFprPhys; OccupancyTiers = [| calleeFprPhys.Length |]; OccupancySpillThreshold = 0L } |]
                            else
                                [| { ClassId = 0; Regs = gprPhys; OccupancyTiers = [| gprPhys.Length |]; OccupancySpillThreshold = 0L }
                                   { ClassId = 1; Regs = callerFprPhys; OccupancyTiers = [| callerFprPhys.Length |]; OccupancySpillThreshold = 0L } |]

                        let res =
                            Rbt.Compiler.Core.RegAlloc.colorCoalescingMultiInterval
                                nCands coreRanges multiIntervals classConfigs coreCosts corePre
                                (moveHintList.ToArray()) (regHintList.ToArray()) coreRemat

                        if res.CoalescedMoves > 0 then
                            System.Threading.Interlocked.Add(&diagWave4CoalescedMoves, int64 res.CoalescedMoves) |> ignore

                        let usedGprSet = System.Collections.Generic.HashSet<Reg>()
                        let usedFprSet = System.Collections.Generic.HashSet<FReg>()
                        for idx = 0 to nCands - 1 do
                            let sl = cands.[idx]
                            let vrId = Rbt.Compiler.Core.VRegId.ofIndex idx
                            if Rbt.Compiler.Core.DenseBitset.contains res.Rematerialized vrId then
                                match rematConstCandidates.TryGetValue sl.VReg with
                                | true, k ->
                                    let loc = RematConst k
                                    ctx.VRegLoc.Add(sl.VReg, loc)
                                    noteLocBinding ctx loc
                                    System.Threading.Interlocked.Increment(&diagWave4RematVRegs) |> ignore
                                | false, _ ->
                                    if rematFrameAddrCandidates.Contains sl.VReg then
                                        // Placeholder offset 0; LetStackAlloc assigns actual [FP + baseOff] on emission.
                                        ctx.RematFrameAddrs.[sl.VReg] <- 0
                                        System.Threading.Interlocked.Increment(&diagWave4RematVRegs) |> ignore
                                    else
                                        spilledSuffix.Add sl
                            else
                                match Rbt.Compiler.Core.DenseMap.tryGet res.Allocations vrId with
                                | ValueSome (Rbt.Compiler.Core.Allocation.Reg pr) ->
                                    if isFpCandidate sl then
                                        let freg : FReg = enum<FReg> (Rbt.Compiler.Core.PhysReg.index pr)
                                        let loc = InFReg freg
                                        ctx.VRegLoc.Add(sl.VReg, loc)
                                        noteLocBinding ctx loc
                                        usedFprSet.Add freg |> ignore
                                        System.Threading.Interlocked.Increment(&diagWave4FpRegVRegs) |> ignore
                                        if ctx.VRegsLiveAcrossCalls.Contains sl.VReg && ctx.CallerSavedFRegSet.Contains freg && (splitHotSet.Contains idx || sl.LoopDepth > 0) then
                                            System.Threading.Interlocked.Increment(&diagWave4SplitHotVRegs) |> ignore
                                    else
                                        let reg : Reg = enum<Reg> (Rbt.Compiler.Core.PhysReg.index pr)
                                        let loc = InReg reg
                                        ctx.VRegLoc.Add(sl.VReg, loc)
                                        noteLocBinding ctx loc
                                        usedGprSet.Add reg |> ignore
                                        if isUnlockedExtraReg reg then
                                            System.Threading.Interlocked.Increment(&diagWave4UnlockedRegVRegs) |> ignore
                                        if ctx.VRegsLiveAcrossCalls.Contains sl.VReg && ctx.CallerSavedRegSet.Contains reg && (splitHotSet.Contains idx || sl.LoopDepth > 0) then
                                            System.Threading.Interlocked.Increment(&diagWave4SplitHotVRegs) |> ignore
                                | _ ->
                                    spilledSuffix.Add sl

                        for reg in usedGprSet do
                            ctx.FreeRegs <- List.filter ((<>) reg) ctx.FreeRegs
                            if ctx.CallerSavedRegSet.Contains reg then ctx.AllocatedCallerSaved.Add reg |> ignore
                            elif not ctx.IsMainEntry && ctx.CalleeSavedRegSet.Contains reg then ctx.UsedCalleeSaved.Add reg |> ignore
                        for freg in usedFprSet do
                            ctx.FreeFRegs <- List.filter ((<>) freg) ctx.FreeFRegs
                            if ctx.CallerSavedFRegSet.Contains freg then ctx.AllocatedCallerSavedFRegs.Add freg |> ignore
                            elif ctx.CalleeSavedFRegSet.Contains freg then ctx.UsedCalleeSavedFRegs.Add freg |> ignore

                    // Compact remaining spilled/root VRegs into values[0..pending-1]
                    start <- 0
                    pending <- spilledSuffix.Count
                    for i = 0 to pending - 1 do
                        values.[i] <- spilledSuffix.[i]
                else
                    // Fast O(N) 64-bit window colorer for very large (>384 VReg) functions or when coalescing is off.
                    let regs = gprRegs
                    let caller = (1UL <<< ctx.CallerSavedRegs.Length) - 1UL
                    let callee = ((1UL <<< regs.Length) - 1UL) &&& ~~~caller
                    let mutable used = 0UL
                    let fpOccupied = if hasFpr then Array.zeroCreate<uint64> (point + 1) else [||]
                    let fpCaller = (1UL <<< ctx.CallerSavedFRegs.Length) - 1UL
                    let fpCallee = ((1UL <<< fprRegs.Length) - 1UL) &&& ~~~fpCaller
                    let mutable fpUsed = 0UL
                    let fpConflictsAt (v: SpillLifetime) =
                        let mutable c = 0UL
                        for struct (first, finish) in v.Ranges do
                            for p = first to finish do c <- c ||| fpOccupied.[p]
                        c
                    let fpReserve (v: SpillLifetime) bit =
                        let mask = 1UL <<< bit
                        for struct (first, finish) in v.Ranges do
                            for p = first to finish do fpOccupied.[p] <- fpOccupied.[p] ||| mask
                    start <- values.Length
                    for i = values.Length - 1 downto 0 do
                        let v = values.[i]
                        if isFpCandidate v && (v.Points > 1 || v.Join) then
                            let crossCall = ctx.VRegsLiveAcrossCalls.Contains v.VReg
                            let pref = if crossCall then fpCallee else fpCaller
                            let c = fpConflictsAt v
                            let avail1 = pref &&& ~~~c
                            let avail =
                                if avail1 <> 0UL then avail1
                                elif not crossCall then (fpCaller ||| fpCallee) &&& ~~~c
                                else 0UL
                            if avail = 0UL then
                                start <- start - 1
                                values.[start] <- v
                            else
                                let bit = System.Numerics.BitOperations.TrailingZeroCount avail
                                fpReserve v bit
                                fpUsed <- fpUsed ||| (1UL <<< bit)
                                let loc = InFReg fprRegs.[bit]
                                ctx.VRegLoc.Add(v.VReg, loc)
                                noteLocBinding ctx loc
                                System.Threading.Interlocked.Increment(&diagWave4FpRegVRegs) |> ignore
                        else
                            let available =
                                if isRootReg v.VReg || v.Points <= 1 then 0UL
                                else
                                    let c = conflictsAt v
                                    let pref = if ctx.VRegsLiveAcrossCalls.Contains v.VReg then callee else caller
                                    let a1 = pref &&& ~~~c
                                    if a1 <> 0UL then a1
                                    elif v.LoopDepth > 0 || not (ctx.VRegsLiveAcrossCalls.Contains v.VReg) then
                                        (caller ||| callee) &&& ~~~c
                                    else 0UL
                            if available = 0UL then
                                start <- start - 1
                                values.[start] <- v
                            else
                                let bit = System.Numerics.BitOperations.TrailingZeroCount available
                                reserve v bit
                                used <- used ||| (1UL <<< bit)
                                let reg = regs.[bit]
                                let loc = InReg reg
                                ctx.VRegLoc.Add(v.VReg, loc)
                                noteLocBinding ctx loc
                                if isUnlockedExtraReg reg then
                                    System.Threading.Interlocked.Increment(&diagWave4UnlockedRegVRegs) |> ignore
                    for i = 0 to regs.Length - 1 do
                        if used &&& (1UL <<< i) <> 0UL then
                            let reg = regs.[i]
                            ctx.FreeRegs <- List.filter ((<>) reg) ctx.FreeRegs
                            if ctx.CallerSavedRegSet.Contains reg then ctx.AllocatedCallerSaved.Add reg |> ignore
                            elif not ctx.IsMainEntry && ctx.CalleeSavedRegSet.Contains reg then ctx.UsedCalleeSaved.Add reg |> ignore
                    for i = 0 to fprRegs.Length - 1 do
                        if fpUsed &&& (1UL <<< i) <> 0UL then
                            let freg = fprRegs.[i]
                            ctx.FreeFRegs <- List.filter ((<>) freg) ctx.FreeFRegs
                            if ctx.CallerSavedFRegSet.Contains freg then ctx.AllocatedCallerSavedFRegs.Add freg |> ignore
                            elif ctx.CalleeSavedFRegSet.Contains freg then ctx.UsedCalleeSavedFRegs.Add freg |> ignore
                    pending <- values.Length - start
                    System.Array.Clear occupied
            // Never overlay a tagged slot with an untraced word: the low color
            // bit is the class. Classes can't share a home, so they don't
            // interfere either. Each has half of every point's word: raw values
            // the low 32 bits, roots the high 32.
            let mutable baseColor = 0
            let mutable count = 0
            while pending > 0 do
                let mutable deferred = 0
                for i = start to start + pending - 1 do
                    let v = values.[i]
                    let cls = if isRootReg v.VReg then 1 else 0
                    let shift = 32 * cls
                    let available = ~~~(uint32 (conflictsAt v >>> shift))
                    if available = 0u then
                        values.[deferred] <- v
                        deferred <- deferred + 1
                    else
                        let bit = System.Numerics.BitOperations.TrailingZeroCount available
                        let color = 2 * (baseColor + bit) + cls
                        colors.Add(v.VReg, color)
                        count <- max count (color + 1)
                        reserve v (shift + bit)
                pending <- deferred
                start <- 0
                if deferred > 0 then
                    System.Array.Clear occupied
                    baseColor <- baseColor + 32
            ctx.SpillColors <-
                Some { Colors = colors; Offsets = Array.zeroCreate count
                       RegisterBindings = System.Collections.Generic.HashSet(); PeakLive = peak }
            // Verify zero live-range register interference on globalHomes assignments (GPR + FP!)
            if postRaVerifyEnabled && globalHomes then
                let homes = System.Collections.Generic.Dictionary<VReg, PostRaVerify.AllocatedHome>(ctx.VRegLoc.Count)
                for KeyValue(vr, loc) in ctx.VRegLoc do
                    match loc with
                    | InReg reg -> homes.[vr] <- PostRaVerify.RegHome reg
                    | InFReg freg -> homes.[vr] <- PostRaVerify.FRegHome freg
                    | Stack off -> homes.[vr] <- PostRaVerify.StackHome off
                    | RematConst _ | RematFrameAddr _ -> homes.[vr] <- PostRaVerify.RematHome
                let ltSpecs =
                    Seq.append (byIndex |> Seq.filter (fun v -> not (isNull (box v)))) others.Values
                    |> Seq.filter (fun v -> not (pinned.Contains v.VReg))
                    |> Seq.map (fun sl ->
                        { PostRaVerify.VReg = sl.VReg
                          PostRaVerify.IsRoot = isRootReg sl.VReg
                          PostRaVerify.Ranges = sl.Ranges.ToArray() })
                    |> Seq.toArray
                let raErrs = PostRaVerify.verifyPlannedInterference CodegenThread.CurrentCompileFuncName homes ltSpecs
                if not raErrs.IsEmpty then
                    failwith (PostRaVerify.formatFailure ("planHomes:" + CodegenThread.CurrentCompileFuncName) raErrs)
            // At a collecting call a register root needs both a spill and
            // a reload. Prefer a colored stack location for these roots.
            for d = 0 to published.Length - 1 do
                if published.[d] then
                    let v = ctx.LiveRegisters.[d]
                    if isRootReg v then allocateHome ctx v true |> ignore

let private planSpills ctx pars expr = planHomes false ctx pars expr

// A lowered edge writes its parameters just like ordinary bindings. Parameters
// of disjoint blocks can therefore share a register under the same interference
// proof as a spill slot. Only share newly reserved, permanently protected
// inputs in this group: no existing aliases, no roots and no release/rebinding.
let private allocateBlockParams (ctx: AllocCtx) (blocks: (string * VReg list * Expr) list) =
    match ctx.SpillColors with
    | Some plan when not ctx.FreeRegs.IsEmpty || not ctx.FreeFRegs.IsEmpty ->
        let homes = System.Collections.Generic.Dictionary<int * bool, Location>()
        for _, pars, _ in blocks do
            for vr in pars do
                let isFp = ctx.DoubleFloatVRegs.Contains vr && not ctx.AllocatableFRegs.IsEmpty
                match plan.Colors.TryGetValue vr with
                | true, color when not (isRootReg vr) && ctx.ReleaseProtected.Contains vr && not (ctx.ForceStackVRegs.Contains vr || ctx.VRegLoc.ContainsKey vr) ->
                    match homes.TryGetValue((color, isFp)) with
                    | true, loc ->
                        ctx.VRegLoc.Add(vr, loc)
                        noteLocBinding ctx loc
                        // RegisterBindings tracks releases and temporary branch
                        // protections. This alias is protected for the whole function.
                    | _ ->
                        match allocate ctx vr with
                        | (InReg _ | InFReg _) as loc -> homes.Add((color, isFp), loc)
                        | Stack _ | RematConst _ | RematFrameAddr _ -> ()
                | _ -> allocate ctx vr |> ignore
    | _ ->
        for _, pars, _ in blocks do
            for vr in pars do allocate ctx vr |> ignore

let private allocateLabelInputs (ctx: AllocCtx) name =
    // In particular, a call emitted before a later block's binding needs
    // the input location now to construct its saves and its GC bitmap.
    match ctx.LabelLiveIns.TryFind name with
    | Some live -> for v in typedLiveRegs ctx.LiveRegisters live do allocate ctx v |> ignore
    | None -> ()

let private releaseDeadAtomUsesWithLive (ctx: AllocCtx) (liveAfter: LiveRegSet) (atoms: Atom list) =
    if ctx.LocalRaEnabled then
        for atom in atoms do
            match atom with
            | Vreg vr when not (liveHasReg ctx.LiveRegisters liveAfter vr) ->
                // A forwarded result in R0 has no root home and dies before
                // any safepoint. Keep all other traced homes intact.
                if not (isRootReg vr) || (match ctx.VRegLoc.TryGetValue vr with true, InReg Reg.R0 -> true | _ -> false) then
                    releaseVReg ctx vr
            | _ -> ()

let private releaseDeadAtomUses (ctx: AllocCtx) (body: Expr) (atoms: Atom list) =
    if ctx.LocalRaEnabled && atoms.Length > 0 then
        let liveAfter = freeVRegsCached ctx body
        releaseDeadAtomUsesWithLive ctx liveAfter atoms

// Tie a fresh integer or FP result to its dying lhs. Keep both names until
// emission reads the operands; normal last-use release then drops the lhs.
// Never overwrite an alias, a join/catch home, or a collector-visible root.
let private allocatePrimResult (ctx: AllocCtx) vr primop args body =
    match primop, args with
    | LowOp _, Vreg src :: _ when ctx.LocalRaEnabled && not (isRootReg src || isRootReg vr)
                                 && not (ctx.ReleaseProtected.Contains src || ctx.ReleaseProtected.Contains vr)
                                 && not (ctx.ForceStackVRegs.Contains vr || ctx.VRegLoc.ContainsKey vr)
                                 && not (ctx.DoubleFloatVRegs.Contains vr) ->
        match ctx.VRegLoc.TryGetValue src with
        | true, (InReg reg as loc) when reg <> Reg.R0 && ctx.LocUsers.[loc] = 1
                                       && not (liveHasReg ctx.LiveRegisters (freeVRegsCached ctx body) src) ->
            ctx.VRegLoc.Add(vr, loc)
            noteLocBinding ctx loc
            match ctx.SpillColors with Some plan -> plan.RegisterBindings.Add vr |> ignore | None -> ()
            ctx.LocalRaRegReuses <- ctx.LocalRaRegReuses + 1
            LocalRaDiag.RegReuses <- LocalRaDiag.RegReuses + 1
            loc
        | _ -> allocate ctx vr
    | LowIntrinsic (FloatAdd | FloatSub | FloatMul | FloatDiv | FloatMin | FloatMax | FloatSqrt | FloatCeil | FloatFloor | FloatTrunc | FloatNearest), Vreg src :: _
        when ctx.LocalRaEnabled && ctx.DoubleFloatVRegs.Contains vr && ctx.DoubleFloatVRegs.Contains src
             && not (ctx.ReleaseProtected.Contains src || ctx.ReleaseProtected.Contains vr)
             && not (ctx.ForceStackVRegs.Contains vr || ctx.VRegLoc.ContainsKey vr) ->
        match ctx.VRegLoc.TryGetValue src with
        | true, (InFReg _ as loc) when ctx.LocUsers.[loc] = 1
                                       && not (liveHasReg ctx.LiveRegisters (freeVRegsCached ctx body) src) ->
            ctx.VRegLoc.Add(vr, loc)
            noteLocBinding ctx loc
            match ctx.SpillColors with Some plan -> plan.RegisterBindings.Add vr |> ignore | None -> ()
            ctx.LocalRaRegReuses <- ctx.LocalRaRegReuses + 1
            LocalRaDiag.RegReuses <- LocalRaDiag.RegReuses + 1
            loc
        | _ -> allocate ctx vr
    | _ -> allocate ctx vr

let private tryAtomInOtherReg (ctx: AllocCtx) (atom: Atom) : Reg option =
    match atom with
    | Vreg vr ->
        match ctx.VRegLoc.TryGetValue vr with
        | true, InReg reg when reg <> Reg.R0 -> Some reg
        | _ -> None
    | Lit _ -> None

/// Forward R0 only to an immediate consumer, before another safepoint or branch.
let private canForwardRaxResult (ctx: AllocCtx) (vr: VReg) (body: Expr) =
    if not ctx.LocalRaEnabled || isRootReg vr ||
       ctx.VRegLoc.ContainsKey vr || ctx.ReleaseProtected.Contains vr ||
       (match ctx.VRegBindCounts.TryGetValue vr with true, 1 -> false | _ -> true) then
        false
    else
        match body with
        | LetPrim(_, LowOp _, Vreg first :: rest, tail) when first = vr ->
            not (List.exists (function Vreg v -> v = vr | _ -> false) rest) &&
            not (liveHasReg ctx.LiveRegisters (freeVRegsCached ctx tail) vr) &&
            (match tail with CaseTaggedBool _ | CaseRawBool _ -> false | _ -> true)
        | LetLoad(_, _, Vreg input, tail) when input = vr ->
            not (liveHasReg ctx.LiveRegisters (freeVRegsCached ctx tail) vr)
        | LetPtrAdd(_, Vreg ptr, offset, tail) when ptr = vr ->
            offset <> Vreg vr &&
            not (liveHasReg ctx.LiveRegisters (freeVRegsCached ctx tail) vr)
        | Store(_, Vreg ptr, value, tail) when ptr = vr ->
            value <> Vreg vr &&
            not (liveHasReg ctx.LiveRegisters (freeVRegsCached ctx tail) vr)
        | Return(Vreg input) when input = vr ->
            true
        | _ -> false

let private bindForwardedRax (ctx: AllocCtx) (vr: VReg) =
    let loc = InReg Reg.R0
    ctx.VRegLoc.Add(vr, loc)
    noteLocBinding ctx loc
    match ctx.SpillColors with
    | Some plan -> plan.RegisterBindings.Add vr |> ignore
    | None -> ()

let private deadSingleResult (ctx: AllocCtx) (vr: VReg) body =
    match ctx.VRegBindCounts.TryGetValue vr with
    | true, 1 -> not (ctx.ReleaseProtected.Contains vr || liveHasReg ctx.LiveRegisters (freeVRegsCached ctx body) vr)
    | _ -> false

// Root publication and argument marshaling are finished before choosing
// the result home. A dying argument can now supply that home, and an unused
// result or a value returned unchanged needs no move out of R0.
let private callResultHome (ctx: AllocCtx) vr body used =
    releaseDeadAtomUses ctx body used
    if ctx.LocalRaEnabled && deadSingleResult ctx vr body then InReg Reg.R0
    elif not (ctx.DoubleFloatVRegs.Contains vr && not ctx.AllocatableFRegs.IsEmpty) && canForwardRaxResult ctx vr body then
        bindForwardedRax ctx vr
        InReg Reg.R0
    else allocate ctx vr

let private callFloatResultHome (ctx: AllocCtx) vr body used =
    releaseDeadAtomUses ctx body used
    if ctx.LocalRaEnabled && deadSingleResult ctx vr body then InFReg FReg.F0
    else allocate ctx vr

let private callerSavedRegMask =
    let mutable mask = 0
    for reg in callerSavedRegSet do mask <- mask ||| (1 <<< int reg)
    mask

/// The caller-saved registers that hold a register of (`live` without the index
/// `except`) ∪ `extra` (with `nonRootOnly`, only the non-root ones), in the order
/// of ctx.AllocatableRegs.
let private callerSavedRegsOfLive (ctx: AllocCtx) (nonRootOnly: bool) (live: LiveRegSet) (except: int) (extra: Atom list) : Reg list =
    let mutable mask = 0
    for ci = 0 to live.Length - 1 do
        let c = live.[ci]
        if not (isNull c) then
            let first = ci * c.Length
            for j = 0 to c.Length - 1 do
                let mutable bits = c.[j]
                while bits <> 0UL do
                    let d = ((first + j) <<< 6) + System.Numerics.BitOperations.TrailingZeroCount bits
                    bits <- bits &&& (bits - 1UL)
                    if d <> except then
                        let vr = ctx.LiveRegisters.[d]
                        if not (nonRootOnly && isRootReg vr) then
                            match ctx.VRegLoc.TryGetValue vr with
                            | true, InReg reg -> mask <- mask ||| (1 <<< int reg)
                            | _ -> ()
    for atom in extra do
        match atom with
        | Vreg vr when not (nonRootOnly && isRootReg vr) ->
            match ctx.VRegLoc.TryGetValue vr with
            | true, InReg reg -> mask <- mask ||| (1 <<< int reg)
            | _ -> ()
        | _ -> ()
    let mask = mask &&& ctx.CallerSavedRegMask
    if mask = 0 then [] else ctx.AllocatableRegs |> List.filter (fun reg -> mask &&& (1 <<< int reg) <> 0)

/// Live FP registers (`InFReg`) across a call site.
/// When `saveCalleeAlso` is false (internal JIT-to-JIT calls), returns only live caller-saved FRegs.
/// When `saveCalleeAlso` is true (external/C/libm/GC/indirect/IC/JS calls), returns ALL live FRegs
/// (because C SysV x64 may clobber XMM8..XMM15!).
let private liveFRegsOfLive (ctx: AllocCtx) (saveCalleeAlso: bool) (live: LiveRegSet) (except: int) (extra: Atom list) : FReg list =
    if ctx.AllocatableFRegs.IsEmpty || (ctx.AllocatedCallerSavedFRegs.Count = 0 && ctx.UsedCalleeSavedFRegs.Count = 0) then []
    else
        let mutable mask = 0
        for ci = 0 to live.Length - 1 do
            let c = live.[ci]
            if not (isNull c) then
                let first = ci * c.Length
                for j = 0 to c.Length - 1 do
                    let mutable bits = c.[j]
                    while bits <> 0UL do
                        let d = ((first + j) <<< 6) + System.Numerics.BitOperations.TrailingZeroCount bits
                        bits <- bits &&& (bits - 1UL)
                        if d <> except then
                            let vr = ctx.LiveRegisters.[d]
                            match ctx.VRegLoc.TryGetValue vr with
                            | true, InFReg freg -> mask <- mask ||| (1 <<< int freg)
                            | _ -> ()
        for atom in extra do
            match atom with
            | Vreg vr ->
                match ctx.VRegLoc.TryGetValue vr with
                | true, InFReg freg -> mask <- mask ||| (1 <<< int freg)
                | _ -> ()
            | _ -> ()
        if mask = 0 then []
        else
            let bank = if saveCalleeAlso then ctx.AllocatableFRegs else ctx.CallerSavedFRegs
            bank |> List.filter (fun f -> mask &&& (1 <<< int f) <> 0)

let private liveFRegsForCall (ctx: AllocCtx) (saveCalleeAlso: bool) (bound: VReg) (body: Expr) : FReg list =
    liveFRegsOfLive ctx saveCalleeAlso (freeVRegsCached ctx body) (ctx.LiveRegisters.Dense bound.Id) []

let private liveFRegsForAllocation (ctx: AllocCtx) (bound: VReg) (elems: Atom list) (body: Expr) : FReg list =
    liveFRegsOfLive ctx true (freeVRegsCached ctx body) (ctx.LiveRegisters.Dense bound.Id) elems

/// Save FP registers to stack, maintaining 16-byte SP alignment on all targets.
let private saveFRegsToStack (fregs: FReg list) : int * S =
    if fregs.IsEmpty then 0, Nil
    else
        let bytes = ((fregs.Length * 8 + 15) / 16) * 16
        bytes, seqList [
            yield Instr(Masm.adjustSp (-bytes))
            for i, f in List.indexed fregs do
                yield Instr(Masm.fStore Machine.Double (Mem.at Reg.SP (i * 8)) f)
        ]

/// Restore FP registers saved by `saveFRegsToStack`.
let private restoreFRegsFromStack (bytes: int) (fregs: FReg list) : S =
    if bytes = 0 || fregs.IsEmpty then Nil
    else
        seqList [
            for i, f in List.indexed fregs do
                yield Instr(Masm.fLoad Machine.Double f (Mem.at Reg.SP (i * 8)))
            yield Instr(Masm.adjustSp bytes)
        ]

let private callerSavedRegsForLiveVRegs (ctx: AllocCtx) (live: LiveRegSet) : Reg list =
    callerSavedRegsOfLive ctx false live -1 []

let private callerSavedRegsForBody (ctx: AllocCtx) (body: Expr) : Reg list =
    callerSavedRegsForLiveVRegs ctx (freeVRegsCached ctx body)

let private callerSavedRegsAfterBinding (ctx: AllocCtx) (bound: VReg) (body: Expr) : Reg list =
    callerSavedRegsOfLive ctx false (freeVRegsCached ctx body) (ctx.LiveRegisters.Dense bound.Id) []

let private liveCallerSavesEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_CODEGEN_LIVE_CALLER_SAVES") with
    | "0" | "false" | "FALSE" -> false
    | _ -> true

let private callRootFramesEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_CODEGEN_CALL_ROOT_FRAMES") with
    | "0" | "false" | "FALSE" -> false
    | _ -> true

let private callerSavedRegsForCallWithRootFrame (ctx: AllocCtx) (hasCallRootFrame: bool) (bound: VReg) (body: Expr) =
    if ctx.LiveCallerSavesEnabled then
        callerSavedRegsOfLive ctx hasCallRootFrame (freeVRegsCached ctx body) (ctx.LiveRegisters.Dense bound.Id) []
    else
        ctx.CallerSavedRegs

let private callerSavedRegsForAllocation (ctx: AllocCtx) (bound: VReg) (elems: Atom list) (body: Expr) =
    if ctx.LiveCallerSavesEnabled then
        callerSavedRegsOfLive ctx true (freeVRegsCached ctx body) (ctx.LiveRegisters.Dense bound.Id) elems
    else
        ctx.CallerSavedRegs

let private callerSavedRegsForPrimop (ctx: AllocCtx) (bound: VReg) (primop: Primop) (args: Atom list) (body: Expr) =
    match primop with
    // Sized integer operators use reserved scratch registers and never call.
    | LowOp _ -> []
    | LowBuiltin "AllocBytes" -> callerSavedRegsForAllocation ctx bound args body
    | _ -> callerSavedRegsAfterBinding ctx bound body

let private callerSavedRegsForAllocSlowPath (ctx: AllocCtx) (bound: VReg) (body: Expr) =
    if ctx.LiveCallerSavesEnabled then
        callerSavedRegsOfLive ctx true (freeVRegsCached ctx body) (ctx.LiveRegisters.Dense bound.Id) []
    else
        ctx.CallerSavedRegs

let private directCallMaySafepoint (ctx: AllocCtx) (funcName: string) =
    Map.tryFind funcName ctx.FunctionMaySafepoints
    |> Option.defaultValue true

let private isKnownGeneratedFunction (ctx: AllocCtx) (funcName: string) =
    Map.containsKey funcName ctx.FunctionMaySafepoints

let private directCallExtraRootAtoms (_ctx: AllocCtx) (_funcName: string) (_args: Atom list) =
    []

let private jsCallExtraRootAtoms (ctx: AllocCtx) (funcName: string) (thisArg: Atom) (args: Atom list) =
    if isKnownGeneratedFunction ctx funcName then [] else thisArg :: args

let private tryBuildCallRootFrame (ctx: AllocCtx) (maySafepoint: bool) (kind: string) (bound: VReg) (body: Expr) (extraRootAtoms: Atom list) =
    if ctx.CallRootFramesEnabled && maySafepoint then
        let extraRoots = extraRootAtoms |> List.filter atomIsRoot
        let liveRoots = liveArrayWith ctx.LiveRegisters (freeVRegsCached ctx body) bound extraRoots
        let map = buildGcStackMap ctx liveRoots
        if shouldTraceGcRoots () then
            eprintfn
                "[gc-root-trace] func=%s kind=%s liveRoots=%d stackRootSlots=%d bitmapWords=%d base=%d slots=%d sampleLive=%A"
                CodegenThread.CurrentCompileFuncName
                kind
                liveRoots.Length
                map.RootSlotCount
                map.BitmapWords.Length
                map.BaseOffset
                map.SlotCount
                (liveRoots |> Array.truncate 24)
            eprintfn "[gc-root-trace] func=%s kind=%s rootDetails=%s"
                CodegenThread.CurrentCompileFuncName
                kind
                (formatRootMapDetails ctx liveRoots |> String.concat "; ")
        if map.RootSlotCount = 0 && not map.ArgsArea then None else Some map
    else
        None

let private callRootFrameBytes (mapOpt: GcStackMap option) =
    mapOpt
    |> Option.map gcBitmapFrameBytes
    |> Option.defaultValue 0

// ---------------------------------------------------------------------------
// A property read through an inline cache is a safepoint
//
// The cache-miss path calls the IC slow path, which allocates (a string's
// `length` is boxed, a getter runs arbitrary JS), and the hand-written sequence
// keeps the allocatable registers in plain pushes around it. Nothing published
// the function's live references there, so a value read before the IC read and
// used after it - `n` in `n += t.length` with `n` a global - kept its old address
// when the miss collected. (Seen as "JS heap out of memory" on the optimizing
// tier: the stale string's header was read as a length of hundreds of megabytes.)
// The whole IC sequence is bracketed by the function's root frame: the live roots
// go to their homes before it and come back from them after it, whichever path
// the read took. The frame is padded to a whole number of 16-byte units so the
// calls inside the sequence see the stack parity they were written for.
// ---------------------------------------------------------------------------
type private JsSlowFrame = { Roots: GcStackMap option; Saves: Reg list; FSaves: FReg list }

/// Publishes only what is live after the operation. The miss path reads its
/// operands before it can collect; the callee or a counted frame roots them.
let private jsSlowFrame ctx bound body kind =
    let roots = tryBuildCallRootFrame ctx true kind bound body []
    // The bitmap already restores relocated references. Only other live
    // caller saves need pushes; R2 is scratch padding for odd-sized lists.
    let saves = callerSavedRegsForCallWithRootFrame ctx roots.IsSome bound body
    let aligned = if alignPadFor (Js.Asm.Abi.pushSize saves.Length) = 0 then saves else Reg.R2 :: saves
    let fsaves = liveFRegsForCall ctx true bound body
    { Roots = roots; Saves = aligned; FSaves = fsaves }

/// Bytes that pad the root frame to a multiple of 16 (0 on AArch64).
let private icGetRootFramePad (map: GcStackMap) = alignPadFor (gcBitmapFrameBytes map)


/// The root frame of the function around the slow path of the JS operator being
/// compiled (the arithmetic operators: genArithSlowWithConversion). Set by the
/// LetPrim that binds the operator's result, which knows what is live after it.
[<AbstractClass; Sealed>]
type private JsOpSlowPathThread =
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private frame: JsSlowFrame option
    static member Frame with get () = JsOpSlowPathThread.frame and set v = JsOpSlowPathThread.frame <- v
    static member Current =
        match JsOpSlowPathThread.frame with
        | Some frame -> frame
        | None -> { Roots = None; Saves = callerSavedAllocatableRegs; FSaves = [] }

// The result proof excludes overflow and -0, so no fallback or call frame
// is needed. Keep the payload scaled on the left of a multiply.
let private boundedArithmetic ctx op a b =
    let delta atom kind (w: int32) =
        seqList [
            loadAtomTo ctx atom Reg.R0
            Instr(Masm.alu kind Machine.W32 Reg.R0 Reg.R0 (Imm (int64 w - Value.smiTag)))
        ]
    match op, trySmiLit32 a, trySmiLit32 b with
    | JsAdd, _, Some w -> delta a Add w
    | JsAdd, Some w, _ -> delta b Add w
    | JsSub, _, Some w -> delta a Sub w
    | _ ->
        seqList [
            yield loadAtomTo ctx a Reg.R0
            yield loadAtomTo ctx b Reg.R1
            match op with
            | JsAdd ->
                yield Instr(Masm.alu Add Machine.W32 Reg.R0 Reg.R0 (Rg Reg.R1))
                yield Instr(Masm.alu Sub Machine.W32 Reg.R0 Reg.R0 (Imm Value.smiTag))
            | JsSub ->
                yield Instr(Masm.alu Sub Machine.W32 Reg.R0 Reg.R0 (Rg Reg.R1))
                yield Instr(Masm.alu Add Machine.W32 Reg.R0 Reg.R0 (Imm Value.smiTag))
            | _ ->
                yield Instr(Masm.alu Sub Machine.W32 Reg.R0 Reg.R0 (Imm Value.smiTag))
                yield Instr(Masm.alu Sar Machine.W32 Reg.R1 Reg.R1 (Imm (int64 Value.smiShift)))
                yield Instr(Masm.alu Mul Machine.W32 Reg.R0 Reg.R0 (Rg Reg.R1))
                yield Instr(Masm.alu Or Machine.W32 Reg.R0 Reg.R0 (Imm Value.smiTag))
        ]

let private withJsOpSlowPathRootFrame (ctx: AllocCtx) (bound: VReg) (primop: Primop) (args: Atom list) (body: Expr) (emit: unit -> S) : S =
    match primop, args with
    | LowJsOp ((JsAdd | JsSub | JsMul) as op), [a; b] when (registerBounds ctx.NonReferenceWords bound).IsSome ->
        boundedArithmetic ctx op a b
    | LowJsOp _, _ ->
        let saved = JsOpSlowPathThread.Frame
        // Slow calls already publish the operands in a counted frame.
        // Only values live after the operator need a second, reloadable home.
        JsOpSlowPathThread.Frame <- Some (jsSlowFrame ctx bound body "jsop")
        try emit ()
        finally JsOpSlowPathThread.Frame <- saved
    | _ -> emit ()

let private enterJsOpSlowPathRootFrame (mapOpt: GcStackMap option) : S =
    match mapOpt with
    | None -> Nil
    | Some map ->
        seqList [
            yield storeRootHomes map
            yield pushPad (icGetRootFramePad map)
            yield pushGcBitmapRootFrameInline map
        ]

/// Clobbers RDX only; the operator's result stays in RAX.
let private leaveJsOpSlowPathRootFrame resultLoc (mapOpt: GcStackMap option) : S =
    match mapOpt with
    | None -> Nil
    | Some map ->
        seqList [
            yield popGcBitmapRootFrame map
            if icGetRootFramePad map > 0 then yield Instr(Mc.adjustSp (icGetRootFramePad map))
            yield reloadRootHomesExcept resultLoc map
        ]

// ---------------------------------------------------------------------------
// The slow-path frame of a JS operator (and of the IC accessor call)
//
// A slow path of a JS operator calls into the runtime - to_primitive_*, a user
// valueOf / toString through fn_apply, the operator's builtin, a getter - and
// every one of those calls can collect. One frame makes all of them GC-safe, the
// same way for every operator (arithmetic, relational, loose equality, negate)
// and for the getter / proxy-trap call of an inline-cache read:
//  - the function's live roots (JsOpSlowPathThread.Current.Roots, built by the LetPrim of
//    the operator; for an IC read its own root frame) go to their homes before
//    and are reloaded from them after;
//  - other live caller saves are pushed, padded to 16 bytes by jsSlowFrame;
//  - the operands - original, or converted so far - are in a counted root frame
//    `[rsp] prev  [rsp+8] n  [rsp+16+8i] operand i`, linked into the context's
//    root-frame chain; code reads them from their slots after every call
//    (loadJsOpSlot) and never carries one across a call in a register.
// Stack parity: the words pushed after the function frame (registers, pad,
// counted frame) are even, and callInJsOpFrame pads a call with an odd number
// of stack arguments.
// ---------------------------------------------------------------------------
let private jsOpSlotOffset (i: int) = 16 + 8 * i

let private loadJsOpSlot (reg: Reg) (i: int) : S = Instr(Mc.ld64 reg Reg.SP (jsOpSlotOffset i))

let private storeJsOpSlot (i: int) (reg: Reg) : S = Instr(Mc.st64 Reg.SP (jsOpSlotOffset i) reg)

/// A word of the counted operand frame: a register, or a RuntimeContext field.
type private JsOperand =
    | OpReg of Reg
    | OpCtx of int

/// Bytes of the counted frame with `operandCount` operands, and the pad below
/// it that keeps the words pushed after the function frame (`pushedBefore`
/// bytes: saved registers) plus the frame 16-aligned.
let private jsOperandFrameBytes (operandCount: int) = Js.Asm.Abi.pushSize (operandCount + 2)
let private jsOpFramePad (pushedBefore: int) (operandCount: int) =
    alignPadFor (pushedBefore + jsOperandFrameBytes operandCount)

/// Push the counted root frame (one batch): operand 0 at [SP+16].
/// Clobbers RDX (and nothing else).
let private pushJsOperandFrame (pushedBefore: int) (operands: JsOperand list) : S =
    let n = operands.Length
    let pad = jsOpFramePad pushedBefore n
    seqList [
        yield pushPad pad
        if operands |> List.forall (function OpReg r -> r <> Reg.R2 | OpCtx _ -> false) then
            yield loadContextField Reg.R2 Context.GcRootSpillBase
            yield Instr(pushWords [
                for op in List.rev operands do
                    match op with
                    | OpReg r -> yield Rg r
                    | OpCtx _ -> ()
                yield Imm(int64 n)
                yield Rg Reg.R2 ])
        else
            yield Instr(Mc.adjustSp (-(jsOperandFrameBytes n)))
            for i, op in List.indexed operands do
                match op with
                | OpReg r -> yield storeJsOpSlot i r
                | OpCtx field ->
                    yield loadContextField Reg.R2 field
                    yield storeJsOpSlot i Reg.R2
            yield Instr(Mc.st64Imm Reg.SP 8 (int64 n))
            yield loadContextField Reg.R2 Context.GcRootSpillBase
            yield Instr(Mc.st64 Reg.SP 0 Reg.R2)
        yield Instr(Mc.mov Reg.R2 Reg.SP)
        yield storeContextField Context.GcRootSpillBase Reg.R2
    ]

/// Unlink and drop the counted root frame. Clobbers RDX only.
let private popJsOperandFrame (pushedBefore: int) (operandCount: int) : S =
    seqList [
        Instr(Mc.ld64 Reg.R2 Reg.SP 0)
        storeContextField Context.GcRootSpillBase Reg.R2
        Instr(Mc.adjustSp (jsOperandFrameBytes operandCount + jsOpFramePad pushedBefore operandCount))
    ]

/// A runtime call made inside the frame (SP 16-aligned there): `args` are the
/// stack words in push order (one batch; the last is at [SP]). The result is in
/// R0 (undefined when the callee does not exist).
let private callInJsOpFrame (addr: int64) (args: Operand list) : S =
    if addr = 0L then Instr(Mc.movImmFixed Reg.R0 3UL)
    else
        let argBytes = Js.Asm.Abi.pushSize args.Length
        let pad = alignPadFor argBytes
        seqList [
            yield (Context.syncAllocPtr ())
            if pad > 0 then yield Instr(Mc.adjustSp (-pad))
            yield Instr(pushWords args)
            yield CallAddr addr
            yield Instr(Mc.adjustSp (argBytes + pad))
            yield (Context.reloadAllocPtr ())
        ]

/// The frame and saves are each aligned, so every operand frame starts
/// at the same stack parity regardless of the caller's live set.
let private enterJsOpSlowPath (operands: Reg list) : S =
    let frame = JsOpSlowPathThread.Current
    seqList [
        Context.syncAllocPtr ()
        enterJsOpSlowPathRootFrame frame.Roots
        Instr(Mc.push frame.Saves)
        pushJsOperandFrame 0 (operands |> List.map OpReg)
    ]

/// Leave it with the result in RAX. Clobbers RDX.
let private leaveJsOpSlowPath (operandCount: int) : S =
    let frame = JsOpSlowPathThread.Current
    seqList [
        popJsOperandFrame 0 operandCount
        Instr(Mc.pop frame.Saves)
        leaveJsOpSlowPathRootFrame ValueNone frame.Roots
        Context.reloadAllocPtr ()
    ]

// Bit i describes [caller FP - 8*(i+1)]. Shift only if every root fits;
// an argument-area frame or a wider map must stay in the caller.
let private callerBitmap (map: GcStackMap) =
    let skip = (-map.BaseOffset / 8) - 1
    if not map.ArgsArea && canUseGcBitmap1Leaf map && skip >= 0 && skip + map.SlotCount <= 64 then
        map.BitmapWords.[0] <<< skip
    else 0UL

// A shared miss receives the caller's bitmap in R2 (zero if the caller
// already published its roots). Keep R0/R1 intact until the body starts.
// The helper has its own FP, so use its saved caller FP for the scanner.
let private sharedMissBody build =
    let bytes = gcBitmap1FrameBytes ()
    let pad = alignPadFor bytes
    seqList [
        Frame.enter ()
        pushPad pad
        Instr(pushWords [Rg Reg.R2; Imm 1L; Imm 64L; Imm -8L; Rg framePtr; Imm -1L; Rg Reg.R2])
        Instr(Mc.ld64 Reg.R2 framePtr 0)
        Instr(Mc.st64 Reg.SP 16 Reg.R2)
        loadContextField Reg.R2 Context.GcRootSpillBase
        Instr(Mc.st64 Reg.SP 0 Reg.R2)
        Instr(Mc.mov Reg.R2 Reg.SP)
        storeContextField Context.GcRootSpillBase Reg.R2
        build (Frame.callerSlot 0 + bytes + pad)
        Instr(Mc.ld64 Reg.R2 Reg.SP 0)
        storeContextField Context.GcRootSpillBase Reg.R2
        Instr(Mc.adjustSp (bytes + pad))
        Frame.leave ()
        Ret
    ]

let private missCall (frame: JsSlowFrame) resultLoc key setup build finish =
    let bitmap, call =
        match RoutineScope.Intern with
        | None -> 0UL, build 0
        | Some intern ->
            let bits = match frame.Roots with Some map -> callerBitmap map | None -> 0UL
            let addr = intern key (fun () -> sharedMissBody build)
            bits, seqList [Instr(movImmBestU64 Reg.R2 bits); CallRelative addr]
    let fpSaveBytes, fpSaveS = saveFRegsToStack frame.FSaves
    seqList [
        match frame.Roots with
        | Some map when bitmap <> 0UL -> yield storeRootHomes map
        | _ -> yield enterJsOpSlowPathRootFrame frame.Roots
        yield Instr(Mc.push frame.Saves)
        if fpSaveBytes > 0 then yield fpSaveS
        yield setup
        yield call
        yield finish
        if fpSaveBytes > 0 then yield restoreFRegsFromStack fpSaveBytes frame.FSaves
        yield Instr(Mc.pop frame.Saves)
        match frame.Roots with
        | Some map when bitmap <> 0UL -> yield reloadRootHomesExcept resultLoc map
        | _ -> yield leaveJsOpSlowPathRootFrame resultLoc frame.Roots
    ]

/// The operands are already in R0/R1.
let private binaryMiss addr =
    let invoke () =
        seqList [
            pushJsOperandFrame 0 [OpReg Reg.R0; OpReg Reg.R1]
            callInJsOpFrame addr [Rg Reg.R1; Rg Reg.R0]
            popJsOperandFrame 0 2
        ]
    missCall JsOpSlowPathThread.Current ValueNone (BinaryMiss addr) Nil (fun _ -> invoke ()) Nil

/// The getter or proxy-trap call of an inline-cache read whose slow path returned
/// the accessor sentinel; the operands are in context fields (AccessorGetterFn,
/// AccessorThisObj; for a proxy also ProxyTarget, ProxyPropKey, ProxyReceiver).
/// Runs with the allocatable registers pushed (`pushedBefore` bytes) inside the
/// read's root frame, so it uses the JS-operator frame for its operands. The
/// proxy trap's argument array is allocated by arr_alloc (a checked allocation).
/// Leaves the result in RCX.
let private icAccessorCall (builtins: BuiltinRegistry) (pushedBefore: int) (proxy: bool) : S =
    if proxy then
        let arrAllocAddr =
            if BuiltinRegistry.isRegistered builtins "arr_alloc" then BuiltinRegistry.getAddress builtins "arr_alloc" else 0L
        seqList [
            pushJsOperandFrame pushedBefore
                [ OpCtx Context.AccessorGetterFn; OpCtx Context.AccessorThisObj
                  OpCtx Context.ProxyTarget; OpCtx Context.ProxyPropKey; OpCtx Context.ProxyReceiver ]
            // Clear ProxyTarget so the dispatch is not triggered again.
            Instr(Mc.movImmFixed Reg.R1 0UL)
            storeContextField Context.ProxyTarget Reg.R1
            // argsArray = [target, propKey, receiver]
            callInJsOpFrame arrAllocAddr [ Imm 25L ]   // Smi 3
            Instr(Masm.alu Add Machine.W64 Reg.R2 Reg.R0 (Rg heapBaseReg))
            loadJsOpSlot Reg.R1 2
            Instr(Mc.st32 Reg.R2 8 Reg.R1)
            loadJsOpSlot Reg.R1 3
            Instr(Mc.st32 Reg.R2 12 Reg.R1)
            loadJsOpSlot Reg.R1 4
            Instr(Mc.st32 Reg.R2 16 Reg.R1)
            Instr(Mc.mov Reg.R2 Reg.R0)
            // fn_apply(fn = the trap, thisArg = the handler, argsArray)
            loadJsOpSlot Reg.R1 1
            loadJsOpSlot Reg.R0 0
            callInJsOpFrame fnApplyAddr [ Rg Reg.R2; Rg Reg.R1; Rg Reg.R0 ]
            popJsOperandFrame pushedBefore 5
            Instr(Mc.mov Reg.R1 Reg.R0)
        ]
    else
        seqList [
            pushJsOperandFrame pushedBefore [ OpCtx Context.AccessorGetterFn; OpCtx Context.AccessorThisObj ]
            loadJsOpSlot Reg.R1 1
            loadJsOpSlot Reg.R0 0
            callInJsOpFrame fnApplyAddr [ Imm 3L; Rg Reg.R1; Rg Reg.R0 ]
            popJsOperandFrame pushedBefore 2
            Instr(Mc.mov Reg.R1 Reg.R0)
        ]

let private canSkipDeadPrimResultStore (ctx: AllocCtx) (vr: VReg) (primop: Primop) (body: Expr) =
    match primop with
    | LowBuiltin "__rbt_preempt_poll" -> deadSingleResult ctx vr body
    | _ -> canEmitEffectOnly primop && deadSingleResult ctx vr body

let private evalSmiCmp (cmp: Machine.Cmp) (wa: int32) (wb: int32) =
    match cmp with
    | Machine.Eq -> wa = wb
    | Machine.Ne -> wa <> wb
    | Machine.Lt -> wa < wb
    | Machine.Le -> wa <= wb
    | Machine.Gt -> wa > wb
    | Machine.Ge -> wa >= wb
    | other -> invalidArg "cmp" (sprintf "unsupported JS SMI cmp: %A" other)

// Compare signed tagged words directly. Keep non-literals in their original
// registers so a remaining guard always tests the right operand.
let private smiComparison ctx a b cc =
    match trySmiLit32 a, trySmiLit32 b with
    | _, Some w -> struct (loadAtomTo ctx a Reg.R0, CCmp(cc, Machine.W32, Reg.R0, Imm(int64 w)))
    | Some w, _ -> struct (loadAtomTo ctx b Reg.R1, CCmp(Machine.Cmp.swap cc, Machine.W32, Reg.R1, Imm(int64 w)))
    | _ ->
        struct (seqList [loadAtomTo ctx a Reg.R0; loadAtomTo ctx b Reg.R1],
                CCmp(cc, Machine.W32, Reg.R0, Rg Reg.R1))

let private smiComparisonValue ctx a b cc =
    let struct (load, cond) = smiComparison ctx a b cc
    seqList [load; Instr(Mc.setCond cond Reg.R0); Instr(Mc.addImm Reg.R0 (int Tag.False))]

type private BranchTest =
    | BranchTaggedBool of Atom
    | BranchRawBool of Atom
    | BranchRaxTaggedBool
    | BranchRaxScalarBool
    | BranchIntCmp of Width * Machine.Cmp * Atom * Atom
    | BranchAnd of BranchTest * BranchTest
    | BranchJsCmp of load: S * firstGuard: Reg * guardBoth: bool * condition: Cond * fallback: S
    | BranchJsNot of input: Atom * fallback: S
    | BranchPackPredicate of compare: S * condition: Cond
    | BranchAsciiPredicate of name: string * value: Atom
    | BranchFSharpStringLitPredicate of name: string * value: Atom * length: int64 * chars: int list

let rec private branchTestCanSafepoint (test: BranchTest) : bool =
    match test with
    | BranchTaggedBool _
    | BranchRawBool _
    | BranchRaxTaggedBool
    | BranchRaxScalarBool
    | BranchIntCmp _
    | BranchPackPredicate _
    | BranchAsciiPredicate _
    | BranchFSharpStringLitPredicate _ -> false
    | BranchAnd(a, b) -> branchTestCanSafepoint a || branchTestCanSafepoint b
    | BranchJsCmp _
    | BranchJsNot _ -> true

// ============================================================================
// Language-pack inline builtins
//
// The generic code generator has no knowledge of any front-end's builtins. A
// front-end that wants a builtin emitted inline supplies an InlineBuiltin entry
// through its language pack (Js.IR.Backend.install): the emitter itself plus the
// facts the surrounding code generator needs (which argument shapes avoid a
// call, whether the result is a raw 0/1, how to fuse it into a branch). With no
// pack installed the table is empty and every non-generic builtin is a call.
// ============================================================================

type AsciiPredicatePart =
    | AsciiEq of int
    | AsciiRange of lo: int * hi: int

type StringLitPredicateFlavor = {
    LabelPrefix: string
    IsEndsWith: bool
    AsciiLower: bool
}

type InlineEmitArgs = {
    Ctx: AllocCtx
    Builtins: BuiltinRegistry
    /// Registers the caller needs preserved across this primop (None = all).
    CallerSavedRegs: Reg list option
    Primop: Primop
    /// The builtin's full name (for prefix entries, including the suffix).
    Name: string
    Args: Atom list
    /// Emit another primop in the same context through the generic path.
    EmitPrimop: Primop -> Atom list -> S
}

type InlineBuiltin = {
    /// Exact builtin name, or a name prefix when IsPrefix.
    Name: string
    IsPrefix: bool
    /// Inline code leaving the result in RAX. None: this argument shape is not
    /// handled inline; the generic path calls the registered builtin instead.
    Emit: InlineEmitArgs -> S option
    /// Inline code for when the result is unused. None: use Emit.
    EmitEffectOnly: InlineEmitArgs -> S option
    /// Emit a dead-result raw predicate as a comparison and branch on its
    /// flags, without materializing a scalar bool. None: use the value path.
    EmitBranch: AllocCtx -> Atom list -> (S * Cond) option
    /// Argument shapes Emit handles without any call (so no call safepoint).
    IsInlineOnly: Atom list -> bool
    /// The result is a raw 0/1 machine value (may feed a raw-bool branch).
    ReturnsScalarBool: bool
    /// (matchMeansTrue, parts): a one-argument ASCII class test that can be
    /// fused into a branch.
    AsciiPredicate: (bool * AsciiPredicatePart list) option
    /// A string-vs-literal prefix/suffix test that can be fused into a branch.
    StringLitPredicate: StringLitPredicateFlavor option
    /// Even when reached through a registered call, never reaches a safepoint.
    NeverSafepoints: bool
    /// Allocates, so the enclosing function may reach a safepoint.
    Allocates: bool
    /// Override for "does this primop emit a call safepoint": given the
    /// registry's may-safepoint test and the args, Some answer or None for the
    /// default rule.
    CallSafepoint: (string -> bool) -> Atom list -> bool option
}

let mutable private packInlineBuiltinsByName =
    System.Collections.Generic.Dictionary<string, InlineBuiltin>(System.StringComparer.Ordinal)

let mutable private packInlineBuiltinPrefixes : InlineBuiltin list = []

/// Replace the installed pack inline builtins. Called by Js.IR.Backend.install.
let setPackInlineBuiltins (entries: InlineBuiltin list) =
    let byName = System.Collections.Generic.Dictionary<string, InlineBuiltin>(System.StringComparer.Ordinal)
    for entry in entries do
        if not entry.IsPrefix then byName.[entry.Name] <- entry
    packInlineBuiltinsByName <- byName
    packInlineBuiltinPrefixes <- entries |> List.filter (fun entry -> entry.IsPrefix)

let tryPackInlineBuiltin (name: string) : InlineBuiltin option =
    match packInlineBuiltinsByName.TryGetValue name with
    | true, entry -> Some entry
    | false, _ ->
        match packInlineBuiltinPrefixes with
        | [] -> None
        | prefixes ->
            prefixes
            |> List.tryFind (fun entry -> name.StartsWith(entry.Name, System.StringComparison.Ordinal))

let private packBuiltinIsInlineOnly name args =
    match tryPackInlineBuiltin name with
    | Some entry -> entry.IsInlineOnly args
    | None -> false

let private tryAsciiPredicateSpec name =
    tryPackInlineBuiltin name |> Option.bind (fun entry -> entry.AsciiPredicate)

let private tryStringLitPredicateFlavor name =
    tryPackInlineBuiltin name |> Option.bind (fun entry -> entry.StringLitPredicate)

let private asciiLowerLiteralCharNeedsFoldInt ch =
    ch >= int 'a' && ch <= int 'z'

let private tryLiteralStringPredicateArgs length charAtoms =
    if length < 0L || length > int64 System.Int32.MaxValue then
        None
    else
        let chars =
            charAtoms
            |> List.choose (function
                | Lit ch when ch >= 0L && ch <= int64 System.UInt16.MaxValue -> Some(int ch)
                | _ -> None)
        if chars.Length = charAtoms.Length && int64 chars.Length = length then Some chars else None

let private primReturnsScalarBool = function
    // Scalar-bool here means a raw 0/1 machine value. It may only direct-branch
    // through CaseRawBool; CaseTaggedBool branches compare exact JS false/true tags.
    | LowOp(ICmp _)
    | LowOp(ICmpU _) ->
        true
    | LowBuiltin name when (match tryPackInlineBuiltin name with Some entry -> entry.ReturnsScalarBool | None -> false) ->
        true
    | _ ->
        false

type private LinearTerminal =
    | TerminalExpr of Expr
    | TerminalBranch of BranchTest * thenBranch: Expr * elseBranch: Expr

let private machineCmp (primop: Primop) (cmpOp: CmpOp) : Machine.Cmp =
    let unsigned = (match primop with LowOp(ICmpU _) -> true | _ -> false)
    match cmpOp, unsigned with
    | Eq, _ -> Machine.Eq
    | Ne, _ -> Machine.Ne
    | Lt, true -> LtU
    | Le, true -> LeU
    | Gt, true -> GtU
    | Ge, true -> GeU
    | Lt, false -> Machine.Lt
    | Le, false -> Machine.Le
    | Gt, false -> Machine.Gt
    | Ge, false -> Machine.Ge

let private tryDirectBranchTest (ctx: AllocCtx) primop args =
    match primop, args with
    | LowBuiltin name, [value] when ctx.AsciiPredicateBranchEnabled && Option.isSome (tryAsciiPredicateSpec name) ->
        Some(BranchAsciiPredicate(name, value))
    | LowBuiltin name, value :: Lit length :: charAtoms
        when ctx.DirectPrimBranchEnabled && Option.isSome (tryStringLitPredicateFlavor name) ->
        tryLiteralStringPredicateArgs length charAtoms
        |> Option.map (fun chars -> BranchFSharpStringLitPredicate(name, value, length, chars))
    | LowOp(ICmp(w, cmpOp) | ICmpU(w, cmpOp)), [left; right]
        when ctx.DirectCompareBranchEnabled && (w = W64 || (w = W32 && ctx.DirectCompareBranchW32Enabled)) ->
        Some(BranchIntCmp(w, machineCmp primop cmpOp, left, right))
    | LowBuiltin name, _ when ctx.DirectPrimBranchEnabled ->
        tryPackInlineBuiltin name
        |> Option.bind (fun entry -> entry.EmitBranch ctx args)
        |> Option.map BranchPackPredicate
    | _ ->
        None

// Branches and materialized comparisons use the same operands. R0 and R1
// are scratch for missing operands; a forwarded R0 can only be the lhs.
let private comparePlan ctx w cc a b =
    let fits n = w = W32 || (n >= int64 System.Int32.MinValue && n <= int64 System.Int32.MaxValue)
    let struct (lhs, rhs, op) =
        match a, b with
        | Lit n, Vreg _ when fits n -> struct (b, a, Machine.Cmp.swap cc)
        | _ -> struct (a, b, cc)
    let mw = if w = W32 then Machine.W32 else Machine.W64
    let struct (operand, loadRight) =
        match rhs with
        | Lit n when fits n -> struct (Imm (int64 (int32 n)), ValueNone)
        | _ ->
            match tryAtomInOtherReg ctx rhs with
            | Some r -> struct (Rg r, ValueNone)
            | None -> struct (Rg Reg.R1, ValueSome rhs)
    match tryAtomInOtherReg ctx lhs with
    | Some l when l <> Reg.R1 || loadRight.IsNone ->
        struct (ValueNone, loadRight, CCmp(op, mw, l, operand))
    | _ -> struct (ValueSome lhs, loadRight, CCmp(op, mw, Reg.R0, operand))

let private comparison ctx w cc a b =
    let struct (l, r, cond) = comparePlan ctx w cc a b
    let left = match l with ValueSome atom -> loadAtomTo ctx atom Reg.R0 | _ -> Nil
    let right = match r with ValueSome atom -> loadAtomTo ctx atom Reg.R1 | _ -> Nil
    struct (seqList [left; right], cond)

let private asciiPredicatePartBranch part successLabel nextLabel =
    match part with
    | AsciiEq code ->
        Br(Cond.CEqualImm32(Reg.R0, int32 code), successLabel, nextLabel)
    | AsciiRange(lo, hi) ->
        seqList [
            // R2 := R0 - lo in one op (R0 stays for the next part).
            Instr(Masm.alu Sub Machine.W64 Reg.R2 Reg.R0 (Imm(int64 lo)))
            Br(Cond.CAboveImm32(Reg.R2, int32 (hi - lo)), nextLabel, successLabel)
        ]

let private genAsciiPredicateBranch ctx name value thenLabel elseLabel =
    match tryAsciiPredicateSpec name with
    | None ->
        seqList [
            loadAtom ctx value
            Br(Cond.CZero Reg.R0, elseLabel, thenLabel)
        ]
    | Some(matchMeansTrue, parts) ->
        let successLabel = if matchMeansTrue then thenLabel else elseLabel
        let failureLabel = if matchMeansTrue then elseLabel else thenLabel
        match parts with
        | [] -> Goto failureLabel
        | _ ->
            let prefix = freshGuardLabel "ascii_pred"
            let labels =
                parts
                |> List.mapi (fun i _ -> sprintf "%s_chk_%d" prefix i)
            LabelBlock [
                for i = 0 to parts.Length - 1 do
                    let nextLabel =
                        if i = parts.Length - 1 then failureLabel
                        else labels.[i + 1]
                    let body =
                        seqList [
                            if i = 0 then
                                yield loadAtomTo ctx value Reg.R0
                            yield asciiPredicatePartBranch parts.[i] successLabel nextLabel
                        ]
                    yield labels.[i], body
            ]

let private canBranchOnFreshPrimResult ctx (vr: VReg) thn els =
    not (liveHasReg ctx.LiveRegisters (freeVRegsCached ctx thn) vr)
    && not (liveHasReg ctx.LiveRegisters (freeVRegsCached ctx els) vr)

let private tryBranchFromExpr ctx expr =
    match expr with
    | CaseTaggedBool(cond, thn, els) ->
        Some(BranchTaggedBool cond, thn, els)
    | CaseRawBool(cond, thn, els) ->
        Some(BranchRawBool cond, thn, els)
    | LetPrim(vr, primop, args, CaseTaggedBool(Vreg condVr, thn, els))
        when condVr = vr && not (primReturnsScalarBool primop) && canBranchOnFreshPrimResult ctx vr thn els ->
        match tryDirectBranchTest ctx primop args with
        | Some test -> Some(test, thn, els)
        | None -> None
    | LetPrim(vr, primop, args, CaseRawBool(Vreg condVr, thn, els))
        when condVr = vr && canBranchOnFreshPrimResult ctx vr thn els ->
        match tryDirectBranchTest ctx primop args with
        | Some test -> Some(test, thn, els)
        | None -> None
    | _ ->
        None

let private packDirectBranchLiteralWord (chs: int list) : int64 * int64 =
    let mutable expected = 0UL
    let mutable foldMask = 0UL
    chs
    |> List.iteri (fun k ch ->
        let shift = k * 16
        expected <- expected ||| (uint64 (uint16 ch) <<< shift)
        if asciiLowerLiteralCharNeedsFoldInt ch then
            foldMask <- foldMask ||| (0x0020UL <<< shift))
    int64 expected, int64 foldMask

let private directBranchLiteralCompareOps (asciiLower: bool) (chars: int list) =
    let emitChunk width index chunk =
        let expected, foldMask = packDirectBranchLiteralWord chunk
        let disp = Str.dataOffset + index * 2
        [ yield Masm.load width false Reg.R2 (Mem.at Reg.R0 disp)
          if asciiLower && foldMask <> 0L then yield Masm.alu Or Machine.W64 Reg.R2 Reg.R2 (Imm foldMask)
          if expected <> 0L then yield Masm.alu Xor Machine.W64 Reg.R2 Reg.R2 (Imm expected)
          yield Masm.alu Or Machine.W64 Reg.R1 Reg.R1 (Rg Reg.R2) ]
    let rec loop index remaining acc =
        match remaining with
        | c0 :: c1 :: c2 :: c3 :: rest ->
            loop (index + 4) rest (emitChunk Machine.W64 index [c0; c1; c2; c3] :: acc)
        | c0 :: c1 :: rest ->
            loop (index + 2) rest (emitChunk Machine.W32 index [c0; c1] :: acc)
        | [c0] ->
            List.rev (emitChunk Machine.W16 index [c0] :: acc) |> List.concat
        | [] ->
            List.rev acc |> List.concat
    loop 0 chars []

let rec private genBranchTest ctx test thenLabel elseLabel =
    match test with
    | BranchTaggedBool cond ->
        match cond with
        | Lit n when n = Tag.False -> Goto elseLabel
        | Lit n when n = Tag.True -> Goto thenLabel
        | _ ->
            seqList [
                loadAtom ctx cond
                Br(Cond.CEqualImm32(Reg.R0, 4), elseLabel, thenLabel)
            ]
    | BranchRawBool cond ->
        match cond with
        | Lit 0L -> Goto elseLabel
        | Lit 1L -> Goto thenLabel
        | _ ->
            seqList [
                loadAtom ctx cond
                Br(Cond.CZero Reg.R0, elseLabel, thenLabel)
            ]
    | BranchRaxTaggedBool ->
        seqList [
            Br(Cond.CEqualImm32(Reg.R0, 4), elseLabel, thenLabel)
        ]
    | BranchRaxScalarBool ->
        Br(Cond.CZero Reg.R0, elseLabel, thenLabel)
    | BranchAnd(first, second) ->
        let mid = freshGuardLabel "and"
        LabelBlock [
            mid + "_start", genBranchTest ctx first mid elseLabel
            mid, genBranchTest ctx second thenLabel elseLabel
        ]
    | BranchIntCmp(width, cc, left, right) ->
        let struct (load, cond) = comparison ctx width cc left right
        seqList [load; Br(cond, thenLabel, elseLabel)]
    | BranchJsCmp(load, firstGuard, guardBoth, condition, fallback) ->
        let p = freshGuardLabel "jscmp"
        let chkB, cmpSmi, fb = p + "_chkb", p + "_smi", p + "_fb"
        let guard reg next =
            seqList [
                Instr(Masm.alu And Machine.W64 Reg.R2 reg (Imm Value.tagMask))
                Br(CCmp(Machine.Ne, Machine.W64, Reg.R2, Imm Value.smiTag), fb, next)
            ]
        LabelBlock [
            yield p + "_chk", seqList [load; guard firstGuard (if guardBoth then chkB else cmpSmi)]
            if guardBoth then yield chkB, guard Reg.R1 cmpSmi
            yield cmpSmi, Br(condition, thenLabel, elseLabel)
            yield fb, seqList [fallback; Br(Cond.CEqualImm32(Reg.R0, int32 Tag.False), elseLabel, thenLabel)]
        ]
    | BranchJsNot(input, fallback) ->
        let p = freshGuardLabel "not"
        LabelBlock [
            p, seqList [loadAtom ctx input; Br(CTest(true, Machine.W32, Reg.R0, Imm Value.tagMask), p + "_heap", p + "_imm")]
            p + "_imm", Br(CCmp(LtU, Machine.W32, Reg.R0, Imm Tag.True), thenLabel, elseLabel)
            p + "_heap", seqList [fallback; Br(Cond.CEqualImm32(Reg.R0, int32 Tag.False), elseLabel, thenLabel)]
        ]
    | BranchPackPredicate(compare, condition) ->
        seqList [compare; Br(condition, thenLabel, elseLabel)]
    | BranchAsciiPredicate(name, value) ->
        genAsciiPredicateBranch ctx name value thenLabel elseLabel
    | BranchFSharpStringLitPredicate(name, value, length, chars) ->
        match tryStringLitPredicateFlavor name with
        | None ->
            seqList [
                loadAtom ctx value
                Br(Cond.CZero Reg.R0, elseLabel, thenLabel)
            ]
        | Some flavor ->
            let p = freshGuardLabel flavor.LabelPrefix
            let entry = p + "_entry"
            let nonZero = p + "_non_zero"
            let deref = p + "_deref"
            let lengthCheck = p + "_length"
            let compare = p + "_compare"
            let fail = p + "_false"
            let compareOps = directBranchLiteralCompareOps flavor.AsciiLower chars
            LabelBlock [
                entry, seqList [
                    loadAtomTo ctx value Reg.R0
                    Br(Cond.CZero Reg.R0, fail, nonZero)
                ]
                nonZero, seqList [
                    Instr(Masm.alu And Machine.W64 Reg.R2 Reg.R0 (Imm(int64 7)))
                    Br(Cond.CNotZero Reg.R2, fail, deref)
                ]
                deref, seqList [
                    Instr(Mc.leax Reg.R0 heapBaseReg Reg.R0 1 0)
                    Goto lengthCheck
                ]
                lengthCheck, seqList [
                    Instr(Mc.ld32 Reg.R2 Reg.R0 0)
                    Instr(Mc.shrImm Reg.R2 8)
                    Br(CCmp(LtU, Machine.W64, Reg.R2, Imm length), fail, compare)
                ]
                compare, seqList [
                    if flavor.IsEndsWith && not (List.isEmpty chars) then
                        Instr(Masm.alu Sub Machine.W64 Reg.R2 Reg.R2 (Imm length))
                        Instr(Masm.lea Reg.R0 (Mem.idx Reg.R0 Reg.R2 2 0))
                    Instr(Mc.xorR Reg.R1 Reg.R1)
                    for op in compareOps do
                        Instr op
                    Br(Cond.CZero Reg.R1, thenLabel, elseLabel)
                ]
                fail, Goto elseLabel
            ]

// After jump lowering a label parameter is a home, not an extra write. Prove
// every assignment before publishing its range, including loop backedges.
// A mask can seed a cycle without any assumption about its input. Unknown
// definitions (including incoming function arguments) never contribute.
let private inferJoinBounds (counts: System.Collections.Generic.Dictionary<VReg, int>) facts expr =
    let partial = System.Collections.Generic.Dictionary<VReg, struct (int * SmiBounds)>()
    let pending = ResizeArray<Expr>()
    let collect node =
        match node with
        | MultiLabel blocks ->
            for _, pars, _ in blocks do
                for p in pars do
                    if p.Kind = ValueKind.Value then
                        partial.[p] <- struct (1, { Lo = smiHigh; Hi = smiLow })
        | LetAtom(v, _, _) | LetPrim(v, _, _, _) when v.Kind = ValueKind.Value ->
            pending.Add node
        | _ -> ()
        false
    existsCodegenNode collect expr |> ignore
    let mutable changed = true
    // Bound compilation cost on long reverse-ordered chains. Only proven
    // facts escape a round; stopping early just retains more guards.
    let mutable rounds = 8
    while changed && rounds > 0 do
        changed <- false
        rounds <- rounds - 1
        let mutable left = 0
        for i = 0 to pending.Count - 1 do
            let node = pending.[i]
            let struct (v, range) =
                match node with
                | LetAtom(v, a, _) -> struct (v, atomBounds facts a)
                | LetPrim(v, op, args, _) -> struct (v, resultBounds facts op args)
                | _ -> failwith "expected numeric definition"
            match range with
            | ValueNone ->
                pending.[left] <- node
                left <- left + 1
            | ValueSome r ->
                let struct (n, union) =
                    match partial.TryGetValue v with
                    | true, struct (n, prev) ->
                        struct (n + 1, { Lo = min r.Lo prev.Lo; Hi = max r.Hi prev.Hi })
                    | _ -> struct (1, r)
                if n = counts.[v] then
                    facts.[v] <- ValueSome union
                    changed <- true
                else partial.[v] <- struct (n, union)
        pending.RemoveRange(left, pending.Count - left)

let private computeVRegBindCountsWithCapacity (capacity: int) (nonRefs: System.Collections.Generic.Dictionary<VReg, SmiBounds voption>) (expr: Expr) =
    let counts = System.Collections.Generic.Dictionary<VReg, int>(capacity)
    let mutable valueJoin = false
    let mutable lowered = true
    let add v =
        match counts.TryGetValue(v) with
        | true, count ->
            counts.[v] <- count + 1
            if not (isNull nonRefs) then nonRefs.Remove v |> ignore
        | false, _ -> counts.[v] <- 1
    let work = System.Collections.Generic.Stack<Expr>()
    work.Push(expr)
    while work.Count > 0 do
        let mutable cur = work.Pop()
        let mutable linear = true
        while linear do
            match cur with
            | LetPrim(v, LowOp(IOr (W32 | W64)), [Lit mask; _], body)
            | LetPrim(v, LowOp(IOr (W32 | W64)), [_; Lit mask], body)
                when not (isNull nonRefs) && mask &&& Value.tagMask <> 0L ->
                nonRefs.[v] <- ValueNone
                add v
                cur <- body
            | LetAtom(v, _, body)
            | LetPrim(v, _, _, body)
            | LetLoad(v, _, _, body)
            | LetPtrAdd(v, _, _, body)
            | LetHeapLoad(v, _, _, _, body)
            | LetAllocPtr(v, body)
            | LetStackAlloc(v, _, body)
            | LetFuncAddr(v, _, body)
            | LetArgCount(v, body)
            | LetArgsBase(v, body)
            | LetJsNewArray(v, _, body)
            | LetHeapRecord(v, _, _, body)
            | LetICGet(v, _, _, _, body)
            | LetICSet(v, _, _, _, _, _, _, body)
            | Call(v, _, _, body)
            | CallIndirect(v, _, _, body)
            | CallDirect(v, _, _, body)
            | JsCall(v, _, _, _, body)
            | JsCallIndirect(v, _, _, _, body) ->
                add v
                cur <- body
            | Store(_, _, _, body)
            | HeapStore(_, _, _, _, body)
            | SetAllocPtr(_, body)
            | PushCatch(_, body)
            | PopCatch(body)
            | Label(_, body) ->
                cur <- body
            | CaseTaggedBool(_, thn, els)
            | CaseRawBool(_, thn, els) ->
                work.Push(els)
                cur <- thn
            | Switch(_, _, cases, def) ->
                work.Push(def)
                for _, arm in cases do work.Push(arm)
                linear <- false
            | MultiLabel blocks ->
                for (_, pars, body) in blocks do
                    for p in pars do
                        if p.Kind = ValueKind.Value then valueJoin <- true
                        add p
                    work.Push(body)
                linear <- false
            | Loop(loopVars, _, _, body, after) ->
                for v in loopVars do add v
                work.Push(after)
                cur <- body
            | PushCatchFrame(_, _, body, afterBody) ->
                work.Push(afterBody)
                cur <- body
            | LowIR.GotoArgs _ ->
                lowered <- false
                linear <- false
            | LowIR.Return _
            | TailCall _
            | TailJump _
            | LowIR.Goto _
            | Throw _
            | ThrowWithUnwind _ ->
                linear <- false
    struct (counts, valueJoin && lowered)

let private computeVRegBindCounts nonRefs expr =
    let struct (counts, _) = computeVRegBindCountsWithCapacity 0 nonRefs expr
    counts

/// `registers`: the function's register numbering (sizes the tables).
let private bindingFacts (registers: LiveIndex) pars body =
    let nonRefs = System.Collections.Generic.Dictionary<VReg, SmiBounds voption>()
    let struct (counts, valueJoin) = computeVRegBindCountsWithCapacity registers.Count nonRefs body
    // Count a reassigned function parameter's incoming value as a definition.
    for p in pars do
        match counts.TryGetValue p with
        | true, n ->
            counts.[p] <- n + 1
            nonRefs.Remove p |> ignore
        | _ -> ()
    if valueJoin then inferJoinBounds counts nonRefs body
    struct (counts, nonRefs)

/// Offer every safepoint node of `expr` (by reference, in pre-order: a node before its
/// children, children in order) its body's free registers, read from `freeOf` (the
/// function's shared liveness, see `freeVRegsWithLabelsCached`).
let private computeSafepointRoots
    (recordSafepoint: Expr -> LiveRegSet -> VReg array option)
    (freeOf: Expr -> LiveRegSet)
    (expr: Expr)
    : (Expr * VReg array) array =
    let entries = ResizeArray<Expr * VReg array>()
    let work = System.Collections.Generic.Stack<Expr>()
    work.Push expr
    while work.Count > 0 do
        let node = work.Pop()
        match node with
        | LetPrim(_, _, _, b)
        | Call(_, _, _, b)
        | CallDirect(_, _, _, b)
        | CallIndirect(_, _, _, b)
        | JsCall(_, _, _, _, b)
        | JsCallIndirect(_, _, _, _, b)
        | LetAllocPtr(_, b)
        | LetJsNewArray(_, _, b)
        | LetHeapRecord(_, _, _, b) ->
            match recordSafepoint node (freeOf b) with
            | Some roots -> entries.Add((node, roots))
            | None -> ()
        | _ -> ()
        pushCodegenChildren work.Push node
    entries.ToArray()

/// The free registers of every node of a function body, computed once and shared by
/// the safepoint tables and the code generator (AllocCtx.FreeVRegsCache).
let private functionFreeVRegs (labelLiveness: LabelLiveness) (body: Expr) =
    let cache = emptyFreeVRegsCache ()
    freeVRegsWithLabelsCached labelLiveness.Registers cache labelLiveness.LiveIns body |> ignore
    cache

let private freeOfCache (labelLiveness: LabelLiveness) cache =
    fun expr -> freeVRegsWithLabelsCached labelLiveness.Registers cache labelLiveness.LiveIns expr

type private CoalescedAllocStep =
    | CoalescedSmallArray of vr: VReg * elems: Atom list * bytes: int * body: Expr
    | CoalescedHeapRecord of vr: VReg * record: HeapRecord * elems: Atom list * bytes: int * body: Expr
    | CoalescedPureStep of expr: Expr * bound: VReg voption * used: Atom list * body: Expr

type private CoalescedAllocGroup = {
    HeadBound: VReg
    HeadElems: Atom list
    HeadBody: Expr
    Steps: CoalescedAllocStep list
    TotalBytes: int
    AllocCount: int
    SkippedNodes: Expr list
    Tail: Expr
}

let private isPureCoalesceIntrinsic = function
    // AOT emits a relocation, JIT resolves the address at compile time.
    | SymbolAddress _
    | FloatSqrt | FloatFromInt | FloatAdd | FloatSub | FloatMul | FloatDiv
    | FloatToInt | FloatCmp | FloatCeil | FloatFloor | FloatTrunc | FloatNearest
    | FloatMin | FloatMax
    | Float32Add | Float32Sub | Float32Mul | Float32Div | Float32Sqrt
    | Float32FromInt | Float32ToInt | Float32Cmp
    | Float32Ceil | Float32Floor | Float32Trunc | Float32Nearest | Float32Min | Float32Max
    | Float32ToFloat64 | Float64ToFloat32
    | IClz _ | ICtz _ | IPopcnt _ | IRotl _ | IRotr _ -> true
    | MemBarrier
    | FloatSin | FloatCos | FloatTan | FloatLog | FloatLog2 | FloatLog10 | FloatExp
    | FloatCbrt | FloatPow | FloatAtan2 | FloatHypot
    | FloatAsin | FloatAcos | FloatAtan | FloatSinh | FloatCosh | FloatTanh
    | FloatLog1p | FloatExpm1 | FloatAsinh | FloatAcosh | FloatAtanh -> false

let private tryAsHeapAllocStep (node: Expr) =
    match node with
    | LetJsNewArray(vr, elems, body) when elems.Length < smallArrayLengthSentinel ->
        let bytes = smallArrayAllocSize elems.Length
        Some (vr, elems, body, CoalescedSmallArray(vr, elems, bytes, body), bytes)
    | LetHeapRecord(vr, record, elems, body) ->
        let bytes, _, _, _ = heapRecordLayout record elems.Length
        Some (vr, elems, body, CoalescedHeapRecord(vr, record, elems, bytes, body), bytes)
    | LetPrim(vr, LowBuiltin name, elems, body) when isHeapRecordConstructorName name ->
        let record = heapRecord name
        let bytes, _, _, _ = heapRecordLayout record elems.Length
        Some (vr, elems, body, CoalescedHeapRecord(vr, record, elems, bytes, body), bytes)
    | _ -> None

let private lowBuiltinIsInlineOnlyCodegen name args =
    match name, args with
    | "NewRecord", _
    | "__rbt_preempt_poll", _
    | "load_exn_value", _
    | "get_exn_payload", _
    | "load_global_this", _
    | "load_array_prototype", _
    | "load_string_prototype", _ ->
        true
    | "FieldGet", [_; Lit _]
    | "FieldSet", [_; Lit _; _]
    | "NewArray", [_; _]
    | "ArrayGet", [_; _]
    | "ArraySet", [_; _; _]
    | "AllocPtrSet", [_]
    | "AllocBytes", [_]
    | "AllocBytes", [_; Lit _]
    | "HeapExhausted", [_; _]
    | "HeapBase", []
    | "CtxPtr", []
    | "CodeAddr", [Lit _]
    | "MemCopy", [_; _; _]
    | "heap_ref_from_abs_ptr", [_]
    | "heap_abs_from_ref", [_]
    | "gc_addr_to_ref", [_]
    | "gc_ref_to_addr", [_; _]
    | "store_exn_value", [_]
    | "js_string_length_value", [_]
    | "js_string_char_code_at", [_; _]
    | "arr_len_smi", [_]
    | "arr_get_index", [_; _] ->
        true
    | _ ->
        packBuiltinIsInlineOnly name args

let private isPureCoalesceBuiltin name args =
    lowBuiltinIsInlineOnlyCodegen name args
    && not (match tryPackInlineBuiltin name with Some entry -> entry.Allocates | None -> false)
    && (match BuiltinMetadata.tryPackBuiltinFacts name with
        | Some facts -> facts.LinearCse || facts.LowIrCse
        | None -> false)

let private tryPureNonSafepointStep (node: Expr) =
    match node with
    | LetAtom(vr, atom, body) ->
        Some (CoalescedPureStep(node, ValueSome vr, [atom], body), body)
    | LetPtrAdd(vr, ptr, offset, body) ->
        Some (CoalescedPureStep(node, ValueSome vr, [ptr; offset], body), body)
    | LetLoad(vr, _, ptr, body) ->
        Some (CoalescedPureStep(node, ValueSome vr, [ptr], body), body)
    | LetHeapLoad(vr, _, ptr, _, body) ->
        Some (CoalescedPureStep(node, ValueSome vr, [ptr], body), body)
    | LetPrim(vr, LowOp _, args, body) ->
        Some (CoalescedPureStep(node, ValueSome vr, args, body), body)
    | LetPrim(vr, LowIntrinsic intr, args, body) when isPureCoalesceIntrinsic intr ->
        Some (CoalescedPureStep(node, ValueSome vr, args, body), body)
    | LetPrim(vr, LowBuiltin name, args, body) when isPureCoalesceBuiltin name args ->
        Some (CoalescedPureStep(node, ValueSome vr, args, body), body)
    | _ -> None

/// Collect a contiguous group of small heap allocations (`LetHeapRecord` / `LetJsNewArray` < sentinel)
/// separated only by pure, non-safepointing steps, up to `nurseryPostCollectionFitBytes`.
/// Shared by `computeAllocSafepointRootsWithLabelLiveIns`, `jitCompileLinear`, and `compileLinear`
/// so safepoint root maps and emitted GC checks stay 1-to-1.
let private collectCoalescedHeapAllocGroup (expr: Expr) : CoalescedAllocGroup option =
    match tryAsHeapAllocStep expr with
    | None -> None
    | Some (headBound, headElems, headBody, headStep, headBytes) ->
        if not (coalesceAllocsEnabled ()) then
            Some {
                HeadBound = headBound
                HeadElems = headElems
                HeadBody = headBody
                Steps = [ headStep ]
                TotalBytes = headBytes
                AllocCount = 1
                SkippedNodes = []
                Tail = headBody
            }
        else
            let committedRev = ResizeArray<CoalescedAllocStep>()
            committedRev.Add(headStep)
            let mutable totalBytes = headBytes
            let mutable allocCount = 1
            let mutable skippedNodes = []
            let mutable tail = headBody
            let mutable pendingPure = []
            let mutable cur = headBody
            let mutable running = true
            while running do
                match tryAsHeapAllocStep cur with
                | Some (_, _, nextBody, nextStep, nextBytes) ->
                    if totalBytes + nextBytes <= nurseryPostCollectionFitBytes then
                        for p in List.rev pendingPure do
                            committedRev.Add(p)
                        pendingPure <- []
                        committedRev.Add(nextStep)
                        totalBytes <- totalBytes + nextBytes
                        allocCount <- allocCount + 1
                        skippedNodes <- cur :: skippedNodes
                        tail <- nextBody
                        cur <- nextBody
                    else
                        running <- false
                | None ->
                    match tryPureNonSafepointStep cur with
                    | Some (pureStep, nextBody) ->
                        pendingPure <- pureStep :: pendingPure
                        cur <- nextBody
                    | None ->
                        running <- false
            Some {
                HeadBound = headBound
                HeadElems = headElems
                HeadBody = headBody
                Steps = committedRev |> Seq.toList
                TotalBytes = totalBytes
                AllocCount = allocCount
                SkippedNodes = skippedNodes
                Tail = tail
            }

/// Optional per-thread preemption-poll filter installed by `AotFrontDoor` when `--preempt-poll` is enabled.
/// `Some skip` inserts safe-point preemption polls on all functions where `skip name` is false.
let mutable private preemptPollSkip : (string -> bool) option = None
let setPreemptPollSkip (skip: (string -> bool) option) : (string -> bool) option =
    let prev = preemptPollSkip
    preemptPollSkip <- skip
    prev

let private computeAllocSafepointRootsWithLabelLiveIns (labelLiveness: LabelLiveness) (freeOf: Expr -> LiveRegSet) (expr: Expr) : SafepointRootTable =
    let skippedNodes = System.Collections.Generic.HashSet<Expr>(ExprReferenceComparer())
    computeSafepointRoots
        (fun node bodyFree ->
            if skippedNodes.Contains node then
                None
            else
                match collectCoalescedHeapAllocGroup node with
                | Some group ->
                    for skipped in group.SkippedNodes do
                        skippedNodes.Add skipped |> ignore
                    Some (liveArrayWith labelLiveness.Registers bodyFree group.HeadBound group.HeadElems)
                | None ->
                    match node with
                    | LetPrim(v, LowBuiltin "AllocPtr", args, _) ->
                        Some (liveArrayWith labelLiveness.Registers bodyFree v args)
                    | LetPrim(v, LowBuiltin "AllocBytes", args, _) ->
                        Some (liveArrayWith labelLiveness.Registers bodyFree v args)
                    | LetPrim(v, LowBuiltin "__rbt_preempt_poll", args, _) ->
                        Some (liveArrayWith labelLiveness.Registers bodyFree v args)
                    | LetAllocPtr(v, _) -> Some (liveArrayWithout labelLiveness.Registers bodyFree v)
                    | _ -> None)
        freeOf
        expr
    |> SafepointRootTable.Build

let computeAllocSafepointRoots (expr: Expr) : VReg array array =
    let liveness = computeLabelLiveIns expr
    (computeAllocSafepointRootsWithLabelLiveIns liveness (freeOfCache liveness (emptyFreeVRegsCache ())) expr).Entries

let computeAllocSafepointRootsForTesting (expr: Expr) : VReg array array =
    computeAllocSafepointRoots expr

// Match genRegisteredBuiltinCall: AOT links external symbols without a JIT
// address. Their effects still matter for live roots and transitive callers.
let private registeredBuiltinMaySafepoint (builtins: BuiltinRegistry) name =
    (BuiltinRegistry.isRegistered builtins name
     || (CodegenThread.AotState.IsSome && not (isHeapRecordConstructorName name)))
    && not (match tryPackInlineBuiltin name with Some entry -> entry.NeverSafepoints | None -> false)
    && BuiltinRegistry.maySafepoint builtins name

let private lowBuiltinEmitsCallSafepoint (builtins: BuiltinRegistry) name args =
    match name, args with
    | "method_arr_push", [_; _] ->
        registeredBuiltinMaySafepoint builtins "method_arr_push"
    | _ ->
        let packAnswer =
            tryPackInlineBuiltin name
            |> Option.bind (fun entry -> entry.CallSafepoint (registeredBuiltinMaySafepoint builtins) args)
        match packAnswer with
        | Some answer -> answer
        | None when lowBuiltinIsInlineOnlyCodegen name args -> false
        | None -> registeredBuiltinMaySafepoint builtins name

let private isNonGcPrimop (ctx: AllocCtx) (builtins: BuiltinRegistry) (bound: VReg) (primop: Primop) (args: Atom list) : bool =
    match primop with
    | LowOp _ -> true
    | LowIntrinsic intr -> isPureCoalesceIntrinsic intr
    | LowJsOp (JsAdd | JsSub | JsMul) -> (registerBounds ctx.NonReferenceWords bound).IsSome
    | LowJsOp _ -> false
    | LowBuiltin ("AllocPtr" | "AllocBytes" | "__rbt_preempt_poll") -> false
    | LowBuiltin name when isHeapRecordConstructorName name -> false
    | LowBuiltin name -> not (lowBuiltinEmitsCallSafepoint builtins name args)

let private computeCallSafepointRootsWithLabelLiveIns (builtins: BuiltinRegistry) (labelLiveness: LabelLiveness) (freeOf: Expr -> LiveRegSet) (expr: Expr) : SafepointRootTable =
    computeSafepointRoots
        (fun node bodyFree ->
            match node with
            | LetPrim(v, LowBuiltin name, args, _)
                when lowBuiltinEmitsCallSafepoint builtins name args ->
                Some (liveArrayWith labelLiveness.Registers bodyFree v args)
            | LetJsNewArray(v, elems, _)
                when not (elems.Length < smallArrayLengthSentinel)
                     && registeredBuiltinMaySafepoint builtins "arr_alloc" ->
                Some (liveArrayWith labelLiveness.Registers bodyFree v elems)
            | _ -> None)
        freeOf
        expr
    |> SafepointRootTable.Build

let computeCallSafepointRoots (builtins: BuiltinRegistry) (expr: Expr) : VReg array array =
    let liveness = computeLabelLiveIns expr
    (computeCallSafepointRootsWithLabelLiveIns builtins liveness (freeOfCache liveness (emptyFreeVRegsCache ())) expr).Entries

let computeCallSafepointRootsForTesting (builtins: BuiltinRegistry) (expr: Expr) : VReg array array =
    computeCallSafepointRoots builtins expr

// ---------------------------------------------------------------------------
// Raw heap addresses across safepoints
//
// The collector moves every live object and updates only what is in a root set:
// JS values (heap references), see RootKinds. An absolute heap address computed by
// a function - `heap_abs_from_ref` (Arr.open_, Str.open_), heap base + reference,
// the allocation pointer, or arithmetic on one of those - is raw bits to the
// collector. Runtime builtins are written with such addresses in locals, and
// nothing in the source says where a collection can happen (`allocPtr()`,
// `Arr.create`, `Str.create`, any call of another builtin), so an address held
// across one silently kept pointing at the object's pre-collection copy.
//
// Two things here:
//
// 1. `rematerializeAddressesAcrossSafepoints` makes it hold by construction. For
//    every safepoint and every raw address live across it, the address is turned
//    into something the collector understands before the safepoint and rebuilt
//    after it:
//      object start `a`:    r = a - heapBase (a heap reference, hence a root)
//                           <safepoint>
//                           a = r + heapBase
//      interior `d` of `b`: off = d - b ; <b as above> ; d = b + off
//    The same vreg is rebound, so uses reached through a loop back-edge see the
//    updated value too.
// 2. The lint (JS_GC_RAWPTR_LINT=1 reports, =error rejects) runs after that and
//    lists what is left: an address whose base object is not known statically.
//
// Classification (flow-insensitive; a vreg takes the join of its definitions):
//   object start := heap_abs_from_ref x | AllocPtr | AllocBytes n | HeapBase + non-literal
//   interior(b)  := address +/- non-address | address & negative literal
//   copies and join parameters take the class of what flows in; a callee
//   parameter takes the class of the arguments passed (interior -> base unknown)
//   address - address, address - HeapBase -> not an address
//
// What this does NOT cover (still conventions of the runtime source):
//   - an address stored to memory (a context slot, the stack) and loaded back;
//   - an object that is still being built when the safepoint is reached: the
//     address is carried over correctly, but the collector copies the object as
//     it is, so every reference field must already hold a valid JS value, and the
//     allocation pointer must already be past it;
//   - arithmetic the classification does not recognise as address arithmetic.
// ---------------------------------------------------------------------------

/// `gc_addr_to_ref a`: the heap reference of the object at address `a` if the
/// object is allocated (a < allocation pointer), else 0 (not a reference). An
/// address at or past the allocation pointer is an allocation in progress or the
/// frontier itself: there is no object there for the collector to move.
let private gcAddrToRefBuiltin = "gc_addr_to_ref"
/// `gc_ref_to_addr r a`: the address for reference `r`, or `a` unchanged when r = 0.
let private gcRefToAddrBuiltin = "gc_ref_to_addr"

type private AddrClass =
    | AddrObject                 // points at an object header
    | AddrFresh                  // the allocation pointer as read: an object that may still be under construction
    | AddrInterior of VReg       // base object vreg + offset
    | AddrUnknownBase            // an address, base object not known

type RawHeapPointerFinding = {
    Function: string
    Safepoint: string
    Live: (VReg * string) list
}

let private rawPtrLintMode =
    lazy (
        match System.Environment.GetEnvironmentVariable "JS_GC_RAWPTR_LINT" with
        | null | "" | "0" -> 0
        | "error" -> 2
        | _ -> 1)

/// JS_GC_REMAT=0 switches the rematerialization off (to demonstrate what it fixes).
let private addressRematEnabled =
    lazy (
        match System.Environment.GetEnvironmentVariable "JS_GC_REMAT" with
        | "0" -> false
        | _ -> true)

let private addrClassName = function
    | AddrObject -> "object"
    | AddrFresh -> "fresh"
    | AddrInterior b -> sprintf "interior of %O" b
    | AddrUnknownBase -> "interior, base unknown"

type private AddrAnalysis = {
    Classes: System.Collections.Generic.Dictionary<VReg, AddrClass>
    /// (callee, parameter index, class of the argument) for every Call with an address argument
    CallArgs: (string * int * AddrClass) list
}

/// `paramClasses.[i]`: what parameter `pars.[i]` holds, when known.
let private analyseRawHeapAddresses (pars: VReg list) (paramClasses: AddrClass option array) (expr: Expr) : AddrAnalysis =
    let defs = System.Collections.Generic.List<VReg * Primop option * Atom list>()
    let plainDefCount = System.Collections.Generic.Dictionary<VReg, int>()
    let addDef v prim args =
        defs.Add((v, prim, args))
    let countPlain v =
        plainDefCount.[v] <- (match plainDefCount.TryGetValue v with | true, n -> n + 1 | _ -> 1)
    let labelParams = System.Collections.Generic.Dictionary<string, VReg list>(System.StringComparer.Ordinal)
    let gotoArgs = System.Collections.Generic.List<string * Atom list>()
    let calls = System.Collections.Generic.List<string * Atom list>()
    let resolver = ContextLoadResolver()
    let loads = System.Collections.Generic.List<VReg * Width * Atom>()
    let work = System.Collections.Generic.Stack<Expr>()
    work.Push expr
    while work.Count > 0 do
        match work.Pop() with
        | LetAtom(v, a, b) ->
            (match a with Lit n -> resolver.DefineLit(v, n) | Vreg _ -> resolver.Define v)
            addDef v None [a]; countPlain v; work.Push b
        | LetPrim(v, prim, args, b) ->
            let prim = normalizeSemanticPrimop prim
            (match prim, args with
             | LowOp (IAdd W64), [x; y] -> resolver.DefineSum(v, x, y)
             // QuoteLang code names the context through the CtxPtr primitive.
             | LowBuiltin "CtxPtr", [] when runtimeContextAddress <> 0L -> resolver.DefineLit(v, runtimeContextAddress)
             | _ -> resolver.Define v)
            addDef v (Some prim) args; countPlain v; work.Push b
        | LetAllocPtr(v, b) -> addDef v (Some (LowBuiltin "AllocPtr")) []; countPlain v; work.Push b
        | LetStackAlloc(v, _, b) -> countPlain v; work.Push b
        | LetPtrAdd(v, ptr, off, b) -> resolver.DefineSum(v, ptr, off); addDef v (Some (LowOp (IAdd W64))) [ptr; off]; countPlain v; work.Push b
        | Call(v, name, args, b) -> calls.Add((name, args)); countPlain v; work.Push b
        | TailCall(name, args) -> calls.Add((name, args))
        | TailJump _ -> ()
        | LetLoad(v, w, ptr, b) -> loads.Add((v, w, ptr)); countPlain v; work.Push b
        | LetHeapLoad(v, _, _, _, b) -> countPlain v; work.Push b
        | HeapStore(_, _, _, _, b) -> work.Push b
        | LetICGet(v, _, _, _, b) | LetICSet(v, _, _, _, _, _, _, b)
        | LetFuncAddr(v, _, b) | LetArgCount(v, b) | LetArgsBase(v, b)
        | LetJsNewArray(v, _, b) | LetHeapRecord(v, _, _, b)
        | CallIndirect(v, _, _, b) | CallDirect(v, _, _, b)
        | JsCall(v, _, _, _, b) | JsCallIndirect(v, _, _, _, b) -> countPlain v; work.Push b
        | Label(_, b) | SetAllocPtr(_, b) | Store(_, _, _, b)
        | PushCatch(_, b) | PopCatch b -> work.Push b
        | CaseTaggedBool(_, t, e) | CaseRawBool(_, t, e) -> work.Push t; work.Push e
        | Switch(_, _, cases, def) ->
            work.Push def
            for _, arm in cases do work.Push arm
        | MultiLabel blocks ->
            for (name, pars, body) in blocks do
                labelParams.[name] <- pars
                work.Push body
        | Loop(loopVars, inits, _, body, after) ->
            for (v, a) in List.zip (List.truncate inits.Length loopVars) (List.truncate loopVars.Length inits) do
                addDef v None [a]
            work.Push body; work.Push after
        | PushCatchFrame(_, _, body, after) -> work.Push body; work.Push after
        | GotoArgs(name, args) -> gotoArgs.Add((name, args))
        | Js.IR.LowIR.Return _ | Js.IR.LowIR.Goto _ | Throw _ | ThrowWithUnwind _ | TailJump _ -> ()
    for (name, args) in gotoArgs do
        match labelParams.TryGetValue name with
        | true, pars ->
            for (v, a) in List.zip (List.truncate args.Length pars) (List.truncate pars.Length args) do
                addDef v None [a]
        | false, _ -> ()
    // The heap base / the allocation pointer read through the context (see
    // ContextLoadResolver): the same as the primitives.
    for (v, w, ptr) in loads do
        match resolver.Classify(w, ptr) with
        | Some LoadsHeapBase -> addDef v (Some (LowBuiltin "HeapBase")) []
        | Some LoadsAllocPtr -> addDef v (Some (LowBuiltin "AllocPtr")) []
        | None -> ()
    let heapBase = System.Collections.Generic.HashSet<VReg>()
    // Results of integer arithmetic: `heapBase + (ref + 8)` is an address, but not
    // of an object header.
    let arithmetic = System.Collections.Generic.HashSet<VReg>()
    for (v, prim, _) in defs do
        match prim with
        | Some (LowBuiltin "HeapBase") -> heapBase.Add v |> ignore
        | Some (LowOp (IAdd _ | ISub _ | IMul _ | IShl _)) -> arithmetic.Add v |> ignore
        | _ -> ()
    let isArithmetic = function Vreg v -> arithmetic.Contains v | Lit _ -> false
    let cls = System.Collections.Generic.Dictionary<VReg, AddrClass>()
    for (i, p) in List.indexed pars do
        if i < paramClasses.Length then
            match paramClasses.[i] with
            | Some c -> cls.[p] <- c
            | None -> ()
    let isAddr = function Vreg v -> cls.ContainsKey v | Lit _ -> false
    let isBase = function Vreg v -> heapBase.Contains v | Lit _ -> false
    let isLit = function Lit _ -> true | Vreg _ -> false
    // A base must keep one value from the point the interior address is computed
    // to the safepoint: bound once, or a join parameter.
    let stableBase v =
        match plainDefCount.TryGetValue v with
        | true, n -> n <= 1
        | _ -> true
    let derive a =
        match a with
        | Vreg v ->
            match cls.[v] with
            | AddrObject | AddrFresh -> if stableBase v then AddrInterior v else AddrUnknownBase
            | other -> other
        | Lit _ -> AddrUnknownBase
    let join (a: AddrClass) (b: AddrClass) =
        match a, b with
        | _ when a = b -> a
        | (AddrObject | AddrFresh), (AddrObject | AddrFresh) -> AddrFresh
        | _ -> AddrUnknownBase
    let mutable changed = true
    while changed do
        changed <- false
        for (v, prim, args) in defs do
            let computed =
                match prim, args with
                | Some (LowBuiltin ("heap_abs_from_ref" | "AllocBytes")), _ -> ValueSome AddrObject
                | Some (LowBuiltin "AllocPtr"), _ -> ValueSome AddrFresh
                | Some (LowOp (IAdd W64)), [a; b] ->
                    if isAddr a && not (isAddr b) then ValueSome (derive a)
                    elif isAddr b && not (isAddr a) then ValueSome (derive b)
                    elif isBase a && not (isLit b) && not (isBase b) then ValueSome (if isArithmetic b then AddrUnknownBase else AddrObject)
                    elif isBase b && not (isLit a) && not (isBase a) then ValueSome (if isArithmetic a then AddrUnknownBase else AddrObject)
                    else ValueNone
                | Some (LowOp (ISub W64)), [a; b] ->
                    if isAddr a && not (isAddr b) && not (isBase b) then ValueSome (derive a) else ValueNone
                | Some (LowOp (IAnd W64)), [a; Lit m] when m < 0L -> if isAddr a then ValueSome (derive a) else ValueNone
                | Some (LowOp (IAnd W64)), [Lit m; a] when m < 0L -> if isAddr a then ValueSome (derive a) else ValueNone
                | None, [a] -> (match a with Vreg r when cls.ContainsKey r -> ValueSome cls.[r] | _ -> ValueNone)
                | _ -> ValueNone
            match computed with
            | ValueSome c ->
                // An interior address is never its own base (loop pointers: p = p + 4).
                let c = match c with AddrInterior b when b = v -> (match cls.TryGetValue v with | true, old -> old | _ -> c) | _ -> c
                match cls.TryGetValue v with
                | true, old ->
                    let merged = join old c
                    if merged <> old then
                        cls.[v] <- merged
                        changed <- true
                | false, _ ->
                    cls.[v] <- c
                    changed <- true
            | ValueNone -> ()
    let callArgs =
        [ for (name, args) in calls do
            for (i, a) in List.indexed args do
                match a with
                | Vreg v when cls.ContainsKey v ->
                    yield (name, i, (match cls.[v] with AddrObject -> AddrObject | AddrFresh -> AddrFresh | _ -> AddrUnknownBase))
                | _ -> () ]
    { Classes = cls; CallArgs = callArgs }

/// Keep diagnostic data without formatting it or capturing a closure at every site.
[<Struct>]
type private SafepointDescription =
    | FixedSite of label: string
    | NamedSite of prefix: string * name: string
    | JsSite of op: JsOp
    member site.Describe() =
        match site with
        | FixedSite label -> label
        | NamedSite(prefix, name) -> prefix + name
        | JsSite op -> sprintf "jsop %A" op

/// The result register and description of a potentially collecting node.
let private safepointOfNode (builtins: BuiltinRegistry) (functionMaySafepoints: Map<string, bool>) (node: Expr) =
    match node with
    | LetPrim(v, prim, args, _) ->
        match normalizeSemanticPrimop prim with
        | LowBuiltin ("AllocPtr" | "AllocBytes" | "__rbt_preempt_poll" as name) -> ValueSome struct (v, FixedSite name)
        | LowBuiltin name when isHeapRecordConstructorName name || lowBuiltinEmitsCallSafepoint builtins name args ->
            ValueSome struct (v, NamedSite("call ", name))
        | LowJsOp op -> ValueSome struct (v, JsSite op)
        | _ -> ValueNone
    | LetAllocPtr(v, _) -> ValueSome struct (v, FixedSite "AllocPtr")
    | LetJsNewArray(v, _, _) | LetHeapRecord(v, _, _, _) -> ValueSome struct (v, FixedSite "new-array")
    | Call(v, name, _, _) ->
        if Map.tryFind name functionMaySafepoints |> Option.defaultValue true then ValueSome struct (v, NamedSite("call-fn ", name)) else ValueNone
    | CallDirect(v, _, _, _) -> ValueSome struct (v, FixedSite "call-direct")
    | CallIndirect(v, _, _, _) -> ValueSome struct (v, FixedSite "call-indirect")
    | JsCall(v, name, _, _, _) -> ValueSome struct (v, NamedSite("jscall ", name))
    | JsCallIndirect(v, _, _, _, _) -> ValueSome struct (v, FixedSite "jscall-indirect")
    | LetICGet(v, _, _, _, _) -> ValueSome struct (v, FixedSite "ic-get")
    | LetICSet(v, _, _, _, _, _, _, _) -> ValueSome struct (v, FixedSite "ic-set")
    | _ -> ValueNone

/// For every safepoint node of `body` (by reference): the raw addresses live after it.
let private addressesLiveAcrossSafepoints
    (builtins: BuiltinRegistry)
    (functionMaySafepoints: Map<string, bool>)
    (labelLiveIns: LabelLiveness)
    (classes: System.Collections.Generic.Dictionary<VReg, AddrClass>)
    (body: Expr)
    =
    let found = System.Collections.Generic.Dictionary<Expr, struct (SafepointDescription * VReg list)>(HashIdentity.Reference)
    if classes.Count > 0 then
        computeSafepointRoots
            (fun node bodyFree ->
                match safepointOfNode builtins functionMaySafepoints node with
                | ValueSome struct (v, kind) ->
                    let regs = liveArrayWithout labelLiveIns.Registers bodyFree v
                    let mutable live = []
                    for i = regs.Length - 1 downto 0 do
                        if classes.ContainsKey regs.[i] then live <- regs.[i] :: live
                    if not live.IsEmpty then found.[node] <- struct (kind, live)
                | ValueNone -> ()
                None)
            (freeOfCache labelLiveIns (emptyFreeVRegsCache ()))
            body
        |> ignore
    found

/// Findings of the raw-heap-pointer lint, accumulated per process (tests read them).
let rawHeapPointerFindings = System.Collections.Generic.List<RawHeapPointerFinding>()

[<Struct>]
type private CodegenRewrite =
    | StopWith of replacement: Expr
    | Descend
    | ReplaceLinear of body: Expr * finish: (Expr -> Expr)

[<Struct>]
type private CodegenRewriteWork =
    | EnterNode of node: Expr
    | FinishNode of original: Expr * firstChild: int
    | FinishLinear of rebuild: (Expr -> Expr)

// Unlike rewriteBottomUp, enter runs in source preorder: rematerialization
// allocates fresh registers at entry, and catch cleanup can prune a subtree.
let private rewriteCodegenBody enter expr =
    let work = System.Collections.Generic.Stack<CodegenRewriteWork>()
    let results = ResizeArray<struct (Expr * bool)>()
    let mutable cursor = 0
    let nextChild (_: Expr) =
        let struct (child, _) = results.[cursor]
        cursor <- cursor + 1
        child
    let visit e = work.Push(EnterNode e)
    visit expr
    while work.Count <> 0 do
        match work.Pop() with
        | EnterNode e ->
            match enter e with
            | StopWith r -> results.Add(struct (r, not (obj.ReferenceEquals(r, e))))
            | ReplaceLinear(b, rebuild) ->
                work.Push(FinishLinear rebuild)
                visit b
            | Descend ->
                work.Push(FinishNode(e, results.Count))
                pushCodegenChildren visit e
        | FinishLinear rebuild ->
            let i = results.Count - 1
            let struct (child, _) = results.[i]
            results.[i] <- struct (rebuild child, true)
        | FinishNode(e, first) ->
            let mutable changed = false
            let mutable i = first
            while not changed && i < results.Count do
                let struct (_, different) = results.[i]
                changed <- different
                i <- i + 1
            cursor <- first
            let r = if changed then LowIR.mapChildren nextChild e else e
            results.RemoveRange(first, results.Count - first)
            results.Add(struct (r, changed))
    let struct (root, _) = results.[0]
    root

/// JS_GC_REMAT_DUMP, read once per process (a development aid nothing sets in-process).
let private rematDumpSetting = lazy (System.Environment.GetEnvironmentVariable "JS_GC_REMAT_DUMP")

[<Struct>]
type private RematDumpWork =
    | DumpNode of depth: int * node: Expr
    | DumpLine of indentation: int * text: string

/// Rewrite `body` so that no raw heap address is live across a safepoint (see the
/// comment block above). Returns the body unchanged when there is nothing to do.
let private rematerializeAddressesInBody
    (builtins: BuiltinRegistry)
    (functionMaySafepoints: Map<string, bool>)
    (funcName: string)
    (pars: VReg list)
    (paramClasses: AddrClass option array)
    (precomputed: AddrAnalysis voption)
    (body: Expr)
    : Expr =
    let analysis =
        match precomputed with
        | ValueSome analysis -> analysis
        | ValueNone -> analyseRawHeapAddresses pars paramClasses body
    let classes = analysis.Classes
    // JS_GC_REMAT_DUMP=<substring of a function name>: print the function as the
    // safepoint passes see it, and what they classified (development aid).
    (match rematDumpSetting.Value with
     | null | "" -> ()
     | wanted when funcName.Contains wanted ->
        eprintfn "[gc-remat-dump] func=%s ctx=0x%X classes=%s"
            funcName runtimeContextAddress
            (classes |> Seq.map (fun kv -> sprintf "%O:%s" kv.Key (addrClassName kv.Value)) |> String.concat ",")
        // Print each node without formatting its continuation.
        let atom = function Vreg v -> sprintf "%O" v | Lit n -> sprintf "%d" n
        let atoms (xs: Atom list) = xs |> List.map atom |> String.concat ", "
        let work = System.Collections.Generic.Stack<RematDumpWork>()
        let dump depth e = work.Push(DumpNode(depth, e))
        let later depth text = work.Push(DumpLine(depth, text))
        let print depth text = eprintfn "[gc-remat-dump] %s%s" (System.String(' ', depth)) text
        let emit depth e =
            let line fmt = Printf.kprintf (print depth) fmt
            match e with
            | LetAtom(v, a, b) -> line "%O = %s" v (atom a); dump depth b
            | LetPrim(v, prim, args, b) -> line "%O = %A(%s)" v prim (atoms args); dump depth b
            | LetLoad(v, w, ptr, b) -> line "%O = load %A [%s]" v w (atom ptr); dump depth b
            | LetHeapLoad(v, w, ptr, off, b) -> line "%O = heapload %A [%s+%d]" v w (atom ptr) off; dump depth b
            | LetPtrAdd(v, ptr, off, b) -> line "%O = %s + %s" v (atom ptr) (atom off); dump depth b
            | LetAllocPtr(v, b) -> line "%O = allocptr" v; dump depth b
            | LetStackAlloc(v, bytes, b) -> line "%O = stackalloc %d" v bytes; dump depth b
            | Store(w, ptr, value, b) -> line "store %A [%s] <- %s" w (atom ptr) (atom value); dump depth b
            | HeapStore(w, ptr, off, value, b) -> line "heapstore %A [%s+%d] <- %s" w (atom ptr) off (atom value); dump depth b
            | Call(v, name, args, b) -> line "%O = call %s(%s)" v name (atoms args); dump depth b
            | TailCall(name, args) -> line "tailcall %s(%s)" name (atoms args)
            | TailJump target -> line "tailjump %s" (atom target)
            | CallIndirect(v, addr, args, b) -> line "%O = callindirect %s(%s)" v (atom addr) (atoms args); dump depth b
            | CaseRawBool(c, t, f) | CaseTaggedBool(c, t, f) ->
                line "if %s" (atom c)
                dump (depth + 2) f; later depth "else"; dump (depth + 2) t
            | Switch(w, s, cases, def) ->
                line "switch[%A] %s" w (atom s)
                dump (depth + 2) def; later depth "default:"
                for (k, arm) in List.rev cases do
                    dump (depth + 2) arm; later depth (sprintf "case %d:" k)
            | MultiLabel blocks ->
                for (name, pars, body) in List.rev blocks do
                    dump (depth + 2) body
                    later depth (sprintf "label %s(%s):" name (pars |> List.map (sprintf "%O") |> String.concat ", "))
            | Loop(vars, inits, _, body, after) ->
                line "loop (%s) = (%s)" (vars |> List.map (sprintf "%O") |> String.concat ", ") (atoms inits)
                dump depth after; later depth "after loop"; dump (depth + 2) body
            | GotoArgs(name, args) -> line "goto %s(%s)" name (atoms args)
            | LowIR.Goto name -> line "goto %s" name
            | LowIR.Return a -> line "return %s" (atom a)
            | Label(name, b) -> line "label %s" name; dump depth b
            | SetAllocPtr(a, b) -> line "setallocptr %s" (atom a); dump depth b
            | PushCatch(handler, b) -> line "pushcatch %s" handler; dump depth b
            | PopCatch b -> line "popcatch"; dump depth b
            | PushCatchFrame(_, handler, b, after) ->
                line "try (handler %s)" handler
                dump depth after; later depth "after try"; dump (depth + 2) b
            | JsCall(v, name, thisArg, args, b) -> line "%O = jscall %s(this=%s; %s)" v name (atom thisArg) (atoms args); dump depth b
            | JsCallIndirect(v, addr, thisArg, args, b) -> line "%O = jscallindirect %s(this=%s; %s)" v (atom addr) (atom thisArg) (atoms args); dump depth b
            | LetFuncAddr(v, name, b) -> line "%O = funcaddr %s" v name; dump depth b
            | Throw(label, value) -> line "throw %s -> %s" (atom value) label
            | ThrowWithUnwind(_, value) -> line "throw-unwind %s" (atom value)
            | LetICGet(v, o, _, _, b) -> line "%O = icget %s" v (atom o); dump depth b
            | LetICSet(v, o, k, va, _, _, _, b) -> line "%O = icset %s[%s] = %s" v (atom o) (atom k) (atom va); dump depth b
            | LetJsNewArray(v, xs, b) -> line "%O = newarray(%s)" v (atoms xs); dump depth b
            | LetArgCount(v, b) -> line "%O = argcount" v; dump depth b
            | LetArgsBase(v, b) -> line "%O = argsbase" v; dump depth b
            | CallDirect(v, addr, args, b) -> line "%O = calldirect %d(%s)" v addr (atoms args); dump depth b
            | LetHeapRecord(v, record, args, b) -> line "%O = heaprecord %s(%s)" v record.Ctor (atoms args); dump depth b
        dump 2 body
        while work.Count <> 0 do
            match work.Pop() with
            | DumpNode(depth, e) -> emit depth e
            | DumpLine(depth, text) -> print depth text
     | _ -> ())
    if classes.Count = 0 then body
    else
        let labelLiveIns = computeLabelLiveIns body
        let sites = addressesLiveAcrossSafepoints builtins functionMaySafepoints labelLiveIns classes body
        if sites.Count = 0 then body
        else
            let mutable nextVReg =
                let counts = computeVRegBindCounts null body
                let mutable m = pars.Length - 1
                for kv in counts do if kv.Key.Id > m then m <- kv.Key.Id
                for kv in classes do if kv.Key.Id > m then m <- kv.Key.Id
                m + 1
            let fresh () =
                let v = nextVReg
                nextVReg <- nextVReg + 1
                v
            /// (code before the safepoint, code after it) as wrappers.
            let plan (site: SafepointDescription) (live: VReg list) : (Expr -> Expr) * (Expr -> Expr) * VReg list =
                let objects = System.Collections.Generic.List<VReg>()
                let interiors = System.Collections.Generic.List<VReg * VReg>()
                let unknown = System.Collections.Generic.List<VReg>()
                for v in live do
                    match classes.[v] with
                    | AddrObject | AddrFresh -> if not (objects.Contains v) then objects.Add v
                    | AddrInterior b ->
                        interiors.Add((v, b))
                        if not (objects.Contains b) then objects.Add b
                    | AddrUnknownBase -> unknown.Add v
                if unknown.Count > 0 then
                    let kind = site.Describe()
                    let f =
                        { Function = funcName
                          Safepoint = kind
                          Live = unknown |> Seq.map (fun v -> v, addrClassName classes.[v]) |> List.ofSeq }
                    rawHeapPointerFindings.Add f
                    if rawPtrLintMode.Value <> 0 then
                        eprintfn "[gc-rawptr-lint] func=%s safepoint=%s live=%s"
                            f.Function f.Safepoint
                            (f.Live |> List.map (fun (v, how) -> sprintf "%O(%s)" v how) |> String.concat ",")
                    if rawPtrLintMode.Value = 2 then
                        failwithf "raw heap address with no known base object is live across a safepoint (%s) in %s" kind funcName
                // The offset of an interior address from its object, and the object's reference.
                let offs = interiors |> Seq.map (fun (d, b) -> d, b, VReg.stated (fresh ()) ValueKind.Int) |> List.ofSeq
                let refs = objects |> Seq.map (fun o -> o, VReg.stated (fresh ()) ValueKind.Ref) |> List.ofSeq
                let before (rest: Expr) =
                    let withRefs =
                        List.foldBack (fun (o, r) acc -> LetPrim(r, LowBuiltin gcAddrToRefBuiltin, [Vreg o], acc)) refs rest
                    List.foldBack (fun (d, b, off) acc -> LetPrim(off, LowOp (ISub W64), [Vreg d; Vreg b], acc)) offs withRefs
                let after (rest: Expr) =
                    let withInteriors =
                        List.foldBack (fun (d, b, off) acc -> LetPrim(d, LowOp (IAdd W64), [Vreg b; Vreg off], acc)) offs rest
                    List.foldBack (fun (o, r) acc -> LetPrim(o, LowBuiltin gcRefToAddrBuiltin, [Vreg r; Vreg o], acc)) refs withInteriors
                before, after, (objects |> Seq.filter (fun o -> classes.[o] = AddrFresh) |> List.ofSeq)
            rewriteCodegenBody (fun node ->
                match sites.TryGetValue node with
                | false, _ -> Descend
                | true, struct (kind, live) ->
                    let before, after, freshObjects = plan kind live
                    // Safepoint sites are linear; the new reference is live across
                    // this node, and the raw address is reconstructed on return.
                    match LowIR.exprStep node with
                    | _, [b] ->
                        ReplaceLinear(b, fun b' ->
                            let resumed = after b'
                            let instr =
                                match node with
                                | LetAllocPtr(v, _) | LetPrim(v, LowBuiltin "AllocPtr", [], _) when not freshObjects.IsEmpty ->
                                    LetPrim(v, LowBuiltin "AllocPtr", List.map Vreg freshObjects, resumed)
                                | _ -> LowIR.mapChildren (fun _ -> resumed) node
                            before instr)
                    | _ -> failwith "nonlinear safepoint rematerialization site") body

/// Whole-program driver: parameter classes are propagated from call sites, then
/// each function body (and main) is rewritten.
let private rematerializeAddressesAcrossSafepoints (builtins: BuiltinRegistry) (functionMaySafepoints: Map<string, bool>) (prog: Program) : Program =
    if not addressRematEnabled.Value then prog
    else
        let funcs = prog.Functions |> List.toArray
        let paramClasses = System.Collections.Generic.Dictionary<string, AddrClass option array>(System.StringComparer.Ordinal)
        for f in funcs do paramClasses.[f.Name] <- Array.create f.Params.Length None
        let mutable changed = true
        let mutable rounds = 0
        // Only functions that are passed an address need more than the first round.
        let mutable pending = funcs |> Array.map (fun f -> f.Name) |> Set.ofArray
        // Each function's last analysis and the parameter classes it was made with.
        let analysed = System.Collections.Generic.Dictionary<string, struct (Expr * AddrClass option array * AddrAnalysis)>(System.StringComparer.Ordinal)
        while changed && rounds < 8 do
            changed <- false
            rounds <- rounds + 1
            let mutable next = Set.empty
            for f in funcs do
                if Set.contains f.Name pending then
                    let analysis = analyseRawHeapAddresses f.Params paramClasses.[f.Name] f.Body
                    analysed.[f.Name] <- struct (f.Body, Array.copy paramClasses.[f.Name], analysis)
                    for (callee, index, c) in analysis.CallArgs do
                        match paramClasses.TryGetValue callee with
                        | true, mask when index < mask.Length ->
                            let merged =
                                match mask.[index] with
                                | None -> Some c
                                | Some old ->
                                    Some (
                                        match old, c with
                                        | _ when old = c -> old
                                        | (AddrObject | AddrFresh), (AddrObject | AddrFresh) -> AddrFresh
                                        | _ -> AddrUnknownBase)
                            if merged <> mask.[index] then
                                mask.[index] <- merged
                                next <- Set.add callee next
                                changed <- true
                        | _ -> ()
            pending <- next
        { prog with
            Functions =
                prog.Functions
                |> List.map (fun f ->
                    // The fixpoint's analysis, unless the parameter classes changed after it.
                    let precomputed =
                        match analysed.TryGetValue f.Name with
                        | true, struct (body, classes, analysis)
                            when obj.ReferenceEquals(body, f.Body) && classes = paramClasses.[f.Name] -> ValueSome analysis
                        | _ -> ValueNone
                    { f with Body = rematerializeAddressesInBody builtins functionMaySafepoints f.Name f.Params paramClasses.[f.Name] precomputed f.Body })
            Main = rematerializeAddressesInBody builtins functionMaySafepoints "<main>" [] [||] ValueNone prog.Main }

/// JS_CODEGEN_MAY_GC_TRACE, read once per process (a development aid nothing sets in-process).
let private mayGcTraceSetting = lazy (System.Environment.GetEnvironmentVariable("JS_CODEGEN_MAY_GC_TRACE"))

let private inferFunctionMaySafepoints (builtins: BuiltinRegistry) (prog: Program) : Map<string, bool> =
    let functionsByName =
        prog.Functions
        |> List.map (fun f -> f.Name, f)
        |> Map.ofList

    let functionMaySafepoint (known: Map<string, bool>) name =
        if Map.containsKey name functionsByName then
            Map.tryFind name known |> Option.defaultValue false
        else
            true

    let exprMaySafepoint (known: Map<string, bool>) expr =
        existsCodegenNode (function
            | LetPrim(_, LowBuiltin name, args, _) ->
                name = "AllocPtr" || name = "AllocBytes" || name = "__rbt_preempt_poll"
                || lowBuiltinEmitsCallSafepoint builtins name args
                || isHeapRecordConstructorName name
                || (match tryPackInlineBuiltin name with Some entry -> entry.Allocates | None -> false)
            | Call(_, name, _, _) | TailCall(name, _) | JsCall(_, name, _, _, _) -> functionMaySafepoint known name
            | LetICGet _ | LetICSet _ | LetAllocPtr _ | LetJsNewArray _ | LetHeapRecord _
            | CallIndirect _ | CallDirect _ | JsCallIndirect _ | TailJump _ -> true
            | _ -> false) expr

    let mutable known =
        functionsByName
        |> Map.map (fun _ _ -> false)

    let mutable changed = true
    let mutable guard = 0
    while changed && guard < 32 do
        changed <- false
        let next =
            functionsByName
            |> Map.map (fun name func ->
                let oldValue = Map.tryFind name known |> Option.defaultValue false
                let newValue = oldValue || exprMaySafepoint known func.Body
                if newValue <> oldValue then changed <- true
                newValue)
        known <- next
        guard <- guard + 1

    match mayGcTraceSetting.Value with
    | null | "" -> ()
    | filter ->
        known
        |> Map.toList
        |> List.filter (fun (name, _) -> filter = "1" || name.Contains(filter))
        |> List.iter (fun (name, mayGc) ->
            eprintfn "[codegen-may-gc] %s -> %b" name mayGc)

    known

let private ensurePopCatchOnNormalExit (localLabels: Set<string>) (expr: Expr) =
    rewriteCodegenBody (fun node ->
        match node with
        | LowIR.Return _ -> StopWith (PopCatch node)
        | LowIR.Goto n | GotoArgs(n, _) when not (Set.contains n localLabels) -> StopWith (PopCatch node)
        // Already-popped regions and function-address continuations are opaque here.
        | PopCatch _ | LetFuncAddr _ -> StopWith node
        | _ -> Descend) expr

// ============================================================================
// JS Function Prologue
// ============================================================================

/// JS calling convention stack layout (after prologue):
///   [RBP + 16] = this
///   [RBP + 24] = argCount
///   [RBP + 32] = args[0]
///   [RBP + 40] = args[1]
///   ...
///   [RBP - 8]  = local param slot 0
///   [RBP - 16] = local param slot 1
///   ...

/// Address of normalizeArgs intrinsic (set during init)
let mutable normalizeArgsAddr : int64 = 0L

// ---------------------------------------------------------------------------
// The write barrier
//
// A store of a heap reference into an old object must be remembered: a nursery
// collection does not walk the old generation. `storeBarrierBytes` marks the card of
// the slot written, and every store of 32 or 64 bits the code generator emits for
// Store / HeapStore carries it, so a new store path in a runtime builtin cannot
// forget it. Stores it does not see (hand-assembled code) call it themselves.
// The test is on values, not types: an integer that looks like a young reference
// dirties a card, which costs a scan and is otherwise harmless, because the collector
// reads a dirty card through the object maps.
//
// slot = absolute address of the slot, value = the 32-bit value zero- or sign-extended,
// tmp = a free register, or the value register when the value is not needed after the store
// (then it is clobbered). slot is preserved; flags are clobbered.
// ---------------------------------------------------------------------------
/// The write barrier (HeapCodegen.Barrier). Public names kept for BaselineV4.
let storeBarrierBytes (slot: Reg) (value: Reg) (tmp: Reg) : byte[] = Barrier.bytes slot value tmp

/// A 64-bit store can hold two slots, or anything: only the target is tested.
let storeBarrierWideBytes (slot: Reg) (tmp: Reg) : byte[] = Barrier.wideBytes slot tmp


/// Builtins whose stores need no barrier (the collector rewrites the heap with nothing young left
/// behind it). Matched on the builtin a function belongs to.
let private noStoreBarrierBuiltins = System.Collections.Generic.HashSet<string>()
let declareNoStoreBarrier (name: string) = noStoreBarrierBuiltins.Add name |> ignore

// A local rel32 call adds only its return PC to the stack. These leaves
// make no calls or allocations and touch neither the root chain nor any
// live register except RCX (scratch), exactly as in the inline barrier.
// Leaves are interned by reference: one body per target, built on first use.
let private perTarget (make: unit -> 'T) =
    let cache = System.Collections.Concurrent.ConcurrentDictionary<Js.Asm.Target.Arch, Lazy<'T>>()
    fun () ->
        cache.GetOrAdd(
            Js.Asm.Target.current,
            fun _ -> lazy (GcPolicy.withPolicy GcPolicy.generational make)).Value
let private narrowStoreBarrierCall = perTarget (fun () -> CallLeaf(storeBarrierBytes Reg.R0 Reg.R1 Reg.R1))
let private wideStoreBarrierCall = perTarget (fun () -> CallLeaf(storeBarrierWideBytes Reg.R0 Reg.R1))

/// The barrier of a store just emitted: RAX = the slot, RCX = the value (clobbered).
let private storeBarrierAfter (ctx: AllocCtx) (width: Width) (ptr: Atom) (value: Atom) : S =
    if (GcPolicy.current ()).WriteBarrier = NoBarrier then
        Nil
    else
        let provablyNoReference =
            (match width with W8 | W16 -> true | _ -> false)
            || (match value with Lit _ -> true | _ -> false)
            || (match ptr with Lit _ -> true | _ -> false)
            || atomIsKnownAllocPtr ctx ptr
            || atomIsKnownYoungHeapRef ctx ptr
            // Only the low word is proven. A wide write can cover a second traced
            // slot, regardless of the tag in its low word.
            || (width = W32 && (match value with Vreg v -> ctx.NonReferenceWords.ContainsKey v | _ -> false))
        if provablyNoReference || noStoreBarrierBuiltins.Contains (builtinNameOfFunction CodegenThread.CurrentCompileFuncName) then Nil
        elif width = W64 then wideStoreBarrierCall ()
        else narrowStoreBarrierCall ()

let private arrayHoleBits = 7L

/// R2 := absolute address of the live array `arr` (forwarding followed); R0 :=
/// its small length field, branching to `large` for a large array. Clobbers R1.
let private emitArrayHeader (a: Masm.Asm) (ctx: AllocCtx) (arr: Atom) (large: Masm.Label) =
    a.Emit(loadAtomToBytes ctx arr Reg.R2)
    a.Emit(Obj.absFromRef Reg.R2 Reg.R2)
    Obj.followForwarding a Reg.R2 Reg.R1

let private loadSmallArrayLength (a: Masm.Asm) (dst: Reg) =
    a.Emit(Mc.ld32 dst Reg.R2 0)
    a.Emit(Mc.shrImm dst 16)
    a.Emit(Mc.andImm dst 0xFFFF)

let private genArrGetIndexRaw (ctx: AllocCtx) (arr: Atom) (index: Atom) =
    asmBytes (fun a ->
        let undef = a.NewLabel()
        let large = a.NewLabel()
        let normalize = a.NewLabel()
        let fin = a.NewLabel()
        emitArrayHeader a ctx arr large
        a.Emit(loadAtomToBytes ctx index Reg.R0)
        a.Branch(CCmp(Machine.Lt, Machine.W64, Reg.R0, Imm 0L), undef)
        loadSmallArrayLength a Reg.R1
        a.Branch(CCmp(Machine.Eq, Machine.W64, Reg.R1, Imm(int64 smallArrayLengthSentinel)), large, false)
        a.Branch(CCmp(GeU, Machine.W64, Reg.R0, Rg Reg.R1), undef)
        a.Emit(Mc.ld32x Reg.R0 Reg.R2 Reg.R0 4 (int Js.QuoteLang.TypedPtr.Offsets.ArrayData))
        a.Jump(normalize, false)
        a.Bind large
        a.Emit(Mc.ld32 Reg.R1 Reg.R2 (int Js.QuoteLang.TypedPtr.Offsets.LargeArrayLength))
        a.Branch(CCmp(GeU, Machine.W64, Reg.R0, Rg Reg.R1), undef)
        a.Emit(Mc.ld32x Reg.R0 Reg.R2 Reg.R0 4 (int Js.QuoteLang.TypedPtr.Offsets.LargeArrayData))
        a.Bind normalize
        a.Branch(CCmp(Machine.Eq, Machine.W64, Reg.R0, Imm arrayHoleBits), undef, false)
        // A heap reference element: the live object's reference.
        a.Emit(Ref.normalizeBytes Reg.R0 Reg.R2 Reg.R1)
        a.Jump(fin, false)
        a.Bind undef
        a.Emit(movImmBest Reg.R0 Value.undefinedBits)
        a.Bind fin)

let private genArrLenSmiRaw (ctx: AllocCtx) (arr: Atom) =
    asmBytes (fun a ->
        let large = a.NewLabel()
        let encode = a.NewLabel()
        emitArrayHeader a ctx arr large
        loadSmallArrayLength a Reg.R0
        a.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R0, Imm(int64 smallArrayLengthSentinel)), encode, false)
        a.Bind large
        a.Emit(Mc.ld32 Reg.R0 Reg.R2 (int Js.QuoteLang.TypedPtr.Offsets.LargeArrayLength))
        a.Bind encode
        a.Emit(Value.smiEncode Reg.R0 Reg.R0))

/// The outgoing stack words of a call: word i at [SP+8i] (word 0 lowest), in one
/// reservation that also holds the alignment pad for the `depthBefore` bytes
/// already pushed below the aligned frame. Returns the reservation (the bytes
/// the caller releases after the call). `store i` emits the store of word i.
let private outgoingWordsBytes (depthBefore: int) (n: int) =
    let bytes = Js.Asm.Abi.pushSize n
    bytes + alignPadFor (depthBefore + bytes)

let private storeOutgoingWord (i: int) (reg: Reg) = Instr(Mc.st64 Reg.SP (8 * i) reg)

let private storeOutgoingAtom ctx scratch i arg =
    match tryAtomInFReg ctx arg with
    | Some freg -> Instr(Masm.fStore Machine.Double (Mem.at Reg.SP (i * 8)) freg)
    | None ->
        match tryAtomInOtherReg ctx arg with
        | Some reg -> storeOutgoingWord i reg
        | None -> seqList [loadAtomTo ctx arg scratch; storeOutgoingWord i scratch]

let private reserveOutgoing (reserve: int) : S =
    if reserve = 0 then Nil else Instr(Mc.adjustSp (-reserve))

let private releaseOutgoing (reserve: int) : S =
    if reserve = 0 then Nil else Instr(Mc.adjustSp reserve)

/// Stack arguments precede the parallel register transfer. Only shadow
/// space, real stack arguments and alignment padding belong in the reserve.
let private emitNativeCall ctx vr addr args body emit =
    let abi = Js.Asm.Abi.current ()
    let frame = tryBuildCallRootFrame ctx true "call-direct" vr body args
    let saved =
        callerSavedRegsForCallWithRootFrame ctx frame.IsSome vr body
        |> List.filter (fun reg -> List.contains reg abi.CallerSaved || List.contains reg abi.ExtraAllocCallerSaved)
    let savedFRegs = liveFRegsForCall ctx true vr body
    let fpSaveBytes, fpSaveS = saveFRegsToStack savedFRegs
    let n = abi.Args.Length
    let shadow = abi.ShadowSpace / 8
    let depth = callRootFrameBytes frame + Js.Asm.Abi.pushSize saved.Length + fpSaveBytes
    let reserve = outgoingWordsBytes depth (shadow + max 0 (args.Length - n))
    frame |> Option.iter (fun map ->
        emit (storeRootHomes map)
        emit (pushGcBitmapRootFrame map))
    if not saved.IsEmpty then emit (Instr(Mc.push saved))
    if fpSaveBytes > 0 then emit fpSaveS
    if reserve > 0 then emit (reserveOutgoing reserve)
    let pending = ResizeArray<CallArgMove>()
    args |> List.iteri (fun i arg ->
        if i < n then addArgMove pending abi.Args.[i] (callArgSource ctx arg)
        else emit (storeOutgoingAtom ctx Reg.R0 (shadow + i - n) arg))
    emitArgMoves ctx pending emit
    emit (CallAddr addr)
    emit (maybeCallSafepointMark ctx true frame)
    if abi.Ret <> Reg.R0 then emit (Instr(Mc.mov Reg.R0 abi.Ret))
    if reserve > 0 then emit (releaseOutgoing reserve)
    if fpSaveBytes > 0 then emit (restoreFRegsFromStack fpSaveBytes savedFRegs)
    if not saved.IsEmpty then emit (Instr(Mc.pop saved))
    frame |> Option.iter (fun map ->
        emit (popGcBitmapRootFrame map)
        emit (reloadRootHomes map))

// Restoring a live root from a raw push is redundant: its GC home contains
// the post-collection value. Keep saves for all other scratch registers.
let private withoutRootHomeSaves (map: GcStackMap) (regs: Reg list) =
    let mutable homes = 0
    for loc, _ in map.RootHomes do
        match loc with
        | InReg reg -> homes <- homes ||| (1 <<< int reg)
        | Stack _ | InFReg _ | RematConst _ | RematFrameAddr _ -> ()
    if homes = 0 then regs
    else List.filter (fun reg -> homes &&& (1 <<< int reg) = 0) regs

// A single outgoing reservation holds the arguments followed by the
// bitmap. R1 points to the bitmap header; R2 carries its bits. These
// shared leaves do not enter a new frame or touch any argument register.
let private syncRuntimeAlloc () =
    seqList [
        loadContextField Reg.R1 Context.AllocPtr
        raiseAllocPtrToR1 ()
        Context.syncAllocPtr ()
    ]

let private enterRuntime () =
    seqList [
        Instr(Mc.st64 Reg.R1 48 Reg.R2)
        Instr(Mc.st64Imm Reg.R1 40 1L)
        Instr(Mc.st64Imm Reg.R1 32 64L)
        Instr(Mc.st64Imm Reg.R1 24 -8L)
        Instr(Mc.st64 Reg.R1 16 framePtr)
        Instr(Mc.st64Imm Reg.R1 8 -1L)
        loadContextField Reg.R2 Context.GcRootSpillBase
        Instr(Mc.st64 Reg.R1 0 Reg.R2)
        storeContextField Context.GcRootSpillBase Reg.R1
        syncRuntimeAlloc ()
    ]

let private leaveRuntime () =
    seqList [
        loadContextField Reg.R2 Context.GcRootSpillBase
        Instr(Mc.ld64 Reg.R2 Reg.R2 0)
        storeContextField Context.GcRootSpillBase Reg.R2
        Context.reloadAllocPtr ()
        Ret
    ]

let private runtimeCallWith stackMapOpt callerSavedRegs words stores (fusedEnter: (SharedRoutine * (int -> byte[])) option) call =
    let saved = defaultArg callerSavedRegs callerSavedAllocatableRegs
    let saved =
        match stackMapOpt with
        | Some map -> withoutRootHomeSaves map saved
        | None -> saved
    let rootBytes = callRootFrameBytes stackMapOpt
    let reserve = outgoingWordsBytes (Js.Asm.Abi.pushSize saved.Length + rootBytes) words
    let bitmap =
        match stackMapOpt with
        | Some map when rootBytes <> 0 && RoutineScope.Intern.IsSome -> callerBitmap map
        | _ -> 0UL
    seqList [
        if bitmap = 0UL then yield syncRuntimeAlloc ()
        yield Instr(Mc.push saved)
        match stackMapOpt with
        | Some map -> yield storeRootHomes map
        | None -> ()
        match RoutineScope.Intern, stackMapOpt with
        | Some intern, Some _ when bitmap <> 0UL ->
            yield reserveOutgoing (reserve + rootBytes)
            match fusedEnter with
            | Some (routineKey, prepBytes) ->
                yield! stores
                yield Instr(Mc.lea Reg.R1 Reg.SP reserve)
                yield Instr(movImmBestU64 Reg.R2 bitmap)
                let offset = if Js.Asm.Target.isX64 () then 8 else 0
                yield CallRelative(intern routineKey (fun () ->
                    seqList [
                        yield enterRuntime ()
                        yield Instr(prepBytes offset)
                        yield Ret
                    ]))
            | None ->
                yield Instr(Mc.lea Reg.R1 Reg.SP reserve)
                yield Instr(movImmBestU64 Reg.R2 bitmap)
                yield CallRelative(intern EnterRuntime (fun () -> seqList [ yield enterRuntime (); yield Ret ]))
                yield! stores
            yield call
            // Inline LeaveRuntime: bitmap frame header sits at [SP + reserve].
            yield Instr(Mc.ld64 Reg.R2 Reg.SP reserve)
            yield storeContextField Context.GcRootSpillBase Reg.R2
            yield Context.reloadAllocPtr ()
            yield releaseOutgoing (reserve + rootBytes)
        | _ ->
            match stackMapOpt with
            | Some map -> yield pushGcBitmapRootFrame map
            | None -> ()
            yield reserveOutgoing reserve
            yield! stores
            yield call
            yield releaseOutgoing reserve
            match stackMapOpt with
            | Some map -> yield popGcBitmapRootFrame map
            | None -> ()
        yield Instr(Mc.pop saved)
        match stackMapOpt with
        | Some map -> yield reloadRootHomes map
        | None -> ()
        if bitmap = 0UL then yield Context.reloadAllocPtr ()
    ]

let private runtimeCall stackMapOpt callerSavedRegs words stores call =
    runtimeCallWith stackMapOpt callerSavedRegs words stores None call

let private genRegisteredBuiltinCall (ctx: AllocCtx) (builtins: BuiltinRegistry) (callerSavedRegs: Reg list option) (name: string) (args: Atom list) =
    let callTargetS =
        match builtins.TryGetAddress name with
        | Some addr -> CallAddr addr
        | None ->
            match CodegenThread.AotState with
            | Some aot ->
                let sym =
                    Map.tryFind name aot.Options.ExternalBuiltinSymbols
                    |> Option.defaultValue name
                CallExternalSym sym
            | None -> failwithf "Unknown builtin: %s" name
    let stores = args |> List.mapi (storeOutgoingAtom ctx Reg.R1)
    if BuiltinRegistry.maySafepoint builtins name then
        let map = consumeCallSafepointStackMap ctx ("builtin:" + name)
        runtimeCall (Some map) callerSavedRegs args.Length stores (seqList [callTargetS; maybeSafepointMark map])
    else
        runtimeCall None callerSavedRegs args.Length stores callTargetS

/// Inline push onto a small, young (or non-heap-old) array with spare capacity.
/// Leaves R2 = 1 and R0 = the new length (Smi) on success, R2 = 0 on failure.
let private genArrPushFastPathRaw (ctx: AllocCtx) (arr: Atom) (value: Atom) =
    asmBytes (fun a ->
        let fail = a.NewLabel()
        let write = a.NewLabel()
        let fin = a.NewLabel()
        a.Emit(loadAtomToBytes ctx arr Reg.R2)
        Value.branchUnlessHeapRef a Reg.R2 fail
        a.Emit(Obj.absFromRef Reg.R2 Reg.R2)
        Obj.followForwarding a Reg.R2 Reg.R1
        loadSmallArrayLength a Reg.R0
        a.Branch(CCmp(Machine.Eq, Machine.W64, Reg.R0, Imm(int64 smallArrayLengthSentinel)), fail)
        // The word at +4 is the reserved capacity as a Smi (not a companion reference).
        a.Emit(Mc.ld32 Reg.R1 Reg.R2 4)
        a.Emit(Mc.subImm Reg.R1 (int Value.smiTag))
        a.Branch(CTest(false, Machine.W64, Reg.R1, Imm Value.tagMask), fail)
        a.Emit(Mc.shrImm Reg.R1 Value.smiShift)
        a.Branch(CCmp(Machine.Ge, Machine.W64, Reg.R0, Rg Reg.R1), fail)
        a.Emit(loadAtomToBytes ctx value Reg.R1)
        // Non-reference values (Smi, null, undefined, bool) never need a write barrier.
        a.Branch(CZero Reg.R1, write)
        a.Branch(CTest(false, Machine.W64, Reg.R1, Imm Value.tagMask), write)
        // A reference into an old-space array needs the write barrier: leave it to the call.
        a.Branch(CCmpMem(LtU, Machine.W64, Reg.R2, Context.mem Context.OldGenBase), write)
        a.Branch(CCmpMem(LtU, Machine.W64, Reg.R2, Context.mem Context.OldGenEnd), fail)
        a.Bind write
        a.Emit(Mc.st32x Reg.R2 Reg.R0 4 (int Js.QuoteLang.TypedPtr.Offsets.ArrayData) Reg.R1)
        a.Emit(Mc.addImm Reg.R0 1)
        a.Emit(Mc.st16 Reg.R2 2 Reg.R0)
        a.Emit(Value.smiEncode Reg.R0 Reg.R0)
        a.Emit(movImmBest Reg.R2 1L)
        a.Jump(fin, false)
        a.Bind fail
        a.Emit(Mc.zero Reg.R2)
        a.Bind fin)

let private genArrPushFastPath (ctx: AllocCtx) (builtins: BuiltinRegistry) (callerSavedRegs: Reg list option) (arr: Atom) (value: Atom) =
    let p = freshGuardLabel "arr_push"
    let entry = p + "_entry"
    let fallback = p + "_fallback"
    let doneLabel = p + "_done"
    LabelBlock [
        (entry, seqList [
            Instr(genArrPushFastPathRaw ctx arr value)
            Br(Cond.CZero Reg.R2, fallback, doneLabel)
        ])
        (fallback, seqList [
            genRegisteredBuiltinCall ctx builtins callerSavedRegs "method_arr_push" [arr; value]
            Goto doneLabel
        ])
        (doneLabel, Nil)
    ]

/// Fast path for `js_get_by_val(obj, key)` on dense arrays (small and large)
/// and ASCII string indexing. Leaves R2 = 1 and R0 = result on hit, R2 = 0 on miss.
let private genJsGetByValFastPathRaw (ctx: AllocCtx) (obj: Atom) (key: Atom) =
    asmBytes (fun a ->
        let fail = a.NewLabel()
        let largeArr = a.NewLabel()
        let arrElemCheck = a.NewLabel()
        let notArray = a.NewLabel()
        let fin = a.NewLabel()
        a.Emit(loadAtomToBytes ctx key Reg.R1)
        a.Emit(Masm.alu And Machine.W64 Reg.R0 Reg.R1 (Imm Value.tagMask))
        a.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R0, Imm Value.smiTag), fail)
        a.Emit(Mc.sext32 Reg.R1 Reg.R1)
        a.Emit(Value.smiDecode Reg.R1 Reg.R1)
        a.Branch(CCmp(Machine.Lt, Machine.W64, Reg.R1, Imm 0L), fail)
        a.Emit(loadAtomToBytes ctx obj Reg.R2)
        a.Branch(CZero Reg.R2, fail)
        a.Branch(CTest(false, Machine.W64, Reg.R2, Imm Value.tagMask), fail)
        a.Emit(Obj.absFromRef Reg.R2 Reg.R2)
        Obj.followForwarding a Reg.R2 Reg.R0
        a.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R0, Imm 4L), notArray)
        a.Emit(Mc.ld32 Reg.R0 Reg.R2 0)
        a.Emit(Mc.shrImm Reg.R0 16)
        a.Emit(Mc.andImm Reg.R0 0xFFFF)
        a.Branch(CCmp(Machine.Eq, Machine.W64, Reg.R0, Imm(int64 smallArrayLengthSentinel)), largeArr)
        a.Branch(CCmp(GeU, Machine.W64, Reg.R1, Rg Reg.R0), fail)
        a.Emit(Mc.ld32x Reg.R0 Reg.R2 Reg.R1 4 (int Js.QuoteLang.TypedPtr.Offsets.ArrayData))
        a.Jump(arrElemCheck)
        a.Bind largeArr
        a.Emit(Mc.ld32 Reg.R0 Reg.R2 (int Js.QuoteLang.TypedPtr.Offsets.LargeArrayLength))
        a.Branch(CCmp(GeU, Machine.W64, Reg.R1, Rg Reg.R0), fail)
        a.Emit(Mc.ld32x Reg.R0 Reg.R2 Reg.R1 4 (int Js.QuoteLang.TypedPtr.Offsets.LargeArrayData))
        a.Bind arrElemCheck
        a.Branch(CCmp(Machine.Eq, Machine.W64, Reg.R0, Imm arrayHoleBits), fail)
        a.Emit(Ref.normalizeBytes Reg.R0 Reg.R2 Reg.R1)
        a.Emit(movImmBest Reg.R2 1L)
        a.Jump(fin)
        a.Bind notArray
        a.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R0, Imm 1L), fail)
        if (GcPolicy.current ()).StressCollect then
            a.Jump(fail)
        else
            a.Emit(Mc.ld32 Reg.R0 Reg.R2 0)
            a.Emit(Mc.shrImm Reg.R0 8)
            a.Branch(CCmp(GeU, Machine.W64, Reg.R1, Rg Reg.R0), fail)
            a.Emit(Masm.load Machine.W16 false Reg.R1 (Mem.idx Reg.R2 Reg.R1 2 (int Js.QuoteLang.TypedPtr.Offsets.StringData)))
            a.Branch(CCmp(Machine.Ge, Machine.W64, Reg.R1, Imm 128L), fail)
            a.Emit(Mc.lea Reg.R2 allocPtrReg 16)
            a.Branch(CCmpMem(GtU, Machine.W64, Reg.R2, Context.mem Context.AllocEnd), fail)
            a.Emit(Masm.alu Sub Machine.W64 Reg.R0 allocPtrReg (Rg heapBaseReg))
            a.Emit(Mc.movImmFixed Reg.R2 0x101UL)
            a.Emit(Mc.st32 allocPtrReg 0 Reg.R2)
            a.Emit(Mc.st32 allocPtrReg 4 Reg.R1)
            a.Emit(Mc.addImm allocPtrReg 8)
            a.Emit(movImmBest Reg.R2 1L)
            a.Jump(fin)
        a.Bind fail
        a.Emit(Mc.zero Reg.R2)
        a.Bind fin)

let private genJsGetByValFastPath (ctx: AllocCtx) (builtins: BuiltinRegistry) (callerSavedRegs: Reg list option) (obj: Atom) (key: Atom) =
    let p = freshGuardLabel "get_by_val"
    let entry = p + "_entry"
    let fallback = p + "_fallback"
    let doneLabel = p + "_done"
    LabelBlock [
        (entry, seqList [
            Instr(genJsGetByValFastPathRaw ctx obj key)
            Br(Cond.CZero Reg.R2, fallback, doneLabel)
        ])
        (fallback, seqList [
            genRegisteredBuiltinCall ctx builtins callerSavedRegs "js_get_by_val" [obj; key]
            Goto doneLabel
        ])
        (doneLabel, Nil)
    ]

/// Fast path for `js_set_by_val` / `obj_set_by_val_strict` on dense, in-bounds
/// arrays without companion maps/objects. Leaves R2 = 1, R0 = slotAddr, R1 = value on hit.
let private genJsSetByValFastPathRaw (ctx: AllocCtx) (obj: Atom) (key: Atom) (value: Atom) =
    asmBytes (fun a ->
        let fail = a.NewLabel()
        let largeArr = a.NewLabel()
        let writeSlot = a.NewLabel()
        let fin = a.NewLabel()
        a.Emit(loadAtomToBytes ctx key Reg.R1)
        a.Emit(Masm.alu And Machine.W64 Reg.R0 Reg.R1 (Imm Value.tagMask))
        a.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R0, Imm Value.smiTag), fail)
        a.Emit(Mc.sext32 Reg.R1 Reg.R1)
        a.Emit(Value.smiDecode Reg.R1 Reg.R1)
        a.Branch(CCmp(Machine.Lt, Machine.W64, Reg.R1, Imm 0L), fail)
        a.Emit(loadAtomToBytes ctx obj Reg.R2)
        a.Branch(CZero Reg.R2, fail)
        a.Branch(CTest(false, Machine.W64, Reg.R2, Imm Value.tagMask), fail)
        a.Emit(Obj.absFromRef Reg.R2 Reg.R2)
        Obj.followForwarding a Reg.R2 Reg.R0
        a.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R0, Imm 4L), fail)
        a.Emit(Mc.ld32 Reg.R0 Reg.R2 0)
        a.Emit(Mc.shrImm Reg.R0 16)
        a.Emit(Mc.andImm Reg.R0 0xFFFF)
        a.Branch(CCmp(Machine.Eq, Machine.W64, Reg.R0, Imm(int64 smallArrayLengthSentinel)), largeArr)
        a.Branch(CCmp(GeU, Machine.W64, Reg.R1, Rg Reg.R0), fail)
        a.Emit(Mc.ld32 Reg.R0 Reg.R2 4)
        a.Emit(Mc.andImm Reg.R0 (int Value.tagMask))
        a.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R0, Imm Value.smiTag), fail)
        a.Emit(Mc.shlImm Reg.R1 2)
        a.Emit(Mc.add Reg.R2 Reg.R1)
        a.Emit(Mc.addImm Reg.R2 (int Js.QuoteLang.TypedPtr.Offsets.ArrayData))
        a.Jump(writeSlot)
        a.Bind largeArr
        a.Emit(Mc.ld32 Reg.R0 Reg.R2 (int Js.QuoteLang.TypedPtr.Offsets.LargeArrayMapRef))
        a.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R0, Imm 0L), fail)
        a.Emit(Mc.ld32 Reg.R0 Reg.R2 (int Js.QuoteLang.TypedPtr.Offsets.LargeArrayLength))
        a.Branch(CCmp(GeU, Machine.W64, Reg.R1, Rg Reg.R0), fail)
        a.Emit(Mc.shlImm Reg.R1 2)
        a.Emit(Mc.add Reg.R2 Reg.R1)
        a.Emit(Mc.addImm Reg.R2 (int Js.QuoteLang.TypedPtr.Offsets.LargeArrayData))
        a.Bind writeSlot
        a.Emit(loadAtomToBytes ctx value Reg.R1)
        a.Emit(Mc.st32 Reg.R2 0 Reg.R1)
        a.Emit(Mc.mov Reg.R0 Reg.R2)
        a.Emit(movImmBest Reg.R2 1L)
        a.Jump(fin)
        a.Bind fail
        a.Emit(Mc.zero Reg.R2)
        a.Bind fin)

let private genJsSetByValFastPath (ctx: AllocCtx) (builtins: BuiltinRegistry) (callerSavedRegs: Reg list option) (name: string) (obj: Atom) (key: Atom) (value: Atom) =
    let p = freshGuardLabel "set_by_val"
    let entry = p + "_entry"
    let hit = p + "_hit"
    let fallback = p + "_fallback"
    let doneLabel = p + "_done"
    let valueNoRef =
        match value with
        | Lit _ -> true
        | Vreg v -> ctx.NonReferenceWords.ContainsKey v
    LabelBlock [
        (entry, seqList [
            Instr(genJsSetByValFastPathRaw ctx obj key value)
            Br(Cond.CZero Reg.R2, fallback, hit)
        ])
        (hit, seqList [
            if (GcPolicy.current ()).WriteBarrier <> NoBarrier && not valueNoRef then yield narrowStoreBarrierCall ()
            yield loadAtom ctx value
            yield Goto doneLabel
        ])
        (fallback, seqList [
            genRegisteredBuiltinCall ctx builtins callerSavedRegs name [obj; key; value]
            Goto doneLabel
        ])
        (doneLabel, Nil)
    ]

let private guardSmi ctx (asm: Masm.Asm) atom reg fail =
    if not (knownSmi ctx atom) then
        asm.Emit(Masm.alu And Machine.W64 Reg.R2 reg (Imm Value.tagMask))
        asm.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R2, Imm Value.smiTag), fail)

let private guardSmiPair ctx asm a b fail =
    guardSmi ctx asm a Reg.R0 fail
    if a <> b then guardSmi ctx asm b Reg.R1 fail

/// Fast path for JS bitwise binary builtins (`js_bitand`, `js_bitor`, `js_bitxor`,
/// `js_shl`, `js_shr`, `js_ushr`) on 29-bit signed SMIs. Leaves R2 = 1 and R0 = tagged
/// SMI result on hit, R2 = 0 on miss (non-SMI operand or shift overflow).
let private genJsBitwiseBinaryFastPathRaw (ctx: AllocCtx) (op: BitwiseOp) (a: Atom) (b: Atom) canMiss =
    asmBytes (fun asm ->
        let fail = asm.NewLabel()
        let fin = asm.NewLabel()
        guardSmi ctx asm a Reg.R0 fail
        let alu kind rhs = asm.Emit(Masm.alu kind Machine.W32 Reg.R0 Reg.R0 rhs)
        let shift = int64 Value.smiShift
        let tag = Imm Value.smiTag
        let rhs =
            match trySmiLit32 b with
            | Some w ->
                match op with
                | BitAnd | BitOr -> Imm (int64 w)
                | BitXor -> Imm (int64 w - Value.smiTag) // XOR only the payload.
                | _ -> Imm ((int64 w >>> Value.smiShift) &&& 31L)
            | None ->
                asm.Emit(loadAtomToBytes ctx b Reg.R1)
                if a <> b then guardSmi ctx asm b Reg.R1 fail
                match op with
                | BitShr | BitShl | BitUShr ->
                    asm.Emit(Masm.alu Sar Machine.W32 Reg.R1 Reg.R1 (Imm shift))
                | _ -> ()
                Rg Reg.R1
        match op, rhs with
        | BitAnd, _ -> alu And rhs
        | BitOr, Imm w when w = Value.smiTag -> asm.Emit(Mc.mov32 Reg.R0 Reg.R0)
        | BitOr, _ -> alu Or rhs
        | BitXor, Imm _ -> alu Xor rhs
        | BitXor, _ -> alu Xor rhs; alu Or tag
        | (BitShl | BitShr), Imm 0L -> asm.Emit(Mc.mov32 Reg.R0 Reg.R0)
        | BitShl, _ when not canMiss ->
            // The result fits, so keep the payload scaled.
            alu Sub tag
            alu Shl rhs
            alu Or tag
        | _ ->
            match op, rhs with
            | BitShr, Imm count ->
                // Decode and shift together; shifting past the sign bit repeats it.
                alu Sar (Imm (min 31L (shift + count)))
            | _ ->
                alu Sar (Imm shift)
                match op with
                | BitShr -> alu Sar rhs
                | BitShl ->
                    alu Shl rhs
                    asm.Emit(Masm.alu Add Machine.W32 Reg.R2 Reg.R0 (Imm (-smiLow)))
                    asm.Branch(CCmp(GeU, Machine.W32, Reg.R2, Imm (smiHigh - smiLow + 1L)), fail)
                | _ ->
                    if rhs <> Imm 0L then alu Shr rhs
                    if canMiss then asm.Branch(CCmp(GeU, Machine.W32, Reg.R0, Imm (-smiLow)), fail)
            alu Shl (Imm shift)
            alu Or tag
        if canMiss then
            asm.Emit(movImmBest Reg.R2 1L)
            asm.Jump(fin)
            asm.Bind fail
            asm.Emit(Mc.zero Reg.R2)
            asm.Bind fin)

let private genJsBitwiseBinaryFastPath (ctx: AllocCtx) (builtins: BuiltinRegistry) (callerSavedRegs: Reg list option) (name: string) (op: BitwiseOp) (a: Atom) (b: Atom) =
    let x, y = smiBounds ctx a, smiBounds ctx b
    let canMiss = x.IsNone || y.IsNone || (bitwiseBounds op x y).IsNone
    // Expose the load to spill forwarding before entering the guard block.
    // On miss the slow path still reads the original operand homes.
    let load = loadAtomTo ctx a Reg.R0
    let fast = Instr(genJsBitwiseBinaryFastPathRaw ctx op a b canMiss)
    if not canMiss then seqList [load; fast] else
    let p = freshGuardLabel name
    let entry = p + "_entry"
    let fallback = p + "_fallback"
    let doneLabel = p + "_done"
    Seq(load, LabelBlock [
        (entry, seqList [
            fast
            Br(Cond.CZero Reg.R2, fallback, doneLabel)
        ])
        (fallback, seqList [
            genRegisteredBuiltinCall ctx builtins callerSavedRegs name [a; b]
            Goto doneLabel
        ])
        (doneLabel, Nil)
    ])

/// Complement only payload bits. Numeric conversion leaves a Smi unchanged.
let private genUnarySmiFastPath ctx builtins callerSavedRegs name a =
    let result =
        if name = "js_bitnot" then
            Instr(Masm.alu Xor Machine.W32 Reg.R0 Reg.R0 (Imm (~~~Value.tagMask)))
        else Instr(Mc.mov32 Reg.R0 Reg.R0)
    let load = loadAtomTo ctx a Reg.R0
    if knownSmi ctx a then seqList [load; result] else
    let p = freshGuardLabel name
    let hit, fallback, doneLabel = p + "_hit", p + "_fallback", p + "_done"
    LabelBlock [
        p + "_entry", seqList [
            load
            Instr(Masm.alu And Machine.W64 Reg.R2 Reg.R0 (Imm Value.tagMask))
            Br(CCmp(Machine.Ne, Machine.W64, Reg.R2, Imm Value.smiTag), fallback, hit)
        ]
        hit, seqList [result; Goto doneLabel]
        fallback, seqList [genRegisteredBuiltinCall ctx builtins callerSavedRegs name [a]; Goto doneLabel]
        doneLabel, Nil
    ]

/// Prepare ordinary functions directly, falling back to runtime dispatch for other callees.
let private genJsDirectCall (ctx: AllocCtx) (builtins: BuiltinRegistry) (callerSavedRegs: Reg list option) (name: string) (args: Atom list) =
    let callTargetS =
        match builtins.TryGetAddress name with
        | Some addr -> CallAddr addr
        | None -> failwithf "Unknown builtin: %s" name
    let jsArgCount = args.Length - 2
    // Reserve the closure slot up front. Only non-closure and fallback calls
    // need to slide the arguments down; ordinary JS calls leave them in place.
    let storeArgs =
        args |> List.mapi (fun i arg -> storeOutgoingAtom ctx Reg.R1 (if i < 2 then i else i + 1) arg)
    let useRootChain = BuiltinRegistry.maySafepoint builtins name
    let stackMapOpt =
        if useRootChain then Some (consumeCallSafepointStackMap ctx ("builtin:" + name))
        else None
    let prepare offset =
        asmBytes (fun a ->
            let slow = a.NewLabel()
            let fwdLoop = a.NewLabel()
            let fwdDone = a.NewLabel()
            let legacy = a.NewLabel()
            let decoded = a.NewLabel()
            let compact = a.NewLabel()
            let fin = a.NewLabel()
            a.Emit(Mc.ld64 Reg.R10 Reg.SP offset)
            a.Emit(Context.loadFieldBytes Reg.R7 Context.OldGenEnd)
            a.Bind fwdLoop
            a.Branch(CZero Reg.R10, slow)
            a.Branch(CTest(false, Machine.W64, Reg.R10, Imm Value.tagMask), slow)
            a.Emit(Masm.lea Reg.R6 (Mem.idx heapBaseReg Reg.R10 1 0))
            a.Branch(CCmp(LtU, Machine.W64, Reg.R6, Rg heapBaseReg), slow)
            a.Emit(Mc.lea Reg.R0 Reg.R6 8)
            a.Branch(CCmp(GtU, Machine.W64, Reg.R0, Rg Reg.R7), slow)
            a.Emit(Mc.ld8 Reg.R0 Reg.R6 0)
            a.Branch(CCmp(Machine.Eq, Machine.W64, Reg.R0, Imm 3L), fwdDone)
            a.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R0, Imm 7L), slow)
            a.Emit(Mc.ld32 Reg.R10 Reg.R6 4)
            a.Jump(fwdLoop)
            a.Bind fwdDone
            a.Emit(Mc.ld32 Reg.R8 Reg.R6 4)
            a.Emit(Masm.alu And Machine.W64 Reg.R0 Reg.R8 (Imm 7L))
            a.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R0, Imm 1L), slow)
            // As in BaselineV4.emitDirectCallTarget, prefer a dedicated negative
            // Smi over legacy metadata. Only a negative odd Smi omits the env.
            a.Emit(Mc.ld8 Reg.R0 Reg.R6 1)
            a.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R0, Imm(int64 heapMagicCallMeta)), legacy)
            a.Emit(Mc.ld16 Reg.R0 Reg.R6 2)
            a.Branch(CCmp(LtU, Machine.W64, Reg.R0, Imm 4L), legacy)
            a.Emit(Mc.ld32 Reg.R9 Reg.R6 16)
            a.Emit(Masm.alu And Machine.W32 Reg.R0 Reg.R9 (Imm(int64 0x80000007)))
            a.Branch(CCmp(Machine.Eq, Machine.W32, Reg.R0, Imm(int64 0x80000001)), decoded)
            a.Bind legacy
            a.Emit(Mc.ld32 Reg.R9 Reg.R6 8)
            a.Bind decoded
            a.Emit(Masm.alu And Machine.W32 Reg.R9 Reg.R9 (Imm(int64 0x8000000F)))
            a.Emit(Mc.setCond (CCmp(Machine.Ne, Machine.W32, Reg.R9, Imm(int64 0x80000009))) Reg.R9)
            // Tagged index = table byte offset + 1. A tier change can replace the target.
            a.Emit(Mc.movImmFixed Reg.R6 (uint64 funcTableBaseAddr))
            a.Emit(Masm.load Machine.W64 false Reg.R6 (Mem.idx Reg.R6 Reg.R8 1 -1))
            a.Branch(CCmp(LeU, Machine.W64, Reg.R6, Imm 4096L), slow)
            a.Emit(Mc.ld64 Reg.R0 Reg.SP (offset + 8))
            a.Emit(Mc.st64 Reg.SP offset Reg.R0)
            a.Emit(Mc.lea Reg.R0 Reg.R9 jsArgCount)
            a.Emit(Mc.st64 Reg.SP (offset + 8) Reg.R0)
            a.Emit(movImmBest Reg.R2 1L)
            a.Branch(CZero Reg.R9, compact)
            a.Emit(Mc.st64 Reg.SP (offset + 16) Reg.R10)
            a.Jump(fin)
            a.Bind slow
            a.Emit(Mc.zero Reg.R2)
            a.Bind compact
            for i = 0 to jsArgCount - 1 do
                a.Emit(Mc.ld64 Reg.R0 Reg.SP (offset + 24 + 8 * i))
                a.Emit(Mc.st64 Reg.SP (offset + 16 + 8 * i) Reg.R0)
            a.Bind fin)
    let prep =
        match RoutineScope.Intern with
        | None -> Instr(prepare 0)
        | Some intern ->
            let offset = if Js.Asm.Target.isX64 () then 8 else 0
            CallRelative(intern (PrepareCall(funcTableBaseAddr,jsArgCount)) (fun () -> seqList [Instr(prepare offset); Ret]))
    let p = freshGuardLabel "direct_call"
    let fastCall = p + "_fast"
    let fallback = p + "_fallback"
    let callDone = p + "_done"
    let dispatchCall includePrep =
        seqList [
            if includePrep then yield prep
            yield LabelBlock [
                (p + "_dispatch", Br(Cond.CZero Reg.R2, fallback, fastCall))
                (fastCall, seqList [
                    yield Instr(Mc.callReg Reg.R6)
                    match stackMapOpt with
                    | Some stackMap -> yield maybeSafepointMark stackMap
                    | None -> ()
                    yield Instr(Mc.mov32 Reg.R0 Reg.R0)
                    yield Goto callDone
                ])
                (fallback, seqList [
                    yield callTargetS
                    match stackMapOpt with
                    | Some stackMap -> yield maybeSafepointMark stackMap
                    | None -> ()
                    yield Goto callDone
                ])
                (callDone, Nil)
            ]
        ]
    let useFused =
        match RoutineScope.Intern, stackMapOpt with
        | Some _, Some map when callRootFrameBytes (Some map) <> 0 && callerBitmap map <> 0UL -> true
        | _ -> false
    if useFused then
        runtimeCallWith stackMapOpt callerSavedRegs (args.Length + 1) storeArgs (Some (EnterAndPrepareCall(funcTableBaseAddr, jsArgCount), prepare)) (dispatchCall false)
    else
        runtimeCall stackMapOpt callerSavedRegs (args.Length + 1) storeArgs (dispatchCall true)

// Shared instruction selection for structured assembly and direct CFG emission.
// W32 must execute even an add of zero to clear the upper half of RAX.
/// R0 := R0 / R1 (or R0 % R1 when `rem`), with zero for a zero divisor and the
/// wrapped result for MIN / -1 (where x64 would trap). Clobbers R2.
let private checkedDivRem (signed: bool) (w: Machine.Width) (rem: bool) : byte[] =
    asmBytes (fun a ->
        let zero = a.NewLabel()
        let fin = a.NewLabel()
        a.Branch(CCmp(Machine.Eq, w, Reg.R1, Imm 0L), zero)
        if signed then
            let ok = a.NewLabel()
            a.Branch(CCmp(Machine.Ne, w, Reg.R1, Imm -1L), ok)
            if rem then a.Emit(Mc.zero Reg.R0) else a.Emit(Masm.unary Neg w Reg.R0 Reg.R0)
            a.Jump(fin)
            a.Bind ok
        a.Emit(Masm.divRem signed w (if rem then ValueNone else ValueSome Reg.R0) (if rem then ValueSome Reg.R0 else ValueNone) Reg.R0 Reg.R1)
        a.Jump(fin)
        a.Bind zero
        a.Emit(Mc.zero Reg.R0)
        a.Bind fin)

let private aluIntoHomeEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_CODEGEN_ALU_INTO_HOME") with
    | "0" | "false" | "FALSE" -> false
    | _ -> true

/// dst := a op b for a plain integer ALU primop, as one 3-operand Masm op.
/// No two-address staging: an operand already in a register is used in place,
/// and a literal or spilled lhs is loaded straight into dst (x64's Masm adds
/// the `mov dst, a` itself when it needs one). Scratch: R1 for a non-immediate
/// rhs that is not in a register (always for a shift/rotate count, which x64
/// wants in CL), R0 for the lhs only when dst holds the rhs. None for any
/// other primop.
let private tryAluPlan (ctx: AllocCtx) (dst: Reg) (primop: Primop) (args: Atom list) =
    let spec =
        if dst <> Reg.R0 && not (aluIntoHomeEnabled ()) then None else
        match primop with
        | LowOp(IAdd w) -> Some(Add, w, true, false)
        | LowOp(ISub w) -> Some(Sub, w, false, false)
        | LowOp(IMul w) -> Some(Mul, w, true, false)
        | LowOp(IAnd w) -> Some(And, w, true, false)
        | LowOp(IOr w) -> Some(Or, w, true, false)
        | LowOp(IXor w) -> Some(Xor, w, true, false)
        | LowOp(IShl w) -> Some(Shl, w, false, true)
        | LowOp(IShr w) -> Some(Sar, w, false, true)
        | LowOp(IShrU w) -> Some(Shr, w, false, true)
        | LowIntrinsic(IRotl w) -> Some(Rol, w, false, true)
        | LowIntrinsic(IRotr w) -> Some(Ror, w, false, true)
        | _ -> None
    match spec, args with
    | Some(op, w, commut, shift), [a; b] ->
        let mw = if w = W32 then Machine.W32 else Machine.W64
        let inReg atom =
            match atom with
            | Vreg vr ->
                match ctx.VRegLoc.TryGetValue vr with
                | true, InReg r -> Some r
                | _ -> None
            | Lit _ -> None
        let immOf atom =
            match atom with
            | Lit n when shift -> Some(int64 (shiftCountImm n))
            | Lit n when w = W32 -> Some(int64 (int32 (n &&& 0xFFFFFFFFL)))
            | Lit n -> tryImm32 n |> Option.map int64
            | Vreg _ -> None
        // A register rhs is used in place; never R0 (the lhs may be loaded
        // there), and for shifts only the count register.
        let rhsReg atom =
            match inReg atom with
            | Some r when r <> Reg.R0 && (not shift || r = Reg.R1) -> Some r
            | _ -> None
        // Commutative: an immediate goes right; so does a register operand when
        // the other one must be loaded anyway (load it into dst, not R1).
        let a, b =
            if commut
               && Option.isNone (immOf b)
               && (Option.isSome (immOf a) || (Option.isNone (rhsReg b) && Option.isSome (rhsReg a))) then
                b, a
            else a, b
        let rhs, rhsLoad =
            match immOf b with
            | Some i -> Imm i, ValueNone
            | None ->
                match rhsReg b with
                | Some r -> Rg r, ValueNone
                | None -> Rg Reg.R1, ValueSome b
        let lhs, lhsLoad =
            match inReg a with
            | Some r when not (r = Reg.R1 && rhsLoad.IsSome) -> r, ValueNone
            | _ ->
                let into = if rhs = Rg dst then Reg.R0 else dst
                into, ValueSome a
        // Label parameters, kind-changing copies and unoptimized IR can
        // still carry identities. A W32 write must clear the high half,
        // even when allocation gave the input and result the same register.
        match op, rhs with
        | Mul, Imm 1L
        | And, Imm -1L
        | (Add | Sub | Or | Xor | Shl | Sar | Shr | Rol | Ror), Imm 0L ->
            let finish = if mw = Machine.W64 && dst = lhs then ValueNone else ValueSome(Masm.mov mw dst lhs)
            ValueSome(struct (lhs, lhsLoad, ValueNone, finish))
        | _ -> ValueSome(struct (lhs, lhsLoad, rhsLoad, ValueSome(Masm.alu op mw dst lhs rhs)))
    | _ -> ValueNone

let private tryAluInto ctx dst primop args =
    match tryAluPlan ctx dst primop args with
    | ValueNone -> None
    | ValueSome(struct (lhs, lhsLoad, rhsLoad, finish)) ->
        Some(seqList [
            match lhsLoad with ValueSome a -> yield loadAtomTo ctx a lhs | _ -> ()
            match rhsLoad with ValueSome b -> yield loadAtomTo ctx b Reg.R1 | _ -> ()
            match finish with ValueSome bytes -> yield Instr bytes | _ -> ()
        ])

// A fused branch already handled the Smi pair. Its remaining string and
// floating-point tests are independent of the operand locations.
let private compareFallback ctx a b cc skipBothSmi build =
    match RoutineScope.Intern with
    | Some intern when skipBothSmi ->
        let addr = intern (Compare cc) (fun () -> seqList [Instr(build true); Ret])
        seqList [
            loadAtomTo ctx a Reg.R0
            loadAtomTo ctx b Reg.R1
            CallRelative addr
        ]
    | _ -> Instr(build false)

/// Shared relational operator emitter (`<`, `<=`, `>`, `>=`) with Smi literal
/// specialization, string lexicographic compare, float fast paths, and slow-path
/// fallback. When `skipBothSmi` is true, assumes caller already rejected both-Smi.
let private genJsRelationalCore
    (ctx: AllocCtx)
    (builtins: BuiltinRegistry)
    (a: Atom)
    (b: Atom)
    (smiCC: Machine.Cmp)
    (skipBothSmi: bool)
    : S =
    let struct (strCC, strLenCC, floatCC, slowName, swapped) =
        match smiCC with
        | Machine.Lt -> struct (LtU, LtU, FLt, "jsLessThan", false)
        | Machine.Le -> struct (LtU, LeU, FLe, "jsLessOrEqual", false)
        | Machine.Gt -> struct (GtU, GtU, FGt, "jsLessThan", true)
        | Machine.Ge -> struct (GtU, GeU, FGe, "jsLessOrEqual", true)
        | _ -> invalidArg "smiCC" "Expected a relational comparison"
    let aLit = trySmiLit32 a
    let bLit = trySmiLit32 b
    match (if skipBothSmi then None, None else aLit, bLit) with
    | Some wa, Some wb ->
        Instr(movImmBest Reg.R0 (if evalSmiCmp smiCC wa wb then Tag.True else Tag.False))
    | _ when knownSmi ctx a && knownSmi ctx b -> smiComparisonValue ctx a b smiCC
    | _ ->
        let slowAddr = BuiltinRegistry.getAddress builtins slowName
        let fastBytes loaded =
            asmBytes (fun asm ->
                let notBothSmi = asm.NewLabel()
                let aIsSmi = asm.NewLabel()
                let aIsHeap = asm.NewLabel()
                let aIsNum = asm.NewLabel()
                let bSmiForANum = asm.NewLabel()
                let floatASmi = asm.NewLabel()
                let floatAHeapBSmi = asm.NewLabel()
                let floatBothHeap = asm.NewLabel()
                let floatOp = asm.NewLabel()
                let aIsStr = asm.NewLabel()
                let strCmp = asm.NewLabel()
                let strLoopTest = asm.NewLabel()
                let strLoopBody = asm.NewLabel()
                let strDiff = asm.NewLabel()
                let strLenCmp = asm.NewLabel()
                let slow = asm.NewLabel()
                let fin = asm.NewLabel()
                if skipBothSmi then
                    if not loaded then
                        asm.Emit(loadAtomToBytes ctx a Reg.R0)
                        asm.Emit(loadAtomToBytes ctx b Reg.R1)
                else
                    match aLit, bLit with
                    | None, Some wb ->
                        let loadB = asm.NewLabel()
                        asm.Emit(loadAtomToBytes ctx a Reg.R0)
                        asm.Emit(Masm.alu And Machine.W64 Reg.R2 Reg.R0 (Imm Value.tagMask))
                        asm.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R2, Imm Value.smiTag), loadB)
                        asm.Emit(Mc.setCond (CCmp(smiCC, Machine.W32, Reg.R0, Imm(int64 wb))) Reg.R0)
                        asm.Emit(Mc.addImm Reg.R0 4)
                        asm.Emit(movImmBest Reg.R2 1L)
                        asm.Jump(fin)
                        asm.Bind loadB
                        asm.Emit(loadAtomToBytes ctx b Reg.R1)
                    | Some wa, None ->
                        let loadA = asm.NewLabel()
                        asm.Emit(loadAtomToBytes ctx b Reg.R1)
                        asm.Emit(Masm.alu And Machine.W64 Reg.R2 Reg.R1 (Imm Value.tagMask))
                        asm.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R2, Imm Value.smiTag), loadA)
                        asm.Emit(Mc.setCond (CCmp(Machine.Cmp.swap smiCC, Machine.W32, Reg.R1, Imm(int64 wa))) Reg.R0)
                        asm.Emit(Mc.addImm Reg.R0 4)
                        asm.Emit(movImmBest Reg.R2 1L)
                        asm.Jump(fin)
                        asm.Bind loadA
                        asm.Emit(loadAtomToBytes ctx a Reg.R0)
                    | _ ->
                        asm.Emit(loadAtomToBytes ctx a Reg.R0)
                        asm.Emit(loadAtomToBytes ctx b Reg.R1)
                        guardSmiPair ctx asm a b notBothSmi
                        asm.Emit(Mc.setCond (CCmp(smiCC, Machine.W32, Reg.R0, Rg Reg.R1)) Reg.R0)
                        asm.Emit(Mc.addImm Reg.R0 4)
                        asm.Emit(movImmBest Reg.R2 1L)
                        asm.Jump(fin)
                // Not both SMI: classify A and B without pushing originals (slow reloads from ctx)
                asm.Bind notBothSmi
                asm.Emit(Masm.alu And Machine.W64 Reg.R2 Reg.R0 (Imm Value.tagMask))
                asm.Branch(CZero Reg.R2, aIsHeap)
                asm.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R2, Imm Value.smiTag), slow)
                // A is SMI: check if B is HeapNumber
                asm.Bind aIsSmi
                asm.Emit(Masm.alu And Machine.W64 Reg.R2 Reg.R1 (Imm Value.tagMask))
                asm.Branch(CNotZero Reg.R2, slow)
                asm.Emit(Mc.ld8x Reg.R2 heapBaseReg Reg.R1 1 0)
                asm.Branch(CZero Reg.R2, floatASmi)
                asm.Jump(slow)
                // A is heap: 0=Number, 1=String, other=slow
                asm.Bind aIsHeap
                asm.Emit(Mc.ld8x Reg.R2 heapBaseReg Reg.R0 1 0)
                asm.Branch(CZero Reg.R2, aIsNum)
                asm.Branch(CCmp(Machine.Eq, Machine.W64, Reg.R2, Imm 1L), aIsStr)
                asm.Jump(slow)
                // A is HeapNumber
                asm.Bind aIsNum
                asm.Emit(Masm.alu And Machine.W64 Reg.R2 Reg.R1 (Imm Value.tagMask))
                asm.Branch(CNotZero Reg.R2, bSmiForANum)
                asm.Emit(Mc.ld8x Reg.R2 heapBaseReg Reg.R1 1 0)
                asm.Branch(CZero Reg.R2, floatBothHeap)
                asm.Jump(slow)
                asm.Bind bSmiForANum
                asm.Branch(CCmp(Machine.Eq, Machine.W64, Reg.R2, Imm Value.smiTag), floatAHeapBSmi)
                asm.Jump(slow)
                // A is String: check B is also String
                asm.Bind aIsStr
                asm.Emit(Masm.alu And Machine.W64 Reg.R2 Reg.R1 (Imm Value.tagMask))
                asm.Branch(CNotZero Reg.R2, slow)
                asm.Emit(Mc.ld8x Reg.R2 heapBaseReg Reg.R1 1 0)
                asm.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R2, Imm 1L), slow)
                asm.Bind strCmp
                asm.Emit(Mc.push [Reg.R8; Reg.R9; Reg.R10; Reg.R11])
                asm.Emit(Mc.add Reg.R0 heapBaseReg)
                asm.Emit(Mc.add Reg.R1 heapBaseReg)
                asm.Emit(Mc.ld32 Reg.R8 Reg.R0 0)
                asm.Emit(Mc.shrImm Reg.R8 8)
                asm.Emit(Mc.ld32 Reg.R9 Reg.R1 0)
                asm.Emit(Mc.shrImm Reg.R9 8)
                asm.Emit(Mc.mov Reg.R2 Reg.R8)
                let useLenA = asm.NewLabel()
                asm.Branch(CCmp(GeU, Machine.W64, Reg.R9, Rg Reg.R2), useLenA)
                asm.Emit(Mc.mov Reg.R2 Reg.R9)
                asm.Bind useLenA
                asm.Emit(Mc.addImm Reg.R0 4)
                asm.Emit(Mc.addImm Reg.R1 4)
                asm.Bind strLoopTest
                asm.Branch(CZero Reg.R2, strLenCmp)
                asm.Bind strLoopBody
                asm.Emit(Mc.ld16 Reg.R10 Reg.R0 0)
                asm.Emit(Mc.ld16 Reg.R11 Reg.R1 0)
                asm.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R10, Rg Reg.R11), strDiff)
                asm.Emit(Mc.addImm Reg.R0 2)
                asm.Emit(Mc.addImm Reg.R1 2)
                asm.Emit(Mc.subImm Reg.R2 1)
                asm.Jump(strLoopTest)
                asm.Bind strDiff
                asm.Emit(Mc.setCond (CCmp(strCC, Machine.W64, Reg.R10, Rg Reg.R11)) Reg.R0)
                asm.Emit(Mc.addImm Reg.R0 4)
                asm.Emit(Mc.pop [Reg.R8; Reg.R9; Reg.R10; Reg.R11])
                asm.Emit(movImmBest Reg.R2 1L)
                asm.Jump(fin)
                asm.Bind strLenCmp
                asm.Emit(Mc.setCond (CCmp(strLenCC, Machine.W64, Reg.R8, Rg Reg.R9)) Reg.R0)
                asm.Emit(Mc.addImm Reg.R0 4)
                asm.Emit(Mc.pop [Reg.R8; Reg.R9; Reg.R10; Reg.R11])
                asm.Emit(movImmBest Reg.R2 1L)
                asm.Jump(fin)
                // Float fast paths
                asm.Bind floatASmi
                asm.Emit(Mc.sext32 Reg.R0 Reg.R0)
                asm.Emit(Mc.sarImm Reg.R0 Value.smiShift)
                asm.Emit(Masm.intToFloat true Machine.W64 Machine.Double FReg.F0 Reg.R0)
                asm.Emit(Mc.add Reg.R1 heapBaseReg)
                asm.Emit(Masm.fLoad Machine.Double FReg.F1 (Mem.at Reg.R1 4))
                asm.Jump(floatOp)
                asm.Bind floatAHeapBSmi
                asm.Emit(Mc.add Reg.R0 heapBaseReg)
                asm.Emit(Masm.fLoad Machine.Double FReg.F0 (Mem.at Reg.R0 4))
                asm.Emit(Mc.sext32 Reg.R1 Reg.R1)
                asm.Emit(Mc.sarImm Reg.R1 Value.smiShift)
                asm.Emit(Masm.intToFloat true Machine.W64 Machine.Double FReg.F1 Reg.R1)
                asm.Jump(floatOp)
                asm.Bind floatBothHeap
                asm.Emit(Mc.add Reg.R0 heapBaseReg)
                asm.Emit(Masm.fLoad Machine.Double FReg.F0 (Mem.at Reg.R0 4))
                asm.Emit(Mc.add Reg.R1 heapBaseReg)
                asm.Emit(Masm.fLoad Machine.Double FReg.F1 (Mem.at Reg.R1 4))
                asm.Bind floatOp
                asm.Emit(Mc.setCond (CFloat(floatCC, Machine.Double, FReg.F0, FReg.F1)) Reg.R0)
                asm.Emit(Mc.addImm Reg.R0 4)
                asm.Emit(movImmBest Reg.R2 1L)
                asm.Jump(fin)
                asm.Bind slow
                asm.Emit(Mc.zero Reg.R2)
                asm.Bind fin)
        let p = freshGuardLabel "jscmp_rel"
        let fastLabel = p + "_fast"
        let slowLabel = p + "_slow"
        let doneLabel = p + "_done"
        LabelBlock [
            (fastLabel, seqList [
                compareFallback ctx a b smiCC skipBothSmi fastBytes
                Br(Cond.CZero Reg.R2, slowLabel, doneLabel)
            ])
            (slowLabel, seqList [
                loadAtomTo ctx (if swapped then b else a) Reg.R0
                loadAtomTo ctx (if swapped then a else b) Reg.R1
                binaryMiss slowAddr
                Goto doneLabel
            ])
            (doneLabel, Nil)
        ]

/// Shared strict equality/inequality emitter (`===`, `!==`) with Smi literal
/// specialization, inline string compare, and `strictEqual` slow-path fallback.
let private genJsStrictEqCore
    (ctx: AllocCtx)
    (builtins: BuiltinRegistry)
    (isNe: bool)
    (a: Atom)
    (b: Atom)
    (skipBothSmi: bool)
    : S =
    let aLit = if skipBothSmi then None else trySmiLit32 a
    let bLit = if skipBothSmi then None else trySmiLit32 b
    let smiCC = if isNe then Machine.Ne else Machine.Eq
    match aLit, bLit with
    | Some wa, Some wb ->
        Instr(movImmBest Reg.R0 (if evalSmiCmp smiCC wa wb then Tag.True else Tag.False))
    | _ when knownSmi ctx a && knownSmi ctx b -> smiComparisonValue ctx a b smiCC
    | _ ->
        let slowAddr = BuiltinRegistry.getAddress builtins "strictEqual"
        let yes, no = if isNe then 4u, 5u else 5u, 4u
        let fastBytes loaded =
            asmBytes (fun asm ->
                let notSmiLit = asm.NewLabel()
                let differ = asm.NewLabel()
                let bothHeap = asm.NewLabel()
                let smiCheck = asm.NewLabel()
                let checkStr = asm.NewLabel()
                let strChars = asm.NewLabel()
                let strLoop = asm.NewLabel()
                let strTail = asm.NewLabel()
                let strEq = asm.NewLabel()
                let strNe = asm.NewLabel()
                let popSlow = asm.NewLabel()
                let popFalse = asm.NewLabel()
                let popTrue = asm.NewLabel()
                let goSlow = asm.NewLabel()
                let retFalse = asm.NewLabel()
                let retTrue = asm.NewLabel()
                let fin = asm.NewLabel()
                match aLit, bLit with
                | None, Some wb ->
                    asm.Emit(loadAtomToBytes ctx a Reg.R0)
                    asm.Emit(Masm.alu And Machine.W64 Reg.R2 Reg.R0 (Imm Value.tagMask))
                    asm.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R2, Imm Value.smiTag), notSmiLit)
                    asm.Emit(Mc.setCond (CCmp(smiCC, Machine.W32, Reg.R0, Imm(int64 wb))) Reg.R0)
                    asm.Emit(Mc.addImm Reg.R0 4)
                    asm.Emit(movImmBest Reg.R2 1L)
                    asm.Jump(fin)
                    asm.Bind notSmiLit
                    asm.Emit(loadAtomToBytes ctx b Reg.R1)
                    asm.Emit(Mc.mov32 Reg.R0 Reg.R0)
                    asm.Emit(Mc.mov32 Reg.R1 Reg.R1)
                | Some wa, None ->
                    asm.Emit(loadAtomToBytes ctx b Reg.R1)
                    asm.Emit(Masm.alu And Machine.W64 Reg.R2 Reg.R1 (Imm Value.tagMask))
                    asm.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R2, Imm Value.smiTag), notSmiLit)
                    asm.Emit(Mc.setCond (CCmp(smiCC, Machine.W32, Reg.R1, Imm(int64 wa))) Reg.R0)
                    asm.Emit(Mc.addImm Reg.R0 4)
                    asm.Emit(movImmBest Reg.R2 1L)
                    asm.Jump(fin)
                    asm.Bind notSmiLit
                    asm.Emit(loadAtomToBytes ctx a Reg.R0)
                    asm.Emit(Mc.mov32 Reg.R0 Reg.R0)
                    asm.Emit(Mc.mov32 Reg.R1 Reg.R1)
                | _ ->
                    if not loaded then
                        asm.Emit(loadAtomToBytes ctx a Reg.R0)
                        asm.Emit(loadAtomToBytes ctx b Reg.R1)
                    // Truncate to 32-bit so negative Smi literals (sign-extended) match
                    // computed values (zero-extended after truncate32 in arithmetic paths).
                    asm.Emit(Mc.mov32 Reg.R0 Reg.R0)
                    asm.Emit(Mc.mov32 Reg.R1 Reg.R1)
                // Same 32-bit word: equal unless heap number (NaN !== NaN).
                asm.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R0, Rg Reg.R1), differ)
                asm.Emit(Masm.alu And Machine.W64 Reg.R2 Reg.R0 (Imm Value.tagMask))
                asm.Branch(CNotZero Reg.R2, retTrue)
                asm.Branch(CZero Reg.R0, retTrue)
                asm.Emit(Mc.ld8x Reg.R2 heapBaseReg Reg.R0 1 0)
                asm.Branch(CNotZero Reg.R2, retTrue)
                asm.Jump(goSlow)
                // Different 32-bit words.
                asm.Bind differ
                asm.Emit(Masm.alu Or Machine.W64 Reg.R2 Reg.R0 (Rg Reg.R1))
                asm.Emit(Mc.andImm Reg.R2 6)
                asm.Branch(CNotZero Reg.R2, retFalse)
                asm.Emit(Masm.alu And Machine.W64 Reg.R2 Reg.R0 (Rg Reg.R1))
                asm.Emit(Mc.andImm Reg.R2 1)
                asm.Branch(CNotZero Reg.R2, retFalse)
                // If either operand is 0 (impossible for valid JS heap refs), fall back.
                asm.Branch(CZero Reg.R0, goSlow)
                asm.Branch(CZero Reg.R1, goSlow)
                // Test if (R0 | R1) & 1 == 0 -> both heap pointers.
                asm.Emit(Masm.alu Or Machine.W64 Reg.R2 Reg.R0 (Rg Reg.R1))
                asm.Branch(CTest(true, Machine.W64, Reg.R2, Imm 1L), bothHeap)
                // Exactly one is Smi, the other is a heap pointer: load heap tag byte.
                asm.Branch(CTest(false, Machine.W64, Reg.R0, Imm 1L), smiCheck)
                asm.Emit(Mc.ld8x Reg.R2 heapBaseReg Reg.R0 1 0)
                asm.Branch(CZero Reg.R2, goSlow)
                asm.Branch(CCmp(Machine.Eq, Machine.W64, Reg.R2, Imm 7L), goSlow)
                asm.Jump(retFalse)
                asm.Bind smiCheck
                asm.Emit(Mc.ld8x Reg.R2 heapBaseReg Reg.R1 1 0)
                asm.Branch(CZero Reg.R2, goSlow)
                asm.Branch(CCmp(Machine.Eq, Machine.W64, Reg.R2, Imm 7L), goSlow)
                asm.Jump(retFalse)
                // Both are non-zero heap pointers: compare header tags and string prefix.
                asm.Bind bothHeap
                asm.Emit(Mc.push [Reg.R0; Reg.R1])
                asm.Emit(Mc.ld32x Reg.R0 heapBaseReg Reg.R0 1 0)
                asm.Emit(Mc.ld32x Reg.R1 heapBaseReg Reg.R1 1 0)
                asm.Emit(Masm.alu And Machine.W64 Reg.R2 Reg.R0 (Imm 0xFFL))
                asm.Branch(CCmp(Machine.Eq, Machine.W64, Reg.R2, Imm 7L), popSlow)
                asm.Emit(Masm.alu And Machine.W64 Reg.R2 Reg.R1 (Imm 0xFFL))
                asm.Branch(CCmp(Machine.Eq, Machine.W64, Reg.R2, Imm 7L), popSlow)
                // Different heap tag bytes cannot be ===.
                asm.Emit(Masm.alu Xor Machine.W64 Reg.R2 Reg.R0 (Rg Reg.R1))
                asm.Branch(CTest(false, Machine.W64, Reg.R2, Imm 0xFFL), popFalse)
                // Same tag byte: Object(2), Function(3), Array(4), Symbol(5), RegExp(6) are identity-compared.
                asm.Emit(Masm.alu And Machine.W64 Reg.R2 Reg.R0 (Imm 0xFFL))
                asm.Branch(CCmp(Machine.Eq, Machine.W64, Reg.R2, Imm 1L), checkStr)
                asm.Branch(CZero Reg.R2, popSlow)
                asm.Branch(CCmp(LeU, Machine.W64, Reg.R2, Imm 6L), popFalse)
                asm.Jump(popSlow)
                // Both are String (tag == 1): compare lengths, then UTF-16 code units inline.
                asm.Bind checkStr
                asm.Emit(Mc.shrImm Reg.R0 8)
                asm.Emit(Mc.shrImm Reg.R1 8)
                asm.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R0, Rg Reg.R1), popFalse)
                asm.Branch(CZero Reg.R0, popTrue)
                asm.Emit(Mc.ld64 Reg.R1 Reg.SP 8) // orig R0 (push [R0; R1] leaves R1 at SP+0, R0 at SP+8)
                asm.Emit(Mc.add Reg.R1 heapBaseReg)
                asm.Emit(Mc.ld64 Reg.R2 Reg.SP 0) // orig R1
                asm.Emit(Mc.add Reg.R2 heapBaseReg)
                asm.Branch(CCmp(GeU, Machine.W64, Reg.R0, Imm 2L), strChars)
                asm.Emit(Masm.load Machine.W16 false Reg.R0 (Mem.at Reg.R1 (int Js.QuoteLang.TypedPtr.Offsets.StringData)))
                asm.Emit(Masm.load Machine.W16 false Reg.R1 (Mem.at Reg.R2 (int Js.QuoteLang.TypedPtr.Offsets.StringData)))
                asm.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R0, Rg Reg.R1), popFalse)
                asm.Jump(popTrue)
                asm.Bind strChars
                asm.Emit(Mc.push [Reg.R8; Reg.R9])
                asm.Emit(Mc.addImm Reg.R1 (int Js.QuoteLang.TypedPtr.Offsets.StringData))
                asm.Emit(Mc.addImm Reg.R2 (int Js.QuoteLang.TypedPtr.Offsets.StringData))
                asm.Bind strLoop
                asm.Branch(CCmp(LtU, Machine.W64, Reg.R0, Imm 2L), strTail)
                asm.Emit(Mc.ld32 Reg.R8 Reg.R1 0)
                asm.Emit(Mc.ld32 Reg.R9 Reg.R2 0)
                asm.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R8, Rg Reg.R9), strNe)
                asm.Emit(Mc.addImm Reg.R1 4)
                asm.Emit(Mc.addImm Reg.R2 4)
                asm.Emit(Mc.subImm Reg.R0 2)
                asm.Jump(strLoop)
                asm.Bind strTail
                asm.Branch(CZero Reg.R0, strEq)
                asm.Emit(Masm.load Machine.W16 false Reg.R8 (Mem.at Reg.R1 0))
                asm.Emit(Masm.load Machine.W16 false Reg.R9 (Mem.at Reg.R2 0))
                asm.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R8, Rg Reg.R9), strNe)
                asm.Bind strEq
                asm.Emit(Mc.pop [Reg.R8; Reg.R9])
                asm.Jump(popTrue)
                asm.Bind strNe
                asm.Emit(Mc.pop [Reg.R8; Reg.R9])
                asm.Jump(popFalse)
                asm.Bind popSlow
                asm.Emit(Mc.pop [Reg.R0; Reg.R1])
                asm.Bind goSlow
                asm.Emit(Mc.zero Reg.R2)
                asm.Jump(fin)
                asm.Bind popFalse
                asm.Emit(Mc.pop [Reg.R0; Reg.R1])
                asm.Bind retFalse
                asm.Emit(movImmBest Reg.R0 (int64 no))
                asm.Emit(movImmBest Reg.R2 1L)
                asm.Jump(fin)
                asm.Bind popTrue
                asm.Emit(Mc.pop [Reg.R0; Reg.R1])
                asm.Bind retTrue
                asm.Emit(movImmBest Reg.R0 (int64 yes))
                asm.Emit(movImmBest Reg.R2 1L)
                asm.Bind fin)
        let p = freshGuardLabel "jsseq"
        let entryLabel = p + "_entry"
        let slowLabel = p + "_slow"
        let doneLabel = p + "_done"
        LabelBlock [
            (entryLabel, seqList [
                compareFallback ctx a b smiCC skipBothSmi fastBytes
                Br(Cond.CZero Reg.R2, slowLabel, doneLabel)
            ])
            (slowLabel, seqList [
                binaryMiss slowAddr
                (if isNe then seqList [ Instr(Mc.movImm Reg.R2 (int64 1u)); Instr(Mc.xorR Reg.R0 Reg.R2) ]
                 else Nil)
                Goto doneLabel
            ])
            (doneLabel, Nil)
        ]

let private preemptPoll ctx =
    let lblCheck = freshGuardLabel "preempt_c"
    let lblCall = freshGuardLabel "preempt_call"
    let lblOk = freshGuardLabel "preempt_ok"
    let stackMap = consumeAllocSafepointStackMap ctx "preempt-poll"
    seqList [
        loadContextField Reg.R1 Context.PreemptPending
        LabelBlock [
            (lblCheck, Br(Cond.CZero Reg.R1, lblOk, lblCall))
            (lblCall, seqList [
                storeRootHomes stackMap
                pushGcBitmapRootFrameAlways stackMap
                CallLeaf(preemptTrampolineLeaf ())
                maybeSafepointMark stackMap
                popGcBitmapRootFrameAlways stackMap
                reloadRootHomes stackMap
                Goto lblOk
            ])
            (lblOk, Nil)
        ]
    ]

// Keep the emitter calls small enough for crossgen2 to compile the dispatcher.
// A tail call requiring stack arguments can force the entire dispatcher to JIT.
let private genIntegerComparison (ctx: AllocCtx) a b w cc =
    let struct (load, cond) = comparison ctx w cc a b
    seqList [load; Instr(Mc.setCond cond Reg.R0)]

/// Flip the tagged boolean in R0 when asked. Clobbers R2.
let private negateTaggedBool negate =
    if negate then
        seqList [Instr(movImmBest Reg.R2 1L); Instr(Mc.xorR Reg.R0 Reg.R2)]
    else Nil

/// Shared leaf: loose equality of R0 and R1 where no coercion, number or string
/// comparison is needed. R2 = 1 and R0 = tagged a == b on a hit; R2 = 0 with
/// R0/R1 intact on a miss. Clobbers nothing else, and cannot allocate or collect.
let private looseEqualityLeaf =
    perTarget (fun () ->
        asmBytes (fun asm ->
            let differ = asm.NewLabel()
            let aNullish = asm.NewLabel()
            let aTagged = asm.NewLabel()
            let retEqual = asm.NewLabel()
            let retUnequal = asm.NewLabel()
            let slow = asm.NewLabel()
            let fin = asm.NewLabel()
            let branchNullish reg target =
                asm.Emit(Masm.alu And Machine.W64 Reg.R2 reg (Imm -2L))
                asm.Branch(CCmp(Machine.Eq, Machine.W32, Reg.R2, Imm Value.nullBits), target)
            // Object(2), Function(3), Array(4) and RegExp(6) compare by identity.
            // A Symbol(5) can equal its wrapper object; a forwarded reference (7)
            // can name the same object as a different word.
            let requireObject reg tagged =
                asm.Branch(CZero reg, slow)
                asm.Branch(CTest(false, Machine.W64, reg, Imm Value.tagMask), tagged)
                asm.Emit(Mc.ld8x Reg.R2 heapBaseReg reg 1 0)
                asm.Branch(CCmp(Machine.Eq, Machine.W64, Reg.R2, Imm 5L), slow)
                asm.Emit(Mc.subImm Reg.R2 2)
                asm.Branch(CCmp(GtU, Machine.W64, Reg.R2, Imm 4L), slow)
            asm.Branch(CCmp(Machine.Ne, Machine.W32, Reg.R0, Rg Reg.R1), differ)
            // The same word is equal unless it is a number that may be NaN. The
            // runtime decides that, and follows any forwarded header.
            asm.Emit(Masm.alu And Machine.W64 Reg.R2 Reg.R0 (Imm Value.tagMask))
            asm.Branch(CNotZero Reg.R2, retEqual)
            asm.Branch(CZero Reg.R0, slow)
            asm.Emit(Mc.ld8x Reg.R2 heapBaseReg Reg.R0 1 0)
            asm.Branch(CZero Reg.R2, slow)
            asm.Branch(CCmp(Machine.Eq, Machine.W64, Reg.R2, Imm 7L), slow)
            asm.Jump(retEqual)
            asm.Bind differ
            // Null and undefined equal each other and nothing else.
            branchNullish Reg.R0 aNullish
            branchNullish Reg.R1 retUnequal
            requireObject Reg.R0 aTagged
            requireObject Reg.R1 slow
            asm.Jump(retUnequal)
            // Different words are unequal if both are Smis. Test the whole tag:
            // true is odd too, and coerces to a number. Only operands that would
            // otherwise miss get here, so object comparisons do not pay for it.
            asm.Bind aTagged
            for reg in [Reg.R0; Reg.R1] do
                asm.Emit(Masm.alu And Machine.W64 Reg.R2 reg (Imm Value.tagMask))
                asm.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R2, Imm Value.smiTag), slow)
            asm.Jump(retUnequal)
            asm.Bind aNullish
            branchNullish Reg.R1 retEqual
            asm.Bind retUnequal
            asm.Emit(movImmBest Reg.R0 Tag.False)
            asm.Emit(movImmBest Reg.R2 1L)
            asm.Jump(fin)
            asm.Bind retEqual
            asm.Emit(movImmBest Reg.R0 Tag.True)
            asm.Emit(movImmBest Reg.R2 1L)
            asm.Jump(fin)
            asm.Bind slow
            asm.Emit(Mc.zero Reg.R2)
            asm.Bind fin))

/// Loose equality as a tagged boolean in R0: a materialized result, or the
/// non-Smi arm of a fused branch. Roots are published only when the leaf
/// misses; a hit touches only the scratch registers R0-R2. `loaded` asserts
/// that every entry already has a in R0 and b in R1.
let private looseEqualityFallback ctx builtins a b negate loaded =
    let p = freshGuardLabel "loose_eq"
    let slowLabel = p + "_slow"
    let doneLabel = p + "_done"
    LabelBlock [
        (p + "_fast", seqList [
            if not loaded then
                yield loadAtomTo ctx a Reg.R0
                yield loadAtomTo ctx b Reg.R1
            yield sharedProbe LooseEqualityProbe (looseEqualityLeaf ())
            yield Br(Cond.CZero Reg.R2, slowLabel, doneLabel)
        ])
        (slowLabel, seqList [
            binaryMiss (BuiltinRegistry.getAddress builtins "loose_eq")
            Goto doneLabel
        ])
        (doneLabel, negateTaggedBool negate)
    ]

// Follow forwarding links in R0. A header consumer can reuse the final
// byte in R2; reload it on every hop, not just at the original address.
let private resolveHeapRef ctx reference keepHeader =
    let p = freshGuardLabel "heap_abs"
    let checkTag = p + "_check_tag"
    let forwarded = p + "_forwarded"
    let doneLabel = p + "_done"
    let offset =
        match tryAtomInOtherReg ctx reference with
        | Some reg -> Instr(Mc.mov32 Reg.R0 reg)
        | None -> seqList [loadAtom ctx reference; Instr(Mc.mov32 Reg.R0 Reg.R0)]
    let tagOff = if Js.Asm.Target.isBigEndian () then 3 else 0
    let check =
        if keepHeader then
            seqList [
                Instr(Mc.ld8 Reg.R2 Reg.R0 tagOff)
                Br(CCmp(Machine.Eq, Machine.W32, Reg.R2, Imm 7L), forwarded, doneLabel)
            ]
        else Br(CMemEq(true, Machine.W8, Mem.at Reg.R0 tagOff, 7), forwarded, doneLabel)
    LabelBlock [
        (p + "_entry", seqList [offset; Instr(Mc.add Reg.R0 heapBaseReg); Goto checkTag])
        (checkTag, check)
        (forwarded, seqList [
            Instr(Mc.ld32 Reg.R0 Reg.R0 Obj.forwardedRefOffset)
            Instr(Mc.add Reg.R0 heapBaseReg)
            Goto checkTag
        ])
        (doneLabel, Nil)
    ]

let private jsNotHeap builtins =
    let slowAddr = BuiltinRegistry.getAddress builtins "js_not"
    seqList [
        enterJsOpSlowPath [ Reg.R0 ]
        loadJsOpSlot Reg.R0 0
        callInJsOpFrame slowAddr [ Rg Reg.R0 ]
        leaveJsOpSlowPath 1
    ]

let rec private genPrimopWithCallerSaved
    (ctx: AllocCtx)
    (builtins: BuiltinRegistry)
    (callerSavedRegs: Reg list option)
    (primop: Primop)
    (args: Atom list)
    : S =
    let scratchRegsToSave (scratchRegs: Reg list) =
        match callerSavedRegs with
        | Some liveRegs ->
            scratchRegs |> List.filter (fun reg -> List.contains reg liveRegs)
        | None ->
            scratchRegs

    // Normalize bool/null to Smi before arithmetic: true(5)→Smi(1), false(4)→Smi(0), null(2)→Smi(0)
    // Returns a LabelBlock that normalizes RAX and RCX, then falls through to nextLabel.
    let jsArithNorm (nextLabel: string) : (string * S) list =
        let normOne pfx (reg: Reg) (doneLabel: string) = [
            (pfx + "_chk", seqList [
                Instr(Masm.alu And Machine.W64 Reg.R2 reg (Imm(int64 0xFE)))
                Instr(Mc.subImm Reg.R2 (int 4))
                Br(Cond.CZero(Reg.R2), pfx + "_bool", pfx + "_null")
            ])
            (pfx + "_bool", seqList [
                Instr(Mc.andImm reg (int 1))
                Instr(Mc.shlImm reg 3)
                Instr(Mc.addImm reg (int 1))
                Goto doneLabel
            ])
            (pfx + "_null", seqList [
                Instr(Masm.alu Sub Machine.W64 Reg.R2 reg (Imm(int64 2)))
                Br(Cond.CZero(Reg.R2), pfx + "_zero", doneLabel)
            ])
            (pfx + "_zero", seqList [
                Instr(Mc.xorR reg reg)
                Instr(Mc.addImm reg (int 1))
                Goto doneLabel
            ])
        ]
        normOne "na" Reg.R0 "nb_chk" @ normOne "nb" Reg.R1 nextLabel

    /// The slow path of an arithmetic operator (+ - * / %): ToPrimitive on both
    /// operands, then the operator's builtin, in the JS-operator frame
    /// (enterJsOpSlowPath). Blocks ("slow", ...); jumps to doneLabel.
    /// The slow path of an arithmetic operator: the shared operation with the original
    /// operands (ToPrimitive / ToNumeric, strings, BigInt, Symbol TypeErrors: what the
    /// baseline tier calls), in the JS-operator frame.
    let genArithSlowWithConversion (slowAddr: int64) (doneLabel: string) : (string * S) list =
        [ ("slow", seqList [binaryMiss slowAddr; Goto doneLabel]) ]


    match tryAluInto ctx Reg.R0 primop args with
    | Some code -> code
    | None ->
    match primop, args with
    | LowOp(IDiv W32), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.R0
            loadAtomTo ctx b Reg.R1
            Instr(checkedDivRem true Machine.W32 false)
        ]
    | LowOp(IDiv _), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.R0
            loadAtomTo ctx b Reg.R1
            Instr(checkedDivRem true Machine.W64 false)
        ]
    | LowOp(IRem W32), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.R0
            loadAtomTo ctx b Reg.R1
            Instr(checkedDivRem true Machine.W32 true)
        ]
    | LowOp(IRem _), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.R0
            loadAtomTo ctx b Reg.R1
            Instr(checkedDivRem true Machine.W64 true)
        ]
    // Comparison operations
    | LowOp(ICmp(w, cmpOp)), [a; b]
    | LowOp(ICmpU(w, cmpOp)), [a; b] ->
        genIntegerComparison ctx a b w (machineCmp primop cmpOp)
    // CPU-level intrinsics
    | LowIntrinsic(MemBarrier), [] ->
        Instr(Masm.fence ())

    // Address of a link-time symbol. AOT: a fixed 64-bit immediate with an Abs64 relocation;
    // JIT: the host resolves the name (`setJitSymbolResolver`).
    | LowIntrinsic(SymbolAddress sym), [] ->
        match CodegenThread.AotState with
        | Some _ -> MovSymAddr(Reg.R0, sym)
        | None ->
            match jitSymbolResolver sym with
            | Some addr -> Instr(Mc.movImm Reg.R0 addr)
            | None -> failwithf "SymbolAddress: symbol '%s' has no address outside AOT compilation (no JIT resolver knows it)" sym

    // Float intrinsics — inline SSE (no call needed)
    | LowIntrinsic(FloatSqrt), [bits] ->
        System.Threading.Interlocked.Add(&diagWave4MovqCrossDomain, 2L) |> ignore
        seqList [
            loadAtomTo ctx bits Reg.R0
            Instr(Masm.regToFBits Machine.Double FReg.F0 Reg.R0)
            Instr(Masm.fUnary FSqrt Machine.Double FReg.F0 FReg.F0)
            Instr(Masm.fBitsToReg Machine.Double Reg.R0 FReg.F0)
        ]
    | LowIntrinsic(FloatFromInt), [n] ->
        System.Threading.Interlocked.Increment(&diagWave4MovqCrossDomain) |> ignore
        seqList [
            loadAtomTo ctx n Reg.R0
            Instr(Masm.intToFloat true Machine.W64 Machine.Double FReg.F0 Reg.R0)
            Instr(Masm.fBitsToReg Machine.Double Reg.R0 FReg.F0)
        ]

    // Float intrinsics — unary libm calls (sin, cos, tan, log, etc.)
    | LowIntrinsic(intr), [bits]
        when (match intr with
              | FloatSin | FloatCos | FloatTan
              | FloatLog | FloatLog2 | FloatLog10
              | FloatExp | FloatCbrt
              | FloatAsin | FloatAcos | FloatAtan
              | FloatSinh | FloatCosh | FloatTanh
              | FloatLog1p | FloatExpm1
              | FloatAsinh | FloatAcosh | FloatAtanh -> true | _ -> false) ->
        let libmName, funcAddr =
            match intr with
            | FloatSin -> "sin", libmSin | FloatCos -> "cos", libmCos
            | FloatTan -> "tan", libmTan | FloatLog -> "log", libmLog
            | FloatLog2 -> "log2", libmLog2 | FloatLog10 -> "log10", libmLog10
            | FloatExp -> "exp", libmExp | FloatCbrt -> "cbrt", libmCbrt
            | FloatAsin -> "asin", libmAsin | FloatAcos -> "acos", libmAcos
            | FloatAtan -> "atan", libmAtan | FloatSinh -> "sinh", libmSinh
            | FloatCosh -> "cosh", libmCosh | FloatTanh -> "tanh", libmTanh
            | FloatLog1p -> "log1p", libmLog1p | FloatExpm1 -> "expm1", libmExpm1
            | FloatAsinh -> "asinh", libmAsinh | FloatAcosh -> "acosh", libmAcosh
            | FloatAtanh -> "atanh", libmAtanh
            | _ -> failwithf "unary libm intrinsic expected: %A" intr
        let callerSaved = ctx.AllocatedCallerSaved |> Seq.toList
        let savedFRegs =
            if ctx.AllocatedCallerSavedFRegs.Count = 0 && ctx.UsedCalleeSavedFRegs.Count = 0 then []
            else ctx.AllocatableFRegs |> List.filter (fun f -> ctx.AllocatedCallerSavedFRegs.Contains f || ctx.UsedCalleeSavedFRegs.Contains f)
        let fpSaveBytes, fpSaveS = saveFRegsToStack savedFRegs
        let extraStack = alignPadFor (Js.Asm.Abi.pushSize callerSaved.Length + fpSaveBytes)
        seqList [
            yield loadAtomTo ctx bits Reg.R0
            yield Instr(Mc.push callerSaved)
            yield fpSaveS
            yield reserveOutgoing extraStack
            yield Instr(Masm.regToFBits Machine.Double (Js.Asm.Abi.farg 0) Reg.R0)
            yield! libmCall libmName funcAddr
            yield Instr(Masm.fBitsToReg Machine.Double Reg.R0 (Js.Asm.Abi.fret ()))
            yield releaseOutgoing extraStack
            yield restoreFRegsFromStack fpSaveBytes savedFRegs
            yield Instr(Mc.pop callerSaved)
        ]

    // Float intrinsics — binary libm calls (pow, atan2, hypot)
    | LowIntrinsic(intr), [bits1; bits2]
        when (match intr with FloatPow | FloatAtan2 | FloatHypot -> true | _ -> false) ->
        let libmName, funcAddr =
            match intr with
            | FloatPow -> "pow", libmPow | FloatAtan2 -> "atan2", libmAtan2
            | FloatHypot -> "hypot", libmHypot
            | _ -> failwithf "binary libm intrinsic expected: %A" intr
        let callerSaved = ctx.AllocatedCallerSaved |> Seq.toList
        let savedFRegs =
            if ctx.AllocatedCallerSavedFRegs.Count = 0 && ctx.UsedCalleeSavedFRegs.Count = 0 then []
            else ctx.AllocatableFRegs |> List.filter (fun f -> ctx.AllocatedCallerSavedFRegs.Contains f || ctx.UsedCalleeSavedFRegs.Contains f)
        let fpSaveBytes, fpSaveS = saveFRegsToStack savedFRegs
        let extraStack = alignPadFor (Js.Asm.Abi.pushSize callerSaved.Length + fpSaveBytes)
        seqList [
            yield loadAtomTo ctx bits1 Reg.R0
            yield loadAtomTo ctx bits2 Reg.R1
            yield Instr(Mc.push callerSaved)
            yield fpSaveS
            yield reserveOutgoing extraStack
            yield Instr(Masm.regToFBits Machine.Double (Js.Asm.Abi.farg 0) Reg.R0)
            yield Instr(Masm.regToFBits Machine.Double (Js.Asm.Abi.farg 1) Reg.R1)
            yield! libmCall libmName funcAddr
            yield Instr(Masm.fBitsToReg Machine.Double Reg.R0 (Js.Asm.Abi.fret ()))
            yield releaseOutgoing extraStack
            yield restoreFRegsFromStack fpSaveBytes savedFRegs
            yield Instr(Mc.pop callerSaved)
        ]

    // Float arithmetic — inline SSE (add, sub, mul, div)
    | LowIntrinsic(intr), [a; b]
        when (match intr with FloatAdd | FloatSub | FloatMul | FloatDiv -> true | _ -> false) ->
        System.Threading.Interlocked.Add(&diagWave4MovqCrossDomain, 3L) |> ignore
        seqList [
            loadAtomTo ctx a Reg.R0
            loadAtomTo ctx b Reg.R1
            Instr(Masm.regToFBits Machine.Double FReg.F0 Reg.R0)
            Instr(Masm.regToFBits Machine.Double FReg.F1 Reg.R1)
            (match intr with
             | FloatAdd -> Instr(Masm.fBin FAdd Machine.Double FReg.F0 FReg.F0 FReg.F1)
             | FloatSub -> Instr(Masm.fBin FSub Machine.Double FReg.F0 FReg.F0 FReg.F1)
             | FloatMul -> Instr(Masm.fBin FMul Machine.Double FReg.F0 FReg.F0 FReg.F1)
             | FloatDiv -> Instr(Masm.fBin FDiv Machine.Double FReg.F0 FReg.F0 FReg.F1)
             | _ -> Nil)
            Instr(Masm.fBitsToReg Machine.Double Reg.R0 FReg.F0)
        ]

    // Float toInt — truncate double to int64
    | LowIntrinsic(FloatToInt), [bits] ->
        System.Threading.Interlocked.Increment(&diagWave4MovqCrossDomain) |> ignore
        seqList [
            loadAtomTo ctx bits Reg.R0
            Instr(Masm.regToFBits Machine.Double FReg.F0 Reg.R0)
            Instr(Masm.floatToInt MinOnInvalid true Machine.W64 Machine.Double Reg.R0 FReg.F0)
        ]

    // Float compare: -1 if a<b, 0 if equal, 1 if a>b
    | LowIntrinsic(FloatCmp), [a; b] ->
        System.Threading.Interlocked.Add(&diagWave4MovqCrossDomain, 2L) |> ignore
        seqList [
            loadAtomTo ctx a Reg.R0
            loadAtomTo ctx b Reg.R1
            Instr(Masm.regToFBits Machine.Double FReg.F0 Reg.R0)
            Instr(Masm.regToFBits Machine.Double FReg.F1 Reg.R1)
            // (a > b) - (a < b or unordered): NaN compares as -1.
            Instr(Mc.setCond (CFloat(FGt, Machine.Double, FReg.F0, FReg.F1)) Reg.R0)
            Instr(Mc.setCond (CFloat(FGe, Machine.Double, FReg.F0, FReg.F1)) Reg.R2)
            Instr(Mc.xorImm Reg.R2 1)
            Instr(Mc.sub Reg.R0 Reg.R2)
        ]

    // f64 rounding — SSE4.1 roundsd (ceil=0x0A, floor=0x09, trunc=0x0B, nearest=0x08)
    | LowIntrinsic(intr), [bits]
        when (match intr with FloatCeil | FloatFloor | FloatTrunc | FloatNearest -> true | _ -> false) ->
        System.Threading.Interlocked.Add(&diagWave4MovqCrossDomain, 2L) |> ignore
        let mode = match intr with FloatNearest -> FRoundNearestEven | FloatFloor -> FFloor | FloatCeil -> FCeil | FloatTrunc -> FTrunc | _ -> FRoundNearestEven
        seqList [
            loadAtomTo ctx bits Reg.R0
            Instr(Masm.regToFBits Machine.Double FReg.F0 Reg.R0)
            Instr(Masm.fUnary mode Machine.Double FReg.F0 FReg.F0)
            Instr(Masm.fBitsToReg Machine.Double Reg.R0 FReg.F0)
        ]

    // f64 min/max — inline SSE
    | LowIntrinsic(FloatMin), [a; b] ->
        System.Threading.Interlocked.Add(&diagWave4MovqCrossDomain, 3L) |> ignore
        seqList [
            loadAtomTo ctx a Reg.R0
            loadAtomTo ctx b Reg.R1
            Instr(Masm.regToFBits Machine.Double FReg.F0 Reg.R0)
            Instr(Masm.regToFBits Machine.Double FReg.F1 Reg.R1)
            Instr(Masm.fBin FMin Machine.Double FReg.F0 FReg.F0 FReg.F1)
            Instr(Masm.fBitsToReg Machine.Double Reg.R0 FReg.F0)
        ]
    | LowIntrinsic(FloatMax), [a; b] ->
        System.Threading.Interlocked.Add(&diagWave4MovqCrossDomain, 3L) |> ignore
        seqList [
            loadAtomTo ctx a Reg.R0
            loadAtomTo ctx b Reg.R1
            Instr(Masm.regToFBits Machine.Double FReg.F0 Reg.R0)
            Instr(Masm.regToFBits Machine.Double FReg.F1 Reg.R1)
            Instr(Masm.fBin FMax Machine.Double FReg.F0 FReg.F0 FReg.F1)
            Instr(Masm.fBitsToReg Machine.Double Reg.R0 FReg.F0)
        ]

    // ========== f32 (single-precision) intrinsics ==========
    // f32 values: 32-bit float bit pattern in low 32 bits of int64

    // f32 arithmetic — inline SSE single-precision
    | LowIntrinsic(intr), [a; b]
        when (match intr with Float32Add | Float32Sub | Float32Mul | Float32Div -> true | _ -> false) ->
        seqList [
            loadAtomTo ctx a Reg.R0
            loadAtomTo ctx b Reg.R1
            Instr(Masm.regToFBits Machine.Single FReg.F0 Reg.R0)
            Instr(Masm.regToFBits Machine.Single FReg.F1 Reg.R1)
            (match intr with
             | Float32Add -> Instr(Masm.fBin FAdd Machine.Single FReg.F0 FReg.F0 FReg.F1)
             | Float32Sub -> Instr(Masm.fBin FSub Machine.Single FReg.F0 FReg.F0 FReg.F1)
             | Float32Mul -> Instr(Masm.fBin FMul Machine.Single FReg.F0 FReg.F0 FReg.F1)
             | Float32Div -> Instr(Masm.fBin FDiv Machine.Single FReg.F0 FReg.F0 FReg.F1)
             | _ -> Nil)
            Instr(Masm.fBitsToReg Machine.Single Reg.R0 FReg.F0)
        ]

    // f32 sqrt
    | LowIntrinsic(Float32Sqrt), [bits] ->
        seqList [
            loadAtomTo ctx bits Reg.R0
            Instr(Masm.regToFBits Machine.Single FReg.F0 Reg.R0)
            Instr(Masm.fUnary FSqrt Machine.Single FReg.F0 FReg.F0)
            Instr(Masm.fBitsToReg Machine.Single Reg.R0 FReg.F0)
        ]

    // f32 convert from int
    | LowIntrinsic(Float32FromInt), [n] ->
        seqList [
            loadAtomTo ctx n Reg.R0
            Instr(Masm.intToFloat true Machine.W64 Machine.Single FReg.F0 Reg.R0)
            Instr(Masm.fBitsToReg Machine.Single Reg.R0 FReg.F0)
        ]

    // f32 truncate to int
    | LowIntrinsic(Float32ToInt), [bits] ->
        seqList [
            loadAtomTo ctx bits Reg.R0
            Instr(Masm.regToFBits Machine.Single FReg.F0 Reg.R0)
            Instr(Masm.floatToInt MinOnInvalid true Machine.W64 Machine.Single Reg.R0 FReg.F0)
        ]

    // f32 compare: -1 if a<b, 0 if equal, 1 if a>b
    | LowIntrinsic(Float32Cmp), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.R0
            loadAtomTo ctx b Reg.R1
            Instr(Masm.regToFBits Machine.Single FReg.F0 Reg.R0)
            Instr(Masm.regToFBits Machine.Single FReg.F1 Reg.R1)
            // (a > b) - (a < b or unordered): NaN compares as -1.
            Instr(Mc.setCond (CFloat(FGt, Machine.Single, FReg.F0, FReg.F1)) Reg.R0)
            Instr(Mc.setCond (CFloat(FGe, Machine.Single, FReg.F0, FReg.F1)) Reg.R2)
            Instr(Mc.xorImm Reg.R2 1)
            Instr(Mc.sub Reg.R0 Reg.R2)
        ]

    // f32 rounding — SSE4.1 roundss
    | LowIntrinsic(intr), [bits]
        when (match intr with Float32Ceil | Float32Floor | Float32Trunc | Float32Nearest -> true | _ -> false) ->
        let mode = match intr with Float32Nearest -> FRoundNearestEven | Float32Floor -> FFloor | Float32Ceil -> FCeil | Float32Trunc -> FTrunc | _ -> FRoundNearestEven
        seqList [
            loadAtomTo ctx bits Reg.R0
            Instr(Masm.regToFBits Machine.Single FReg.F0 Reg.R0)
            Instr(Masm.fUnary mode Machine.Single FReg.F0 FReg.F0)
            Instr(Masm.fBitsToReg Machine.Single Reg.R0 FReg.F0)
        ]

    // f32 min/max
    | LowIntrinsic(Float32Min), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.R0
            loadAtomTo ctx b Reg.R1
            Instr(Masm.regToFBits Machine.Single FReg.F0 Reg.R0)
            Instr(Masm.regToFBits Machine.Single FReg.F1 Reg.R1)
            Instr(Masm.fBin FMin Machine.Single FReg.F0 FReg.F0 FReg.F1)
            Instr(Masm.fBitsToReg Machine.Single Reg.R0 FReg.F0)
        ]
    | LowIntrinsic(Float32Max), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.R0
            loadAtomTo ctx b Reg.R1
            Instr(Masm.regToFBits Machine.Single FReg.F0 Reg.R0)
            Instr(Masm.regToFBits Machine.Single FReg.F1 Reg.R1)
            Instr(Masm.fBin FMax Machine.Single FReg.F0 FReg.F0 FReg.F1)
            Instr(Masm.fBitsToReg Machine.Single Reg.R0 FReg.F0)
        ]

    // Float conversions
    | LowIntrinsic(Float32ToFloat64), [bits] ->
        // f32 bits → promote to f64 bits
        seqList [
            loadAtomTo ctx bits Reg.R0
            Instr(Masm.regToFBits Machine.Single FReg.F0 Reg.R0)
            Instr(Masm.fConvert Machine.Double FReg.F0 FReg.F0)
            Instr(Masm.fBitsToReg Machine.Double Reg.R0 FReg.F0)
        ]
    | LowIntrinsic(Float64ToFloat32), [bits] ->
        // f64 bits → demote to f32 bits
        seqList [
            loadAtomTo ctx bits Reg.R0
            Instr(Masm.regToFBits Machine.Double FReg.F0 Reg.R0)
            Instr(Masm.fConvert Machine.Single FReg.F0 FReg.F0)
            Instr(Masm.fBitsToReg Machine.Single Reg.R0 FReg.F0)
        ]

    // ========== Integer bit operations ==========

    // CLZ (count leading zeros) — use BSR + adjustment
    | LowIntrinsic(IClz W32), [a] ->
        seqList [
            loadAtomTo ctx a Reg.R0
            Instr(Masm.unary Clz Machine.W32 Reg.R0 Reg.R0)
        ]
    | LowIntrinsic(IClz W64), [a] ->
        seqList [
            loadAtomTo ctx a Reg.R0
            Instr(Masm.unary Clz Machine.W64 Reg.R0 Reg.R0)
        ]

    // CTZ (count trailing zeros) — use BSF
    | LowIntrinsic(ICtz W32), [a] ->
        seqList [
            loadAtomTo ctx a Reg.R0
            Instr(Masm.unary Ctz Machine.W32 Reg.R0 Reg.R0)
        ]
    | LowIntrinsic(ICtz W64), [a] ->
        seqList [
            loadAtomTo ctx a Reg.R0
            Instr(Masm.unary Ctz Machine.W64 Reg.R0 Reg.R0)
        ]

    // POPCNT
    | LowIntrinsic(IPopcnt W32), [a] ->
        seqList [
            loadAtomTo ctx a Reg.R0
            Instr(Masm.unary Popcnt Machine.W32 Reg.R0 Reg.R0)
        ]
    | LowIntrinsic(IPopcnt W64), [a] ->
        seqList [
            loadAtomTo ctx a Reg.R0
            Instr(Masm.unary Popcnt Machine.W64 Reg.R0 Reg.R0)
        ]
    | LowIntrinsic(IPopcnt _), [a] ->
        seqList [
            loadAtomTo ctx a Reg.R0
            Instr(Masm.unary Popcnt Machine.W64 Reg.R0 Reg.R0)
        ]

    | LowIntrinsic(IClz _), [a] ->
        // Fallback for other widths
        seqList [
            loadAtomTo ctx a Reg.R0
            Instr(Masm.unary Clz Machine.W64 Reg.R0 Reg.R0)
        ]
    | LowIntrinsic(ICtz _), [a] ->
        seqList [
            loadAtomTo ctx a Reg.R0
            Instr(Masm.unary Ctz Machine.W64 Reg.R0 Reg.R0)
        ]

    // Unsigned division/remainder
    | LowOp(IDivU W32), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.R0
            loadAtomTo ctx b Reg.R1
            Instr(checkedDivRem false Machine.W32 false)
        ]
    | LowOp(IDivU _), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.R0
            loadAtomTo ctx b Reg.R1
            Instr(checkedDivRem false Machine.W64 false)
        ]
    | LowOp(IRemU W32), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.R0
            loadAtomTo ctx b Reg.R1
            Instr(checkedDivRem false Machine.W32 true)
        ]
    | LowOp(IRemU _), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.R0
            loadAtomTo ctx b Reg.R1
            Instr(checkedDivRem false Machine.W64 true)
        ]

    // Builtins (runtime calls)
    | LowBuiltin("NewRecord"), fields ->
        let size = Js.Asm.Abi.roundStack ((List.length fields) * 8)
        seqList [
            Instr(Mc.adjustSp (-size))
            Instr(Mc.mov Reg.R0 Reg.SP)
            yield!
                fields |> List.mapi (fun i field ->
                    seqList [
                        loadAtomTo ctx field Reg.R1
                        if i = 0 then
                            Instr(Mc.st64 Reg.R0 0 Reg.R1)
                        else
                            let offset = i * 8
                            if offset <= 127 then
                                Instr(Mc.st64 Reg.R0 (int (int8 offset)) Reg.R1)
                            else
                                Instr(Mc.st64 Reg.R0 offset Reg.R1)
                    ])
        ]
    | LowBuiltin("FieldGet"), [record; Lit idx] ->
        let offset = int idx * 8
        seqList [
            loadAtomTo ctx record Reg.R0
            if offset = 0 then
                Instr(Mc.ld64 Reg.R0 Reg.R0 0)
            elif offset <= 127 then
                Instr(Mc.ld64 Reg.R0 Reg.R0 (int (int8 offset)))
            else
                Instr(Mc.ld64 Reg.R0 Reg.R0 offset)
        ]
    | LowBuiltin("FieldSet"), [record; Lit idx; value] ->
        let offset = int idx * 8
        seqList [
            loadAtomTo ctx record Reg.R0
            loadAtomTo ctx value Reg.R1
            if offset = 0 then
                Instr(Mc.st64 Reg.R0 0 Reg.R1)
            elif offset <= 127 then
                Instr(Mc.st64 Reg.R0 (int (int8 offset)) Reg.R1)
            else
                Instr(Mc.st64 Reg.R0 offset Reg.R1)
            Instr(Mc.movImmFixed Reg.R0 0UL)
        ]
    | LowBuiltin("NewArray"), [size; init] ->
        seqList [
            loadAtomTo ctx size Reg.R1
            loadAtomTo ctx init Reg.R2
            Instr(Mc.shlImm Reg.R1 3)
            Instr(Mc.mov Reg.R0 Reg.SP)
            Instr(Mc.sub Reg.SP Reg.R1)
        ]
    | LowBuiltin("ArrayGet"), [arr; idx] ->
        seqList [
            loadAtomTo ctx arr Reg.R0
            loadAtomTo ctx idx Reg.R1
            Instr(Mc.shlImm Reg.R1 3)
            Instr(Mc.add Reg.R0 Reg.R1)
            Instr(Mc.ld64 Reg.R0 Reg.R0 0)
        ]
    | LowBuiltin("ArraySet"), [array; index; value] ->
        seqList [
            loadAtomTo ctx array Reg.R0
            loadAtomTo ctx index Reg.R1
            loadAtomTo ctx value Reg.R2
            Instr(Mc.leax Reg.R0 Reg.R0 Reg.R1 8 0)
            Instr(Mc.st64 Reg.R0 0 Reg.R2)
            Instr(Mc.movImmFixed Reg.R0 0UL)
        ]

    // Allocation pointer operations (R12 is alloc ptr)
    | LowBuiltin("AllocBytes"), (byteLen :: failure) ->
        // The optional second operand (a literal) picks the pre-built RangeError thrown
        // when the heap has no room for the block (TypedPtr.PrebuiltRangeError).
        let failureIndex =
            match failure with
            | [ Lit index ] -> index
            | _ -> Js.QuoteLang.TypedPtr.PrebuiltRangeError.AllocBytesDefault
        let failureThrower = Js.QuoteLang.TypedPtr.PrebuiltRangeError.throwerNames.[int failureIndex]
        let allocatedCallerSaved = defaultArg callerSavedRegs callerSavedAllocatableRegs
        // The block is zero-filled: its only user is Arr.create, whose header
        // announces the full element count at once, so an array that is still being
        // filled when the collector runs must already hold valid JS values (0 is
        // "not a reference") rather than whatever the semispace held two
        // collections ago.
        let allocateFromCurrent =
            seqList [
                loadAtomTo ctx byteLen Reg.R2
                // R7 is saved, not swapped for a free register: x64's fill is
                // `rep stosb`, which needs the pointer in R7 (RDI) and would
                // save it internally anyway.
                Instr(Mc.push [Reg.R7])
                Instr(Mc.mov Reg.R7 allocPtrReg)
                Instr(Mc.mov Reg.R1 Reg.R2)
                Instr(Mc.zero Reg.R0)
                Instr(Masm.fillBytes Reg.R7 Reg.R0 Reg.R1)
                Instr(Mc.pop [Reg.R7])
                Instr(Mc.mov Reg.R0 allocPtrReg)
                Instr(Mc.add allocPtrReg Reg.R2)
                (Context.syncAllocPtr ())
            ]
        if hasGcTrampoline () then
            let gcPolicy = GcPolicy.current ()
            System.Threading.Interlocked.Increment(&gcCheckCount) |> ignore
            let lblGcCheck = freshGuardLabel "gc_alloc_bytes_c"
            let lblGcTrig = freshGuardLabel "gc_alloc_bytes_trig"
            let lblGcOk = freshGuardLabel "gc_alloc_bytes_ok"
            let lblGcFull = freshGuardLabel "gc_alloc_bytes_full"
            let lblNoRoom = freshGuardLabel "gc_alloc_bytes_no_room"
            let lblOldDone = freshGuardLabel "gc_alloc_bytes_done"
            let stackMap = consumeAllocSafepointStackMap ctx "alloc-bytes"
            let saves =
                [ Instr(Mc.push (Reg.R3 :: allocatedCallerSaved)) ]
            seqList [
                if not gcPolicy.StressCollect then
                    loadAtomTo ctx byteLen Reg.R2
                    Instr(Masm.alu Add Machine.W64 Reg.R1 allocPtrReg (Rg Reg.R2))
                    loadContextField Reg.R0 Context.AllocEnd
                LabelBlock [
                    (lblGcCheck,
                     if gcPolicy.StressCollect then Goto lblGcTrig
                     else Br(Cond.CLess(Reg.R1, Reg.R0), lblGcOk, lblGcTrig))
                    (lblGcTrig, seqList [
                        // A block that may go to old space after this collection counts
                        // when the collector decides whether old space needs collecting.
                        if gcPolicy.LargeAlloc = OldGenOverflow then
                            yield loadAtomTo ctx byteLen Reg.R2
                            yield storeContextField Context.GcPendingLarge Reg.R2
                        yield (Context.syncAllocPtr ())
                        yield! saves
                        yield storeRootHomes stackMap
                        yield pushGcBitmapRootFrame stackMap
                        yield Instr(Mc.mov Reg.R3 Reg.SP)
                        yield Instr(Mc.mov (Js.Asm.Abi.arg 0) framePtr)
                        yield Instr(Mc.mov (Js.Asm.Abi.arg 1) Reg.R3)
                        yield Instr(Mc.alignSp ())
                        yield emitGcTrampolineCall ()
                        yield maybeSafepointMark stackMap
                        yield Instr(Mc.mov Reg.SP Reg.R3)
                        yield popGcBitmapRootFrame stackMap
                        yield Instr(Mc.pop (Reg.R3 :: allocatedCallerSaved))
                        yield reloadRootHomes stackMap
                        yield (Context.reloadAllocPtr ())
                        // The second check, against the real end of the semispace
                        // (the limit may be the stress limit): a block of unbounded
                        // size that still does not fit must not be written.
                        if hasHeapExhausted () then
                            yield loadAtomTo ctx byteLen Reg.R2
                            yield Instr(Masm.alu Add Machine.W64 Reg.R1 allocPtrReg (Rg Reg.R2))
                            yield loadContextField Reg.R0 Context.YoungFromBase
                            yield loadContextField Reg.R2 Context.YoungSize
                            yield Instr(Mc.add Reg.R0 Reg.R2)
                            yield Br(Cond.CLess(Reg.R1, Reg.R0), lblGcOk, lblGcFull)
                        else
                            yield Goto lblGcOk
                    ])
                    (lblGcFull, seqList [
                        // Larger than the nursery: it goes straight to old space when supported.
                        if gcPolicy.LargeAlloc = OldGenOverflow && hasOldAlloc () then
                            yield! saves
                            yield Instr(Mc.mov Reg.R3 Reg.SP)
                            yield loadAtomTo ctx byteLen Reg.R2
                            yield Instr(Mc.alignSp ())
                            yield Instr(pushWords [ Imm 0L; Rg Reg.R2 ])
                            yield emitOldAllocCall ()
                            yield maybeSafepointMark stackMap
                            yield Instr(Mc.mov Reg.SP Reg.R3)
                            yield Instr(Mc.pop (Reg.R3 :: allocatedCallerSaved))
                            yield reloadRootHomes stackMap
                            yield (Context.reloadAllocPtr ())
                            yield Br(Cond.CNotZero Reg.R0, lblOldDone, lblNoRoom)
                        else
                            yield Goto lblNoRoom
                    ])
                    (lblNoRoom, seqList [
                        if BuiltinRegistry.isRegistered builtins failureThrower then
                            CallAddr (BuiltinRegistry.getAddress builtins failureThrower)
                        Instr(Mc.alignSp ())
                        Instr(pushWords [ Imm 2L; Imm 2L ])
                        emitHeapExhaustedCall ()
                        Goto lblGcOk
                    ])
                    (lblGcOk, seqList [ allocateFromCurrent; Goto lblOldDone ])
                    (lblOldDone, Nil)
                ]
            ]
        else
            allocateFromCurrent

    | LowBuiltin("AllocPtr"), guards ->
        if hasGcTrampoline () then
            let gcPolicy = GcPolicy.current ()
            System.Threading.Interlocked.Increment(&gcCheckCount) |> ignore
            let stackMap = consumeAllocSafepointStackMap ctx "alloc-ptr"
            // Save live caller-saved regs plus RBX, then realign RSP before the reverse P/Invoke.
            let saves =
                [ Instr(Mc.push (Reg.R3 :: callerSavedAllocatableRegs)) ]
            let guardLabels = guards |> List.map (fun _ -> freshGuardLabel "gc_guard")
            let firstTrigLabel = match guardLabels with first :: _ -> first | [] -> "gc_trig"
            let guardBlocks =
                List.zip guards guardLabels
                |> List.mapi (fun i (guard, label) ->
                    let next = if i + 1 < guardLabels.Length then guardLabels.[i + 1] else "gc_trig"
                    (label, seqList [
                        loadAtomTo ctx guard Reg.R0
                        Br(Cond.CLess(Reg.R0, allocPtrReg), next, "gc_ok")
                    ]))
            seqList [
                if not gcPolicy.StressCollect then
                    loadContextField Reg.R1 Context.AllocEnd  // AllocEnd at ctx offset 8
                LabelBlock [
                    if gcPolicy.StressCollect then
                        yield ("gc_c", Goto firstTrigLabel)
                    else
                        yield ("gc_c", Br(Cond.CLess(allocPtrReg, Reg.R1), "gc_ok", firstTrigLabel))
                    yield! guardBlocks
                    yield ("gc_trig", seqList [
                        (Context.syncAllocPtr ())  // Write R12 to ctx.AllocPtr so GC sees real frontier
                        yield! saves
                        storeRootHomes stackMap
                        pushGcBitmapRootFrame stackMap
                        Instr(Mc.mov Reg.R2 Reg.SP)
                        Instr(Mc.mov Reg.R3 Reg.SP)
                        Instr(Mc.mov (Js.Asm.Abi.arg 0) framePtr)
                        Instr(Mc.mov (Js.Asm.Abi.arg 1) Reg.R3)
                        Instr(Mc.alignSp ())
                        emitGcTrampolineCall ()
                        maybeSafepointMark stackMap
                        Instr(Mc.mov Reg.SP Reg.R3)
                        popGcBitmapRootFrame stackMap
                        Instr(Mc.pop (Reg.R3 :: callerSavedAllocatableRegs))
                        reloadRootHomes stackMap
                        (Context.reloadAllocPtr ())  // Reload R12 after GC
                        Goto "gc_ok"
                    ])
                    yield ("gc_ok", Nil)
                ]
                Instr(Mc.mov Reg.R0 allocPtrReg)
            ]
        else
            Instr(Mc.mov Reg.R0 allocPtrReg)

    | LowBuiltin("__rbt_preempt_poll"), [] ->
        seqList [preemptPoll ctx; Instr(Mc.zero Reg.R0)]

    | LowBuiltin("AllocPtrSet"), [newValue] ->
        let gcPolicy = GcPolicy.current ()
        let p = freshGuardLabel "alloc_set"
        let entry = p + "_entry"
        let notOld = p + "_not_old"
        let forward = p + "_forward"
        let beyondLimit = p + "_beyond_limit"
        let full = p + "_full"
        let doneLabel = p + "_done"
        LabelBlock [
            yield (entry, seqList [
                loadAtomTo ctx newValue Reg.R0
                let aboveTarget = if gcPolicy.LargeAlloc = SemispaceOnly then forward else notOld
                Br(Cond.CLess(Reg.R0, allocPtrReg), doneLabel, aboveTarget)
            ])
            if gcPolicy.LargeAlloc = OldGenOverflow then
                yield (notOld, seqList [
                    loadContextField Reg.R1 Context.OldGenBase
                    Br(Cond.CBelow(Reg.R0, Reg.R1), forward, doneLabel)
                ])
            if hasHeapExhausted () then
                yield (forward, seqList [
                    Instr(Mc.mov allocPtrReg Reg.R0)
                    (Context.syncAllocPtr ())
                    loadContextField Reg.R1 Context.AllocEnd
                    Br(Cond.CLess(Reg.R1, Reg.R0), beyondLimit, doneLabel)
                ])
                yield (beyondLimit, seqList [
                    loadContextField Reg.R1 Context.YoungFromBase
                    loadContextField Reg.R2 Context.YoungSize
                    Instr(Mc.add Reg.R1 Reg.R2)
                    Br(Cond.CLess(Reg.R1, Reg.R0), full, doneLabel)
                ])
                yield (full, seqList [
                    // The pointer that ran past the space, for the report.
                    if exhaustedObjectAddr <> 0L then
                        Instr(Mc.movImmFixed Reg.R1 (uint64 exhaustedObjectAddr))
                        Instr(Mc.st64 Reg.R1 0 Reg.R0)
                    Instr(Mc.alignSp ())
                    Instr(pushWords [ Imm 3L; Imm 3L ])
                    emitHeapExhaustedCall ()
                    Goto doneLabel
                ])
            else
                yield (forward, seqList [
                    Instr(Mc.mov allocPtrReg Reg.R0)
                    (Context.syncAllocPtr ())
                    Goto doneLabel
                ])
            yield (doneLabel, Nil)
        ]

    // A captured JIT code address as a value (QuoteLang codeAddress): an address
    // site, so the snapshot loader relocates it with the code.
    | LowBuiltin("CodeAddr"), [Lit addr] -> MovAddrSlot(Reg.R0, addr)

    // The heap-exhausted handler, called explicitly (QuoteLang heapExhausted): reason and aux
    // in the first two argument registers and, like the allocation paths' call, pushed as two
    // words. It does not return; without a handler the code traps.
    | LowBuiltin("HeapExhausted"), [reason; aux] ->
        if hasHeapExhausted () then
            seqList [
                loadAtomTo ctx reason Reg.R1
                loadAtomTo ctx aux Reg.R2
                Instr(Mc.push [Reg.R1])
                Instr(Mc.push [Reg.R2])
                Instr(Mc.pop [Js.Asm.Abi.arg 1])
                Instr(Mc.pop [Js.Asm.Abi.arg 0])
                Instr(Mc.alignSp ())
                Instr(pushWords [ Rg (Js.Asm.Abi.arg 0); Rg (Js.Asm.Abi.arg 1) ])
                emitHeapExhaustedCall ()
                Instr(Masm.trap 0)
            ]
        else
            Instr(Masm.trap 0)

    // Heap base address (R14 register)
    | LowBuiltin("HeapBase"), [] ->
        // Return R14 (heap base register) in RAX
        let bytes = Mc.mov Reg.R0 heapBaseReg
        Instr(bytes)

    // Context pointer read — context is at [R14 - contextSize]
    | LowBuiltin("CtxPtr"), [] ->
        // Return (R14 - contextSize) in RAX
        seqList [
            Instr(Masm.alu Sub Machine.W64 Reg.R0 heapBaseReg (Imm(int64 contextSize)))
        ]

    | LowBuiltin("MemCopy"), [dst; src; byteLen] ->
        seqList [
            Instr(Mc.push [Reg.R7; Reg.R6])
            // R7/R6 are allocatable vreg homes (and x64's string-op registers).
            // Stage operands through non-allocatable scratches before clobbering them.
            loadAtomTo ctx dst Reg.R0
            loadAtomTo ctx src Reg.R2
            loadAtomTo ctx byteLen Reg.R1
            Instr(Mc.mov Reg.R7 Reg.R0)
            Instr(Mc.mov Reg.R6 Reg.R2)
            Instr(Masm.copyBytes Reg.R7 Reg.R6 Reg.R1)
            Instr(Mc.pop [Reg.R7; Reg.R6])
            Instr(Mc.xorR Reg.R0 Reg.R0)
        ]

    | LowBuiltin("heap_ref_from_abs_ptr"), [ptr] ->
        seqList [
            loadAtomTo ctx ptr Reg.R0
            Instr(Mc.sub Reg.R0 heapBaseReg)
        ]

    | LowBuiltin("gc_addr_to_ref"), [addr] ->
        // rax = addr < allocPtr (the nursery) or addr in old space ? addr - heapBase : 0.
        // Old space lies above the nursery: a full collection moves its objects too.
        let p = freshGuardLabel "gc_a2r"
        let entry = p + "_entry"
        let allocated = p + "_allocated"
        let oldLow = p + "_old_low"
        let oldHigh = p + "_old_high"
        let notAllocated = p + "_frontier"
        let doneLabel = p + "_done"
        LabelBlock [
            (entry, seqList [
                loadAtomTo ctx addr Reg.R0
                Br(Cond.CLess(Reg.R0, allocPtrReg), allocated, oldLow)
            ])
            (oldLow, seqList [
                loadContextField Reg.R2 Context.OldGenBase
                Br(Cond.CBelow(Reg.R0, Reg.R2), notAllocated, oldHigh)
            ])
            (oldHigh, seqList [
                loadContextField Reg.R2 Context.OldGenEnd
                Br(Cond.CBelow(Reg.R0, Reg.R2), allocated, notAllocated)
            ])
            (allocated, seqList [
                Instr(Mc.sub Reg.R0 heapBaseReg)
                Goto doneLabel
            ])
            (notAllocated, seqList [
                Instr(Mc.xorR Reg.R0 Reg.R0)
                Goto doneLabel
            ])
            (doneLabel, Nil)
        ]

    | LowBuiltin("gc_ref_to_addr"), [ref; addr] ->
        // rax = ref <> 0 ? ref + heapBase : addr
        let p = freshGuardLabel "gc_r2a"
        let entry = p + "_entry"
        let moved = p + "_ref"
        let kept = p + "_keep"
        let doneLabel = p + "_done"
        LabelBlock [
            (entry, seqList [
                loadAtomTo ctx ref Reg.R0
                Br(Cond.CZero Reg.R0, kept, moved)
            ])
            (moved, seqList [
                Instr(Mc.add Reg.R0 heapBaseReg)
                Goto doneLabel
            ])
            (kept, seqList [
                loadAtomTo ctx addr Reg.R0
                Goto doneLabel
            ])
            (doneLabel, Nil)
        ]

    | LowBuiltin("heap_abs_from_ref"), [ref] ->
        resolveHeapRef ctx ref false

    // JS semantics operations
    | LowJsOp(JsAdd), [a; b] ->
        let slowAddr = BuiltinRegistry.getAddress builtins "js_add_slow_runtime"
        let aLit = trySmiLit32 a
        let bLit = trySmiLit32 b
        let emitSlow () =
            seqList [
                loadAtomTo ctx a Reg.R0
                loadAtomTo ctx b Reg.R1
                binaryMiss slowAddr
            ]
        match aLit, bLit with
        | Some wa, Some wb ->
            let sum = int64 wa + int64 wb - Value.smiTag
            if sum >= int64 System.Int32.MinValue && sum <= int64 System.Int32.MaxValue then
                Instr(movImmBest Reg.R0 (int64 (uint32 (int32 sum))))
            else
                emitSlow ()
        | _ ->
            let emitLitAdd (dynAtom: Atom) (litW: int32) =
                let delta = int64 litW - Value.smiTag
                let fastBytes =
                    asmBytes (fun asm ->
                        let fail = asm.NewLabel()
                        let fin = asm.NewLabel()
                        asm.Emit(loadAtomToBytes ctx dynAtom Reg.R0)
                        guardSmi ctx asm dynAtom Reg.R0 fail
                        asm.Emit(Mc.sext32 Reg.R0 Reg.R0)
                        if delta <> 0L then
                            asm.Emit(Masm.alu Add Machine.W64 Reg.R0 Reg.R0 (Imm delta))
                        asm.Emit(Mc.sext32 Reg.R2 Reg.R0)
                        asm.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R0, Rg Reg.R2), fail)
                        asm.Emit(Mc.mov32 Reg.R0 Reg.R0)
                        asm.Emit(movImmBest Reg.R2 1L)
                        asm.Jump(fin)
                        asm.Bind fail
                        asm.Emit(Mc.zero Reg.R2)
                        asm.Bind fin)
                LabelBlock [
                    ("add_fast", seqList [
                        Instr(fastBytes)
                        Br(Cond.CZero Reg.R2, "slow", "done")
                    ])
                    ("slow", seqList [ emitSlow (); Goto "done" ])
                    ("done", Nil)
                ]
            match aLit, bLit with
            | None, Some wb -> emitLitAdd a wb
            | Some wa, None -> emitLitAdd b wa
            | _ ->
                let fastBytes =
                    asmBytes (fun asm ->
                        let fail = asm.NewLabel()
                        let fin = asm.NewLabel()
                        guardSmiPair ctx asm a b fail
                        asm.Emit(Mc.sext32 Reg.R0 Reg.R0)
                        asm.Emit(Mc.sext32 Reg.R1 Reg.R1)
                        asm.Emit(Mc.add Reg.R0 Reg.R1)
                        asm.Emit(Mc.subImm Reg.R0 (int Value.smiTag))
                        asm.Emit(Mc.sext32 Reg.R2 Reg.R0)
                        asm.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R0, Rg Reg.R2), fail)
                        asm.Emit(Mc.mov32 Reg.R0 Reg.R0)
                        asm.Emit(movImmBest Reg.R2 1L)
                        asm.Jump(fin)
                        asm.Bind fail
                        asm.Emit(Mc.zero Reg.R2)
                        asm.Bind fin)
                seqList [
                    loadAtomTo ctx a Reg.R0
                    loadAtomTo ctx b Reg.R1
                    LabelBlock [
                        ("add_fast", seqList [
                            Instr(fastBytes)
                            Br(Cond.CZero Reg.R2, "slow", "done")
                        ])
                        ("slow", seqList [ emitSlow (); Goto "done" ])
                        ("done", Nil)
                    ]
                ]

    | LowJsOp(JsSub), [a; b] ->
        let slowAddr = BuiltinRegistry.getAddress builtins "js_sub_slow_runtime"
        let aLit = trySmiLit32 a
        let bLit = trySmiLit32 b
        let emitSlow () =
            seqList [
                loadAtomTo ctx a Reg.R0
                loadAtomTo ctx b Reg.R1
                binaryMiss slowAddr
            ]
        match aLit, bLit with
        | Some wa, Some wb ->
            let diff = int64 wa - int64 wb + Value.smiTag
            if diff >= int64 System.Int32.MinValue && diff <= int64 System.Int32.MaxValue then
                Instr(movImmBest Reg.R0 (int64 (uint32 (int32 diff))))
            else
                emitSlow ()
        | None, Some wb ->
            let delta = int64 wb - Value.smiTag
            let fastBytes =
                asmBytes (fun asm ->
                    let fail = asm.NewLabel()
                    let fin = asm.NewLabel()
                    asm.Emit(loadAtomToBytes ctx a Reg.R0)
                    guardSmi ctx asm a Reg.R0 fail
                    asm.Emit(Mc.sext32 Reg.R0 Reg.R0)
                    if delta <> 0L then
                        asm.Emit(Masm.alu Sub Machine.W64 Reg.R0 Reg.R0 (Imm delta))
                    asm.Emit(Mc.sext32 Reg.R2 Reg.R0)
                    asm.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R0, Rg Reg.R2), fail)
                    asm.Emit(Mc.mov32 Reg.R0 Reg.R0)
                    asm.Emit(movImmBest Reg.R2 1L)
                    asm.Jump(fin)
                    asm.Bind fail
                    asm.Emit(Mc.zero Reg.R2)
                    asm.Bind fin)
            LabelBlock [
                ("sub_fast", seqList [
                    Instr(fastBytes)
                    Br(Cond.CZero Reg.R2, "slow", "done")
                ])
                ("slow", seqList [ emitSlow (); Goto "done" ])
                ("done", Nil)
            ]
        | Some wa, None ->
            let lhs = int64 wa + Value.smiTag
            let fastBytes =
                asmBytes (fun asm ->
                    let fail = asm.NewLabel()
                    let fin = asm.NewLabel()
                    asm.Emit(loadAtomToBytes ctx b Reg.R1)
                    guardSmi ctx asm b Reg.R1 fail
                    asm.Emit(movImmBest Reg.R0 lhs)
                    asm.Emit(Mc.sext32 Reg.R1 Reg.R1)
                    asm.Emit(Mc.sub Reg.R0 Reg.R1)
                    asm.Emit(Mc.sext32 Reg.R2 Reg.R0)
                    asm.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R0, Rg Reg.R2), fail)
                    asm.Emit(Mc.mov32 Reg.R0 Reg.R0)
                    asm.Emit(movImmBest Reg.R2 1L)
                    asm.Jump(fin)
                    asm.Bind fail
                    asm.Emit(Mc.zero Reg.R2)
                    asm.Bind fin)
            LabelBlock [
                ("sub_fast", seqList [
                    Instr(fastBytes)
                    Br(Cond.CZero Reg.R2, "slow", "done")
                ])
                ("slow", seqList [ emitSlow (); Goto "done" ])
                ("done", Nil)
            ]
        | _ ->
            let fastBytes =
                asmBytes (fun asm ->
                    let fail = asm.NewLabel()
                    let fin = asm.NewLabel()
                    guardSmiPair ctx asm a b fail
                    asm.Emit(Mc.sext32 Reg.R0 Reg.R0)
                    asm.Emit(Mc.sext32 Reg.R1 Reg.R1)
                    asm.Emit(Mc.sub Reg.R0 Reg.R1)
                    asm.Emit(Mc.addImm Reg.R0 (int Value.smiTag))
                    asm.Emit(Mc.sext32 Reg.R2 Reg.R0)
                    asm.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R0, Rg Reg.R2), fail)
                    asm.Emit(Mc.mov32 Reg.R0 Reg.R0)
                    asm.Emit(movImmBest Reg.R2 1L)
                    asm.Jump(fin)
                    asm.Bind fail
                    asm.Emit(Mc.zero Reg.R2)
                    asm.Bind fin)
            seqList [
                loadAtomTo ctx a Reg.R0
                loadAtomTo ctx b Reg.R1
                LabelBlock [
                    ("sub_fast", seqList [
                        Instr(fastBytes)
                        Br(Cond.CZero Reg.R2, "slow", "done")
                    ])
                    ("slow", seqList [ emitSlow (); Goto "done" ])
                    ("done", Nil)
                ]
            ]

    | LowJsOp(JsMul), [a; b] ->
        let slowAddr = BuiltinRegistry.getAddress builtins "js_mul_slow_runtime"
        let aLit = trySmiLit32 a
        let bLit = trySmiLit32 b
        let fastBytes =
            asmBytes (fun asm ->
                let fail = asm.NewLabel()
                let nonZero = asm.NewLabel()
                let fin = asm.NewLabel()
                if aLit.IsNone then
                    asm.Emit(loadAtomToBytes ctx a Reg.R0)
                if bLit.IsNone then
                    asm.Emit(loadAtomToBytes ctx b Reg.R1)
                match aLit with
                | Some wa ->
                    asm.Emit(movImmBest Reg.R0 (int64 wa - Value.smiTag))
                | None ->
                    guardSmi ctx asm a Reg.R0 fail
                    asm.Emit(Mc.sext32 Reg.R0 Reg.R0)
                    // Keep the left payload scaled. Even the largest scaled
                    // product fits int64; sign and zero tests are unchanged.
                    asm.Emit(Mc.subImm Reg.R0 (int Value.smiTag))
                match bLit with
                | Some wb ->
                    asm.Emit(movImmBest Reg.R1 (int64 wb >>> Value.smiShift))
                | None ->
                    if a <> b then guardSmi ctx asm b Reg.R1 fail
                    asm.Emit(Mc.sext32 Reg.R1 Reg.R1)
                    asm.Emit(Mc.sarImm Reg.R1 Value.smiShift)
                // Save combined sign of operands in R2 before mul overwrites R0 (Mc.mul leaves R2 intact).
                asm.Emit(Masm.alu Or Machine.W64 Reg.R2 Reg.R0 (Rg Reg.R1))
                asm.Emit(Mc.mul Reg.R0 Reg.R1)
                // Guard -0: (a < 0 && b == 0) || (a == 0 && b < 0) falls back to js_mul_slow_runtime.
                asm.Branch(CNotZero Reg.R0, nonZero)
                asm.Branch(CCmp(Machine.Lt, Machine.W64, Reg.R2, Imm 0L), fail)
                asm.Emit(movImmBest Reg.R0 Value.smiTag)
                asm.Emit(movImmBest Reg.R2 1L)
                asm.Jump(fin)
                asm.Bind nonZero
                asm.Emit(Mc.orImm Reg.R0 (int Value.smiTag))
                asm.Emit(Mc.sext32 Reg.R2 Reg.R0)
                asm.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R0, Rg Reg.R2), fail)
                asm.Emit(Mc.mov32 Reg.R0 Reg.R0)
                asm.Emit(movImmBest Reg.R2 1L)
                asm.Jump(fin)
                asm.Bind fail
                asm.Emit(Mc.zero Reg.R2)
                asm.Bind fin)
        LabelBlock [
            ("mul_fast", seqList [
                Instr(fastBytes)
                Br(Cond.CZero Reg.R2, "slow", "done")
            ])
            ("slow", seqList [
                loadAtomTo ctx a Reg.R0
                loadAtomTo ctx b Reg.R1
                binaryMiss slowAddr
                Goto "done"
            ])
            ("done", Nil)
        ]

    | LowJsOp(JsDiv), [a; b] ->
        let slowAddr = BuiltinRegistry.getAddress builtins "js_div_slow_runtime"
        let fastBytes =
            asmBytes (fun asm ->
                let fail = asm.NewLabel()
                let exactTag = asm.NewLabel()
                let frac = asm.NewLabel()
                let fracFail = asm.NewLabel()
                let fin = asm.NewLabel()
                guardSmiPair ctx asm a b fail
                asm.Emit(Mc.sext32 Reg.R0 Reg.R0)
                asm.Emit(Mc.sarImm Reg.R0 Value.smiShift)
                asm.Emit(Mc.sext32 Reg.R1 Reg.R1)
                asm.Emit(Mc.sarImm Reg.R1 Value.smiShift)
                asm.Branch(CZero Reg.R1, fail)
                asm.Emit(Mc.push [Reg.R0; Reg.R1])
                asm.Emit(Masm.divRem true Machine.W64 (ValueSome Reg.R0) (ValueSome Reg.R2) Reg.R0 Reg.R1)
                asm.Branch(CNotZero Reg.R2, frac)
                // 0 / negative is -0, which no Smi holds: take the slow path.
                asm.Branch(CNotZero Reg.R0, exactTag)
                asm.Branch(CCmp(Machine.Lt, Machine.W64, Reg.R1, Imm 0L), fracFail)
                asm.Bind exactTag
                asm.Emit(Mc.adjustSp (Js.Asm.Abi.pushSize 2))
                asm.Emit(Mc.shlImm Reg.R0 3)
                asm.Emit(Mc.orImm Reg.R0 1)
                asm.Emit(Mc.mov32 Reg.R0 Reg.R0)
                asm.Emit(movImmBest Reg.R2 1L)
                asm.Jump(fin)
                asm.Bind frac
                asm.Emit(Mc.lea Reg.R2 allocPtrReg 16)
                asm.Branch(CCmpMem(GtU, Machine.W64, Reg.R2, Context.mem Context.AllocEnd), fracFail)
                asm.Emit(Mc.pop [Reg.R0; Reg.R1])
                asm.Emit(Masm.intToFloat true Machine.W64 Machine.Double FReg.F0 Reg.R0)
                asm.Emit(Masm.intToFloat true Machine.W64 Machine.Double FReg.F1 Reg.R1)
                asm.Emit(Masm.fBin FDiv Machine.Double FReg.F0 FReg.F0 FReg.F1)
                asm.Emit(Masm.fBitsToReg Machine.Double Reg.R0 FReg.F0)
                asm.Emit(movImmBest Reg.R2 Js.QuoteLang.TypedPtr.HeapHeader.numberHeader)
                asm.Emit(Mc.st32 allocPtrReg 0 Reg.R2)
                asm.Emit(Masm.store Machine.W64 (Mem.at allocPtrReg 4) Reg.R0)
                asm.Emit(Masm.alu Sub Machine.W64 Reg.R0 allocPtrReg (Rg heapBaseReg))
                asm.Emit(Mc.addImm allocPtrReg 16)
                asm.Emit(Context.storeFieldBytes Context.AllocPtr allocPtrReg)
                asm.Emit(movImmBest Reg.R2 1L)
                asm.Jump(fin)
                asm.Bind fracFail
                asm.Emit(Mc.adjustSp (Js.Asm.Abi.pushSize 2))
                asm.Bind fail
                asm.Emit(Mc.zero Reg.R2)
                asm.Bind fin)
        seqList [
            loadAtomTo ctx a Reg.R0
            loadAtomTo ctx b Reg.R1
            LabelBlock [
                ("div_fast", seqList [
                    Instr(fastBytes)
                    Br(Cond.CZero Reg.R2, "slow", "done")
                ])
                ("slow", seqList [
                    loadAtomTo ctx a Reg.R0
                    loadAtomTo ctx b Reg.R1
                    binaryMiss slowAddr
                    Goto "done"
                ])
                ("done", Nil)
            ]
        ]

    | LowJsOp(JsMod), [a; b] ->
        let slowAddr = BuiltinRegistry.getAddress builtins "js_mod_slow_runtime"
        let fastBytes =
            asmBytes (fun asm ->
                let fail = asm.NewLabel()
                let remTag = asm.NewLabel()
                let fin = asm.NewLabel()
                guardSmiPair ctx asm a b fail
                asm.Emit(Mc.sext32 Reg.R0 Reg.R0)
                asm.Emit(Mc.sarImm Reg.R0 Value.smiShift)
                asm.Emit(Mc.sext32 Reg.R1 Reg.R1)
                asm.Emit(Mc.sarImm Reg.R1 Value.smiShift)
                asm.Branch(CZero Reg.R1, fail)
                asm.Emit(Masm.divRem true Machine.W64 (ValueSome Reg.R0) (ValueSome Reg.R2) Reg.R0 Reg.R1)
                asm.Branch(CNotZero Reg.R2, remTag)
                // Zero remainder of negative dividend is -0; dividend is negative iff quotient != 0 and signs differ.
                asm.Branch(CZero Reg.R0, remTag)
                asm.Emit(Mc.xorR Reg.R0 Reg.R1)
                asm.Branch(CCmp(Machine.Lt, Machine.W64, Reg.R0, Imm 0L), fail)
                asm.Bind remTag
                asm.Emit(Masm.alu Shl Machine.W64 Reg.R0 Reg.R2 (Imm 3L))
                asm.Emit(Mc.orImm Reg.R0 1)
                asm.Emit(Mc.mov32 Reg.R0 Reg.R0)
                asm.Emit(movImmBest Reg.R2 1L)
                asm.Jump(fin)
                asm.Bind fail
                asm.Emit(Mc.zero Reg.R2)
                asm.Bind fin)
        seqList [
            loadAtomTo ctx a Reg.R0
            loadAtomTo ctx b Reg.R1
            LabelBlock [
                ("mod_fast", seqList [
                    Instr(fastBytes)
                    Br(Cond.CZero Reg.R2, "slow", "done")
                ])
                ("slow", seqList [
                    loadAtomTo ctx a Reg.R0
                    loadAtomTo ctx b Reg.R1
                    binaryMiss slowAddr
                    Goto "done"
                ])
                ("done", Nil)
            ]
        ]

    | LowJsOp((JsStrictEq | JsStrictNe) as op), [a; b] ->
        // Strict equality. Inline: equal words that are an immediate (a small integer,
        // null, undefined, a boolean, a symbol) or a heap value other than a number
        // are equal; unequal words of which one is an immediate other than a small
        // integer, or two small integers, are unequal. Everything else (a heap number,
        // two strings, two BigInts, a number against a small integer) is the shared
        // strictEqual of the baseline tier, in the JS-operator frame.
        genJsStrictEqCore ctx builtins (op = JsStrictNe) a b false

    | LowJsOp((JsEq | JsNe) as op), [Lit k; other]
    | LowJsOp((JsEq | JsNe) as op), [other; Lit k] when k = Value.nullBits || k = Value.undefinedBits ->
        // Neither operand needs ToPrimitive. Null and undefined differ only
        // in bit zero; no other JS value is in that pair.
        let cc = if op = JsEq then Machine.Eq else Machine.Ne
        seqList [
            loadAtom ctx other
            Instr(Mc.andImm Reg.R0 -2)
            Instr(Mc.setCond (CCmp(cc, Machine.W32, Reg.R0, Imm Value.nullBits)) Reg.R0)
            Instr(Mc.addImm Reg.R0 (int Tag.False))
        ]
    | LowJsOp((JsEq | JsNe) as op), [a; b] when knownSmi ctx a && knownSmi ctx b ->
        smiComparisonValue ctx a b (if op = JsEq then Machine.Eq else Machine.Ne)
    | LowJsOp((JsEq | JsNe) as op), [a; b] ->
        looseEqualityFallback ctx builtins a b (op = JsNe) false

    | LowJsOp(JsLt), [a; b] -> genJsRelationalCore ctx builtins a b Machine.Lt false
    | LowJsOp(JsLe), [a; b] -> genJsRelationalCore ctx builtins a b Machine.Le false
    | LowJsOp(JsGt), [a; b] -> genJsRelationalCore ctx builtins a b Machine.Gt false
    | LowJsOp(JsGe), [a; b] -> genJsRelationalCore ctx builtins a b Machine.Ge false

    | LowJsOp(JsNeg), [a] ->
        let slowAddr = BuiltinRegistry.getAddress builtins "js_neg_runtime"
        let smiMin = 0x80000001u
        let fastBytes =
            asmBytes (fun asm ->
                let fail = asm.NewLabel()
                let fin = asm.NewLabel()
                guardSmi ctx asm a Reg.R0 fail
                asm.Emit(Mc.mov32 Reg.R2 Reg.R0)
                asm.Branch(CCmp(Machine.Eq, Machine.W64, Reg.R2, Imm Value.smiTag), fail)
                asm.Emit(movImmBest Reg.R1 (int64 smiMin))
                asm.Branch(CCmp(Machine.Eq, Machine.W64, Reg.R2, Rg Reg.R1), fail)
                asm.Emit(Mc.mov Reg.R1 Reg.R0)
                asm.Emit(movImmBest Reg.R0 2L)
                asm.Emit(Mc.sub Reg.R0 Reg.R1)
                asm.Emit(Mc.mov32 Reg.R0 Reg.R0)
                asm.Emit(movImmBest Reg.R2 1L)
                asm.Jump(fin)
                asm.Bind fail
                asm.Emit(Mc.zero Reg.R2)
                asm.Bind fin)
        seqList [
            loadAtomTo ctx a Reg.R0
            LabelBlock [
                ("neg_fast", seqList [
                    Instr(fastBytes)
                    Br(Cond.CZero Reg.R2, "slow", "done")
                ])
                ("slow", seqList [
                    loadAtomTo ctx a Reg.R0
                    enterJsOpSlowPath [ Reg.R0 ]
                    loadJsOpSlot Reg.R0 0
                    callInJsOpFrame slowAddr [ Rg Reg.R0 ]
                    leaveJsOpSlowPath 1
                    Goto "done"
                ])
                ("done", Nil)
            ]
        ]

    | LowJsOp(JsNot), [a] ->
        let fastBytes =
            asmBytes (fun asm ->
                let isImm = asm.NewLabel()
                let fail = asm.NewLabel()
                let fin = asm.NewLabel()
                asm.Emit(Mc.mov32 Reg.R0 Reg.R0)
                asm.Emit(Masm.alu And Machine.W64 Reg.R2 Reg.R0 (Imm 7L))
                asm.Branch(CNotZero Reg.R2, isImm)
                asm.Branch(CNotZero Reg.R0, fail)
                asm.Bind isImm
                asm.Emit(Mc.setCond (CCmp(LtU, Machine.W64, Reg.R0, Imm 5L)) Reg.R0)
                asm.Emit(Mc.addImm Reg.R0 4)
                asm.Emit(movImmBest Reg.R2 1L)
                asm.Jump(fin)
                asm.Bind fail
                asm.Emit(Mc.zero Reg.R2)
                asm.Bind fin)
        seqList [
            loadAtomTo ctx a Reg.R0
            LabelBlock [
                ("not_fast", seqList [
                    Instr(fastBytes)
                    Br(Cond.CZero Reg.R2, "not_heap", "done")
                ])
                ("not_heap", seqList [
                    jsNotHeap builtins
                    Goto "done"
                ])
                ("done", Nil)
            ]
        ]

    | LowJsOp(JsAnd), [a; b] ->
        // Logical AND: returns a if falsy (value < 5), else b
        seqList [
            loadAtomTo ctx a Reg.R0
            loadAtomTo ctx b Reg.R1
            Instr(Mc.select (CCmp(Machine.Ge, Machine.W64, Reg.R0, Imm 5L)) Reg.R0 Reg.R1 Reg.R0)
        ]

    | LowJsOp(JsOr), [a; b] ->
        // Logical OR: returns a if truthy (value >= 5), else b
        seqList [
            loadAtomTo ctx a Reg.R0
            loadAtomTo ctx b Reg.R1
            Instr(Mc.select (CCmp(Machine.Lt, Machine.W64, Reg.R0, Imm 5L)) Reg.R0 Reg.R1 Reg.R0)
        ]

    | LowJsOp(JsNullCoalesce), [a; b] ->
        // Nullish coalescing: returns a unless a is null(2) or undefined(3)
        // Check: (a == 2 || a == 3) ? b : a
        seqList [
            loadAtomTo ctx a Reg.R0
            loadAtomTo ctx b Reg.R1
            // Check for null (2)
            Instr(Mc.select (CCmp(Machine.Eq, Machine.W64, Reg.R0, Imm 2L)) Reg.R0 Reg.R1 Reg.R0)
            // Check for undefined (3)
            Instr(Mc.select (CCmp(Machine.Eq, Machine.W64, Reg.R0, Imm 3L)) Reg.R0 Reg.R1 Reg.R0)
        ]

    | LowJsOp(JsTypeOf), [a] ->
        match typeofStrings with
        | None ->
            genPrimopWithCallerSaved ctx builtins callerSavedRegs (LowBuiltin "js_typeof") [a]
        | Some strs ->
            let p = freshGuardLabel "typeof"
            let entry = p + "_entry"
            let fallback = p + "_fallback"
            let doneLabel = p + "_done"
            let fastBytes =
                asmBytes (fun asm ->
                    let isHeap = asm.NewLabel()
                    let slow = asm.NewLabel()
                    let retUndef = asm.NewLabel()
                    let retObj = asm.NewLabel()
                    let retBool = asm.NewLabel()
                    let retNum = asm.NewLabel()
                    let retStr = asm.NewLabel()
                    let retFn = asm.NewLabel()
                    let retSym = asm.NewLabel()
                    let fin = asm.NewLabel()
                    asm.Emit(Mc.mov32 Reg.R0 Reg.R0)
                    asm.Emit(Masm.alu And Machine.W64 Reg.R1 Reg.R0 (Imm Value.tagMask))
                    asm.Branch(CCmp(Machine.Eq, Machine.W64, Reg.R1, Imm Value.smiTag), retNum)
                    asm.Branch(CZero Reg.R1, isHeap)
                    asm.Branch(CCmp(Machine.Eq, Machine.W64, Reg.R0, Imm 2L), retObj)
                    asm.Branch(CCmp(Machine.Eq, Machine.W64, Reg.R0, Imm 3L), retUndef)
                    asm.Branch(CCmp(Machine.Eq, Machine.W64, Reg.R0, Imm 4L), retBool)
                    asm.Branch(CCmp(Machine.Eq, Machine.W64, Reg.R0, Imm 5L), retBool)
                    asm.Branch(CCmp(Machine.Eq, Machine.W64, Reg.R1, Imm 6L), retSym)
                    asm.Jump(slow)
                    asm.Bind isHeap
                    asm.Branch(CZero Reg.R0, slow)
                    asm.Emit(Mc.mov Reg.R2 Reg.R0)
                    asm.Emit(Mc.add Reg.R2 heapBaseReg)
                    asm.Branch(CCmp(LtU, Machine.W64, Reg.R2, Rg heapBaseReg), slow)
                    asm.Emit(Mc.lea Reg.R1 Reg.R2 8)
                    asm.Branch(CCmpMem(GtU, Machine.W64, Reg.R1, Context.mem Context.OldGenEnd), slow)
                    asm.Emit(Mc.ld8 Reg.R1 Reg.R2 0)
                    asm.Branch(CCmp(Machine.Eq, Machine.W64, Reg.R1, Imm 0L), retNum)
                    asm.Branch(CCmp(Machine.Eq, Machine.W64, Reg.R1, Imm 1L), retStr)
                    asm.Branch(CCmp(Machine.Eq, Machine.W64, Reg.R1, Imm 3L), retFn)
                    asm.Branch(CCmp(Machine.Eq, Machine.W64, Reg.R1, Imm 4L), retObj)
                    asm.Branch(CCmp(Machine.Eq, Machine.W64, Reg.R1, Imm 5L), retSym)
                    asm.Branch(CCmp(Machine.Eq, Machine.W64, Reg.R1, Imm 6L), retObj)
                    if proxyShapeId = 0L then
                        asm.Jump(slow)
                    else
                        asm.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R1, Imm 2L), slow)
                        asm.Emit(Mc.ld32 Reg.R1 Reg.R2 4)
                        asm.Branch(CCmp(Machine.Eq, Machine.W64, Reg.R1, Imm proxyShapeId), slow)
                        asm.Jump(retObj)
                    let emitRet lbl (bits: int64) =
                        asm.Bind lbl
                        asm.Emit(movImmBest Reg.R0 bits)
                        asm.Emit(movImmBest Reg.R2 1L)
                        asm.Jump(fin)
                    emitRet retUndef strs.Undefined
                    emitRet retObj strs.Object
                    emitRet retBool strs.Boolean
                    emitRet retNum strs.Number
                    emitRet retStr strs.String
                    emitRet retFn strs.Function
                    emitRet retSym strs.Symbol
                    asm.Bind slow
                    asm.Emit(Mc.zero Reg.R2)
                    asm.Bind fin)
            LabelBlock [
                (entry, seqList [
                    loadAtomTo ctx a Reg.R0
                    Instr(fastBytes)
                    Br(Cond.CZero Reg.R2, fallback, doneLabel)
                ])
                (fallback, seqList [
                    genPrimopWithCallerSaved ctx builtins callerSavedRegs (LowBuiltin "js_typeof") [a]
                    Goto doneLabel
                ])
                (doneLabel, Nil)
            ]

    | LowJsOp(jsOp), _ ->
        failwithf "JsOp %A not yet implemented in LowCodeGen" jsOp

    // Exception payload - after ThrowWithUnwind jumps to handler, RAX has the exception value
    | LowBuiltin("get_exn_payload"), _ ->
        // RAX already contains the exception value from ThrowWithUnwind
        seqList []

    // Store exception value to context (for lexical throws before TGoto to handler)
    | LowBuiltin("store_exn_value"), [value] ->
        seqList [
            loadAtomTo ctx value Reg.R0
            storeContextField Context.ExceptionValue Reg.R0  // Context.ExceptionValue
        ]

    // Load and consume exception value from context (handler reads this after
    // throw). Once a catch binding has been materialized, the exception is
    // handled; leaving it in Context.ExceptionValue makes later protected
    // calls/microtasks observe a stale throw.
    | LowBuiltin("load_exn_value"), _ ->
        seqList [
            loadContextField Reg.R0 Context.ExceptionValue  // Context.ExceptionValue
            Instr(Mc.xorR Reg.R1 Reg.R1)
            storeContextField Context.ExceptionValue Reg.R1
        ]

    // Load globalThis from context and canonicalize it in generated code.
    // Must load at runtime (not bake as immediate) since GC can move globalThis.
    // QuoteLang install code can keep this value live across calls that normalize
    // context.GlobalThis internally, so returning the raw forwarded offset can
    // leak stale heap offsets into global properties such as window/self.
    | LowBuiltin("load_global_this"), _ ->
        let disp = 136 - contextSize  // ContextOffsets.GlobalThis=136
        let emit () = asmBytes (fun asm ->
            let checkNonNull = asm.NewLabel()
            let fin = asm.NewLabel()
            asm.Emit(Mc.ld32 Reg.R0 heapBaseReg disp)
            asm.Emit(Masm.alu And Machine.W64 Reg.R2 Reg.R0 (Imm 7L))
            asm.Branch(CNotZero Reg.R2, fin)
            asm.Bind checkNonNull
            asm.Branch(CZero Reg.R0, fin)
            asm.Emit(Masm.alu Add Machine.W64 Reg.R1 Reg.R0 (Rg heapBaseReg))
            asm.Emit(Mc.ld8 Reg.R2 Reg.R1 0)
            asm.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R2, Imm 7L), fin)
            asm.Emit(Mc.ld32 Reg.R0 Reg.R1 4)
            asm.Emit(Mc.st32 heapBaseReg (int32 disp) Reg.R0)
            asm.Jump(checkNonNull)
            asm.Bind fin)
        match RoutineScope.Intern with
        | Some intern -> CallRelative(intern GlobalReceiver (fun () -> seqList [Instr(emit ()); Ret]))
        | None -> Instr(emit ())

    | LowBuiltin("load_array_prototype"), _ ->
        loadContextField Reg.R0 Context.ArrayProtoAddr  // ContextOffsets.ArrayProtoAddr

    | LowBuiltin("load_string_prototype"), _ ->
        loadContextField Reg.R0 Context.StringProtoAddr  // ContextOffsets.StringProtoAddr

    | LowBuiltin("js_string_length_value"), [value] ->
        Instr(asmBytes (fun asm ->
            let checkTag = asm.NewLabel()
            let fwd = asm.NewLabel()
            let strChk = asm.NewLabel()
            let zero = asm.NewLabel()
            let fin = asm.NewLabel()
            asm.Emit(loadAtomToBytes ctx value Reg.R0)
            asm.Branch(CZero Reg.R0, zero)
            asm.Emit(Masm.alu And Machine.W64 Reg.R2 Reg.R0 (Imm 7L))
            asm.Branch(CNotZero Reg.R2, zero)
            asm.Emit(Mc.leax Reg.R0 heapBaseReg Reg.R0 1 0)
            asm.Bind checkTag
            asm.Emit(Mc.ld8 Reg.R2 Reg.R0 0)
            asm.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R2, Imm 7L), strChk)
            asm.Bind fwd
            asm.Emit(Mc.ld32 Reg.R0 Reg.R0 Obj.forwardedRefOffset)
            asm.Emit(Mc.leax Reg.R0 heapBaseReg Reg.R0 1 0)
            asm.Jump(checkTag)
            asm.Bind strChk
            asm.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R2, Imm 1L), zero)
            asm.Emit(Mc.ld32 Reg.R0 Reg.R0 0)
            asm.Emit(Mc.shrImm Reg.R0 8)
            asm.Jump(fin)
            asm.Bind zero
            asm.Emit(Mc.xorR Reg.R0 Reg.R0)
            asm.Bind fin))

    | LowBuiltin("js_string_char_code_at"), [value; index] ->
        Instr(asmBytes (fun asm ->
            let checkTag = asm.NewLabel()
            let fwd = asm.NewLabel()
            let strChk = asm.NewLabel()
            let zero = asm.NewLabel()
            let fin = asm.NewLabel()
            asm.Emit(loadAtomToBytes ctx value Reg.R0)
            asm.Emit(loadAtomToBytes ctx index Reg.R1)
            asm.Branch(CZero Reg.R0, zero)
            asm.Emit(Masm.alu And Machine.W64 Reg.R2 Reg.R0 (Imm 7L))
            asm.Branch(CNotZero Reg.R2, zero)
            asm.Emit(Mc.leax Reg.R0 heapBaseReg Reg.R0 1 0)
            asm.Bind checkTag
            asm.Emit(Mc.ld8 Reg.R2 Reg.R0 0)
            asm.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R2, Imm 7L), strChk)
            asm.Bind fwd
            asm.Emit(Mc.ld32 Reg.R0 Reg.R0 Obj.forwardedRefOffset)
            asm.Emit(Mc.leax Reg.R0 heapBaseReg Reg.R0 1 0)
            asm.Jump(checkTag)
            asm.Bind strChk
            asm.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R2, Imm 1L), zero)
            asm.Emit(Mc.ld32 Reg.R2 Reg.R0 0)
            asm.Emit(Mc.shrImm Reg.R2 8)
            asm.Branch(CCmp(GeU, Machine.W64, Reg.R1, Rg Reg.R2), zero)
            asm.Emit(Mc.leax Reg.R0 Reg.R0 Reg.R1 2 0)
            asm.Emit(Mc.addImm Reg.R0 4)
            asm.Emit(Mc.ld16 Reg.R0 Reg.R0 0)
            asm.Jump(fin)
            asm.Bind zero
            asm.Emit(Mc.xorR Reg.R0 Reg.R0)
            asm.Bind fin))

    // Inline builtins supplied by the installed language pack. A pack emitter
    // that does not handle this argument shape falls through to the ordinary
    // registered-builtin call.
    | LowBuiltin(name), _ when (tryPackInlineBuiltin name).IsSome ->
        let pack = (tryPackInlineBuiltin name).Value
        let emitArgs =
            { Ctx = ctx
              Builtins = builtins
              CallerSavedRegs = callerSavedRegs
              Primop = primop
              Name = name
              Args = args
              EmitPrimop = genPrimopWithCallerSaved ctx builtins callerSavedRegs }
        match pack.Emit emitArgs with
        | Some code -> code
        | None when BuiltinRegistry.isRegistered builtins name || CodegenThread.AotState.IsSome ->
            // In AOT code, as for any other builtin: a call of the external symbol (a runtime
            // module such as NativeBuiltins.compileAot provides it).
            genRegisteredBuiltinCall ctx builtins callerSavedRegs name args
        | None -> failwithf "Invalid primop: %A with %d args" primop (List.length args)

    | LowBuiltin("arr_len_smi"), [arr] ->
        Instr(genArrLenSmiRaw ctx arr)

    | LowBuiltin("arr_get_index"), [arr; index] ->
        Instr(genArrGetIndexRaw ctx arr index)

    | LowBuiltin("method_arr_push"), [arr; value] when BuiltinRegistry.isRegistered builtins "method_arr_push" ->
        genArrPushFastPath ctx builtins callerSavedRegs arr value

    | LowBuiltin("js_get_by_val"), [obj; key] when BuiltinRegistry.isRegistered builtins "js_get_by_val" ->
        genJsGetByValFastPath ctx builtins callerSavedRegs obj key

    | LowBuiltin("js_set_by_val"), [obj; key; value] when BuiltinRegistry.isRegistered builtins "js_set_by_val" ->
        genJsSetByValFastPath ctx builtins callerSavedRegs "js_set_by_val" obj key value

    | LowBuiltin("obj_set_by_val_strict"), [obj; key; value] when BuiltinRegistry.isRegistered builtins "obj_set_by_val_strict" ->
        genJsSetByValFastPath ctx builtins callerSavedRegs "obj_set_by_val_strict" obj key value

    | LowBuiltin (BitwiseBuiltin op as name), [a; b] when BuiltinRegistry.isRegistered builtins name ->
        genJsBitwiseBinaryFastPath ctx builtins callerSavedRegs name op a b

    | LowBuiltin (("js_bitnot" | "to_number_runtime" | "to_numeric") as name), [a]
        when BuiltinRegistry.isRegistered builtins name ->
        genUnarySmiFastPath ctx builtins callerSavedRegs name a

    | LowBuiltin(("fn_call0" | "fn_call1" | "fn_call2" | "fn_call3" | "fn_call4") as name), args
        when CodegenThread.AotState.IsNone && funcTableBaseAddr <> 0L && BuiltinRegistry.isRegistered builtins name ->
        genJsDirectCall ctx builtins callerSavedRegs name args

    // Pre-compiled builtins - look up address or symbolic external name and generate call.
    // Must save/restore caller-saved registers since builtins clobber them.
    // A pre-built RangeError thrower (QuoteLang's Str.create / Str.sub on a bad length) in code
    // for a host that does not define it -- a native runtime, JIT or AOT, without the JS engine:
    // the heap-exhausted handler (UndefinedThrowerReason, aux = the error's index). Neither
    // returns. A JS host registers the throwers, and its calls are unchanged.
    | LowBuiltin(name), [] when isUndefinedPrebuiltThrower builtins name ->
        let index = System.Array.IndexOf(Js.QuoteLang.TypedPtr.PrebuiltRangeError.throwerNames, name)
        seqList [
            Instr(Mc.alignSp ())
            Instr(pushWords [ Imm Js.QuoteLang.TypedPtr.PrebuiltRangeError.UndefinedThrowerReason; Imm (int64 index) ])
            emitHeapExhaustedCall ()
            Instr(Masm.trap 0)
        ]

    | LowBuiltin(name), _ when BuiltinRegistry.isRegistered builtins name || (CodegenThread.AotState.IsSome && not (isHeapRecordConstructorName name)) ->
        genRegisteredBuiltinCall ctx builtins callerSavedRegs name args

    | _ -> failwithf "Invalid primop: %A with %d args" primop (List.length args)

let private genPrimop (ctx: AllocCtx) (builtins: BuiltinRegistry) (primop: Primop) (args: Atom list) : S =
    genPrimopWithCallerSaved ctx builtins None primop args

let private genPrimopEffectOnlyWithCallerSaved
    (ctx: AllocCtx)
    (builtins: BuiltinRegistry)
    (callerSavedRegs: Reg list option)
    (primop: Primop)
    (args: Atom list)
    : S =
    let packEffectOnly =
        match primop with
        | LowBuiltin "__rbt_preempt_poll" when args.IsEmpty -> Some(preemptPoll ctx)
        | LowBuiltin name ->
            tryPackInlineBuiltin name
            |> Option.bind (fun pack ->
                pack.EmitEffectOnly
                    { Ctx = ctx
                      Builtins = builtins
                      CallerSavedRegs = callerSavedRegs
                      Primop = primop
                      Name = name
                      Args = args
                      EmitPrimop = genPrimopWithCallerSaved ctx builtins callerSavedRegs })
        | _ -> None
    match packEffectOnly with
    | Some code -> code
    | None ->
        genPrimopWithCallerSaved ctx builtins callerSavedRegs primop args

/// Fuse a JS comparison feeding CaseTaggedBool directly so the Smi fast path
/// branches to then/else without materializing a tagged boolean or cmp R0, 4.
/// Non-Smi operands fall through to the exact existing inline/slow compare path.
let private tryDirectJsCmpBranch (ctx: AllocCtx) (builtins: BuiltinRegistry) (vr: VReg) (primop: Primop) (args: Atom list) (body: Expr) : BranchTest option =
    match primop, args with
    | LowJsOp(op), [a; b] ->
        let make cc emitFallback =
            match trySmiLit32 a, trySmiLit32 b with
            | Some wa, Some wb ->
                Some(BranchTaggedBool(Lit(if evalSmiCmp cc wa wb then Tag.True else Tag.False)))
            | _ ->
                let struct (load, cond) = smiComparison ctx a b cc
                let checkA = not (knownSmi ctx a)
                let checkB = a <> b && not (knownSmi ctx b)
                if not checkA && not checkB then Some(BranchPackPredicate(load, cond))
                else
                    let fallback = withJsOpSlowPathRootFrame ctx vr primop args body emitFallback
                    Some(BranchJsCmp(load, (if checkA then Reg.R0 else Reg.R1), checkA && checkB, cond, fallback))
        let makeRel smiCC =
            make smiCC (fun () -> genJsRelationalCore ctx builtins a b smiCC true)
        let makeStrict isNe smiCC =
            // null, undefined and booleans have unique immediate representations.
            match a, b with
            | Lit k, other | other, Lit k when k >= Value.nullBits && k <= Tag.True ->
                Some(BranchIntCmp(W32, smiCC, other, Lit k))
            | _ -> make smiCC (fun () -> genJsStrictEqCore ctx builtins isNe a b true)
        match op with
        | JsLt -> makeRel Machine.Lt
        | JsLe -> makeRel Machine.Le
        | JsGt -> makeRel Machine.Gt
        | JsGe -> makeRel Machine.Ge
        | JsStrictEq -> makeStrict false Machine.Eq
        | JsStrictNe -> makeStrict true Machine.Ne
        | JsEq | JsNe ->
            let cc = if op = JsEq then Machine.Eq else Machine.Ne
            match a, b with
            | Lit k, other | other, Lit k when k = Value.nullBits || k = Value.undefinedBits ->
                let load = seqList [loadAtom ctx other; Instr(Mc.andImm Reg.R0 -2)]
                Some(BranchPackPredicate(load, CCmp(cc, Machine.W32, Reg.R0, Imm Value.nullBits)))
            | _ ->
                // For two vregs smiComparison loads a into R0 and b into R1, and
                // the tag guards of BranchJsCmp write only R2 before the fallback.
                let loaded = match a, b with Vreg _, Vreg _ -> true | _ -> false
                make cc (fun () -> looseEqualityFallback ctx builtins a b (cc = Machine.Ne) loaded)
        | _ -> None
    | _ -> None

let private isJsCmpBranchOp = function
    | JsLt | JsLe | JsGt | JsGe | JsStrictEq | JsStrictNe | JsEq | JsNe -> true
    | _ -> false

let private isJsBoolNotPrimop = function
    | LowBuiltin "js_not"
    | LowJsOp JsNot -> true
    | _ -> false

let private isDeadInBranchArms (ctx: AllocCtx) (vr: VReg) (thn: Expr) (els: Expr) =
    not (ctx.ReleaseProtected.Contains vr)
    && canBranchOnFreshPrimResult ctx vr thn els

let private memoryWidth = function
    | W8 -> Machine.W8
    | W16 -> Machine.W16
    | W32 -> Machine.W32
    | W64 -> Machine.W64

let private testOperand ctx atom make =
    match tryAtomInOtherReg ctx atom with
    | Some r -> BranchPackPredicate(Nil, make r)
    | None -> BranchPackPredicate(loadAtom ctx atom, make Reg.R0)

// Loads zero-extend. Narrow the comparison only when that cannot lose
// significant bits of the literal or read beyond the original load.
let private (|MemoryComparison|_|) ctx = function
    | LetLoad(v, w, ptr, LetPrim(t, LowOp(ICmp(cw, ((Eq | Ne) as cc))), [Vreg x; Lit n],
                                CaseRawBool(Vreg y, yes, no)))
        when v = x && t = y && v <> t && ctx.DirectCompareBranchEnabled
             && (cw = W64 || (cw = W32 && ctx.DirectCompareBranchW32Enabled))
             && (match w with
                 | W8 -> n >= 0L && n <= 255L
                 | W16 -> n >= 0L && n <= 65535L
                 | W32 -> cw = W32 || (n >= 0L && n <= 0xffffffffL)
                 | W64 -> cw = W64 && int64 (int32 n) = n)
             && isDeadInBranchArms ctx v yes no && isDeadInBranchArms ctx t yes no ->
        Some(ptr, w, cc, int32 n, yes, no)
    | _ -> None

let private (|MemoryTest|_|) ctx = function
    | LetPrim(addr, LowBuiltin "heap_abs_from_ref", [reference],
              MemoryComparison ctx (Vreg ptr, W8, cc, n, yes, no))
        when ptr = addr && isDeadInBranchArms ctx addr yes no ->
        let cmp = CCmp((if cc = Eq then Machine.Eq else Machine.Ne), Machine.W32, Reg.R2, Imm(int64 n))
        Some(BranchPackPredicate(resolveHeapRef ctx reference true, cmp), yes, no)
    | MemoryComparison ctx (ptr, w, cc, n, yes, no) ->
        let test = testOperand ctx ptr (fun r -> CMemEq((cc = Eq), memoryWidth w, Mem.at r 0, n))
        Some(test, yes, no)
    | _ -> None

// Only independent integer comparisons may be skipped. An arbitrary bitwise
// AND need not operate on booleans, and neither result may escape the test.
let private (|PredicateAnd|_|) ctx = function
    | LetPrim(a, (LowOp(ICmp _ | ICmpU _) as p), args,
        LetPrim(b, (LowOp(ICmp _ | ICmpU _) as q), args2,
            LetPrim(c, LowOp(IAnd _), [Vreg x; Vreg y], CaseRawBool(Vreg z, yes, no))))
        when a = x && b = y && c = z && a <> b && b <> c && a <> c
             && not (List.contains (Vreg a) args2)
             && isDeadInBranchArms ctx a yes no && isDeadInBranchArms ctx b yes no
             && isDeadInBranchArms ctx c yes no ->
        match tryDirectBranchTest ctx p args, tryDirectBranchTest ctx q args2 with
        | Some(BranchIntCmp(W32, LtU, l, Lit hi)), Some(BranchIntCmp(W32, GeU, r, Lit lo))
        | Some(BranchIntCmp(W32, GeU, r, Lit lo)), Some(BranchIntCmp(W32, LtU, l, Lit hi))
            when l = r && uint32 hi >= uint32 lo ->
            // lo <= x < hi iff unsigned (x - lo) < (hi - lo).
            let span = int64 (int32 (uint32 hi - uint32 lo))
            let code = seqList [loadAtom ctx l; Instr(Masm.alu Sub Machine.W32 Reg.R0 Reg.R0 (Imm(int64 (int32 lo))))]
            Some(BranchPackPredicate(code, CCmp(LtU, Machine.W32, Reg.R0, Imm span)), yes, no)
        | Some first, Some second -> Some(BranchAnd(first, second), yes, no)
        | _ -> None
    | _ -> None

let private (|MaskTest|_|) ctx = function
    | LetPrim(m, LowOp(IAnd w), [input; Lit bits], tail)
        when ctx.DirectCompareBranchEnabled &&
             ((w = W32 && ctx.DirectCompareBranchW32Enabled) || (w = W64 && int64 (int32 bits) = bits)) ->
        let test zero =
            testOperand ctx input (fun r -> CTest(zero, memoryWidth w, r, Imm(int64 (int32 bits))))
        match tail with
        | LetPrim(a, LowOp(ICmp(cw, ((Eq | Ne) as cc))), [Vreg x; Lit 0L], CaseRawBool(Vreg z, yes, no))
            when cw = w && m = x && a = z && m <> a
                 && isDeadInBranchArms ctx m yes no && isDeadInBranchArms ctx a yes no ->
            Some(test (cc = Eq), yes, no)
        | PredicateAnd ctx (BranchAnd(BranchIntCmp(cw, ((Machine.Eq | Machine.Ne) as cc), Vreg x, Lit 0L),
                                      (BranchIntCmp(_, _, l, r) as second)), yes, no)
            when cw = w && m = x && l <> Vreg m && r <> Vreg m && isDeadInBranchArms ctx m yes no ->
            Some(BranchAnd(test (cc = Machine.Eq), second), yes, no)
        | _ -> None
    | _ -> None

/// A comparison or negation already yields a boolean. Each extra negation
/// only reverses the edges if it is the sole consumer of the preceding value.
let private tryFusedJsBranch (ctx: AllocCtx) builtins expr =
    let predicate op args =
        match op, args with
        | LowJsOp cmp, [_; _] -> isJsCmpBranchOp cmp
        | _, [_] -> isJsBoolNotPrimop op
        | _ -> false
    match expr with
    | LetPrim(vr, primop, args, body) when ctx.DirectPrimBranchEnabled && predicate primop args ->
        let rec arms v inverted tail =
            match tail with
            | CaseTaggedBool(Vreg c, yes, no) when v = c && isDeadInBranchArms ctx v yes no ->
                if inverted then Some(no, yes) else Some(yes, no)
            | LetPrim(n, op, [Vreg x], rest) when x = v && isJsBoolNotPrimop op && deadSingleResult ctx v rest ->
                arms n (not inverted) rest
            | _ -> None
        match arms vr false body with
        | None -> None
        | Some(yes, no) ->
            let test =
                match args with
                | [a] when knownSmi ctx a ->
                    Some(BranchIntCmp(W32, Machine.Eq, a, Lit Value.smiTag))
                | [a] ->
                    // Immediate falsy values are below true in unsigned word order.
                    // Keep the original call and its root convention for heap values.
                    let fallback =
                        match primop with
                        | LowJsOp _ ->
                            withJsOpSlowPathRootFrame ctx vr primop args body (fun () -> jsNotHeap builtins)
                        | _ ->
                            let saves = callerSavedRegsForPrimop ctx vr primop args body
                            genPrimopWithCallerSaved ctx builtins (Some saves) primop args
                    Some(BranchJsNot(a, fallback))
                | _ -> tryDirectJsCmpBranch ctx builtins vr primop args body
            test |> Option.map (fun test -> test, yes, no)
    | _ -> None

let private tryBranchFromExprWithJs (ctx: AllocCtx) (builtins: BuiltinRegistry) (expr: Expr) =
    match tryBranchFromExpr ctx expr with
    | Some _ as hit -> hit
    | None ->
        let savedKey = SafepointThread.CurrentKey
        try
            noteSafepointNode expr
            tryFusedJsBranch ctx builtins expr
        finally
            SafepointThread.CurrentKey <- savedKey

type private MemoryTransfer =
    | ReadInto of VReg
    | WriteFrom of Atom * VReg option

let private (|AddressAdd|_|) = function
    | LetPrim(dst, LowOp(IAdd W64), [a; b], tail)
    | LetPtrAdd(dst, a, b, tail) -> Some(dst, a, b, tail)
    | _ -> None

/// Consume adjacent, single-use address temporaries only. No load, call,
/// poll or other effect is reordered. A managed store requiring a barrier
/// must keep the ordinary path (the barrier needs the full slot in R0).
let private (|FusedMemory|_|) (ctx: AllocCtx) expr =
    let removable v body = not (isRootReg v) && deadSingleResult ctx v body
    let emit addr baseAtom index scale disp access =
        let memory width transfer body =
            let storesAddress = match transfer with WriteFrom(Vreg v, _) -> v = addr | _ -> false
            if storesAddress || not (removable addr body) then None else
            let mw = memoryWidth width
            let operand atom scratch =
                match tryAtomInOtherReg ctx atom with
                | Some reg -> reg, Nil
                | None -> scratch, loadAtomTo ctx atom scratch
            let bas, baseLoad = operand baseAtom Reg.R0
            let mem, indexLoad, used =
                match index with
                | None -> Mem.at bas disp, Nil, [baseAtom]
                | Some i ->
                    let ix, prep = operand i Reg.R1
                    Mem.idx bas ix scale disp, prep, [baseAtom; i]
            // The index may be the previous instruction's forwarded R0.
            // Capture it before loading a spilled or literal base into R0.
            let code, used =
                match transfer with
                | ReadInto dst ->
                    let loc =
                        if deadSingleResult ctx dst body then InReg Reg.R0
                        elif not (ctx.DoubleFloatVRegs.Contains dst && not ctx.AllocatableFRegs.IsEmpty) && canForwardRaxResult ctx dst body then
                            bindForwardedRax ctx dst
                            InReg Reg.R0
                        else allocate ctx dst
                    match loc with
                    | InFReg dstF when mw = Machine.W64 ->
                        seqList [indexLoad; baseLoad; Instr(Masm.fLoad Machine.Double dstF mem)], used
                    | _ ->
                        let reg = match loc with InReg r -> r | _ -> Reg.R0
                        let save = match loc with InReg _ -> Nil | _ -> storeTo ctx loc
                        seqList [indexLoad; baseLoad; Instr(Masm.load mw false reg mem); save], used
                | WriteFrom(v, result) ->
                    let writeResult =
                        match result with
                        | Some dst when canForwardRaxResult ctx dst body ->
                            bindForwardedRax ctx dst
                            Instr(Mc.zero Reg.R0)
                        | Some dst when not (deadSingleResult ctx dst body) ->
                            match allocate ctx dst with
                            | InReg reg -> Instr(Mc.zero reg)
                            | loc -> seqList [Instr(Mc.zero Reg.R0); storeTo ctx loc]
                        | _ -> Nil
                    match tryAtomInFReg ctx v with
                    | Some srcF when mw = Machine.W64 ->
                        seqList [indexLoad; baseLoad; Instr(Masm.fStore Machine.Double mem srcF); writeResult], v :: used
                    | _ ->
                        let src, valueLoad = operand v Reg.R2
                        seqList [indexLoad; baseLoad; valueLoad; Instr(Masm.store mw mem src); writeResult], v :: used
            Some(code, body, used)
        match access with
        | LetLoad(dst, w, Vreg p, body) when p = addr ->
            memory w (ReadInto dst) body
        | Store(w, (Vreg p as ptr), value, body)
            when p = addr && storeBarrierAfter ctx w ptr value = Nil
                 && (not (ctx.AllocatedCallerSaved.Contains Reg.R2) || (tryAtomInOtherReg ctx value).IsSome || (w = W64 && (tryAtomInFReg ctx value).IsSome)) ->
            memory w (WriteFrom(value, None)) body
        | LetPrim(dst, (LowBuiltin name as op), (Vreg p :: args as operands), body) when p = addr ->
            let fused =
                match BuiltinMetadata.tryRawMemoryAccess name, args with
                | Some(BuiltinMetadata.RawRead w), [] -> memory w (ReadInto dst) body
                | Some(BuiltinMetadata.RawWrite w), [v]
                    when not (ctx.AllocatedCallerSaved.Contains Reg.R2) || (tryAtomInOtherReg ctx v).IsSome || (w = W64 && (tryAtomInFReg ctx v).IsSome) ->
                    memory w (WriteFrom(v, Some dst)) body
                | _ -> None
            if fused.IsSome then setKnownFactsFromPrim ctx dst op operands
            fused
        | _ -> None
    let indexed addr bas ix scale tail =
        match tail with
        | AddressAdd(next, Vreg p, Lit d, access)
        | AddressAdd(next, Lit d, Vreg p, access)
            when p = addr && int64 (int32 d) = d && removable addr access ->
            emit next bas (Some ix) scale (int d) access
        | _ -> emit addr bas (Some ix) scale 0 tail
    let scaled tmp ix scale next =
        match next with
        | AddressAdd(addr, a, b, access) when (a = Vreg tmp || b = Vreg tmp) && a <> b && removable tmp access ->
            indexed addr (if a = Vreg tmp then b else a) ix scale access
        | _ -> None
    match expr with
    | LetPrim(tmp, LowOp(IMul W64), [ix; Lit ((1L | 2L | 4L | 8L) as scale)], next)
    | LetPrim(tmp, LowOp(IMul W64), [Lit ((1L | 2L | 4L | 8L) as scale); ix], next) ->
        scaled tmp ix (int scale) next
    | LetPrim(tmp, LowOp(IShl W64), [ix; Lit n], next) when n >= 0L && n <= 3L ->
        scaled tmp ix (1 <<< int n) next
    | AddressAdd(addr, a, b, tail) ->
        match a, b with
        | _, Lit d when int64 (int32 d) = d -> emit addr a None 1 (int d) tail
        | Lit d, _ when int64 (int32 d) = d -> emit addr b None 1 (int d) tail
        | _ -> indexed addr a b 1 tail
    | _ -> None

/// Process linear LowIR nodes in a tight loop, returning the first non-linear node.
let private compileLinear (ctx: AllocCtx) (builtins: BuiltinRegistry) (acc: ResizeArray<S>) (startExpr: Expr) : LinearTerminal =
    clearKnownYoungHeapRefs ctx
    let mutable current = startExpr
    let mutable running = true
    let mutable terminal = None
    let advance body used =
        releaseDeadAtomUses ctx body used
        current <- body
    let emitPureStep stepExpr =
        match stepExpr with
        | LetAtom(vr, (Vreg src as atom), body) when tryCoalesceCopy ctx vr src ->
            if vr.Kind = ValueKind.Value then recordSmi ctx vr (smiBounds ctx atom)
            advance body [atom]
        | LetAtom(vr, atom, body) ->
            let loc = allocate ctx vr
            setKnownFactsFromAtom ctx vr atom
            match loc with
            | InReg reg -> acc.Add(loadAtomTo ctx atom reg)
            | InFReg dstF -> acc.Add(loadAtomToFReg ctx atom dstF)
            | Stack offset ->
                match tryAtomInFReg ctx atom with
                | Some srcF -> acc.Add(Instr(Masm.fStore Machine.Double (Mem.at framePtr offset) srcF))
                | None ->
                    match tryAtomInOtherReg ctx atom with
                    | Some reg -> acc.Add(spillStore offset reg)
                    | None ->
                        acc.Add(loadAtom ctx atom)
                        acc.Add(storeTo ctx loc)
            | RematConst _ | RematFrameAddr _ -> ()
            advance body [atom]
        | LetPrim(vr, primop, args, body) ->
            let forward =
                match primop, body with
                | LowOp _, _ -> canForwardRaxResult ctx vr body
                | _, LetLoad _ when vr.Kind = ValueKind.RawAddr -> canForwardRaxResult ctx vr body
                | _ -> false
            let loc = if forward then InReg Reg.R0 else allocatePrimResult ctx vr primop args body
            setKnownFactsFromPrim ctx vr primop args
            // A plain ALU result goes straight to its home register.
            match (match loc with InReg home when not forward -> tryAluInto ctx home primop args | _ -> None) with
            | Some code -> acc.Add code
            | None ->
                let callerSaved = callerSavedRegsForPrimop ctx vr primop args body
                acc.Add(withJsOpSlowPathRootFrame ctx vr primop args body (fun () -> genPrimopWithCallerSaved ctx builtins (Some callerSaved) primop args))
                if not (isNonGcPrimop ctx builtins vr primop args) then clearKnownYoungHeapRefs ctx
                if forward then bindForwardedRax ctx vr else acc.Add(storeTo ctx loc)
            advance body args
        | LetLoad(vr, width, ptr, body) ->
            let forward = canForwardRaxResult ctx vr body
            let loc = if forward then InReg Reg.R0 else allocate ctx vr
            setKnownYoungHeapRef ctx vr false
            // Only 32-bit loads can yield compressed heap refs; W8/W16 results
            // (chars, flag bytes) are raw ints and must never be root-marked —
            // a char code ≡ 0 mod 8 aliases a young-space offset and the GC
            // would "evacuate" it (see classifyPrimResult comment).
            acc.Add(loadAtomTo ctx ptr Reg.R0)
            acc.Add(match width with
                    | W8 -> Instr(Mc.ld8 Reg.R0 Reg.R0 0)
                    | W16 -> Instr(Mc.ld16 Reg.R0 Reg.R0 0)
                    | W32 -> Instr(Mc.ld32 Reg.R0 Reg.R0 0)
                    | W64 -> Instr(Mc.ld64 Reg.R0 Reg.R0 0))
            if forward then bindForwardedRax ctx vr else acc.Add(storeTo ctx loc)
            advance body [ptr]
        | LetPtrAdd(vr, ptr, offset, body) ->
            let forward = canForwardRaxResult ctx vr body
            let loc = if forward then InReg Reg.R0 else allocate ctx vr
            setKnownYoungHeapRef ctx vr false
            acc.Add(loadAtomTo ctx ptr Reg.R0)
            match offset with
            | Lit off when tryImm32 off |> Option.isSome ->
                let imm = int32 off
                if imm <> 0 then acc.Add(Instr(Mc.addImm Reg.R0 (int imm)))
            | _ ->
                match tryAtomInOtherReg ctx offset with
                | Some reg -> acc.Add(Instr(Mc.add Reg.R0 reg))
                | None ->
                    acc.Add(loadAtomTo ctx offset Reg.R1)
                    acc.Add(Instr(Mc.add Reg.R0 Reg.R1))
            if forward then bindForwardedRax ctx vr else acc.Add(storeTo ctx loc)
            advance body [ptr; offset]
        // Literal zero denotes the heap base. Its tag check always succeeds.
        | LetHeapLoad(vr, W64, Lit 0L, offset, body) ->
            let loc = allocate ctx vr
            setKnownYoungHeapRef ctx vr false
            acc.Add(seqList [ Instr(Mc.ld64 Reg.R0 heapBaseReg (int offset)); storeTo ctx loc ])
            advance body []
        | LetHeapLoad(vr, width, ptr, offset, body) ->
            let loc = allocate ctx vr
            setKnownYoungHeapRef ctx vr false
            // W32 heap-field loads may be compressed refs; W8/W16 never are.
            let mw = memoryWidth width
            let loadBytes =
                if atomIsKnownFreshHeapRef ctx ptr then
                    asmBytes (fun a ->
                        a.Emit(loadAtomToBytes ctx ptr Reg.R0)
                        if Js.Asm.Target.isX64 () || offset = 0L then
                            a.Emit(Masm.load mw false Reg.R0 (Mem.idx heapBaseReg Reg.R0 1 (int offset)))
                        else
                            a.Emit(Heap.absFromOffsetBytes Reg.R0 Reg.R0)
                            a.Emit(Masm.load mw false Reg.R0 (Mem.at Reg.R0 (int offset))))
                else
                    // Guard invalid heap pointers to avoid hard crashes from unresolved boxed vars.
                    asmBytes (fun a ->
                        let bad = a.NewLabel()
                        let fin = a.NewLabel()
                        a.Emit(loadAtomToBytes ctx ptr Reg.R0)
                        a.Branch(CTest(false, Machine.W64, Reg.R0, Imm Value.tagMask), bad, false)
                        if Js.Asm.Target.isX64 () || offset = 0L then
                            a.Emit(Masm.load mw false Reg.R0 (Mem.idx heapBaseReg Reg.R0 1 (int offset)))
                        else
                            a.Emit(Heap.absFromOffsetBytes Reg.R0 Reg.R0)
                            a.Emit(Masm.load mw false Reg.R0 (Mem.at Reg.R0 (int offset)))
                        a.Jump(fin, false)
                        a.Bind bad
                        a.Emit(loadUndefinedRax ())
                        a.Bind fin)
            acc.Add(seqList [ Instr(loadBytes); storeTo ctx loc ])
            advance body [ptr]
        | other ->
            failwithf "compileLinear emitPureStep unexpected node: %A" other
    let emitCoalescedGroup (group: CoalescedAllocGroup) =
        let callerSaved = callerSavedRegsForAllocation ctx group.HeadBound group.HeadElems group.HeadBody
        clearKnownYoungHeapRefs ctx
        acc.Add(structuredGcCheckForAllocation ctx callerSaved group.TotalBytes)
        let mutable allocIndex = 0
        for step in group.Steps do
            match step with
            | CoalescedSmallArray(vr, elems, allocationBytes, body) ->
                allocIndex <- allocIndex + 1
                let loc = allocate ctx vr
                for code in smallArrayInitCode ctx elems do
                    acc.Add code
                acc.Add(finishInlineHeapAllocCode ctx loc allocationBytes (allocIndex = group.AllocCount))
                setKnownAllocPtr ctx vr false
                setKnownFreshHeapRef ctx vr true
                setKnownYoungHeapRef ctx vr true
                releaseDeadAtomUses ctx body elems
            | CoalescedHeapRecord(vr, record, elems, allocationBytes, body) ->
                allocIndex <- allocIndex + 1
                let loc = allocate ctx vr
                for code in heapRecordInitCode ctx record elems do
                    acc.Add code
                acc.Add(finishInlineHeapAllocCode ctx loc allocationBytes (allocIndex = group.AllocCount))
                setKnownAllocPtr ctx vr false
                setKnownFreshHeapRef ctx vr true
                setKnownYoungHeapRef ctx vr true
                releaseDeadAtomUses ctx body elems
            | CoalescedPureStep(stepExpr, _, _, _) ->
                emitPureStep stepExpr
        current <- group.Tail
    while running do
        noteSafepointNode current
        match tryFusedJsBranch ctx builtins current with
        | Some(test, thn, els) ->
            terminal <- Some(TerminalBranch(test, thn, els))
            running <- false
        | None ->
        match current with
        | MemoryTest ctx (test, yes, no)
        | MaskTest ctx (test, yes, no)
        | PredicateAnd ctx (test, yes, no) ->
            terminal <- Some(TerminalBranch(test, yes, no))
            running <- false
        | FusedMemory ctx (code, body, used) ->
            acc.Add code
            advance body used
        | LetAtom _ ->
            emitPureStep current
        | LetPrim(vr, LowBuiltin("AllocPtr"), [], body) ->
            current <- LetAllocPtr(vr, body)
        | LetPrim(vr, LowBuiltin name, args, body) when isHeapRecordConstructorName name ->
            current <- LetHeapRecord(vr, heapRecord name, args, body)
        | LetPrim(vr, primop, args, CaseTaggedBool(Vreg condVr, thn, els))
            when condVr = vr && canBranchOnFreshPrimResult ctx vr thn els ->
            let body = CaseTaggedBool(Vreg condVr, thn, els)
            match tryDirectBranchTest ctx primop args with
            | Some test when not (primReturnsScalarBool primop) ->
                terminal <- Some(TerminalBranch(test, thn, els))
                running <- false
            | _ when ctx.DirectPrimBranchEnabled && not (primReturnsScalarBool primop) ->
                let callerSaved = callerSavedRegsForPrimop ctx vr primop args body
                acc.Add(withJsOpSlowPathRootFrame ctx vr primop args body (fun () -> genPrimopWithCallerSaved ctx builtins (Some callerSaved) primop args))
                releaseDeadAtomUses ctx body args
                terminal <- Some(TerminalBranch(BranchRaxTaggedBool, thn, els))
                running <- false
            | _ ->
                let loc = allocate ctx vr
                setKnownFactsFromPrim ctx vr primop args
                let callerSaved = callerSavedRegsForPrimop ctx vr primop args body
                acc.Add(withJsOpSlowPathRootFrame ctx vr primop args body (fun () -> genPrimopWithCallerSaved ctx builtins (Some callerSaved) primop args))
                if not (isNonGcPrimop ctx builtins vr primop args) then clearKnownYoungHeapRefs ctx
                acc.Add(storeTo ctx loc)
                advance body args
        | LetPrim(vr, primop, args, CaseRawBool(Vreg condVr, thn, els))
            when condVr = vr && canBranchOnFreshPrimResult ctx vr thn els ->
            let body = CaseRawBool(Vreg condVr, thn, els)
            match tryDirectBranchTest ctx primop args with
            | Some test ->
                terminal <- Some(TerminalBranch(test, thn, els))
                running <- false
            | None when ctx.DirectPrimBranchEnabled ->
                let callerSaved = callerSavedRegsForPrimop ctx vr primop args body
                acc.Add(withJsOpSlowPathRootFrame ctx vr primop args body (fun () -> genPrimopWithCallerSaved ctx builtins (Some callerSaved) primop args))
                releaseDeadAtomUses ctx body args
                terminal <- Some(TerminalBranch(BranchRaxScalarBool, thn, els))
                running <- false
            | None ->
                let loc = allocate ctx vr
                setKnownFactsFromPrim ctx vr primop args
                let callerSaved = callerSavedRegsForPrimop ctx vr primop args body
                acc.Add(withJsOpSlowPathRootFrame ctx vr primop args body (fun () -> genPrimopWithCallerSaved ctx builtins (Some callerSaved) primop args))
                if not (isNonGcPrimop ctx builtins vr primop args) then clearKnownYoungHeapRefs ctx
                acc.Add(storeTo ctx loc)
                advance body args
        | LetPrim(vr, primop, args, body) when canSkipDeadPrimResultStore ctx vr primop body ->
            let callerSaved = callerSavedRegsForBody ctx body
            acc.Add(withJsOpSlowPathRootFrame ctx vr primop args body (fun () -> genPrimopEffectOnlyWithCallerSaved ctx builtins (Some callerSaved) primop args))
            if not (isNonGcPrimop ctx builtins vr primop args) then clearKnownYoungHeapRefs ctx
            advance body args
        | LetPrim _ ->
            emitPureStep current
        | LetLoad _ ->
            emitPureStep current
        | Store(width, ptr, value, body) ->
            acc.Add(loadAtomTo ctx ptr Reg.R0)
            acc.Add(loadAtomTo ctx value Reg.R1)
            acc.Add(match width with
                    | W8 -> Instr(Mc.st8 Reg.R0 0 Reg.R1)
                    | W16 -> Instr(Mc.st16 Reg.R0 0 Reg.R1)
                    | W32 -> Instr(Mc.st32 Reg.R0 0 Reg.R1)
                    | W64 -> Instr(Mc.st64 Reg.R0 0 Reg.R1))
            acc.Add(storeBarrierAfter ctx width ptr value)
            advance body [ptr; value]
        | LetPtrAdd _ ->
            emitPureStep current
        | LetHeapLoad _ ->
            emitPureStep current
        | HeapStore(width, ptr, offset, value, body) ->
            if atomIsKnownFreshHeapRef ctx ptr then
                acc.Add(seqList [
                    loadAtomTo ctx ptr Reg.R0
                    Heap.absFromOffset Reg.R0 Reg.R0
                    if offset <> 0L then Instr(Mc.addImm Reg.R0 (int (int offset))) else Nil
                    loadAtomTo ctx value Reg.R1
                    match width with
                    | W8 -> Instr(Mc.st8 Reg.R0 0 Reg.R1)
                    | W16 -> Instr(Mc.st16 Reg.R0 0 Reg.R1)
                    | W32 -> Instr(Mc.st32 Reg.R0 0 Reg.R1)
                    | W64 -> Instr(Mc.st64 Reg.R0 0 Reg.R1)
                ])
            else
                let storeBytes =
                    asmBytes (fun a ->
                        let fin = a.NewLabel()
                        a.Emit(loadAtomToBytes ctx ptr Reg.R0)
                        a.Branch(CTest(false, Machine.W64, Reg.R0, Imm Value.tagMask), fin, false)
                        a.Emit(Heap.absFromOffsetBytes Reg.R0 Reg.R0)
                        if offset <> 0L then a.Emit(Mc.addImm Reg.R0 (int (int offset)))
                        a.Emit(loadAtomToBytes ctx value Reg.R1)
                        match width with
                        | W8 -> a.Emit(Mc.st8 Reg.R0 0 Reg.R1)
                        | W16 -> a.Emit(Mc.st16 Reg.R0 0 Reg.R1)
                        | W32 -> a.Emit(Mc.st32 Reg.R0 0 Reg.R1)
                        | W64 -> a.Emit(Mc.st64 Reg.R0 0 Reg.R1)
                        a.Bind fin)
                acc.Add(Instr(storeBytes))
            acc.Add(storeBarrierAfter ctx width ptr value)
            advance body [ptr; value]
        | LetStackAlloc(vr, bytes, body) ->
            System.Threading.Interlocked.Increment(&diagStackAllocsEmitted) |> ignore
            let aligned = max 8 ((bytes + 7) &&& ~~~7)
            let baseOff = ctx.StackOffset - aligned + 8
            ctx.StackOffset <- ctx.StackOffset - aligned
            if ctx.RematFrameAddrs.ContainsKey vr then
                ctx.RematFrameAddrs.[vr] <- baseOff
                let loc = RematFrameAddr baseOff
                ctx.VRegLoc.[vr] <- loc
                noteLocBinding ctx loc
            else
                let loc = allocate ctx vr
                match loc with
                | InReg reg ->
                    acc.Add(Instr(Masm.lea reg (Mem.at framePtr baseOff)))
                | Stack offset ->
                    acc.Add(Instr(Masm.lea Reg.R0 (Mem.at framePtr baseOff)))
                    acc.Add(storeRegToStackSlot offset Reg.R0)
                | InFReg _ ->
                    acc.Add(Instr(Masm.lea Reg.R0 (Mem.at framePtr baseOff)))
                    acc.Add(storeTo ctx loc)
                | RematConst _ | RematFrameAddr _ -> ()
            current <- body
        | LetAllocPtr(vr, body) ->
            clearKnownYoungHeapRefs ctx
            setKnownAllocPtr ctx vr true
            setKnownFreshHeapRef ctx vr false
            // GC pre-check: if R12 >= AllocEnd, collect before allocating
            if hasGcTrampoline () then
                let gcPolicy = GcPolicy.current ()
                System.Threading.Interlocked.Increment(&gcCheckCount) |> ignore
                let lblGcCheck = freshGuardLabel "gc_c"
                let lblGcTrig = freshGuardLabel "gc_trig"
                let lblGcOk = freshGuardLabel "gc_ok"
                let stackMap = consumeAllocSafepointStackMap ctx "let-alloc-ptr"
                // Save live caller-saved regs plus RBX, then realign RSP before the reverse P/Invoke.
                let callerSaved = callerSavedRegsForAllocSlowPath ctx vr body
                let saves =
                    [ Instr(Mc.push (Reg.R3 :: callerSaved)) ]
                if not gcPolicy.StressCollect then
                    acc.Add(loadContextField Reg.R1 Context.AllocEnd)  // AllocEnd at ctx offset 8
                acc.Add(LabelBlock [
                    (lblGcCheck,
                     if gcPolicy.StressCollect then Goto lblGcTrig
                     else Br(Cond.CLess(allocPtrReg, Reg.R1), lblGcOk, lblGcTrig))
                    (lblGcTrig, seqList [
                        yield (Context.syncAllocPtr ())  // Write R12 to ctx.AllocPtr so GC sees real frontier
                        yield! saves
                        yield storeRootHomes stackMap
                        yield pushGcBitmapRootFrame stackMap
                        yield Instr(Mc.mov Reg.R3 Reg.SP)
                        yield Instr(Mc.mov (Js.Asm.Abi.arg 0) framePtr)
                        yield Instr(Mc.mov (Js.Asm.Abi.arg 1) Reg.R3)
                        yield Instr(Mc.alignSp ())
                        yield emitGcTrampolineCall ()
                        yield maybeSafepointMark stackMap
                        yield Instr(Mc.mov Reg.SP Reg.R3)
                        yield popGcBitmapRootFrame stackMap
                        yield Instr(Mc.pop (Reg.R3 :: callerSaved))
                        yield reloadRootHomes stackMap
                        yield (Context.reloadAllocPtr ())  // Reload R12 after GC
                        yield Goto lblGcOk
                    ])
                    (lblGcOk, Nil)
                ])
            // CRITICAL: Do NOT leave vr as InReg allocPtrReg (R12).
            // R12 is the bump allocator pointer and changes with every subsequent
            // allocation. If vr is used after another allocation (e.g., nested new),
            // R12 will have advanced and vr would read the wrong value.
            // Instead, copy R12 to a properly allocated location immediately.
            let loc = allocate ctx vr
            match loc with
            | InReg reg -> acc.Add(Instr(Mc.mov reg allocPtrReg))
            | Stack offset -> acc.Add(Instr(Mc.mov Reg.R0 allocPtrReg)); acc.Add(storeRegToStackSlot offset Reg.R0)
            | InFReg _ | RematConst _ | RematFrameAddr _ ->
                acc.Add(Instr(Mc.mov Reg.R0 allocPtrReg)); acc.Add(storeTo ctx loc)
            current <- body
        | SetAllocPtr(value, body) ->
            acc.Add(loadAtomTo ctx value allocPtrReg)
            // Also write R12 to context so callers that reload from context
            // (e.g. after builtin calls) see the updated allocPtr.
            acc.Add((Context.syncAllocPtr ()))
            advance body [value]
        | LetFuncAddr(vr, funcName, body) ->
            let loc = allocate ctx vr
            acc.Add(Js.Asm.StructuredAsm.LeaLabel(Reg.R0, funcName))
            acc.Add(storeTo ctx loc)
            current <- body
        | LetArgCount(vr, body) ->
            let loc = allocate ctx vr
            acc.Add(Frame.loadArgCount Reg.R0)
            acc.Add(storeTo ctx loc)
            current <- body
        | LetArgsBase(vr, body) ->
            let loc = allocate ctx vr
            // lea RAX, [RBP+32]
            acc.Add(Instr(Masm.alu Add Machine.W64 Reg.R0 framePtr (Imm(int64 32))))
            acc.Add(storeTo ctx loc)
            current <- body
        | LetJsNewArray(vr, elems, body) ->
            if elems.Length < smallArrayLengthSentinel then
                match collectCoalescedHeapAllocGroup current with
                | Some group -> emitCoalescedGroup group
                | None -> failwith "unreachable small-array group"
            else
                clearKnownYoungHeapRefs ctx
                let loc = allocate ctx vr
                setKnownAllocPtr ctx vr false
                setKnownFreshHeapRef ctx vr true
                setKnownYoungHeapRef ctx vr false
                let elementBase =
                    if elems.Length >= smallArrayLengthSentinel then
                        int Js.QuoteLang.TypedPtr.Offsets.LargeArrayData
                    else
                        int Js.QuoteLang.TypedPtr.Offsets.ArrayData
                let savedFRegs = liveFRegsForCall ctx true vr body
                let fpSaveBytes, fpSaveS = saveFRegsToStack savedFRegs
                if fpSaveBytes > 0 then acc.Add(fpSaveS)
                acc.Add(genPrimop ctx builtins (LowBuiltin "arr_alloc") [smiLit elems.Length])
                if fpSaveBytes > 0 then acc.Add(restoreFRegsFromStack fpSaveBytes savedFRegs)
                acc.Add(storeTo ctx loc)
                acc.Add(seqList [
                    loadAtomTo ctx (Vreg vr) Reg.R0
                    Heap.absFromOffset Reg.R0 Reg.R0
                ])
                for i = 0 to elems.Length - 1 do
                    acc.Add(seqList [
                        loadAtomTo ctx elems.[i] Reg.R1
                        Instr(Mc.st32 Reg.R0 (elementBase + i * 4) Reg.R1)
                    ])
                let gcPolicy = GcPolicy.current ()
                if gcPolicy.LargeAlloc = OldGenOverflow
                   && gcPolicy.WriteBarrier <> NoBarrier
                   && elems.Length > 0
                   && List.exists (function Lit _ -> false | _ -> true) elems then
                    let lastOff = elementBase + (elems.Length - 1) * 4
                    acc.Add(Instr(Barrier.markRangeBytes Reg.R0 elementBase lastOff))
                advance body elems
        | LetHeapRecord _ ->
            match collectCoalescedHeapAllocGroup current with
            | Some group -> emitCoalescedGroup group
            | None -> failwith "unreachable heap-record group"
        | Call(vr, funcName, args, body) ->
            let maySafepoint = directCallMaySafepoint ctx funcName
            let callRootFrame =
                tryBuildCallRootFrame
                    ctx
                    maySafepoint
                    ("call:" + funcName)
                    vr
                    body
                    (directCallExtraRootAtoms ctx funcName args)
            let allocatedCallerSaved = callerSavedRegsForCallWithRootFrame ctx callRootFrame.IsSome vr body
            let reserve =
                outgoingWordsBytes
                    (callRootFrameBytes callRootFrame + Js.Asm.Abi.pushSize allocatedCallerSaved.Length)
                    args.Length
            callRootFrame |> Option.iter (fun map ->
                acc.Add(storeRootHomes map)
                acc.Add(pushGcBitmapRootFrame map))
            acc.Add(Instr(Mc.push allocatedCallerSaved))
            acc.Add(reserveOutgoing reserve)
            for i, arg in List.indexed args do
                acc.Add(storeOutgoingAtom ctx Reg.R1 i arg)
            acc.Add(CallLabel funcName)
            acc.Add(maybeCallSafepointMark ctx maySafepoint callRootFrame)
            acc.Add(releaseOutgoing reserve)
            acc.Add(Instr(Mc.pop allocatedCallerSaved))
            callRootFrame |> Option.iter (fun map ->
                acc.Add(popGcBitmapRootFrame map)
                acc.Add(reloadRootHomes map))
            if maySafepoint then
                clearKnownYoungHeapRefs ctx
                acc.Add((Context.reloadAllocPtr ()))
            acc.Add(storeTo ctx (callResultHome ctx vr body args))
            current <- body
        | CallIndirect(vr, addr, args, body) ->
            let callRootFrame = tryBuildCallRootFrame ctx true "call_indirect" vr body (addr :: args)
            let allocatedCallerSaved = callerSavedRegsForCallWithRootFrame ctx callRootFrame.IsSome vr body
            // Load the target last: argument stores need no target spill.
            let reserve =
                outgoingWordsBytes
                    (callRootFrameBytes callRootFrame + Js.Asm.Abi.pushSize allocatedCallerSaved.Length)
                    args.Length
            callRootFrame |> Option.iter (fun map ->
                acc.Add(storeRootHomes map)
                acc.Add(pushGcBitmapRootFrame map))
            acc.Add(Instr(Mc.push allocatedCallerSaved))
            acc.Add(reserveOutgoing reserve)
            for i, arg in List.indexed args do
                acc.Add(storeOutgoingAtom ctx Reg.R1 i arg)
            acc.Add(loadCallTargetTo ctx addr Reg.R0)
            if indirectCallGuardStart < indirectCallGuardEnd then
                let chkHi = freshGuardLabel "join_K_calli_chk_hi"
                let okLbl = freshGuardLabel "join_K_calli_ok"
                let okCallLbl = freshGuardLabel "join_K_calli_ok_call"
                let badLbl = freshGuardLabel "join_K_calli_bad"
                let contLbl = freshGuardLabel "join_K_calli_cont"
                acc.Add(Instr(Mc.movImmFixed Reg.R2 (uint64 indirectCallGuardStart)))
                acc.Add(Br(Cond.CBelow(Reg.R0, Reg.R2), badLbl, chkHi))
                acc.Add(LabelBlock [
                    (chkHi, seqList [
                        Instr(Mc.movImmFixed Reg.R2 (uint64 indirectCallGuardEnd))
                        Br(Cond.CBelow(Reg.R0, Reg.R2), okLbl, badLbl)
                    ])
                    (badLbl, seqList [
                        if typeErrorThrowAddr <> 0L then
                            seqList [
                                Instr(Mc.movImmFixed Reg.R2 typeErrorDiagPropHashAddr)
                                Instr(Mc.movImmFixed Reg.R1 0UL)
                                Instr(Mc.st64 Reg.R2 0 Reg.R1)
                                Instr(Mc.movImmFixed Reg.R2 typeErrorDiagReasonAddr)
                                Instr(Mc.movImmFixed Reg.R1 2UL)
                                Instr(Mc.st64 Reg.R2 0 Reg.R1)
                                Instr(Mc.movImmFixed Reg.R2 typeErrorDiagAuxAddr)
                                Instr(Mc.st64 Reg.R2 0 Reg.R0)
                                CallAddr typeErrorThrowAddr
                            ]
                        else Instr(Mc.movImmFixed Reg.R0 3UL)
                    ])
                    (freshGuardLabel "join_K_calli_bad_fb", seqList [
                        Instr(Mc.movImmFixed Reg.R0 3UL)
                        Goto contLbl
                    ])
                    // Range guard passed — target is in JIT region, skip redundant validator
                    (okLbl, Goto okCallLbl)
                    (okCallLbl, seqList [
                        Instr(Mc.callReg Reg.R0)
                        maybeCallSafepointMark ctx true callRootFrame
                        Goto contLbl
                    ])
                    (contLbl, Nil)
                    ])
            else
                let okLbl = freshGuardLabel "join_K_calli_noguard_ok"
                let badLbl = freshGuardLabel "join_K_calli_noguard_bad"
                let contLbl = freshGuardLabel "join_K_calli_noguard_cont"
                // Inline null check instead of calling managed validator (avoids stack alignment issues)
                acc.Add(Br(Cond.CNotZero(Reg.R0), okLbl, badLbl))
                acc.Add(LabelBlock [
                    (badLbl, seqList [
                        if typeErrorThrowAddr <> 0L then
                            seqList [
                                Instr(Mc.movImmFixed Reg.R2 typeErrorDiagPropHashAddr)
                                Instr(Mc.movImmFixed Reg.R1 0UL)
                                Instr(Mc.st64 Reg.R2 0 Reg.R1)
                                Instr(Mc.movImmFixed Reg.R2 typeErrorDiagReasonAddr)
                                Instr(Mc.movImmFixed Reg.R1 2UL)
                                Instr(Mc.st64 Reg.R2 0 Reg.R1)
                                Instr(Mc.movImmFixed Reg.R2 typeErrorDiagAuxAddr)
                                Instr(Mc.st64 Reg.R2 0 Reg.R0)
                                CallAddr typeErrorThrowAddr
                            ]
                        else Instr(Mc.movImmFixed Reg.R0 3UL)
                    ])
                    (freshGuardLabel "join_K_calli_noguard_bad_fb", seqList [
                        Instr(Mc.movImmFixed Reg.R0 3UL)
                        Goto contLbl
                    ])
                    (okLbl, seqList [
                        Instr(Mc.callReg Reg.R0)
                        maybeCallSafepointMark ctx true callRootFrame
                        Goto contLbl
                    ])
                    (contLbl, Nil)
                ])
            acc.Add(releaseOutgoing reserve)
            acc.Add(Instr(Mc.pop allocatedCallerSaved))
            callRootFrame |> Option.iter (fun map ->
                acc.Add(popGcBitmapRootFrame map)
                acc.Add(reloadRootHomes map))
            acc.Add((Context.reloadAllocPtr ()))
            clearKnownYoungHeapRefs ctx
            acc.Add(storeTo ctx (callResultHome ctx vr body (addr :: args)))
            current <- body
        | CallDirect(vr, addr, args, body) ->
            emitNativeCall ctx vr addr args body acc.Add
            clearKnownYoungHeapRefs ctx
            acc.Add(storeTo ctx (callResultHome ctx vr body args))
            current <- body
        | JsCall(vr, funcName, thisArg, args, body) ->
            let callRootFrame =
                tryBuildCallRootFrame
                    ctx
                    (directCallMaySafepoint ctx funcName)
                    ("jscall:" + funcName)
                    vr
                    body
                    (jsCallExtraRootAtoms ctx funcName thisArg args)
            let allocatedCallerSaved = callerSavedRegsForCallWithRootFrame ctx callRootFrame.IsSome vr body
            let argCount = List.length args
            // Words: this, argCount, the arguments (the callee's Frame.thisSlot...).
            let reserve =
                outgoingWordsBytes
                    (callRootFrameBytes callRootFrame + Js.Asm.Abi.pushSize allocatedCallerSaved.Length)
                    (argCount + 2)
            callRootFrame |> Option.iter (fun map ->
                acc.Add(storeRootHomes map)
                acc.Add(pushGcBitmapRootFrame map))
            acc.Add(Instr(Mc.push allocatedCallerSaved))
            acc.Add(reserveOutgoing reserve)
            for i, arg in List.indexed args do
                acc.Add(storeOutgoingAtom ctx Reg.R0 (i + 2) arg)
            acc.Add(Instr(movImmBest Reg.R0 (int64 argCount)))
            acc.Add(storeOutgoingWord 1 Reg.R0)
            acc.Add(storeOutgoingAtom ctx Reg.R0 0 thisArg)
            acc.Add(CallLabel funcName)
            acc.Add(maybeCallSafepointMark ctx (directCallMaySafepoint ctx funcName) callRootFrame)
            acc.Add(releaseOutgoing reserve)
            acc.Add(Instr(Mc.pop allocatedCallerSaved))
            callRootFrame |> Option.iter (fun map ->
                acc.Add(popGcBitmapRootFrame map)
                acc.Add(reloadRootHomes map))
            acc.Add((Context.reloadAllocPtr ()))
            if directCallMaySafepoint ctx funcName then clearKnownYoungHeapRefs ctx
            acc.Add(storeTo ctx (callResultHome ctx vr body (thisArg :: args)))
            current <- body
        | JsCallIndirect(vr, addr, thisArg, args, body) ->
            let callRootFrame = tryBuildCallRootFrame ctx true "jscall_indirect" vr body (addr :: thisArg :: args)
            let allocatedCallerSaved = callerSavedRegsForCallWithRootFrame ctx callRootFrame.IsSome vr body
            let argCount = List.length args
            let reserve =
                outgoingWordsBytes
                    (callRootFrameBytes callRootFrame + Js.Asm.Abi.pushSize allocatedCallerSaved.Length)
                    (argCount + 2)
            callRootFrame |> Option.iter (fun map ->
                acc.Add(storeRootHomes map)
                acc.Add(pushGcBitmapRootFrame map))
            acc.Add(Instr(Mc.push allocatedCallerSaved))
            acc.Add(reserveOutgoing reserve)
            for i, arg in List.indexed args do
                acc.Add(storeOutgoingAtom ctx Reg.R0 (i + 2) arg)
            acc.Add(Instr(movImmBest Reg.R0 (int64 argCount)))
            acc.Add(storeOutgoingWord 1 Reg.R0)
            acc.Add(storeOutgoingAtom ctx Reg.R0 0 thisArg)
            acc.Add(loadCallTargetTo ctx addr Reg.R1)
            if indirectCallGuardStart < indirectCallGuardEnd then
                let chkHi = freshGuardLabel "join_K_jscalli_chk_hi"
                let okLbl = freshGuardLabel "join_K_jscalli_ok"
                let okCallLbl = freshGuardLabel "join_K_jscalli_ok_call"
                let badLbl = freshGuardLabel "join_K_jscalli_bad"
                let contLbl = freshGuardLabel "join_K_jscalli_cont"
                acc.Add(Instr(Mc.movImmFixed Reg.R2 (uint64 indirectCallGuardStart)))
                acc.Add(Br(Cond.CBelow(Reg.R1, Reg.R2), badLbl, chkHi))
                acc.Add(LabelBlock [
                    (chkHi, seqList [
                        Instr(Mc.movImmFixed Reg.R2 (uint64 indirectCallGuardEnd))
                        Br(Cond.CBelow(Reg.R1, Reg.R2), okLbl, badLbl)
                    ])
                    (badLbl, seqList [
                        if typeErrorThrowAddr <> 0L then
                            seqList [
                                Instr(Mc.movImmFixed Reg.R2 typeErrorDiagPropHashAddr)
                                Instr(Mc.movImmFixed Reg.R0 0UL)
                                Instr(Mc.st64 Reg.R2 0 Reg.R0)
                                Instr(Mc.movImmFixed Reg.R2 typeErrorDiagReasonAddr)
                                Instr(Mc.movImmFixed Reg.R0 2UL)
                                Instr(Mc.st64 Reg.R2 0 Reg.R0)
                                Instr(Mc.movImmFixed Reg.R2 typeErrorDiagAuxAddr)
                                Instr(Mc.st64 Reg.R2 0 Reg.R1)
                                CallAddr typeErrorThrowAddr
                            ]
                        else Instr(Mc.movImmFixed Reg.R0 3UL)
                    ])
                    (freshGuardLabel "join_K_jscalli_bad_fb", seqList [
                        Instr(Mc.movImmFixed Reg.R0 3UL)
                        Goto contLbl
                    ])
                    // Range guard passed — target is in JIT region, skip redundant validator
                    (okLbl, Goto okCallLbl)
                    (okCallLbl, seqList [
                        Instr(Mc.callReg Reg.R1)
                        maybeCallSafepointMark ctx true callRootFrame
                        Goto contLbl
                    ])
                    (contLbl, Nil)
                    ])
            else
                let okLbl = freshGuardLabel "join_K_jscalli_noguard_ok"
                let badLbl = freshGuardLabel "join_K_jscalli_noguard_bad"
                let contLbl = freshGuardLabel "join_K_jscalli_noguard_cont"
                // Inline null check instead of calling managed validator
                acc.Add(Br(Cond.CNotZero(Reg.R1), okLbl, badLbl))
                acc.Add(LabelBlock [
                    (badLbl, seqList [
                        if typeErrorThrowAddr <> 0L then
                            seqList [
                                Instr(Mc.movImmFixed Reg.R2 typeErrorDiagPropHashAddr)
                                Instr(Mc.movImmFixed Reg.R0 0UL)
                                Instr(Mc.st64 Reg.R2 0 Reg.R0)
                                Instr(Mc.movImmFixed Reg.R2 typeErrorDiagReasonAddr)
                                Instr(Mc.movImmFixed Reg.R0 2UL)
                                Instr(Mc.st64 Reg.R2 0 Reg.R0)
                                Instr(Mc.movImmFixed Reg.R2 typeErrorDiagAuxAddr)
                                Instr(Mc.st64 Reg.R2 0 Reg.R1)
                                CallAddr typeErrorThrowAddr
                            ]
                        else Instr(Mc.movImmFixed Reg.R0 3UL)
                    ])
                    (freshGuardLabel "join_K_jscalli_noguard_bad_fb", seqList [
                        Instr(Mc.movImmFixed Reg.R0 3UL)
                        Goto contLbl
                    ])
                    (okLbl, seqList [
                        Instr(Mc.callReg Reg.R1)
                        maybeCallSafepointMark ctx true callRootFrame
                        Goto contLbl
                    ])
                    (contLbl, Nil)
                ])
            acc.Add(releaseOutgoing reserve)
            acc.Add(Instr(Mc.pop allocatedCallerSaved))
            callRootFrame |> Option.iter (fun map ->
                acc.Add(popGcBitmapRootFrame map)
                acc.Add(reloadRootHomes map))
            acc.Add((Context.reloadAllocPtr ()))
            clearKnownYoungHeapRefs ctx
            acc.Add(storeTo ctx (callResultHome ctx vr body (addr :: thisArg :: args)))
            current <- body
        | PopCatch(body) ->
            let exnChainOffset = Context.ExceptionHandlerChain
            ignore exnChainOffset
            acc.Add(seqList (
                unlinkCatchFrame ()                                  // unlink and pop the catch frame
                @ (unlinkCatchRootFrame ())                          // the try's root frame
                @ [ Instr(Mc.adjustSp (catchSavedRegsBytes ())) ])) // saved regs
            current <- body
        | _ ->
            running <- false
    match terminal with
    | Some term -> term
    | None -> TerminalExpr current

let private structuredSequence (acc: ResizeArray<S>) =
    // Build Seq chain iteratively (right to left) - avoids seqList + Seq.toList overhead
    if acc.Count = 0 then Nil
    elif acc.Count = 1 then acc.[0]
    else
        let mutable result = acc.[acc.Count - 1]
        for i = acc.Count - 2 downto 0 do
            match acc.[i] with
            | Nil -> ()
            | s -> result <- Seq(s, result)
        result

/// Shared per-(arch, proxyShapeId) IC-get fast path leaf body.
/// Inputs: R0 = receiver JS value, R1 = icDataAddr.
/// Outputs: R2 = 0 (hit, value in R0), 1 (slow, R1 = getter or zero).
let private icGetFastLeafCache =
    System.Collections.Concurrent.ConcurrentDictionary<Js.Asm.Target.Arch * int64, Lazy<byte[]>>()

let private icGetFastLeaf (pShapeId: int64) : byte[] =
    icGetFastLeafCache.GetOrAdd(
        (Js.Asm.Target.current, pShapeId),
        fun (arch, psid) ->
            lazy (
                asmBytes (fun a ->
                    let _ = arch
                    let slow = a.NewLabel()
                    let getter = a.NewLabel()
                    let ownGetter = a.NewLabel()
                    let hit = a.NewLabel()
                    let inhSlow = a.NewLabel()
                    let inherited = a.NewLabel()
                    let inhDyn = a.NewLabel()
                    let validDyn = a.NewLabel()
                    let ownDyn = a.NewLabel()
                    let nonObject = a.NewLabel()
                    let entryLabels = Array.init 4 (fun _ -> a.NewLabel())
                    let entry0ShapeMiss = a.NewLabel()
                    let megaCheck = a.NewLabel()
                    let loadSlot () =
                        a.Emit(Mc.ld32 Reg.R0 Reg.R0 IcLayout.objSlots)
                        a.Emit(Mc.add Reg.R0 heapBaseReg)
                        a.Emit(Masm.load Machine.W32 false Reg.R0 (Mem.idx Reg.R0 Reg.R1 1 IcLayout.slotFromEnd))
                    // Keep the first own-data hit contiguous through the return.
                    // Nearby exits let its guards use short branches even though
                    // the polymorphic, array and getter paths are much larger.
                    let earlyMiss = a.NewLabel()
                    let otherKind = a.NewLabel()
                    a.Branch(CZero Reg.R0, earlyMiss, false)
                    a.Branch(CTest(false, Machine.W64, Reg.R0, Imm 7L), earlyMiss, false)
                    a.Emit(Mc.add Reg.R0 heapBaseReg)
                    let header = a.NewLabel()
                    a.Bind header
                    a.Branch(CMemEq(false, Machine.W8, Mem.at Reg.R0 0, 2), otherKind, false)
                    // R2 holds the receiver shape across the proxy guard and all shape
                    // misses. All four shape words are in the fixed slot, but even a
                    // matching word can be stale: check count before using its payload.
                    a.Emit(Mc.ld32 Reg.R2 Reg.R0 IcLayout.objShape)
                    for entry in 0 .. 3 do
                        let nonOwnLbl = a.NewLabel()
                        let ownOther = a.NewLabel()
                        let nextLbl = if entry < 3 then entryLabels.[entry + 1] else megaCheck
                        let inhNextLbl = if entry < 3 then a.NewLabel() else slow
                        a.Bind entryLabels.[entry]
                        if entry = 0 then
                            a.Branch(CCmpMem(Machine.Ne, Machine.W32, Reg.R2, Mem.at Reg.R1 (IcLayout.entryShapeOffset entry)), entry0ShapeMiss)
                            a.Branch(CMemEq(true, Machine.W32, Mem.at Reg.R1 IcLayout.entryCount, 0), earlyMiss, false)
                        else
                            a.Branch(CCmpMem(Machine.Ne, Machine.W32, Reg.R2, Mem.at Reg.R1 (IcLayout.entryShapeOffset entry)), nextLbl)
                            a.Emit(Mc.ld32 Reg.R2 Reg.R1 IcLayout.entryCount)
                            a.Branch(CCmp(Machine.Le, Machine.W32, Reg.R2, Imm(int64 entry)), slow)
                        a.Emit(Mc.ld32 Reg.R2 Reg.R1 (IcLayout.entryProtoOffset entry))
                        a.Branch(CNotZero Reg.R2, nonOwnLbl, false)
                        a.Emit(Mc.ld32 Reg.R1 Reg.R1 (IcLayout.entryByteOffset entry))
                        loadSlot ()
                        // The own-data guard already left the hit code (0) in R2.
                        if entry = 0 then
                            a.Branch(CCmp(Machine.Eq, Machine.W32, Reg.R0, Imm 7L), earlyMiss, false)
                            a.Emit(Masm.ret ())
                            a.Bind earlyMiss
                            a.Jump(slow)
                            a.Bind otherKind
                            a.Jump(nonObject)
                            a.Bind entry0ShapeMiss
                            // When Entry0 holds an own-dynmap guard (e.g. globalThis), shape drift
                            // should still probe ownDyn instead of falling straight through to slow.
                            a.Branch(CMemEq(false, Machine.W32, Mem.at Reg.R1 (IcLayout.entryProtoOffset 0), IcLayout.ownDynMapGuardId), entryLabels.[1])
                            a.Branch(CMemEq(true, Machine.W32, Mem.at Reg.R1 IcLayout.entryCount, 0), entryLabels.[1])
                            a.Jump(ownDyn)
                        else
                            a.Branch(CCmp(Machine.Eq, Machine.W32, Reg.R0, Imm 7L), slow)
                            a.Emit(Masm.ret ())
                        a.Bind nonOwnLbl
                        // Inherited guards are negative, both own guard ids positive.
                        a.Branch(CCmp(Machine.Ge, Machine.W32, Reg.R2, Imm 0L), ownOther)
                        // R1 stays the IC slot, so a prototype miss needs no stack.
                        a.Emit(Mc.ld32 Reg.R2 Reg.R0 IcLayout.objSlots)
                        a.Branch(CZero Reg.R2, inhNextLbl)
                        a.Emit(Mc.add Reg.R2 heapBaseReg)
                        a.Emit(Mc.ld32 Reg.R2 Reg.R2 4)
                        a.Branch(CCmpMem(Machine.Ne, Machine.W32, Reg.R2, Mem.at Reg.R1 (IcLayout.entryProto32Offset entry)), inhNextLbl)
                        // An empty cached prototype never matches.
                        a.Branch(CZero Reg.R2, inhNextLbl)
                        // Only the prototype comparison can resume probing.
                        // Later entries bias the slot once and share the remaining
                        // checks, which entry 0 falls into.
                        if entry > 0 then
                            a.Emit(Mc.addImm Reg.R1 (entry * IcLayout.entrySize))
                            a.Jump(inherited)
                        else
                            a.Bind inherited
                            a.Branch(CMemEq(false, Machine.W32, Mem.at Reg.R0 IcLayout.objDynMapRef, 0), inhDyn)
                            a.Bind validDyn
                            a.Emit(Mc.ld32 Reg.R2 Reg.R1 (IcLayout.entryProtoOffset 0))
                            a.Emit(Mc.andImm Reg.R2 IcLayout.inheritedCellMask)
                            a.Branch(CZero Reg.R2, slow)
                            a.Emit(Context.loadFieldBytes Reg.R0 IcLayout.validityCellBaseOffset)
                            a.Branch(CMemEq(true, Machine.W32, Mem.idx Reg.R0 Reg.R2 1 0, 0), slow)
                            a.Emit(Mc.ld32 Reg.R2 Reg.R1 (IcLayout.entryProtoOffset 0))
                            a.Emit(Mc.ld32 Reg.R0 Reg.R1 (IcLayout.entryByteOffset 0))
                            a.Branch(CTest(false, Machine.W32, Reg.R2, Imm(int64 IcLayout.inheritedAccessorFlag)), getter)
                            a.Emit(Mc.zero Reg.R2)
                            a.Emit(Masm.ret ())
                        a.Bind ownOther
                        if entry = 0 then
                            a.Branch(CCmp(Machine.Eq, Machine.W32, Reg.R2, Imm(int64 IcLayout.ownDynMapGuardId)), ownDyn)
                        a.Branch(CCmp(Machine.Ne, Machine.W32, Reg.R2, Imm(int64 IcLayout.ownAccessorGuardId)), slow)
                        a.Emit(Mc.ld32 Reg.R1 Reg.R1 (IcLayout.entryByteOffset entry))
                        a.Jump(ownGetter)
                        if entry < 3 then
                            // A shape match with a different prototype consumed R2.
                            // Resume probing with the original shape.
                            a.Bind inhNextLbl
                            a.Emit(Mc.ld32 Reg.R2 Reg.R0 IcLayout.objShape)
                    // Global megamorphic own-data cache probe (state = 3 only).
                    a.Bind megaCheck
                    a.Branch(CMemEq(false, Machine.W32, Mem.at Reg.R1 IcLayout.state, 3), slow)
                    a.Emit(Mc.push [Reg.R0])
                    a.Emit(Mc.ld64 Reg.R0 Reg.R1 IcLayout.propHashOffset)
                    a.Emit(Mc.mov Reg.R1 Reg.R2)
                    a.Emit(Mc.shrImm Reg.R1 8)
                    a.Emit(Mc.xorR Reg.R1 Reg.R0)
                    a.Emit(Mc.andImm Reg.R1 IcLayout.megaPropCacheMask)
                    a.Emit(Mc.shlImm Reg.R1 4)
                    a.Emit(Context.loadFieldBytes Reg.R2 Context.ShapeTransitionBucketsBase)
                    a.Branch(CZero Reg.R2, inhSlow)
                    a.Emit(Mc.add Reg.R1 Reg.R2)
                    a.Emit(Mc.addImm Reg.R1 IcLayout.megaPropCacheOffset)
                    a.Branch(CCmpMem(Machine.Ne, Machine.W64, Reg.R0, Mem.at Reg.R1 8), inhSlow)
                    a.Emit(Mc.pop [Reg.R0])
                    a.Emit(Mc.ld32 Reg.R2 Reg.R0 IcLayout.objShape)
                    a.Branch(CCmpMem(Machine.Ne, Machine.W32, Reg.R2, Mem.at Reg.R1 0), slow)
                    a.Emit(Mc.ld32 Reg.R1 Reg.R1 4)
                    loadSlot ()
                    a.Branch(CCmp(Machine.Eq, Machine.W32, Reg.R0, Imm 7L), slow)
                    a.Emit(Mc.zero Reg.R2)
                    a.Emit(Masm.ret ())
                    // An inherited hit tolerates a dynamic map only while it is empty.
                    a.Bind inhDyn
                    a.Emit(Mc.ld32 Reg.R0 Reg.R0 IcLayout.objDynMapRef)
                    a.Branch(CTest(false, Machine.W64, Reg.R0, Imm 7L), slow)
                    a.Emit(Mc.add Reg.R0 heapBaseReg)
                    a.Branch(CMemEq(false, Machine.W8, Mem.at Reg.R0 0, IcLayout.dynMapTag), slow)
                    a.Branch(CMemEq(false, Machine.W32, Mem.at Reg.R0 IcLayout.dynMapLiveCountSmiDisp, 1), slow)
                    a.Jump(validDyn)
                    // A dynamic entry is installed at the front. The shape alone
                    // cannot guard its contents: recheck the live pair and flags
                    // after growth, deletion, or a change to an accessor.
                    a.Bind ownDyn
                    let buckets = a.NewLabel()
                    let data = int Js.QuoteLang.TypedPtr.Offsets.ArrayData
                    let loadRef offset tag miss =
                        a.Emit(Mc.ld32 Reg.R0 Reg.R0 offset)
                        a.Branch(CZero Reg.R0, miss)
                        a.Branch(CTest(false, Machine.W64, Reg.R0, Imm 7L), miss)
                        a.Emit(Mc.add Reg.R0 heapBaseReg)
                        a.Emit(Mc.ld8 Reg.R2 Reg.R0 0)
                        a.Branch(CCmp(Machine.Ne, Machine.W32, Reg.R2, Imm tag), miss)
                    loadRef IcLayout.objDynMapRef (int64 IcLayout.dynMapTag) slow
                    a.Emit(Mc.push [Reg.R1])
                    a.Emit(Mc.ld32 Reg.R1 Reg.R1 (IcLayout.entryByteOffset 0))
                    // The cached index is twice the bucket number, capacity is a Smi.
                    a.Emit(Mc.ld32 Reg.R2 Reg.R0 (int Js.QuoteLang.TypedPtr.Offsets.DynMapCapacitySmi))
                    a.Emit(Mc.shrImm Reg.R2 2)
                    a.Branch(CCmp(Machine.Ge, Machine.W64, Reg.R1, Rg Reg.R2), inhSlow)
                    a.Emit(Mc.ld32 Reg.R2 Reg.R0 (int Js.QuoteLang.TypedPtr.Offsets.DynMapFlags))
                    a.Branch(CZero Reg.R2, buckets)
                    a.Branch(CTest(false, Machine.W64, Reg.R2, Imm 7L), inhSlow)
                    a.Emit(Mc.add Reg.R2 heapBaseReg)
                    // Decode both Smi and legacy raw flags as in ic_slow_get.
                    // A non-configurable global can still be a plain data slot.
                    a.Emit(Mc.push [Reg.R0])
                    a.Emit(Mc.ld8 Reg.R0 Reg.R2 0)
                    let flagsMiss = a.NewLabel()
                    let rawFlags = a.NewLabel()
                    a.Branch(CCmp(Machine.Ne, Machine.W32, Reg.R0, Imm 4L), flagsMiss)
                    a.Emit(Masm.load Machine.W32 false Reg.R2 (Mem.idx Reg.R2 Reg.R1 2 data))
                    a.Emit(Masm.alu And Machine.W32 Reg.R0 Reg.R2 (Imm 7L))
                    a.Branch(CCmp(Machine.Ne, Machine.W32, Reg.R0, Imm 1L), rawFlags)
                    a.Emit(Mc.shrImm Reg.R2 3)
                    a.Bind rawFlags
                    a.Emit(Mc.pop [Reg.R0])
                    a.Branch(CTest(false, Machine.W32, Reg.R2, Imm 24L), inhSlow)
                    a.Bind buckets
                    loadRef (int Js.QuoteLang.TypedPtr.Offsets.DynMapBuckets) 4L inhSlow
                    a.Emit(Mc.pop [Reg.R2])
                    a.Emit(Mc.ld32 Reg.R2 Reg.R2 (IcLayout.entryProto32Offset 0))
                    a.Branch(CCmpMem(Machine.Ne, Machine.W32, Reg.R2, Mem.idx Reg.R0 Reg.R1 4 data), slow)
                    a.Emit(Masm.load Machine.W32 false Reg.R0 (Mem.idx Reg.R0 Reg.R1 4 (data + 4)))
                    a.Branch(CCmp(Machine.Eq, Machine.W32, Reg.R0, Imm 7L), slow)
                    a.Jump(hit)
                    a.Bind flagsMiss
                    a.Emit(Mc.adjustSp (Js.Asm.Abi.pushSize 1))
                    a.Jump(inhSlow)
                    a.Bind hit
                    a.Emit(Mc.zero Reg.R2)
                    a.Emit(Masm.ret ())
                    a.Bind ownGetter
                    loadSlot ()
                    a.Bind getter
                    a.Branch(CZero Reg.R0, slow)
                    a.Branch(CTest(false, Machine.W64, Reg.R0, Imm 7L), slow)
                    a.Emit(Mc.mov Reg.R1 Reg.R0)
                    a.Emit(movImmBest Reg.R2 1L)
                    a.Emit(Masm.ret ())
                    // The runtime installs this guard only on an intrinsic array
                    // size read. Always load the current size, including after growth.
                    a.Bind nonObject
                    let fwdLoop = a.NewLabel()
                    let array = a.NewLabel()
                    a.Bind fwdLoop
                    a.Emit(Mc.ld8 Reg.R2 Reg.R0 0)
                    // A growing array leaves a forwarding header even without GC.
                    a.Branch(CCmp(Machine.Ne, Machine.W32, Reg.R2, Imm 7L), array)
                    a.Emit(Mc.ld32 Reg.R0 Reg.R0 4)
                    a.Emit(Mc.add Reg.R0 heapBaseReg)
                    a.Jump(fwdLoop)
                    a.Bind array
                    a.Branch(CCmp(Machine.Eq, Machine.W32, Reg.R2, Imm 2L), header)
                    a.Branch(CCmp(Machine.Ne, Machine.W32, Reg.R2, Imm 4L), slow)
                    a.Emit(Mc.ld32 Reg.R2 Reg.R1 IcLayout.entryCount)
                    a.Branch(CZero Reg.R2, slow)
                    a.Emit(Mc.ld32 Reg.R2 Reg.R1 (IcLayout.entryProtoOffset 0))
                    a.Branch(CCmp(Machine.Ne, Machine.W32, Reg.R2, Imm(int64 IcLayout.arraySizeGuardId)), slow)
                    a.Emit(Mc.ld32 Reg.R1 Reg.R0 0)
                    a.Emit(Mc.shrImm Reg.R1 16)
                    let small = a.NewLabel()
                    a.Branch(CCmp(Machine.Ne, Machine.W32, Reg.R1, Imm 65535L), small)
                    a.Emit(Mc.ld32 Reg.R1 Reg.R0 4)
                    a.Bind small
                    a.Emit(Mc.shlImm Reg.R1 3)
                    a.Emit(Mc.addImm Reg.R1 1)
                    a.Emit(Mc.mov32 Reg.R0 Reg.R1)
                    a.Jump(hit)
                    a.Bind inhSlow
                    a.Emit(Mc.adjustSp (Js.Asm.Abi.pushSize 1))
                    a.Bind slow
                    a.Emit(Mc.zero Reg.R1)
                    // The slow exit falls into the return its caller appends.
                    a.Emit(movImmBest Reg.R2 1L)))).Value

/// Route proxies and non-ordinary named reads to the runtime's generic
/// named getter. Property-specific behavior belongs to that getter.
/// Inputs: R0 = receiver JS value, R1 = icDataAddr.
/// Outputs: R0 = 1 (hit, nameStr in R2) or 0 (miss).
let private icSlowProxyLeafCache =
    System.Collections.Concurrent.ConcurrentDictionary<Js.Asm.Target.Arch * int64, Lazy<byte[]>>()

let private icSlowProxyLeaf (pShapeId: int64) : byte[] =
    icSlowProxyLeafCache.GetOrAdd(
        (Js.Asm.Target.current, pShapeId),
        fun (arch, psid) ->
            lazy (
                asmBytes (fun a ->
                    let _ = arch
                    let miss = a.NewLabel()
                    let fwdLoop = a.NewLabel()
                    let notFwd = a.NewLabel()
                    let fin = a.NewLabel()
                    a.Branch(CZero Reg.R0, miss)
                    a.Branch(CTest(false, Machine.W64, Reg.R0, Imm 7L), miss)
                    a.Bind fwdLoop
                    a.Emit(Mc.add Reg.R0 heapBaseReg)
                    a.Emit(Mc.ld8 Reg.R2 Reg.R0 0)
                    a.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R2, Imm 7L), notFwd)
                    a.Emit(Mc.ld32 Reg.R0 Reg.R0 4)
                    a.Branch(CZero Reg.R0, miss)
                    a.Jump(fwdLoop)
                    a.Bind notFwd
                    let named = a.NewLabel()
                    for tag in [1L; 3L] do
                        a.Branch(CCmp(Machine.Eq, Machine.W64, Reg.R2, Imm tag), named)
                    a.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R2, Imm 2L), miss)
                    a.Emit(Mc.ld32 Reg.R2 Reg.R0 IcLayout.objShape)
                    a.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R2, Imm psid), miss)
                    a.Bind named
                    a.Emit(Mc.ld32 Reg.R2 Reg.R1 IcLayout.nameMagicOffset)
                    a.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R2, Imm(int64 IcLayout.nameMagicValue)), miss)
                    a.Emit(Mc.ld32 Reg.R2 Reg.R1 IcLayout.nameStrOffset)
                    a.Emit(movImmBest Reg.R0 1L)
                    a.Jump(fin)
                    a.Bind miss
                    a.Emit(Mc.zero Reg.R0)
                    a.Bind fin))).Value

/// A named read (LetICGet): 4-entry polymorphic fast path (own-data,
/// own-accessor, and inherited/negative-missing/inherited-accessor with
/// prototype + empty-dynmap + validity-cell guards; Proxy objects bypass to
/// baseline_named_get) shared via CallLeaf.
let private icGetViaSlowPathS (ctx: AllocCtx) (builtins: BuiltinRegistry) (frame: JsSlowFrame) (loc: Location) (obj: Atom) (propHash: int64) (icDataAddr: int64) (lbl: string -> string) (doneS: S) : S =
    let baselineNamedGetAddr =
        if BuiltinRegistry.isRegistered builtins "baseline_named_get" then BuiltinRegistry.getAddress builtins "baseline_named_get" else 0L
    let useProxyFastBypass = proxyShapeId <> 0L && baselineNamedGetAddr <> 0L
    // R8 = receiver, R9 = hash, R10 = slot, R1 = getter or zero.
    // Only the caller knows the live roots. No caller register is
    // read after a collecting call. The result comes back in R1.
    let missBody () =
        let reserve = outgoingWordsBytes 0 3
        LabelBlock [
            yield ("start", Br(Cond.CZero Reg.R1, "sync", "cachedGetter"))
            yield ("cachedGetter", seqList [
                storeContextField Context.AccessorGetterFn Reg.R1
                Instr(Mc.zero Reg.R10)
                Goto "sync"
            ])
            yield ("sync", seqList [
                loadContextField Reg.R1 Context.AllocPtr
                raiseAllocPtrToR1 ()
                Context.syncAllocPtr ()
                Br(Cond.CZero Reg.R10, "resolved", "lookup")
            ])
            yield ("resolved", seqList [
                storeContextField Context.AccessorThisObj Reg.R8
                storeContextField Context.ProxyTarget Reg.R10
                Goto "getter"
            ])
            yield ("lookup", seqList [
                reserveOutgoing reserve
                storeOutgoingWord 0 Reg.R8
                Goto (if useProxyFastBypass then "proxy_check" else "ic")
            ])
            if useProxyFastBypass then
                yield ("proxy_check", seqList [
                    Instr(Mc.mov Reg.R0 Reg.R8)
                    Instr(Mc.mov Reg.R1 Reg.R10)
                    CallLeaf(icSlowProxyLeaf proxyShapeId)
                    Br(Cond.CZero Reg.R0, "ic", "named")
                ])
                yield ("named", seqList [
                    storeOutgoingWord 1 Reg.R2
                    CallAddr baselineNamedGetAddr
                    releaseOutgoing reserve
                    Context.reloadAllocPtr ()
                    Goto "plain"
                ])
            yield ("ic", seqList [
                storeOutgoingWord 1 Reg.R9
                storeOutgoingWord 2 Reg.R10
                if icSlowPathAddr <> 0L then CallAddr icSlowPathAddr
                else Instr(Mc.movImmFixed Reg.R0 3UL)
                releaseOutgoing reserve
                Context.reloadAllocPtr ()
                Instr(Masm.alu And Machine.W64 Reg.R2 Reg.R0 (Imm 7L))
                Br(Cond.CEqualImm32(Reg.R2, 7), "accessor", "plain")
            ])
            yield ("accessor", seqList [
                loadContextField Reg.R2 Context.ProxyTarget
                Br(Cond.CNotZero Reg.R2, "proxy", "getter")
            ])
            yield ("proxy", seqList [icAccessorCall builtins 0 true; Goto "return"])
            yield ("getter", seqList [icAccessorCall builtins 0 false; Goto "return"])
            yield ("plain", Instr(Mc.mov Reg.R1 Reg.R0))
            yield ("return", Nil)
        ]
    let alloc = if BuiltinRegistry.isRegistered builtins "arr_alloc" then BuiltinRegistry.getAddress builtins "arr_alloc" else 0L
    let key = ReadMiss(proxyShapeId, icSlowPathAddr, baselineNamedGetAddr, fnApplyAddr, alloc)
    let setup = seqList [
        loadAtomTo ctx obj Reg.R8
        Instr(Mc.movImmFixed Reg.R10 (uint64 icDataAddr))
        Instr(Mc.movImmFixed Reg.R9 (uint64 propHash))
    ]
    LabelBlock [
        lbl "fast", seqList [
            loadAtom ctx obj
            Instr(Mc.movImmFixed Reg.R1 (uint64 icDataAddr))
            sharedProbe (ReadProbe proxyShapeId) (icGetFastLeaf proxyShapeId)
            // Placement follows the false successor. Keep hits contiguous.
            Br(Cond.CNotZero Reg.R2, lbl "miss", lbl "done")
        ]
        lbl "miss", missCall frame (ValueSome loc) key setup (fun _ -> missBody ()) (Instr(Mc.mov Reg.R0 Reg.R1))
        lbl "done", seqList [storeTo ctx loc; doneS]
    ]

/// Shared per-(arch, proxyShapeId, hasDynMapHelper) IC-set fast path leaf body.
/// Inputs: R0 = receiver JS value, R1 = icDataAddr.
/// Outputs: R2 = 0 (own/WT hit, slot addr in R1), 1 (slow miss), 2 (own-dynmap helper).
let private icSetFastLeafCache =
    System.Collections.Concurrent.ConcurrentDictionary<Js.Asm.Target.Arch * int64 * bool, Lazy<byte[]>>()

let private icSetFastLeaf (pShapeId: int64) (hasDynMap: bool) : byte[] =
    icSetFastLeafCache.GetOrAdd(
        (Js.Asm.Target.current, pShapeId, hasDynMap),
        fun (arch, psid, dyn) ->
            lazy (
                asmBytes (fun a ->
                    let _ = arch
                    let slow = a.NewLabel()
                    let wtSlow = a.NewLabel()
                    let ownDynMap = a.NewLabel()
                    let ownHit = a.NewLabel()
                    let ownStore = a.NewLabel()
                    let writeTrans = a.NewLabel()
                    let fin = a.NewLabel()
                    let entryLabels = Array.init 4 (fun _ -> a.NewLabel())
                    a.Branch(CZero Reg.R0, slow)
                    a.Branch(CTest(false, Machine.W64, Reg.R0, Imm 7L), slow)
                    a.Emit(Mc.add Reg.R0 heapBaseReg)
                    a.Branch(CMemEq(false, Machine.W8, Mem.at Reg.R0 0, 2), slow)
                    a.Branch(CMemEq(true, Machine.W32, Mem.at Reg.R1 IcLayout.entryCount, 0), slow)
                    for entry in 0 .. 3 do
                        let kindLbl = a.NewLabel()
                        let ownLbl = a.NewLabel()
                        let nextLbl = if entry < 3 then entryLabels.[entry + 1] else slow
                        let missShapeLbl = if entry = 0 then a.NewLabel() else nextLbl
                        a.Bind entryLabels.[entry]
                        if entry > 0 then
                            a.Emit(Mc.ld32 Reg.R2 Reg.R1 IcLayout.entryCount)
                            a.Branch(CCmp(Machine.Le, Machine.W32, Reg.R2, Imm(int64 entry)), slow)
                        a.Emit(Mc.ld32 Reg.R2 Reg.R0 IcLayout.objShape)
                        if entry = 0 && psid <> 0L then
                            a.Branch(CCmp(Machine.Eq, Machine.W64, Reg.R2, Imm psid), slow)
                        a.Branch(CCmpMem(Machine.Ne, Machine.W32, Reg.R2, Mem.at Reg.R1 (IcLayout.entryShapeOffset entry)), missShapeLbl)
                        if entry = 0 then
                            a.Jump(kindLbl)
                            a.Bind missShapeLbl
                            a.Emit(Mc.ld32 Reg.R2 Reg.R1 (IcLayout.entryProtoOffset 0))
                            a.Branch(CTest(true, Machine.W32, Reg.R2, Imm(int64 IcLayout.writeTransitionFlag)), entryLabels.[1])
                            a.Emit(Mc.ld32 Reg.R2 Reg.R0 IcLayout.objShape)
                            a.Branch(CCmpMem(Machine.Ne, Machine.W32, Reg.R2, Mem.at Reg.R1 (IcLayout.entryShapeOffset 0 + 4)), entryLabels.[1])
                            a.Emit(Mc.ld32 Reg.R2 Reg.R1 (IcLayout.entryByteOffset 0))
                            a.Emit(Mc.shlImm Reg.R2 2)
                            a.Emit(Mc.addImm Reg.R2 8)
                            a.Jump(ownHit)
                        a.Bind kindLbl
                        a.Emit(Mc.ld32 Reg.R2 Reg.R1 (IcLayout.entryProtoOffset entry))
                        a.Branch(CZero Reg.R2, ownLbl)
                        if entry = 0 then
                            if dyn then
                                a.Branch(CCmp(Machine.Eq, Machine.W64, Reg.R2, Imm(int64 IcLayout.ownDynMapGuardId)), ownDynMap)
                            a.Branch(CTest(false, Machine.W32, Reg.R2, Imm(int64 IcLayout.writeTransitionFlag)), writeTrans)
                            a.Jump(slow)
                        else
                            a.Jump(nextLbl)
                        a.Bind ownLbl
                        a.Emit(Mc.ld32 Reg.R2 Reg.R1 (IcLayout.entryByteOffset entry))
                        a.Jump(ownHit)
                    // Own-slot hit: verify slots ref, non-accessor sentinel, invalidate validity cell.
                    a.Bind ownHit
                    a.Emit(Mc.ld32 Reg.R1 Reg.R0 IcLayout.objSlots)
                    a.Branch(CZero Reg.R1, slow)
                    a.Emit(Mc.add Reg.R1 heapBaseReg)
                    a.Emit(Mc.add Reg.R1 Reg.R2)
                    a.Emit(Mc.subImm Reg.R1 4)
                    a.Branch(CMemEq(true, Machine.W32, Mem.at Reg.R1 0, 7), slow)
                    a.Emit(Mc.ld32 Reg.R0 Reg.R0 IcLayout.objShape)
                    a.Emit(Mc.shrImm Reg.R0 8)
                    a.Emit(Mc.shlImm Reg.R0 IcLayout.shapeDescriptorLog2)
                    a.Emit(Context.loadFieldBytes Reg.R2 IcLayout.shapeTableBaseOffset)
                    a.Emit(Mc.add Reg.R0 Reg.R2)
                    a.Emit(Mc.ld32 Reg.R0 Reg.R0 IcLayout.validityCellIdxOffset)
                    a.Branch(CZero Reg.R0, ownStore)
                    a.Emit(Context.loadFieldBytes Reg.R2 IcLayout.validityCellBaseOffset)
                    a.Emit(Mc.add Reg.R0 Reg.R2)
                    a.Emit(Mc.zero Reg.R2)
                    a.Emit(Mc.st32 Reg.R0 0 Reg.R2)
                    a.Jump(ownStore)
                    // WriteTransition fast path (entry 0): adds a new slot and advances objShape.
                    // Push [absObj; icDataAddr]: R0 at [SP+8], R1 at [SP+0] on both x64 and ARM64.
                    a.Bind writeTrans
                    let wtNoCell = a.NewLabel()
                    a.Emit(Mc.push [Reg.R0; Reg.R1])
                    a.Emit(Mc.ld32 Reg.R2 Reg.R0 IcLayout.objDynMapRef)
                    a.Branch(CNotZero Reg.R2, wtSlow)
                    a.Emit(Mc.ld32 Reg.R0 Reg.R0 IcLayout.objSlots)
                    a.Branch(CZero Reg.R0, wtSlow)
                    a.Branch(CTest(false, Machine.W64, Reg.R0, Imm 7L), wtSlow)
                    a.Emit(Mc.add Reg.R0 heapBaseReg)
                    a.Emit(Mc.ld32 Reg.R2 Reg.R0 0)
                    a.Emit(Mc.andImm Reg.R2 0xFF)
                    a.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R2, Imm(int64 IcLayout.propsArrayTag)), wtSlow)
                    a.Emit(Mc.ld32 Reg.R2 Reg.R0 4)
                    a.Branch(CCmpMem(Machine.Ne, Machine.W32, Reg.R2, Mem.at Reg.R1 24), wtSlow)
                    a.Emit(Mc.ld32 Reg.R2 Reg.R0 0)
                    a.Emit(Mc.shrImm Reg.R2 16)
                    a.Emit(Mc.andImm Reg.R2 0xFFFF)
                    a.Branch(CCmp(Machine.Eq, Machine.W64, Reg.R2, Imm 0xFFFFL), wtSlow)
                    a.Emit(Mc.ld32 Reg.R0 Reg.R1 (IcLayout.entryByteOffset 0))
                    a.Branch(CCmp(Machine.Ge, Machine.W64, Reg.R0, Rg Reg.R2), wtSlow)
                    a.Emit(Mc.ld32 Reg.R2 Reg.R1 (IcLayout.entryProtoOffset 0))
                    a.Emit(Mc.andImm Reg.R2 IcLayout.writeTransitionCellMask)
                    a.Emit(Context.loadFieldBytes Reg.R0 IcLayout.validityCellBaseOffset)
                    a.Emit(Mc.add Reg.R0 Reg.R2)
                    a.Emit(Mc.ld32 Reg.R2 Reg.R0 0)
                    a.Branch(CZero Reg.R2, wtSlow)
                    // Commit WriteTransition (no bailouts below).
                    a.Emit(Mc.ld64 Reg.R0 Reg.SP 8)
                    a.Emit(Mc.ld32 Reg.R1 Reg.R0 IcLayout.objShape)
                    a.Emit(Mc.shrImm Reg.R1 8)
                    a.Emit(Mc.shlImm Reg.R1 IcLayout.shapeDescriptorLog2)
                    a.Emit(Context.loadFieldBytes Reg.R2 IcLayout.shapeTableBaseOffset)
                    a.Emit(Mc.add Reg.R1 Reg.R2)
                    a.Emit(Mc.ld32 Reg.R1 Reg.R1 IcLayout.validityCellIdxOffset)
                    a.Branch(CZero Reg.R1, wtNoCell)
                    a.Emit(Context.loadFieldBytes Reg.R2 IcLayout.validityCellBaseOffset)
                    a.Emit(Mc.add Reg.R1 Reg.R2)
                    a.Emit(Mc.zero Reg.R2)
                    a.Emit(Mc.st32 Reg.R1 0 Reg.R2)
                    a.Bind wtNoCell
                    a.Emit(Mc.ld64 Reg.R1 Reg.SP 0)
                    a.Emit(Mc.adjustSp (Js.Asm.Abi.pushSize 2))
                    a.Emit(Mc.ld32 Reg.R2 Reg.R1 (IcLayout.entryShapeOffset 0 + 4))
                    a.Emit(Mc.st32 Reg.R0 IcLayout.objShape Reg.R2)
                    a.Emit(Mc.ld32 Reg.R0 Reg.R0 IcLayout.objSlots)
                    a.Emit(Mc.add Reg.R0 heapBaseReg)
                    a.Emit(Mc.ld32 Reg.R2 Reg.R1 (IcLayout.entryByteOffset 0))
                    a.Emit(Mc.shlImm Reg.R2 2)
                    a.Emit(Mc.addImm Reg.R2 4)
                    a.Emit(Mc.add Reg.R0 Reg.R2)
                    a.Emit(Mc.mov Reg.R1 Reg.R0)
                    a.Bind ownStore
                    a.Emit(Mc.zero Reg.R2)
                    a.Jump(fin)
                    if dyn then
                        a.Bind ownDynMap
                        a.Emit(Mc.ld32 Reg.R2 Reg.R0 IcLayout.objDynMapRef)
                        a.Branch(CZero Reg.R2, slow)
                        a.Emit(movImmBest Reg.R2 2L)
                        a.Jump(fin)
                    a.Bind wtSlow
                    a.Emit(Mc.adjustSp (Js.Asm.Abi.pushSize 2))
                    a.Bind slow
                    a.Emit(movImmBest Reg.R2 1L)
                    a.Bind fin))).Value

/// Shared per-arch helper that reads the current shape of receiver R0 into R2 (0 on non-object).
let private icOldShapeLeafCache =
    System.Collections.Concurrent.ConcurrentDictionary<Js.Asm.Target.Arch, Lazy<byte[]>>()

let private icOldShapeLeaf () : byte[] =
    icOldShapeLeafCache.GetOrAdd(
        Js.Asm.Target.current,
        fun _ ->
            lazy (
                asmBytes (fun a ->
                    let zeroShape = a.NewLabel()
                    let fwdLoop = a.NewLabel()
                    let fwdDone = a.NewLabel()
                    let fin = a.NewLabel()
                    a.Branch(CZero Reg.R0, zeroShape)
                    a.Branch(CTest(false, Machine.W64, Reg.R0, Imm Value.tagMask), zeroShape)
                    a.Emit(Obj.absFromRef Reg.R0 Reg.R0)
                    a.Bind fwdLoop
                    a.Emit(Mc.ld8 Reg.R2 Reg.R0 0)
                    a.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R2, Imm 7L), fwdDone)
                    a.Emit(Mc.ld32 Reg.R0 Reg.R0 4)
                    a.Branch(CZero Reg.R0, zeroShape)
                    a.Emit(Obj.absFromRef Reg.R0 Reg.R0)
                    a.Jump(fwdLoop)
                    a.Bind fwdDone
                    a.Branch(CCmp(Machine.Ne, Machine.W64, Reg.R2, Imm 2L), zeroShape)
                    a.Emit(Mc.ld32 Reg.R2 Reg.R0 IcLayout.objShape)
                    a.Jump(fin)
                    a.Bind zeroShape
                    a.Emit(Mc.zero Reg.R2)
                    a.Bind fin))).Value

/// A named write (LetICSet): 4-entry polymorphic fast path (own-shape data,
/// WriteTransition adding-property fast path at Entry 0, and own-dynmap helper)
/// shared via CallLeaf; Proxy, accessors, and uncached shapes fall back to
/// baseline_named_set[_strict] and populate the IC slot via ic_populate_own_data.
let private icSetViaSlowPathS
    (ctx: AllocCtx)
    (builtins: BuiltinRegistry)
    (frame: JsSlowFrame)
    (loc: Location)
    (obj: Atom)
    (keyStr: Atom)
    (value: Atom)
    (_propHash: int64)
    (icDataAddr: int64)
    (isStrict: bool)
    (lbl: string -> string)
    (doneS: S)
    : S =
    let setBuiltinName = if isStrict then "baseline_named_set_strict" else "baseline_named_set"
    let setAddr =
        if BuiltinRegistry.isRegistered builtins setBuiltinName then BuiltinRegistry.getAddress builtins setBuiltinName else 0L
    let icTrySetDynAddr =
        if BuiltinRegistry.isRegistered builtins "ic_try_set_own_dynmap" then BuiltinRegistry.getAddress builtins "ic_try_set_own_dynmap" else 0L
    let icPopulateAddr =
        if BuiltinRegistry.isRegistered builtins "ic_populate_own_data" then BuiltinRegistry.getAddress builtins "ic_populate_own_data" else 0L
    let reserve = outgoingWordsBytes (Js.Asm.Abi.pushSize frame.Saves.Length) 4
    // Incoming words: receiver, key, value, native IC slot. R1 selects
    // the dynamic probe. The setter can collect; keep all JS operands in
    // a counted frame, never reload the receiver from the incoming words.
    let buildMiss incoming =
        let roots = jsOperandFrameBytes 3 + jsOpFramePad 0 3
        let slot depth = Instr(Mc.ld64 Reg.R1 Reg.SP (incoming + roots + depth + 24))
        let outgoing = outgoingWordsBytes 0 4
        LabelBlock [
            yield "start", seqList [
                Instr(Mc.ld64 Reg.R8 Reg.SP incoming)
                Instr(Mc.ld64 Reg.R9 Reg.SP (incoming + 8))
                Instr(Mc.ld64 Reg.R10 Reg.SP (incoming + 16))
                pushJsOperandFrame 0 [OpReg Reg.R8; OpReg Reg.R9; OpReg Reg.R10]
                Instr(Mc.mov Reg.R11 Reg.R1)
                loadContextField Reg.R1 Context.AllocPtr
                raiseAllocPtrToR1 ()
                if icTrySetDynAddr <> 0L then Br(Cond.CZero Reg.R11, "set", "dynamic")
                else Goto "set"
            ]
            if icTrySetDynAddr <> 0L then
                yield "dynamic", seqList [
                    slot 0
                    callInJsOpFrame icTrySetDynAddr [Rg Reg.R10; Rg Reg.R1; Rg Reg.R8]
                    Br(Cond.CZero Reg.R0, "set", "hit")
                ]
                yield "hit", seqList [loadJsOpSlot Reg.R0 2; Goto "finish"]
            yield "set", seqList [
                loadJsOpSlot Reg.R0 0
                CallLeaf(icOldShapeLeaf ())
                loadJsOpSlot Reg.R8 0
                loadJsOpSlot Reg.R9 1
                loadJsOpSlot Reg.R10 2
                reserveOutgoing outgoing
                storeOutgoingWord 3 Reg.R2
                storeOutgoingWord 0 Reg.R8
                storeOutgoingWord 1 Reg.R9
                storeOutgoingWord 2 Reg.R10
                Context.syncAllocPtr ()
                if setAddr <> 0L then CallAddr setAddr else Instr(Mc.mov Reg.R0 Reg.R10)
                Context.reloadAllocPtr ()
                if icPopulateAddr <> 0L then
                    slot outgoing
                    Instr(Mc.ld32 Reg.R2 Reg.R1 IcLayout.state)
                    Br(Cond.CCmp(Machine.Ge, Machine.W32, Reg.R2, Imm 3L), "release", "populate")
                else Goto "release"
            ]
            if icPopulateAddr <> 0L then
                yield "populate", seqList [
                    Instr(Mc.ld64 Reg.R2 Reg.SP 24)
                    storeOutgoingWord 3 Reg.R0
                    storeOutgoingWord 2 Reg.R2
                    storeOutgoingWord 1 Reg.R1
                    Instr(Mc.ld64 Reg.R0 Reg.SP (outgoing + jsOpSlotOffset 0))
                    storeOutgoingWord 0 Reg.R0
                    CallAddr icPopulateAddr
                    Instr(Mc.ld64 Reg.R0 Reg.SP 24)
                    Goto "release"
                ]
            yield "release", releaseOutgoing outgoing
            yield "finish", popJsOperandFrame 0 3
        ]
    let key = WriteMiss(setAddr, icTrySetDynAddr, icPopulateAddr)
    let setup = seqList [
        reserveOutgoing reserve
        storeOutgoingAtom ctx Reg.R0 0 obj
        storeOutgoingAtom ctx Reg.R0 1 keyStr
        storeOutgoingAtom ctx Reg.R0 2 value
        Instr(Mc.movImmFixed Reg.R0 (uint64 icDataAddr))
        storeOutgoingWord 3 Reg.R0
    ]
    LabelBlock [
        yield (lbl "fast", seqList [
            loadAtom ctx obj
            Instr(Mc.movImmFixed Reg.R1 (uint64 icDataAddr))
            sharedProbe (WriteProbe(proxyShapeId, icTrySetDynAddr <> 0L)) (icSetFastLeaf proxyShapeId (icTrySetDynAddr <> 0L))
            Br(Cond.CNotZero Reg.R2, lbl (if icTrySetDynAddr <> 0L then "f_miss" else "slow"), lbl "f_own_store")
        ])
        if icTrySetDynAddr <> 0L then
            yield (lbl "f_miss", Br(Cond.CEqualImm32(Reg.R2, 2), lbl "slow_owndynmap", lbl "slow"))
        yield (lbl "f_own_store", seqList [
            yield loadAtomTo ctx value Reg.R2
            yield Instr(Mc.st32 Reg.R1 0 Reg.R2)
            if (GcPolicy.current ()).WriteBarrier <> NoBarrier then
                yield Instr(Mc.mov Reg.R0 Reg.R1)
                yield Instr(Mc.mov Reg.R1 Reg.R2)
                yield narrowStoreBarrierCall ()
            yield loadAtom ctx value
            yield Goto (lbl "done")
        ])
        if icTrySetDynAddr <> 0L then
            yield (lbl "slow_owndynmap", seqList [Instr(movImmBest Reg.R1 1L); Goto (lbl "invoke")])
        yield (lbl "slow", Instr(Mc.zero Reg.R1))
        yield (lbl "invoke", missCall frame (ValueSome loc) key setup buildMiss (releaseOutgoing reserve))
        yield (lbl "done", seqList [storeTo ctx loc; doneS])
    ]

let private compileStructuredNode (ctx: AllocCtx) (builtins: BuiltinRegistry)
    (push: Expr -> (S -> unit) -> unit) (pushProtected: Expr -> (S -> unit) -> unit)
    (finishWith: ResizeArray<S> -> unit) (expr: Expr) =
    let acc = ResizeArray<S>()
    // Publish this prefix only after its children have appended their blocks.
    finishWith acc
    let current = compileLinear ctx builtins acc expr
    let emitBranchChain taggedOnly firstTest firstThen firstElse =
        let cases = ResizeArray<_>()
        cases.Add((firstTest, firstThen))
        let mutable curElse = firstElse
        let mutable flattening = true
        while flattening do
            let next =
                if taggedOnly then
                    match curElse with
                    | CaseTaggedBool(c, t, e) -> Some(BranchTaggedBool c, t, e)
                    | _ -> None
                else tryBranchFromExprWithJs ctx builtins curElse
            match next with
            | Some(test, thn, els) -> cases.Add((test, thn)); curElse <- els
            | None -> flattening <- false
        let blocks = ResizeArray<string * S>()
        let rec enqueueCase i =
            if i = cases.Count then
                pushProtected curElse (fun code ->
                    blocks.Add(("if_els", code))
                    acc.Add(LabelBlock (List.ofSeq blocks)))
            else
                let test, thn = cases.[i]
                let checkLabel = sprintf "if_chk%d" i
                let thenLabel = sprintf "if_thn%d" i
                let nextLabel = if i + 1 < cases.Count then sprintf "if_chk%d" (i + 1) else "if_els"
                let check =
                    match test with
                    | BranchTaggedBool c when taggedOnly ->
                        seqList [loadAtom ctx c; Br(Cond.CEqualImm32(Reg.R0, 4), nextLabel, thenLabel)]
                    | _ -> genBranchTest ctx test thenLabel nextLabel
                blocks.Add((checkLabel, check))
                pushProtected thn (fun code ->
                    blocks.Add((thenLabel, code))
                    enqueueCase (i + 1))
        enqueueCase 0

    // Handle the terminal/branching node
    let emitExprTerminal current =
        match current with
        // === Terminal cases: accumulate final code, stop ===
        | Return(atom) ->
            if ctx.IsMainEntry then
                // Main entry point: save R12 to context, restore ALL callee-saved regs
                acc.Add(loadAtom ctx atom)
                acc.Add(Instr(Mc.mov Reg.R1 Reg.R0))
                acc.Add(restoreEntryExnChain ctx)
                acc.Add((Context.syncAllocPtr ()))
                acc.Add(Instr(Mc.mov (Js.Asm.Abi.ret ()) Reg.R1))
                acc.Add((Frame.restoreManagedPreserved ()))
                acc.Add((Frame.leave ()))
                acc.Add(Ret)
            else
                // Internal function: standard epilogue
                acc.Add(loadAtom ctx atom)
                acc.Add(restoreEntryExnChain ctx)
                acc.Add((Frame.leave ()))
                acc.Add(Ret)

        | Throw(contLabel, value) ->
            acc.Add(loadAtom ctx value)
            acc.Add(Js.Asm.StructuredAsm.Goto contLabel)

        | LowIR.Goto(name) ->
            acc.Add(Js.Asm.StructuredAsm.Goto name)

        | Label(name, body) ->
            allocateLabelInputs ctx name
            push body (fun code -> acc.Add(LabelBlock [(name, code)]))

        | MultiLabel(blocks) ->
            // Multiple named blocks (join points): first is entry, rest are jump targets
            // Pre-allocate parameter VRegs for all blocks so they're visible everywhere
            allocateBlockParams ctx blocks
            let compiled = ResizeArray<string * S>()
            let rec enqueueBlock remaining =
                match remaining with
                | [] -> acc.Add(LabelBlock (List.ofSeq compiled))
                | (name, _, body) :: rest ->
                    allocateLabelInputs ctx name
                    pushProtected body (fun code ->
                        compiled.Add((name, code))
                        enqueueBlock rest)
            enqueueBlock blocks

        | Loop(_, _, _, _, _) ->
            failwith "Loop construct not yet implemented"

        // === Branching cases: flatten if-else chains iteratively ===
        | CaseTaggedBool(cond, thenBranch, elseBranch) ->
            emitBranchChain true (BranchTaggedBool cond) thenBranch elseBranch
        | CaseRawBool(cond, thenBranch, elseBranch) ->
            emitBranchChain false (BranchRawBool cond) thenBranch elseBranch

        | TailCall(funcName, args) ->
            System.Threading.Interlocked.Increment(&diagTailCallsEmitted) |> ignore
            for i, arg in List.indexed args do
                acc.Add(loadAtom ctx arg)
                acc.Add(Instr(Mc.st64 framePtr (16 + i * 8) Reg.R0))
            acc.Add(restoreEntryExnChain ctx)
            acc.Add(Frame.leave ())
            acc.Add(Js.Asm.StructuredAsm.Goto funcName)

        | TailJump(target) ->
            acc.Add(loadAtom ctx target)
            if ctx.IsMainEntry then
                acc.Add(Instr(Mc.callReg Reg.R0))
                acc.Add(Instr(Mc.mov Reg.R1 Reg.R0))
                acc.Add(restoreEntryExnChain ctx)
                acc.Add((Context.syncAllocPtr ()))
                acc.Add(Instr(Mc.mov (Js.Asm.Abi.ret ()) Reg.R1))
                acc.Add((Frame.restoreManagedPreserved ()))
                acc.Add((Frame.leave ()))
                acc.Add(Ret)
            else
                acc.Add(restoreEntryExnChain ctx)
                acc.Add(Frame.leave ())
                acc.Add(Instr(Mc.jumpReg Reg.R0))

        | Switch(width, scrutinee, cases, defaultBranch) ->
            let sorted = cases |> List.sortBy fst |> List.toArray
            let defLbl = freshGuardLabel "sw_def"
            let doneLbl = freshGuardLabel "sw_done"
            let armLbls = Array.init sorted.Length (fun i -> freshGuardLabel (sprintf "sw_arm_%d" i))
            // Partition sorted cases into dense clusters (>= 4 cases, stride 1 or SMI stride 8) and sparse singles.
            let segments = ResizeArray<struct (int * int * int64 * int)>()
            let mutable si = 0
            while si < sorted.Length do
                let mutable bestHi = -1
                let mutable bestStride = 1L
                let mutable bestSpan = 0
                for stride in [| 1L; 8L |] do
                    let k0 = fst sorted.[si]
                    let mutable validHi = si
                    let mutable k = si + 1
                    while k < sorted.Length do
                        let kn = fst sorted.[k]
                        let diff = uint64 (kn - k0)
                        if kn >= k0 && diff <= uint64 (512L * stride) && (kn - k0) % stride = 0L then
                            let span = int (diff / uint64 stride) + 1
                            let count = k - si + 1
                            if span <= 512 && span <= count * 2 + 4 then
                                validHi <- k
                            k <- k + 1
                        else
                            k <- sorted.Length
                    let count = validHi - si + 1
                    if count >= 4 && validHi > bestHi then
                        bestHi <- validHi
                        bestStride <- stride
                        bestSpan <- int (uint64 (fst sorted.[validHi] - k0) / uint64 stride) + 1
                if bestHi >= si + 3 then
                    segments.Add(struct (si, bestHi, bestStride, bestSpan))
                    si <- bestHi + 1
                else
                    segments.Add(struct (si, si, 0L, 1))
                    si <- si + 1
            let segArr = segments.ToArray()
            let dispatchBlocks = ResizeArray<string * S>()
            let entryLbl = freshGuardLabel "sw_entry"
            let emitCluster (lbl: string) (lo: int) (hi: int) (stride: int64) (span: int) =
                System.Threading.Interlocked.Increment(&diagSwitchJumpTablesEmitted) |> ignore
                let minKey = fst sorted.[lo]
                let targets = Array.create span defLbl
                for k = lo to hi do
                    let slot = int (uint64 (fst sorted.[k] - minKey) / uint64 stride)
                    targets.[slot] <- armLbls.[k]
                let jtLbl = freshGuardLabel "sw_jt"
                let stmts = ResizeArray<S>()
                if minKey <> 0L then
                    stmts.Add(Instr(movImmBest Reg.R1 minKey))
                    stmts.Add(Instr(Masm.alu Machine.AluOp.Sub Machine.W64 Reg.R0 Reg.R0 (Rg Reg.R1)))
                if stride = 8L then
                    let alignedLbl = freshGuardLabel "sw_smi_ok"
                    stmts.Add(Br(Cond.CTest(true, Machine.W64, Reg.R0, Imm 7L), alignedLbl, defLbl))
                    dispatchBlocks.Add(lbl, seqList (List.ofSeq stmts))
                    dispatchBlocks.Add(alignedLbl, seqList [
                        Instr(Masm.alu Machine.AluOp.Shr Machine.W64 Reg.R0 Reg.R0 (Imm 3L))
                        Instr(movImmBest Reg.R1 (int64 span))
                        Br(Cond.CBelow(Reg.R0, Reg.R1), jtLbl, defLbl)
                    ])
                else
                    stmts.Add(Instr(movImmBest Reg.R1 (int64 span)))
                    stmts.Add(Br(Cond.CBelow(Reg.R0, Reg.R1), jtLbl, defLbl))
                    dispatchBlocks.Add(lbl, seqList (List.ofSeq stmts))
                dispatchBlocks.Add(jtLbl, JumpTable(Reg.R0, Reg.R1, Reg.R2, targets))
            let rec buildTree (lbl: string) (lo: int) (hi: int) =
                if lo > hi then
                    dispatchBlocks.Add(lbl, Goto defLbl)
                elif lo = hi then
                    let struct (cLo, cHi, stride, span) = segArr.[lo]
                    if stride <> 0L then emitCluster lbl cLo cHi stride span
                    else
                        let k = fst sorted.[cLo]
                        dispatchBlocks.Add(lbl, seqList [
                            Instr(movImmBest Reg.R1 k)
                            Br(Cond.CEqual(Reg.R0, Reg.R1), armLbls.[cLo], defLbl)
                        ])
                else
                    let mid = (lo + hi) / 2
                    let struct (cLo, cHi, stride, span) = segArr.[mid]
                    let leftLbl = freshGuardLabel "sw_l"
                    let rightLbl = freshGuardLabel "sw_r"
                    if stride <> 0L then
                        let geMinLbl = freshGuardLabel "sw_ge"
                        let inClusterLbl = freshGuardLabel "sw_cl"
                        let minKey = fst sorted.[cLo]
                        let maxKey = fst sorted.[cHi]
                        dispatchBlocks.Add(lbl, seqList [
                            Instr(movImmBest Reg.R1 minKey)
                            Br(Cond.CLess(Reg.R0, Reg.R1), leftLbl, geMinLbl)
                        ])
                        dispatchBlocks.Add(geMinLbl, seqList [
                            Instr(movImmBest Reg.R1 maxKey)
                            Br(Cond.CGreater(Reg.R0, Reg.R1), rightLbl, inClusterLbl)
                        ])
                        emitCluster inClusterLbl cLo cHi stride span
                    else
                        let neLbl = freshGuardLabel "sw_ne"
                        let k = fst sorted.[cLo]
                        dispatchBlocks.Add(lbl, seqList [
                            Instr(movImmBest Reg.R1 k)
                            Br(Cond.CEqual(Reg.R0, Reg.R1), armLbls.[cLo], neLbl)
                        ])
                        dispatchBlocks.Add(neLbl, Br(Cond.CLess(Reg.R0, Reg.R1), leftLbl, rightLbl))
                    buildTree leftLbl lo (mid - 1)
                    buildTree rightLbl (mid + 1) hi
            if segArr.Length > 1 || (segArr.Length = 1 && (let struct (_, _, s, _) = segArr.[0] in s = 0L)) then
                System.Threading.Interlocked.Increment(&diagSwitchDecisionTreesEmitted) |> ignore
            let initStmts =
                match width with
                | W32 -> seqList [ loadAtomTo ctx scrutinee Reg.R0; Instr(Masm.extend true Machine.W32 Reg.R0 Reg.R0); Goto entryLbl ]
                | _ -> seqList [ loadAtomTo ctx scrutinee Reg.R0; Goto entryLbl ]
            acc.Add(initStmts)
            buildTree entryLbl 0 (segArr.Length - 1)
            let compiledArms = ResizeArray<string * S>()
            let rec compileArm i =
                if i >= sorted.Length then
                    push defaultBranch (fun defCode ->
                        compiledArms.Add(defLbl, seqList [defCode; Goto doneLbl])
                        compiledArms.Add(doneLbl, Nil)
                        acc.Add(LabelBlock ((List.ofSeq dispatchBlocks) @ (List.ofSeq compiledArms))))
                else
                    push (snd sorted.[i]) (fun armCode ->
                        compiledArms.Add(armLbls.[i], seqList [armCode; Goto doneLbl])
                        compileArm (i + 1))
            compileArm 0

        | PushCatchFrame(ctxAddr, handlerLabel, body, afterBody) ->
            let exnChainOffset = Context.ExceptionHandlerChain
            let handlerLive = freeVRegsCached ctx afterBody
            let initCatchBodySlots = ensureCatchBodyDefinedVRegsOnStack ctx handlerLive
            let liveAtEntry = LiveBits.union (freeVRegsCached ctx body) handlerLive
            let saveInstrs = pushCatchSavedRegs ctx liveAtEntry
            let restoreInstrs = restoreCatchSavedRegs ()
            // Ensure normal exits from the try body always pop the catch frame before leaving scope.
            let bodyLocalLabels = collectLabelsInExpr body
            let bodyWithPop = ensurePopCatchOnNormalExit bodyLocalLabels body
            let setup = seqList (
                initCatchBodySlots :: saveInstrs @ linkCatchFrame handlerLabel @ [ Js.Asm.StructuredAsm.Goto "body" ])
            push bodyWithPop (fun bodyCode ->
                let pop = seqList (
                    unlinkCatchFrame ()
                    @ (unlinkCatchRootFrame ())
                    @ [ Instr(Mc.adjustSp (catchSavedRegsBytes ()))
                        Js.Asm.StructuredAsm.Goto "after" ])
                let handler =
                    unlinkCatchFrame () @ (unlinkCatchRootFrame ()) @ restoreInstrs
                push afterBody (fun afterCode ->
                    acc.Add(LabelBlock [
                        "push", setup; "body", bodyCode; "pop", pop
                        handlerLabel, seqList (handler @ [afterCode]); "after", Nil
                    ])))

        | PushCatch(handlerLabel, body) ->
            let exnChainOffset = Context.ExceptionHandlerChain
            // Save all allocatable registers before the catch frame.
            // ThrowWithUnwind only restores RSP/RBP; all other regs are trashed.
            // The handler stub pops these to restore register state from before the try
            // (as updated by any collection inside it: "try / catch and the collector").
            let handlerLive =
                Map.tryFind handlerLabel ctx.LabelLiveIns |> Option.defaultValue ctx.LiveRegisters.Empty
            let initCatchBodySlots = ensureCatchBodyDefinedVRegsOnStack ctx handlerLive
            let liveAtEntry = LiveBits.union (freeVRegsCached ctx body) handlerLive
            let saveInstrs = pushCatchSavedRegs ctx liveAtEntry
            let restoreInstrs = restoreCatchSavedRegs ()
            let setup = seqList (
                initCatchBodySlots :: saveInstrs                                            // save all allocatable regs
                @ linkCatchFrame "pc_stub"                            // catch frame -> chain, handler = pc_stub
                @ [ Goto "pc_body" ])
            push body (fun bodyCode ->
                let stub = seqList (
                    // Reached via ThrowWithUnwind. RSP = frame base.
                    // Chain already unlinked, RBP already restored, exn value in context.
                    [Instr(CatchFrame.releaseBytes ())]                     // pop catch frame
                    @ (unlinkCatchRootFrame ())                                // root-frame chain as at the try's entry
                    @ restoreInstrs                                       // restore all regs (56 bytes)
                    @ [Goto handlerLabel]                                 // jump to handler block
                )
                acc.Add(LabelBlock ["pc_push", setup; "pc_body", bodyCode; "pc_stub", stub]))

        | ThrowWithUnwind(ctxAddr, value) ->
            CodegenThread.TwuSiteCounter <- CodegenThread.TwuSiteCounter + 1
            let siteId = CodegenThread.TwuSiteCounter
            let exnChainOffset = Context.ExceptionHandlerChain
            let twuCountAddr = uint64 (int64 throwWithUnwindCountPtr)
            let twuValueAddr = uint64 (int64 throwWithUnwindCountPtr + 8L)
            let twuSiteIdAddr = uint64 (int64 throwWithUnwindCountPtr + 24L)
            let aot = CodegenThread.AotState.IsSome
            // Diagnostic: increment counter, store value and siteId. JIT only: the counters sit
            // at fixed addresses of this process, which AOT code must not embed.
            let diagnostics =
                if aot then Nil
                else
                    seqList [
                        Instr(atomicIncQwordBytes twuCountAddr)
                        Instr(Mc.push [Reg.R1; Reg.R2])
                        Instr(Mc.movImmFixed Reg.R1 twuValueAddr)
                        Instr(Mc.st64 Reg.R1 0 Reg.R0)  // store last exception value
                        Instr(Mc.movImmFixed Reg.R1 twuSiteIdAddr)
                        Instr(Mc.movImmFixed Reg.R2 (uint64 siteId))
                        Instr(Mc.st64 Reg.R1 0 Reg.R2)  // store site ID
                        Instr(Mc.pop [Reg.R1; Reg.R2]) ]
            let abortPath =
                if aot then aotUncaughtThrow ()
                else
                    seqList [
                        // No catch frame in chain: abort current JS activation.
                        // Preserve exception payload and jump directly to the main-entry epilogue
                        // when one is active. Protected/runtime callback calls deliberately clear
                        // EntryRBP; in that case return through the current function frame so the
                        // caller can observe Context.ExceptionValue instead of dereferencing null.
                        restoreEntryExnChain ctx
                        loadContextField Reg.R7 Context.EntryRBP  // EntryRBP from context
                        (Context.syncAllocPtr ())   // sync alloc ptr before escaping
                        Br(Cond.CZero Reg.R7, "throw_abort_no_entry", "throw_abort_entry") ]
            acc.Add(LabelBlock [
                ("throw_start", seqList [
                    loadAtom ctx value
                    diagnostics
                    // The exception value goes to the context now (R0 keeps it too):
                    // both paths below need it there, and nothing below clobbers R0.
                    storeContextField Context.ExceptionValue Reg.R0
                    loadContextField Reg.R2 exnChainOffset
                    Br(Cond.CZero Reg.R2, "throw_abort", "throw_unwind")
                ])
                ("throw_unwind", seqList [
                    CatchFrame.loadFrom Reg.R8 Reg.R2 CatchFrame.handlerSlot
                    CatchFrame.loadFrom framePtr Reg.R2 CatchFrame.savedFramePtrSlot
                    Instr(Mc.ld64 Reg.R9 Reg.R2 0)
                    storeContextField exnChainOffset Reg.R9
                    Instr(Mc.mov Reg.SP Reg.R2)
                    Instr(Mc.jumpReg Reg.R8)
                ])
                ("throw_abort", abortPath)
                ("throw_abort_entry", seqList [
                    Frame.restoreManagedPreservedFrom Reg.R7
                    Instr(Mc.mov framePtr Reg.R7)
                    (Frame.leave ())
                    Ret
                ])
                ("throw_abort_no_entry", seqList [
                    (Frame.leave ())
                    Ret
                ])
            ])

        | LetICGet(vr, obj, propHash, icDataAddr, body) ->
            let loc = allocate ctx vr
            // A property value is a JS value. (Every other node sets its result's kind
            // here; this one did not, so the result of a property read was in no stack
            // map at any later safepoint.)
            let icRootFrame = jsSlowFrame ctx vr body "ic-get"
            let il = freshGuardLabel "ic_get"
            push body (fun code ->
                acc.Add(icGetViaSlowPathS ctx builtins icRootFrame loc obj propHash icDataAddr (fun name -> il + "_" + name) code))

        | LetICSet(vr, obj, keyStr, value, propHash, icDataAddr, isStrict, body) ->
            let loc = allocate ctx vr
            let icRootFrame = jsSlowFrame ctx vr body "ic-set"
            let il = freshGuardLabel "ic_set"
            push body (fun code ->
                acc.Add(icSetViaSlowPathS ctx builtins icRootFrame loc obj keyStr value propHash icDataAddr isStrict (fun name -> il + "_" + name) code))

        | other ->
            failwithf "compileLinear returned unexpected node: %A" other

    match current with
    | TerminalBranch(test, thenBranch, elseBranch) ->
        emitBranchChain false test thenBranch elseBranch
    | TerminalExpr expr ->
        emitExprTerminal expr

[<Struct>]
type private StructuredCompileWork =
    | CompileStructured of expr: Expr * continuation: (S -> unit)
    | FinishStructured of prefix: ResizeArray<S> * deliver: (S -> unit)

/// Compile LowIR to structured assembly on the caller's stack. A finish item is
/// queued below its children; it delivers to just one parent, never a chain.
let compile (ctx: AllocCtx) (builtins: BuiltinRegistry) (expr: Expr) : S =
    let work = System.Collections.Generic.Stack<StructuredCompileWork>()
    let protections = System.Collections.Generic.Stack<unit -> unit>()
    let push e cont = work.Push(CompileStructured(e, cont))
    let pushProtected e cont =
        protections.Push(protectCurrentlyAllocated ctx)
        push e (fun code ->
            (protections.Pop())()
            cont code)
    let mutable result = Nil
    push expr (fun code -> result <- code)
    try
        while work.Count <> 0 do
            match work.Pop() with
            | CompileStructured(e, cont) ->
                compileStructuredNode ctx builtins push pushProtected (fun acc -> work.Push(FinishStructured(acc, cont))) e
            | FinishStructured(acc, cont) -> cont (structuredSequence acc)
        result
    finally
        while protections.Count <> 0 do (protections.Pop())()

/// Compute frame size from ctx.StackOffset after compilation.
/// initialStackOffset: the StackOffset value at ctx creation (before any allocations).
/// Returns frame bytes (aligned to 16) to reserve via sub RSP.
let computeFrameSize (ctx: AllocCtx) (initialStackOffset: int) : int =
    let usedBytes = -(ctx.StackOffset) - (-initialStackOffset)
    if usedBytes <= 0 then 0
    else (usedBytes + 15) &&& ~~~15

/// Main saves managedPreserved below its frame pointer; the frame below them is
/// allocated with this pad so SP is 16-aligned in the body (8 on x64 for an odd
/// number of saves; 0 on AArch64, whose push already rounds).
let private mainSaveAlignPad () = Js.Asm.Abi.callAlignPad (Js.Asm.Abi.pushSize managedPreserved.Length)

/// Generate stack allocation with page probing for large frames.
/// For frames > 4KB, we need to touch each page sequentially so the OS can
/// grow the stack and the guard page is never skipped over.
/// For small frames, a single SUB RSP is fine.
let genStackAlloc (ownerName: string) (frameSize: int) : S =
    if frameSize <= 0 then Nil
    elif frameSize <= 4096 then
        Instr(Mc.adjustSp (-(int frameSize)))
    else
        // For large frames, allocate in 4KB page increments and touch each page
        // so the OS has a chance to extend the stack mapping.
        let pages = frameSize / 4096
        let remainder = frameSize % 4096
        let items = ResizeArray<S>()
        for _ in 1 .. pages do
            items.Add(Instr(Mc.adjustSp (-(int 4096))))
            // Touch the new page (a read reaches the guard page). R2 is free
            // in the prologue (no argument arrives in it).
            items.Add(Instr(Mc.ld64 Reg.R2 Reg.SP 0))
        if remainder > 0 then
            items.Add(Instr(Mc.adjustSp (-(int remainder))))
            items.Add(Instr(Mc.ld64 Reg.R2 Reg.SP 0))
        if frameSize > 70000 then
            eprintfn "[genStackAlloc] func='%s' frameSize=%d pages=%d items=%d" ownerName frameSize pages items.Count
        seqList (items |> Seq.toList)

/// Initialize frame spill slots with a non-pointer tagged sentinel (`Tag.Undefined`)
/// when `ZeroDeadRefSlots` is enabled so compact collectors never observe stale
/// words; otherwise a no-op since exact stack maps publish only live roots.
let genFrameInit (ctx: AllocCtx) (initialStackOffset: int) (_frameSize: int) : S =
    if not ctx.ZeroDeadRefSlots || ctx.IsHeapFree then
        Nil
    else
        let lowOffset = ctx.StackOffset + 8
        if lowOffset > initialStackOffset then
            Nil
        else
            let slots =
                [ for off in initialStackOffset .. -8 .. lowOffset do
                    if ctx.ExnChainSlot <> Some off
                       && not (ctx.CalleeSaveSlots.Values |> Seq.contains off)
                       && not (ctx.CalleeSaveFSlots.Values |> Seq.contains off) then yield off ]
            if slots.IsEmpty then
                Nil
            elif slots.Length <= 8 then
                seqList [
                    yield Instr(Mc.movImm Reg.R2 3L)
                    for off in slots do
                        yield Instr(Mc.st64 framePtr off Reg.R2)
                ]
            else
                // Only R0 and R2 are guaranteed free across all prologues; save/restore R3 as loop bound.
                Instr(asmBytes (fun a ->
                    let loop = a.NewLabel()
                    a.Emit(Mc.push [ Reg.R3 ])
                    a.Emit(Mc.movImm Reg.R2 3L)
                    a.Emit(Mc.lea Reg.R0 framePtr lowOffset)
                    a.Emit(Mc.lea Reg.R3 framePtr (initialStackOffset + 8))
                    a.Bind loop
                    a.Emit(Mc.st64 Reg.R0 0 Reg.R2)
                    a.Emit(Mc.addImm Reg.R0 8)
                    a.Branch(CCmp(LtU, Machine.W64, Reg.R0, Rg Reg.R3), loop, false)
                    a.Emit(Mc.pop [ Reg.R3 ])))

// ---------------------------------------------------------------------------
// Value kinds (JS_GC_KIND_CHECK=1, and with JS_GC_VERIFY)
//
// A register is a root by the kind its creator stated (isRootReg) and nothing else. The
// check verifies each function's kinds before it is compiled (LowIR.verifyKinds: one kind
// per register number, no pending register, joins consistent) and, after it is compiled,
// the uses that need a reference: the object operand of a heap load or store
// (`[R14 + ptr + offset]`), `x + heapBase`, a copy into a register stated a JS value, an argument a builtin declares a heap
// reference (BuiltinMetadata.builtinRootArgMask), an argument of a call of a function of
// the program whose parameter is a root. A register stated Int / RawAddr / Float in such a
// use that is live across a safepoint is a kind error: the collector does not update it,
// and the use after the collection goes through the object's old copy. Errors print
// `[gc-kind-verify]` (=2: with the register's definition); a summary with the stack-map
// totals is printed at exit.
// ---------------------------------------------------------------------------
let private kindCheckMode =
    lazy (
        match System.Environment.GetEnvironmentVariable("JS_GC_KIND_CHECK") with
        | null | "" | "0" -> 0
        | "2" -> 2
        | _ -> 1)

let private kindVerifyEnabled =
    lazy (
        kindCheckMode.Value > 0
        || (match System.Environment.GetEnvironmentVariable("JS_GC_VERIFY") with
            | null | "" | "0" -> false
            | _ -> true))

let mutable private kindCheckFunctions = 0
let mutable private kindVerifyErrors = 0
let mutable private kindUseErrors = 0
let mutable private kindCheckSummaryHooked = false
let private kindCheckSummaryGate = obj()

let private printKindCheckSummary () =
    System.Console.Error.WriteLine("[gc-kind-check] summary functions=" + string kindCheckFunctions
        + " verify-errors=" + string kindVerifyErrors + " use-errors=" + string kindUseErrors)
    System.Console.Error.WriteLine("[gc-kind-check] stack-maps=" + string diagGcStackMapsBuilt
        + " root-slots=" + string diagGcStackMapRootSlots + " max-root-slots=" + string diagGcStackMapMaxRootSlots
        + " bitmap-words=" + string diagGcStackMapBitmapWords)

let private hookKindCheckSummary () =
    if not kindCheckSummaryHooked then
        lock kindCheckSummaryGate (fun () ->
            if not kindCheckSummaryHooked then
                kindCheckSummaryHooked <- true
                System.AppDomain.CurrentDomain.ProcessExit.Add(fun _ -> printKindCheckSummary ()))

/// A short description of what defines each register of `body` (its first definition).
let private describeDefinitions (pars: VReg list) (body: Expr) =
    let found = System.Collections.Generic.Dictionary<VReg, string>()
    for p in pars do found.[p] <- sprintf "param %d" p.Id
    let note v (text: string) = if not (found.ContainsKey v) then found.[v] <- text
    let atomText = function Lit n -> sprintf "%d" n | Vreg a -> sprintf "%O" a
    let work = System.Collections.Generic.Stack<Expr>()
    work.Push body
    while work.Count > 0 do
        let e = work.Pop()
        match e with
        | LetAtom(v, a, _) -> note v (sprintf "copy %s" (atomText a))
        | LetPrim(v, prim, args, _) ->
            let p =
                match prim with
                | LowOp op -> sprintf "%A" op
                | LowIntrinsic i -> sprintf "%A" i
                | _ -> defaultArg (LowIR.primopBuiltinName prim) (sprintf "%A" prim)
            note v (sprintf "%s(%s)" p (args |> List.map atomText |> String.concat ", "))
        | LetLoad(v, w, ptr, _) -> note v (sprintf "load%A [%s]" w (atomText ptr))
        | LetHeapLoad(v, w, ptr, off, _) -> note v (sprintf "heapload%A [%s+%d]" w (atomText ptr) off)
        | Call(v, f, _, _) -> note v ("call " + f)
        | LowIR.MultiLabel blocks -> for (name, pars, _) in blocks do for p in pars do note p ("label parameter " + name)
        | LowIR.Loop(vars, _, _, _, _) -> for v in vars do note v "loop variable"
        | other ->
            match LowIR.exprStep other with
            | ValueSome v, _ -> note v (other.GetType().Name)
            | ValueNone, _ -> ()
        for c in snd (LowIR.exprStep e) do work.Push c
    found

do LowIR.recordRegisterNames <- (kindCheckMode.Value >= 2)

/// Verify the kinds of a function (LowIR.verifyKinds), when the check or JS_GC_VERIFY is on.
let private verifyFunctionKinds (funcName: string) (pars: VReg list) (body: Expr) =
    if kindVerifyEnabled.Value then
        hookKindCheckSummary ()
        for error in LowIR.verifyKinds funcName pars body do
            System.Threading.Interlocked.Increment(&kindVerifyErrors) |> ignore
            eprintfn "[gc-kind-verify] %s" error

/// The uses of `body` that need a heap reference (see above): (register, what the use is).
let private referenceUses (functionsByName: Map<string, FunDef>) (body: Expr) =
    let uses = ResizeArray<VReg * string>()
    let heapBases = System.Collections.Generic.HashSet<VReg>()
    let need (what: string) (atom: Atom) = match atom with Vreg v -> uses.Add((v, what)) | Lit _ -> ()
    let needByParams (callee: string) (args: Atom list) =
        match Map.tryFind callee functionsByName with
        | Some f ->
            List.zip (List.truncate args.Length f.Params) (List.truncate f.Params.Length args)
            |> List.iter (fun (p, a) -> if isRootReg p then need ("argument of " + callee) a)
        | None -> ()
    let work = System.Collections.Generic.Stack<Expr>()
    work.Push body
    while work.Count > 0 do
        let e = work.Pop()
        match e with
        | LetPrim(v, prim, args, _) ->
            match normalizeSemanticPrimop prim, args with
            | LowBuiltin "HeapBase", [] -> heapBases.Add v |> ignore
            | LowOp (IAdd W64), [a; Vreg b] when heapBases.Contains b -> need "x + heapBase" a
            | LowOp (IAdd W64), [Vreg a; b] when heapBases.Contains a -> need "x + heapBase" b
            | LowBuiltin name, _ when not (isHeapRecordConstructorName name) ->
                let mask = BuiltinMetadata.builtinRootArgMask name args.Length
                args |> List.iteri (fun i a -> if mask.[i] then need ("argument of " + name) a)
            | _ -> ()
        // A copy into a register stated a JS value (a `Val` of an integer variable): the source
        // holds what the copy holds.
        | LetAtom(v, (Vreg _ as src), _) when isRootReg v -> need "copied into a JS value" src
        | LetHeapLoad(_, _, ptr, _, _) -> need "heap load" ptr
        | HeapStore(_, ptr, _, _, _) -> need "heap store" ptr
        | Call(_, f, args, _)
        | TailCall(f, args) -> needByParams f args
        | JsCall(_, f, thisArg, args, _) ->
            (match Map.tryFind f functionsByName with
             | Some callee when callee.ThisParam -> needByParams f (thisArg :: args)
             | _ -> needByParams f args)
        | _ -> ()
        for c in snd (LowIR.exprStep e) do work.Push c
    uses

/// Report the registers stated a non-root kind that a use needs as a reference and that are
/// live across a safepoint of the compiled function.
let private checkReferenceUses (funcName: string) (pars: VReg list) (ctx: AllocCtx) (functionsByName: Map<string, FunDef>) (body: Expr) =
    hookKindCheckSummary ()
    System.Threading.Interlocked.Increment(&kindCheckFunctions) |> ignore
    let live = System.Collections.Generic.HashSet<VReg>()
    for e in ctx.AllocSafepointRoots.Entries do for v in e do live.Add v |> ignore
    for e in ctx.JsCallSafepointRoots.Entries do for v in e do live.Add v |> ignore
    // Registers live across a call of a function or an address (any callee may collect).
    let acrossCalls =
        computeSafepointRoots
            (fun node bodyFree ->
                match node with
                | Call(_, f, _, _) when Map.tryFind f ctx.FunctionMaySafepoints = Some false -> None
                | Call(v, _, _, _) | CallIndirect(v, _, _, _) | CallDirect(v, _, _, _) ->
                    Some (liveArrayWithout ctx.LiveRegisters bodyFree v)
                | _ -> None)
            (freeVRegsCached ctx)
            body
    for (_, e) in acrossCalls do for v in e do live.Add v |> ignore
    let reported = System.Collections.Generic.HashSet<int>()
    let defs = lazy (describeDefinitions pars body)
    for (v, what) in referenceUses functionsByName body do
        if not (isRootReg v) && live.Contains v && reported.Add v.Id then
            System.Threading.Interlocked.Increment(&kindUseErrors) |> ignore
            if kindCheckMode.Value >= 2 then
                eprintfn "[gc-kind-verify] %s: v%d is %s, live across a safepoint and used as a reference (%s) name=%s def=%s"
                    funcName v.Id (ValueKind.name v.Kind) what (LowIR.diagnosticRegisterName funcName v.Id)
                    (match defs.Value.TryGetValue v with | true, d -> d | _ -> "?")
            else
                eprintfn "[gc-kind-verify] %s: v%d is %s, live across a safepoint and used as a reference (%s)"
                    funcName v.Id (ValueKind.name v.Kind) what

/// Collect all VRegs of `ValueKind.Float` that are strictly 64-bit IEEE-754 Double
/// (never produced or consumed by 32-bit `Float32*` intrinsics).
let private collectDoubleFloatVRegs (pars: VReg list) (body: Expr) : System.Collections.Generic.HashSet<VReg> =
    let f32Tainted = System.Collections.Generic.HashSet<VReg>()
    let candidates = System.Collections.Generic.HashSet<VReg>()
    let note (v: VReg) =
        if v.Kind = ValueKind.Float then candidates.Add v |> ignore
    for p in pars do note p
    let isFloat32Intr = function
        | Float32Add | Float32Sub | Float32Mul | Float32Div
        | Float32Sqrt | Float32FromInt | Float32ToInt | Float32Cmp
        | Float32Ceil | Float32Floor | Float32Trunc | Float32Nearest
        | Float32Min | Float32Max | Float32ToFloat64 | Float64ToFloat32 -> true
        | _ -> false
    let work = System.Collections.Generic.Stack<Expr>()
    work.Push body
    while work.Count > 0 do
        let node = work.Pop()
        LowIR.nodeRegisters node note
        match node with
        | LetPrim(dst, LowIntrinsic intr, args, _) when isFloat32Intr intr ->
            f32Tainted.Add dst |> ignore
            for a in args do
                match a with
                | Vreg v -> f32Tainted.Add v |> ignore
                | Lit _ -> ()
        | _ -> ()
        iterExprSteps work.Push node
    candidates.ExceptWith f32Tainted
    candidates

let private exprHasProcessSwitch (body: Expr) : bool =
    let mutable found = false
    let work = System.Collections.Generic.Stack<Expr>()
    work.Push body
    while not found && work.Count > 0 do
        let node = work.Pop()
        match node with
        | LetPrim(_, prim, _, _) ->
            match primopBuiltinName prim with
            | Some "process_switch" -> found <- true
            | _ -> ()
        | _ -> ()
        iterExprSteps work.Push node
    found

let private isInlinePureIntrinsic = function
    | MemBarrier | SymbolAddress _
    | FloatSqrt | FloatFromInt | FloatAdd | FloatSub | FloatMul | FloatDiv | FloatToInt | FloatCmp
    | FloatCeil | FloatFloor | FloatTrunc | FloatNearest | FloatMin | FloatMax
    | Float32Add | Float32Sub | Float32Mul | Float32Div | Float32Sqrt
    | Float32FromInt | Float32ToInt | Float32Cmp
    | Float32Ceil | Float32Floor | Float32Trunc | Float32Nearest | Float32Min | Float32Max
    | Float32ToFloat64 | Float64ToFloat32
    | IClz _ | ICtz _ | IPopcnt _ | IRotl _ | IRotr _ -> true
    | _ -> false

/// True when an inline builtin is explicitly audited not to allocate, safepoint,
/// call out to native/host code, or read/clobber `R12`/`R14`.
let private isHeapFreeInlineBuiltin (builtins: BuiltinRegistry) (name: string) (args: Atom list) : bool =
    let isAuditedWasmInline =
        match name with
        | "wasm_checked_effective"
        | "wasm_checked_in_bounds"
        | "wasm_checked_in_bounds_base"
        | "wasm_checked_in_bounds_shared"
        | "wasm_checked_in_bounds_base_shared"
        | "wasm_checked_in_bounds_cached"
        | "wasm_checked_in_bounds_base_cached"
        | "wasm_checked_address"
        | "wasm_checked_address_base"
        | "wasm_checked_address_cached"
        | "wasm_checked_address_base_cached"
        | "wasm_charge_fuel"
        | "wasm_shared_memory_length"
        | "wasm_shared_memory_grow"
        | "wasm_atomic_aligned"
        | "wasm_atomic_fence" -> true
        | _ when name.StartsWith("wasm_tagged_load_", System.StringComparison.Ordinal)
              || name.StartsWith("wasm_tagged_store_", System.StringComparison.Ordinal)
              || name.StartsWith("wasm_atomic_load_", System.StringComparison.Ordinal)
              || name.StartsWith("wasm_atomic_store_", System.StringComparison.Ordinal)
              || name.StartsWith("wasm_atomic_rmw_", System.StringComparison.Ordinal)
              || name.StartsWith("wasm_atomic_cmpxchg_", System.StringComparison.Ordinal) -> true
        | _ -> false
    isAuditedWasmInline
    && lowBuiltinIsInlineOnlyCodegen name args
    && not (lowBuiltinEmitsCallSafepoint builtins name args)
    && (match tryPackInlineBuiltin name with
        | Some entry -> not entry.Allocates && entry.NeverSafepoints
        | None -> false)

/// True when an inline builtin is explicitly audited never to touch `Reg.R2`.
let private isR2FreeInlineBuiltin (name: string) : bool =
    match name with
    | "wasm_checked_effective"
    | "wasm_shared_memory_length"
    | "wasm_atomic_aligned"
    | "wasm_atomic_fence" -> true
    | _ when name.StartsWith("wasm_atomic_load_", System.StringComparison.Ordinal) -> true
    | _ -> false

/// Fixpoint analysis of functions that transitively never touch the GC heap,
/// RuntimeContext (`R12`/`R14`), exceptions, JS ops, indirect calls, or runtime builtins,
/// and have zero GC-root VRegs. Such functions can safely unlock `R12`/`R14` as
/// callee-saved GPRs (preserving caller's heap regs via prologue/epilogue saves!).
let private computeHeapFreeFunctions (builtins: BuiltinRegistry) (prog: Program) : Set<string> =
    let funcsByName = System.Collections.Generic.Dictionary<string, FunDef>(System.StringComparer.Ordinal)
    for f in prog.Functions do funcsByName.[f.Name] <- f
    let locallyPure = System.Collections.Generic.HashSet<string>(System.StringComparer.Ordinal)
    let directCalls = System.Collections.Generic.Dictionary<string, ResizeArray<string>>(System.StringComparer.Ordinal)
    let hasCardBarrier = (GcPolicy.current ()).WriteBarrier <> NoBarrier
    for f in prog.Functions do
        let mutable ok = not f.ThisParam && not f.EnvParam
        for p in f.Params do
            if isRootReg p then ok <- false
        let callees = ResizeArray<string>()
        if ok then
            let work = System.Collections.Generic.Stack<Expr>()
            work.Push f.Body
            while ok && work.Count > 0 do
                let node = work.Pop()
                LowIR.nodeRegisters node (fun v -> if isRootReg v then ok <- false)
                match node with
                | Store((W32 | W64), Vreg _, Vreg _, _) when hasCardBarrier ->
                    // Generational CardTable write barriers read Context.CardTableBase via heapBase (R14)
                    // and clobber R2, so this function depends on R14. `storeBarrierAfter` checks
                    // NonReferenceWords (only for W32), not `not (isRootReg v)`, so keep conservative.
                    ok <- false
                | LetAtom _ | LetLoad _ | Store _ | LetPtrAdd _ | LetStackAlloc _
                | CaseRawBool _ | Switch _ | LowIR.Return _
                | Label _ | LowIR.Goto _ | GotoArgs _ | MultiLabel _ -> ()
                | LetPrim(_, LowOp _, _, _) -> ()
                | LetPrim(_, LowIntrinsic intr, _, _) when isInlinePureIntrinsic intr -> ()
                | LetPrim(_, LowBuiltin name, args, _) when isHeapFreeInlineBuiltin builtins name args -> ()
                | Call(_, target, _, _)
                | TailCall(target, _) ->
                    if funcsByName.ContainsKey target then callees.Add target
                    else ok <- false
                | _ -> ok <- false
                if ok then iterExprSteps work.Push node
        if ok then
            locallyPure.Add f.Name |> ignore
            directCalls.[f.Name] <- callees
    // Transitive closure: drop any function that calls a non-heap-free callee
    let mutable changed = true
    while changed do
        changed <- false
        let toRemove = ResizeArray<string>()
        for fn in locallyPure do
            let callees = directCalls.[fn]
            let mutable allOk = true
            for c in callees do
                if not (locallyPure.Contains c) then allOk <- false
            if not allOk then toRemove.Add fn
        for fn in toRemove do
            locallyPure.Remove fn |> ignore
            changed <- true
    Set.ofSeq locallyPure

/// True when `Reg.R2` is never used as scratch anywhere in `body` (so a heap-free
/// function can safely unlock `Reg.R2` as an additional caller-saved GPR!).
let private canAllocateR2InFunc (isHeapFree: bool) (body: Expr) : bool =
    if not isHeapFree || not (unlockRegsEnabled ()) then false
    else
        let mutable ok = true
        let work = System.Collections.Generic.Stack<Expr>()
        work.Push body
        while ok && work.Count > 0 do
            let node = work.Pop()
            match node with
            | Switch _ -> ok <- false
            | LetPrim(_, LowOp(IDiv _ | IDivU _ | IRem _ | IRemU _), _, _) -> ok <- false
            | LetPrim(_, LowIntrinsic(FloatCmp | Float32Cmp), _, _) -> ok <- false
            | LetPrim(_, LowBuiltin name, _, _) when not (isR2FreeInlineBuiltin name) -> ok <- false
            | _ -> ()
            if ok then iterExprSteps work.Push node
        ok

/// Fixpoint analysis of functions that transitively never throw or unwind across frames.
/// Functions NOT in this set keep caller-saved FPRs (F2..F7) available, while withholding
/// AllocCalleeSavedFP (F8..F15) and ARM64 ExtraAllocCalleeSaved (R21..R25) so ThrowWithUnwind
/// cannot silently clobber live caller values in registers not saved by catchRootFrame.
let private computeThrowFreeFunctions (builtins: BuiltinRegistry) (prog: Program) : System.Collections.Generic.HashSet<string> =
    let funcsByName = System.Collections.Generic.Dictionary<string, FunDef>(System.StringComparer.Ordinal)
    for f in prog.Functions do funcsByName.[f.Name] <- f
    let locallyThrowFree = System.Collections.Generic.HashSet<string>(System.StringComparer.Ordinal)
    let directCalls = System.Collections.Generic.Dictionary<string, ResizeArray<string>>(System.StringComparer.Ordinal)
    for f in prog.Functions do
        let mutable ok = true
        let callees = ResizeArray<string>()
        let work = System.Collections.Generic.Stack<Expr>()
        work.Push f.Body
        while ok && work.Count > 0 do
            let node = work.Pop()
            match node with
            | Throw _ | ThrowWithUnwind _
            | CallIndirect _ | CallDirect _
            | JsCall _ | JsCallIndirect _
            | TailJump _
            | LetICGet _ | LetICSet _ ->
                ok <- false
            | LetJsNewArray(_, elems, _) when elems.Length >= smallArrayLengthSentinel ->
                ok <- false
            | LetPrim(_, LowOp _, _, _) -> ()
            | LetPrim(_, LowIntrinsic intr, _, _) when isInlinePureIntrinsic intr -> ()
            | LetPrim(_, LowIntrinsic _, _, _) -> ok <- false
            | LetPrim(_, LowJsOp _, _, _) -> ok <- false
            | LetPrim(_, LowBuiltin name, args, _) ->
                if lowBuiltinIsInlineOnlyCodegen name args && name <> "__rbt_preempt_poll" && name <> "HeapExhausted" then ()
                elif name = "wasm_link_call" || name = "wasm_import_call" then ()
                elif isHeapRecordConstructorName name then ()
                elif not (lowBuiltinEmitsCallSafepoint builtins name args)
                     && not (BuiltinRegistry.isRegistered builtins name)
                     && CodegenThread.AotState.IsNone then ()
                else ok <- false
            | Call(_, target, _, _)
            | TailCall(target, _) ->
                if funcsByName.ContainsKey target then callees.Add target
                else ok <- false
            | _ -> ()
            if ok then iterExprSteps work.Push node
        if ok then
            locallyThrowFree.Add f.Name |> ignore
            directCalls.[f.Name] <- callees
    // Transitive closure: drop any function that calls a non-throw-free callee
    let mutable changed = true
    while changed do
        changed <- false
        let toRemove = ResizeArray<string>()
        for fn in locallyThrowFree do
            let callees = directCalls.[fn]
            let mutable allOk = true
            for c in callees do
                if not (locallyThrowFree.Contains c) then allOk <- false
            if not allOk then toRemove.Add fn
        for fn in toRemove do
            locallyThrowFree.Remove fn |> ignore
            changed <- true
    locallyThrowFree

/// Compute target-aware per-function GPR and FP register pools.
let private computeRegPools
    (isMainEntry: bool)
    (exnChainSlot: int option)
    (isHeapFree: bool)
    (isThrowFree: bool)
    (allowR2: bool)
    (hasProcessSwitch: bool) =
    let unlock = unlockRegsEnabled ()
    let extraCaller =
        if not isMainEntry && exnChainSlot.IsNone && unlock then Js.Asm.Abi.extraAllocCallerSaved ()
        else []
    let extraCallee =
        if not isMainEntry && exnChainSlot.IsNone && unlock && isThrowFree then Js.Asm.Abi.extraAllocCalleeSaved ()
        else []
    let r2Extra =
        if not isMainEntry && exnChainSlot.IsNone && allowR2 then [ Reg.R2 ]
        else []
    let heapCalleeExtra =
        if not isMainEntry && exnChainSlot.IsNone && unlock && isHeapFree && Js.Asm.Abi.canUnlockHeapRegs () then
            [ Reg.R12; Reg.R14 ]
        else []
    let callerRegs = callerSavedAllocatableRegs @ extraCaller @ r2Extra
    let calleeRegs = calleeSavedAllocatableRegs @ extraCallee @ heapCalleeExtra
    let allRegs = callerRegs @ calleeRegs
    let callerSet = System.Collections.Generic.HashSet<Reg>(callerRegs)
    callerSet.Add Reg.R2 |> ignore
    let mutable callerMask = 0
    for r in callerSet do callerMask <- callerMask ||| (1 <<< int r)
    let calleeSet = Set.ofList calleeRegs

    let useFp = fpRegAllocEnabled () && exnChainSlot.IsNone && not hasProcessSwitch
    let callerFRegs =
        if useFp then Js.Asm.Abi.allocCallerSavedFP () else []
    let calleeFRegs =
        if useFp && not isMainEntry && isThrowFree then Js.Asm.Abi.allocCalleeSavedFP () else []
    let allFRegs = callerFRegs @ calleeFRegs
    (callerRegs, calleeRegs, allRegs, callerSet, calleeSet, callerMask,
     callerFRegs, calleeFRegs, allFRegs, Set.ofList callerFRegs, Set.ofList calleeFRegs)

/// Compile a standalone function with internal calling convention
/// Used for builtins - no main wrapper, just the function itself
/// Args passed on stack at [rbp+16], [rbp+24], ...
let compileFunctionToBytes (backend: IBackend) (builtins: BuiltinRegistry) (func: FunDef) : byte[] =
    let func = { func with Body = LowIR.normalizeSemanticBuiltins func.Body }
    CodegenThread.CurrentRootTraceFilter <- rootTraceFuncSetting () |> Option.ofObj
    CodegenThread.CurrentCompileFuncName <- func.Name
    verifyFunctionKinds func.Name func.Params func.Body
    let initialStackOffset = Frame.firstInternalSpillSlot
    let exnChainSlot = exnChainSlotFor initialStackOffset func.Body
    let labelLiveIns = labelLiveInsForEdges true func.Body
    let labelLiveInsFreeVRegs = functionFreeVRegs labelLiveIns func.Body
    let struct (bindCounts, nonRefs) = bindingFacts labelLiveIns.Registers func.Params func.Body
    let zeroDeadRefSlots = (GcPolicy.current ()).ZeroDeadRefSlots
    let callerSetBase = System.Collections.Generic.HashSet<Reg>(callerSavedRegSet)
    let ctx = {
        FreeRegs = callerSavedAllocatableRegs
        FreeFRegs = []
        FreeStackSlots = []
        FreeRootStackSlots = []
        SpillColors = None
        CallerSavedRegs = callerSavedAllocatableRegs
        CalleeSavedRegs = []
        AllocatableRegs = callerSavedAllocatableRegs
        CallerSavedRegSet = callerSetBase
        CalleeSavedRegSet = Set.empty
        CallerSavedRegMask = callerSavedRegMask
        CallerSavedFRegs = []
        CalleeSavedFRegs = []
        AllocatableFRegs = []
        CallerSavedFRegSet = Set.empty
        CalleeSavedFRegSet = Set.empty
        DoubleFloatVRegs = System.Collections.Generic.HashSet()
        IsHeapFree = false
        ReturnsFloat = false
        LocalRaEnabled = localRaEnabled()
        ZeroDeadRefSlots = zeroDeadRefSlots
        DirectCompareBranchEnabled = directCompareBranchEnabled()
        DirectCompareBranchW32Enabled = directCompareBranchW32Enabled()
        DirectPrimBranchEnabled = directPrimBranchEnabled()
        AsciiPredicateBranchEnabled = asciiPredicateBranchEnabled()
        LiveCallerSavesEnabled = liveCallerSavesEnabled()
        CallRootFramesEnabled = callRootFramesEnabled()
        InlineUnreferencedMultiLabelEntryEnabled = inlineUnreferencedMultiLabelEntryEnabled()
        VRegLoc = System.Collections.Generic.Dictionary()
        LocUsers = System.Collections.Generic.Dictionary()
        VRegBindCounts = bindCounts
        NonReferenceWords = nonRefs
        KnownAllocPtrs = System.Collections.Generic.HashSet()
        KnownFreshHeapRefs = System.Collections.Generic.HashSet()
        KnownYoungHeapRefs = System.Collections.Generic.HashSet()
        GcHomes = System.Collections.Generic.Dictionary()
        ReleaseProtected = System.Collections.Generic.HashSet()
        LabelLiveIns = labelLiveIns.LiveIns
        LiveRegisters = labelLiveIns.Registers
        FreeVRegsCache = labelLiveInsFreeVRegs
        LabelRefCounts = computeLabelRefCounts func.Body
        FunctionMaySafepoints = Map.empty
        DirectRegCallSigs = Map.empty
        AllocSafepointRoots = computeAllocSafepointRootsWithLabelLiveIns labelLiveIns (freeOfCache labelLiveIns labelLiveInsFreeVRegs) func.Body
        NextAllocSafepoint = 0
        JsCallSafepointRoots = computeCallSafepointRootsWithLabelLiveIns builtins labelLiveIns (freeOfCache labelLiveIns labelLiveInsFreeVRegs) func.Body
        NextJsCallSafepoint = 0
        StackOffset = stackOffsetAfterReservedSlots initialStackOffset exnChainSlot
        InitialStackOffset = initialStackOffset
        ExnChainSlot = exnChainSlot
        IsMainEntry = false
        ArgsAreaRoot = false
        AllocatedCallerSaved = System.Collections.Generic.HashSet()
        UsedCalleeSaved = System.Collections.Generic.HashSet()
        AllocatedCallerSavedFRegs = System.Collections.Generic.HashSet()
        UsedCalleeSavedFRegs = System.Collections.Generic.HashSet()
        VRegsLiveAcrossCalls = System.Collections.Generic.HashSet()
        CallCrossings = System.Collections.Generic.Dictionary()
        ForceStackVRegs = System.Collections.Generic.HashSet()
        CalleeSaveSlots = System.Collections.Generic.Dictionary()
        CalleeSaveFSlots = System.Collections.Generic.Dictionary()
        RematFrameAddrs = System.Collections.Generic.Dictionary()
        EpilogueBlock = None
        TailCallTrampolines = ResizeArray()
        TailJumpTrampolines = ResizeArray()
        GcStackMapCount = 0
        GcStackMapRootSlots = 0
        GcStackMapBitmapWords = 0
        LocalRaReleases = 0
        LocalRaRegReuses = 0
        LocalRaStackReuses = 0
    }
    planSpills ctx func.Params func.Body


    // Load parameters from stack into vregs
    let loadParams =
        func.Params |> List.mapi (fun i p ->
            let offset = 16 + i * 8
            let loc = allocate ctx p
            match loc with
            | InReg reg ->
                Frame.loadSlot reg offset
            | InFReg dstF ->
                Instr(Masm.fLoad Machine.Double dstF (Mem.at framePtr offset))
            | Stack stackOffset ->
                seqList [
                    Frame.loadSlot Reg.R0 offset
                    storeTo ctx (Stack stackOffset)
                ]
            | RematConst _ | RematFrameAddr _ -> Nil
        ) |> seqList

    let body = compile ctx builtins func.Body
    CodegenThread.CurrentCompileFuncName <- ""

    // Compute exact frame size after compilation
    let frameSize = computeFrameSize ctx initialStackOffset
    let prologue = seqList [
        (Frame.enter ())
        genStackAlloc func.Name frameSize
        genFrameInit ctx initialStackOffset frameSize
        saveEntryExnChain ctx
    ]

    let full = seqList [prologue; loadParams; body]
    Js.Asm.StructuredAsm.compile backend func.Name full

/// Generate JsCall convention param loading for a function
/// Frame layout: [RBP+16]=thisArg, [RBP+24]=argCount, [RBP+32+]=args
/// For closures: args = [env, userArg0, userArg1, ...], argCount includes env
/// For non-closures: args = [userArg0, userArg1, ...], argCount = user args only
let private genJsCallParamLoad (ctx: AllocCtx) (func: FunDef) : S =
    let paramLocs = func.Params |> List.map (allocate ctx)
    // When ThisParam: param 0 from [RBP+16], params 1+ from [RBP+32+]
    let thisOff = if func.ThisParam then 1 else 0
    let envOff = if func.EnvParam then 1 else 0
    // "user params" here means everything loaded from [RBP+32+]: env + actual user params
    let allStackParams = func.Params.Length - thisOff  // includes env if present
    let loadThisParam =
        if func.ThisParam then
            match paramLocs.[0] with
            | InReg reg -> Frame.loadSlot reg Frame.thisSlot
            | InFReg dstF -> Instr(Masm.fLoad Machine.Double dstF (Mem.at framePtr Frame.thisSlot))
            | Stack stackOff ->
                seqList [
                    Frame.loadSlot Reg.R0 Frame.thisSlot
                    storeTo ctx (Stack stackOff)
                ]
            | RematConst _ | RematFrameAddr _ -> Nil
        else Nil
    let loadStackParam i =  // i is 0-based index into [RBP+32+] (includes env at i=0 for closures)
        let offset = 32 + i * 8
        let paramIdx = i + thisOff
        match paramLocs.[paramIdx] with
        | InReg reg ->
            Frame.loadSlot reg offset
        | InFReg dstF ->
            Instr(Masm.fLoad Machine.Double dstF (Mem.at framePtr offset))
        | Stack stackOff ->
            seqList [
                Frame.loadSlot Reg.R0 offset
                storeTo ctx (Stack stackOff)
            ]
        | RematConst _ | RematFrameAddr _ -> Nil
    let setStackUndefined i =
        let paramIdx = i + thisOff
        match paramLocs.[paramIdx] with
        | InReg reg -> Instr(Mc.movImmFixed reg 3UL)
        | InFReg _ as loc ->
            seqList [ Instr(Mc.movImmFixed Reg.R0 3UL); storeTo ctx loc ]
        | Stack stackOff ->
            seqList [
                Instr(Mc.movImmFixed Reg.R0 3UL)
                storeTo ctx (Stack stackOff)
            ]
        | RematConst _ | RematFrameAddr _ -> Nil
    if allStackParams = 0 then loadThisParam
    else
        let pl s = func.Name + "_p" + s
        // For closures: env is always present (caller always passes it), so we only need
        // slow-path checking for the user params after the env.
        // Load env unconditionally, then check remaining arg count for user params.
        let loadEnvParam =
            if func.EnvParam then loadStackParam 0
            else Nil
        // User params start at index envOff in the stack params
        let userParamCount = allStackParams - envOff
        if userParamCount = 0 then
            seqList [loadThisParam; loadEnvParam]
        else
        let slowBlocks =
            let initBlock =
                (pl "slow", seqList [
                    // Set all user params (after env) to undefined
                    yield! [0 .. userParamCount - 1] |> List.map (fun i -> setStackUndefined (i + envOff))
                    Frame.loadArgCount Reg.R0
                    // Need at least (1 + envOff) args to have the first user param
                    Instr(Mc.movImmFixed Reg.R1 (uint64 (1 + envOff)))
                    Br(Cond.CLess(Reg.R0, Reg.R1), pl "done", pl "s1")
                ])
            let loadBlocks =
                [0 .. userParamCount - 1] |> List.map (fun i ->
                    if i < userParamCount - 1 then
                        (pl (sprintf "s%d" (i + 1)), seqList [
                            loadStackParam (i + envOff)
                            Frame.loadArgCount Reg.R0
                            Instr(Mc.movImmFixed Reg.R1 (uint64 (i + 2 + envOff)))
                            Br(Cond.CLess(Reg.R0, Reg.R1), pl "done", pl (sprintf "s%d" (i + 2)))
                        ])
                    else
                        (pl (sprintf "s%d" (i + 1)), seqList [
                            loadStackParam (i + envOff)
                            Goto (pl "done")
                        ])
                )
            initBlock :: loadBlocks
        seqList [
            loadThisParam
            loadEnvParam
            LabelBlock ([
                (pl "chk", seqList [
                    Frame.loadArgCount Reg.R0
                    // argCount includes env; we need argCount >= userParamCount + envOff
                    Instr(Mc.movImmFixed Reg.R1 (uint64 (userParamCount + envOff)))
                    Br(Cond.CLess(Reg.R0, Reg.R1), pl "slow", pl "fast")
                ])
                (pl "fast", seqList [
                    yield! [0 .. userParamCount - 1] |> List.map (fun i -> loadStackParam (i + envOff))
                    Goto (pl "done")
                ])
            ] @ slowBlocks @ [(pl "done", Nil)])
        ]

let private usesDirectCallAbi (jsCallConvention: bool) (func: FunDef) =
    (not jsCallConvention) || func.DirectCallAbi

let private usesDirectRegCallAbi (directRegCallSigs: Map<string, DirectCallSig>) (func: FunDef) =
    Map.containsKey func.Name directRegCallSigs

/// Compute the internal register-passing calling convention (`DirectCallSig`) for every
/// known direct-only function in `prog`.
///   - Passes up to N integer/tagged args in `Abi.internalArgRegs ()` (6 on x64/PPC, 8 on ARM64).
///   - Passes up to M Double float args in `Abi.internalFArgRegs ()` (6 on x64-SysV/ARM64/PPC, 4 on Win64).
///   - Spills ONLY overflow args to the stack at `[FP + 16 + 8 * overflowIdx]`.
///   - Returns Double float directly in `FReg.F0` when all return paths produce a Double float.
///   - Strictly excludes indirectly callable, exported (`ExportedSymbols`, `NoAllocSysVExports`),
///     `functionEntry`, `ThisParam`, and `LetArgsBase` functions so external/closure/FFI ABIs stay 100% intact.
let private directRegCallSigsForProgram (jsCallConvention: bool) (functionEntry: string option) (prog: Program) : Map<string, DirectCallSig> =
    let isClosedProgram =
        jsCallConvention
        || CodegenThread.AotState.IsSome
        || (match prog.Main with
            | LowIR.Return(Lit _) -> false
            | _ -> true)
    if directCallRegisterArgsEnabled() && isClosedProgram then
        let paramsByName = System.Collections.Generic.Dictionary<string, int>(System.StringComparer.Ordinal)
        for f in prog.Functions do
            paramsByName.[f.Name] <- f.Params.Length
        let indirectlyCallable = System.Collections.Generic.HashSet<string>(System.StringComparer.Ordinal)
        let directlyCalled = System.Collections.Generic.HashSet<string>(System.StringComparer.Ordinal)
        let scanExpr (expr: Expr) =
            let work = System.Collections.Generic.Stack<Expr>()
            work.Push expr
            while work.Count > 0 do
                let node = work.Pop()
                match node with
                | LetFuncAddr(_, fn, _)
                | LetHeapRecord(_, { Kind = BuiltinMetadata.ClosureSlots _; Ctor = fn }, _, _)
                | JsCall(_, fn, _, _, _) ->
                    indirectlyCallable.Add fn |> ignore
                | Call(_, fn, args, _)
                | TailCall(fn, args) ->
                    directlyCalled.Add fn |> ignore
                    match paramsByName.TryGetValue fn with
                    | true, paramCount when args.Length <> paramCount ->
                        indirectlyCallable.Add fn |> ignore
                    | _ -> ()
                | _ -> ()
                pushCodegenChildren work.Push node
        scanExpr prog.Main
        for f in prog.Functions do
            scanExpr f.Body
        for KeyValue(fn, _) in LowerToLowIR.getLinearityFuncTableIndices () do
            indirectlyCallable.Add fn |> ignore
        let allowEnv = directCallRegisterEnvArgsEnabled()
        let aotExcluded =
            match CodegenThread.AotState with
            | Some aot ->
                let sysV = aot.Options.NoAllocSysVExports |> List.map (fun s -> s.InternalLabel) |> Set.ofList
                Set.union sysV aot.Options.ExportedSymbols
            | None -> Set.empty
        let entryExcluded =
            match functionEntry with
            | Some name -> Set.singleton name
            | None -> Set.empty
        let gpRegs = directCallArgRegs ()
        let fpRegs = directCallFArgRegs ()
        let useFpArgs = fpRegAllocEnabled ()

        let eligibleFuncs =
            prog.Functions
            |> List.filter (fun f ->
                usesDirectCallAbi jsCallConvention f
                && (jsCallConvention || CodegenThread.AotState.IsSome || directlyCalled.Contains f.Name)
                && not f.ThisParam
                && (not f.EnvParam || allowEnv)
                && not (indirectlyCallable.Contains f.Name)
                && not (aotExcluded.Contains f.Name)
                && not (entryExcluded.Contains f.Name)
                && not (exprReadsArgsArea f.Body))

        let eligibleSet = eligibleFuncs |> List.map (fun f -> f.Name) |> Set.ofList
        let dblSets = System.Collections.Generic.Dictionary<string, System.Collections.Generic.HashSet<VReg>>(System.StringComparer.Ordinal)
        for f in eligibleFuncs do
            dblSets.[f.Name] <-
                if useFpArgs && (exnChainSlotFor Frame.firstInternalSpillSlot f.Body).IsNone && not (exprHasProcessSwitch f.Body) then
                    collectDoubleFloatVRegs f.Params f.Body
                else
                    System.Collections.Generic.HashSet()

        let retFloat = System.Collections.Generic.Dictionary<string, bool>(System.StringComparer.Ordinal)
        let tailCallees = System.Collections.Generic.Dictionary<string, ResizeArray<string>>(System.StringComparer.Ordinal)
        for f in eligibleFuncs do
            let dbls = dblSets.[f.Name]
            let mutable allReturnsDouble = useFpArgs && dbls.Count > 0
            let mutable hasReturnOrTail = false
            let tcs = ResizeArray<string>()
            if allReturnsDouble then
                let work = System.Collections.Generic.Stack<Expr>()
                work.Push f.Body
                while allReturnsDouble && work.Count > 0 do
                    let node = work.Pop()
                    match node with
                    | Return(Vreg v) ->
                        hasReturnOrTail <- true
                        if not (dbls.Contains v) then allReturnsDouble <- false
                    | Return(Lit _) ->
                        hasReturnOrTail <- true
                        allReturnsDouble <- false
                    | TailCall(g, _) ->
                        hasReturnOrTail <- true
                        if eligibleSet.Contains g then tcs.Add g
                        else allReturnsDouble <- false
                    | TailJump _ ->
                        hasReturnOrTail <- true
                        allReturnsDouble <- false
                    | _ -> iterExprSteps work.Push node
            retFloat.[f.Name] <- allReturnsDouble && hasReturnOrTail
            tailCallees.[f.Name] <- tcs

        let mutable changed = true
        while changed do
            changed <- false
            for f in eligibleFuncs do
                if retFloat.[f.Name] then
                    for g in tailCallees.[f.Name] do
                        if not (retFloat.ContainsKey g && retFloat.[g]) then
                            retFloat.[f.Name] <- false
                            changed <- true

        eligibleFuncs
        |> List.map (fun f ->
            let dbls = dblSets.[f.Name]
            let mutable gpIdx = 0
            let mutable fpIdx = 0
            let mutable stackIdx = 0
            let argLocs = Array.zeroCreate<DirectArgLoc> f.Params.Length
            f.Params |> List.iteri (fun i p ->
                if useFpArgs && dbls.Contains p then
                    if fpIdx < fpRegs.Length then
                        argLocs.[i] <- ArgFpr fpRegs.[fpIdx]
                        fpIdx <- fpIdx + 1
                    else
                        argLocs.[i] <- ArgStack stackIdx
                        stackIdx <- stackIdx + 1
                else
                    if gpIdx < gpRegs.Length then
                        argLocs.[i] <- ArgGpr gpRegs.[gpIdx]
                        gpIdx <- gpIdx + 1
                    else
                        argLocs.[i] <- ArgStack stackIdx
                        stackIdx <- stackIdx + 1)
            f.Name, { ArgLocs = argLocs; OverflowCount = stackIdx; ReturnsFloat = retFloat.[f.Name] })
        |> Map.ofList
    else
        Map.empty

// Test entry points for the safepoint passes (test-cps LowCodeGenSafepointPassTests).
let getRuntimeContextAddress () = runtimeContextAddress
let rematerializeAddressesForTesting (builtins: BuiltinRegistry) (prog: Program) : Program =
    rematerializeAddressesAcrossSafepoints builtins (inferFunctionMaySafepoints builtins prog) prog

/// Compile a program with function definitions
let compileProgramToBytes (backend: IBackend) (builtins: BuiltinRegistry) (prog: Program) (jsCallConvention: bool) : byte[] =
    let directPrimBranch = directPrimBranchEnabled()
    let prog = LowIR.normalizeSemanticBuiltinProgram prog
    // Self tail calls become jumps (a join block with GotoArgs), before the passes that read joins.
    let prog = LowIR.selfTailCallsToLoops prog
    let prog =
        if System.Environment.GetEnvironmentVariable("JS_LOWIR_SIBLING_TCO") <> "0" then
            LowIR.rewriteSiblingTailCalls jsCallConvention Set.empty prog
        else prog
    let prog =
        if System.Environment.GetEnvironmentVariable("JS_LOWIR_SWITCH") <> "0" then
            LowIR.recognizeSwitches prog
        else prog
    let prog =
        match preemptPollSkip with
        | Some skip -> LowIR.insertPreemptPolls skip prog
        | None -> prog
    // Before join arguments become assignments: the address classification wants
    // join parameters as parameters.
    let prog = rematerializeAddressesAcrossSafepoints builtins (inferFunctionMaySafepoints builtins prog) prog
    let prog = prog |> LowIR.lowerProgramGotoArgsToAssignments
    let functionMaySafepoints = inferFunctionMaySafepoints builtins prog
    let functionsByName = prog.Functions |> List.map (fun f -> f.Name, f) |> Map.ofList
    // Collect internal function labels referenced by calls/func-addr so we can
    // materialize any missing synthesized stubs (e.g. S_fn*) instead of failing
    // during StructuredAsm label resolution.
    let collectReferencedFuncLabels (e: Expr) : Set<string> =
        let refs = System.Collections.Generic.HashSet<string>()
        let work = System.Collections.Generic.Stack<Expr>()
        work.Push(e)
        while work.Count > 0 do
            let mutable cur = work.Pop()
            let mutable linear = true
            while linear do
                match cur with
                | LetAtom(_, _, b) | LetPrim(_, _, _, b) | LetLoad(_, _, _, b) | Store(_, _, _, b)
                | LetPtrAdd(_, _, _, b) | LetHeapLoad(_, _, _, _, b) | HeapStore(_, _, _, _, b)
                | LetAllocPtr(_, b) | SetAllocPtr(_, b) | LetStackAlloc(_, _, b)
                | LetArgCount(_, b) | LetArgsBase(_, b)
                | LetJsNewArray(_, _, b) | LetHeapRecord(_, _, _, b)
                | LetICGet(_, _, _, _, b) | LetICSet(_, _, _, _, _, _, _, b) | CallIndirect(_, _, _, b)
                | CallDirect(_, _, _, b) | JsCallIndirect(_, _, _, _, b)
                | PushCatch(_, b) | PopCatch(b) ->
                    cur <- b
                | LetFuncAddr(_, fn, b) ->
                    refs.Add(fn) |> ignore
                    cur <- b
                | Call(_, fn, _, b) | JsCall(_, fn, _, _, b) ->
                    refs.Add(fn) |> ignore
                    cur <- b
                | TailCall(fn, _) ->
                    refs.Add(fn) |> ignore
                    linear <- false
                | TailJump _ ->
                    linear <- false
                | Label(_, b) ->
                    cur <- b
                | CaseTaggedBool(_, thn, els)
                | CaseRawBool(_, thn, els) ->
                    work.Push(els)
                    cur <- thn
                | Switch(_, _, cases, def) ->
                    work.Push(def)
                    for _, arm in cases do work.Push(arm)
                    linear <- false
                | MultiLabel blocks ->
                    for (_, _, b) in blocks do work.Push(b)
                    linear <- false
                | Loop(_, _, _, body, after) ->
                    work.Push(after)
                    cur <- body
                | PushCatchFrame(_, _, body, afterBody) ->
                    work.Push(afterBody)
                    cur <- body
                | LowIR.Return _ | TailJump _ | LowIR.Goto _ | LowIR.GotoArgs _ | LowIR.Throw _ | LowIR.ThrowWithUnwind _ ->
                    linear <- false
        refs |> Seq.toList |> Set.ofList

    // Compile each function as a labeled block
    let swFuncs = System.Diagnostics.Stopwatch.StartNew()
    let funcBlocks =
        let out = ResizeArray<_>()
        let totalFuncs = prog.Functions.Length
        for i = 0 to totalFuncs - 1 do
            if i > 0 && i % 100 = 0 then
                System.Console.Error.WriteLine("[codegen-funcs] " + string i + "/" + string totalFuncs + " ("
                    + string swFuncs.ElapsedMilliseconds + "ms)")
            let func = prog.Functions.[i]
            let initialStackOffset = Frame.firstInternalSpillSlot
            let exnChainSlot = exnChainSlotFor initialStackOffset func.Body
            let labelLiveIns = labelLiveInsForEdges true func.Body
            let labelLiveInsFreeVRegs = functionFreeVRegs labelLiveIns func.Body
            let struct (bindCounts, nonRefs) = bindingFacts labelLiveIns.Registers func.Params func.Body
            let zeroDeadRefSlots = (GcPolicy.current ()).ZeroDeadRefSlots
            let callerSetBase = System.Collections.Generic.HashSet<Reg>(callerSavedRegSet)
            let ctx = {
                FreeRegs = callerSavedAllocatableRegs
                FreeFRegs = []
                FreeStackSlots = []
                FreeRootStackSlots = []
                SpillColors = None
                CallerSavedRegs = callerSavedAllocatableRegs
                CalleeSavedRegs = []
                AllocatableRegs = callerSavedAllocatableRegs
                CallerSavedRegSet = callerSetBase
                CalleeSavedRegSet = Set.empty
                CallerSavedRegMask = callerSavedRegMask
                CallerSavedFRegs = []
                CalleeSavedFRegs = []
                AllocatableFRegs = []
                CallerSavedFRegSet = Set.empty
                CalleeSavedFRegSet = Set.empty
                DoubleFloatVRegs = System.Collections.Generic.HashSet()
                IsHeapFree = false
                ReturnsFloat = false
                LocalRaEnabled = localRaEnabled()
                ZeroDeadRefSlots = zeroDeadRefSlots
                DirectCompareBranchEnabled = directCompareBranchEnabled()
                DirectCompareBranchW32Enabled = directCompareBranchW32Enabled()
                DirectPrimBranchEnabled = directPrimBranch
                AsciiPredicateBranchEnabled = asciiPredicateBranchEnabled()
                LiveCallerSavesEnabled = liveCallerSavesEnabled()
                CallRootFramesEnabled = callRootFramesEnabled()
                InlineUnreferencedMultiLabelEntryEnabled = inlineUnreferencedMultiLabelEntryEnabled()
                VRegLoc = System.Collections.Generic.Dictionary()
                LocUsers = System.Collections.Generic.Dictionary()
                VRegBindCounts = bindCounts
                NonReferenceWords = nonRefs
                KnownAllocPtrs = System.Collections.Generic.HashSet()
                KnownFreshHeapRefs = System.Collections.Generic.HashSet()
                KnownYoungHeapRefs = System.Collections.Generic.HashSet()
                GcHomes = System.Collections.Generic.Dictionary()
                ReleaseProtected = System.Collections.Generic.HashSet()
                LabelLiveIns = labelLiveIns.LiveIns
                LiveRegisters = labelLiveIns.Registers
                FreeVRegsCache = labelLiveInsFreeVRegs
                LabelRefCounts = computeLabelRefCounts func.Body
                FunctionMaySafepoints = functionMaySafepoints
                DirectRegCallSigs = Map.empty
                AllocSafepointRoots = computeAllocSafepointRootsWithLabelLiveIns labelLiveIns (freeOfCache labelLiveIns labelLiveInsFreeVRegs) func.Body
                NextAllocSafepoint = 0
                JsCallSafepointRoots = computeCallSafepointRootsWithLabelLiveIns builtins labelLiveIns (freeOfCache labelLiveIns labelLiveInsFreeVRegs) func.Body
                NextJsCallSafepoint = 0
                StackOffset = stackOffsetAfterReservedSlots initialStackOffset exnChainSlot
                InitialStackOffset = initialStackOffset
                ExnChainSlot = exnChainSlot
                IsMainEntry = false
                ArgsAreaRoot = argsAreaRootFrameEnabled.Value && not (usesDirectCallAbi jsCallConvention func) && exprReadsArgsArea func.Body
                AllocatedCallerSaved = System.Collections.Generic.HashSet()
                UsedCalleeSaved = System.Collections.Generic.HashSet()
                AllocatedCallerSavedFRegs = System.Collections.Generic.HashSet()
                UsedCalleeSavedFRegs = System.Collections.Generic.HashSet()
                VRegsLiveAcrossCalls = System.Collections.Generic.HashSet()
                CallCrossings = System.Collections.Generic.Dictionary()
                ForceStackVRegs = System.Collections.Generic.HashSet()
                CalleeSaveSlots = System.Collections.Generic.Dictionary()
                CalleeSaveFSlots = System.Collections.Generic.Dictionary()
                RematFrameAddrs = System.Collections.Generic.Dictionary()
                EpilogueBlock = None
                TailCallTrampolines = ResizeArray()
                TailJumpTrampolines = ResizeArray()
                GcStackMapCount = 0
                GcStackMapRootSlots = 0
                GcStackMapBitmapWords = 0
                LocalRaReleases = 0
                LocalRaRegReuses = 0
                LocalRaStackReuses = 0
            }
            planSpills ctx func.Params func.Body

            // Load parameters into vregs
            let loadParams =
                if usesDirectCallAbi jsCallConvention func then
                    // Old Call convention: params at [RBP+16+i*8]
                    func.Params |> List.mapi (fun i p ->
                        let offset = 16 + i * 8
                        let loc = allocate ctx p
                        match loc with
                        | InReg reg ->
                            Frame.loadSlot reg offset
                        | InFReg dstF ->
                            Instr(Masm.fLoad Machine.Double dstF (Mem.at framePtr offset))
                        | Stack stackOffset ->
                            seqList [
                                Frame.loadSlot Reg.R0 offset
                                storeTo ctx (Stack stackOffset)
                            ]
                        | RematConst _ | RematFrameAddr _ -> Nil
                    ) |> seqList
                else
                    // JsCall convention: [RBP+16]=thisArg, [RBP+24]=argCount, [RBP+32+i*8]=args
                    genJsCallParamLoad ctx func

            // Function body
            let body =
                try
                    compile ctx builtins func.Body
                with ex ->
                    failwithf "Error compiling function '%s' with %d params: %s" func.Name func.Params.Length ex.Message
            verifyFunctionKinds func.Name func.Params func.Body
            if kindVerifyEnabled.Value then checkReferenceUses func.Name func.Params ctx functionsByName func.Body
            // Compute exact frame size after compilation
            let frameSize = computeFrameSize ctx initialStackOffset
            let prologue = seqList [
                (Frame.enter ())
                genStackAlloc func.Name frameSize
                genFrameInit ctx initialStackOffset frameSize
                saveEntryExnChain ctx
            ]
            out.Add((func.Name, seqList [prologue; loadParams; body]))
        out |> Seq.toList

    // Compile main (with context setup)
    let mainInitialStackOffset2 = Frame.firstSpillSlot ()  // below the saved managedPreserved registers
    let mainExnChainSlot2 = exnChainSlotFor mainInitialStackOffset2 prog.Main
    let mainLabelLiveIns2 = labelLiveInsForEdges true prog.Main
    let mainLabelLiveIns2FreeVRegs = functionFreeVRegs mainLabelLiveIns2 prog.Main
    let struct (bindCounts, nonRefs) = bindingFacts mainLabelLiveIns2.Registers [] prog.Main
    let zeroDeadRefSlots = (GcPolicy.current ()).ZeroDeadRefSlots
    let mainCallerSetBase = System.Collections.Generic.HashSet<Reg>(callerSavedRegSet)
    let mainCtx = {
        FreeRegs = callerSavedAllocatableRegs
        FreeFRegs = []
        FreeStackSlots = []
        FreeRootStackSlots = []
        SpillColors = None
        CallerSavedRegs = callerSavedAllocatableRegs
        CalleeSavedRegs = []
        AllocatableRegs = callerSavedAllocatableRegs
        CallerSavedRegSet = mainCallerSetBase
        CalleeSavedRegSet = Set.empty
        CallerSavedRegMask = callerSavedRegMask
        CallerSavedFRegs = []
        CalleeSavedFRegs = []
        AllocatableFRegs = []
        CallerSavedFRegSet = Set.empty
        CalleeSavedFRegSet = Set.empty
        DoubleFloatVRegs = System.Collections.Generic.HashSet()
        IsHeapFree = false
        ReturnsFloat = false
        LocalRaEnabled = localRaEnabled()
        ZeroDeadRefSlots = zeroDeadRefSlots
        DirectCompareBranchEnabled = directCompareBranchEnabled()
        DirectCompareBranchW32Enabled = directCompareBranchW32Enabled()
        DirectPrimBranchEnabled = directPrimBranch
        AsciiPredicateBranchEnabled = asciiPredicateBranchEnabled()
        LiveCallerSavesEnabled = liveCallerSavesEnabled()
        CallRootFramesEnabled = callRootFramesEnabled()
        InlineUnreferencedMultiLabelEntryEnabled = inlineUnreferencedMultiLabelEntryEnabled()
        VRegLoc = System.Collections.Generic.Dictionary()
        LocUsers = System.Collections.Generic.Dictionary()
        VRegBindCounts = bindCounts
        NonReferenceWords = nonRefs
        KnownAllocPtrs = System.Collections.Generic.HashSet()
        KnownFreshHeapRefs = System.Collections.Generic.HashSet()
        KnownYoungHeapRefs = System.Collections.Generic.HashSet()
        GcHomes = System.Collections.Generic.Dictionary()
        ReleaseProtected = System.Collections.Generic.HashSet()
        LabelLiveIns = mainLabelLiveIns2.LiveIns
        LiveRegisters = mainLabelLiveIns2.Registers
        FreeVRegsCache = mainLabelLiveIns2FreeVRegs
        LabelRefCounts = computeLabelRefCounts prog.Main
        FunctionMaySafepoints = functionMaySafepoints
        DirectRegCallSigs = Map.empty
        AllocSafepointRoots = computeAllocSafepointRootsWithLabelLiveIns mainLabelLiveIns2 (freeOfCache mainLabelLiveIns2 mainLabelLiveIns2FreeVRegs) prog.Main
        NextAllocSafepoint = 0
        JsCallSafepointRoots = computeCallSafepointRootsWithLabelLiveIns builtins mainLabelLiveIns2 (freeOfCache mainLabelLiveIns2 mainLabelLiveIns2FreeVRegs) prog.Main
        NextJsCallSafepoint = 0
        StackOffset = stackOffsetAfterReservedSlots mainInitialStackOffset2 mainExnChainSlot2
        InitialStackOffset = mainInitialStackOffset2
        ExnChainSlot = mainExnChainSlot2
        IsMainEntry = true
        ArgsAreaRoot = false
        AllocatedCallerSaved = System.Collections.Generic.HashSet()
        UsedCalleeSaved = System.Collections.Generic.HashSet()
        AllocatedCallerSavedFRegs = System.Collections.Generic.HashSet()
        UsedCalleeSavedFRegs = System.Collections.Generic.HashSet()
        VRegsLiveAcrossCalls = System.Collections.Generic.HashSet()
        CallCrossings = System.Collections.Generic.Dictionary()
        ForceStackVRegs = System.Collections.Generic.HashSet()
        CalleeSaveSlots = System.Collections.Generic.Dictionary()
        CalleeSaveFSlots = System.Collections.Generic.Dictionary()
        RematFrameAddrs = System.Collections.Generic.Dictionary()
        EpilogueBlock = None
        TailCallTrampolines = ResizeArray()
        TailJumpTrampolines = ResizeArray()
        GcStackMapCount = 0
        GcStackMapRootSlots = 0
        GcStackMapBitmapWords = 0
        LocalRaReleases = 0
        LocalRaRegReuses = 0
        LocalRaStackReuses = 0
    }
    planSpills mainCtx [] prog.Main
    let argReg = entryContextReg
    CodegenThread.CurrentRootTraceFilter <- rootTraceFuncSetting () |> Option.ofObj
    CodegenThread.CurrentCompileFuncName <- "<main>"
    let mainBody = compile mainCtx builtins prog.Main
    verifyFunctionKinds "<main>" [] prog.Main
    if kindVerifyEnabled.Value then checkReferenceUses "<main>" [] mainCtx functionsByName prog.Main
    CodegenThread.CurrentCompileFuncName <- ""
    let mainFrameSize2 = computeFrameSize mainCtx mainInitialStackOffset2 + mainSaveAlignPad ()
    let mainPrologue = seqList [
        (Frame.enter ())
        (Frame.saveManagedPreserved ())
        genStackAlloc "<main>" mainFrameSize2
        Context.loadPinnedRegsFrom argReg
        (conditionalSetEntryRBP ())
        genFrameInit mainCtx mainInitialStackOffset2 mainFrameSize2
        saveEntryExnChain mainCtx
    ]

    // Deduplicate function blocks (keep last definition)
    let deduped =
        let seen = System.Collections.Generic.Dictionary<string, int>()
        let blocks = funcBlocks |> List.toArray
        for i = 0 to blocks.Length - 1 do
            let (name, _) = blocks.[i]
            if seen.ContainsKey(name) then
                eprintfn "[codegen-dedup] DUPLICATE label '%s': index %d replaced by %d" name seen.[name] i
            seen.[name] <- i
        let uniqueIndices = seen.Values |> Seq.toArray |> Array.sort
        uniqueIndices |> Array.map (fun i -> blocks.[i]) |> Array.toList

    let definedFuncNames = deduped |> List.map fst |> Set.ofList
    let referencedFuncNames =
        let mainRefs = collectReferencedFuncLabels prog.Main
        let funRefs = prog.Functions |> List.fold (fun acc f -> Set.union acc (collectReferencedFuncLabels f.Body)) Set.empty
        Set.union mainRefs funRefs
    let missingSynthRefs =
        referencedFuncNames
        |> Set.filter (fun n -> n.StartsWith("S_fn") && not (Set.contains n definedFuncNames))
        |> Set.toList
    if not missingSynthRefs.IsEmpty then
        let findRefSources (target: string) =
            let sources = ResizeArray<string>()
            let scan (owner: string) (e: Expr) =
                let work = System.Collections.Generic.Stack<Expr>()
                work.Push(e)
                while work.Count > 0 do
                    match work.Pop() with
                    | LetAtom(_, _, b) | LetPrim(_, _, _, b) | LetLoad(_, _, _, b) | Store(_, _, _, b)
                    | LetPtrAdd(_, _, _, b) | LetHeapLoad(_, _, _, _, b) | HeapStore(_, _, _, _, b)
                    | LetAllocPtr(_, b) | SetAllocPtr(_, b) | LetStackAlloc(_, _, b)
                    | LetArgCount(_, b) | LetArgsBase(_, b)
                    | LetJsNewArray(_, _, b) | LetHeapRecord(_, _, _, b)
                    | LetICGet(_, _, _, _, b) | LetICSet(_, _, _, _, _, _, _, b) | CallIndirect(_, _, _, b)
                    | CallDirect(_, _, _, b) | JsCallIndirect(_, _, _, _, b)
                    | PushCatch(_, b) | PopCatch(b) | Label(_, b) ->
                        work.Push(b)
                    | LetFuncAddr(_, fn, b) ->
                        if fn = target then sources.Add(sprintf "%s:LetFuncAddr" owner)
                        work.Push(b)
                    | Call(_, fn, _, b) ->
                        if fn = target then sources.Add(sprintf "%s:Call" owner)
                        work.Push(b)
                    | TailCall(fn, _) ->
                        if fn = target then sources.Add(sprintf "%s:TailCall" owner)
                    | TailJump _ -> ()
                    | JsCall(_, fn, _, _, b) ->
                        if fn = target then sources.Add(sprintf "%s:JsCall" owner)
                        work.Push(b)
                    | CaseTaggedBool(_, thn, els)
                    | CaseRawBool(_, thn, els) ->
                        work.Push(thn); work.Push(els)
                    | Switch(_, _, cases, def) ->
                        work.Push(def)
                        for _, arm in cases do work.Push(arm)
                    | MultiLabel blocks ->
                        for (_, _, b) in blocks do work.Push(b)
                    | Loop(_, _, _, body, after) ->
                        work.Push(body); work.Push(after)
                    | PushCatchFrame(_, _, body, afterBody) ->
                        work.Push(body); work.Push(afterBody)
                    | LowIR.Return _ | TailJump _ | LowIR.Goto _ | LowIR.GotoArgs _ | LowIR.Throw _ | LowIR.ThrowWithUnwind _ -> ()
            scan "<main>" prog.Main
            for f in prog.Functions do scan f.Name f.Body
            sources |> Seq.distinct |> Seq.truncate 10 |> Seq.toList

        let details =
            missingSynthRefs
            |> List.truncate 5
            |> List.map (fun n -> sprintf "%s <= %A" n (findRefSources n))
        let knownSFn = prog.Functions |> List.map (fun f -> f.Name) |> List.filter (fun n -> n.StartsWith("S_fn")) |> List.truncate 20
        eprintfn "WARNING: missing synthesized function labels (compileProgramToBytes): %A; defs=%A" details knownSFn

    // Assemble everything: main first, then functions
    let full = LabelBlock (
        ("<main>", seqList [mainPrologue; mainBody]) :: deduped
    )

    let result = Js.Asm.StructuredAsm.compile backend "<main>" full
    result

// ============================================================================
// JIT Direct CFG Emission — bypasses S tree construction and lowerToCfg
// For compileProgramToBytesWithLabels only; builtins still use S→lowerToCfg→emit
// ============================================================================

type JitCfg = {
    Blocks: ResizeArray<CBlock>
    Leaves: LeafBlocks
    Labels: System.Collections.Generic.Dictionary<string, int>  // name → block index
    RootLabels: System.Collections.Generic.HashSet<string>
    mutable SpillBlock: int
    mutable SpillMask: uint32
    mutable LastCopy: struct (int * int * Reg * Reg)
    SpillOffsets: int array
    mutable GcTrampolineHelper: int option
    mutable IndirectCallHelper: int option
    mutable HeapExhaustedHelper: int option
    mutable ThrowWithUnwindHelper: int option
    mutable ThrowWithUnwindRestoreHelper: int option
}

let private jitNewBlock (cfg: JitCfg) : int =
    let idx = cfg.Blocks.Count
    cfg.Blocks.Add({ Insns = ResizeArray(); BlockRefs = []; Term = None })
    idx

let private jitScopedLabelKey (name: string) =
    if System.String.IsNullOrEmpty(CodegenThread.CurrentCompileFuncName) then name
    else CodegenThread.CurrentCompileFuncName + "::" + name

let private jitEmit (cfg: JitCfg) (block: int) (instr: CInstr) =
    let b = cfg.Blocks.[block]
    cfg.SpillMask <- 0u
    match instr with
    | CCallLabel target
    | CLeaLabel(_, target) ->
        b.BlockRefs <- target :: b.BlockRefs
    | _ -> ()
    b.Insns.Add(instr)

// One known FP-relative home per physical register; multiple registers may
// hold the same word. Only instructions with explicit effects bypass jitEmit:
// unknown bytes (including aliasing stores), calls and GC marks flush all.
let inline private spillBit (reg: Reg) = 1u <<< int reg

let inline private enterSpillBlock (cfg: JitCfg) block =
    if cfg.SpillBlock <> block then
        cfg.SpillBlock <- block
        cfg.SpillMask <- 0u

let private jitWriteReg (cfg: JitCfg) block dst bytes =
    enterSpillBlock cfg block
    cfg.SpillMask <- cfg.SpillMask &&& ~~~(spillBit dst)
    cfg.Blocks.[block].Insns.Add(CRaw bytes)

let private jitMoveReg (cfg: JitCfg) block dst src =
    enterSpillBlock cfg block
    // Only adjacent moves in the same block: either direction is redundant.
    let struct (lastBlock, count, d, s) = cfg.LastCopy
    let redundant =
        lastBlock = block && cfg.Blocks.[block].Insns.Count = count &&
        ((dst = d && src = s) || (src = d && dst = s))
    if dst <> src && not redundant then
        jitWriteReg cfg block dst (Mc.mov dst src)
        cfg.LastCopy <- struct (block, cfg.Blocks.[block].Insns.Count, dst, src)
        if cfg.SpillMask &&& spillBit src <> 0u then
            cfg.SpillOffsets.[int dst] <- cfg.SpillOffsets.[int src]
            cfg.SpillMask <- cfg.SpillMask ||| spillBit dst

let private jitEmitSpillStore (cfg: JitCfg) block offset reg =
    enterSpillBlock cfg block
    if cfg.SpillMask &&& spillBit reg = 0u || cfg.SpillOffsets.[int reg] <> offset then
        cfg.Blocks.[block].Insns.Add(CRaw (spillStoreBytes offset reg))
        // Spill homes are aligned machine words. A shared/colored home may
        // still be cached in several registers after earlier loads or moves.
        let mutable bits = cfg.SpillMask
        while bits <> 0u do
            let i = System.Numerics.BitOperations.TrailingZeroCount bits
            if cfg.SpillOffsets.[i] = offset then
                cfg.SpillMask <- cfg.SpillMask &&& ~~~(1u <<< i)
            bits <- bits &&& (bits - 1u)
        cfg.SpillOffsets.[int reg] <- offset
        cfg.SpillMask <- cfg.SpillMask ||| spillBit reg

let private jitEmitSpillLoad (cfg: JitCfg) block reg offset =
    enterSpillBlock cfg block
    if cfg.SpillMask &&& spillBit reg = 0u || cfg.SpillOffsets.[int reg] <> offset then
        let mutable bits = cfg.SpillMask
        let mutable source = -1
        while bits <> 0u && source < 0 do
            let i = System.Numerics.BitOperations.TrailingZeroCount bits
            if cfg.SpillOffsets.[i] = offset then source <- i
            bits <- bits &&& (bits - 1u)
        let bytes = if source < 0 then spillLoadBytes reg offset else Mc.mov reg (enum<Reg> source)
        cfg.Blocks.[block].Insns.Add(CRaw bytes)
        cfg.SpillOffsets.[int reg] <- offset
        cfg.SpillMask <- cfg.SpillMask ||| spillBit reg

let private jitLoadAtomTo ctx cfg block atom dest =
    loadAtomToWith () (jitWriteReg cfg block dest) (jitMoveReg cfg block) (jitEmitSpillLoad cfg block) ctx atom dest

let private jitOperand ctx cfg block atom scratch =
    match tryAtomInOtherReg ctx atom with
    | Some reg -> reg
    | None ->
        jitLoadAtomTo ctx cfg block atom scratch
        scratch

// Only forward to a single, immediate lhs read in straight-line code.
// Even if its result is bounded, a guarded consumer may need the original
// operand again after clobbering R0 on the way to its slow call.
let private canForwardNumericResult ctx builtins vr body =
    match body with
    | LetPrim(dst, _, _, (CaseTaggedBool(Vreg cond, _, _) | CaseRawBool(Vreg cond, _, _)))
        when dst = cond -> false
    | LetPrim(dst, op, ([(Vreg lhs as input); rhs] as args), tail)
        when lhs = vr && vr.Kind = ValueKind.Value && dst.Kind = ValueKind.Value &&
             ctx.LocalRaEnabled && rhs <> input && knownSmi ctx input &&
             not (ctx.VRegLoc.ContainsKey vr || ctx.ForceStackVRegs.Contains vr) &&
             deadSingleResult ctx vr tail && ctx.VRegBindCounts.[dst] = 1 ->
        match op with
        | LowBuiltin (BitwiseBuiltin _ as name) ->
            knownSmi ctx rhs &&
            (resultBounds ctx.NonReferenceWords op args).IsSome &&
            BuiltinRegistry.isRegistered builtins name && (tryPackInlineBuiltin name).IsNone
        | LowJsOp (JsAdd | JsSub | JsMul) ->
            (resultBounds ctx.NonReferenceWords op args).IsSome
        | _ -> false
    | _ -> false

let private jitStoreResult cfg block = function
    | Stack offset -> jitEmitSpillStore cfg block offset Reg.R0
    | InReg reg -> jitMoveReg cfg block reg Reg.R0
    | InFReg freg ->
        System.Threading.Interlocked.Increment(&diagWave4MovqCrossDomain) |> ignore
        jitEmit cfg block (CRaw (Masm.regToFBits Machine.Double freg Reg.R0))
    | RematConst _ | RematFrameAddr _ -> ()

let private jitStoreFRegResult cfg block loc srcF =
    match loc with
    | InFReg dstF ->
        if dstF <> srcF then jitEmit cfg block (CRaw (Masm.fMov Machine.Double dstF srcF))
    | Stack offset ->
        jitEmit cfg block (CRaw (Masm.fStore Machine.Double (Mem.at framePtr offset) srcF))
    | InReg reg ->
        System.Threading.Interlocked.Increment(&diagWave4MovqCrossDomain) |> ignore
        jitEmit cfg block (CRaw (Masm.fBitsToReg Machine.Double reg srcF))
    | RematConst _ | RematFrameAddr _ -> ()

let private jitTerm (cfg: JitCfg) (block: int) (term: CTerm) =
    cfg.SpillMask <- 0u
    let b = cfg.Blocks.[block]
    if b.Term.IsNone then b.Term <- Some term
    // If already terminated, silently skip (dead code after Goto/Ret)

let private jitEmitIndirectCallBadTarget (cfg: JitCfg) (badLbl: int) (targetReg: Reg) (zeroReg: Reg) (contLbl: int) =
    if typeErrorThrowAddr <> 0L then
        jitEmit cfg badLbl (CRaw (Mc.movImmFixed Reg.R2 typeErrorDiagPropHashAddr))
        jitEmit cfg badLbl (CRaw (Mc.movImmFixed zeroReg 0UL))
        jitEmit cfg badLbl (CRaw (Mc.st64 Reg.R2 0 zeroReg))
        jitEmit cfg badLbl (CRaw (Mc.movImmFixed Reg.R2 typeErrorDiagReasonAddr))
        jitEmit cfg badLbl (CRaw (Mc.movImmFixed zeroReg 2UL))
        jitEmit cfg badLbl (CRaw (Mc.st64 Reg.R2 0 zeroReg))
        jitEmit cfg badLbl (CRaw (Mc.movImmFixed Reg.R2 typeErrorDiagAuxAddr))
        jitEmit cfg badLbl (CRaw (Mc.st64 Reg.R2 0 targetReg))
        jitEmit cfg badLbl (CCallAddr typeErrorThrowAddr)
    else
        jitEmit cfg badLbl (CRaw (Mc.movImmFixed Reg.R0 3UL))
    jitEmit cfg badLbl (CRaw (Mc.movImmFixed Reg.R0 3UL))
    jitTerm cfg badLbl (CJmp contLbl)

// Accessing the local JitCompiler's static properties maps the execution tables.
// An external target supplies its own addresses with each compilation request.
let mutable private externalExecIntervals = ValueNone
let setExternalExecIntervals (count: int64) (table: int64) =
    externalExecIntervals <- ValueSome(struct (uint64 count, uint64 table))

let private jitEmitExecIntervalGuard (cfg: JitCfg) (entryBlock: int) (targetReg: Reg) (okLbl: int) (badLbl: int) =
    // The guard reads the JIT's executable-interval table at fixed process addresses. AOT code
    // has no such table (its code is linked; a closure's target comes from the function
    // table), so it calls directly; embedding the JIT's addresses would fault at run time.
    if CodegenThread.AotState.IsSome then jitTerm cfg entryBlock (CJmp okLbl) else
    let loopLbl = jitNewBlock cfg
    let checkEndLbl = jitNewBlock cfg
    let nextLbl = jitNewBlock cfg
    let struct (countPtr, tablePtr) =
        if localRuntime then
            struct (uint64 Js.Asm.Jit.JitCompiler.ExecIntervalCountAddress,
                    uint64 Js.Asm.Jit.JitCompiler.ExecIntervalTableAddress)
        else externalExecIntervals.Value
    jitEmit cfg entryBlock (CRaw (Mc.movImmFixed Reg.R2 countPtr))
    jitEmit cfg entryBlock (CRaw (Mc.ld64 Reg.R11 Reg.R2 0))
    jitEmit cfg entryBlock (CRaw (Mc.movImmFixed Reg.R2 tablePtr))
    jitTerm cfg entryBlock (CJmp loopLbl)
    jitTerm cfg loopLbl (CJcc(Cond.CNotZero Reg.R11, checkEndLbl, badLbl))
    jitEmit cfg checkEndLbl (CRaw (ExecInterval.loadStartBytes Reg.R10 Reg.R2))
    let upperLbl = jitNewBlock cfg
    jitTerm cfg checkEndLbl (CJcc(Cond.CBelow(targetReg, Reg.R10), nextLbl, upperLbl))
    jitEmit cfg upperLbl (CRaw (ExecInterval.loadEndBytes Reg.R10 Reg.R2))
    jitTerm cfg upperLbl (CJcc(Cond.CBelow(targetReg, Reg.R10), okLbl, nextLbl))
    jitEmit cfg nextLbl (CRaw (ExecInterval.advanceBytes Reg.R2))
    jitEmit cfg nextLbl (CRaw (Mc.subImm Reg.R11 (int 1)))
    jitTerm cfg nextLbl (CJmp loopLbl)

/// Resolve or pre-allocate a named block in the JitCfg
let private jitLabel (cfg: JitCfg) (name: string) : int =
    match cfg.Labels.TryGetValue(name) with
    | true, idx -> idx
    | false, _ ->
        let idx = jitNewBlock cfg
        cfg.Labels.[name] <- idx
        idx

let private jitRootLabel (cfg: JitCfg) (name: string) : int =
    let idx = jitLabel cfg name
    cfg.RootLabels.Add(name) |> ignore
    idx

let private jitGcTrampolineHelperLabel = "__cps_gc_trampoline_call"
let private jitIndirectCallHelperLabel = "__cps_check_indirect_call"
let private jitHeapExhaustedHelperLabel = "__cps_heap_exhausted"
let private jitThrowWithUnwindHelperLabel = "__cps_throw_with_unwind"
let private jitThrowWithUnwindRestoreHelperLabel = "__cps_throw_with_unwind_restore"

let private emitJitSafepointMark (cfg: JitCfg) (block: int) (map: GcStackMap) =
    match recordSafepointMap map with
    | Some id -> jitEmit cfg block (CSafepointMark id)
    | None -> ()

let private emitJitCallSafepointMark (ctx: AllocCtx) (cfg: JitCfg) (block: int) (maySafepoint: bool) (mapOpt: GcStackMap option) =
    if maySafepoint then
        emitJitSafepointMark cfg block (defaultArg mapOpt (emptyGcStackMap ctx))

let private jitEnsureGcTrampolineHelper (cfg: JitCfg) : int =
    match cfg.GcTrampolineHelper with
    | Some idx -> idx
    | None ->
        let idx = jitRootLabel cfg jitGcTrampolineHelperLabel
        cfg.GcTrampolineHelper <- Some idx
        // A frame of its own: the caller's bitmap root frame (pushed last before
        // the call) is then at FP+16 on every target, and leaving the frame
        // restores SP after the alignment.
        jitEmit cfg idx (CRaw (Masm.enterFrame ()))
        jitEmit cfg idx (CRaw (Mc.lea (Js.Asm.Abi.arg 1) framePtr (Frame.callerSlot 0)))
        if (GcPolicy.current ()).SafepointMode = StaticStackMapTable then
            jitEmit cfg idx (CRaw (Mc.mov (Js.Asm.Abi.arg 0) framePtr))
        else
            jitEmit cfg idx (CRaw (loadContextFieldBytes (Js.Asm.Abi.arg 0) Context.EntryRBP))
        jitEmit cfg idx (CRaw (Mc.alignSp ()))
        let callInstr =
            match CodegenThread.AotState |> Option.bind (fun a -> a.Options.GcTrampolineSymbol) with
            | Some sym -> CCallExternalSym sym
            | None -> CCallAddr gcTrampolineAddr
        jitEmit cfg idx callInstr
        let helperMap =
            { RootHomes = [||]
              BaseOffset = 0
              SlotCount = 0
              BitmapWords = [||]
              RootSlotCount = 0
              ArgsArea = false }
        match CodegenThread.AotState with
        | Some aot ->
            let id = aot.NextSafepointId
            aot.NextSafepointId <- id + 1
            aot.Safepoints.Add(
                { Id = id
                  FuncName = jitGcTrampolineHelperLabel
                  Map = helperMap })
            aot.FuncFrameSizes.[jitGcTrampolineHelperLabel] <- 0
            jitEmit cfg idx (CSafepointMark id)
        | None ->
            match CodegenThread.JitSafepoints with
            | Some js ->
                let id = js.NextSafepointId
                js.NextSafepointId <- id + 1
                js.Safepoints.Add(
                    { Id = id
                      FuncName = jitGcTrampolineHelperLabel
                      Map = helperMap })
                jitEmit cfg idx (CSafepointMark id)
            | None -> ()
        jitEmit cfg idx (CRaw (Masm.leaveFrame ()))
        jitTerm cfg idx CRet
        idx

/// Shared per-program indirect-call target validator (JIT mode only).
/// Expects target address in Reg.R0 with caller's return PC and outgoing args on stack.
/// On valid executable-interval hit, tail-jumps directly to Reg.R0 preserving stack layout.
/// On miss, records diagnostics, calls typeErrorThrowAddr (if set), returns Tag.Undefined (3).
let private jitEnsureIndirectCallHelper (cfg: JitCfg) : int =
    match cfg.IndirectCallHelper with
    | Some idx -> idx
    | None ->
        let idx = jitRootLabel cfg jitIndirectCallHelperLabel
        cfg.IndirectCallHelper <- Some idx
        let okLbl = jitNewBlock cfg
        let badLbl = jitNewBlock cfg
        jitEmitExecIntervalGuard cfg idx Reg.R0 okLbl badLbl
        jitEmit cfg okLbl (CRaw (Mc.jumpReg Reg.R0))
        jitTerm cfg okLbl CRet
        jitEmit cfg badLbl (CRaw (Masm.enterFrame ()))
        if typeErrorThrowAddr <> 0L then
            jitEmit cfg badLbl (CRaw (Mc.movImmFixed Reg.R2 typeErrorDiagPropHashAddr))
            jitEmit cfg badLbl (CRaw (Mc.movImmFixed Reg.R1 0UL))
            jitEmit cfg badLbl (CRaw (Mc.st64 Reg.R2 0 Reg.R1))
            jitEmit cfg badLbl (CRaw (Mc.movImmFixed Reg.R2 typeErrorDiagReasonAddr))
            jitEmit cfg badLbl (CRaw (Mc.movImmFixed Reg.R1 2UL))
            jitEmit cfg badLbl (CRaw (Mc.st64 Reg.R2 0 Reg.R1))
            jitEmit cfg badLbl (CRaw (Mc.movImmFixed Reg.R2 typeErrorDiagAuxAddr))
            jitEmit cfg badLbl (CRaw (Mc.st64 Reg.R2 0 Reg.R0))
            jitEmit cfg badLbl (CCallAddr typeErrorThrowAddr)
        jitEmit cfg badLbl (CRaw (Mc.movImmFixed Reg.R0 3UL))
        jitEmit cfg badLbl (CRaw (Masm.leaveFrame ()))
        jitTerm cfg badLbl CRet
        idx

/// Flatten a linear S tree (Instr/Seq/Nil/CallAddr/CallLabel/MovAddrSlot/LeaLabel) into CInstrs.
/// Does NOT handle LabelBlock/Br/Goto/Ret — use jitLowerS for those.
/// Scoped label resolution for jitLowerS — mimics lowerToCfg's LabelScopes.
/// Local scope is checked first, then global cfg.Labels.
let private jitResolveLabelScoped (cfg: JitCfg) (scopes: ResizeArray<System.Collections.Generic.Dictionary<string, int>>) (name: string) : int =
    // Walk scopes from innermost to outermost
    let mutable result = -1
    for i = scopes.Count - 1 downto 0 do
        if result = -1 then
            match scopes.[i].TryGetValue(name) with
            | true, idx -> result <- idx
            | false, _ -> ()
    if result >= 0 then result
    else
        let scopedKey = jitScopedLabelKey name
        match cfg.Labels.TryGetValue(scopedKey) with
        | true, idx -> idx
        | false, _ -> jitLabel cfg name  // fallback to global function labels only

[<Struct>]
type private JitLowerWork =
    | LowerStatement of stmt: S
    | StartLabelBody of entry: int * body: S
    | EndLabelBody of next: int

/// Lower any S tree, retaining the label scope through the final body.
let private jitLowerS (cfg: JitCfg) (block: int) (s: S) : int =
    let scopes = ResizeArray<System.Collections.Generic.Dictionary<string, int>>()
    let work = System.Collections.Generic.Stack<JitLowerWork>()
    let mutable cur = block
    work.Push(LowerStatement s)
    while work.Count <> 0 do
        match work.Pop() with
        | StartLabelBody(entry, body) ->
            cur <- entry
            work.Push(LowerStatement body)
        | EndLabelBody next ->
            if next >= 0 then
                if cfg.Blocks.[cur].Term.IsNone then jitTerm cfg cur (CJmp next)
            else
                if cfg.Blocks.[cur].Term.IsSome then cur <- jitNewBlock cfg
                scopes.RemoveAt(scopes.Count - 1)
        | LowerStatement stmt ->
            match stmt with
            | Nil -> ()
            | Instr bytes -> jitEmit cfg cur (CRaw bytes)
            | SpillLoad(reg, offset) -> jitEmitSpillLoad cfg cur reg offset
            | SpillStore(offset, reg) -> jitEmitSpillStore cfg cur offset reg
            | Seq(a, b) -> work.Push(LowerStatement b); work.Push(LowerStatement a)
            | CallSym sym -> jitEmit cfg cur (CCallSym sym)
            | CallAddr addr -> jitEmit cfg cur (CCallAddr addr)
            | CallRelative addr -> jitEmit cfg cur (CCallRelative addr)
            | MovAddrSlot(reg, addr) -> jitEmit cfg cur (CMovAddrSlot(reg, addr))
            | CallLabel label -> jitEmit cfg cur (CCallLabel (jitResolveLabelScoped cfg scopes label))
            | CallLeaf body -> jitEmit cfg cur (cfg.Leaves.Call(cfg.Blocks, body))
            | LeaLabel(reg, label) -> jitEmit cfg cur (CLeaLabel(reg, jitResolveLabelScoped cfg scopes label))
            | CallExternalSym sym -> jitEmit cfg cur (CCallExternalSym sym)
            | LeaExternalSym(reg, sym) -> jitEmit cfg cur (CLeaExternalSym(reg, sym))
            | MovSymAddr(reg, sym) -> jitEmit cfg cur (CMovSymAddr(reg, sym))
            | SafepointMark id -> jitEmit cfg cur (CSafepointMark id)
            | Ret ->
                jitTerm cfg cur CRet
                cur <- jitNewBlock cfg
            | Goto label ->
                jitTerm cfg cur (CJmp (jitResolveLabelScoped cfg scopes label))
                cur <- jitNewBlock cfg
            | Br(cond, tLabel, fLabel) ->
                let t = jitResolveLabelScoped cfg scopes tLabel
                let f = jitResolveLabelScoped cfg scopes fLabel
                jitTerm cfg cur (CJcc(cond, t, f))
                cur <- jitNewBlock cfg
            | JumpTable(idxReg, tblReg, tmpReg, targets) ->
                let resolved = Array.init targets.Length (fun i -> jitResolveLabelScoped cfg scopes targets.[i])
                jitTerm cfg cur (CJumpTable(idxReg, tblReg, tmpReg, resolved))
                cur <- jitNewBlock cfg
            | LabelBlock [] -> ()
            | LabelBlock items ->
                let items = List.toArray items
                let scope = System.Collections.Generic.Dictionary<string, int>(items.Length)
                for label, _ in items do
                    let idx = jitNewBlock cfg
                    scope.[label] <- idx
                    cfg.Labels.[jitScopedLabelKey label] <- idx
                scopes.Add scope
                if cfg.Blocks.[cur].Term.IsNone then jitTerm cfg cur (CJmp scope.[fst items.[0]])
                let mutable next = -1
                for i = items.Length - 1 downto 0 do
                    let label, body = items.[i]
                    let entry = scope.[label]
                    work.Push(EndLabelBody next)
                    work.Push(StartLabelBody(entry, body))
                    next <- entry
    cur

let private jitFlattenLeaf (cfg: JitCfg) block s =
    CodegenThread.DiagFlattenSCalls <- CodegenThread.DiagFlattenSCalls + 1
    match s with
    | Nil -> block
    | Instr bytes -> jitEmit cfg block (CRaw bytes); block
    | SpillLoad(reg, offset) -> jitEmitSpillLoad cfg block reg offset; block
    | SpillStore(offset, reg) -> jitEmitSpillStore cfg block offset reg; block
    | CallAddr addr -> jitEmit cfg block (CCallAddr addr); block
    | CallRelative addr -> jitEmit cfg block (CCallRelative addr); block
    | MovAddrSlot(reg, addr) -> jitEmit cfg block (CMovAddrSlot(reg, addr)); block
    | CallLabel label -> jitEmit cfg block (CCallLabel (jitLabel cfg label)); block
    | CallLeaf body -> jitEmit cfg block (cfg.Leaves.Call(cfg.Blocks, body)); block
    | LeaLabel(reg, label) -> jitEmit cfg block (CLeaLabel(reg, jitLabel cfg label)); block
    | CallExternalSym sym -> jitEmit cfg block (CCallExternalSym sym); block
    | LeaExternalSym(reg, sym) -> jitEmit cfg block (CLeaExternalSym(reg, sym)); block
    | MovSymAddr(reg, sym) -> jitEmit cfg block (CMovSymAddr(reg, sym)); block
    | SafepointMark id -> jitEmit cfg block (CSafepointMark id); block
    | other ->
        CodegenThread.DiagFlattenSFallback <- CodegenThread.DiagFlattenSFallback + 1
        jitLowerS cfg block other

/// No pending stack for the usual, right-associated seqList output.
let private jitFlattenS (cfg: JitCfg) (block: int) (s: S) : int =
    let mutable cur = block
    let mutable stmt = s
    let mutable pending: System.Collections.Generic.Stack<S> = null
    let mutable running = true
    while running do
        match stmt with
        | Seq(a, b) ->
            CodegenThread.DiagFlattenSCalls <- CodegenThread.DiagFlattenSCalls + 1
            match a with
            | Seq _ ->
                if isNull pending then pending <- System.Collections.Generic.Stack<S>()
                pending.Push b
                stmt <- a
            | _ ->
                cur <- jitFlattenLeaf cfg cur a
                stmt <- b
        | leaf ->
            cur <- jitFlattenLeaf cfg cur leaf
            if isNull pending || pending.Count = 0 then running <- false
            else stmt <- pending.Pop()
    cur

let private jitLoadAtomToFReg ctx cfg block atom scratchF : FReg =
    match tryAtomInFReg ctx atom with
    | Some freg -> freg
    | None ->
        jitFlattenS cfg block (loadAtomToFReg ctx atom scratchF) |> ignore
        scratchF

/// Emit 64-bit IEEE-754 Double float primops directly in hardware FP registers (`InFReg`)
/// without GPR↔XMM `movq` round-trips. Returns true when handled.
let private jitTryEmitFloatPrimopInto (ctx: AllocCtx) (cfg: JitCfg) (block: int) (loc: Location) (primop: Primop) (args: Atom list) : bool =
    if ctx.AllocatableFRegs.IsEmpty then false
    else
        let isFpLoc = match loc with InFReg _ -> true | _ -> false
        let anyFpArg = args |> List.exists (fun a -> (tryAtomInFReg ctx a).IsSome)
        match primop, args with
        | LowIntrinsic((FloatAdd | FloatSub | FloatMul | FloatDiv | FloatMin | FloatMax) as intr), [a; b]
            when isFpLoc || anyFpArg ->
            let dstF = match loc with InFReg f -> f | _ -> FReg.F0
            let aF = jitLoadAtomToFReg ctx cfg block a FReg.F0
            let bF = jitLoadAtomToFReg ctx cfg block b FReg.F1
            let op =
                match intr with
                | FloatAdd -> FAdd | FloatSub -> FSub | FloatMul -> FMul | FloatDiv -> FDiv
                | FloatMin -> FMin | FloatMax -> FMax | _ -> FAdd
            jitEmit cfg block (CRaw (Masm.fBin op Machine.Double dstF aF bF))
            if not isFpLoc then jitStoreFRegResult cfg block loc dstF
            System.Threading.Interlocked.Increment(&diagWave4FpDirectOps) |> ignore
            true
        | LowIntrinsic((FloatSqrt | FloatCeil | FloatFloor | FloatTrunc | FloatNearest) as intr), [a]
            when isFpLoc || anyFpArg ->
            let dstF = match loc with InFReg f -> f | _ -> FReg.F0
            let aF = jitLoadAtomToFReg ctx cfg block a FReg.F0
            let op =
                match intr with
                | FloatSqrt -> FSqrt | FloatCeil -> FCeil | FloatFloor -> FFloor
                | FloatTrunc -> FTrunc | FloatNearest -> FRoundNearestEven | _ -> FSqrt
            jitEmit cfg block (CRaw (Masm.fUnary op Machine.Double dstF aF))
            if not isFpLoc then jitStoreFRegResult cfg block loc dstF
            System.Threading.Interlocked.Increment(&diagWave4FpDirectOps) |> ignore
            true
        | LowIntrinsic(FloatFromInt), [n] when isFpLoc ->
            let dstF = match loc with InFReg f -> f | _ -> FReg.F0
            let srcR = jitOperand ctx cfg block n Reg.R0
            jitEmit cfg block (CRaw (Masm.intToFloat true Machine.W64 Machine.Double dstF srcR))
            System.Threading.Interlocked.Increment(&diagWave4FpDirectOps) |> ignore
            true
        | LowIntrinsic(FloatToInt), [a] when anyFpArg ->
            let aF = jitLoadAtomToFReg ctx cfg block a FReg.F0
            let dstR = match loc with InReg r -> r | _ -> Reg.R0
            jitWriteReg cfg block dstR (Masm.floatToInt MinOnInvalid true Machine.W64 Machine.Double dstR aF)
            if dstR = Reg.R0 then jitStoreResult cfg block loc
            System.Threading.Interlocked.Increment(&diagWave4FpDirectOps) |> ignore
            true
        | LowIntrinsic(FloatCmp), [a; b] when anyFpArg ->
            let aF = jitLoadAtomToFReg ctx cfg block a FReg.F0
            let bF = jitLoadAtomToFReg ctx cfg block b FReg.F1
            jitWriteReg cfg block Reg.R0 (Mc.setCond (CFloat(FGt, Machine.Double, aF, bF)) Reg.R0)
            jitEmit cfg block (CRaw (Mc.setCond (CFloat(FGe, Machine.Double, aF, bF)) Reg.R2))
            jitEmit cfg block (CRaw (Mc.xorImm Reg.R2 1))
            jitEmit cfg block (CRaw (Mc.sub Reg.R0 Reg.R2))
            jitStoreResult cfg block loc
            System.Threading.Interlocked.Increment(&diagWave4FpDirectOps) |> ignore
            true
        | LowOp(IXor W64), [a; Lit -9223372036854775808L]
        | LowOp(IXor W64), [Lit -9223372036854775808L; a] when isFpLoc || anyFpArg ->
            let dstF = match loc with InFReg f -> f | _ -> FReg.F0
            let aF = jitLoadAtomToFReg ctx cfg block a FReg.F1
            if dstF = aF then
                jitEmit cfg block (CRaw (Masm.fUnary FNeg Machine.Double FReg.F0 aF))
                jitEmit cfg block (CRaw (Masm.fMov Machine.Double dstF FReg.F0))
            else
                jitEmit cfg block (CRaw (Masm.fUnary FNeg Machine.Double dstF aF))
            if not isFpLoc then jitStoreFRegResult cfg block loc dstF
            System.Threading.Interlocked.Increment(&diagWave4FpDirectOps) |> ignore
            true
        | LowOp(IAnd W64), [a; Lit 9223372036854775807L]
        | LowOp(IAnd W64), [Lit 9223372036854775807L; a] when isFpLoc || anyFpArg ->
            let dstF = match loc with InFReg f -> f | _ -> FReg.F0
            let aF = jitLoadAtomToFReg ctx cfg block a FReg.F1
            if dstF = aF then
                jitEmit cfg block (CRaw (Masm.fUnary FAbs Machine.Double FReg.F0 aF))
                jitEmit cfg block (CRaw (Masm.fMov Machine.Double dstF FReg.F0))
            else
                jitEmit cfg block (CRaw (Masm.fUnary FAbs Machine.Double dstF aF))
            if not isFpLoc then jitStoreFRegResult cfg block loc dstF
            System.Threading.Interlocked.Increment(&diagWave4FpDirectOps) |> ignore
            true
        | _ -> false

let private jitLoadDirectCallArgs (ctx: AllocCtx) (cfg: JitCfg) (block: int) (sig_: DirectCallSig) (isTailCall: bool) (args: Atom list) =
    let mutable cur = block
    let gPending = ResizeArray<CallArgMove>()
    let fPending = ResizeArray<FCallArgMove>()
    // Step 1: stage overflow stack arguments FIRST (using R0/R1 scratch; leaves all arg regs intact)
    args |> List.iteri (fun i arg ->
        match sig_.ArgLocs.[i] with
        | ArgStack slotIdx ->
            if isTailCall then
                match tryAtomInFReg ctx arg with
                | Some srcF ->
                    jitEmit cfg cur (CRaw (Masm.fStore Machine.Double (Mem.at framePtr (16 + slotIdx * 8)) srcF))
                | None ->
                    jitLoadAtomTo ctx cfg cur arg Reg.R0
                    jitEmit cfg cur (CRaw (Mc.st64 framePtr (16 + slotIdx * 8) Reg.R0))
            else
                cur <- jitFlattenS cfg cur (storeOutgoingAtom ctx Reg.R1 slotIdx arg)
        | ArgGpr dst ->
            addArgMove gPending dst (callArgSource ctx arg)
        | ArgFpr dstF ->
            addFArgMove fPending dstF (fCallArgSource ctx arg))
    // Step 2: stage FP register arguments (reads any GPR-hosted float bits before GPR moves clobber them)
    emitFArgMoves ctx fPending (fun s -> cur <- jitFlattenS cfg cur s)
    // Step 3: stage GPR register arguments via cycle-safe parallel transfer
    emitArgMoves ctx gPending (fun s -> cur <- jitFlattenS cfg cur s)
    cur

/// Shared per-program OOM helper for inline allocations that cannot fit even an empty nursery.
let private jitEnsureHeapExhaustedHelper (cfg: JitCfg) : int =
    match cfg.HeapExhaustedHelper with
    | Some idx -> idx
    | None ->
        let idx = jitRootLabel cfg jitHeapExhaustedHelperLabel
        cfg.HeapExhaustedHelper <- Some idx
        jitEmit cfg idx (CRaw (Masm.enterFrame ()))
        jitEmit cfg idx (CRaw (pushWords [ Imm 2L; Imm 2L ]))
        jitFlattenS cfg idx (emitHeapExhaustedCall ()) |> ignore
        jitEmit cfg idx (CRaw (Masm.leaveFrame ()))
        jitTerm cfg idx CRet
        idx

/// Shared per-program ThrowWithUnwind tail-jump helper.
/// Inputs: R0 = exception value, R1 = siteId (when not AOT), R8 = savedEntryExnChain (when restoreExn).
/// Reached via CJmp so framePtr/SP remain the throwing function's frame.
let private jitEnsureThrowWithUnwindHelper (cfg: JitCfg) (restoreExn: bool) : int =
    let existing = if restoreExn then cfg.ThrowWithUnwindRestoreHelper else cfg.ThrowWithUnwindHelper
    match existing with
    | Some idx -> idx
    | None ->
        let label = if restoreExn then jitThrowWithUnwindRestoreHelperLabel else jitThrowWithUnwindHelperLabel
        let idx = jitRootLabel cfg label
        if restoreExn then cfg.ThrowWithUnwindRestoreHelper <- Some idx
        else cfg.ThrowWithUnwindHelper <- Some idx
        let exnChainOffset = Context.ExceptionHandlerChain
        let aot = CodegenThread.AotState.IsSome
        // The jump here ends the throwing block. Only the exception (R0),
        // site (R1) and saved chain (R8) are inputs; handlers restore their
        // own registers. Keep one diagnostics base through the abort test.
        let increment block offset =
            jitEmit cfg block (CRaw (Mc.movImm Reg.R2 1L))
            jitEmit cfg block (CRaw (Masm.atomicRmw AAdd Machine.W64 Reg.R6 (Mem.at Reg.R9 offset) Reg.R2))
        if not aot then
            jitEmit cfg idx (CRaw (Mc.movImmFixed Reg.R9 (uint64 throwWithUnwindCountPtr)))
            increment idx 0
            jitEmit cfg idx (CRaw (Mc.st64 Reg.R9 8 Reg.R0))
            jitEmit cfg idx (CRaw (Mc.st64 Reg.R9 24 Reg.R1))
        jitFlattenS cfg idx (storeContextField Context.ExceptionValue Reg.R0) |> ignore
        jitFlattenS cfg idx (loadContextField Reg.R2 exnChainOffset) |> ignore
        if not aot then
            jitEmit cfg idx (CRaw (Mc.st64 Reg.R9 32 Reg.R2))
        let abortBlock = jitNewBlock cfg
        let unwindBlock = jitNewBlock cfg
        jitTerm cfg idx (CJcc(Cond.CZero Reg.R2, abortBlock, unwindBlock))
        jitEmit cfg unwindBlock (CRaw (CatchFrame.loadFromBytes Reg.R8 Reg.R2 CatchFrame.handlerSlot))
        jitEmit cfg unwindBlock (CRaw (CatchFrame.loadFromBytes framePtr Reg.R2 CatchFrame.savedFramePtrSlot))
        jitEmit cfg unwindBlock (CRaw (Mc.ld64 Reg.R9 Reg.R2 0))
        jitFlattenS cfg unwindBlock (storeContextField exnChainOffset Reg.R9) |> ignore
        jitEmit cfg unwindBlock (CRaw (Mc.mov Reg.SP Reg.R2))
        jitEmit cfg unwindBlock (CRaw (Mc.jumpReg Reg.R8))
        jitTerm cfg unwindBlock CRet
        if aot then
            jitFlattenS cfg abortBlock (aotUncaughtThrow ()) |> ignore
            jitTerm cfg abortBlock CRet
        else
            increment abortBlock 40
            if restoreExn then
                jitFlattenS cfg abortBlock (storeContextField Context.ExceptionHandlerChain Reg.R8) |> ignore
            jitFlattenS cfg abortBlock (loadContextField Reg.R7 Context.EntryRBP) |> ignore
            jitFlattenS cfg abortBlock ((Context.syncAllocPtr ())) |> ignore
            let abortEntryBlock = jitNewBlock cfg
            let abortNoEntryBlock = jitNewBlock cfg
            jitTerm cfg abortBlock (CJcc(Cond.CZero Reg.R7, abortNoEntryBlock, abortEntryBlock))
            jitFlattenS cfg abortEntryBlock (Frame.restoreManagedPreservedFrom Reg.R7) |> ignore
            jitEmit cfg abortEntryBlock (CRaw (Mc.mov framePtr Reg.R7))
            jitFlattenS cfg abortEntryBlock (Frame.leave ()) |> ignore
            jitTerm cfg abortEntryBlock CRet
            jitFlattenS cfg abortNoEntryBlock (Frame.leave ()) |> ignore
            jitTerm cfg abortNoEntryBlock CRet
        idx

let private jitGcCheckForAllocation (ctx: AllocCtx) (cfg: JitCfg) (block: int) (callerSavedRegs: Reg list) (savedFRegs: FReg list) (allocationBytes: int) : int =
    if not (hasGcTrampoline ()) then
        block
    else
        let gcPolicy = GcPolicy.current ()
        System.Threading.Interlocked.Increment(&gcCheckCount) |> ignore
        let lblGcTrig = jitNewBlock cfg
        let lblGcOk = jitNewBlock cfg
        let stackMap = consumeAllocSafepointStackMap ctx "jit-inline-alloc"
        let fpSaveBytes, fpSaveS = saveFRegsToStack savedFRegs
        let mutable cur = block
        if gcPolicy.StressCollect then
            jitTerm cfg cur (CJmp lblGcTrig)
        else
            cur <- jitFlattenS cfg cur (Instr(Masm.alu Add Machine.W64 Reg.R1 allocPtrReg (Imm(int64 allocationBytes))))
            cur <- jitFlattenS cfg cur (loadContextField Reg.R2 Context.AllocEnd)
            jitTerm cfg cur (CJcc(Cond.CLess(Reg.R1, Reg.R2), lblGcOk, lblGcTrig))

        jitFlattenS cfg lblGcTrig ((Context.syncAllocPtr ())) |> ignore
        jitEmit cfg lblGcTrig (CRaw (Mc.push callerSavedRegs))
        if fpSaveBytes > 0 then jitFlattenS cfg lblGcTrig fpSaveS |> ignore
        jitFlattenS cfg lblGcTrig (storeRootHomes stackMap) |> ignore
        jitFlattenS cfg lblGcTrig (pushGcBitmapRootFrame stackMap) |> ignore
        jitEmit cfg lblGcTrig (CCallLabel (jitEnsureGcTrampolineHelper cfg))
        emitJitSafepointMark cfg lblGcTrig stackMap
        jitFlattenS cfg lblGcTrig (popGcBitmapRootFrame stackMap) |> ignore
        if fpSaveBytes > 0 then jitFlattenS cfg lblGcTrig (restoreFRegsFromStack fpSaveBytes savedFRegs) |> ignore
        jitEmit cfg lblGcTrig (CRaw (Mc.pop callerSavedRegs))
        jitFlattenS cfg lblGcTrig (reloadRootHomes stackMap) |> ignore
        jitFlattenS cfg lblGcTrig ((Context.reloadAllocPtr ())) |> ignore
        if allocationRecheckNeeded allocationBytes then
            // As allocationRecheckAfterCollection / allocationDoesNotFitNursery.
            let lblGcFull = jitNewBlock cfg
            let mutable trig = lblGcTrig
            trig <- jitFlattenS cfg trig (Instr(Masm.alu Add Machine.W64 Reg.R1 allocPtrReg (Imm(int64 allocationBytes))))
            trig <- jitFlattenS cfg trig (loadContextField Reg.R2 Context.YoungFromBase)
            trig <- jitFlattenS cfg trig (Instr(Mc.sub Reg.R1 Reg.R2))
            trig <- jitFlattenS cfg trig (loadContextField Reg.R2 Context.YoungSize)
            jitTerm cfg trig (CJcc(Cond.CLess(Reg.R1, Reg.R2), lblGcOk, lblGcFull))
            jitEmit cfg lblGcFull (CCallLabel (jitEnsureHeapExhaustedHelper cfg))
            jitTerm cfg lblGcFull (CJmp lblGcOk)
        else
            jitTerm cfg lblGcTrig (CJmp lblGcOk)
        lblGcOk

let rec private jitEmitBranchTest (ctx: AllocCtx) (cfg: JitCfg) (block: int) test thenBlock elseBlock =
    let branchOn atom condition =
        let reg = jitOperand ctx cfg block atom Reg.R0
        jitTerm cfg block (CJcc(condition reg, elseBlock, thenBlock))
    match test with
    | BranchTaggedBool cond ->
        match cond with
        | Lit n when n = Tag.False ->
            jitTerm cfg block (CJmp elseBlock)
        | Lit n when n = Tag.True ->
            jitTerm cfg block (CJmp thenBlock)
        | _ -> branchOn cond (fun reg -> Cond.CEqualImm32(reg, int32 Tag.False))
    | BranchRawBool cond ->
        match cond with
        | Lit 0L ->
            jitTerm cfg block (CJmp elseBlock)
        | Lit 1L ->
            jitTerm cfg block (CJmp thenBlock)
        | _ -> branchOn cond Cond.CZero
    | BranchRaxTaggedBool ->
        jitTerm cfg block (CJcc(Cond.CEqualImm32(Reg.R0, 4), elseBlock, thenBlock))
    | BranchRaxScalarBool ->
        jitTerm cfg block (CJcc(Cond.CZero Reg.R0, elseBlock, thenBlock))
    | BranchAnd(first, second) ->
        let mid = jitNewBlock cfg
        jitEmitBranchTest ctx cfg block first mid elseBlock
        jitEmitBranchTest ctx cfg mid second thenBlock elseBlock
    | BranchIntCmp(width, cc, left, right) ->
        let struct (l, r, cond) = comparePlan ctx width cc left right
        match l with ValueSome atom -> jitLoadAtomTo ctx cfg block atom Reg.R0 | _ -> ()
        match r with ValueSome atom -> jitLoadAtomTo ctx cfg block atom Reg.R1 | _ -> ()
        jitTerm cfg block (CJcc(cond, thenBlock, elseBlock))
    | BranchJsCmp(load, firstGuard, guardBoth, condition, fallback) ->
        let start = jitFlattenS cfg block load
        let cmpSmi = jitNewBlock cfg
        let fb = jitNewBlock cfg
        let guard src reg next =
            jitEmit cfg src (CRaw (Masm.alu And Machine.W64 Reg.R2 reg (Imm Value.tagMask)))
            jitTerm cfg src (CJcc(CCmp(Machine.Ne, Machine.W64, Reg.R2, Imm Value.smiTag), fb, next))
        if guardBoth then
            let chkB = jitNewBlock cfg
            guard start firstGuard chkB
            guard chkB Reg.R1 cmpSmi
        else guard start firstGuard cmpSmi
        jitTerm cfg cmpSmi (CJcc(condition, thenBlock, elseBlock))
        let fbEnd = jitFlattenS cfg fb fallback
        jitTerm cfg fbEnd (CJcc(Cond.CEqualImm32(Reg.R0, int32 Tag.False), elseBlock, thenBlock))
    | BranchJsNot(input, fallback) ->
        let imm = jitNewBlock cfg
        let heap = jitNewBlock cfg
        jitLoadAtomTo ctx cfg block input Reg.R0
        jitTerm cfg block (CJcc(CTest(true, Machine.W32, Reg.R0, Imm Value.tagMask), heap, imm))
        jitTerm cfg imm (CJcc(CCmp(LtU, Machine.W32, Reg.R0, Imm Tag.True), thenBlock, elseBlock))
        let last = jitFlattenS cfg heap fallback
        jitTerm cfg last (CJcc(Cond.CEqualImm32(Reg.R0, int32 Tag.False), elseBlock, thenBlock))
    | BranchPackPredicate(compare, condition) ->
        let cur = jitFlattenS cfg block compare
        jitTerm cfg cur (CJcc(condition, thenBlock, elseBlock))
    | BranchAsciiPredicate(name, value) ->
        let mutable cur = block
        match tryAsciiPredicateSpec name with
        | None ->
            cur <- jitFlattenS cfg cur (loadAtom ctx value)
            jitTerm cfg cur (CJcc(Cond.CZero Reg.R0, elseBlock, thenBlock))
        | Some(matchMeansTrue, parts) ->
            let successBlock = if matchMeansTrue then thenBlock else elseBlock
            let failureBlock = if matchMeansTrue then elseBlock else thenBlock
            jitLoadAtomTo ctx cfg cur value Reg.R0
            match parts with
            | [] ->
                jitTerm cfg cur (CJmp failureBlock)
            | _ ->
                for i = 0 to parts.Length - 1 do
                    let nextBlock =
                        if i = parts.Length - 1 then failureBlock
                        else jitNewBlock cfg
                    match parts.[i] with
                    | AsciiEq code ->
                        jitTerm cfg cur (CJcc(Cond.CEqualImm32(Reg.R0, int32 code), successBlock, nextBlock))
                    | AsciiRange(lo, hi) ->
                        // R2 := R0 - lo in one op (R0 stays for the next part).
                        jitEmit cfg cur (CRaw (Masm.alu Sub Machine.W64 Reg.R2 Reg.R0 (Imm(int64 lo))))
                        jitTerm cfg cur (CJcc(Cond.CAboveImm32(Reg.R2, int32 (hi - lo)), nextBlock, successBlock))
                    cur <- nextBlock
    | BranchFSharpStringLitPredicate(name, value, length, chars) ->
        match tryStringLitPredicateFlavor name with
        | None ->
            let mutable cur = block
            cur <- jitFlattenS cfg cur (loadAtom ctx value)
            jitTerm cfg cur (CJcc(Cond.CZero Reg.R0, elseBlock, thenBlock))
        | Some flavor ->
            let nonZero = jitNewBlock cfg
            let deref = jitNewBlock cfg
            let lengthCheck = jitNewBlock cfg
            let compare = jitNewBlock cfg
            let fail = jitNewBlock cfg

            let mutable cur = block
            jitLoadAtomTo ctx cfg cur value Reg.R0
            jitTerm cfg cur (CJcc(Cond.CZero Reg.R0, fail, nonZero))

            jitEmit cfg nonZero (CRaw (Masm.alu And Machine.W64 Reg.R2 Reg.R0 (Imm(int64 7))))
            jitTerm cfg nonZero (CJcc(Cond.CNotZero Reg.R2, fail, deref))

            jitEmit cfg deref (CRaw (Mc.leax Reg.R0 heapBaseReg Reg.R0 1 0))
            jitTerm cfg deref (CJmp lengthCheck)

            jitEmit cfg lengthCheck (CRaw (Mc.ld32 Reg.R2 Reg.R0 0))
            jitEmit cfg lengthCheck (CRaw (Mc.shrImm Reg.R2 8))
            jitTerm cfg lengthCheck (CJcc(CCmp(LtU, Machine.W64, Reg.R2, Imm length), fail, compare))

            if flavor.IsEndsWith && not (List.isEmpty chars) then
                jitEmit cfg compare (CRaw (Masm.alu Sub Machine.W64 Reg.R2 Reg.R2 (Imm length)))
                jitEmit cfg compare (CRaw (Masm.lea Reg.R0 (Mem.idx Reg.R0 Reg.R2 2 0)))
            jitEmit cfg compare (CRaw (Mc.xorR Reg.R1 Reg.R1))
            for op in directBranchLiteralCompareOps flavor.AsciiLower chars do
                jitEmit cfg compare (CRaw op)
            jitTerm cfg compare (CJcc(Cond.CZero Reg.R1, thenBlock, elseBlock))

            jitTerm cfg fail (CJmp elseBlock)

// Nullish reads choose one of two context errors. Share the test, loads
// and unwind jumps, keeping distinct diagnostic IDs for both throws.
let private jitThrowPair (cfg: JitCfg) block yes no =
    let entry = jitLabel cfg (jitScopedLabelKey $"throw-pair:{yes}:{no}")
    let first = CodegenThread.TwuSiteCounter + 1
    CodegenThread.TwuSiteCounter <- first + 1
    jitEmit cfg block (CRaw (movImmBest Reg.R1 (int64 first)))
    jitTerm cfg block (CJmp entry)
    if cfg.Blocks.[entry].Term.IsNone then
        let a, b = jitNewBlock cfg, jitNewBlock cfg
        let exit = jitEnsureThrowWithUnwindHelper cfg false
        jitTerm cfg entry (CJcc(CTest(false, Machine.W64, Reg.R0, Imm 1L), a, b))
        jitEmit cfg a (CRaw (Mc.ld64 Reg.R0 heapBaseReg (int yes)))
        jitTerm cfg a (CJmp exit)
        jitEmit cfg b (CRaw (Mc.addImm Reg.R1 1))
        jitEmit cfg b (CRaw (Mc.ld64 Reg.R0 heapBaseReg (int no)))
        jitTerm cfg b (CJmp exit)

/// JIT compile linear prefix — mirrors compileLinear but emits directly to JitCfg.
/// Returns (continuationBlock, terminal).
let rec private jitCompileLinear (ctx: AllocCtx) (builtins: BuiltinRegistry) (cfg: JitCfg) (startBlock: int) (startExpr: Expr) (initialYoungRefs: VReg[]) : int * LinearTerminal =
    restoreKnownYoungHeapRefs ctx initialYoungRefs
    let mutable block = startBlock
    let mutable current = startExpr
    let mutable running = true
    let mutable terminal = None
    let advance body used =
        releaseDeadAtomUses ctx body used
        current <- body
    let emitPureStep stepExpr =
        match stepExpr with
        | LetAtom(vr, (Vreg src as atom), body) when tryCoalesceCopy ctx vr src ->
            if vr.Kind = ValueKind.Value then recordSmi ctx vr (smiBounds ctx atom)
            advance body [atom]
        | LetAtom(vr, atom, body) ->
            let loc = allocate ctx vr
            setKnownFactsFromAtom ctx vr atom
            match loc with
            | InReg reg -> jitLoadAtomTo ctx cfg block atom reg
            | InFReg dstF -> block <- jitFlattenS cfg block (loadAtomToFReg ctx atom dstF)
            | Stack offset ->
                match tryAtomInFReg ctx atom with
                | Some srcF -> jitEmit cfg block (CRaw (Masm.fStore Machine.Double (Mem.at framePtr offset) srcF))
                | None ->
                    match tryAtomInOtherReg ctx atom with
                    | Some reg -> jitEmitSpillStore cfg block offset reg
                    | None ->
                        jitLoadAtomTo ctx cfg block atom Reg.R0
                        jitStoreResult cfg block loc
            | RematConst _ | RematFrameAddr _ -> ()
            advance body [atom]
        | LetPrim(vr, primop, args, body) ->
            setKnownFactsFromPrim ctx vr primop args
            let isFpTarget = ctx.DoubleFloatVRegs.Contains vr && not ctx.AllocatableFRegs.IsEmpty
            let forward =
                if isFpTarget then false
                else
                    match primop, body with
                    | LowOp _, _ -> canForwardRaxResult ctx vr body
                    | _, LetLoad _ when vr.Kind = ValueKind.RawAddr -> canForwardRaxResult ctx vr body
                    | _ -> canForwardNumericResult ctx builtins vr body
            let loc = if forward then InReg Reg.R0 else allocatePrimResult ctx vr primop args body
            if not forward && jitTryEmitFloatPrimopInto ctx cfg block loc primop args then
                ()
            else
                // A plain ALU result goes straight to its home register.
                let dst = match loc with InReg home -> home | _ -> Reg.R0
                match tryAluPlan ctx dst primop args with
                | ValueSome(struct (lhs, lhsLoad, rhsLoad, finish)) ->
                    match lhsLoad with ValueSome a -> jitLoadAtomTo ctx cfg block a lhs | _ -> ()
                    match rhsLoad with ValueSome b -> jitLoadAtomTo ctx cfg block b Reg.R1 | _ -> ()
                    match finish with ValueSome bytes -> jitWriteReg cfg block dst bytes | _ -> ()
                    if forward then bindForwardedRax ctx vr
                    elif dst = Reg.R0 then jitStoreResult cfg block loc
                | ValueNone ->
                    let callerSaved = callerSavedRegsForPrimop ctx vr primop args body
                    let mayClobberFp =
                        match primop with
                        | LowOp _ -> false
                        | LowIntrinsic intr when isInlinePureIntrinsic intr -> false
                        | _ -> true
                    let savedFRegs = if mayClobberFp then liveFRegsForCall ctx true vr body else []
                    let fpSaveBytes, fpSaveS = saveFRegsToStack savedFRegs
                    if fpSaveBytes > 0 then block <- jitFlattenS cfg block fpSaveS
                    block <- jitFlattenS cfg block (withJsOpSlowPathRootFrame ctx vr primop args body (fun () -> genPrimopWithCallerSaved ctx builtins (Some callerSaved) primop args))
                    if fpSaveBytes > 0 then block <- jitFlattenS cfg block (restoreFRegsFromStack fpSaveBytes savedFRegs)
                    if not (isNonGcPrimop ctx builtins vr primop args) then clearKnownYoungHeapRefs ctx
                    if forward then bindForwardedRax ctx vr else jitStoreResult cfg block loc
            advance body args
        | LetLoad(vr, width, ptr, body) ->
            let isFpTarget = width = W64 && ctx.DoubleFloatVRegs.Contains vr && not ctx.AllocatableFRegs.IsEmpty
            let forward = if isFpTarget then false else canForwardRaxResult ctx vr body
            let loc = if forward then InReg Reg.R0 else allocate ctx vr
            setKnownYoungHeapRef ctx vr false
            // Only 32-bit loads can yield compressed heap refs; W8/W16 results
            // (chars, flag bytes) are raw ints and must never be root-marked —
            // a char code ≡ 0 mod 8 aliases a young-space offset and the GC
            // would "evacuate" it (see classifyPrimResult comment).
            let bas = jitOperand ctx cfg block ptr Reg.R0
            match loc with
            | InFReg dstF when width = W64 ->
                jitEmit cfg block (CRaw (Masm.fLoad Machine.Double dstF (Mem.at bas 0)))
                System.Threading.Interlocked.Increment(&diagWave4FpDirectOps) |> ignore
            | _ ->
                let dst = match loc with InReg r -> r | _ -> Reg.R0
                jitWriteReg cfg block dst (Masm.load (memoryWidth width) false dst (Mem.at bas 0))
                if forward then bindForwardedRax ctx vr
                elif dst = Reg.R0 then jitStoreResult cfg block loc
            advance body [ptr]
        | LetPtrAdd(vr, ptr, offset, body) ->
            let forward = canForwardRaxResult ctx vr body
            let loc = if forward then InReg Reg.R0 else allocate ctx vr
            setKnownYoungHeapRef ctx vr false
            let bas = jitOperand ctx cfg block ptr Reg.R0
            let mem =
                match offset with
                | Lit d when int64 (int32 d) = d -> Mem.at bas (int d)
                | _ -> Mem.idx bas (jitOperand ctx cfg block offset Reg.R1) 1 0
            let dst = match loc with InReg r -> r | _ -> Reg.R0
            jitWriteReg cfg block dst (Masm.lea dst mem)
            if forward then bindForwardedRax ctx vr
            elif dst = Reg.R0 then jitStoreResult cfg block loc
            advance body [ptr; offset]
        | LetHeapLoad(vr, W64, Lit 0L, offset, body) ->
            CodegenThread.DiagLetHeapLoad <- CodegenThread.DiagLetHeapLoad + 1
            let loc = allocate ctx vr
            setKnownYoungHeapRef ctx vr false
            jitEmit cfg block (CRaw (Mc.ld64 Reg.R0 heapBaseReg (int offset)))
            jitStoreResult cfg block loc
            advance body []
        | LetHeapLoad(vr, width, ptr, offset, body) ->
            CodegenThread.DiagLetHeapLoad <- CodegenThread.DiagLetHeapLoad + 1
            let loc = allocate ctx vr
            setKnownYoungHeapRef ctx vr false
            // W32 heap-field loads may be compressed refs; W8/W16 never are.
            jitLoadAtomTo ctx cfg block ptr Reg.R0
            let mw = memoryWidth width
            let guardBytes =
                if atomIsKnownFreshHeapRef ctx ptr then
                    asmBytes (fun a ->
                        if Js.Asm.Target.isX64 () || offset = 0L then
                            a.Emit(Masm.load mw false Reg.R0 (Mem.idx heapBaseReg Reg.R0 1 (int offset)))
                        else
                            a.Emit(Heap.absFromOffsetBytes Reg.R0 Reg.R0)
                            a.Emit(Masm.load mw false Reg.R0 (Mem.at Reg.R0 (int offset))))
                else
                    // Inline guard: a tagged (non-reference) pointer loads undefined.
                    asmBytes (fun a ->
                        let bad = a.NewLabel()
                        let fin = a.NewLabel()
                        a.Branch(CTest(false, Machine.W64, Reg.R0, Imm Value.tagMask), bad, false)
                        if Js.Asm.Target.isX64 () || offset = 0L then
                            a.Emit(Masm.load mw false Reg.R0 (Mem.idx heapBaseReg Reg.R0 1 (int offset)))
                        else
                            a.Emit(Heap.absFromOffsetBytes Reg.R0 Reg.R0)
                            a.Emit(Masm.load mw false Reg.R0 (Mem.at Reg.R0 (int offset)))
                        a.Jump(fin, false)
                        a.Bind bad
                        a.Emit(loadUndefinedRax ())
                        a.Bind fin)
            jitEmit cfg block (CRaw guardBytes)
            // RAX now has either heap-loaded value or undefined — storeTo in same block
            jitStoreResult cfg block loc
            advance body [ptr]
        | other ->
            failwithf "jitCompileLinear emitPureStep unexpected node: %A" other
    let emitCoalescedGroup (group: CoalescedAllocGroup) =
        let callerSaved = callerSavedRegsForAllocation ctx group.HeadBound group.HeadElems group.HeadBody
        let savedFRegs = liveFRegsForAllocation ctx group.HeadBound group.HeadElems group.HeadBody
        clearKnownYoungHeapRefs ctx
        block <- jitGcCheckForAllocation ctx cfg block callerSaved savedFRegs group.TotalBytes
        let mutable allocIndex = 0
        for step in group.Steps do
            match step with
            | CoalescedSmallArray(vr, elems, allocationBytes, body) ->
                allocIndex <- allocIndex + 1
                let loc = allocate ctx vr
                for code in smallArrayInitCode ctx elems do
                    block <- jitFlattenS cfg block code
                block <- jitFlattenS cfg block (finishInlineHeapAllocCode ctx loc allocationBytes (allocIndex = group.AllocCount))
                setKnownAllocPtr ctx vr false
                setKnownFreshHeapRef ctx vr true
                setKnownYoungHeapRef ctx vr true
                releaseDeadAtomUses ctx body elems
            | CoalescedHeapRecord(vr, record, elems, allocationBytes, body) ->
                allocIndex <- allocIndex + 1
                let loc = allocate ctx vr
                for code in heapRecordInitCode ctx record elems do
                    block <- jitFlattenS cfg block code
                block <- jitFlattenS cfg block (finishInlineHeapAllocCode ctx loc allocationBytes (allocIndex = group.AllocCount))
                setKnownAllocPtr ctx vr false
                setKnownFreshHeapRef ctx vr true
                setKnownYoungHeapRef ctx vr true
                releaseDeadAtomUses ctx body elems
            | CoalescedPureStep(stepExpr, _, _, _) ->
                emitPureStep stepExpr
        current <- group.Tail
    let isInR0Atom (a: Atom) =
        match a with
        | Vreg vr ->
            match ctx.VRegLoc.TryGetValue vr with
            | true, InReg r -> r = Reg.R0
            | _ -> false
        | Lit _ -> false
    /// Load two operands into `(regA, regB)` using at most `(Reg.R0, Reg.R1)` without ever
    /// clobbering a forwarded value live in `Reg.R0` if `bAtom` lives in `Reg.R0`!
    let jitLoadTwoOperandsSafe (aAtom: Atom) (bAtom: Atom) : Reg * Reg =
        if isInR0Atom bAtom then
            if isInR0Atom aAtom then
                Reg.R0, Reg.R0
            else
                jitLoadAtomTo ctx cfg block bAtom Reg.R1
                let aReg = jitOperand ctx cfg block aAtom Reg.R0
                aReg, Reg.R1
        else
            let aReg = jitOperand ctx cfg block aAtom Reg.R0
            let bReg = jitOperand ctx cfg block bAtom Reg.R1
            aReg, bReg
    while running do
        noteSafepointNode current
        match tryFusedJsBranch ctx builtins current with
        | Some(test, thn, els) ->
            terminal <- Some(TerminalBranch(test, thn, els))
            running <- false
        | None ->
        match current with
        | LetPrim(bit, LowOp(IAnd W64), [input; Lit 1L],
                  CaseRawBool(Vreg test,
                    LetHeapLoad(a, W64, Lit 0L, yes, ThrowWithUnwind(Lit 0L, Vreg x)),
                    LetHeapLoad(b, W64, Lit 0L, no, ThrowWithUnwind(Lit 0L, Vreg y))))
            when bit = test && a = x && b = y && ctx.ExnChainSlot.IsNone
                 && RoutineScope.Intern.IsSome && CodegenThread.AotState.IsNone ->
            jitLoadAtomTo ctx cfg block input Reg.R0
            jitThrowPair cfg block yes no
            block <- jitNewBlock cfg
            current <- MultiLabel []
        | MemoryTest ctx (test, yes, no)
        | MaskTest ctx (test, yes, no)
        | PredicateAnd ctx (test, yes, no) ->
            terminal <- Some(TerminalBranch(test, yes, no))
            running <- false
        // Test a masked word in scratch, without giving either transient
        // result a register or spill slot. Both must die at the branch.
        | LetPrim(mask, LowOp(IAnd W64), [input; Lit bits],
                  LetPrim(test, LowOp(ICmp(W64, Eq)), [Vreg m; Lit tag], CaseRawBool(Vreg c, yes, no)))
            when mask = m && test = c && ctx.DirectCompareBranchEnabled
                 && bits > 0L && bits <= 127L && tag >= 0L && tag <= 127L
                 && isDeadInBranchArms ctx mask yes no && isDeadInBranchArms ctx test yes no ->
            jitLoadAtomTo ctx cfg block input Reg.R0
            jitEmit cfg block (CRaw (Mc.andImm Reg.R0 (int bits)))
            let cmp = CCmp(Machine.Eq, Machine.W64, Reg.R0, Imm tag)
            terminal <- Some(TerminalBranch(BranchPackPredicate(Nil, cmp), yes, no))
            running <- false
        | FusedMemory ctx (code, body, used) ->
            block <- jitFlattenS cfg block code
            advance body used
        | LetAtom _ ->
            emitPureStep current
        | LetPrim(vr, LowBuiltin("AllocPtr"), [], body) ->
            current <- LetAllocPtr(vr, body)
        | LetPrim(vr, LowBuiltin name, args, body) when isHeapRecordConstructorName name ->
            current <- LetHeapRecord(vr, heapRecord name, args, body)
        | LetPrim(vr, primop, args, CaseTaggedBool(Vreg condVr, thn, els))
            when condVr = vr && canBranchOnFreshPrimResult ctx vr thn els ->
            let body = CaseTaggedBool(Vreg condVr, thn, els)
            match tryDirectBranchTest ctx primop args with
            | Some test when not (primReturnsScalarBool primop) ->
                terminal <- Some(TerminalBranch(test, thn, els))
                running <- false
            | _ when ctx.DirectPrimBranchEnabled && not (primReturnsScalarBool primop) ->
                let callerSaved = callerSavedRegsForPrimop ctx vr primop args body
                block <- jitFlattenS cfg block (withJsOpSlowPathRootFrame ctx vr primop args body (fun () -> genPrimopWithCallerSaved ctx builtins (Some callerSaved) primop args))
                releaseDeadAtomUses ctx body args
                terminal <- Some(TerminalBranch(BranchRaxTaggedBool, thn, els))
                running <- false
            | _ ->
                let loc = allocate ctx vr
                setKnownFactsFromPrim ctx vr primop args
                let callerSaved = callerSavedRegsForPrimop ctx vr primop args body
                block <- jitFlattenS cfg block (withJsOpSlowPathRootFrame ctx vr primop args body (fun () -> genPrimopWithCallerSaved ctx builtins (Some callerSaved) primop args))
                if not (isNonGcPrimop ctx builtins vr primop args) then clearKnownYoungHeapRefs ctx
                jitStoreResult cfg block loc
                advance body args
        | LetPrim(vr, primop, args, CaseRawBool(Vreg condVr, thn, els))
            when condVr = vr && canBranchOnFreshPrimResult ctx vr thn els ->
            let body = CaseRawBool(Vreg condVr, thn, els)
            match tryDirectBranchTest ctx primop args with
            | Some test ->
                terminal <- Some(TerminalBranch(test, thn, els))
                running <- false
            | None when ctx.DirectPrimBranchEnabled ->
                let callerSaved = callerSavedRegsForPrimop ctx vr primop args body
                block <- jitFlattenS cfg block (withJsOpSlowPathRootFrame ctx vr primop args body (fun () -> genPrimopWithCallerSaved ctx builtins (Some callerSaved) primop args))
                releaseDeadAtomUses ctx body args
                terminal <- Some(TerminalBranch(BranchRaxScalarBool, thn, els))
                running <- false
            | None ->
                let loc = allocate ctx vr
                setKnownFactsFromPrim ctx vr primop args
                let callerSaved = callerSavedRegsForPrimop ctx vr primop args body
                block <- jitFlattenS cfg block (withJsOpSlowPathRootFrame ctx vr primop args body (fun () -> genPrimopWithCallerSaved ctx builtins (Some callerSaved) primop args))
                if not (isNonGcPrimop ctx builtins vr primop args) then clearKnownYoungHeapRefs ctx
                jitStoreResult cfg block loc
                advance body args
        | LetPrim(vr, primop, args, body) when canSkipDeadPrimResultStore ctx vr primop body ->
            let callerSaved = callerSavedRegsForBody ctx body
            block <- jitFlattenS cfg block (withJsOpSlowPathRootFrame ctx vr primop args body (fun () -> genPrimopEffectOnlyWithCallerSaved ctx builtins (Some callerSaved) primop args))
            if not (isNonGcPrimop ctx builtins vr primop args) then clearKnownYoungHeapRefs ctx
            advance body args
        | LetPrim(v1, LowOp(IShl W64), [src; Lit 32L], LetPrim(v2, LowOp(IShr W64), [Vreg v1'; Lit 32L], body))
            when v1 = v1'
                 && not (isRootReg v1)
                 && not (ctx.ReleaseProtected.Contains v1)
                 && not (liveHasReg ctx.LiveRegisters (freeVRegsCached ctx body) v1) ->
            let forward = canForwardRaxResult ctx v2 body
            let loc = if forward then InReg Reg.R0 else allocate ctx v2
            setKnownFactsFromPrim ctx v2 (LowOp(IShr W64)) [Vreg v1; Lit 32L]
            jitLoadAtomTo ctx cfg block src Reg.R0
            jitWriteReg cfg block Reg.R0 (Mc.sext32 Reg.R0 Reg.R0)
            if forward then bindForwardedRax ctx v2 else jitStoreResult cfg block loc
            advance body [src]
        // Wave 5 ISel: Fuse `base + (idx << 1|2|3) [+ disp]` or `base + (idx * 2|4|8) [+ disp]`
        // into a SINGLE 3-operand LEA (`lea dst, [base + idx*scale + disp]`) for W64 (and W32 with zero-extend)!
        | LetPrim(vScaled, LowOp((IShl W64 | IMul W64 | IShl W32 | IMul W32) as scaleOp), [idxAtom; Lit scaleLit],
                  LetPrim(vAddr, LowOp((IAdd W64 | IAdd W32) as addOp), addArgs, afterAdd))
            when wave5IselEnabled ()
                 && (match scaleOp, addOp with
                     | (IShl W64 | IMul W64), IAdd W64 -> true
                     | (IShl W32 | IMul W32), IAdd W32 -> true
                     | _ -> false)
                 && not (isRootReg vScaled)
                 && not (ctx.ReleaseProtected.Contains vScaled)
                 && not (liveHasReg ctx.LiveRegisters (freeVRegsCached ctx afterAdd) vScaled)
                 && (match scaleOp, scaleLit with
                     | (IShl W64 | IShl W32), (1L | 2L | 3L) -> true
                     | (IMul W64 | IMul W32), (2L | 4L | 8L) -> true
                     | _ -> false)
                 && (match addArgs with
                     | [b; Vreg s] when s = vScaled -> not (b = Vreg vScaled)
                     | [Vreg s; b] when s = vScaled -> not (b = Vreg vScaled)
                     | _ -> false) ->
            let isW32 = match addOp with IAdd W32 -> true | _ -> false
            let scale =
                match scaleOp with
                | IShl _ -> 1 <<< int scaleLit
                | _ -> int scaleLit
            let baseAtom =
                match addArgs with
                | [b; Vreg s] when s = vScaled -> b
                | [Vreg _; b] -> b
                | _ -> failwith "unreachable"
            // Optionally absorb trailing `+ disp` into the SAME single LEA!
            let finalVr, disp, finalBody =
                match afterAdd with
                | LetPrim(vDisp, LowOp(IAdd dw), [Vreg a; Lit d], body2)
                | LetPrim(vDisp, LowOp(IAdd dw), [Lit d; Vreg a], body2)
                    when dw = (if isW32 then W32 else W64)
                         && a = vAddr && d >= int64 System.Int32.MinValue && d <= int64 System.Int32.MaxValue
                         && not (isRootReg vAddr) && not (ctx.ReleaseProtected.Contains vAddr)
                         && not (liveHasReg ctx.LiveRegisters (freeVRegsCached ctx body2) vAddr) ->
                    vDisp, int d, body2
                | LetPrim(vDisp, LowOp(ISub dw), [Vreg a; Lit d], body2)
                    when dw = (if isW32 then W32 else W64)
                         && a = vAddr && d > int64 System.Int32.MinValue && d <= int64 System.Int32.MaxValue
                         && not (isRootReg vAddr) && not (ctx.ReleaseProtected.Contains vAddr)
                         && not (liveHasReg ctx.LiveRegisters (freeVRegsCached ctx body2) vAddr) ->
                    vDisp, int (-d), body2
                | _ -> vAddr, 0, afterAdd
            let forward = canForwardRaxResult ctx finalVr finalBody
            let loc = if forward then InReg Reg.R0 else allocate ctx finalVr
            setKnownYoungHeapRef ctx finalVr false
            let baseReg, idxReg0 = jitLoadTwoOperandsSafe baseAtom idxAtom
            let idxReg =
                if idxReg0 = Reg.SP then
                    jitMoveReg cfg block Reg.R1 Reg.SP
                    Reg.R1
                else idxReg0
            let dst = match loc with InReg r -> r | _ -> Reg.R0
            jitWriteReg cfg block dst (Masm.lea dst (Mem.idx baseReg idxReg scale disp))
            if isW32 then
                jitWriteReg cfg block dst (Masm.mov Machine.W32 dst dst)
            System.Threading.Interlocked.Increment(&diagWave5LeaFused) |> ignore
            if forward then bindForwardedRax ctx finalVr
            elif dst = Reg.R0 then jitStoreResult cfg block loc
            advance finalBody [baseAtom; idxAtom]
        // Wave 5 ISel: Fuse `IAnd(y, IXor(x, -1))` (i.e. `y &&& ~~~x`) -> x86_64 BMI1 `ANDN` / ARM64 `BIC`!
        | LetPrim(vNot, LowOp(IXor w), notArgs, LetPrim(vDst, LowOp(IAnd w2), andArgs, body))
            when wave5IselEnabled ()
                 && w = w2 && (w = W64 || w = W32)
                 && (Js.Asm.Target.isArm64 () || (Js.Asm.Target.isX64 () && Js.Asm.Target.x64Bmi1Enabled))
                 && not (isRootReg vNot) && not (ctx.ReleaseProtected.Contains vNot)
                 && not (liveHasReg ctx.LiveRegisters (freeVRegsCached ctx body) vNot)
                 && (match notArgs with
                     | [_; Lit m] | [Lit m; _] -> m = -1L || (w = W32 && (m &&& 0xFFFFFFFFL) = 0xFFFFFFFFL)
                     | _ -> false)
                 && (match andArgs with
                     | [y; Vreg n] when n = vNot -> y <> Vreg vNot
                     | [Vreg n; y] when n = vNot -> y <> Vreg vNot
                     | _ -> false) ->
            let xAtom =
                match notArgs with
                | [x; Lit m] when m = -1L || (w = W32 && (m &&& 0xFFFFFFFFL) = 0xFFFFFFFFL) -> x
                | [Lit _; x] -> x
                | _ -> failwith "unreachable"
            let yAtom =
                match andArgs with
                | [y; Vreg n] when n = vNot -> y
                | [Vreg _; y] -> y
                | _ -> failwith "unreachable"
            let mw = if w = W32 then Machine.W32 else Machine.W64
            let forward = canForwardRaxResult ctx vDst body
            let loc = if forward then InReg Reg.R0 else allocate ctx vDst
            setKnownFactsFromPrim ctx vDst (LowOp(IAnd w)) andArgs
            let xReg, yReg = jitLoadTwoOperandsSafe xAtom yAtom
            let dst = match loc with InReg r -> r | _ -> Reg.R0
            jitWriteReg cfg block dst (Masm.andn mw dst xReg yReg)
            System.Threading.Interlocked.Increment(&diagWave5AndnBicEmitted) |> ignore
            if forward then bindForwardedRax ctx vDst
            elif dst = Reg.R0 then jitStoreResult cfg block loc
            advance body [xAtom; yAtom]
        // Wave 5 ISel (ARM64): Fuse `IAdd/ISub(c, IMul(a, b))` -> single `MADD`/`MSUB`!
        | LetPrim(vMul, LowOp(IMul w), [aAtom; bAtom], LetPrim(vDst, LowOp(IAdd w2 | ISub w2 as addSubOp), opArgs, body))
            when wave5IselEnabled () && Js.Asm.Target.isArm64 ()
                 && not (isInR0Atom aAtom || isInR0Atom bAtom)
                 && w = w2 && (w = W64 || w = W32)
                 && not (isRootReg vMul) && not (ctx.ReleaseProtected.Contains vMul)
                 && not (liveHasReg ctx.LiveRegisters (freeVRegsCached ctx body) vMul)
                 && (match addSubOp, opArgs with
                     | IAdd _, [c; Vreg m] when m = vMul -> c <> Vreg vMul && not (isInR0Atom c)
                     | IAdd _, [Vreg m; c] when m = vMul -> c <> Vreg vMul && not (isInR0Atom c)
                     | ISub _, [c; Vreg m] when m = vMul -> c <> Vreg vMul && not (isInR0Atom c)
                     | _ -> false) ->
            let isSub = match addSubOp with ISub _ -> true | _ -> false
            let cAtom =
                match opArgs with
                | [c; Vreg m] when m = vMul -> c
                | [Vreg _; c] -> c
                | _ -> failwith "unreachable"
            let mw = if w = W32 then Machine.W32 else Machine.W64
            let forward = canForwardRaxResult ctx vDst body
            let loc = if forward then InReg Reg.R0 else allocate ctx vDst
            setKnownFactsFromPrim ctx vDst (LowOp addSubOp) opArgs
            // Need up to 3 input regs; check if at least one operand is already in an allocated InReg
            let tryInReg atom =
                match atom with
                | Vreg vr -> match ctx.VRegLoc.TryGetValue vr with true, InReg r when r <> Reg.R0 && r <> Reg.R1 -> Some r | _ -> None
                | Lit _ -> None
            let aIn = tryInReg aAtom
            let bIn = tryInReg bAtom
            let cIn = tryInReg cAtom
            let r2Free = not (List.contains Reg.R2 ctx.AllocatableRegs)
            let neededScratch = (if aIn.IsNone then 1 else 0) + (if bIn.IsNone then 1 else 0) + (if cIn.IsNone then 1 else 0)
            if neededScratch <= (if r2Free then 3 else 2) then
                let scratchPool = if r2Free then [| Reg.R0; Reg.R1; Reg.R2 |] else [| Reg.R0; Reg.R1 |]
                let mutable si = 0
                let loadOrReg atom inOpt =
                    match inOpt with
                    | Some r -> r
                    | None ->
                        let sr = scratchPool.[si]
                        si <- si + 1
                        jitLoadAtomTo ctx cfg block atom sr
                        sr
                let aReg = loadOrReg aAtom aIn
                let bReg = loadOrReg bAtom bIn
                let cReg = loadOrReg cAtom cIn
                let dst = match loc with InReg r -> r | _ -> Reg.R0
                jitWriteReg cfg block dst (Masm.arm64MaddMsub isSub mw dst aReg bReg cReg)
                System.Threading.Interlocked.Increment(&diagWave5MaddMsubEmitted) |> ignore
                if forward then bindForwardedRax ctx vDst
                elif dst = Reg.R0 then jitStoreResult cfg block loc
                advance body [aAtom; bAtom; cAtom]
            else
                emitPureStep current
        // Wave 5 ISel (ARM64): Fuse `ADD/SUB/AND/OR/XOR(a, SHL/SHR/SHRU/ROTR(b, #k))` -> shifted-register ALU!
        | LetPrim(vSh, shiftPrim, [bAtom; Lit shLit], LetPrim(vDst, LowOp aluOp, aluArgs, body))
            when wave5IselEnabled () && Js.Asm.Target.isArm64 ()
                 && not (isRootReg vSh) && not (ctx.ReleaseProtected.Contains vSh)
                 && not (liveHasReg ctx.LiveRegisters (freeVRegsCached ctx body) vSh)
                 && (match shiftPrim, aluOp with
                     | (LowOp(IShl w | IShr w | IShrU w) | LowIntrinsic(IRotr w)), (IAdd w2 | ISub w2 | IAnd w2 | IOr w2 | IXor w2)
                         when w = w2 && (w = W64 || w = W32) ->
                         let isRor = match shiftPrim with LowIntrinsic(IRotr _) -> true | _ -> false
                         let isAddSub = match aluOp with IAdd _ | ISub _ -> true | _ -> false
                         not (isRor && isAddSub)
                     | _ -> false)
                 && (match aluOp, aluArgs with
                     | ISub _, [a; Vreg s] when s = vSh -> a <> Vreg vSh
                     | (IAdd _ | IAnd _ | IOr _ | IXor _), [a; Vreg s] when s = vSh -> a <> Vreg vSh
                     | (IAdd _ | IAnd _ | IOr _ | IXor _), [Vreg s; a] when s = vSh -> a <> Vreg vSh
                     | _ -> false) ->
            let w, armShift =
                match shiftPrim with
                | LowOp(IShl w) -> w, Js.Asm.Arm64Asm.Shift.LSL
                | LowOp(IShrU w) -> w, Js.Asm.Arm64Asm.Shift.LSR
                | LowOp(IShr w) -> w, Js.Asm.Arm64Asm.Shift.ASR
                | LowIntrinsic(IRotr w) -> w, Js.Asm.Arm64Asm.Shift.ROR
                | _ -> failwith "unreachable"
            let aAtom =
                match aluArgs with
                | [a; Vreg s] when s = vSh -> a
                | [Vreg _; a] -> a
                | _ -> failwith "unreachable"
            let mw = if w = W32 then Machine.W32 else Machine.W64
            let wBits = if w = W32 then 32 else 64
            let amt = int (shLit &&& int64 (wBits - 1))
            let mAlu =
                match aluOp with
                | IAdd _ -> Machine.AluOp.Add
                | ISub _ -> Machine.AluOp.Sub
                | IAnd _ -> Machine.AluOp.And
                | IOr _ -> Machine.AluOp.Or
                | IXor _ -> Machine.AluOp.Xor
                | _ -> failwith "unreachable"
            let forward = canForwardRaxResult ctx vDst body
            let loc = if forward then InReg Reg.R0 else allocate ctx vDst
            setKnownFactsFromPrim ctx vDst (LowOp aluOp) aluArgs
            let aReg, bReg = jitLoadTwoOperandsSafe aAtom bAtom
            let dst = match loc with InReg r -> r | _ -> Reg.R0
            jitWriteReg cfg block dst (Masm.arm64ShiftedAlu mAlu mw dst aReg bReg armShift amt)
            System.Threading.Interlocked.Increment(&diagWave5ShiftedAluEmitted) |> ignore
            if forward then bindForwardedRax ctx vDst
            elif dst = Reg.R0 then jitStoreResult cfg block loc
            advance body [aAtom; bAtom]
        | LetPrim _ ->
            emitPureStep current
        | LetLoad _ ->
            emitPureStep current
        | Store(width, ptr, value, body) ->
            match tryAtomInFReg ctx value with
            | Some srcF when width = W64 && storeBarrierAfter ctx width ptr value = Nil ->
                let bas = jitOperand ctx cfg block ptr Reg.R0
                jitEmit cfg block (CRaw (Masm.fStore Machine.Double (Mem.at bas 0) srcF))
                System.Threading.Interlocked.Increment(&diagWave4FpDirectOps) |> ignore
            | _ ->
                jitLoadAtomTo ctx cfg block ptr Reg.R0
                jitLoadAtomTo ctx cfg block value Reg.R1
                let widthInstr = match width with | W8 -> Mc.st8 Reg.R0 0 Reg.R1 | W16 -> Mc.st16 Reg.R0 0 Reg.R1 | W32 -> Mc.st32 Reg.R0 0 Reg.R1 | W64 -> Mc.st64 Reg.R0 0 Reg.R1
                jitEmit cfg block (CRaw widthInstr)
                jitFlattenLeaf cfg block (storeBarrierAfter ctx width ptr value) |> ignore
            advance body [ptr; value]
        | LetPtrAdd _ ->
            emitPureStep current
        | LetHeapLoad _ ->
            emitPureStep current
        | HeapStore(width, ptr, offset, value, body) ->
            CodegenThread.DiagHeapStore <- CodegenThread.DiagHeapStore + 1
            jitLoadAtomTo ctx cfg block ptr Reg.R0
            let valueLoadBytes = loadAtomToBytes ctx value Reg.R1
            let guardBytes =
                if atomIsKnownFreshHeapRef ctx ptr then
                    let addOff = if offset <> 0L then Mc.addImm Reg.R0 (int (int offset)) else [||]
                    let stWidthInstr = match width with | W8 -> Mc.st8 Reg.R0 0 Reg.R1 | W16 -> Mc.st16 Reg.R0 0 Reg.R1 | W32 -> Mc.st32 Reg.R0 0 Reg.R1 | W64 -> Mc.st64 Reg.R0 0 Reg.R1
                    Array.concat [|
                        Heap.absFromOffsetBytes Reg.R0 Reg.R0
                        addOff
                        valueLoadBytes
                        stWidthInstr
                    |]
                else
                    // Inline guard: a tagged (non-reference) pointer skips the store.
                    asmBytes (fun a ->
                        let fin = a.NewLabel()
                        a.Branch(CTest(false, Machine.W64, Reg.R0, Imm Value.tagMask), fin, false)
                        a.Emit(Heap.absFromOffsetBytes Reg.R0 Reg.R0)
                        if offset <> 0L then a.Emit(Mc.addImm Reg.R0 (int offset))
                        a.Emit(valueLoadBytes)
                        a.Emit(match width with
                               | W8 -> Mc.st8 Reg.R0 0 Reg.R1
                               | W16 -> Mc.st16 Reg.R0 0 Reg.R1
                               | W32 -> Mc.st32 Reg.R0 0 Reg.R1
                               | W64 -> Mc.st64 Reg.R0 0 Reg.R1)
                        a.Bind fin)
            jitEmit cfg block (CRaw guardBytes)
            // Every path leaves RAX = the slot and RCX = the value, or skipped the store with
            // a tagged value in RAX, which is no address of old space.
            jitFlattenLeaf cfg block (storeBarrierAfter ctx width ptr value) |> ignore
            advance body [ptr; value]
        | LetStackAlloc(vr, bytes, body) ->
            System.Threading.Interlocked.Increment(&diagStackAllocsEmitted) |> ignore
            let aligned = max 8 ((bytes + 7) &&& ~~~7)
            let baseOff = ctx.StackOffset - aligned + 8
            ctx.StackOffset <- ctx.StackOffset - aligned
            if ctx.RematFrameAddrs.ContainsKey vr then
                ctx.RematFrameAddrs.[vr] <- baseOff
                let loc = RematFrameAddr baseOff
                ctx.VRegLoc.[vr] <- loc
                noteLocBinding ctx loc
            else
                let loc = allocate ctx vr
                match loc with
                | InReg reg ->
                    block <- jitFlattenS cfg block (Instr(Masm.lea reg (Mem.at framePtr baseOff)))
                | Stack offset ->
                    block <- jitFlattenS cfg block (Instr(Masm.lea Reg.R0 (Mem.at framePtr baseOff)))
                    block <- jitFlattenS cfg block (storeRegToStackSlot offset Reg.R0)
                | InFReg _ ->
                    block <- jitFlattenS cfg block (Instr(Masm.lea Reg.R0 (Mem.at framePtr baseOff)))
                    jitStoreResult cfg block loc
                | RematConst _ | RematFrameAddr _ -> ()
            current <- body
        | LetAllocPtr(vr, body) ->
            CodegenThread.DiagLetAllocPtr <- CodegenThread.DiagLetAllocPtr + 1
            clearKnownYoungHeapRefs ctx
            setKnownAllocPtr ctx vr true
            setKnownFreshHeapRef ctx vr false
            // GC pre-check — direct block emission
            if hasGcTrampoline () then
                let gcPolicy = GcPolicy.current ()
                System.Threading.Interlocked.Increment(&gcCheckCount) |> ignore
                let lblGcTrig = jitNewBlock cfg
                let lblGcOk = jitNewBlock cfg
                let stackMap = consumeAllocSafepointStackMap ctx "let-alloc-ptr"
                let callerSaved = callerSavedRegsForAllocSlowPath ctx vr body
                let savedFRegs = liveFRegsForCall ctx true vr body
                let fpSaveBytes, fpSaveS = saveFRegsToStack savedFRegs
                if gcPolicy.StressCollect then
                    jitTerm cfg block (CJmp lblGcTrig)
                else
                    block <- jitFlattenS cfg block (loadContextField Reg.R1 Context.AllocEnd)  // AllocEnd
                    jitTerm cfg block (CJcc(Cond.CLess(allocPtrReg, Reg.R1), lblGcOk, lblGcTrig))
                // Trig: save, GC call, restore
                jitFlattenS cfg lblGcTrig ((Context.syncAllocPtr ())) |> ignore
                jitEmit cfg lblGcTrig (CRaw (Mc.push callerSaved))
                if fpSaveBytes > 0 then jitFlattenS cfg lblGcTrig fpSaveS |> ignore
                jitFlattenS cfg lblGcTrig (storeRootHomes stackMap) |> ignore
                jitFlattenS cfg lblGcTrig (pushGcBitmapRootFrame stackMap) |> ignore
                jitEmit cfg lblGcTrig (CCallLabel (jitEnsureGcTrampolineHelper cfg))
                emitJitSafepointMark cfg lblGcTrig stackMap
                jitFlattenS cfg lblGcTrig (popGcBitmapRootFrame stackMap) |> ignore
                if fpSaveBytes > 0 then jitFlattenS cfg lblGcTrig (restoreFRegsFromStack fpSaveBytes savedFRegs) |> ignore
                jitEmit cfg lblGcTrig (CRaw (Mc.pop callerSaved))
                jitFlattenS cfg lblGcTrig (reloadRootHomes stackMap) |> ignore
                jitFlattenS cfg lblGcTrig ((Context.reloadAllocPtr ())) |> ignore
                jitTerm cfg lblGcTrig (CJmp lblGcOk)
                block <- lblGcOk
            // CRITICAL: Copy R12 to a properly allocated location. R12 changes
            // with every subsequent allocation; leaving vr mapped to R12 causes
            // stale reads when vr is used after another allocation (nested new).
            let loc = allocate ctx vr
            match loc with
            | InReg reg ->
                block <- jitFlattenS cfg block (Instr(Mc.mov reg allocPtrReg))
            | Stack offset ->
                block <- jitFlattenS cfg block (Instr(Mc.mov Reg.R0 allocPtrReg))
                block <- jitFlattenS cfg block (storeRegToStackSlot offset Reg.R0)
            | InFReg _ | RematConst _ | RematFrameAddr _ ->
                block <- jitFlattenS cfg block (Instr(Mc.mov Reg.R0 allocPtrReg))
                jitStoreResult cfg block loc
            current <- body
        | SetAllocPtr(value, body) ->
            jitLoadAtomTo ctx cfg block value allocPtrReg
            // Also write R12 to context so callers that reload from context
            // (e.g. after builtin calls) see the updated allocPtr.
            block <- jitFlattenS cfg block ((Context.syncAllocPtr ()))
            advance body [value]
        | LetFuncAddr(vr, funcName, body) ->
            let loc = allocate ctx vr
            let idx = jitLabel cfg funcName
            jitEmit cfg block (CLeaLabel(Reg.R0, idx))
            jitStoreResult cfg block loc
            current <- body
        | LetArgCount(vr, body) ->
            let loc = allocate ctx vr
            jitEmit cfg block (CRaw (Frame.loadArgCountBytes Reg.R0))
            jitStoreResult cfg block loc
            current <- body
        | LetArgsBase(vr, body) ->
            let loc = allocate ctx vr
            jitEmit cfg block (CRaw (Masm.alu Add Machine.W64 Reg.R0 framePtr (Imm(int64 32))))
            jitStoreResult cfg block loc
            current <- body
        | LetJsNewArray(vr, elems, body) ->
            if elems.Length < smallArrayLengthSentinel then
                match collectCoalescedHeapAllocGroup current with
                | Some group -> emitCoalescedGroup group
                | None -> failwith "unreachable small-array group"
            else
                clearKnownYoungHeapRefs ctx
                let loc = allocate ctx vr
                setKnownAllocPtr ctx vr false
                setKnownFreshHeapRef ctx vr true
                setKnownYoungHeapRef ctx vr false
                let elementBase =
                    if elems.Length >= smallArrayLengthSentinel then
                        int Js.QuoteLang.TypedPtr.Offsets.LargeArrayData
                    else
                        int Js.QuoteLang.TypedPtr.Offsets.ArrayData
                let savedFRegs = liveFRegsForCall ctx true vr body
                let fpSaveBytes, fpSaveS = saveFRegsToStack savedFRegs
                if fpSaveBytes > 0 then block <- jitFlattenS cfg block fpSaveS
                block <- jitFlattenS cfg block (genPrimop ctx builtins (LowBuiltin "arr_alloc") [smiLit elems.Length])
                if fpSaveBytes > 0 then block <- jitFlattenS cfg block (restoreFRegsFromStack fpSaveBytes savedFRegs)
                jitStoreResult cfg block loc
                block <- jitFlattenS cfg block (seqList [
                    loadAtomTo ctx (Vreg vr) Reg.R0
                    Heap.absFromOffset Reg.R0 Reg.R0
                ])
                for i = 0 to elems.Length - 1 do
                    block <- jitFlattenS cfg block (seqList [
                        loadAtomTo ctx elems.[i] Reg.R1
                        Instr(Mc.st32 Reg.R0 (elementBase + i * 4) Reg.R1)
                    ])
                let gcPolicy = GcPolicy.current ()
                if gcPolicy.LargeAlloc = OldGenOverflow
                   && gcPolicy.WriteBarrier <> NoBarrier
                   && elems.Length > 0
                   && List.exists (function Lit _ -> false | _ -> true) elems then
                    let lastOff = elementBase + (elems.Length - 1) * 4
                    block <- jitFlattenS cfg block (Instr(Barrier.markRangeBytes Reg.R0 elementBase lastOff))
                advance body elems
        | LetHeapRecord _ ->
            match collectCoalescedHeapAllocGroup current with
            | Some group -> emitCoalescedGroup group
            | None -> failwith "unreachable heap-record group"
        | Call(vr, funcName, args, body) ->
            let maySafepoint = directCallMaySafepoint ctx funcName
            let callRootFrame =
                tryBuildCallRootFrame
                    ctx
                    maySafepoint
                    ("call:" + funcName)
                    vr
                    body
                    (directCallExtraRootAtoms ctx funcName args)
            let allocatedCallerSaved = callerSavedRegsForCallWithRootFrame ctx callRootFrame.IsSome vr body
            // Internal known callees preserve CalleeSavedFRegs; unknown/external callees may clobber all FRegs.
            let knownInternal = isKnownGeneratedFunction ctx funcName
            let savedFRegs = liveFRegsForCall ctx (not knownInternal) vr body
            let fpSaveBytes, fpSaveS = saveFRegsToStack savedFRegs
            let directSigOpt =
                match Map.tryFind funcName ctx.DirectRegCallSigs with
                | Some sig_ when args.Length = sig_.ArgLocs.Length -> Some sig_
                | _ -> None
            let argStackSlots =
                match directSigOpt with
                | Some sig_ -> sig_.OverflowCount
                | None -> args.Length
            let reserve = outgoingWordsBytes (callRootFrameBytes callRootFrame + Js.Asm.Abi.pushSize allocatedCallerSaved.Length + fpSaveBytes) argStackSlots
            callRootFrame |> Option.iter (fun map ->
                block <- jitFlattenS cfg block (storeRootHomes map)
                block <- jitFlattenS cfg block (pushGcBitmapRootFrame map))
            jitEmit cfg block (CRaw (Mc.push allocatedCallerSaved))
            if fpSaveBytes > 0 then block <- jitFlattenS cfg block fpSaveS
            if reserve > 0 then jitEmit cfg block (CRaw (Mc.adjustSp (-reserve)))
            match directSigOpt with
            | Some sig_ ->
                System.Threading.Interlocked.Increment(&diagWave4RegCallSites) |> ignore
                block <- jitLoadDirectCallArgs ctx cfg block sig_ false args
            | None ->
                for i, arg in List.indexed args do
                    block <- jitFlattenS cfg block (storeOutgoingAtom ctx Reg.R1 i arg)
            let funcIdx = jitLabel cfg funcName
            jitEmit cfg block (CCallLabel funcIdx)
            emitJitCallSafepointMark ctx cfg block maySafepoint callRootFrame
            if reserve > 0 then jitEmit cfg block (CRaw (Mc.adjustSp reserve))
            if fpSaveBytes > 0 then block <- jitFlattenS cfg block (restoreFRegsFromStack fpSaveBytes savedFRegs)
            jitEmit cfg block (CRaw (Mc.pop allocatedCallerSaved))
            callRootFrame |> Option.iter (fun map ->
                block <- jitFlattenS cfg block (popGcBitmapRootFrame map)
                block <- jitFlattenS cfg block (reloadRootHomes map))
            if maySafepoint then
                clearKnownYoungHeapRefs ctx
                block <- jitFlattenS cfg block ((Context.reloadAllocPtr ()))
            match directSigOpt with
            | Some sig_ when sig_.ReturnsFloat ->
                jitStoreFRegResult cfg block (callFloatResultHome ctx vr body args) FReg.F0
            | _ ->
                jitStoreResult cfg block (callResultHome ctx vr body args)
            current <- body
        | CallIndirect(vr, addr, args, body) ->
            CodegenThread.DiagCallIndirect <- CodegenThread.DiagCallIndirect + 1
            let callRootFrame = tryBuildCallRootFrame ctx true "call_indirect" vr body (addr :: args)
            let allocatedCallerSaved = callerSavedRegsForCallWithRootFrame ctx callRootFrame.IsSome vr body
            let savedFRegs = liveFRegsForCall ctx true vr body
            let fpSaveBytes, fpSaveS = saveFRegsToStack savedFRegs
            let reserve = outgoingWordsBytes (callRootFrameBytes callRootFrame + Js.Asm.Abi.pushSize allocatedCallerSaved.Length + fpSaveBytes) args.Length
            callRootFrame |> Option.iter (fun map ->
                block <- jitFlattenS cfg block (storeRootHomes map)
                block <- jitFlattenS cfg block (pushGcBitmapRootFrame map))
            jitEmit cfg block (CRaw (Mc.push allocatedCallerSaved))
            if fpSaveBytes > 0 then block <- jitFlattenS cfg block fpSaveS
            if reserve > 0 then jitEmit cfg block (CRaw (Mc.adjustSp (-reserve)))
            for i, arg in List.indexed args do
                block <- jitFlattenS cfg block (storeOutgoingAtom ctx Reg.R1 i arg)
            block <- jitFlattenS cfg block (loadCallTargetTo ctx addr Reg.R0)
            if CodegenThread.AotState.IsSome then
                jitEmit cfg block (CRaw (Mc.callReg Reg.R0))
            else
                jitEmit cfg block (CCallLabel (jitEnsureIndirectCallHelper cfg))
            emitJitCallSafepointMark ctx cfg block true callRootFrame
            if reserve > 0 then jitEmit cfg block (CRaw (Mc.adjustSp reserve))
            if fpSaveBytes > 0 then block <- jitFlattenS cfg block (restoreFRegsFromStack fpSaveBytes savedFRegs)
            jitEmit cfg block (CRaw (Mc.pop allocatedCallerSaved))
            callRootFrame |> Option.iter (fun map ->
                block <- jitFlattenS cfg block (popGcBitmapRootFrame map)
                block <- jitFlattenS cfg block (reloadRootHomes map))
            block <- jitFlattenS cfg block ((Context.reloadAllocPtr ()))
            clearKnownYoungHeapRefs ctx
            jitStoreResult cfg block (callResultHome ctx vr body (addr :: args))
            current <- body
        | CallDirect(vr, addr, args, body) ->
            emitNativeCall ctx vr addr args body (fun s -> block <- jitFlattenS cfg block s)
            clearKnownYoungHeapRefs ctx
            jitStoreResult cfg block (callResultHome ctx vr body args)
            current <- body
        | JsCall(vr, funcName, thisArg, args, body) ->
            let callRootFrame =
                tryBuildCallRootFrame
                    ctx
                    (directCallMaySafepoint ctx funcName)
                    ("jscall:" + funcName)
                    vr
                    body
                    (jsCallExtraRootAtoms ctx funcName thisArg args)
            let allocatedCallerSaved = callerSavedRegsForCallWithRootFrame ctx callRootFrame.IsSome vr body
            let savedFRegs = liveFRegsForCall ctx true vr body
            let fpSaveBytes, fpSaveS = saveFRegsToStack savedFRegs
            let argCount = List.length args
            // Words: this, argCount, the arguments.
            let reserve = outgoingWordsBytes (callRootFrameBytes callRootFrame + Js.Asm.Abi.pushSize allocatedCallerSaved.Length + fpSaveBytes) (argCount + 2)
            callRootFrame |> Option.iter (fun map ->
                block <- jitFlattenS cfg block (storeRootHomes map)
                block <- jitFlattenS cfg block (pushGcBitmapRootFrame map))
            jitEmit cfg block (CRaw (Mc.push allocatedCallerSaved))
            if fpSaveBytes > 0 then block <- jitFlattenS cfg block fpSaveS
            jitEmit cfg block (CRaw (Mc.adjustSp (-reserve)))
            for i, arg in List.indexed args do
                block <- jitFlattenS cfg block (storeOutgoingAtom ctx Reg.R0 (i + 2) arg)
            jitEmit cfg block (CRaw (movImmBest Reg.R0 (int64 argCount)))
            jitEmit cfg block (CRaw (Mc.st64 Reg.SP 8 Reg.R0))
            block <- jitFlattenS cfg block (storeOutgoingAtom ctx Reg.R0 0 thisArg)
            let funcIdx = jitLabel cfg funcName
            jitEmit cfg block (CCallLabel funcIdx)
            emitJitCallSafepointMark ctx cfg block (directCallMaySafepoint ctx funcName) callRootFrame
            jitEmit cfg block (CRaw (Mc.adjustSp reserve))
            if fpSaveBytes > 0 then block <- jitFlattenS cfg block (restoreFRegsFromStack fpSaveBytes savedFRegs)
            jitEmit cfg block (CRaw (Mc.pop allocatedCallerSaved))
            callRootFrame |> Option.iter (fun map ->
                block <- jitFlattenS cfg block (popGcBitmapRootFrame map)
                block <- jitFlattenS cfg block (reloadRootHomes map))
            block <- jitFlattenS cfg block ((Context.reloadAllocPtr ()))
            if directCallMaySafepoint ctx funcName then clearKnownYoungHeapRefs ctx
            jitStoreResult cfg block (callResultHome ctx vr body (thisArg :: args))
            current <- body
        | JsCallIndirect(vr, addr, thisArg, args, body) ->
            CodegenThread.DiagJsCallIndirect <- CodegenThread.DiagJsCallIndirect + 1
            let callRootFrame = tryBuildCallRootFrame ctx true "jscall_indirect" vr body (addr :: thisArg :: args)
            let allocatedCallerSaved = callerSavedRegsForCallWithRootFrame ctx callRootFrame.IsSome vr body
            let savedFRegs = liveFRegsForCall ctx true vr body
            let fpSaveBytes, fpSaveS = saveFRegsToStack savedFRegs
            let argCount = List.length args
            let reserve = outgoingWordsBytes (callRootFrameBytes callRootFrame + Js.Asm.Abi.pushSize allocatedCallerSaved.Length + fpSaveBytes) (argCount + 2)
            callRootFrame |> Option.iter (fun map ->
                block <- jitFlattenS cfg block (storeRootHomes map)
                block <- jitFlattenS cfg block (pushGcBitmapRootFrame map))
            jitEmit cfg block (CRaw (Mc.push allocatedCallerSaved))
            if fpSaveBytes > 0 then block <- jitFlattenS cfg block fpSaveS
            jitEmit cfg block (CRaw (Mc.adjustSp (-reserve)))
            for i, arg in List.indexed args do
                block <- jitFlattenS cfg block (storeOutgoingAtom ctx Reg.R0 (i + 2) arg)
            jitEmit cfg block (CRaw (movImmBest Reg.R0 (int64 argCount)))
            jitEmit cfg block (CRaw (Mc.st64 Reg.SP 8 Reg.R0))
            block <- jitFlattenS cfg block (storeOutgoingAtom ctx Reg.R0 0 thisArg)
            block <- jitFlattenS cfg block (loadCallTargetTo ctx addr Reg.R0)
            if CodegenThread.AotState.IsSome then
                jitEmit cfg block (CRaw (Mc.callReg Reg.R0))
            else
                jitEmit cfg block (CCallLabel (jitEnsureIndirectCallHelper cfg))
            emitJitCallSafepointMark ctx cfg block true callRootFrame
            jitEmit cfg block (CRaw (Mc.adjustSp reserve))
            if fpSaveBytes > 0 then block <- jitFlattenS cfg block (restoreFRegsFromStack fpSaveBytes savedFRegs)
            jitEmit cfg block (CRaw (Mc.pop allocatedCallerSaved))
            callRootFrame |> Option.iter (fun map ->
                block <- jitFlattenS cfg block (popGcBitmapRootFrame map)
                block <- jitFlattenS cfg block (reloadRootHomes map))
            block <- jitFlattenS cfg block ((Context.reloadAllocPtr ()))
            clearKnownYoungHeapRefs ctx
            jitStoreResult cfg block (callResultHome ctx vr body (addr :: thisArg :: args))
            current <- body
        | PopCatch(body) ->
            for s in unlinkCatchFrame () do block <- jitFlattenS cfg block s
            for s in (unlinkCatchRootFrame ()) do block <- jitFlattenS cfg block s
            jitEmit cfg block (CRaw (Mc.adjustSp (catchSavedRegsBytes ())))
            current <- body
        | _ ->
            running <- false
    match terminal with
    | Some term -> (block, term)
    | None -> (block, TerminalExpr current)

/// JIT compile LetICGet — builds IC S tree and lowers it, returns the done block index.
and private jitCompileICGet (ctx: AllocCtx) (builtins: BuiltinRegistry) (cfg: JitCfg) (curBlock: int) (icRootFrame: JsSlowFrame) (loc: Location) (obj: Atom) (propHash: int64) (icDataAddr: int64) : int =
    let il = freshGuardLabel "jit_ic_get"
    let lbl name = il + "_" + name
    let icS = icGetViaSlowPathS ctx builtins icRootFrame loc obj propHash icDataAddr lbl Nil
    let _ = jitLowerS cfg curBlock icS
    cfg.Labels.[jitScopedLabelKey (lbl "done")]

/// JIT compile LetICSet — builds write IC S tree and lowers it, returns the done block index.
and private jitCompileICSet (ctx: AllocCtx) (builtins: BuiltinRegistry) (cfg: JitCfg) (curBlock: int) (icRootFrame: JsSlowFrame) (loc: Location) (obj: Atom) (keyStr: Atom) (value: Atom) (propHash: int64) (icDataAddr: int64) (isStrict: bool) : int =
    let il = freshGuardLabel "jit_ic_set"
    let lbl name = il + "_" + name
    let icS = icSetViaSlowPathS ctx builtins icRootFrame loc obj keyStr value propHash icDataAddr isStrict lbl Nil
    let _ = jitLowerS cfg curBlock icS
    cfg.Labels.[jitScopedLabelKey (lbl "done")]

/// JIT compile LowIR to JitCfg blocks — mirrors compile but emits directly.
/// LetICGet is extracted to jitCompileICGet to reduce stack frame size.
type private JitCompileWorkItem =
    | CompileExpr of int * Expr * VReg[] * (int -> unit)
    | DeliverCont of (int -> unit) * int

let private jitCompile (ctx: AllocCtx) (builtins: BuiltinRegistry) (cfg: JitCfg) (block: int) (expr: Expr) : int =
    let work = System.Collections.Generic.Stack<JitCompileWorkItem>()
    let mutable result = 0
    let push block expr cont = work.Push(CompileExpr(block, expr, [||], cont))
    let deliver cont nextBlock = work.Push(DeliverCont(cont, nextBlock))
    let pushProtected block expr cont =
        let unprotect = protectCurrentlyAllocated ctx
        push block expr (fun nextBlock ->
            unprotect()
            cont nextBlock)
    let pushProtectedWithYoung block expr youngRefs cont =
        let unprotect = protectCurrentlyAllocated ctx
        work.Push(CompileExpr(block, expr, youngRefs, fun nextBlock ->
            unprotect()
            cont nextBlock))

    push block expr (fun nextBlock -> result <- nextBlock)

    while work.Count > 0 do
        match work.Pop() with
        | DeliverCont(cont, nextBlock) ->
            cont nextBlock

        | CompileExpr(block, expr, entryYoungRefs, itemCont) ->
            let mutable iterBlock = block
            let mutable iterExpr = expr
            let mutable iterYoung = entryYoungRefs
            let mutable iterating = true
            while iterating do
                let (curBlock, terminal) = jitCompileLinear ctx builtins cfg iterBlock iterExpr iterYoung
                let liveYoung = snapshotKnownYoungHeapRefs ctx
                iterYoung <- [||]
                let emitBranchChain (entryYoung: VReg[]) firstTest firstThen firstElse =
                    let mutable curYoung = entryYoung
                    let cases = ResizeArray<_>()
                    cases.Add((0, firstTest, firstThen))
                    let mutable curElse = firstElse
                    let mutable flattening = true
                    while flattening do
                        match tryBranchFromExprWithJs ctx builtins curElse with
                        | Some(test, thn, els) ->
                            cases.Add((cases.Count, test, thn))
                            curElse <- els
                        | None ->
                            flattening <- false
                    let checkBlocks =
                        Array.init cases.Count (fun i ->
                            if i = 0 && cfg.Blocks.[curBlock].Term.IsNone then curBlock
                            else jitNewBlock cfg)
                    let thenBlocks = Array.init cases.Count (fun _ -> jitNewBlock cfg)
                    let elseBlock = jitNewBlock cfg
                    let doneBlock = jitNewBlock cfg
                    let caseYoung = Array.zeroCreate<VReg[]> cases.Count
                    for i = 0 to cases.Count - 1 do
                        let (_, test, _) = cases.[i]
                        let nextCheck = if i < cases.Count - 1 then checkBlocks.[i + 1] else elseBlock
                        if branchTestCanSafepoint test then
                            curYoung <- [||]
                        caseYoung.[i] <- curYoung
                        jitEmitBranchTest ctx cfg checkBlocks.[i] test thenBlocks.[i] nextCheck
                    let elseYoung = curYoung
                    let rec enqueueThen i =
                        if i >= cases.Count then
                            pushProtectedWithYoung elseBlock curElse elseYoung (fun elseCont ->
                                if cfg.Blocks.[elseCont].Term.IsNone then
                                    jitTerm cfg elseCont (CJmp doneBlock)
                                deliver itemCont doneBlock)
                        else
                            let (_, _, thn) = cases.[i]
                            pushProtectedWithYoung thenBlocks.[i] thn caseYoung.[i] (fun cont ->
                                if cfg.Blocks.[cont].Term.IsNone then
                                    jitTerm cfg cont (CJmp doneBlock)
                                enqueueThen (i + 1))
                    enqueueThen 0
                    iterating <- false

                match terminal with
                | TerminalBranch(test, thenBranch, elseBranch) ->
                    // Wave 5 ISel: Fuse simple diamond select / `If` returning or joining pure GPR atoms
                    // into branchless `CMOVcc` (x86_64) / `CSEL` (ARM64) — zero branch mispredictions!
                    let tryEmitDiamondSelect () : bool =
                        if not (wave5SelectEnabled ()) || ctx.IsMainEntry then false
                        elif Js.Asm.Target.isPpc () then false
                        else
                            let isNonFloatGprAtom (a: Atom) =
                                match a with
                                | Lit _ -> true
                                | Vreg vr ->
                                    if ctx.DoubleFloatVRegs.Contains vr then false
                                    else
                                        match ctx.VRegLoc.TryGetValue vr with
                                        | true, InFReg _ -> false
                                        | _ -> true
                            let tryPureSelectOp (op: Op) =
                                match op with
                                | IAdd (W32 | W64 as w) -> Some (Machine.AluOp.Add, (if w = W32 then Machine.W32 else Machine.W64))
                                | ISub (W32 | W64 as w) -> Some (Machine.AluOp.Sub, (if w = W32 then Machine.W32 else Machine.W64))
                                | IAnd (W32 | W64 as w) -> Some (Machine.AluOp.And, (if w = W32 then Machine.W32 else Machine.W64))
                                | IOr  (W32 | W64 as w) -> Some (Machine.AluOp.Or,  (if w = W32 then Machine.W32 else Machine.W64))
                                | IXor (W32 | W64 as w) -> Some (Machine.AluOp.Xor, (if w = W32 then Machine.W32 else Machine.W64))
                                | _ -> None
                            let isSimpleTail e =
                                match e with
                                | LowIR.Goto _ -> true
                                | LetAtom _ ->
                                    let rec go d = function
                                        | LowIR.Goto _ -> true
                                        | LetAtom(p, a, rest) when d < 16 && not (ctx.DoubleFloatVRegs.Contains p) && isNonFloatGprAtom a ->
                                            go (d + 1) rest
                                        | _ -> false
                                    go 0 e
                                | _ -> false
                            let unwrapArmReturn = function
                                | Return ta when not ctx.ReturnsFloat && isNonFloatGprAtom ta ->
                                    Some (Choice1Of2 ta)
                                | LetPrim(tv, LowOp op, [a; b], Return (Vreg tr))
                                    when not ctx.ReturnsFloat && tr = tv
                                         && not (isRootReg tv)
                                         && not (ctx.DoubleFloatVRegs.Contains tv)
                                         && not (ctx.ReleaseProtected.Contains tv)
                                         && isNonFloatGprAtom a && isNonFloatGprAtom b ->
                                    match tryPureSelectOp op with
                                    | Some (aluOp, mw) -> Some (Choice2Of2 (aluOp, mw, a, b))
                                    | None -> None
                                | _ -> None
                            let unwrapArmJoin = function
                                | LetAtom(p, ta, tail)
                                    when not (ctx.DoubleFloatVRegs.Contains p) && isNonFloatGprAtom ta && isSimpleTail tail ->
                                    Some (p, Choice1Of2 ta, tail)
                                | LetPrim(tv, LowOp op, [a; b], LetAtom(p, Vreg tr, tail))
                                    when tr = tv
                                         && not (isRootReg tv)
                                         && not (ctx.DoubleFloatVRegs.Contains tv)
                                         && not (ctx.ReleaseProtected.Contains tv)
                                         && not (ctx.DoubleFloatVRegs.Contains p)
                                         && isNonFloatGprAtom a && isNonFloatGprAtom b
                                         && isSimpleTail tail
                                         && not (liveHasReg ctx.LiveRegisters (freeVRegsCached ctx tail) tv) ->
                                    match tryPureSelectOp op with
                                    | Some (aluOp, mw) -> Some (p, Choice2Of2 (aluOp, mw, a, b), tail)
                                    | None -> None
                                | _ -> None
                            let matchDiamond (tE: Expr) (eE: Expr) =
                                match unwrapArmReturn tE, unwrapArmReturn eE with
                                | Some tArm, Some eArm -> Some (None, tArm, eArm, None)
                                | _ ->
                                    match unwrapArmJoin tE, unwrapArmJoin eE with
                                    | Some (p1, tArm, tail1), Some (p2, eArm, tail2) when p1 = p2 && tail1 = tail2 ->
                                        Some (Some p1, tArm, eArm, Some tail1)
                                    | _ -> None
                            let condPlanOpt =
                                match test with
                                | BranchIntCmp(w, cc, lhs, rhs) ->
                                    Some (comparePlan ctx w cc lhs rhs)
                                | BranchRawBool condAtom ->
                                    match condAtom with
                                    | Lit _ -> None
                                    | Vreg _ ->
                                        match tryAtomInOtherReg ctx condAtom with
                                        | Some r -> Some (struct (ValueNone, ValueNone, CTest(false, Machine.W64, r, Rg r)))
                                        | None -> Some (struct (ValueSome condAtom, ValueNone, CTest(false, Machine.W64, Reg.R0, Rg Reg.R0)))
                                | BranchTaggedBool condAtom ->
                                    // BranchTaggedBool branches to elseBlock iff cond == Tag.False (4),
                                    // so the true-arm condition for `Masm.select` is Ne Tag.False.
                                    match condAtom with
                                    | Lit _ -> None
                                    | Vreg _ ->
                                        match tryAtomInOtherReg ctx condAtom with
                                        | Some r -> Some (struct (ValueNone, ValueNone, CCmp(Machine.Ne, Machine.W64, r, Imm Tag.False)))
                                        | None -> Some (struct (ValueSome condAtom, ValueNone, CCmp(Machine.Ne, Machine.W64, Reg.R0, Imm Tag.False)))
                                | _ -> None
                            match condPlanOpt, matchDiamond thenBranch elseBranch with
                            | Some (struct (lOpt, rOpt, cond)), Some(dstVOpt, tArm, eArm, tailOpt) ->
                                let dstLocOk =
                                    match dstVOpt with
                                    | None -> true
                                    | Some p ->
                                        match ctx.VRegLoc.TryGetValue p with
                                        | true, (InFReg _ | RematConst _ | RematFrameAddr _) -> false
                                        | _ -> true
                                let hasArmOp =
                                    (match tArm with Choice2Of2 _ -> true | _ -> false)
                                    || (match eArm with Choice2Of2 _ -> true | _ -> false)
                                if not dstLocOk then false
                                elif hasArmOp && (lOpt.IsSome || rOpt.IsSome) then
                                    // Keep register disjointness airtight: when computing an arm op
                                    // into scratch regs, require condition operands to already live in regs/imms.
                                    false
                                else
                                    let condUsesReg (r: Reg) =
                                        match cond with
                                        | CCmp(_, _, a, Rg b) -> a = r || b = r
                                        | CCmp(_, _, a, Imm _) -> a = r
                                        | CTest(_, _, a, Rg b) -> a = r || b = r
                                        | CTest(_, _, a, Imm _) -> a = r
                                        | _ -> true
                                    let r0Free = lOpt.IsNone && not (condUsesReg Reg.R0)
                                    let r1Free = rOpt.IsNone && not (condUsesReg Reg.R1)
                                    let r2Free = not (List.contains Reg.R2 ctx.AllocatableRegs) && not (condUsesReg Reg.R2)
                                    let tryAllocatedReg (a: Atom) =
                                        match a with
                                        | Vreg vr ->
                                            match ctx.VRegLoc.TryGetValue vr with
                                            | true, InReg r when r <> Reg.R0 && r <> Reg.R1 && (not r2Free || r <> Reg.R2) -> Some r
                                            | _ -> None
                                        | Lit _ -> None
                                    let isR0Atom = function
                                        | Vreg vr -> match ctx.VRegLoc.TryGetValue vr with true, InReg r -> r = Reg.R0 | _ -> false
                                        | Lit _ -> false
                                    let armUsesR0 = function
                                        | Choice1Of2 a -> isR0Atom a
                                        | Choice2Of2 (_, _, a, b) -> isR0Atom a || isR0Atom b
                                    let armOpRhsOk mw (b: Atom) =
                                        match b with
                                        | Lit n -> mw = Machine.W32 || (n >= int64 System.Int32.MinValue && n <= int64 System.Int32.MaxValue)
                                        | Vreg _ -> (tryAllocatedReg b).IsSome
                                    let armOk = function
                                        | Choice1Of2 _ -> true
                                        | Choice2Of2 (_, mw, _, b) -> armOpRhsOk mw b
                                    let freeScratches =
                                        [ if r2Free then yield Reg.R2
                                          if r0Free then yield Reg.R0
                                          if r1Free then yield Reg.R1 ]
                                    let anyR0Clobber =
                                        armUsesR0 tArm || armUsesR0 eArm
                                        || (match rOpt with ValueSome a -> isR0Atom a | ValueNone -> false)
                                        || (match lOpt with ValueSome a -> isR0Atom a | ValueNone -> false)
                                    let tRegOpt = match tArm with Choice1Of2 a -> tryAllocatedReg a | Choice2Of2 _ -> None
                                    let eRegOpt = match eArm with Choice1Of2 a -> tryAllocatedReg a | Choice2Of2 _ -> None
                                    let needed = (if tRegOpt.IsNone then 1 else 0) + (if eRegOpt.IsNone then 1 else 0)
                                    if anyR0Clobber || not (armOk tArm) || not (armOk eArm) || needed > freeScratches.Length then
                                        false
                                    else
                                        let mutable si = 0
                                        let emitArmEval (arm: Choice<Atom, Machine.AluOp * Machine.Width * Atom * Atom>) (regOpt: Reg option) =
                                            match arm, regOpt with
                                            | Choice1Of2 _, Some r -> r, Nil
                                            | Choice1Of2 a, None ->
                                                let sr = freeScratches.[si]
                                                si <- si + 1
                                                sr, loadAtomTo ctx a sr
                                            | Choice2Of2 (aluOp, mw, a, b), _ ->
                                                let sr = freeScratches.[si]
                                                si <- si + 1
                                                let rhsOp =
                                                    match b with
                                                    | Lit n -> Imm (if mw = Machine.W32 then int64 (int32 n) else n)
                                                    | Vreg _ -> Rg (tryAllocatedReg b).Value
                                                sr, seqList [ loadAtomTo ctx a sr; Instr(Masm.alu aluOp mw sr sr rhsOp) ]
                                        let tReg, tLoad = emitArmEval tArm tRegOpt
                                        let eReg, eLoad = emitArmEval eArm eRegOpt
                                        // Load condition operands (only for pure atom arms; uses at most R0/R1, disjoint from tReg/eReg!)
                                        match lOpt with
                                        | ValueSome a -> jitFlattenS cfg curBlock (loadAtomTo ctx a Reg.R0) |> ignore
                                        | ValueNone -> ()
                                        match rOpt with
                                        | ValueSome a -> jitFlattenS cfg curBlock (loadAtomTo ctx a Reg.R1) |> ignore
                                        | ValueNone -> ()
                                        if tLoad <> Nil then jitFlattenS cfg curBlock tLoad |> ignore
                                        if eLoad <> Nil then jitFlattenS cfg curBlock eLoad |> ignore
                                        match dstVOpt, tailOpt with
                                        | None, None ->
                                            // Branchless `Return` select: result directly in Reg.R0!
                                            jitEmit cfg curBlock (CRaw (Masm.select cond Machine.W64 Reg.R0 tReg eReg))
                                            System.Threading.Interlocked.Increment(&diagWave5SelectsEmitted) |> ignore
                                            match ctx.EpilogueBlock with
                                            | Some epi -> jitTerm cfg curBlock (CJmp epi)
                                            | None ->
                                                jitFlattenS cfg curBlock (restoreEntryExnChain ctx) |> ignore
                                                jitFlattenS cfg curBlock (Frame.leave ()) |> ignore
                                                jitTerm cfg curBlock CRet
                                            deliver itemCont (jitNewBlock cfg)
                                            iterating <- false
                                            true
                                        | Some dstV, Some tailExpr ->
                                            let loc = allocate ctx dstV
                                            match loc with
                                            | InReg dstR ->
                                                jitEmit cfg curBlock (CRaw (Masm.select cond Machine.W64 dstR tReg eReg))
                                            | Stack slot ->
                                                jitEmit cfg curBlock (CRaw (Masm.select cond Machine.W64 Reg.R0 tReg eReg))
                                                jitFlattenS cfg curBlock (storeRegToStackSlot slot Reg.R0) |> ignore
                                            | _ -> failwith "unreachable select dst loc"
                                            System.Threading.Interlocked.Increment(&diagWave5SelectsEmitted) |> ignore
                                            iterBlock <- curBlock
                                            iterExpr <- tailExpr
                                            true
                                        | _ -> false
                            | _ -> false
                    if not (tryEmitDiamondSelect ()) then
                        emitBranchChain liveYoung test thenBranch elseBranch

                | TerminalExpr(Return(atom)) ->
                    if ctx.IsMainEntry then
                        jitFlattenS cfg curBlock (loadAtom ctx atom) |> ignore
                        jitEmit cfg curBlock (CRaw (Mc.mov Reg.R1 Reg.R0))
                        jitFlattenS cfg curBlock (restoreEntryExnChain ctx) |> ignore
                        jitFlattenS cfg curBlock ((Context.syncAllocPtr ())) |> ignore
                        jitEmit cfg curBlock (CRaw (Mc.mov (Js.Asm.Abi.ret ()) Reg.R1))
                        jitFlattenS cfg curBlock (Frame.restoreManagedPreservedFrom framePtr) |> ignore
                        jitFlattenS cfg curBlock (Frame.leave ()) |> ignore
                        jitTerm cfg curBlock CRet
                    else
                        if ctx.ReturnsFloat then
                            jitFlattenS cfg curBlock (loadAtomToFReg ctx atom FReg.F0) |> ignore
                        else
                            jitFlattenS cfg curBlock (loadAtom ctx atom) |> ignore
                        match ctx.EpilogueBlock with
                        | Some epi ->
                            jitTerm cfg curBlock (CJmp epi)
                        | None ->
                            jitFlattenS cfg curBlock (restoreEntryExnChain ctx) |> ignore
                            jitFlattenS cfg curBlock (Frame.leave ()) |> ignore
                            jitTerm cfg curBlock CRet
                    deliver itemCont (jitNewBlock cfg)
                    iterating <- false

                | TerminalExpr(Throw(contLabel, value)) ->
                    jitFlattenS cfg curBlock (loadAtom ctx value) |> ignore
                    let tgt = jitLabel cfg (jitScopedLabelKey contLabel)
                    jitTerm cfg curBlock (CJmp tgt)
                    deliver itemCont (jitNewBlock cfg)
                    iterating <- false

                | TerminalExpr(LowIR.Goto(name)) ->
                    let tgt = jitLabel cfg (jitScopedLabelKey name)
                    jitTerm cfg curBlock (CJmp tgt)
                    deliver itemCont (jitNewBlock cfg)
                    iterating <- false

                | TerminalExpr(Label(name, body)) ->
                    allocateLabelInputs ctx name
                    let labelBlock = jitLabel cfg (jitScopedLabelKey name)
                    if cfg.Blocks.[curBlock].Term.IsNone then
                        jitTerm cfg curBlock (CJmp labelBlock)
                    iterBlock <- labelBlock
                    iterExpr <- body

                | TerminalExpr(MultiLabel(blocks)) ->
                    match blocks with
                    | [] ->
                        deliver itemCont curBlock
                    | _ ->
                        allocateBlockParams ctx blocks
                        // The continuation walks this group by index; materialize it once.
                        let blocks = List.toArray blocks
                        let firstName, _, _ = blocks.[0]
                        let inlineFirst =
                            ctx.InlineUnreferencedMultiLabelEntryEnabled
                            && cfg.Blocks.[curBlock].Term.IsNone
                            && labelRefCount ctx firstName = 0
                        let labelBlocks =
                            blocks
                            |> Array.mapi (fun i (name, _, _) ->
                                if i = 0 && inlineFirst then
                                    curBlock
                                else
                                    jitLabel cfg (jitScopedLabelKey name))
                        if not inlineFirst && cfg.Blocks.[curBlock].Term.IsNone then
                            jitTerm cfg curBlock (CJmp labelBlocks.[0])
                        let continuation = ref curBlock
                        let rec enqueueBlock i =
                            if i >= blocks.Length then
                                deliver itemCont !continuation
                            else
                                let (name, _, body) = blocks.[i]
                                allocateLabelInputs ctx name
                                let blockIdx = labelBlocks.[i]
                                pushProtected blockIdx body (fun bodyCont ->
                                    let isLast = i = blocks.Length - 1
                                    if cfg.Blocks.[bodyCont].Term.IsNone then
                                        if not isLast then
                                            jitTerm cfg bodyCont (CJmp labelBlocks.[i + 1])
                                        else
                                            continuation := bodyCont
                                    elif isLast then
                                        continuation := jitNewBlock cfg
                                    enqueueBlock (i + 1))
                        enqueueBlock 0
                    iterating <- false

                | TerminalExpr(CaseTaggedBool(cond, thenBranch, elseBranch)) ->
                    emitBranchChain liveYoung (BranchTaggedBool cond) thenBranch elseBranch
                | TerminalExpr(CaseRawBool(cond, thenBranch, elseBranch)) ->
                    emitBranchChain liveYoung (BranchRawBool cond) thenBranch elseBranch

                | TerminalExpr(TailCall(funcName, args)) ->
                    System.Threading.Interlocked.Increment(&diagTailCallsEmitted) |> ignore
                    let tailBlock =
                        match Map.tryFind funcName ctx.DirectRegCallSigs with
                        | Some sig_ when args.Length = sig_.ArgLocs.Length ->
                            System.Threading.Interlocked.Increment(&diagWave4RegCallSites) |> ignore
                            jitLoadDirectCallArgs ctx cfg curBlock sig_ true args
                        | _ ->
                            for i, arg in List.indexed args do
                                jitFlattenS cfg curBlock (loadAtom ctx arg) |> ignore
                                jitFlattenS cfg curBlock (Instr(Mc.st64 framePtr (16 + i * 8) Reg.R0)) |> ignore
                            curBlock
                    let trampBlock = jitNewBlock cfg
                    jitTerm cfg tailBlock (CJmp trampBlock)
                    ctx.TailCallTrampolines.Add((trampBlock, jitLabel cfg funcName))
                    deliver itemCont (jitNewBlock cfg)
                    iterating <- false

                | TerminalExpr(TailJump(target)) ->
                    jitFlattenS cfg curBlock (loadAtom ctx target) |> ignore
                    if ctx.IsMainEntry then
                        jitEmit cfg curBlock (CRaw (Mc.callReg Reg.R0))
                        jitEmit cfg curBlock (CRaw (Mc.mov Reg.R1 Reg.R0))
                        jitFlattenS cfg curBlock (restoreEntryExnChain ctx) |> ignore
                        jitFlattenS cfg curBlock ((Context.syncAllocPtr ())) |> ignore
                        jitEmit cfg curBlock (CRaw (Mc.mov (Js.Asm.Abi.ret ()) Reg.R1))
                        jitFlattenS cfg curBlock (Frame.restoreManagedPreservedFrom framePtr) |> ignore
                        jitFlattenS cfg curBlock (Frame.leave ()) |> ignore
                        jitTerm cfg curBlock CRet
                    else
                        let trampBlock = jitNewBlock cfg
                        jitTerm cfg curBlock (CJmp trampBlock)
                        ctx.TailJumpTrampolines.Add(trampBlock)
                    deliver itemCont (jitNewBlock cfg)
                    iterating <- false

                | TerminalExpr(Switch(width, scrutinee, cases, defaultBranch)) ->
                    let sorted = cases |> List.sortBy fst |> List.toArray
                    let defaultBlock = jitNewBlock cfg
                    let armBlocks = Array.init sorted.Length (fun _ -> jitNewBlock cfg)
                    // Partition sorted cases into dense O(1) jump-table clusters (>= 4 cases,
                    // stride 1 for raw ints/DU tags or stride 8 for F# SMI-tagged ints) and sparse singles.
                    let segments = ResizeArray<struct (int * int * int64 * int)>()
                    let mutable si = 0
                    while si < sorted.Length do
                        let mutable bestHi = -1
                        let mutable bestStride = 1L
                        let mutable bestSpan = 0
                        for stride in [| 1L; 8L |] do
                            let k0 = fst sorted.[si]
                            let mutable validHi = si
                            let mutable k = si + 1
                            while k < sorted.Length do
                                let kn = fst sorted.[k]
                                let diff = uint64 (kn - k0)
                                if kn >= k0 && diff <= uint64 (512L * stride) && (kn - k0) % stride = 0L then
                                    let span = int (diff / uint64 stride) + 1
                                    let count = k - si + 1
                                    if span <= 512 && span <= count * 2 + 4 then
                                        validHi <- k
                                    k <- k + 1
                                else
                                    k <- sorted.Length
                            let count = validHi - si + 1
                            if count >= 4 && validHi > bestHi then
                                bestHi <- validHi
                                bestStride <- stride
                                bestSpan <- int (uint64 (fst sorted.[validHi] - k0) / uint64 stride) + 1
                        if bestHi >= si + 3 then
                            segments.Add(struct (si, bestHi, bestStride, bestSpan))
                            si <- bestHi + 1
                        else
                            segments.Add(struct (si, si, 0L, 1))
                            si <- si + 1
                    let segArr = segments.ToArray()
                    // Load scrutinee into Reg.R0 (sign-extending W32 to W64 so all comparisons & offsets are uniform).
                    jitLoadAtomTo ctx cfg curBlock scrutinee Reg.R0
                    match width with
                    | W32 -> jitEmit cfg curBlock (CRaw (Masm.extend true Machine.W32 Reg.R0 Reg.R0))
                    | _ -> ()
                    let emitClusterBlock (b: int) (lo: int) (hi: int) (stride: int64) (span: int) =
                        System.Threading.Interlocked.Increment(&diagSwitchJumpTablesEmitted) |> ignore
                        let minKey = fst sorted.[lo]
                        let targets = Array.create span defaultBlock
                        for k = lo to hi do
                            let slot = int (uint64 (fst sorted.[k] - minKey) / uint64 stride)
                            targets.[slot] <- armBlocks.[k]
                        let mutable cur = b
                        if minKey <> 0L then
                            jitEmit cfg cur (CRaw (movImmBest Reg.R1 minKey))
                            jitEmit cfg cur (CRaw (Masm.alu Machine.AluOp.Sub Machine.W64 Reg.R0 Reg.R0 (Rg Reg.R1)))
                        if stride = 8L then
                            let alignedBlk = jitNewBlock cfg
                            jitTerm cfg cur (CJcc(Cond.CTest(true, Machine.W64, Reg.R0, Imm 7L), alignedBlk, defaultBlock))
                            cur <- alignedBlk
                            jitEmit cfg cur (CRaw (Masm.alu Machine.AluOp.Shr Machine.W64 Reg.R0 Reg.R0 (Imm 3L)))
                        let jtBlk = jitNewBlock cfg
                        jitEmit cfg cur (CRaw (movImmBest Reg.R1 (int64 span)))
                        jitTerm cfg cur (CJcc(Cond.CBelow(Reg.R0, Reg.R1), jtBlk, defaultBlock))
                        jitTerm cfg jtBlk (CJumpTable(Reg.R0, Reg.R1, Reg.R2, targets))
                    let rec emitDecisionTree (b: int) (lo: int) (hi: int) =
                        if lo > hi then
                            jitTerm cfg b (CJmp defaultBlock)
                        elif lo = hi then
                            let struct (cLo, cHi, stride, span) = segArr.[lo]
                            if stride <> 0L then
                                emitClusterBlock b cLo cHi stride span
                            else
                                jitEmit cfg b (CRaw (movImmBest Reg.R1 (fst sorted.[cLo])))
                                jitTerm cfg b (CJcc(Cond.CEqual(Reg.R0, Reg.R1), armBlocks.[cLo], defaultBlock))
                        else
                            let mid = (lo + hi) / 2
                            let struct (cLo, cHi, stride, span) = segArr.[mid]
                            let leftBlk = jitNewBlock cfg
                            let rightBlk = jitNewBlock cfg
                            if stride <> 0L then
                                let geMinBlk = jitNewBlock cfg
                                let inClusterBlk = jitNewBlock cfg
                                jitEmit cfg b (CRaw (movImmBest Reg.R1 (fst sorted.[cLo])))
                                jitTerm cfg b (CJcc(Cond.CLess(Reg.R0, Reg.R1), leftBlk, geMinBlk))
                                jitEmit cfg geMinBlk (CRaw (movImmBest Reg.R1 (fst sorted.[cHi])))
                                jitTerm cfg geMinBlk (CJcc(Cond.CGreater(Reg.R0, Reg.R1), rightBlk, inClusterBlk))
                                emitClusterBlock inClusterBlk cLo cHi stride span
                            else
                                let neBlk = jitNewBlock cfg
                                jitEmit cfg b (CRaw (movImmBest Reg.R1 (fst sorted.[cLo])))
                                jitTerm cfg b (CJcc(Cond.CEqual(Reg.R0, Reg.R1), armBlocks.[cLo], neBlk))
                                jitTerm cfg neBlk (CJcc(Cond.CLess(Reg.R0, Reg.R1), leftBlk, rightBlk))
                            emitDecisionTree leftBlk lo (mid - 1)
                            emitDecisionTree rightBlk (mid + 1) hi
                    if segArr.Length > 1 || (segArr.Length = 1 && (let struct (_, _, s, _) = segArr.[0] in s = 0L)) then
                        System.Threading.Interlocked.Increment(&diagSwitchDecisionTreesEmitted) |> ignore
                    emitDecisionTree curBlock 0 (segArr.Length - 1)
                    let doneBlock = jitNewBlock cfg
                    let mutable anyFallthrough = false
                    let rec enqueueArm i =
                        if i >= sorted.Length then
                            pushProtected defaultBlock defaultBranch (fun defCont ->
                                if cfg.Blocks.[defCont].Term.IsNone then
                                    jitTerm cfg defCont (CJmp doneBlock)
                                    anyFallthrough <- true
                                deliver itemCont (if anyFallthrough then doneBlock else jitNewBlock cfg))
                        else
                            pushProtected armBlocks.[i] (snd sorted.[i]) (fun armCont ->
                                if cfg.Blocks.[armCont].Term.IsNone then
                                    jitTerm cfg armCont (CJmp doneBlock)
                                    anyFallthrough <- true
                                enqueueArm (i + 1))
                    enqueueArm 0
                    iterating <- false

                | TerminalExpr(PushCatchFrame(ctxAddr, handlerLabel, body, afterBody)) ->
                    let exnChainOffset = Context.ExceptionHandlerChain
                    let bodyLocalLabels = collectLabelsInExpr body
                    let bodyWithPop = ensurePopCatchOnNormalExit bodyLocalLabels body
                    let bodyBlock = jitNewBlock cfg
                    let popBlock = jitNewBlock cfg
                    let handlerBlock = jitLabel cfg handlerLabel
                    let afterBlock = jitNewBlock cfg
                    let handlerLive = freeVRegsCached ctx afterBody
                    jitFlattenS cfg curBlock (ensureCatchBodyDefinedVRegsOnStack ctx handlerLive) |> ignore
                    let liveAtEntry = LiveBits.union (freeVRegsCached ctx body) handlerLive
                    for s in pushCatchSavedRegs ctx liveAtEntry do jitFlattenS cfg curBlock s |> ignore
                    jitEmit cfg curBlock (CRaw (CatchFrame.reserveBytes ()))
                    jitFlattenS cfg curBlock (loadContextField Reg.R2 exnChainOffset) |> ignore
                    jitEmit cfg curBlock (CRaw (CatchFrame.storeAtStackTopBytes CatchFrame.prevSlot Reg.R2))
                    jitEmit cfg curBlock (CLeaLabel(Reg.R1, handlerBlock))
                    jitEmit cfg curBlock (CRaw (CatchFrame.storeAtStackTopBytes CatchFrame.handlerSlot Reg.R1))
                    jitEmit cfg curBlock (CRaw (CatchFrame.storeAtStackTopBytes CatchFrame.savedFramePtrSlot framePtr))
                    jitEmit cfg curBlock (CRaw (Mc.mov Reg.R2 Reg.SP))
                    jitFlattenS cfg curBlock (storeContextField exnChainOffset Reg.R2) |> ignore
                    jitTerm cfg curBlock (CJmp bodyBlock)
                    pushProtected bodyBlock bodyWithPop (fun bodyCont ->
                        if cfg.Blocks.[bodyCont].Term.IsNone then
                            jitTerm cfg bodyCont (CJmp popBlock)
                        for s in unlinkCatchFrame () do jitFlattenS cfg popBlock s |> ignore
                        for s in (unlinkCatchRootFrame ()) do jitFlattenS cfg popBlock s |> ignore
                        jitEmit cfg popBlock (CRaw (Mc.adjustSp (catchSavedRegsBytes ())))
                        jitTerm cfg popBlock (CJmp afterBlock)
                        for s in unlinkCatchFrame () do jitFlattenS cfg handlerBlock s |> ignore
                        for s in (unlinkCatchRootFrame ()) do jitFlattenS cfg handlerBlock s |> ignore
                        for s in restoreCatchSavedRegs () do jitFlattenS cfg handlerBlock s |> ignore
                        pushProtected handlerBlock afterBody (fun handlerCont ->
                            if cfg.Blocks.[handlerCont].Term.IsNone then
                                jitTerm cfg handlerCont (CJmp afterBlock)
                            deliver itemCont afterBlock))
                    iterating <- false

                | TerminalExpr(PushCatch(handlerLabel, body)) ->
                    let exnChainOffset = Context.ExceptionHandlerChain
                    let bodyBlock = jitNewBlock cfg
                    let stubBlock = jitNewBlock cfg
                    let handlerLive =
                        Map.tryFind handlerLabel ctx.LabelLiveIns |> Option.defaultValue ctx.LiveRegisters.Empty
                    jitFlattenS cfg curBlock (ensureCatchBodyDefinedVRegsOnStack ctx handlerLive) |> ignore
                    let liveAtEntry = LiveBits.union (freeVRegsCached ctx body) handlerLive
                    for s in pushCatchSavedRegs ctx liveAtEntry do jitFlattenS cfg curBlock s |> ignore
                    jitEmit cfg curBlock (CRaw (CatchFrame.reserveBytes ()))
                    jitFlattenS cfg curBlock (loadContextField Reg.R2 exnChainOffset) |> ignore
                    jitEmit cfg curBlock (CRaw (CatchFrame.storeAtStackTopBytes CatchFrame.prevSlot Reg.R2))
                    jitEmit cfg curBlock (CLeaLabel(Reg.R1, stubBlock))
                    jitEmit cfg curBlock (CRaw (CatchFrame.storeAtStackTopBytes CatchFrame.handlerSlot Reg.R1))
                    jitEmit cfg curBlock (CRaw (CatchFrame.storeAtStackTopBytes CatchFrame.savedFramePtrSlot framePtr))
                    jitEmit cfg curBlock (CRaw (Mc.mov Reg.R2 Reg.SP))
                    jitFlattenS cfg curBlock (storeContextField exnChainOffset Reg.R2) |> ignore
                    jitTerm cfg curBlock (CJmp bodyBlock)
                    pushProtected bodyBlock body (fun bodyCont ->
                        jitEmit cfg stubBlock (CRaw (CatchFrame.releaseBytes ()))
                        for s in (unlinkCatchRootFrame ()) do jitFlattenS cfg stubBlock s |> ignore
                        for s in restoreCatchSavedRegs () do jitFlattenS cfg stubBlock s |> ignore
                        let handlerBlockIdx = jitLabel cfg (jitScopedLabelKey handlerLabel)
                        jitTerm cfg stubBlock (CJmp handlerBlockIdx)
                        deliver itemCont bodyCont)
                    iterating <- false

                | TerminalExpr(ThrowWithUnwind(_ctxAddr, value)) ->
                    CodegenThread.TwuSiteCounter <- CodegenThread.TwuSiteCounter + 1
                    let siteId = CodegenThread.TwuSiteCounter
                    let aot = CodegenThread.AotState.IsSome
                    jitFlattenS cfg curBlock (loadAtom ctx value) |> ignore
                    if not aot then
                        jitEmit cfg curBlock (CRaw (movImmBest Reg.R1 (int64 siteId)))
                    let restoreExn =
                        if aot then false
                        else
                            match ctx.ExnChainSlot with
                            | Some slot ->
                                jitFlattenS cfg curBlock (loadStackSlotToReg slot Reg.R8) |> ignore
                                true
                            | None -> false
                    jitTerm cfg curBlock (CJmp (jitEnsureThrowWithUnwindHelper cfg restoreExn))
                    deliver itemCont (jitNewBlock cfg)
                    iterating <- false

                | TerminalExpr(LetICGet(vr, obj, propHash, icDataAddr, body)) ->
                    CodegenThread.IcGetCounter <- CodegenThread.IcGetCounter + 1
                    lock icPropHashes (fun () -> icPropHashes.[icDataAddr] <- propHash)
                    let loc = allocate ctx vr
                    let icRootFrame = jsSlowFrame ctx vr body "ic-get"
                    let icDoneBlock = jitCompileICGet ctx builtins cfg curBlock icRootFrame loc obj propHash icDataAddr
                    iterBlock <- icDoneBlock
                    iterExpr <- body

                | TerminalExpr(LetICSet(vr, obj, keyStr, value, propHash, icDataAddr, isStrict, body)) ->
                    let loc = allocate ctx vr
                    let icRootFrame = jsSlowFrame ctx vr body "ic-set"
                    let icDoneBlock = jitCompileICSet ctx builtins cfg curBlock icRootFrame loc obj keyStr value propHash icDataAddr isStrict
                    iterBlock <- icDoneBlock
                    iterExpr <- body

                | TerminalExpr(Loop(_, _, _, _, _)) ->
                    failwith "Loop construct not yet implemented"

                | other ->
                    failwithf "jitCompile: unexpected terminal node: %A" other
    result


let private reportSpillColors enabled name (ctx: AllocCtx) frameSize =
    match ctx.SpillColors with
    | Some plan when enabled ->
        let usedColors = Array.sumBy (fun offset -> if offset = 0 then 0 else 1) plan.Offsets
        let reserved = (ctx.InitialStackOffset - ctx.StackOffset) / sizeof<int64>
        System.Console.Error.WriteLine(
            $"[jit-frame-slots] '{name}' peak-live={plan.PeakLive} colored-vregs={plan.Colors.Count} used-colors={usedColors} "
            + $"reserved-slots={reserved} gc-homes={ctx.GcHomes.Count} aligned-frame={frameSize}")
    | _ -> ()

/// Trace-only attribution of one function, read back from its finished blocks.
/// Call before the blocks are compacted, which merges the raw instructions.
/// All counts are static sites, cold paths included, in blocks reachable from
/// `entry` without entering another root (function or per-program helper):
///   branches      two-way block ends, before branch folding
///   heap_accesses heap load/store nodes; most hold an inline tag guard, which
///                 is raw code and so not in `branches`
///   direct, indirect, shared, leaf, runtime
///                 calls to: program functions, checked computed targets,
///                 routines shared across units, leaves of this unit, and
///                 absolute or external addresses
///   allocs        inline allocation checks (calls to the collector); a
///                 coalesced group is one, allocation inside a callee is none
///   spill_loads, spill_stores
///                 whole instructions moving a register from/to a frame slot,
///                 so root homes and callee saves count, elided accesses do not
///   root_maps, root_slots
///                 nonempty root maps built and the slots they name. A map is
///                 built per safepoint, even if its slow path is not emitted
///   raw_bytes     encoded bytes except calls, address slots and block ends
/// Calls and branches encoded inside raw instructions are not visible here.
let private reportCodeCounts (cfg: JitCfg) (roots: System.Collections.Generic.HashSet<int>) (name: string) (ctx: AllocCtx) (entry: int) (heapAccesses: int) =
    // Helpers are created on demand, so later functions may add more.
    for helper in [ cfg.GcTrampolineHelper; cfg.IndirectCallHelper; cfg.HeapExhaustedHelper
                    cfg.ThrowWithUnwindHelper; cfg.ThrowWithUnwindRestoreHelper ] do
        match helper with
        | Some block -> roots.Add block |> ignore
        | None -> ()
    // Every encoding of a frame-slot access this function could emit; true is a load.
    let spills = System.Collections.Generic.Dictionary<byte[], bool>(HashIdentity.Structural)
    let mutable offset = ctx.InitialStackOffset
    while offset > ctx.StackOffset do
        for reg in Reg.R0 :: Reg.R1 :: Reg.R2 :: allocatableRegs do
            spills.[spillLoadBytes reg offset] <- true
            spills.[spillStoreBytes offset reg] <- false
        offset <- offset - 8
    let gcSymbol = CodegenThread.AotState |> Option.bind (fun a -> a.Options.GcTrampolineSymbol)
    let mutable branches = 0
    let mutable direct = 0
    let mutable indirect = 0
    let mutable shared = 0
    let mutable leaf = 0
    let mutable runtime = 0
    let mutable allocs = 0
    let mutable spillLoads = 0
    let mutable spillStores = 0
    let mutable rawBytes = 0
    let seen = System.Collections.Generic.HashSet<int>()
    let work = System.Collections.Generic.Stack<int>()
    let visit block =
        if (block = entry || not (roots.Contains block)) && seen.Add block then work.Push block
    visit entry
    while work.Count > 0 do
        let block = cfg.Blocks.[work.Pop()]
        for instr in block.Insns do
            match instr with
            | CRaw bytes ->
                rawBytes <- rawBytes + bytes.Length
                match spills.TryGetValue bytes with
                | true, true -> spillLoads <- spillLoads + 1
                | true, false -> spillStores <- spillStores + 1
                | false, _ -> ()
            | CCallLabel target when Some target = cfg.GcTrampolineHelper -> allocs <- allocs + 1
            | CCallLabel target when Some target = cfg.IndirectCallHelper -> indirect <- indirect + 1
            | CCallLabel target when Some target = cfg.HeapExhaustedHelper -> runtime <- runtime + 1
            | CCallLabel target when roots.Contains target -> direct <- direct + 1
            | CCallLabel _ -> leaf <- leaf + 1
            | CCallAddr addr when addr = gcTrampolineAddr -> allocs <- allocs + 1
            | CCallExternalSym sym when Some sym = gcSymbol -> allocs <- allocs + 1
            | CCallAddr _ | CCallExternalSym _ | CCallSym _ -> runtime <- runtime + 1
            | CCallRelative _ -> shared <- shared + 1
            // An exception handler is reached only through its address.
            | CLeaLabel(_, target) -> visit target
            | CMovAddrSlot _ | CLeaExternalSym _ | CMovSymAddr _ | CSafepointMark _ -> ()
        match block.Term with
        | Some(CJmp target) -> visit target
        | Some(CJcc(_, t, f)) ->
            branches <- branches + 1
            visit t
            visit f
        | Some(CJumpTable(_, _, _, targets)) ->
            branches <- branches + 1
            for k = 0 to targets.Length - 1 do visit targets.[k]
        | Some CRet | None -> ()
    // The name comes last: it may contain anything.
    System.Console.Error.WriteLine(
        $"[jit-codegen-counts] branches={branches} heap_accesses={heapAccesses} direct={direct} indirect={indirect} "
        + $"shared={shared} leaf={leaf} runtime={runtime} allocs={allocs} spill_loads={spillLoads} spill_stores={spillStores} "
        + $"root_maps={ctx.GcStackMapCount} root_slots={ctx.GcStackMapRootSlots} raw_bytes={rawBytes} func={name}")

// Count the return address, saved frame pointer and (at the managed entry)
// the registers pushed by the prologue. Outgoing call areas are separate.
let private reportNativeFrame observer frameSize isMain =
    match observer with
    | ValueSome report ->
        // Return address and saved frame pointer, then main's saved registers.
        let saveBytes = if isMain then Js.Asm.Abi.pushSize managedPreserved.Length else 0
        report (frameSize + 16 + saveBytes)
    | ValueNone -> ()

// The normalized/lowered LowIR, per-function allocation contexts (including
// expression-keyed caches), and the mutable CFG builder are needed only until
// the final CFunc is built. Keep them out of the frame that emits its bytes.
[<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
/// Populate ctx.VRegsLiveAcrossCalls, ctx.CallCrossings, and ctx.ForceStackVRegs before allocation begins.
let private computeVRegsLiveAcrossCalls (builtins: BuiltinRegistry) (ctx: AllocCtx) (body: Expr) =
    let collectBinders (root: Expr) =
        let binders = System.Collections.Generic.HashSet<int>()
        let bw = System.Collections.Generic.Stack<Expr>()
        bw.Push root
        while bw.Count > 0 do
            let n = bw.Pop()
            match exprBinder n with
            | ValueSome v -> binders.Add v.Id |> ignore
            | ValueNone -> ()
            iterExprSteps bw.Push n
        binders
    let markForceStack (handlerLive: LiveRegSet) (tryBody: Expr) =
        let binders = collectBinders tryBody
        for v in typedLiveRegs ctx.LiveRegisters handlerLive do
            if binders.Contains v.Id then
                ctx.ForceStackVRegs.Add v |> ignore
                ctx.ReleaseProtected.Add v |> ignore
    let mark rooted (bound: VReg) (rest: Expr) =
        let live = freeVRegsCached ctx rest
        let except = ctx.LiveRegisters.Dense bound.Id
        for ci = 0 to live.Length - 1 do
            let c = live.[ci]
            if not (isNull c) then
                let first = ci * c.Length
                for j = 0 to c.Length - 1 do
                    let mutable bits = c.[j]
                    while bits <> 0UL do
                        let d = ((first + j) <<< 6) + System.Numerics.BitOperations.TrailingZeroCount bits
                        bits <- bits &&& (bits - 1UL)
                        if d <> except then
                            // A published root is reloaded even if assigned
                            // a callee-save. Prefer those for unrooted values.
                            let vr = ctx.LiveRegisters.[d]
                            if not (rooted && ctx.CallRootFramesEnabled && isRootReg vr) then
                                ctx.VRegsLiveAcrossCalls.Add vr |> ignore
                                match ctx.CallCrossings.TryGetValue vr with
                                | true, c -> ctx.CallCrossings.[vr] <- c + 1
                                | false, _ -> ctx.CallCrossings.[vr] <- 1
    let work = System.Collections.Generic.Stack<Expr>()
    work.Push body
    while work.Count > 0 do
        let node = work.Pop()
        match node with
        | Call(vr, target, _, rest)
        | JsCall(vr, target, _, _, rest) ->
            mark (directCallMaySafepoint ctx target) vr rest
        | CallDirect(vr, _, _, rest)
        | CallIndirect(vr, _, _, rest)
        | JsCallIndirect(vr, _, _, _, rest)
        | LetICGet(vr, _, _, _, rest)
        | LetICSet(vr, _, _, _, _, _, _, rest) ->
            mark true vr rest
        | LetPrim(vr, prim, args, rest) ->
            match prim with
            // The poll trampoline preserves all allocatable registers.
            | LowBuiltin "__rbt_preempt_poll"
            | LowOp _ -> ()
            | LowIntrinsic intr when isPureCoalesceIntrinsic intr -> ()
            | LowJsOp _ -> mark true vr rest
            | LowBuiltin name ->
                // Skip inline-only primops (pure inline ops never clobber caller-saved regs;
                // inline allocs push allocatedCallerSaved only on the cold slow path).
                if not (lowBuiltinIsInlineOnlyCodegen name args) then
                    mark (lowBuiltinEmitsCallSafepoint builtins name args) vr rest
            | _ -> mark false vr rest
        | PushCatch(handlerLabel, tryBody) ->
            match Map.tryFind handlerLabel ctx.LabelLiveIns with
            | Some handlerLive -> markForceStack handlerLive tryBody
            | None -> ()
        | PushCatchFrame(_, _, tryBody, afterBody) ->
            markForceStack (freeVRegsCached ctx afterBody) tryBody
        | _ -> ()
        iterExprSteps work.Push node

let private compileProgramToCfg (builtins: BuiltinRegistry) (prog: Program) (jsCallConvention: bool) frameObserver (functionEntry: string option) (compileMain: bool) : CFunc =
    let directPrimBranch = directPrimBranchEnabled()
    let prog = LowIR.normalizeSemanticBuiltinProgram prog
    // Self tail calls become jumps (a join block with GotoArgs), before the passes that read joins.
    let prog = LowIR.selfTailCallsToLoops prog
    let directRegCallSigsPre = directRegCallSigsForProgram jsCallConvention functionEntry prog
    let prog =
        if System.Environment.GetEnvironmentVariable("JS_LOWIR_SIBLING_TCO") <> "0" then
            let ovfMap = directRegCallSigsPre |> Map.map (fun _ s -> s.OverflowCount)
            let retFMap = directRegCallSigsPre |> Map.map (fun _ s -> s.ReturnsFloat)
            LowIR.rewriteSiblingTailCallsWithAbis jsCallConvention ovfMap retFMap prog
        else prog
    let prog =
        if System.Environment.GetEnvironmentVariable("JS_LOWIR_SWITCH") <> "0" then
            LowIR.recognizeSwitches prog
        else prog
    let prog =
        match preemptPollSkip with
        | Some skip -> LowIR.insertPreemptPolls skip prog
        | None -> prog
    // Before join arguments become assignments: the address classification wants
    // join parameters as parameters.
    let prog = rematerializeAddressesAcrossSafepoints builtins (inferFunctionMaySafepoints builtins prog) prog
    // Count edges on the continuation graph, not assignments. Lowering
    // schedules the arguments but preserves function order and targets.
    let incoming = Array.zeroCreate prog.Functions.Length
    prog.Functions |> List.iteri (fun i f -> incoming.[i] <- computeLabelRefCounts f.Body)
    let prog = prog |> LowIR.lowerProgramGotoArgsToAssignments
    let functionMaySafepoints = inferFunctionMaySafepoints builtins prog
    let functionsByName = prog.Functions |> List.map (fun f -> f.Name, f) |> Map.ofList
    let codegenPhaseTrace =
        match System.Environment.GetEnvironmentVariable("JS_CODEGEN_PHASE_TRACE") with
        | "1" | "true" | "TRUE" | "True" -> true
        | _ -> false
    let codegenPhaseTraceThresholdMs =
        match System.Int64.TryParse(System.Environment.GetEnvironmentVariable("JS_CODEGEN_PHASE_TRACE_MS")) with
        | true, value when value >= 0L -> value
        | _ -> 500L
    let directRegCallSigs = directRegCallSigsForProgram jsCallConvention functionEntry prog
    let heapFreeFunctions = computeHeapFreeFunctions builtins prog
    let throwFreeFunctions = computeThrowFreeFunctions builtins prog
    let cfg =
        { Blocks = ResizeArray<CBlock>()
          Leaves = LeafBlocks()
          Labels = System.Collections.Generic.Dictionary<string, int>()
          RootLabels = System.Collections.Generic.HashSet<string>()
          SpillBlock = -1
          SpillMask = 0u
          LastCopy = struct (-1, 0, Reg.R0, Reg.R0)
          SpillOffsets = Array.zeroCreate 32
          GcTrampolineHelper = None
          IndirectCallHelper = None
          HeapExhaustedHelper = None
          ThrowWithUnwindHelper = None
          ThrowWithUnwindRestoreHelper = None }

    // The module expression still participates in escape analysis, but a
    // caller entering a function directly needs no managed entry trampoline.
    let entryBlock = jitRootLabel cfg (if compileMain then "<main>" else defaultArg functionEntry "<main>")

    // Deduplicate functions (keep last definition)
    let dedupedFuncs =
        let seen = System.Collections.Generic.Dictionary<string, int>()
        let funcs = prog.Functions |> List.toArray
        for i = 0 to funcs.Length - 1 do
            seen.[funcs.[i].Name] <- i
        let uniqueIndices = seen.Values |> Seq.toArray |> Array.sort
        uniqueIndices |> Array.map (fun i -> struct (funcs.[i], incoming.[i]))

    for struct (func, _) in dedupedFuncs do
        jitRootLabel cfg func.Name |> ignore

    // Entry blocks for reportCodeCounts.
    let traceRoots: System.Collections.Generic.HashSet<int> =
        if codegenPhaseTrace then
            System.Collections.Generic.HashSet<int>(cfg.RootLabels |> Seq.map (fun name -> cfg.Labels.[name]))
        else null

    // Compile each function
    let swFuncs = System.Diagnostics.Stopwatch.StartNew()
    let totalFuncs = dedupedFuncs.Length
    for fi = 0 to totalFuncs - 1 do
        if fi > 0 && fi % 100 = 0 then
            System.Console.Error.WriteLine("[jit-codegen-funcs] " + string fi + "/" + string totalFuncs + " ("
                + string swFuncs.ElapsedMilliseconds + "ms)")
        let struct (func, labelRefCounts) = dedupedFuncs.[fi]
        let swFuncTotal = System.Diagnostics.Stopwatch.StartNew()
        let body = func.Body
        let func = if obj.ReferenceEquals(body, func.Body) then func else { func with Body = body }
        let markFunc () = swFuncTotal.ElapsedMilliseconds
        CodegenThread.CurrentRootTraceFilter <- rootTraceFuncSetting () |> Option.ofObj
        CodegenThread.CurrentCompileFuncName <- func.Name
        match System.Environment.GetEnvironmentVariable("JS_DEBUG_LOWIR_FUNC") with
        | null | "" -> ()
        | target when func.Name.Contains target ->
            match System.Environment.GetEnvironmentVariable("JS_DEBUG_LOWIR_FILE") with
            | null | "" ->
                eprintfn "[lowir-dump] func=%s params=%d this=%b env=%b directAbi=%b body=%A"
                    func.Name func.Params.Length func.ThisParam func.EnvParam func.DirectCallAbi func.Body
            | path ->
                System.IO.File.WriteAllText(
                    path,
                    sprintf "[lowir-dump] func=%s params=%d this=%b env=%b directAbi=%b\n%A\n"
                        func.Name func.Params.Length func.ThisParam func.EnvParam func.DirectCallAbi func.Body)
        | _ -> ()
        let initialStackOffset = Frame.firstInternalSpillSlot
        let exnChainSlot = exnChainSlotFor initialStackOffset func.Body
        let tExn = markFunc ()
        let labelLiveIns = labelLiveInsForEdges true func.Body
        let labelLiveInsFreeVRegs = functionFreeVRegs labelLiveIns func.Body
        let tLabelLiveIns = markFunc ()
        let struct (vregBindCounts, nonRefs) = bindingFacts labelLiveIns.Registers func.Params func.Body
        let tBindCounts = markFunc ()
        let allocSafepointRoots = computeAllocSafepointRootsWithLabelLiveIns labelLiveIns (freeOfCache labelLiveIns labelLiveInsFreeVRegs) func.Body
        let tAllocRoots = markFunc ()
        let jsCallSafepointRoots = computeCallSafepointRootsWithLabelLiveIns builtins labelLiveIns (freeOfCache labelLiveIns labelLiveInsFreeVRegs) func.Body
        let tCallRoots = markFunc ()
        let zeroDeadRefSlots = (GcPolicy.current ()).ZeroDeadRefSlots
        let isHeapFree = Set.contains func.Name heapFreeFunctions
        let isThrowFree = throwFreeFunctions.Contains func.Name
        let allowR2 = canAllocateR2InFunc isHeapFree func.Body
        let hasPSwitch = exprHasProcessSwitch func.Body
        let (callerRegs, calleeRegs, allRegs, callerSet, calleeSet, callerMask,
             callerFRegs, calleeFRegs, allFRegs, callerFSet, calleeFSet) =
            computeRegPools false exnChainSlot isHeapFree isThrowFree allowR2 hasPSwitch
        let doubleFloats =
            if allFRegs.IsEmpty then System.Collections.Generic.HashSet()
            else collectDoubleFloatVRegs func.Params func.Body
        let funcDirectSigOpt = Map.tryFind func.Name directRegCallSigs
        let funcReturnsFloat =
            match funcDirectSigOpt with
            | Some s -> s.ReturnsFloat
            | None -> false
        let ctx = {
            FreeRegs = allRegs
            FreeFRegs = allFRegs
            FreeStackSlots = []
            FreeRootStackSlots = []
            SpillColors = None
            CallerSavedRegs = callerRegs
            CalleeSavedRegs = calleeRegs
            AllocatableRegs = allRegs
            CallerSavedRegSet = callerSet
            CalleeSavedRegSet = calleeSet
            CallerSavedRegMask = callerMask
            CallerSavedFRegs = callerFRegs
            CalleeSavedFRegs = calleeFRegs
            AllocatableFRegs = allFRegs
            CallerSavedFRegSet = callerFSet
            CalleeSavedFRegSet = calleeFSet
            DoubleFloatVRegs = doubleFloats
            IsHeapFree = isHeapFree
            ReturnsFloat = funcReturnsFloat
            LocalRaEnabled = localRaEnabled()
            ZeroDeadRefSlots = zeroDeadRefSlots
            DirectCompareBranchEnabled = directCompareBranchEnabled()
            DirectCompareBranchW32Enabled = directCompareBranchW32Enabled()
            DirectPrimBranchEnabled = directPrimBranch
            AsciiPredicateBranchEnabled = asciiPredicateBranchEnabled()
            LiveCallerSavesEnabled = liveCallerSavesEnabled()
            CallRootFramesEnabled = callRootFramesEnabled()
            InlineUnreferencedMultiLabelEntryEnabled = inlineUnreferencedMultiLabelEntryEnabled()
            VRegLoc = System.Collections.Generic.Dictionary()
            LocUsers = System.Collections.Generic.Dictionary()
            VRegBindCounts = vregBindCounts
            NonReferenceWords = nonRefs
            KnownAllocPtrs = System.Collections.Generic.HashSet()
            KnownFreshHeapRefs = System.Collections.Generic.HashSet()
            KnownYoungHeapRefs = System.Collections.Generic.HashSet()
            GcHomes = System.Collections.Generic.Dictionary()
            ReleaseProtected = System.Collections.Generic.HashSet()
            LabelLiveIns = labelLiveIns.LiveIns
            LiveRegisters = labelLiveIns.Registers
            FreeVRegsCache = labelLiveInsFreeVRegs
            LabelRefCounts = labelRefCounts
            FunctionMaySafepoints = functionMaySafepoints
            DirectRegCallSigs = directRegCallSigs
            AllocSafepointRoots = allocSafepointRoots
            NextAllocSafepoint = 0
            JsCallSafepointRoots = jsCallSafepointRoots
            NextJsCallSafepoint = 0
            StackOffset = stackOffsetAfterReservedSlots initialStackOffset exnChainSlot
            InitialStackOffset = initialStackOffset
            ExnChainSlot = exnChainSlot
            IsMainEntry = false
            ArgsAreaRoot = argsAreaRootFrameEnabled.Value && not (usesDirectRegCallAbi directRegCallSigs func) && not (usesDirectCallAbi jsCallConvention func) && exprReadsArgsArea func.Body
            AllocatedCallerSaved = System.Collections.Generic.HashSet()
            UsedCalleeSaved = System.Collections.Generic.HashSet()
            AllocatedCallerSavedFRegs = System.Collections.Generic.HashSet()
            UsedCalleeSavedFRegs = System.Collections.Generic.HashSet()
            VRegsLiveAcrossCalls = System.Collections.Generic.HashSet()
            CallCrossings = System.Collections.Generic.Dictionary()
            ForceStackVRegs = System.Collections.Generic.HashSet()
            CalleeSaveSlots = System.Collections.Generic.Dictionary()
            CalleeSaveFSlots = System.Collections.Generic.Dictionary()
            RematFrameAddrs = System.Collections.Generic.Dictionary()
            EpilogueBlock = None
            TailCallTrampolines = ResizeArray()
            TailJumpTrampolines = ResizeArray()
            GcStackMapCount = 0
            GcStackMapRootSlots = 0
            GcStackMapBitmapWords = 0
            LocalRaReleases = 0
            LocalRaRegReuses = 0
            LocalRaStackReuses = 0
        }
        computeVRegsLiveAcrossCalls builtins ctx func.Body
        planHomes true ctx func.Params func.Body
        let tCtx = markFunc ()
        // Step 1: allocate params and build loadParams S tree
        let loadParams =
            match funcDirectSigOpt with
            | Some sig_ ->
                directRegParamLoad ctx sig_ func.Params
            | None ->
                if usesDirectCallAbi jsCallConvention func then
                    func.Params |> List.mapi (fun i p ->
                        let offset = 16 + i * 8
                        let loc = allocate ctx p
                        match loc with
                        | InReg reg ->
                            Frame.loadSlot reg offset
                        | InFReg dstF ->
                            Instr(Masm.fLoad Machine.Double dstF (Mem.at framePtr offset))
                        | Stack stackOffset ->
                            seqList [
                                Frame.loadSlot Reg.R0 offset
                                storeTo ctx (Stack stackOffset)
                            ]
                        | RematConst _ | RematFrameAddr _ -> Nil
                    ) |> seqList
                else
                    genJsCallParamLoad ctx func
        let tParams = markFunc ()
        // Step 2: compile body to a temporary block (with shared epilogue)
        let bodyStartBlock = jitNewBlock cfg
        let epilogueBlock = jitNewBlock cfg
        ctx.EpilogueBlock <- Some epilogueBlock
        let swFunc = System.Diagnostics.Stopwatch.StartNew()
        let icBefore = CodegenThread.IcGetCounter
        let blocksBefore = cfg.Blocks.Count
        let flatBefore = CodegenThread.DiagFlattenSCalls
        let flatFallBefore = CodegenThread.DiagFlattenSFallback
        let hlBefore = CodegenThread.DiagLetHeapLoad
        let hsBefore = CodegenThread.DiagHeapStore
        let apBefore = CodegenThread.DiagLetAllocPtr
        let ciBefore = CodegenThread.DiagCallIndirect
        let jcBefore = CodegenThread.DiagJsCallIndirect
        try jitCompile ctx builtins cfg bodyStartBlock func.Body |> ignore
        with ex -> failwithf "Error compiling function '%s' with %d params: %s" func.Name func.Params.Length ex.Message
        verifyFunctionKinds func.Name func.Params func.Body
        if kindVerifyEnabled.Value then checkReferenceUses func.Name func.Params ctx functionsByName func.Body
        CodegenThread.CurrentCompileFuncName <- ""
        let tFunc = swFunc.ElapsedMilliseconds
        let icCount = CodegenThread.IcGetCounter - icBefore
        let blocksCreated = cfg.Blocks.Count - blocksBefore
        if tFunc > 500L then
            System.Console.Error.WriteLine("[jit-codegen-func] '" + func.Name + "' compiled in "
                + string tFunc + "ms (frame=" + string (computeFrameSize ctx initialStackOffset) + " blocks="
                + string blocksCreated + ")")
            System.Console.Error.WriteLine("  icgets=" + string icCount + " heapload="
                + string (CodegenThread.DiagLetHeapLoad-hlBefore) + " heapstore="
                + string (CodegenThread.DiagHeapStore-hsBefore) + " allocptr="
                + string (CodegenThread.DiagLetAllocPtr-apBefore) + " callind="
                + string (CodegenThread.DiagCallIndirect-ciBefore) + " jscallind="
                + string (CodegenThread.DiagJsCallIndirect-jcBefore))
            System.Console.Error.WriteLine("  flattenS calls="
                + string (CodegenThread.DiagFlattenSCalls-flatBefore) + " fallbacks="
                + string (CodegenThread.DiagFlattenSFallback-flatFallBefore))
        // Step 3: allocate callee-saved GPR & FP register slots, then compute frame size
        for reg in ctx.CalleeSavedRegs do
            if ctx.UsedCalleeSaved.Contains reg then
                let slot = ctx.StackOffset
                ctx.StackOffset <- slot - 8
                ctx.CalleeSaveSlots.[reg] <- slot
        for freg in ctx.CalleeSavedFRegs do
            if ctx.UsedCalleeSavedFRegs.Contains freg then
                let slot = ctx.StackOffset
                ctx.StackOffset <- slot - 8
                ctx.CalleeSaveFSlots.[freg] <- slot
        let frameSize = computeFrameSize ctx initialStackOffset
        match CodegenThread.AotState with
        | Some aot -> aot.FuncFrameSizes.[func.Name] <- frameSize
        | None -> ()
        reportSpillColors codegenPhaseTrace func.Name ctx frameSize
        reportNativeFrame frameObserver frameSize false
        match vregMapFuncSetting () with
        | null | "" -> ()
        | target when target = func.Name ->
            let entries =
                ctx.VRegLoc
                |> Seq.map (fun kv -> kv.Key, kv.Value)
                |> Seq.sortBy fst
                |> Seq.toList
            eprintfn "[vreg-map] func=%s frame=%d" func.Name frameSize
            for (vr, loc) in entries do
                eprintfn "  %O -> %A" vr loc
        | _ -> ()
        let saveCalleeRegs =
            [ for KeyValue(reg, slot) in ctx.CalleeSaveSlots do
                yield storeRegToStackSlot slot reg
              for KeyValue(freg, slot) in ctx.CalleeSaveFSlots do
                yield Instr(Masm.fStore Machine.Double (Mem.at framePtr slot) freg) ] |> seqList
        let restoreCalleeRegs =
            [ for KeyValue(reg, slot) in ctx.CalleeSaveSlots do
                yield loadStackSlotToReg slot reg
              for KeyValue(freg, slot) in ctx.CalleeSaveFSlots do
                yield Instr(Masm.fLoad Machine.Double freg (Mem.at framePtr slot)) ] |> seqList
        // Step 4: build prologue S tree
        let prologue = seqList [
            (Frame.enter ())
            genStackAlloc func.Name frameSize
            genFrameInit ctx initialStackOffset frameSize
            initForceStackRootSlots ctx
            saveCalleeRegs
            saveEntryExnChain ctx
        ]
        // Post-RA & ABI callee-saved verifier (GPR + FP!)
        if postRaVerifyEnabled then
            let homes = System.Collections.Generic.Dictionary<VReg, PostRaVerify.AllocatedHome>(ctx.VRegLoc.Count)
            for KeyValue(vr, loc) in ctx.VRegLoc do
                match loc with
                | InReg reg -> homes.[vr] <- PostRaVerify.RegHome reg
                | InFReg freg -> homes.[vr] <- PostRaVerify.FRegHome freg
                | Stack off -> homes.[vr] <- PostRaVerify.StackHome off
                | RematConst _ | RematFrameAddr _ -> homes.[vr] <- PostRaVerify.RematHome
            let raErrs =
                PostRaVerify.verifyRegAllocWithFP
                    func.Name
                    ctx.IsMainEntry
                    homes
                    [||]
                    ctx.VRegsLiveAcrossCalls
                    ctx.AllocatedCallerSaved
                    ctx.UsedCalleeSaved
                    ctx.CalleeSaveSlots
                    ctx.AllocatedCallerSavedFRegs
                    ctx.UsedCalleeSavedFRegs
                    ctx.CalleeSaveFSlots
                    ctx.ExnChainSlot
                    ctx.CalleeSavedRegSet
                    (Set.ofList ctx.CallerSavedRegs)
                    ctx.CalleeSavedFRegSet
                    ctx.CallerSavedFRegSet
            let epiErrs =
                if Js.Asm.Target.current = Js.Asm.Target.Arch.X64 then
                    let epilogueTree = seqList [ restoreEntryExnChain ctx; restoreCalleeRegs; Frame.leave () ]
                    PostRaVerify.verifyPrologueEpilogueCalleeSavesWithFP func.Name ctx.CalleeSaveSlots ctx.CalleeSaveFSlots prologue epilogueTree
                else []
            let allErrs = raErrs @ epiErrs
            if not allErrs.IsEmpty then
                failwith (PostRaVerify.formatFailure ("postRA:" + func.Name) allErrs)
        // Populate shared epilogue block
        jitFlattenS cfg epilogueBlock (restoreEntryExnChain ctx) |> ignore
        jitFlattenS cfg epilogueBlock restoreCalleeRegs |> ignore
        jitFlattenS cfg epilogueBlock (Frame.leave ()) |> ignore
        jitTerm cfg epilogueBlock CRet
        // Populate sibling tail-call trampolines (restore callee-saved regs + leave frame + direct JMP callee)
        for (trampBlock, calleeBlock) in ctx.TailCallTrampolines do
            jitFlattenS cfg trampBlock (restoreEntryExnChain ctx) |> ignore
            jitFlattenS cfg trampBlock restoreCalleeRegs |> ignore
            jitFlattenS cfg trampBlock (Frame.leave ()) |> ignore
            jitTerm cfg trampBlock (CJmp calleeBlock)
        // Populate indirect sibling tail-jump trampolines (target addr arrives in Reg.R0)
        for trampBlock in ctx.TailJumpTrampolines do
            jitFlattenS cfg trampBlock (restoreEntryExnChain ctx) |> ignore
            jitFlattenS cfg trampBlock restoreCalleeRegs |> ignore
            jitFlattenS cfg trampBlock (Frame.leave ()) |> ignore
            jitEmit cfg trampBlock (CRaw (Mc.jumpReg Reg.R0))
            jitTerm cfg trampBlock CRet
        // Step 5: emit prologue + loadParams to entry block, connect to body
        let funcEntryBlock = cfg.Labels.[func.Name]
        let afterPrologue = jitFlattenS cfg funcEntryBlock prologue
        let afterParams = jitLowerS cfg afterPrologue loadParams
        if cfg.Blocks.[afterParams].Term.IsNone then
            jitTerm cfg afterParams (CJmp bodyStartBlock)
        if codegenPhaseTrace && markFunc () >= codegenPhaseTraceThresholdMs then
            // Keep the attribution itself out of the phase times below.
            swFuncTotal.Stop()
            reportCodeCounts cfg traceRoots func.Name ctx funcEntryBlock
                (CodegenThread.DiagLetHeapLoad - hlBefore + CodegenThread.DiagHeapStore - hsBefore)
            swFuncTotal.Start()
        // Discard the per-instruction byte arrays as each function finishes,
        // rather than retaining them for the entire program until emission.
        // Entry blocks were preallocated; the other blocks belong to this
        // function (including any helper first created while compiling it).
        if cfg.Blocks.[funcEntryBlock].Insns.Count > 1 then
            compactBlockInstructions cfg.Blocks.[funcEntryBlock]
        for blockIdx = bodyStartBlock to cfg.Blocks.Count - 1 do
            if cfg.Blocks.[blockIdx].Insns.Count > 1 then
                compactBlockInstructions cfg.Blocks.[blockIdx]
        let tTotalFunc = markFunc ()
        if codegenPhaseTrace && tTotalFunc >= codegenPhaseTraceThresholdMs then
            eprintfn "%s" (
                $"[jit-codegen-phase] '{func.Name}' total={tTotalFunc}ms exn={tExn}ms liveIns={tLabelLiveIns - tExn}ms "
                + $"bindCounts={tBindCounts - tLabelLiveIns}ms allocRoots={tAllocRoots - tBindCounts}ms "
                + $"callRoots={tCallRoots - tAllocRoots}ms ctx={tCtx - tCallRoots}ms params={tParams - tCtx}ms body={tFunc}ms "
                + $"prologue={tTotalFunc - tParams - tFunc}ms blocks={blocksCreated} frame={frameSize}")

    let tFuncs = swFuncs.ElapsedMilliseconds
    if tFuncs > 100L then
        System.Console.Error.WriteLine("[jit-codegen] " + string totalFuncs + " functions compiled in "
            + string tFuncs + "ms")

    let finish () =
        let placementRoots =
            cfg.RootLabels
            |> Seq.map (fun name -> cfg.Labels.[name])
            |> Set.ofSeq
        { Blocks = cfg.Blocks.ToArray()
          Entry = entryBlock
          LabelMap = cfg.Labels
          PlacementRoots = placementRoots }
    if not compileMain then finish () else

    // Compile main
    let mainInitialStackOffset = Frame.firstSpillSlot ()
    let mainExnChainSlot = exnChainSlotFor mainInitialStackOffset prog.Main
    let mainLabelLiveIns = labelLiveInsForEdges true prog.Main
    let mainLabelLiveInsFreeVRegs = functionFreeVRegs mainLabelLiveIns prog.Main
    let struct (bindCounts, nonRefs) = bindingFacts mainLabelLiveIns.Registers [] prog.Main
    let zeroDeadRefSlots = (GcPolicy.current ()).ZeroDeadRefSlots
    let mainHasPSwitch = exprHasProcessSwitch prog.Main
    let (mainCallerRegs, mainCalleeRegs, mainAllRegs, mainCallerSet, mainCalleeSet, mainCallerMask,
         mainCallerFRegs, mainCalleeFRegs, mainAllFRegs, mainCallerFSet, mainCalleeFSet) =
        computeRegPools true mainExnChainSlot false false false mainHasPSwitch
    let mainDoubleFloats =
        if mainAllFRegs.IsEmpty then System.Collections.Generic.HashSet()
        else collectDoubleFloatVRegs [] prog.Main
    let mainCtx = {
        FreeRegs = mainAllRegs
        FreeFRegs = mainAllFRegs
        FreeStackSlots = []
        FreeRootStackSlots = []
        SpillColors = None
        CallerSavedRegs = mainCallerRegs
        CalleeSavedRegs = mainCalleeRegs
        AllocatableRegs = mainAllRegs
        CallerSavedRegSet = mainCallerSet
        CalleeSavedRegSet = mainCalleeSet
        CallerSavedRegMask = mainCallerMask
        CallerSavedFRegs = mainCallerFRegs
        CalleeSavedFRegs = mainCalleeFRegs
        AllocatableFRegs = mainAllFRegs
        CallerSavedFRegSet = mainCallerFSet
        CalleeSavedFRegSet = mainCalleeFSet
        DoubleFloatVRegs = mainDoubleFloats
        IsHeapFree = false
        ReturnsFloat = false
        LocalRaEnabled = localRaEnabled()
        ZeroDeadRefSlots = zeroDeadRefSlots
        DirectCompareBranchEnabled = directCompareBranchEnabled()
        DirectCompareBranchW32Enabled = directCompareBranchW32Enabled()
        DirectPrimBranchEnabled = directPrimBranch
        AsciiPredicateBranchEnabled = asciiPredicateBranchEnabled()
        LiveCallerSavesEnabled = liveCallerSavesEnabled()
        CallRootFramesEnabled = callRootFramesEnabled()
        InlineUnreferencedMultiLabelEntryEnabled = inlineUnreferencedMultiLabelEntryEnabled()
        VRegLoc = System.Collections.Generic.Dictionary()
        LocUsers = System.Collections.Generic.Dictionary()
        VRegBindCounts = bindCounts
        NonReferenceWords = nonRefs
        KnownAllocPtrs = System.Collections.Generic.HashSet()
        KnownFreshHeapRefs = System.Collections.Generic.HashSet()
        KnownYoungHeapRefs = System.Collections.Generic.HashSet()
        GcHomes = System.Collections.Generic.Dictionary()
        ReleaseProtected = System.Collections.Generic.HashSet()
        LabelLiveIns = mainLabelLiveIns.LiveIns
        LiveRegisters = mainLabelLiveIns.Registers
        FreeVRegsCache = mainLabelLiveInsFreeVRegs
        LabelRefCounts = computeLabelRefCounts prog.Main
        FunctionMaySafepoints = functionMaySafepoints
        DirectRegCallSigs = directRegCallSigs
        AllocSafepointRoots = computeAllocSafepointRootsWithLabelLiveIns mainLabelLiveIns (freeOfCache mainLabelLiveIns mainLabelLiveInsFreeVRegs) prog.Main
        NextAllocSafepoint = 0
        JsCallSafepointRoots = computeCallSafepointRootsWithLabelLiveIns builtins mainLabelLiveIns (freeOfCache mainLabelLiveIns mainLabelLiveInsFreeVRegs) prog.Main
        NextJsCallSafepoint = 0
        StackOffset = stackOffsetAfterReservedSlots mainInitialStackOffset mainExnChainSlot
        InitialStackOffset = mainInitialStackOffset
        ExnChainSlot = mainExnChainSlot
        IsMainEntry = true
        ArgsAreaRoot = false
        AllocatedCallerSaved = System.Collections.Generic.HashSet()
        UsedCalleeSaved = System.Collections.Generic.HashSet()
        AllocatedCallerSavedFRegs = System.Collections.Generic.HashSet()
        UsedCalleeSavedFRegs = System.Collections.Generic.HashSet()
        VRegsLiveAcrossCalls = System.Collections.Generic.HashSet()
        CallCrossings = System.Collections.Generic.Dictionary()
        ForceStackVRegs = System.Collections.Generic.HashSet()
        CalleeSaveSlots = System.Collections.Generic.Dictionary()
        CalleeSaveFSlots = System.Collections.Generic.Dictionary()
        RematFrameAddrs = System.Collections.Generic.Dictionary()
        EpilogueBlock = None
        TailCallTrampolines = ResizeArray()
        TailJumpTrampolines = ResizeArray()
        GcStackMapCount = 0
        GcStackMapRootSlots = 0
        GcStackMapBitmapWords = 0
        LocalRaReleases = 0
        LocalRaRegReuses = 0
        LocalRaStackReuses = 0
    }
    computeVRegsLiveAcrossCalls builtins mainCtx prog.Main
    planSpills mainCtx [] prog.Main
    let argReg = entryContextReg
    let mainBodyStartBlock = jitNewBlock cfg
    let swMain = System.Diagnostics.Stopwatch.StartNew()
    let mainHeapBefore = CodegenThread.DiagLetHeapLoad + CodegenThread.DiagHeapStore
    CodegenThread.CurrentRootTraceFilter <- rootTraceFuncSetting () |> Option.ofObj
    CodegenThread.CurrentCompileFuncName <- "<main>"
    jitCompile mainCtx builtins cfg mainBodyStartBlock prog.Main |> ignore
    verifyFunctionKinds "<main>" [] prog.Main
    if kindVerifyEnabled.Value then checkReferenceUses "<main>" [] mainCtx functionsByName prog.Main
    CodegenThread.CurrentCompileFuncName <- ""
    let tMainCompile = swMain.ElapsedMilliseconds
    let mainFrameSize = computeFrameSize mainCtx mainInitialStackOffset + mainSaveAlignPad ()
    match CodegenThread.AotState with
    | Some aot -> aot.FuncFrameSizes.["<main>"] <- mainFrameSize
    | None -> ()
    reportSpillColors codegenPhaseTrace "<main>" mainCtx mainFrameSize
    reportNativeFrame frameObserver mainFrameSize true
    match vregMapFuncSetting () with
    | "<main>" ->
        let entries =
            mainCtx.VRegLoc
            |> Seq.map (fun kv -> kv.Key, kv.Value)
            |> Seq.sortBy fst
            |> Seq.toList
        eprintfn "[vreg-map] func=<main> frame=%d" mainFrameSize
        for (vr, loc) in entries do
            eprintfn "  %O -> %A" vr loc
    | _ -> ()
    if tMainCompile > 100L then
        System.Console.Error.WriteLine("[jit-codegen] main body compiled in " + string tMainCompile + "ms")
    let mainPrologue = seqList [
        (Frame.enter ())
        (Frame.saveManagedPreserved ())
        genStackAlloc "<main>" mainFrameSize
        Context.loadPinnedRegsFrom argReg
        (conditionalSetEntryRBP ())
        genFrameInit mainCtx mainInitialStackOffset mainFrameSize
        initForceStackRootSlots mainCtx
        saveEntryExnChain mainCtx
    ]
    let mainEntryBlock = cfg.Labels.["<main>"]
    let afterMainPrologue = jitFlattenS cfg mainEntryBlock mainPrologue
    if cfg.Blocks.[afterMainPrologue].Term.IsNone then
        jitTerm cfg afterMainPrologue (CJmp mainBodyStartBlock)
    if codegenPhaseTrace && tMainCompile >= codegenPhaseTraceThresholdMs then
        reportCodeCounts cfg traceRoots "<main>" mainCtx mainEntryBlock
            (CodegenThread.DiagLetHeapLoad + CodegenThread.DiagHeapStore - mainHeapBefore)
    if cfg.Blocks.[mainEntryBlock].Insns.Count > 1 then
        compactBlockInstructions cfg.Blocks.[mainEntryBlock]
    for blockIdx = mainBodyStartBlock to cfg.Blocks.Count - 1 do
        if cfg.Blocks.[blockIdx].Insns.Count > 1 then
            compactBlockInstructions cfg.Blocks.[blockIdx]

    finish ()

/// Emit only native functions, with the selected definition first.
let compileFunctionsToBytesWithSites backend builtins prog entry =
    compileProgramToCfg builtins prog true ValueNone (Some entry) false
    |> Js.Asm.StructuredAsm.emitWithSites backend

/// Emit only native functions with an explicit calling convention, with the selected definition first.
let compileFunctionsToBytesWithSitesWithConv backend builtins prog jsCallConvention entry =
    compileProgramToCfg builtins prog jsCallConvention ValueNone (Some entry) false
    |> Js.Asm.StructuredAsm.emitWithSites backend

/// Observe each fixed native frame before emitting its prologue. A caller can
/// reject a frame here without allocating executable memory or emitting bytes.
/// Returns the code, its external sites (write it with
/// `JitCompiler.WriteCodeWithSites`; every target) and the label offsets.
let compileProgramToBytesWithSitesAndFrameSizesForEntry
    (backend: IBackend)
    (builtins: BuiltinRegistry)
    (prog: Program)
    (jsCallConvention: bool)
    frameObserver
    (functionEntry: string option)
    : byte[] * Js.Asm.Masm.ExternalSite list * Map<string, int> =
    let swTotal = System.Diagnostics.Stopwatch.StartNew()
    let cfunc = compileProgramToCfg builtins prog jsCallConvention frameObserver functionEntry true
    let tBuild = swTotal.ElapsedMilliseconds
    let (code, sites, labelOffsets) = Js.Asm.StructuredAsm.emitWithSites backend cfunc
    let tTotal = swTotal.ElapsedMilliseconds
    if tTotal > 200L then
        System.Console.Error.WriteLine("[jit-codegen] total=" + string tTotal + "ms (compile="
            + string tBuild + "ms emit=" + string (tTotal-tBuild) + "ms) blocks="
            + string cfunc.Blocks.Length + " codeSize=" + string code.Length)
    (code, sites, labelOffsets)

let compileProgramToBytesWithSitesAndFrameSizes (backend: IBackend) (builtins: BuiltinRegistry) (prog: Program) (jsCallConvention: bool) frameObserver : byte[] * Js.Asm.Masm.ExternalSite list * Map<string, int> =
    compileProgramToBytesWithSitesAndFrameSizesForEntry backend builtins prog jsCallConvention frameObserver None

let compileProgramToBytesWithSites (backend: IBackend) (builtins: BuiltinRegistry) (prog: Program) (jsCallConvention: bool) : byte[] * Js.Asm.Masm.ExternalSite list * Map<string, int> =
    compileProgramToBytesWithSitesAndFrameSizes backend builtins prog jsCallConvention ValueNone

/// Compile a LowIR program to bytes, external sites, label offsets, and relative
/// safepoint stack-map records sorted ascending by `CodeOffset`.
let compileProgramToBytesWithStackMaps
    (backend: IBackend)
    (builtins: BuiltinRegistry)
    (prog: Program)
    (jsCallConvention: bool)
    : byte[] * Js.Asm.Masm.ExternalSite list * Map<string, int> * JitSafepointRecord[] =
    let state : JitSafepointState =
        { NextSafepointId = 0
          Safepoints = System.Collections.Generic.List<AotSafepointEntry>() }
    let saved = CodegenThread.JitSafepoints
    CodegenThread.JitSafepoints <- Some state
    try
        let cfunc = compileProgramToCfg builtins prog jsCallConvention ValueNone None true
        let (code, sites, labelOffsets, safepointPcOffsets) =
            Js.Asm.StructuredAsm.emitWithSitesAndSafepoints backend cfunc
        let records = ResizeArray<JitSafepointRecord>(state.Safepoints.Count)
        for sp in state.Safepoints do
            match Map.tryFind sp.Id safepointPcOffsets with
            | Some pcOff ->
                records.Add(
                    { CodeOffset = pcOff
                      BaseOffset = sp.Map.BaseOffset
                      SlotCount = sp.Map.SlotCount
                      BitmapWords = sp.Map.BitmapWords
                      ArgsArea = sp.Map.ArgsArea })
            | None -> ()
        let arr = records.ToArray()
        Array.sortInPlaceBy (fun (r: JitSafepointRecord) -> r.CodeOffset) arr
        (code, sites, labelOffsets, arr)
    finally
        CodegenThread.JitSafepoints <- saved

let private collectDirectRefs (expr: Expr) : string list =
    let refs = ResizeArray<string>()
    let seen = System.Collections.Generic.HashSet<string>(System.StringComparer.Ordinal)
    let work = System.Collections.Generic.Stack<Expr>()
    work.Push expr
    let addRef name =
        if seen.Add name then refs.Add name
    while work.Count > 0 do
        let node = work.Pop()
        match node with
        | Call(_, target, _, _)
        | TailCall(target, _)
        | JsCall(_, target, _, _, _)
        | LetFuncAddr(_, target, _) ->
            addRef target
        | _ -> ()
        iterExprSteps work.Push node
    List.ofSeq refs

/// Remove functions not transitively reachable from `<main>` or `exportedSymbols`.
let pruneUnreachableFunctions (prog: Program) (exportedSymbols: Set<string>) : Program =
    let funcMap = System.Collections.Generic.Dictionary<string, FunDef>(System.StringComparer.Ordinal)
    for f in prog.Functions do
        funcMap.[f.Name] <- f
    let reachable = System.Collections.Generic.HashSet<string>(System.StringComparer.Ordinal)
    let queue = System.Collections.Generic.Queue<string>()
    for r in collectDirectRefs prog.Main do
        if reachable.Add r then queue.Enqueue r
    for sym in exportedSymbols do
        if reachable.Add sym then queue.Enqueue sym
    while queue.Count > 0 do
        let fn = queue.Dequeue()
        match funcMap.TryGetValue fn with
        | true, f ->
            for dep in collectDirectRefs f.Body do
                if reachable.Add dep then queue.Enqueue dep
        | false, _ -> ()
    { prog with Functions = prog.Functions |> List.filter (fun f -> reachable.Contains f.Name) }

/// Compile a LowIR program to a relocatable AOT module (`Text`, `Symbols`,
/// symbolic `Relocations`, and static sorted `GcTable`) under `options`.
let compileProgramToAotModule
    (builtins: BuiltinRegistry)
    (prog: Program)
    (jsCallConvention: bool)
    (options: AotCompileOptions)
    : Js.Asm.AotObject.AotModule =
    let target = { options.Target with Link = AotSymbolic }
    let sysVRoots =
        options.NoAllocSysVExports |> List.map (fun s -> s.InternalLabel) |> Set.ofList
    let prog =
        if options.DropUnreachableFunctions then
            pruneUnreachableFunctions prog (Set.union options.ExportedSymbols sysVRoots)
        else
            prog
    CompileTarget.withTarget target (fun () ->
        let backend = Js.Asm.Backend.current ()
        let aotState : AotEmitState =
            { Options = options
              NextSafepointId = 0
              Safepoints = System.Collections.Generic.List<AotSafepointEntry>()
              FuncFrameSizes = System.Collections.Generic.Dictionary<string, int>(System.StringComparer.Ordinal) }
        let saved = CodegenThread.AotState
        CodegenThread.AotState <- Some aotState
        try
            let cfunc : Js.Asm.StructuredAsm.CFunc = compileProgramToCfg builtins prog jsCallConvention ValueNone None true
            let code, _sites, relocs, labelOffsets, safepointPcOffsets =
                Js.Asm.StructuredAsm.emitWithRelocations backend cfunc

            let rootNames =
                seq {
                    yield "<main>"
                    for f in prog.Functions do
                        yield f.Name
                    for helperLabel in [
                        jitGcTrampolineHelperLabel
                        jitIndirectCallHelperLabel
                        jitHeapExhaustedHelperLabel
                        jitThrowWithUnwindHelperLabel
                        jitThrowWithUnwindRestoreHelperLabel ] do
                        if Map.containsKey helperLabel labelOffsets then
                            yield helperLabel
                }
                |> Seq.distinct
                |> Seq.choose (fun name ->
                    match Map.tryFind name labelOffsets with
                    | Some off when off >= 0 -> Some (name, off)
                    | _ -> None)
                |> Seq.sortBy snd
                |> Seq.toArray

            let spsByFunc = System.Collections.Generic.Dictionary<string, ResizeArray<Js.Asm.AotObject.SafepointRecord>>(System.StringComparer.Ordinal)
            for sp in aotState.Safepoints do
                match Map.tryFind sp.Id safepointPcOffsets with
                | Some pcOff ->
                    let frameSize = aotState.FuncFrameSizes.[sp.FuncName]
                    let list =
                        match spsByFunc.TryGetValue sp.FuncName with
                        | true, l -> l
                        | false, _ ->
                            let l = ResizeArray<Js.Asm.AotObject.SafepointRecord>()
                            spsByFunc.[sp.FuncName] <- l
                            l
                    list.Add(
                        { CodeOffset = pcOff
                          FrameSize = frameSize
                          BaseOffset = sp.Map.BaseOffset
                          SlotCount = sp.Map.SlotCount
                          BitmapWords = sp.Map.BitmapWords
                          ArgsArea = sp.Map.ArgsArea } : Js.Asm.AotObject.SafepointRecord)
                | None -> ()

            let sysVHelperSet = System.Collections.Generic.HashSet<string>(System.StringComparer.Ordinal)
            if not options.NoAllocSysVExports.IsEmpty then
                let funcMap = System.Collections.Generic.Dictionary<string, FunDef>(System.StringComparer.Ordinal)
                for f in prog.Functions do
                    funcMap.[f.Name] <- f
                let q = System.Collections.Generic.Queue<string>()
                for spec in options.NoAllocSysVExports do
                    if sysVHelperSet.Add spec.InternalLabel then q.Enqueue spec.InternalLabel
                while q.Count > 0 do
                    let cur = q.Dequeue()
                    match funcMap.TryGetValue cur with
                    | true, f ->
                        for dep in collectDirectRefs f.Body do
                            if sysVHelperSet.Add dep then q.Enqueue dep
                    | false, _ -> ()

            let symbols = ResizeArray<Js.Asm.AotObject.SymbolDef>(rootNames.Length + options.NoAllocSysVExports.Length)
            let gcEntries = ResizeArray<Js.Asm.AotObject.FuncGcTableEntry>(rootNames.Length)
            for i = 0 to rootNames.Length - 1 do
                let name, startOff = rootNames.[i]
                let endOff = if i + 1 < rootNames.Length then snd rootNames.[i + 1] else code.Length
                let size = endOff - startOff
                symbols.Add
                    { Name = name
                      Section = ".text"
                      Offset = startOff
                      Size = size
                      IsExported = (name = "<main>" || options.ExportedSymbols.Contains name)
                      IsNoAllocSysV = false
                      IsNoAllocSysVHelper = sysVHelperSet.Contains name
                      Align = 0 }
                let frameSize =
                    match aotState.FuncFrameSizes.TryGetValue name with
                    | true, fs -> fs
                    | false, _ -> 0
                let sps =
                    match spsByFunc.TryGetValue name with
                    | true, l ->
                        let points = l.ToArray()
                        Array.sortInPlaceBy (fun (s: Js.Asm.AotObject.SafepointRecord) -> s.CodeOffset) points
                        points
                    | false, _ -> [||]
                gcEntries.Add(
                    { Name = name
                      CodeOffset = startOff
                      CodeSize = size
                      FrameSize = frameSize
                      Safepoints = sps })

            // Unreachable CFG blocks have no emitted mark. Every emitted mark
            // must be accounted for exactly once, by its original frame.
            let gcTable = gcEntries.ToArray()
            if Array.sumBy (fun (f: Js.Asm.AotObject.FuncGcTableEntry) -> f.Safepoints.Length) gcTable <> safepointPcOffsets.Count then
                failwith "LowCodeGen: unowned emitted safepoint"
            Js.Asm.AotObject.validateGcTable code.Length gcTable

            let textBuf = ResizeArray<byte>(code)
            let relocList = ResizeArray<Js.Asm.AotObject.SymbolReloc>(relocs)
            if not options.NoAllocSysVExports.IsEmpty then
                if target.Arch <> Js.Asm.Target.X64 && target.Arch <> Js.Asm.Target.Arm64 then
                    failwithf "LowCodeGen: [<NoAllocSysV>] stubs are not supported on %A" target.Arch
                let definedLabels = rootNames |> Array.map fst |> Set.ofArray
                let seenExportNames = System.Collections.Generic.HashSet<string>(System.StringComparer.Ordinal)
                for s in symbols do seenExportNames.Add s.Name |> ignore
                for spec in options.NoAllocSysVExports do
                    if not (definedLabels.Contains spec.InternalLabel) then
                        failwithf "LowCodeGen: [<NoAllocSysV>] export '%s' references missing label '%s'" spec.ExportName spec.InternalLabel
                    if not (seenExportNames.Add spec.ExportName) then
                        failwithf "LowCodeGen: [<NoAllocSysV>] export name '%s' collides with an existing symbol" spec.ExportName
                    let nArgs = spec.ParamKinds.Length
                    if nArgs > 6 then
                        failwithf "LowCodeGen: [<NoAllocSysV>] export '%s' has %d parameters (max 6)" spec.ExportName nArgs
                    let mutable gpIdx = 0
                    let mutable fpIdx = 0
                    let argRegs =
                        spec.ParamKinds
                        |> List.map (function
                            | Js.Asm.AotObject.SysVFloat64 ->
                                let r = fpIdx
                                fpIdx <- fpIdx + 1
                                Choice2Of2 r
                            | Js.Asm.AotObject.SysVInt64 ->
                                let r = gpIdx
                                gpIdx <- gpIdx + 1
                                Choice1Of2 r
                            | Js.Asm.AotObject.SysVVoid ->
                                failwithf "LowCodeGen: [<NoAllocSysV>] export '%s' has void parameter" spec.ExportName)
                        |> List.toArray
                    let paddedBytes = ((nArgs + 1) / 2) * 16
                    let stubOff =
                        if target.Arch = Js.Asm.Target.Arm64 then
                            let emitW (w: uint32) = textBuf.AddRange(Js.Asm.Arm64Asm.word w)
                            while textBuf.Count % 16 <> 0 do emitW (Js.Asm.Arm64Asm.nop ())
                            let off = textBuf.Count
                            emitW (Js.Asm.Arm64Asm.stpX Js.Asm.Arm64Asm.PairMode.Pre Js.Asm.Arm64Asm.Regs.FP Js.Asm.Arm64Asm.Regs.LR Js.Asm.Arm64Asm.Regs.SP -16)
                            emitW (Js.Asm.Arm64Asm.movSp Js.Asm.Arm64Asm.Regs.FP Js.Asm.Arm64Asm.Regs.SP)
                            if paddedBytes > 0 then
                                emitW (Js.Asm.Arm64Asm.subImm true Js.Asm.Arm64Asm.Regs.SP Js.Asm.Arm64Asm.Regs.SP paddedBytes)
                            for i = 0 to nArgs - 1 do
                                match argRegs.[i] with
                                | Choice2Of2 fpReg -> emitW (Js.Asm.Arm64Asm.strFpUImm 8 fpReg Js.Asm.Arm64Asm.Regs.SP (8 * i))
                                | Choice1Of2 gpReg -> emitW (Js.Asm.Arm64Asm.strX gpReg Js.Asm.Arm64Asm.Regs.SP (8 * i))
                            let callOff = textBuf.Count
                            emitW (Js.Asm.Arm64Asm.bl 0)
                            relocList.Add
                                { Offset = callOff
                                  Site = { Kind = Js.Asm.BackendInterface.LongBranch; Pos = callOff }
                                  Kind = Js.Asm.AotObject.CallRel
                                  Symbol = spec.InternalLabel
                                  Addend = 0L }
                            if paddedBytes > 0 then
                                emitW (Js.Asm.Arm64Asm.addImm true Js.Asm.Arm64Asm.Regs.SP Js.Asm.Arm64Asm.Regs.SP paddedBytes)
                            match spec.RetKind with
                            | Js.Asm.AotObject.SysVFloat64 -> emitW (Js.Asm.Arm64Asm.fmovToFp true 0 8) // d0 <- x8 (R0)
                            | Js.Asm.AotObject.SysVInt64 -> emitW (Js.Asm.Arm64Asm.movReg true 0 8)    // x0 <- x8 (R0)
                            | Js.Asm.AotObject.SysVVoid -> ()
                            emitW (Js.Asm.Arm64Asm.ldpX Js.Asm.Arm64Asm.PairMode.Post Js.Asm.Arm64Asm.Regs.FP Js.Asm.Arm64Asm.Regs.LR Js.Asm.Arm64Asm.Regs.SP 16)
                            emitW (Js.Asm.Arm64Asm.ret ())
                            off
                        else
                            // Align entry stub to 16 bytes with INT3 padding.
                            while textBuf.Count % 16 <> 0 do textBuf.Add 0xCCuy
                            let off = textBuf.Count
                            // Maintain 16-byte stack alignment before pushing args; internal callees
                            // save/restore every register in their UsedCalleeSaved set (R3/R13/R15).
                            // On entry rsp % 16 == 8; after push r13, rsp % 16 == 0.
                            textBuf.Add 0x41uy; textBuf.Add 0x55uy // push r13
                            if nArgs % 2 = 1 then
                                textBuf.Add 0x48uy; textBuf.Add 0x83uy; textBuf.Add 0xECuy; textBuf.Add 0x08uy // sub rsp, 8
                            // Push arguments in reverse order so arg 0 sits at [rbp+16] inside the callee.
                            for i = nArgs - 1 downto 0 do
                                match argRegs.[i] with
                                | Choice2Of2 fpReg ->
                                    // movq rax, xmm<fpReg> ; push rax
                                    textBuf.Add 0x66uy; textBuf.Add 0x48uy; textBuf.Add 0x0Fuy; textBuf.Add 0x7Euy
                                    textBuf.Add (byte (0xC0 + 8 * fpReg))
                                    textBuf.Add 0x50uy
                                | Choice1Of2 gpReg ->
                                    match gpReg with
                                    | 0 -> textBuf.Add 0x57uy // push rdi
                                    | 1 -> textBuf.Add 0x56uy // push rsi
                                    | 2 -> textBuf.Add 0x52uy // push rdx
                                    | 3 -> textBuf.Add 0x51uy // push rcx
                                    | 4 -> textBuf.Add 0x41uy; textBuf.Add 0x50uy // push r8
                                    | 5 -> textBuf.Add 0x41uy; textBuf.Add 0x51uy // push r9
                                    | _ -> failwithf "LowCodeGen: unexpected GP arg index %d" gpReg
                            let callOff = textBuf.Count
                            textBuf.Add 0xE8uy; textBuf.Add 0uy; textBuf.Add 0uy; textBuf.Add 0uy; textBuf.Add 0uy // call rel32
                            relocList.Add
                                { Offset = callOff
                                  Site = { Kind = Js.Asm.BackendInterface.LongBranch; Pos = callOff + 1 }
                                  Kind = Js.Asm.AotObject.CallRel
                                  Symbol = spec.InternalLabel
                                  Addend = 0L }
                            if paddedBytes > 0 then
                                textBuf.Add 0x48uy; textBuf.Add 0x83uy; textBuf.Add 0xC4uy; textBuf.Add (byte paddedBytes) // add rsp, paddedBytes
                            textBuf.Add 0x41uy; textBuf.Add 0x5Duy // pop r13
                            match spec.RetKind with
                            | Js.Asm.AotObject.SysVFloat64 ->
                                textBuf.Add 0x66uy; textBuf.Add 0x48uy; textBuf.Add 0x0Fuy; textBuf.Add 0x6Euy; textBuf.Add 0xC0uy // movq xmm0, rax
                            | _ -> ()
                            textBuf.Add 0xC3uy // ret
                            off
                    let stubLen = textBuf.Count - stubOff
                    symbols.Add
                        { Name = spec.ExportName
                          Section = ".text"
                          Offset = stubOff
                          Size = stubLen
                          IsExported = true
                          IsNoAllocSysV = true
                          IsNoAllocSysVHelper = false
                          Align = 16 }

            { Arch = target.Arch
              Text = textBuf.ToArray()
              Rodata = [||]
              Data = [||]
              Symbols = symbols.ToArray()
              Relocations = relocList.ToArray()
              DataRelocations = [||]
              GcTable = gcTable
              IsPurePic = false
              PicRoOffset = 0
              PicGotOffset = 0
              GotEntries = [||] }
        finally
            CodegenThread.AotState <- saved)
