/// Code generator for Low IR
module Js.IR.LowCodeGen

open Js.IR.Types
open Js.IR.LowIR
open Js.IR.JitConvention
open Js.Asm.Encoding
open Js.Asm.StructuredAsm
open Js.Asm.BackendInterface
open Js.Asm.X64Codec
open System.Runtime.InteropServices

// Re-export CallAddr from StructuredAsm for direct calls
// CallAddr is already available via open Js.Asm.StructuredAsm

// ============================================================================
// Libm function address resolution (for float intrinsics)
// ============================================================================

/// Lazily loaded libm handle
let private libmHandle = lazy (
    try NativeLibrary.Load("libm.so.6")
    with _ ->
    try NativeLibrary.Load("libm")
    with _ -> NativeLibrary.Load("libc.so.6")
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

/// Register allocation: VReg -> physical location
type Location =
    | InReg of Reg     // Physical register
    | Stack of int     // Stack offset from RBP

type private GcStackMap = {
    RootHomes: (Location * int) array
    BaseOffset: int
    SlotCount: int
    BitmapWords: uint64 array
    RootSlotCount: int
    /// The function reads its caller-pushed JS argument area (`LetJsArgsBase`), so
    /// every root frame it pushes is preceded by an argument-area frame.
    ArgsArea: bool
}

type private ExprReferenceComparer() =
    interface System.Collections.Generic.IEqualityComparer<Expr> with
        member _.Equals(left, right) =
            obj.ReferenceEquals(box left, box right)

        member _.GetHashCode(value) =
            System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(box value)

let private emptyFreeVRegsCache () =
    System.Collections.Generic.Dictionary<Expr, Set<VReg>>(ExprReferenceComparer())

/// Allocation context
type AllocCtx = {
    mutable FreeRegs: Reg list
    mutable FreeStackSlots: int list
    VRegLoc: System.Collections.Generic.Dictionary<VReg, Location>
    VRegBindCounts: System.Collections.Generic.Dictionary<VReg, int>
    RootKinds: System.Collections.Generic.Dictionary<VReg, bool>
    KnownAllocPtrs: System.Collections.Generic.HashSet<VReg>
    KnownFreshHeapRefs: System.Collections.Generic.HashSet<VReg>
    GcHomes: System.Collections.Generic.Dictionary<VReg, int>
    ReleaseProtected: System.Collections.Generic.HashSet<VReg>
    LabelLiveIns: Map<string, Set<VReg>>
    FreeVRegsCache: System.Collections.Generic.Dictionary<Expr, Set<VReg>>
    VRegRootFacts: Set<VReg>
    /// Vregs that hold a heap reference by how the function uses them
    /// (AddrAnalysis.KnownRefs): roots whatever defines them.
    KnownRefVRegs: System.Collections.Generic.HashSet<VReg>
    LabelRefCounts: Map<string, int>
    FunctionReturnRoots: Map<string, bool>
    FunctionParamRoots: Map<string, bool array>
    FunctionMaySafepoints: Map<string, bool>
    DirectRegCallAbiFunctions: Set<string>
    AllocSafepointRoots: VReg array array
    mutable NextAllocSafepoint: int
    JsCallSafepointRoots: VReg array array
    mutable NextJsCallSafepoint: int
    mutable StackOffset: int
    InitialStackOffset: int
    ExnChainSlot: int option
    /// True for main entry point (saves R12 to heapState on return)
    /// False for internal functions (R12 is preserved across calls)
    IsMainEntry: bool
    /// Track which caller-saved registers have been allocated (avoids O(n) scan of VRegLoc)
    AllocatedCallerSaved: System.Collections.Generic.HashSet<Reg>
    /// The function reads the caller-pushed JS argument area at run time
    /// (`LetJsArgsBase`: variadic runtime functions). Its declared parameters are
    /// copied into rooted vregs by the prologue like everyone's, but the rest of the
    /// area is re-read from the stack whenever the body asks, so the area itself has
    /// to be a GC root for as long as the function can reach a safepoint: every root
    /// frame this function pushes is preceded by an argument-area frame, which the
    /// collector updates in place. The invariant on both tiers: the caller pushes
    /// copies and keeps nothing alive for the callee; a callee roots whatever it
    /// reads after its first safepoint in its own frame.
    JsArgsAreaRoot: bool
    /// Vregs that are never used as a JS value (computeRawIntegerVRegs): never roots,
    /// whatever their definition looks like.
    RawIntegerVRegs: System.Collections.Generic.HashSet<VReg>
    mutable GcStackMapCount: int
    mutable GcStackMapRootSlots: int
    mutable GcStackMapBitmapWords: int
    mutable LocalRaReleases: int
    mutable LocalRaRegReuses: int
    mutable LocalRaStackReuses: int
}

// Entry context pointer register for generated entrypoints.
// This is part of the engine's internal calling contract and is OS-independent.
let private entryContextReg = entryContext
// through one internal register convention.

let private boxAliasHeader = int Js.IR.LowerToLowIR.BoxLayout.AliasHeader
let private boxValueOffset = Js.IR.LowerToLowIR.BoxLayout.ValueOffset
let private boxAliasTargetOffset = int Js.IR.LowerToLowIR.BoxLayout.AliasTargetOffset

let private isBoxValueAccess width offset =
    width = W32 && offset = boxValueOffset

/// Available registers for allocation
/// We reserve:
///   RAX - results and scratch in binary ops
///   RCX - scratch for binary ops (shifts use CL)
///   RDX - cqo/idiv clobber, comparison scratch
///   R12 - allocation pointer (callee-saved, pinned)
///   R14 - heap base + context base (callee-saved, pinned)
///   RBP - frame pointer
///   RSP - stack pointer
/// Allocatable (all caller-saved):
///   R8, R9, R10, R11 - original set
///   RSI, RDI - caller-saved in the engine's fixed internal calling contract
///   R13 - freed from context pointer duty (caller-saved in internal functions)
let allocatableRegs = [Reg.R8; Reg.R9; Reg.R10; Reg.R11; Reg.RSI; Reg.RDI; Reg.R13]

// IMPORTANT: keep one internal JIT calling convention across platforms.
// Do not introduce OS-specific ABI code generation paths.

let private localRaEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_CODEGEN_LOCAL_RA") with
    | "0" -> false
    | _ -> true

let mutable private diagLocalRaReleases = 0
let mutable private diagLocalRaRegReuses = 0
let mutable private diagLocalRaStackReuses = 0

let private insertFreeReg (ctx: AllocCtx) (reg: Reg) =
    let reusable =
        match reg with
        | Reg.R8 | Reg.R9
        | Reg.RSI | Reg.RDI | Reg.R13 -> false
        | _ -> true
    if reusable && List.contains reg allocatableRegs && not (List.contains reg ctx.FreeRegs) then
        ctx.FreeRegs <-
            reg :: ctx.FreeRegs
            |> List.sortBy (fun r ->
                allocatableRegs
                |> List.tryFindIndex ((=) r)
                |> Option.defaultValue System.Int32.MaxValue)

let private insertFreeStackSlot (ctx: AllocCtx) (offset: int) =
    if not (List.contains offset ctx.FreeStackSlots) then
        // Prefer near-RBP slots first; those usually encode with shorter disp8 forms.
        ctx.FreeStackSlots <- (offset :: ctx.FreeStackSlots) |> List.sortDescending

let private locStillReferenced (ctx: AllocCtx) (owner: VReg) (loc: Location) =
    ctx.VRegLoc
    |> Seq.exists (fun kv -> kv.Key <> owner && kv.Value = loc)

let private releaseVReg (ctx: AllocCtx) (vr: VReg) =
    if localRaEnabled() && not (ctx.ReleaseProtected.Contains vr) then
        match ctx.VRegLoc.TryGetValue vr with
        | true, loc ->
            ctx.VRegLoc.Remove vr |> ignore
            ctx.RootKinds.Remove vr |> ignore
            ctx.KnownAllocPtrs.Remove vr |> ignore
            ctx.KnownFreshHeapRefs.Remove vr |> ignore
            if not (locStillReferenced ctx vr loc) then
                match loc with
                | InReg reg -> insertFreeReg ctx reg
                | Stack offset -> insertFreeStackSlot ctx offset
            match ctx.GcHomes.TryGetValue vr with
            | true, home ->
                ctx.GcHomes.Remove vr |> ignore
                insertFreeStackSlot ctx home
            | false, _ -> ()
            ctx.LocalRaReleases <- ctx.LocalRaReleases + 1
            diagLocalRaReleases <- diagLocalRaReleases + 1
        | false, _ -> ()

let private protectCurrentlyAllocated (ctx: AllocCtx) =
    let added = ResizeArray<VReg>()
    let keys = ctx.VRegLoc.Keys |> Seq.toArray
    for vr in keys do
        if ctx.ReleaseProtected.Add vr then
            added.Add vr
    fun () ->
        for vr in added do
            ctx.ReleaseProtected.Remove vr |> ignore

let private withProtectedCurrentlyAllocated (ctx: AllocCtx) (f: unit -> 'T) =
    let unprotect = protectCurrentlyAllocated ctx
    try f()
    finally unprotect()

/// Allocation pointer register (pinned). Role defined in JitConvention.
let allocPtrReg = allocPtr

/// Heap base register (pinned). Role defined in JitConvention:
/// all JS heap pointers are 32-bit offsets from this base, and the
/// RuntimeContext lives at negative displacements below it.
let heapBaseReg = heapBase

let contextSize = Context.size

/// Optional guard range for indirect call targets [start, end).
/// When unset (start >= end), indirect calls are emitted without range checks.
let mutable private indirectCallGuardStart = 0L
let mutable private indirectCallGuardEnd = 0L
let mutable private indirectCallValidatorAddr = 0L
let mutable private guardLabelCounter = 0
let mutable private icGetCounter = 0
/// Map from IC data address to property hash (for diagnostics)
let icPropHashes = System.Collections.Generic.Dictionary<int64, int64>()
let mutable private diagLetHeapLoad = 0
let mutable private diagHeapStore = 0
let mutable private diagLetAllocPtr = 0
let mutable private diagCallIndirect = 0
let mutable private diagJsCallIndirect = 0
let mutable private diagCopyCoalesced = 0
let mutable private diagFlattenSFallback = 0
let mutable private diagFlattenSCalls = 0
let mutable private diagGcStackMapsBuilt = 0
let mutable private diagGcStackMapFrames = 0
let mutable private diagGcStackMapRootSlots = 0
let mutable private diagGcStackMapBitmapWords = 0
let mutable private diagGcStackMapMaxRootSlots = 0
let mutable private diagGcStackMapMaxBitmapWords = 0
let mutable private currentCompileFuncName = ""
let mutable private currentRootTraceFilter : string option = None

[<DllImport("libc", EntryPoint = "mmap", SetLastError = true)>]
extern nativeint private mmapTracePage(nativeint addr, unativeint length, int prot, int flags, int fd, int64 offset)

let private cpsEntryTraceSlots = 65536
let private cpsEntryTraceEntryBytes = 16
let private cpsEntryTraceHeaderBytes = 64
let private cpsEntryTraceBytes = cpsEntryTraceHeaderBytes + cpsEntryTraceSlots * cpsEntryTraceEntryBytes
let mutable private cpsEntryTraceFile : System.IO.FileStream option = None
let mutable private cpsEntryTraceBase = 0L

let private cpsEntryTraceEnabled () =
    System.Environment.GetEnvironmentVariable("JS_CPS_ENTRY_TRACE") = "1"

let private ensureCpsEntryTracePage () =
    if cpsEntryTraceBase = 0L && cpsEntryTraceEnabled() then
        try
            let fs = new System.IO.FileStream("/tmp/cps-entry-trace.bin", System.IO.FileMode.Create, System.IO.FileAccess.ReadWrite)
            fs.SetLength(int64 cpsEntryTraceBytes)
            fs.Flush()
            cpsEntryTraceFile <- Some fs
            let fd = int (fs.SafeFileHandle.DangerousGetHandle())
            let MAP_SHARED = 0x01
            let PROT_RW = 1 ||| 2
            let p = mmapTracePage(0n, unativeint cpsEntryTraceBytes, PROT_RW, MAP_SHARED, fd, 0L)
            if p <> nativeint -1 then
                cpsEntryTraceBase <- int64 p
                eprintfn "[cps-entry-trace] recording to /tmp/cps-entry-trace.bin (page @ 0x%X)" cpsEntryTraceBase
        with e ->
            eprintfn "[cps-entry-trace] setup failed: %s" e.Message
    cpsEntryTraceBase

let private writeCpsEntryTraceMap (functions: FunDef list) =
    if cpsEntryTraceEnabled() then
        let lines =
            seq {
                yield "-1\t<main>"
                for i = 0 to functions.Length - 1 do
                    yield sprintf "%d\t%s" i functions.[i].Name
            }
        System.IO.File.WriteAllLines("/tmp/cps-entry-trace.map", lines)

let private genCpsEntryTrace (funcId: int) : S =
    let baseAddr = ensureCpsEntryTracePage()
    if baseAddr = 0L then Nil
    else
        seqList [
            Instr(X64.movImm64 Reg.R10 (uint64 baseAddr))
            Instr(movRegMem Reg.R11 Reg.R10)
            Instr(X64.movRegReg Reg.RAX Reg.R11)
            Instr(andImm32 Reg.RAX (cpsEntryTraceSlots - 1))
            Instr(X64.shlImm Reg.RAX 4)
            Instr(X64.addRegReg Reg.RAX Reg.R10)
            Instr(X64.addImm32 Reg.RAX cpsEntryTraceHeaderBytes)
            Instr(X64.movImm64 Reg.RDX (uint64 (int64 funcId)))
            Instr(movMemReg Reg.RAX Reg.RDX)
            Instr(movMemDisp8Reg Reg.RAX 8y Reg.RSP)
            Instr(X64.addImm32 Reg.R11 1)
            Instr(movMemReg Reg.R10 Reg.R11)
        ]

let private gcSiteDiagBuf = Js.Asm.Memory.StableAlloc.alloc 8
let private gcSiteLock = obj()
let mutable private gcSiteCounter = 0L
let private gcSiteDescriptions = System.Collections.Generic.Dictionary<int64, string>()

do Marshal.WriteInt64(gcSiteDiagBuf, 0L)

let private shouldTraceGcRoots () =
    match currentRootTraceFilter with
    | Some s when s <> "" -> currentCompileFuncName.Contains(s)
    | _ -> false

let private gcSiteTraceEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_GC_SITE_TRACE") with
    | "1" | "true" | "TRUE" | "True" -> true
    | _ -> false

let getLastGcSiteId () =
    Marshal.ReadInt64(gcSiteDiagBuf)

let describeGcSite (siteId: int64) =
    lock gcSiteLock (fun () ->
        match gcSiteDescriptions.TryGetValue siteId with
        | true, desc -> Some desc
        | false, _ -> None)

let private registerGcSite (desc: string) =
    lock gcSiteLock (fun () ->
        gcSiteCounter <- gcSiteCounter + 1L
        gcSiteDescriptions.[gcSiteCounter] <- desc
        gcSiteCounter)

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
    diagLocalRaReleases <- 0
    diagLocalRaRegReuses <- 0
    diagLocalRaStackReuses <- 0

let getGcStackMapDiagnostics () =
    (diagGcStackMapsBuilt,
     diagGcStackMapFrames,
     diagGcStackMapRootSlots,
     diagGcStackMapBitmapWords,
     diagGcStackMapMaxRootSlots,
     diagGcStackMapMaxBitmapWords)

let freshGuardLabel (prefix: string) =
    guardLabelCounter <- guardLabelCounter + 1
    sprintf "%s_%d" prefix guardLabelCounter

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
let conditionalSetEntryRBP : S =
    seqList [
        loadContextField Reg.RAX Context.EntryRBP   // RAX = current EntryRBP
        Instr(X64.cmpImmBest Reg.RAX 0)             // is it zero?
        Instr(X64.cmove Reg.RAX framePtr)           // if zero, RAX = frame pointer
        storeContextField Context.EntryRBP Reg.RAX  // store (either RBP or old value)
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
let setHeapExhaustedHandler (addr: int64) = heapExhaustedAddr <- addr

/// IC slow path function address (compiled native code) - monomorphic
/// Set by calling setICSlowPath after compiling the slow path intrinsic
/// Signature: (obj: int64, propHash: int64, icDataAddr: int64) -> int64
let mutable private icSlowPathAddr : int64 = 0L

/// Set the IC slow path address after compiling it to native code
let setICSlowPath (addr: int64) =
    icSlowPathAddr <- addr

/// Get the IC slow path address
let getICSlowPath () = icSlowPathAddr

/// Polymorphic IC slow path function address (compiled native code)
/// Set by calling setPolyICSlowPath after compiling the slow path intrinsic
let mutable private polyICSlowPathAddr : int64 = 0L

/// Set the polymorphic IC slow path address
let setPolyICSlowPath (addr: int64) =
    polyICSlowPathAddr <- addr

/// Get the polymorphic IC slow path address
let getPolyICSlowPath () = polyICSlowPathAddr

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
let typeErrorDiagBuf = Js.Asm.Memory.StableAlloc.alloc TypeErrorDiagLayout.size

let private typeErrorDiagFieldPtr fieldName =
    typeErrorDiagBuf + TypeErrorDiagLayout.offset fieldName

let private typeErrorDiagRetAddrPtr = typeErrorDiagFieldPtr "RetAddr"
let private typeErrorDiagPropHashPtr = typeErrorDiagFieldPtr "PropHash"
let private typeErrorDiagReasonPtr = typeErrorDiagFieldPtr "Reason"
let private typeErrorDiagAuxPtr = typeErrorDiagFieldPtr "Aux"
let private typeErrorDiagFtIdxPtr = typeErrorDiagFieldPtr "FtIdx"
let private typeErrorDiagCallSitePtr = typeErrorDiagFieldPtr "CallSite"

let typeErrorDiagRetAddrAddr = uint64 (int64 typeErrorDiagRetAddrPtr)
let typeErrorDiagPropHashAddr = uint64 (int64 typeErrorDiagPropHashPtr)
let typeErrorDiagReasonAddr = uint64 (int64 typeErrorDiagReasonPtr)
let typeErrorDiagAuxAddr = uint64 (int64 typeErrorDiagAuxPtr)
let typeErrorDiagFtIdxAddr = uint64 (int64 typeErrorDiagFtIdxPtr)
let typeErrorDiagCallSiteAddr = uint64 (int64 typeErrorDiagCallSitePtr)

let private clearTypeErrorDiagRecord () =
    Marshal.WriteInt64(typeErrorDiagRetAddrPtr, 0L)
    Marshal.WriteInt64(typeErrorDiagPropHashPtr, 0L)
    Marshal.WriteInt64(typeErrorDiagReasonPtr, 0L)
    Marshal.WriteInt64(typeErrorDiagAuxPtr, 0L)
    Marshal.WriteInt64(typeErrorDiagFtIdxPtr, 0L)
    Marshal.WriteInt64(typeErrorDiagCallSitePtr, 0L)

do clearTypeErrorDiagRecord ()

/// Read the last TypeError return address (for debugging)
let getTypeErrorRetAddr () = Marshal.ReadInt64(typeErrorDiagRetAddrPtr)
/// Read the last TypeError property hash (for debugging)
let getTypeErrorPropHash () = Marshal.ReadInt64(typeErrorDiagPropHashPtr)
let getTypeErrorReason () = Marshal.ReadInt64(typeErrorDiagReasonPtr)
let getTypeErrorAux () = Marshal.ReadInt64(typeErrorDiagAuxPtr)
let getTypeErrorFtIdx () = Marshal.ReadInt64(typeErrorDiagFtIdxPtr)
let getTypeErrorCallSite () = Marshal.ReadInt64(typeErrorDiagCallSitePtr)

/// Pinned counter for raw JIT increment from the TypeError throw stub.
let private typeErrorDiagCountBuf = Js.Asm.Memory.StableAlloc.alloc 8
do Marshal.WriteInt64(typeErrorDiagCountBuf, 0L)
let typeErrorDiagCountPtr = typeErrorDiagCountBuf
let getTypeErrorDiagCountRaw () = Marshal.ReadInt64(typeErrorDiagCountBuf)

/// Pinned counter for uncaught TypeError aborts from the TypeError throw stub.
let private typeErrorAbortCountBuf = Js.Asm.Memory.StableAlloc.alloc 8
do Marshal.WriteInt64(typeErrorAbortCountBuf, 0L)
let typeErrorAbortCountPtr = typeErrorAbortCountBuf
let getTypeErrorAbortCountRaw () = Marshal.ReadInt64(typeErrorAbortCountBuf)

/// Counter for IC abort fallthroughs (pinned memory for JIT access)
let private icAbortFallthroughCountBuf = Js.Asm.Memory.StableAlloc.alloc 8
do Marshal.WriteInt64(icAbortFallthroughCountBuf, 0L)
let getIcAbortFallthroughCount () = Marshal.ReadInt64(icAbortFallthroughCountBuf)

/// Counter for ThrowWithUnwind instruction (raw, pinned for JIT)
let private throwWithUnwindCountBuf = Js.Asm.Memory.StableAlloc.alloc 48  // [count:8][lastValue:8][lastIP:8][lastSiteId:8][lastChain:8][tookAbort:8]
do for i in 0..5 do Marshal.WriteInt64(throwWithUnwindCountBuf + nativeint (i * 8), 0L)
let throwWithUnwindCountPtr = throwWithUnwindCountBuf
let getThrowWithUnwindCount () = Marshal.ReadInt64(throwWithUnwindCountBuf)
let getThrowWithUnwindTookAbort () = Marshal.ReadInt64(throwWithUnwindCountBuf + 40n)
let mutable private twuSiteCounter = 0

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

let private smallArrayHeader (length: int) =
    int64 (0x4204L ||| (int64 length <<< 16))

let fsharpAggregateTag = int Js.QuoteLang.TypedPtr.Offsets.FSharpAggregateTag
let fsharpByteArrayTag = int Js.QuoteLang.TypedPtr.Offsets.FSharpByteArrayTag
let fsharpAggregateDataOffset = int Js.QuoteLang.TypedPtr.Offsets.FSharpAggregateData

let private fsharpAggregateAllocSize (fieldCount: int) =
    align8 (fsharpAggregateDataOffset + fieldCount * 4)

let private fsharpByteArrayAllocSize (byteCount: int) =
    align8 (fsharpAggregateDataOffset + byteCount)

let private fsharpAggregateHeader (fieldCount: int) =
    let gcSlotCount = fieldCount + 1
    if gcSlotCount >= smallArrayLengthSentinel then
        failwithf "F# aggregate has too many fields for compact header: %d" fieldCount
    int64 (fsharpAggregateTag ||| (0x42 <<< 8) ||| (gcSlotCount <<< 16))

let private fsharpByteArrayHeader (byteCount: int) =
    if byteCount >= smallArrayLengthSentinel then
        failwithf "F# byte array has too many elements for compact header: %d" byteCount
    int64 (fsharpByteArrayTag ||| (0x42 <<< 8) ||| (byteCount <<< 16))

let private fsharpAggregateAllRootMask = 0xFFFFFFFFL

let private fsharpAggregateRootMask (ctorName: string) (fieldCount: int) =
    let marker = ":gc="
    let markerIndex = ctorName.LastIndexOf(marker, System.StringComparison.Ordinal)
    if markerIndex >= 0 then
        let text = ctorName.Substring(markerIndex + marker.Length)
        match System.UInt32.TryParse(text, System.Globalization.NumberStyles.HexNumber, System.Globalization.CultureInfo.InvariantCulture) with
        | true, mask -> int64 mask
        | false, _ -> fsharpAggregateAllRootMask
    elif fieldCount >= 32 then
        fsharpAggregateAllRootMask
    else
        (1L <<< fieldCount) - 1L

/// Which constructor operands of a packed aggregate are JS values / references: the
/// fields the collector traces (the constructor's root mask). The others are raw
/// slots - an int, a char, half a float - and an operand stored there is not a JS
/// value: it must not become a GC root because of the store. `raise (ParseFailure(i,
/// "five"))` made the loop counter `i` a root of the whole function, and the first
/// collection that found i = 56 "forwarded" it (heap offset 56 is an object).
let private fsharpAggregateOperandRoots (ctorName: string) (operandCount: int) : bool array =
    if LowIR.isFSharpByteArrayConstructorName ctorName then Array.create operandCount false
    else
        let mask = fsharpAggregateRootMask ctorName operandCount
        Array.init operandCount (fun i -> mask = fsharpAggregateAllRootMask || i >= 32 || ((mask >>> i) &&& 1L) <> 0L)

let private directCompareBranchEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_CODEGEN_DIRECT_COMPARE_BRANCH") with
    | "0" | "false" | "FALSE" -> false
    | _ -> true

let private directCompareBranchW32Enabled () =
    match System.Environment.GetEnvironmentVariable("JS_CODEGEN_DIRECT_COMPARE_BRANCH_W32") with
    | "1" | "true" | "TRUE" -> true
    | _ -> false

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

let private isFSharpPackedAggregateConstructor name =
    isFSharpPackedAggregateConstructorName name

let private isFSharpAggregateAllocationConstructor name =
    isFSharpAggregateAllocationConstructorName name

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
let mutable usePolymorphicIC = false
let mutable disableICGetForDebug = false
/// Conservative slow-path emission for all JIT-direct ICGet sites (default ON —
/// the fast-path emitter has an unresolved crash with HlIcSeed-minted function-body
/// ICs). JS_JIT_IC_CONSERVATIVE=0 restores the fast path for bisection/perf work.
let private useConservativeJitICGet =
    System.Environment.GetEnvironmentVariable("JS_JIT_IC_CONSERVATIVE") <> "0"

/// Load 32-bit shape ID from [rax+4]: mov ecx, [rax+4] (after uniform header)
let icLoadShapeRax () = movReg32MemDisp8 Reg.RCX Reg.RAX 4y

/// Load 32-bit value from [rdx]: mov edx, [rdx]
let icLoadDwordRdx () = movReg32Mem Reg.RDX Reg.RDX

/// Load 32-bit value from [r8]: mov r8d, [r8]
let icLoadDwordR8 () = movReg32Mem Reg.R8 Reg.R8

/// Load 32-bit value from [r8]: mov r9d, [r8]
let icLoadR9FromR8 () = movReg32Mem Reg.R9 Reg.R8

/// Load 32-bit value from [r8+disp8]: mov r11d, [r8+disp8]
let icLoadR11FromR8Disp8 (disp: int8) = movReg32MemDisp8 Reg.R11 Reg.R8 disp

/// Load 32-bit value from [r8+disp8]: mov edx, [r8+disp8]
let icLoadEdxFromR8Disp8 (disp: int8) = movReg32MemDisp8 Reg.RDX Reg.R8 disp

/// Caller-saved registers that need save/restore around calls
let private callerSavedRegSet = System.Collections.Generic.HashSet([Reg.R8; Reg.R9; Reg.R10; Reg.R11; Reg.RSI; Reg.RDI; Reg.R13; Reg.RDX])

/// Internal direct-call argument registers. RDX is deliberately excluded because
/// generated function prologues use it before parameters are loaded.
let private directCallArgRegs = [| Reg.RCX; Reg.R8; Reg.R9; Reg.RSI; Reg.RDI; Reg.R10 |]

type private CallArgSource =
    | CallArgReg of Reg
    | CallArgAtom of Atom
    | CallArgScratch

type private CallArgMove = {
    Dest: Reg
    mutable Source: CallArgSource
}

/// Get or allocate location for a vreg
let allocate (ctx: AllocCtx) (vr: VReg) : Location =
    // Check if already allocated (for loop variable reassignment)
    match ctx.VRegLoc.TryGetValue(vr) with
    | true, loc -> loc  // Reuse existing location
    | false, _ ->
        // Allocate new location
        match ctx.FreeRegs with
        | reg :: rest ->
            ctx.FreeRegs <- rest
            let loc = InReg reg
            ctx.VRegLoc.[vr] <- loc
            if callerSavedRegSet.Contains(reg) then
                ctx.AllocatedCallerSaved.Add(reg) |> ignore
            loc
        | [] ->
            let offset =
                match ctx.FreeStackSlots with
                | slot :: rest ->
                    ctx.FreeStackSlots <- rest
                    ctx.LocalRaStackReuses <- ctx.LocalRaStackReuses + 1
                    diagLocalRaStackReuses <- diagLocalRaStackReuses + 1
                    slot
                | [] ->
                    let fresh = ctx.StackOffset
                    ctx.StackOffset <- ctx.StackOffset - 8
                    fresh
            let loc = Stack offset
            ctx.VRegLoc.[vr] <- loc
            loc

let movImmBest (dst: Reg) (value: int64) =
    if value >= 0L && value <= int64 System.UInt32.MaxValue then
        X64.movImm32 dst (uint32 value)
    else
        X64.movImm64 dst (uint64 value)

let private movImmBestU64 (dst: Reg) (value: uint64) =
    if value <= uint64 System.UInt32.MaxValue then
        X64.movImm32 dst (uint32 value)
    else
        X64.movImm64 dst value

let private storeGcSiteDiagnostic (ctx: AllocCtx) (kind: string) (allocationBytes: int) (map: GcStackMap) =
    if not (gcSiteTraceEnabled()) then
        Nil
    else
        let desc =
            sprintf
                "func=%s kind=%s ap=%d bytes=%d roots=%d bitmapWords=%d base=%d slots=%d"
                currentCompileFuncName
                kind
                ctx.NextAllocSafepoint
                allocationBytes
                map.RootSlotCount
                map.BitmapWords.Length
                map.BaseOffset
                map.SlotCount
        let siteId = registerGcSite desc
        seqList [
            Instr(X64.movImm64 Reg.RDX (uint64 (int64 gcSiteDiagBuf)))
            Instr(movImmBest Reg.RAX siteId)
            Instr(movMemReg Reg.RDX Reg.RAX)
        ]

type private RawJumpKind =
    | RawJmp32
    | RawJcc32 of byte
    | RawJmp8
    | RawJcc8 of byte

type private RawPatch = {
    Pos: int
    Target: string
    Kind: RawJumpKind
}

type RawCodeBuilder() =
    let code = ResizeArray<byte>()
    let labels = System.Collections.Generic.Dictionary<string, int>()
    let patches = ResizeArray<RawPatch>()

    member _.Emit(bytes: byte[]) =
        code.AddRange(bytes)

    member _.Label(name: string) =
        if labels.ContainsKey(name) then
            failwithf "duplicate raw label '%s'" name
        labels.[name] <- code.Count

    member _.Jmp(target: string) =
        let pos = code.Count
        code.AddRange([| 0xE9uy; 0uy; 0uy; 0uy; 0uy |])
        patches.Add({ Pos = pos; Target = target; Kind = RawJmp32 })

    member _.Jcc(opcode: byte, target: string) =
        let pos = code.Count
        code.AddRange([| 0x0Fuy; opcode; 0uy; 0uy; 0uy; 0uy |])
        patches.Add({ Pos = pos; Target = target; Kind = RawJcc32 opcode })

    member _.Jmp8(target: string) =
        let pos = code.Count
        code.AddRange([| 0xEBuy; 0uy |])
        patches.Add({ Pos = pos; Target = target; Kind = RawJmp8 })

    member _.Jcc8(opcode: byte, target: string) =
        let pos = code.Count
        code.AddRange([| opcode; 0uy |])
        patches.Add({ Pos = pos; Target = target; Kind = RawJcc8 opcode })

    member _.ToArray() =
        let bytes = code.ToArray()
        for patch in patches do
            let target =
                match labels.TryGetValue(patch.Target) with
                | true, offset -> offset
                | false, _ -> failwithf "undefined raw label '%s'" patch.Target
            let instrLen =
                match patch.Kind with
                | RawJmp32 -> 5
                | RawJcc32 _ -> 6
                | RawJmp8
                | RawJcc8 _ -> 2
            let rel = target - (patch.Pos + instrLen)
            match patch.Kind with
            | RawJmp32 ->
                let relBytes = System.BitConverter.GetBytes(int32 rel)
                System.Array.Copy(relBytes, 0, bytes, patch.Pos + 1, 4)
            | RawJcc32 _ ->
                let relBytes = System.BitConverter.GetBytes(int32 rel)
                System.Array.Copy(relBytes, 0, bytes, patch.Pos + 2, 4)
            | RawJmp8
            | RawJcc8 _ ->
                if rel < -128 || rel > 127 then
                    failwithf "raw short jump to '%s' out of range: %d" patch.Target rel
                bytes.[patch.Pos + 1] <- byte (rel &&& 0xFF)
        bytes

/// Load atom into RAX
let loadAtom (ctx: AllocCtx) (atom: Atom) : S =
    match atom with
    | Lit n -> Instr(movImmBest Reg.RAX n)
    | Vreg vr ->
        match ctx.VRegLoc.TryGetValue(vr) with
        | true, InReg reg ->
            if reg = Reg.RAX then Nil
            else Instr(X64.movRegReg Reg.RAX reg)
        | true, Stack offset ->
            Frame.loadSlot Reg.RAX offset
        | false, _ ->
            // VReg not yet allocated — allocate on the stack as fallback
            eprintfn "WARNING: VReg %d not allocated in loadAtom, allocating fallback" vr
            let loc = allocate ctx vr
            match loc with
            | InReg reg -> Instr(X64.movRegReg Reg.RAX reg)
            | Stack offset ->
                Frame.loadSlot Reg.RAX offset

/// Load atom into specific register
let loadAtomTo (ctx: AllocCtx) (atom: Atom) (dest: Reg) : S =
    match atom with
    | Lit n -> Instr(movImmBest dest n)
    | Vreg vr ->
        match ctx.VRegLoc.TryGetValue(vr) with
        | true, InReg reg ->
            if reg = dest then Nil
            else Instr(X64.movRegReg dest reg)
        | true, Stack offset ->
            Frame.loadSlot dest offset
        | false, _ ->
            // VReg not yet allocated — allocate on the stack as fallback
            eprintfn "WARNING: VReg %d not allocated in loadAtomTo, allocating fallback" vr
            let loc = allocate ctx vr
            match loc with
            | InReg reg -> Instr(X64.movRegReg dest reg)
            | Stack offset ->
                Frame.loadSlot dest offset

let private loadCallTargetTo (ctx: AllocCtx) (atom: Atom) (dest: Reg) : S =
    match atom with
    | Lit n -> MovAddrSlot(dest, n)
    | _ -> loadAtomTo ctx atom dest

let private loadCallValueTo (ctx: AllocCtx) (atom: Atom) (dest: Reg) : S =
    loadAtomTo ctx atom dest

let loadAtomToBytes (ctx: AllocCtx) (atom: Atom) (dest: Reg) =
    match loadAtomTo ctx atom dest with
    | Nil -> [||]
    | Instr bytes -> bytes
    | other -> failwithf "unexpected structured loadAtomTo result in raw fast path: %A" other

let private callArgSource (ctx: AllocCtx) (atom: Atom) =
    match atom with
    | Vreg vr ->
        match ctx.VRegLoc.TryGetValue vr with
        | true, InReg reg -> CallArgReg reg
        | _ -> CallArgAtom atom
    | Lit _ -> CallArgAtom atom

let private callArgSourceReg =
    function
    | CallArgReg reg -> Some reg
    | CallArgScratch -> Some Reg.RAX
    | CallArgAtom _ -> None

/// Store RAX to location
let storeTo (ctx: AllocCtx) (loc: Location) : S =
    match loc with
    | InReg reg ->
        if reg = Reg.RAX then Nil
        else Instr(X64.movRegReg reg Reg.RAX)
    | Stack offset ->
        Frame.storeSlot offset Reg.RAX

let private loadStackSlotToReg (offset: int) (dst: Reg) : S =
    Frame.loadSlot dst offset

let private storeRegToStackSlot (offset: int) (src: Reg) : S =
    Frame.storeSlot offset src

let private initializeFunctionParamRootKinds (ctx: AllocCtx) (func: FunDef) =
    let mask =
        Map.tryFind func.Name ctx.FunctionParamRoots
        |> Option.defaultValue (Array.create func.Params true)
    for i = 0 to func.Params - 1 do
        ctx.RootKinds.[i] <- i < mask.Length && mask.[i]

let private initializeLabelParamRootKinds (ctx: AllocCtx) (paramVregs: VReg list) =
    for vr in paramVregs do
        ctx.RootKinds.[vr] <- Set.contains vr ctx.VRegRootFacts

let private directRegParamLoad (ctx: AllocCtx) (paramCount: int) =
    let items = ResizeArray<S>()
    let pending = ResizeArray<CallArgMove>()
    for i = 0 to paramCount - 1 do
        let src = directCallArgRegs.[i]
        let loc = allocate ctx i
        match loc with
        | Stack stackOffset ->
            items.Add(storeRegToStackSlot stackOffset src)
        | InReg dest ->
            if dest <> src then
                pending.Add({ Dest = dest; Source = CallArgReg src })
    while pending.Count > 0 do
        let sourceRegs =
            pending
            |> Seq.choose (fun move -> callArgSourceReg move.Source)
            |> Set.ofSeq
        let readyIndex =
            pending
            |> Seq.mapi (fun i move -> i, move)
            |> Seq.tryFind (fun (_, move) -> not (Set.contains move.Dest sourceRegs))
            |> Option.map fst
        match readyIndex with
        | Some i ->
            let move = pending.[i]
            match move.Source with
            | CallArgReg reg -> items.Add(Instr(X64.movRegReg move.Dest reg))
            | CallArgScratch -> items.Add(Instr(X64.movRegReg move.Dest Reg.RAX))
            | CallArgAtom _ -> failwith "unexpected atom source in directRegParamLoad"
            pending.RemoveAt i
        | None ->
            let cycleSource =
                pending
                |> Seq.tryPick (fun move ->
                    match move.Source with
                    | CallArgReg reg -> Some reg
                    | _ -> None)
            match cycleSource with
            | Some reg ->
                items.Add(Instr(X64.movRegReg Reg.RAX reg))
                for move in pending do
                    match move.Source with
                    | CallArgReg r when r = reg -> move.Source <- CallArgScratch
                    | _ -> ()
            | None ->
                let move = pending.[0]
                match move.Source with
                | CallArgScratch -> items.Add(Instr(X64.movRegReg move.Dest Reg.RAX))
                | CallArgReg reg -> items.Add(Instr(X64.movRegReg move.Dest reg))
                | CallArgAtom _ -> failwith "unexpected atom source in directRegParamLoad"
                pending.RemoveAt 0
    items |> Seq.toList |> seqList

let private pushImm64Best (value: int64) : S =
    match tryImm32 value with
    | Some imm ->
        if imm >= -128 && imm <= 127 then
            Instr(pushImm8 (int8 imm))
        else
            Instr(pushImm32 imm)
    | None ->
        seqList [
            Instr(movImmBest Reg.RDX value)
            Instr(X64.push Reg.RDX)
        ]

let private pushImmU64Best (value: uint64) : S =
    if value <= uint64 System.Int32.MaxValue then
        pushImm64Best (int64 value)
    elif value = System.UInt64.MaxValue then
        pushImm64Best -1L
    else
        seqList [
            Instr(movImmBestU64 Reg.RDX value)
            Instr(X64.push Reg.RDX)
        ]

let private pushStackAlignPad : S =
    Instr(pushImm8 0y)

let private pushStackAlignPadBytes = pushImm8 0y

let private storeImm32ToMemOffsetBest (baseReg: Reg) (offset: int) (value: int32) : S =
    if offset >= -128 && offset <= 127 then
        Instr(movMemDisp8Imm32_32 baseReg (int8 offset) value)
    else
        Instr(movMemDisp32Imm32_32 baseReg offset value)

let private ensureGcHome (ctx: AllocCtx) (vr: VReg) =
    match ctx.GcHomes.TryGetValue(vr) with
    | true, offset -> offset
    | false, _ ->
        let offset = ctx.StackOffset
        ctx.StackOffset <- ctx.StackOffset - 8
        ctx.GcHomes.[vr] <- offset
        offset

let private currentRootVRegs (ctx: AllocCtx) =
    ctx.RootKinds
    |> Seq.choose (fun kv ->
        if kv.Value && ctx.VRegLoc.ContainsKey(kv.Key) then Some kv.Key
        else None)
    |> Seq.toArray

let private buildGcStackMap (ctx: AllocCtx) (liveRoots: VReg array) =
    diagGcStackMapsBuilt <- diagGcStackMapsBuilt + 1
    let rootHomes =
        liveRoots
        |> Array.choose (fun vr ->
            match ctx.RootKinds.TryGetValue(vr), ctx.VRegLoc.TryGetValue(vr) with
            | (true, true), (true, loc) when not (ctx.RawIntegerVRegs.Contains vr) ->
                let home =
                    match loc with
                    | Stack offset -> offset
                    | InReg _ -> ensureGcHome ctx vr
                Some(loc, home)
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
          ArgsArea = ctx.JsArgsAreaRoot }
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
        diagGcStackMapFrames <- diagGcStackMapFrames + 1
        diagGcStackMapRootSlots <- diagGcStackMapRootSlots + rootOffsets.Length
        diagGcStackMapBitmapWords <- diagGcStackMapBitmapWords + bitmapWords.Length
        diagGcStackMapMaxRootSlots <- max diagGcStackMapMaxRootSlots rootOffsets.Length
        diagGcStackMapMaxBitmapWords <- max diagGcStackMapMaxBitmapWords bitmapWords.Length
        { RootHomes = rootHomes
          BaseOffset = baseOffset
          SlotCount = slotCount
          BitmapWords = bitmapWords
          RootSlotCount = rootOffsets.Length
          ArgsArea = ctx.JsArgsAreaRoot }

let private formatRootMapDetails (ctx: AllocCtx) (liveRoots: VReg array) =
    let fmtLoc = function
        | InReg r -> sprintf "reg:%A" r
        | Stack off -> sprintf "stack:%d" off
    liveRoots
    |> Array.truncate 24
    |> Array.map (fun vr ->
        let rootKind =
            match ctx.RootKinds.TryGetValue(vr) with
            | true, value -> value
            | false, _ -> false
        let loc =
            match ctx.VRegLoc.TryGetValue(vr) with
            | true, value -> fmtLoc value
            | false, _ -> "missing"
        sprintf "%d:%b:%s" vr rootKind loc)

let private gcBitmapFrameHeaderBytes = 48

/// Argument-area root frame: `[0] prev  [8] -2  [16] framePtr  [24] argument count`.
/// It tells the collector that the JS frame at `framePtr` re-reads what its caller
/// pushed - `this` at Frame.thisSlot and `argument count` values from
/// Frame.argSlot 0 upwards - and has it update those slots in place (gc_collect_minor,
/// root-frame kind -2). 32 bytes, so it does not change stack alignment.
let private gcArgsAreaFrameBytes = 32

let private gcBitmapOnlyFrameBytes (map: GcStackMap) =
    if map.RootSlotCount = 0 then 0
    else gcBitmapFrameHeaderBytes + map.BitmapWords.Length * 8

/// Bytes of root frames pushed at a safepoint with this map.
let private gcBitmapFrameBytes (map: GcStackMap) =
    gcBitmapOnlyFrameBytes map + (if map.ArgsArea then gcArgsAreaFrameBytes else 0)

let private storeRootHomes (map: GcStackMap) =
    map.RootHomes
    |> Array.map (fun (loc, home) ->
        match loc with
        | InReg reg -> storeRegToStackSlot home reg
        | Stack offset when offset = home -> Nil
        | Stack offset ->
            seqList [
                loadStackSlotToReg offset Reg.RDX
                storeRegToStackSlot home Reg.RDX
            ])
    |> Array.toList
    |> seqList

let private reloadRootHomes (map: GcStackMap) =
    map.RootHomes
    |> Array.map (fun (loc, home) ->
        match loc with
        | InReg reg -> loadStackSlotToReg home reg
        | Stack _ -> Nil)
    |> Array.toList
    |> seqList

let private pushGcArgsAreaRootFrame : S =
    seqList [
        Frame.loadArgCount Reg.RDX
        Instr(X64.push Reg.RDX)
        Instr(X64.push framePtr)
        pushImm64Best -2L
        loadContextField Reg.RDX Context.GcRootSpillBase
        Instr(X64.push Reg.RDX)
        Instr(X64.movRegReg Reg.RDX Reg.RSP)
        storeContextField Context.GcRootSpillBase Reg.RDX
    ]

let private popGcArgsAreaRootFrame : S =
    seqList [
        Instr(movRegMem Reg.RDX Reg.RSP)
        storeContextField Context.GcRootSpillBase Reg.RDX
        Instr(X64.addImmBest Reg.RSP gcArgsAreaFrameBytes)
    ]

let private pushGcBitmapRootFrame (map: GcStackMap) =
    let frameBytes = gcBitmapOnlyFrameBytes map
    seqList [
        // The argument-area frame goes first (deeper), the bitmap frame links to it.
        if map.ArgsArea then yield pushGcArgsAreaRootFrame
        if frameBytes <> 0 then
            // Build the exact-root bitmap frame with pushes in reverse layout
            // order. The GC still sees the same 64-bit fields at [rsp+offset],
            // but hot safepoint code avoids a large sub+store header sequence.
            for i = map.BitmapWords.Length - 1 downto 0 do
                yield pushImmU64Best map.BitmapWords.[i]
            yield pushImm64Best (int64 map.BitmapWords.Length)
            yield pushImm64Best (int64 map.SlotCount)
            yield pushImm64Best (int64 map.BaseOffset)
            yield Instr(X64.push framePtr)
            yield pushImm64Best -1L
            yield loadContextField Reg.RDX Context.GcRootSpillBase
            yield Instr(X64.push Reg.RDX)
            yield Instr(X64.movRegReg Reg.RDX Reg.RSP)
            yield storeContextField Context.GcRootSpillBase Reg.RDX
            // Bitmap frames carry their root count in the frame header sentinel.
            // Keep GcRootSpillCount as legacy/baseline compatibility state.
    ]

let private popGcBitmapRootFrame (map: GcStackMap) =
    let frameBytes = gcBitmapOnlyFrameBytes map
    seqList [
        if frameBytes <> 0 then
            yield Instr(movRegMem Reg.RDX Reg.RSP)
            yield storeContextField Context.GcRootSpillBase Reg.RDX
            yield Instr(X64.addImmBest Reg.RSP frameBytes)
        if map.ArgsArea then yield popGcArgsAreaRootFrame
        if frameBytes <> 0 || map.ArgsArea then
            yield Instr(X64.xorRegReg Reg.RDX Reg.RDX)
            yield storeContextField Context.GcRootSpillCount Reg.RDX
    ]

let private consumeAllocSafepointStackMap (ctx: AllocCtx) (kind: string) =
    let liveRoots =
        if ctx.NextAllocSafepoint < ctx.AllocSafepointRoots.Length then
            let roots = ctx.AllocSafepointRoots.[ctx.NextAllocSafepoint]
            ctx.NextAllocSafepoint <- ctx.NextAllocSafepoint + 1
            roots
        else
            [||]
    let map = buildGcStackMap ctx liveRoots
    if shouldTraceGcRoots () then
        eprintfn "[gc-root-trace] func=%s kind=%s ap=%d liveRoots=%d stackRootSlots=%d bitmapWords=%d base=%d slots=%d sampleLive=%A"
            currentCompileFuncName
            kind
            ctx.NextAllocSafepoint
            liveRoots.Length
            map.RootSlotCount
            map.BitmapWords.Length
            map.BaseOffset
            map.SlotCount
            (liveRoots |> Array.truncate 24)
        eprintfn "[gc-root-trace] func=%s kind=%s ap=%d rootDetails=%s"
            currentCompileFuncName
            kind
            ctx.NextAllocSafepoint
            (formatRootMapDetails ctx liveRoots |> String.concat "; ")
    map

let private consumeCallSafepointStackMap (ctx: AllocCtx) (kind: string) =
    let found, liveRoots =
        if ctx.NextJsCallSafepoint < ctx.JsCallSafepointRoots.Length then
            let roots = ctx.JsCallSafepointRoots.[ctx.NextJsCallSafepoint]
            ctx.NextJsCallSafepoint <- ctx.NextJsCallSafepoint + 1
            true, roots
        else
            false, currentRootVRegs ctx
    let map = buildGcStackMap ctx liveRoots
    if shouldTraceGcRoots () then
        eprintfn "[gc-root-trace] func=%s kind=%s ap=%d found=%b liveRoots=%d stackRootSlots=%d bitmapWords=%d base=%d slots=%d sampleLive=%A"
            currentCompileFuncName
            kind
            ctx.NextJsCallSafepoint
            found
            liveRoots.Length
            map.RootSlotCount
            map.BitmapWords.Length
            map.BaseOffset
            map.SlotCount
            (liveRoots |> Array.truncate 24)
        eprintfn "[gc-root-trace] func=%s kind=%s ap=%d rootDetails=%s"
            currentCompileFuncName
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
// The saved registers are now a root frame of their own. Layout, from the try's
// entry (higher addresses first):
//     [saved allocatable registers, 7 words]            <- `base` = address of the first
//     [pad, 1 word]
//     [root frame, 7 words: prev, -1, base, 0, 7, 1, bitmap of the registers that
//      held a root]                                      <- linked into GcRootSpillBase
//     [catch frame, CatchFrame.size]
// The collector updates the saved copies in place (bitmap frame, slot i at
// base - 8*i); leaving the try - normally or through the handler - puts the chain
// back to the frame's `prev`, i.e. to what it was at the try's entry.
// ---------------------------------------------------------------------------

let private catchRootFrameBytes = 56
let private catchSavedRegsBytes = allocatableRegs.Length * 8
/// Everything a try pushes above its catch frame.
let private catchSavedAreaBytes = catchSavedRegsBytes + 8 + catchRootFrameBytes

/// Bit i: allocatableRegs.[i] holds a root at this point.
let private catchSavedRegsRootBitmap (ctx: AllocCtx) : uint64 =
    let mutable bits = 0UL
    for kv in ctx.VRegLoc do
        match kv.Value with
        | InReg reg ->
            match ctx.RootKinds.TryGetValue kv.Key with
            | true, true when not (ctx.RawIntegerVRegs.Contains kv.Key) ->
                match List.tryFindIndex (fun r -> r = reg) allocatableRegs with
                | Some i -> bits <- bits ||| (1UL <<< i)
                | None -> ()
            | _ -> ()
        | Stack _ -> ()
    if shouldTraceGcRoots () then
        eprintfn "[gc-root-trace] func=%s kind=try-saved-regs bitmap=0x%X regs=%s"
            currentCompileFuncName bits
            (ctx.VRegLoc
             |> Seq.choose (fun kv ->
                match kv.Value with
                | InReg reg ->
                    Some (sprintf "v%d:%A:root=%b:raw=%b" kv.Key reg
                            (match ctx.RootKinds.TryGetValue kv.Key with | true, r -> r | _ -> false)
                            (ctx.RawIntegerVRegs.Contains kv.Key))
                | Stack _ -> None)
             |> String.concat " ")
    bits

/// Save the allocatable registers and link the root frame that covers them.
let private pushCatchSavedRegs (ctx: AllocCtx) : S list =
    let bitmap = catchSavedRegsRootBitmap ctx
    [ for reg in allocatableRegs do yield Instr(X64.push reg)
      yield Instr(X64.subImmBest Reg.RSP 8)
      // base = address of the first saved register
      yield Instr(X64.movRegReg Reg.RDX Reg.RSP)
      yield Instr(X64.addImmBest Reg.RDX catchSavedRegsBytes)
      yield pushImmU64Best bitmap
      yield pushImm64Best 1L
      yield pushImm64Best (int64 allocatableRegs.Length)
      yield pushImm64Best 0L
      yield Instr(X64.push Reg.RDX)
      yield pushImm64Best -1L
      yield loadContextField Reg.RDX Context.GcRootSpillBase
      yield Instr(X64.push Reg.RDX)
      yield storeContextField Context.GcRootSpillBase Reg.RSP ]

/// RSP is at the try's root frame: restore the root-frame chain and drop the frame
/// and the pad. RSP ends at the saved registers.
let private unlinkCatchRootFrame : S list =
    [ Instr(movRegMem Reg.RDX Reg.RSP)
      storeContextField Context.GcRootSpillBase Reg.RDX
      Instr(X64.xorRegReg Reg.RDX Reg.RDX)
      storeContextField Context.GcRootSpillCount Reg.RDX
      Instr(X64.addImmBest Reg.RSP (catchRootFrameBytes + 8)) ]

let private structuredGcCheckForAllocation (ctx: AllocCtx) (callerSavedRegs: Reg list) (allocationBytes: int) : S =
    if gcTrampolineAddr = 0L then
        Nil
    else
        gcCheckCount <- gcCheckCount + 1
        let lblGcCheck = freshGuardLabel "gc_alloc_c"
        let lblGcTrig = freshGuardLabel "gc_alloc_trig"
        let lblGcOk = freshGuardLabel "gc_alloc_ok"
        let stackMap = consumeAllocSafepointStackMap ctx "jit-inline-alloc"
        let rootFrameBytes = gcBitmapFrameBytes stackMap
        let saves =
            [ Instr(X64.push Reg.RBX) ] @
            (callerSavedRegs |> List.map (fun r -> Instr(X64.push r)))
        seqList [
            Instr(X64.movRegReg Reg.RCX allocPtrReg)
            Instr(X64.addImmBest Reg.RCX allocationBytes)
            loadContextField Reg.RDX Context.AllocEnd
            LabelBlock [
                (lblGcCheck, Br(Cond.CLess(Reg.RCX, Reg.RDX), lblGcOk, lblGcTrig))
                (lblGcTrig, seqList [
                    yield Context.syncAllocPtr
                    yield! saves
                    yield storeGcSiteDiagnostic ctx "jit-inline-alloc" allocationBytes stackMap
                    yield storeRootHomes stackMap
                    yield pushGcBitmapRootFrame stackMap
                    yield Instr(X64.movRegReg Reg.RBX Reg.RSP)
                    yield Instr(X64.movRegReg Reg.RDI framePtr)
                    yield Instr(X64.movRegReg Reg.RSI Reg.RBX)
                    yield Instr(andImmBest Reg.RSP -16)
                    yield CallAddr gcTrampolineAddr
                    yield Instr(X64.movRegReg Reg.RSP Reg.RBX)
                    yield popGcBitmapRootFrame stackMap
                    yield! (callerSavedRegs |> List.rev |> List.map (fun r -> Instr(X64.pop r)))
                    yield Instr(X64.pop Reg.RBX)
                    yield reloadRootHomes stackMap
                    yield Context.reloadAllocPtr
                    yield Goto lblGcOk
                ])
                (lblGcOk, Nil)
            ]
        ]

let private tryCoalesceCopy (ctx: AllocCtx) (dst: VReg) (src: VReg) : bool =
    let sourceRootKind () =
        match ctx.RootKinds.TryGetValue(src) with
        | true, isRoot -> isRoot
        | false, _ -> false
    let bindCount v =
        match ctx.VRegBindCounts.TryGetValue(v) with
        | true, count -> count
        | false, _ -> 0
    if dst = src then
        match ctx.VRegLoc.TryGetValue(src) with
        | true, _ ->
            ctx.RootKinds.[dst] <- sourceRootKind ()
            if ctx.KnownAllocPtrs.Contains src then ctx.KnownAllocPtrs.Add dst |> ignore
            else ctx.KnownAllocPtrs.Remove dst |> ignore
            if ctx.KnownFreshHeapRefs.Contains src then ctx.KnownFreshHeapRefs.Add dst |> ignore
            else ctx.KnownFreshHeapRefs.Remove dst |> ignore
            true
        | false, _ -> false
    elif bindCount dst <> 1 || bindCount src > 1 then
        false
    else
        match ctx.VRegLoc.TryGetValue(src) with
        | true, loc ->
            ctx.VRegLoc.[dst] <- loc
            ctx.RootKinds.[dst] <- sourceRootKind ()
            if ctx.KnownAllocPtrs.Contains src then ctx.KnownAllocPtrs.Add dst |> ignore
            else ctx.KnownAllocPtrs.Remove dst |> ignore
            if ctx.KnownFreshHeapRefs.Contains src then ctx.KnownFreshHeapRefs.Add dst |> ignore
            else ctx.KnownFreshHeapRefs.Remove dst |> ignore
            diagCopyCoalesced <- diagCopyCoalesced + 1
            true
        | false, _ ->
            false

let private atomIsRoot (ctx: AllocCtx) (atom: Atom) : bool =
    match atom with
    | Lit _ -> false
    | Vreg vr ->
        match ctx.RootKinds.TryGetValue(vr) with
        | true, isRoot -> isRoot
        | _ -> false

let private atomIsKnownAllocPtr (ctx: AllocCtx) (atom: Atom) =
    match atom with
    | Vreg vr -> ctx.KnownAllocPtrs.Contains vr
    | Lit _ -> false

let private atomIsKnownFreshHeapRef (ctx: AllocCtx) (atom: Atom) =
    match atom with
    | Vreg vr -> ctx.KnownFreshHeapRefs.Contains vr
    | Lit _ -> false

let private setKnownAllocPtr (ctx: AllocCtx) (vr: VReg) (isKnown: bool) =
    if isKnown then ctx.KnownAllocPtrs.Add vr |> ignore
    else ctx.KnownAllocPtrs.Remove vr |> ignore

let private setKnownFreshHeapRef (ctx: AllocCtx) (vr: VReg) (isKnown: bool) =
    if isKnown then ctx.KnownFreshHeapRefs.Add vr |> ignore
    else ctx.KnownFreshHeapRefs.Remove vr |> ignore

let private setKnownFactsFromAtom (ctx: AllocCtx) (dst: VReg) (atom: Atom) =
    setKnownAllocPtr ctx dst (atomIsKnownAllocPtr ctx atom)
    setKnownFreshHeapRef ctx dst (atomIsKnownFreshHeapRef ctx atom)

let private setKnownFactsFromPrim (ctx: AllocCtx) (dst: VReg) (primop: Primop) (args: Atom list) =
    setKnownAllocPtr ctx dst false
    setKnownFreshHeapRef ctx dst false
    match LowIR.primopBuiltinName primop, args with
    | Some "heap_ref_from_abs_ptr", [ptr] when atomIsKnownAllocPtr ctx ptr ->
        setKnownFreshHeapRef ctx dst true
    | _ -> ()

let private classifyPrimResultStatic (primop: Primop) : bool =
    match LowIR.primopBuiltinName primop with
    | Some name ->
        match BuiltinMetadata.resultRootKind name with
        | BuiltinMetadata.ResultIsRoot -> true
        | BuiltinMetadata.ResultIsNonRoot -> false
        | BuiltinMetadata.ResultRootUnknown -> true
    | None ->
        match primop with
        | LowIntrinsic _ -> false
        | LowOp _ -> false
        | LowJsOp _ -> true
        | LowBuiltin _ -> true
        | LowSemanticBuiltin _ ->
            failwith "semantic builtin without builtin name"

let private classifyPrimResult (_ctx: AllocCtx) (primop: Primop) : bool =
    classifyPrimResultStatic primop

// The heap base and the allocation pointer read through the context.
//
// The older runtime builtins do not use the HeapBase / AllocPtr primitives: they
// read the two context fields with a plain 64-bit load from a literal address
// (`load64i(ctxAddr + heapBaseOffset)`, 316 sites in js/Runtime/Builtins.fs).
// To the analyses below such a value was an unknown integer, with two effects:
//   - `ref + hb` was not an address, so it was not rebuilt after a safepoint;
//   - worse, `ref` itself looked like "an integer that is only added to something"
//     and stopped being a root (computeRawIntegerVRegs), so a reference loaded
//     from an object and held across an allocation was not updated at all.
//     (objGetFunctionPrototype: the function's companion reference, read before
//     the allocation of a local closure and dereferenced after it.)
// When the host tells the backend where the context is, a W64 load of the
// HeapBase field IS the heap base and a W64 load of the AllocPtr field IS a read
// of the allocation pointer, for both analyses.
let mutable private runtimeContextAddress = 0L
/// The absolute address of the runtime context that compiled code reads through
/// literal addresses (the JS engine's; 0 = none, e.g. the F# compiler).
let setRuntimeContextAddress (addr: int64) = runtimeContextAddress <- addr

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

/// Parameter root masks of the int64-style runtime builtins compiled so far, by
/// builtin name. Such a builtin is its own compilation unit and is called from
/// later units by name; what its parameters are is only known from its body
/// (inferFunctionRootInfo). A later unit that passes a value in a parameter the
/// callee treats as a reference is holding a reference too.
let private externalBuiltinParamRoots =
    System.Collections.Generic.Dictionary<string, bool array>(System.StringComparer.Ordinal)

/// Reference parameters DECLARED by the runtime, by builtin (or local helper) name.
/// The body of a function shows that a parameter is a reference when it
/// dereferences it or stores it into an object; a parameter that is only passed
/// on - through an indirect call, or to a builtin that is compiled later - shows
/// nothing, and its type is int64 like everything else. Those are declared
/// (js/Runtime/Builtins.fs, `referenceParameterDeclarations`); the lint
/// ([gc-unrooted-lint], JS_GC_RAWPTR_LINT=1) lists the candidates.
let private declaredBuiltinParamRoots =
    System.Collections.Generic.Dictionary<string, Set<int>>(System.StringComparer.Ordinal)

let declareBuiltinReferenceParams (name: string) (indexes: int list) =
    declaredBuiltinParamRoots.[name] <- Set.ofList indexes

/// Offsets of the context fields that hold a JS value (the collector scans and
/// updates them). A 64-bit load of one is a JS value like a 32-bit load from an
/// object, and is rooted the same way - the hand-written builtins park a value in
/// a scratch slot, load it back and keep using the loaded copy across later calls.
let private contextRootSlotOffsets = System.Collections.Generic.HashSet<int64>()
let declareContextRootSlots (offsets: int64 list) =
    for o in offsets do contextRootSlotOffsets.Add o |> ignore

let private builtinNameOfFunction (name: string) =
    let i = name.LastIndexOf '$'
    if i > 0 && i < name.Length - 1 && name.Substring(i + 1) |> Seq.forall System.Char.IsDigit then name.Substring(0, i) else name

type private FunctionRootInfo = {
    FunctionParamRoots: Map<string, bool array>
    FunctionReturnRoots: Map<string, bool>
    FunctionVRegRoots: Map<string, Set<VReg>>
    MainVRegRoots: Set<VReg>
}

let private inferFunctionRootInfo (knownRefs: Map<string, System.Collections.Generic.HashSet<VReg>>) (prog: Program) (jsCallConvention: bool) : FunctionRootInfo =
    let functionsByName =
        prog.Functions
        |> List.map (fun f -> f.Name, f)
        |> Map.ofList

    let rec collectAssigned assigned expr =
        match expr with
        | LetAtom(v, _, body)
        | LetPrim(v, _, _, body)
        | LetLoad(v, _, _, body)
        | LetPtrAdd(v, _, _, body)
        | LetHeapLoad(v, _, _, _, body)
        | LetAllocPtr(v, body)
        | LetFuncAddr(v, _, body)
        | LetJsArgCount(v, body)
        | LetJsArgsBase(v, body)
        | LetJsPropGet(v, _, _, body)
        | LetJsPropGetDyn(v, _, _, body)
        | LetJsArrayGet(v, _, _, body)
        | LetJsNewArray(v, _, body)
        | LetFSharpPackedAggregate(v, _, _, body)
        | LetJsNewObject(v, _, body)
        | LetICGet(v, _, _, _, body)
        | Call(v, _, _, body)
        | CallIndirect(v, _, _, body)
        | CallDirect(v, _, _, body)
        | JsCall(v, _, _, _, body)
        | JsCallIndirect(v, _, _, _, body) ->
            collectAssigned (Set.add v assigned) body
        | Store(_, _, _, body)
        | HeapStore(_, _, _, _, body)
        | SetAllocPtr(_, body)
        | JsPropSet(_, _, _, body)
        | JsPropSetDyn(_, _, _, body)
        | JsArraySet(_, _, _, body)
        | PushCatch(_, body)
        | PopCatch body
        | Label(_, body) ->
            collectAssigned assigned body
        | PushCatchFrame(_, _, body, afterBody)
        | Loop(_, _, _, body, afterBody)
        | CaseJsBool(_, body, afterBody)
        | CaseRawBool(_, body, afterBody) ->
            collectAssigned (collectAssigned assigned body) afterBody
        | MultiLabel blocks ->
            blocks |> List.fold (fun acc (_, _, body) -> collectAssigned acc body) assigned
        | LowIR.Return _
        | LowIR.Goto _
        | LowIR.GotoArgs _
        | LowIR.Throw _
        | LowIR.ThrowWithUnwind _ ->
            assigned

    /// Parameters of every join label in `expr`, by label name.
    let collectLabelParams (expr: Expr) =
        let found = System.Collections.Generic.Dictionary<string, VReg list>(System.StringComparer.Ordinal)
        let work = System.Collections.Generic.Stack<Expr>()
        work.Push expr
        while work.Count > 0 do
            match work.Pop() with
            | LetAtom(_, _, b) | LetPrim(_, _, _, b) | LetLoad(_, _, _, b) | LetPtrAdd(_, _, _, b)
            | LetHeapLoad(_, _, _, _, b) | LetAllocPtr(_, b) | LetFuncAddr(_, _, b) | LetJsArgCount(_, b)
            | LetJsArgsBase(_, b) | LetJsPropGet(_, _, _, b) | LetJsPropGetDyn(_, _, _, b) | LetJsArrayGet(_, _, _, b)
            | LetJsNewArray(_, _, b) | LetFSharpPackedAggregate(_, _, _, b) | LetJsNewObject(_, _, b)
            | LetICGet(_, _, _, _, b) | Call(_, _, _, b) | CallIndirect(_, _, _, b) | CallDirect(_, _, _, b)
            | JsCall(_, _, _, _, b) | JsCallIndirect(_, _, _, _, b)
            | Store(_, _, _, b) | HeapStore(_, _, _, _, b) | SetAllocPtr(_, b)
            | JsPropSet(_, _, _, b) | JsPropSetDyn(_, _, _, b) | JsArraySet(_, _, _, b)
            | PushCatch(_, b) | PopCatch b | Label(_, b) -> work.Push b
            | PushCatchFrame(_, _, a, b) | Loop(_, _, _, a, b) | CaseJsBool(_, a, b) | CaseRawBool(_, a, b) ->
                work.Push a; work.Push b
            | MultiLabel blocks ->
                for (name, pars, body) in blocks do
                    if not pars.IsEmpty then found.[name] <- pars
                    work.Push body
            | LowIR.Return _ | LowIR.Goto _ | LowIR.GotoArgs _ | LowIR.Throw _ | LowIR.ThrowWithUnwind _ -> ()
        found

    let initialParamRoots (func: FunDef) =
        let rootByConvention = jsCallConvention && not func.DirectCallAbi
        let declared =
            if jsCallConvention then Set.empty
            else
                match declaredBuiltinParamRoots.TryGetValue (builtinNameOfFunction func.Name) with
                | true, indexes -> indexes
                | false, _ -> Set.empty
        Array.init func.Params (fun i -> rootByConvention || Set.contains i declared)

    let cloneMask (mask: bool array) = Array.copy mask

    let mergeMaskInto (target: bool array) (source: bool array) =
        let mutable changed = false
        let n = min target.Length source.Length
        for i = 0 to n - 1 do
            if source.[i] && not target.[i] then
                target.[i] <- true
                changed <- true
        changed

    let getParamMask (knownParams: Map<string, bool array>) (func: FunDef) =
        Map.tryFind func.Name knownParams
        |> Option.map cloneMask
        |> Option.defaultWith (fun () -> initialParamRoots func)

    let primitiveRootArgMask (prim: Primop) (argCount: int) =
        let none () = Array.create argCount false
        match prim with
        | LowBuiltin name when LowIR.isFSharpAggregateAllocationConstructorName name ->
            fsharpAggregateOperandRoots name argCount
        | LowBuiltin name ->
            let mask = BuiltinMetadata.builtinRootArgMask name argCount
            match externalBuiltinParamRoots.TryGetValue name with
            | true, recorded -> Array.init argCount (fun i -> mask.[i] || (i < recorded.Length && recorded.[i]))
            | false, _ -> mask
        | LowJsOp _ ->
            Array.create argCount true
        | _ ->
            none()

    let analyzeExpr (knownParams: Map<string, bool array>) (knownReturns: Map<string, bool>) (funcOpt: FunDef option) (expr: Expr) =
        let vregRoots = System.Collections.Generic.Dictionary<VReg, bool>()
        match funcOpt with
        | Some func ->
            let paramRoots = getParamMask knownParams func
            for i = 0 to (min func.Params paramRoots.Length) - 1 do
                vregRoots.[i] <- paramRoots.[i]
        | None -> ()
        // References by use: roots whatever defines them (`assign` only ever adds).
        (match Map.tryFind (match funcOpt with Some func -> func.Name | None -> "<main>") knownRefs with
         | Some refs -> for v in refs do vregRoots.[v] <- true
         | None -> ())

        let assigned = collectAssigned Set.empty expr
        let labelParams = collectLabelParams expr
        /// Vregs that certainly hold a JS value: references by use, 32-bit loads, the
        /// result of a local function known to return one, and copies / joins of those.
        let certain = System.Collections.Generic.HashSet<VReg>()
        (match Map.tryFind (match funcOpt with Some func -> func.Name | None -> "<main>") knownRefs with
         | Some refs -> for v in refs do certain.Add v |> ignore
         | None -> ())
        let observedParamRoots = System.Collections.Generic.Dictionary<string, bool array>()
        let atomRoot =
            function
            | Lit _ -> false
            | Vreg vr ->
                match vregRoots.TryGetValue vr with
                | true, isRoot -> isRoot
                | false, _ -> not (Set.contains vr assigned)

        let assign v isRoot =
            match vregRoots.TryGetValue v with
            | true, old ->
                let merged = old || isRoot
                if old = merged then
                    false
                else
                    vregRoots.[v] <- merged
                    true
            | false, _ ->
                vregRoots.[v] <- isRoot
                true

        let observedMaskFor (func: FunDef) =
            match observedParamRoots.TryGetValue func.Name with
            | true, mask -> mask
            | false, _ ->
                let mask = Array.zeroCreate<bool> func.Params
                observedParamRoots.[func.Name] <- mask
                mask

        let markAtomRoot (atom: Atom) =
            match atom with
            | Lit _ -> false
            | Vreg vr -> assign vr true

        let markAtomsRequiredByMask (mask: bool array) (args: Atom list) =
            let mutable changed = false
            let n = min mask.Length args.Length
            for i = 0 to n - 1 do
                if mask.[i] && markAtomRoot args.[i] then
                    changed <- true
            changed

        let markAtomsRoot (args: Atom list) =
            let mutable changed = false
            for arg in args do
                if markAtomRoot arg then
                    changed <- true
            changed

        let markKnownCalleeRequiredArgs (funcName: string) (args: Atom list) =
            match Map.tryFind funcName functionsByName with
            | Some callee ->
                markAtomsRequiredByMask (getParamMask knownParams callee) args
            | None ->
                false

        let markPrimitiveRequiredArgs (prim: Primop) (args: Atom list) =
            markAtomsRequiredByMask (primitiveRootArgMask prim args.Length) args

        let recordCallParamRoots funcName (args: Atom list) =
            match Map.tryFind funcName functionsByName with
            | Some callee ->
                let mask = observedMaskFor callee
                let n = min mask.Length args.Length
                for i = 0 to n - 1 do
                    if atomRoot args.[i] then
                        mask.[i] <- true
            | None -> ()

        let callReturnRoot funcName =
            match Map.tryFind funcName functionsByName with
            | Some _ -> Map.tryFind funcName knownReturns |> Option.defaultValue false
            | None -> true

        let mutable returnsRoot = false

        let rec scan expr =
            match expr with
            | LetAtom(v, atom, body) ->
                let changed = assign v (atomRoot atom)
                let certainChanged = (match atom with Vreg a when certain.Contains a -> certain.Add v | _ -> false)
                scan body || changed || certainChanged
            | LetPrim(v, prim, args, body) ->
                let argsChanged = markPrimitiveRequiredArgs prim args
                let changed = assign v (classifyPrimResultStatic prim)
                scan body || changed || argsChanged
            | LetAllocPtr(v, body)
            | LetPtrAdd(v, _, _, body)
            | LetFuncAddr(v, _, body)
            | LetJsArgCount(v, body)
            | LetJsArgsBase(v, body) ->
                let changed = assign v false
                scan body || changed
            | LetLoad(v, width, _, body)
            | LetHeapLoad(v, width, _, _, body) ->
                let changed = assign v (width = W32)
                let certainChanged = width = W32 && certain.Add v
                scan body || changed || certainChanged
            | LetJsPropGet(v, _, _, body)
            | LetJsPropGetDyn(v, _, _, body)
            | LetJsArrayGet(v, _, _, body)
            | LetICGet(v, _, _, _, body) ->
                let changed = assign v true
                scan body || changed
            | LetJsNewArray(v, elems, body) ->
                let argsChanged = markAtomsRoot elems
                let changed = assign v true
                scan body || changed || argsChanged
            | LetFSharpPackedAggregate(v, ctorName, elems, body) ->
                let argsChanged = markAtomsRequiredByMask (fsharpAggregateOperandRoots ctorName elems.Length) elems
                let changed = assign v true
                scan body || changed || argsChanged
            | LetJsNewObject(v, props, body) ->
                let argsChanged = props |> List.map snd |> markAtomsRoot
                let changed = assign v true
                scan body || changed || argsChanged
            | Call(v, name, args, body) ->
                let argsChanged = markKnownCalleeRequiredArgs name args
                recordCallParamRoots name args
                let isRoot = callReturnRoot name
                let changed = assign v isRoot
                let certainChanged = isRoot && Map.containsKey name functionsByName && certain.Add v
                scan body || changed || argsChanged || certainChanged
            | CallIndirect(v, _, _, body)
            | CallDirect(v, _, _, body)
            | JsCallIndirect(v, _, _, _, body) ->
                let changed = assign v true
                scan body || changed
            | JsCall(v, name, thisArg, args, body) ->
                let calleeArgs =
                    match Map.tryFind name functionsByName with
                    | Some callee when callee.ThisParam -> thisArg :: args
                    | Some _ -> args
                    | None -> args
                let argsChanged = markKnownCalleeRequiredArgs name calleeArgs
                recordCallParamRoots name calleeArgs
                let isRoot = callReturnRoot name
                let changed = assign v isRoot
                scan body || changed || argsChanged
            | Store(_, _, _, body)
            | HeapStore(_, _, _, _, body)
            | SetAllocPtr(_, body)
            | JsPropSet(_, _, _, body)
            | JsPropSetDyn(_, _, _, body)
            | JsArraySet(_, _, _, body)
            | PushCatch(_, body)
            | PopCatch body
            | Label(_, body) ->
                scan body
            | PushCatchFrame(_, _, body, afterBody)
            | CaseJsBool(_, body, afterBody)
            | CaseRawBool(_, body, afterBody) ->
                let changedBody = scan body
                let changedAfter = scan afterBody
                changedBody || changedAfter
            | Loop(loopVars, initValues, _, body, afterBody) ->
                let initChanged =
                    (loopVars, initValues)
                    ||> List.zip
                    |> List.exists (fun (v, atom) -> assign v (atomRoot atom))
                let changedBody = scan body
                let changedAfter = scan afterBody
                initChanged || changedBody || changedAfter
            | MultiLabel blocks ->
                let mutable anyChanged = false
                for (_, _, body) in blocks do
                    if scan body then
                        anyChanged <- true
                anyChanged
            | LowIR.Return atom ->
                let isRoot = atomRoot atom
                let changed = isRoot && not returnsRoot
                returnsRoot <- returnsRoot || isRoot
                changed
            | LowIR.GotoArgs(name, args) ->
                // A join parameter holds what flows into it. (It used to have no fact
                // at all, so codegen treated every `if c then a else b` result and every
                // `let mutable` updated in a loop as a non-root: a getter read into
                // `foundValue` inside the shape scan of getOwnPropertyDescriptor went
                // stale at the allocation of the descriptor object.)
                // Only what is certainly a JS value flows on (`certain`): a call result
                // of unknown kind is a root where it is bound, but a join that may also
                // carry a 64-bit integer (flags, a hash) must not become one.
                match labelParams.TryGetValue name with
                | true, pars ->
                    let mutable anyChanged = false
                    for (par, arg) in List.zip (List.truncate args.Length pars) (List.truncate pars.Length args) do
                        match arg with
                        | Vreg a when certain.Contains a ->
                            if certain.Add par then anyChanged <- true
                            if assign par true then anyChanged <- true
                        | _ -> ()
                    anyChanged
                | false, _ -> false
            | LowIR.Goto _
            | LowIR.Throw _
            | LowIR.ThrowWithUnwind _ ->
                false

        let mutable changed = true
        let mutable guard = 0
        while changed && guard < 32 do
            changed <- scan expr
            guard <- guard + 1
        let observed =
            observedParamRoots
            |> Seq.map (fun kv -> kv.Key, kv.Value)
            |> Map.ofSeq
        let localParamRoots =
            match funcOpt with
            | Some func ->
                Array.init func.Params (fun i ->
                    match vregRoots.TryGetValue i with
                    | true, isRoot -> isRoot
                    | false, _ -> false)
                |> Some
            | None ->
                None
        let localVRegRoots =
            vregRoots
            |> Seq.choose (fun kv -> if kv.Value then Some kv.Key else None)
            |> Set.ofSeq
        returnsRoot, localParamRoots, observed, localVRegRoots

    let mutable paramRoots =
        functionsByName
        |> Map.map (fun _ func -> initialParamRoots func)

    let mutable returnRoots =
        functionsByName
        |> Map.map (fun _ _ -> false)

    let mutable changed = true
    let mutable guard = 0
    while changed && guard < 32 do
        changed <- false
        let nextParamRoots = paramRoots |> Map.map (fun _ mask -> cloneMask mask)
        let nextReturnRoots = System.Collections.Generic.Dictionary<string, bool>()
        for KeyValue(name, isRoot) in returnRoots do
            nextReturnRoots.[name] <- isRoot

        let mergeObserved (observed: Map<string, bool array>) =
            for KeyValue(name, mask) in observed do
                match Map.tryFind name nextParamRoots with
                | Some target ->
                    if mergeMaskInto target mask then
                        changed <- true
                | None -> ()

        for func in prog.Functions do
            let inferredReturn, inferredParams, observed, _ = analyzeExpr paramRoots returnRoots (Some func) func.Body
            let oldReturn = Map.tryFind func.Name returnRoots |> Option.defaultValue false
            let newReturn = oldReturn || inferredReturn
            nextReturnRoots.[func.Name] <- newReturn
            if newReturn <> oldReturn then
                changed <- true
            match inferredParams, Map.tryFind func.Name nextParamRoots with
            | Some mask, Some target ->
                if mergeMaskInto target mask then
                    changed <- true
            | _ -> ()
            mergeObserved observed

        let _, _, mainObserved, _ = analyzeExpr paramRoots returnRoots None prog.Main
        mergeObserved mainObserved

        paramRoots <- nextParamRoots
        returnRoots <- nextReturnRoots |> Seq.map (fun kv -> kv.Key, kv.Value) |> Map.ofSeq
        guard <- guard + 1

    let functionVRegRoots =
        prog.Functions
        |> List.map (fun func ->
            let _, _, _, roots = analyzeExpr paramRoots returnRoots (Some func) func.Body
            func.Name, roots)
        |> Map.ofList

    let _, _, _, mainVRegRoots = analyzeExpr paramRoots returnRoots None prog.Main

    let info =
        { FunctionParamRoots = paramRoots
          FunctionReturnRoots = returnRoots
          FunctionVRegRoots = functionVRegRoots
          MainVRegRoots = mainVRegRoots }

    // Later compilation units call these functions as builtins, by name.
    if not jsCallConvention then
        for KeyValue(name, mask) in paramRoots do
            if mask |> Array.exists id then externalBuiltinParamRoots.[builtinNameOfFunction name] <- Array.copy mask

    match System.Environment.GetEnvironmentVariable("JS_CODEGEN_RETURN_ROOT_TRACE") with
    | null | "" -> ()
    | filter ->
        let shown =
            info.FunctionReturnRoots
            |> Map.toList
            |> List.filter (fun (name, _) -> filter = "1" || name.Contains(filter))
        if shown.Length > 0 then
            eprintfn "[return-root] functions=%d filter=%s" shown.Length filter
            for name, isRoot in shown do
                eprintfn "  %s -> %b" name isRoot
    match System.Environment.GetEnvironmentVariable("JS_CODEGEN_PARAM_ROOT_TRACE") with
    | null | "" -> ()
    | filter ->
        let shown =
            info.FunctionParamRoots
            |> Map.toList
            |> List.filter (fun (name, _) -> filter = "1" || name.Contains(filter))
        if shown.Length > 0 then
            eprintfn "[param-root] functions=%d filter=%s" shown.Length filter
            for name, mask in shown do
                let roots =
                    mask
                    |> Array.mapi (fun i isRoot -> if isRoot then Some i else None)
                    |> Array.choose id
                eprintfn "  %s -> %A" name roots
    info

let private primHasOnlyDummyResult =
    function
    | LowBuiltin name -> BuiltinMetadata.hasOnlyDummyResult name
    | _ -> false

let private saveEntryExnChain (ctx: AllocCtx) : S =
    match ctx.ExnChainSlot with
    | Some slot ->
        seqList [
            loadContextField Reg.RDX 112
            storeRegToStackSlot slot Reg.RDX
        ]
    | None -> Nil

let private restoreEntryExnChain (ctx: AllocCtx) : S =
    match ctx.ExnChainSlot with
    | Some slot ->
        seqList [
            loadStackSlotToReg slot Reg.RDX
            storeContextField 112 Reg.RDX
        ]
    | None -> Nil

let private exnChainSlotPruningEnabled () =
    System.Environment.GetEnvironmentVariable("JS_CODEGEN_PRUNE_EXN_CHAIN_SLOT") <> "0"

let rec private mutatesExceptionChain expr =
    match expr with
    | PushCatch _
    | PopCatch _
    | PushCatchFrame _ ->
        true
    | LetAtom(_, _, body)
    | LetPrim(_, _, _, body)
    | LetLoad(_, _, _, body)
    | Store(_, _, _, body)
    | LetPtrAdd(_, _, _, body)
    | LetHeapLoad(_, _, _, _, body)
    | HeapStore(_, _, _, _, body)
    | LetAllocPtr(_, body)
    | SetAllocPtr(_, body)
    | LetFuncAddr(_, _, body)
    | LetJsArgCount(_, body)
    | LetJsArgsBase(_, body)
    | LetICGet(_, _, _, _, body)
    | Call(_, _, _, body)
    | CallIndirect(_, _, _, body)
    | CallDirect(_, _, _, body)
    | JsCall(_, _, _, _, body)
    | JsCallIndirect(_, _, _, _, body)
    | Label(_, body)
    | LetJsPropGet(_, _, _, body)
    | LetJsPropGetDyn(_, _, _, body)
    | JsPropSet(_, _, _, body)
    | JsPropSetDyn(_, _, _, body)
    | LetJsArrayGet(_, _, _, body)
    | JsArraySet(_, _, _, body)
    | LetJsNewArray(_, _, body)
    | LetFSharpPackedAggregate(_, _, _, body)
    | LetJsNewObject(_, _, body) ->
        mutatesExceptionChain body
    | CaseJsBool(_, thn, els)
    | CaseRawBool(_, thn, els)
    | Loop(_, _, _, thn, els) ->
        mutatesExceptionChain thn || mutatesExceptionChain els
    | MultiLabel blocks ->
        blocks |> List.exists (fun (_, _, body) -> mutatesExceptionChain body)
    | LowIR.Return _
    | LowIR.Goto _
    | LowIR.GotoArgs _
    | Throw _
    | ThrowWithUnwind _ ->
        false

let private exnChainSlotFor initialStackOffset expr =
    if exnChainSlotPruningEnabled() && not (mutatesExceptionChain expr) then
        None
    else
        Some initialStackOffset

let private stackOffsetAfterReservedSlots initialStackOffset exnChainSlot =
    match exnChainSlot with
    | Some _ -> initialStackOffset - 8
    | None -> initialStackOffset

let rec private collectLabelsInExpr (expr: Expr) : Set<string> =
    let inline union2 a b = Set.union a b
    match expr with
    | Label(name, body) ->
        Set.add name (collectLabelsInExpr body)
    | MultiLabel blocks ->
        let names = blocks |> List.map (fun (name, _, _) -> name) |> Set.ofList
        blocks
        |> List.fold (fun acc (_, _, body) -> union2 acc (collectLabelsInExpr body)) names
    | CaseJsBool(_, thn, els)
    | CaseRawBool(_, thn, els) ->
        union2 (collectLabelsInExpr thn) (collectLabelsInExpr els)
    | Loop(_, _, _, body, after) ->
        union2 (collectLabelsInExpr body) (collectLabelsInExpr after)
    | PushCatchFrame(_, _, body, afterBody) ->
        union2 (collectLabelsInExpr body) (collectLabelsInExpr afterBody)
    | LetAtom(_, _, b) | LetPrim(_, _, _, b) | LetLoad(_, _, _, b) | Store(_, _, _, b)
    | LetPtrAdd(_, _, _, b) | LetHeapLoad(_, _, _, _, b) | HeapStore(_, _, _, _, b)
    | LetAllocPtr(_, b) | SetAllocPtr(_, b)
    | LetJsArgCount(_, b) | LetJsArgsBase(_, b)
    | LetJsPropGet(_, _, _, b) | LetJsPropGetDyn(_, _, _, b)
    | JsPropSet(_, _, _, b) | JsPropSetDyn(_, _, _, b)
    | LetJsArrayGet(_, _, _, b) | JsArraySet(_, _, _, b)
    | LetJsNewArray(_, _, b) | LetFSharpPackedAggregate(_, _, _, b)
    | LetJsNewObject(_, _, b)
    | LetICGet(_, _, _, _, b)
    | Call(_, _, _, b) | CallIndirect(_, _, _, b) | CallDirect(_, _, _, b)
    | JsCall(_, _, _, _, b) | JsCallIndirect(_, _, _, _, b)
    | PushCatch(_, b) | PopCatch(b) | LetFuncAddr(_, _, b) ->
        collectLabelsInExpr b
    | Js.IR.LowIR.Return _ | Js.IR.LowIR.Goto _ | Js.IR.LowIR.GotoArgs _ | Throw _ | ThrowWithUnwind _ ->
        Set.empty

/// JS_GC_ARGS_AREA_FRAME=0 switches the argument-area root frame off (to demonstrate
/// what it fixes: `[0].concat(a, b, c)` reads b and c from the caller-pushed area
/// after appending a has collected - conformance case
/// varargs-builtin-reads-arguments-after-a-collection).
let private argsAreaRootFrameEnabled =
    lazy (System.Environment.GetEnvironmentVariable "JS_GC_ARGS_AREA_FRAME" <> "0")

/// True if the body reads the caller-pushed JS argument area (see AllocCtx.JsArgsAreaRoot).
let private exprReadsJsArgsArea (expr: Expr) : bool =
    let mutable found = false
    let work = System.Collections.Generic.Stack<Expr>()
    work.Push expr
    while not found && work.Count > 0 do
        match work.Pop() with
        | LetJsArgsBase _ -> found <- true
        | Label(_, body) -> work.Push body
        | MultiLabel blocks -> for (_, _, body) in blocks do work.Push body
        | CaseJsBool(_, thn, els)
        | CaseRawBool(_, thn, els) -> work.Push thn; work.Push els
        | Loop(_, _, _, body, after) -> work.Push body; work.Push after
        | PushCatchFrame(_, _, body, afterBody) -> work.Push body; work.Push afterBody
        | LetAtom(_, _, b) | LetPrim(_, _, _, b) | LetLoad(_, _, _, b) | Store(_, _, _, b)
        | LetPtrAdd(_, _, _, b) | LetHeapLoad(_, _, _, _, b) | HeapStore(_, _, _, _, b)
        | LetAllocPtr(_, b) | SetAllocPtr(_, b)
        | LetJsArgCount(_, b)
        | LetJsPropGet(_, _, _, b) | LetJsPropGetDyn(_, _, _, b)
        | JsPropSet(_, _, _, b) | JsPropSetDyn(_, _, _, b)
        | LetJsArrayGet(_, _, _, b) | JsArraySet(_, _, _, b)
        | LetJsNewArray(_, _, b) | LetFSharpPackedAggregate(_, _, _, b)
        | LetJsNewObject(_, _, b)
        | LetICGet(_, _, _, _, b)
        | Call(_, _, _, b) | CallIndirect(_, _, _, b) | CallDirect(_, _, _, b)
        | JsCall(_, _, _, _, b) | JsCallIndirect(_, _, _, _, b)
        | PushCatch(_, b) | PopCatch(b) | LetFuncAddr(_, _, b) -> work.Push b
        | Js.IR.LowIR.Return _ | Js.IR.LowIR.Goto _ | Js.IR.LowIR.GotoArgs _ | Throw _ | ThrowWithUnwind _ -> ()
    found

let private computeLabelRefCounts (expr: Expr) : Map<string, int> =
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
        | LetFuncAddr(_, _, body)
        | LetJsArgCount(_, body)
        | LetJsArgsBase(_, body)
        | LetICGet(_, _, _, _, body)
        | Call(_, _, _, body)
        | CallIndirect(_, _, _, body)
        | CallDirect(_, _, _, body)
        | JsCall(_, _, _, _, body)
        | JsCallIndirect(_, _, _, _, body)
        | Label(_, body)
        | PopCatch body
        | LetJsPropGet(_, _, _, body)
        | LetJsPropGetDyn(_, _, _, body)
        | JsPropSet(_, _, _, body)
        | JsPropSetDyn(_, _, _, body)
        | LetJsArrayGet(_, _, _, body)
        | JsArraySet(_, _, _, body)
        | LetJsNewArray(_, _, body)
        | LetFSharpPackedAggregate(_, _, _, body)
        | LetJsNewObject(_, _, body) ->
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
        | CaseJsBool(_, thn, els)
        | CaseRawBool(_, thn, els) ->
            work.Push els
            work.Push thn
        | MultiLabel blocks ->
            blocks |> List.iter (fun (_, _, body) -> work.Push body)
        | Loop(_, _, _, body, after) ->
            work.Push after
            work.Push body
        | Return _
        | ThrowWithUnwind _ ->
            ()

    counts
    |> Seq.map (fun kvp -> kvp.Key, kvp.Value)
    |> Map.ofSeq

let private labelRefCount (ctx: AllocCtx) name =
    Map.tryFind name ctx.LabelRefCounts |> Option.defaultValue 0

let private inlineUnreferencedMultiLabelEntryEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_CODEGEN_INLINE_MULTILABEL_ENTRY") with
    | "0" | "false" | "FALSE" -> false
    | _ -> true

let private atomUses (atom: Atom) : Set<VReg> =
    match atom with
    | Lit _ -> Set.empty
    | Vreg vr -> Set.singleton vr

let private atomsUse (atoms: Atom list) : Set<VReg> =
    atoms |> List.fold (fun acc atom -> Set.union acc (atomUses atom)) Set.empty

let rec private freeVRegsWithLabelsCached
    (cache: System.Collections.Generic.Dictionary<Expr, Set<VReg>>)
    (labelLiveIns: Map<string, Set<VReg>>)
    (expr: Expr)
    : Set<VReg> =
    match cache.TryGetValue expr with
    | true, live -> live
    | false, _ ->
        let live =
            match expr with
            | LetAtom(v, a, b) ->
                Set.union (atomUses a) (Set.remove v (freeVRegsWithLabelsCached cache labelLiveIns b))
            | LetPrim(v, _, args, b) ->
                Set.union (atomsUse args) (Set.remove v (freeVRegsWithLabelsCached cache labelLiveIns b))
            | CaseJsBool(cond, thn, els)
            | CaseRawBool(cond, thn, els) ->
                Set.union (atomUses cond) (Set.union (freeVRegsWithLabelsCached cache labelLiveIns thn) (freeVRegsWithLabelsCached cache labelLiveIns els))
            | Js.IR.LowIR.Return a ->
                atomUses a
            | Label(_, body) ->
                freeVRegsWithLabelsCached cache labelLiveIns body
            | Js.IR.LowIR.Goto name ->
                Map.tryFind name labelLiveIns |> Option.defaultValue Set.empty
            | Js.IR.LowIR.GotoArgs(name, args) ->
                Set.union (atomsUse args) (Map.tryFind name labelLiveIns |> Option.defaultValue Set.empty)
            | MultiLabel blocks ->
                blocks
                |> List.fold (fun acc (_, pars, body) ->
                    Set.union acc (Set.difference (freeVRegsWithLabelsCached cache labelLiveIns body) (Set.ofList pars))) Set.empty
            | Loop(loopVars, initValues, condition, body, after) ->
                let loopBound = Set.ofList loopVars
                Set.unionMany [
                    atomsUse initValues
                    atomUses condition
                    Set.difference (freeVRegsWithLabelsCached cache labelLiveIns body) loopBound
                    freeVRegsWithLabelsCached cache labelLiveIns after
                ]
            | CallDirect(v, _, args, b) ->
                Set.union (atomsUse args) (Set.remove v (freeVRegsWithLabelsCached cache labelLiveIns b))
            | Call(v, _, args, b) ->
                Set.union (atomsUse args) (Set.remove v (freeVRegsWithLabelsCached cache labelLiveIns b))
            | CallIndirect(v, addr, args, b) ->
                Set.unionMany [atomUses addr; atomsUse args; Set.remove v (freeVRegsWithLabelsCached cache labelLiveIns b)]
            | JsCall(v, _, thisArg, args, b) ->
                Set.unionMany [atomUses thisArg; atomsUse args; Set.remove v (freeVRegsWithLabelsCached cache labelLiveIns b)]
            | JsCallIndirect(v, addr, thisArg, args, b) ->
                Set.unionMany [atomUses addr; atomUses thisArg; atomsUse args; Set.remove v (freeVRegsWithLabelsCached cache labelLiveIns b)]
            | LetAllocPtr(v, b) ->
                Set.remove v (freeVRegsWithLabelsCached cache labelLiveIns b)
            | SetAllocPtr(a, b) ->
                Set.union (atomUses a) (freeVRegsWithLabelsCached cache labelLiveIns b)
            | LetLoad(v, _, ptr, b) ->
                Set.union (atomUses ptr) (Set.remove v (freeVRegsWithLabelsCached cache labelLiveIns b))
            | Store(_, ptr, value, b) ->
                Set.unionMany [atomUses ptr; atomUses value; freeVRegsWithLabelsCached cache labelLiveIns b]
            | LetPtrAdd(v, ptr, offset, b) ->
                Set.unionMany [atomUses ptr; atomUses offset; Set.remove v (freeVRegsWithLabelsCached cache labelLiveIns b)]
            | LetHeapLoad(v, _, ptr, _, b) ->
                Set.union (atomUses ptr) (Set.remove v (freeVRegsWithLabelsCached cache labelLiveIns b))
            | HeapStore(_, ptr, _, value, b) ->
                Set.unionMany [atomUses ptr; atomUses value; freeVRegsWithLabelsCached cache labelLiveIns b]
            | LetICGet(v, obj, _, _, b) ->
                Set.union (atomUses obj) (Set.remove v (freeVRegsWithLabelsCached cache labelLiveIns b))
            | LetFuncAddr(v, _, b)
            | LetJsArgCount(v, b)
            | LetJsArgsBase(v, b) ->
                Set.remove v (freeVRegsWithLabelsCached cache labelLiveIns b)
            | Throw(_, value) ->
                atomUses value
            | PushCatchFrame(ctxAddr, _, body, afterBody) ->
                Set.unionMany [atomUses ctxAddr; freeVRegsWithLabelsCached cache labelLiveIns body; freeVRegsWithLabelsCached cache labelLiveIns afterBody]
            | PushCatch(_, b)
            | PopCatch(b) ->
                freeVRegsWithLabelsCached cache labelLiveIns b
            | ThrowWithUnwind(ctxAddr, value) ->
                Set.union (atomUses ctxAddr) (atomUses value)
            | LetJsPropGet(v, obj, _, b) ->
                Set.union (atomUses obj) (Set.remove v (freeVRegsWithLabelsCached cache labelLiveIns b))
            | LetJsPropGetDyn(v, obj, key, b)
            | LetJsArrayGet(v, obj, key, b) ->
                Set.unionMany [atomUses obj; atomUses key; Set.remove v (freeVRegsWithLabelsCached cache labelLiveIns b)]
            | JsPropSet(obj, _, value, b) ->
                Set.unionMany [atomUses obj; atomUses value; freeVRegsWithLabelsCached cache labelLiveIns b]
            | JsPropSetDyn(obj, key, value, b)
            | JsArraySet(obj, key, value, b) ->
                Set.unionMany [atomUses obj; atomUses key; atomUses value; freeVRegsWithLabelsCached cache labelLiveIns b]
            | LetJsNewArray(v, elems, b) ->
                Set.union (atomsUse elems) (Set.remove v (freeVRegsWithLabelsCached cache labelLiveIns b))
            | LetFSharpPackedAggregate(v, _, elems, b) ->
                Set.union (atomsUse elems) (Set.remove v (freeVRegsWithLabelsCached cache labelLiveIns b))
            | LetJsNewObject(v, props, b) ->
                let propFree = props |> List.fold (fun acc (_, value) -> Set.union acc (atomUses value)) Set.empty
                Set.union propFree (Set.remove v (freeVRegsWithLabelsCached cache labelLiveIns b))
        cache.[expr] <- live
        live

let rec private freeVRegsCached (ctx: AllocCtx) (expr: Expr) : Set<VReg> =
    match ctx.FreeVRegsCache.TryGetValue expr with
    | true, live -> live
    | false, _ ->
        let live =
            match expr with
            | LetAtom(v, a, b) ->
                Set.union (atomUses a) (Set.remove v (freeVRegsCached ctx b))
            | LetPrim(v, _, args, b) ->
                Set.union (atomsUse args) (Set.remove v (freeVRegsCached ctx b))
            | CaseJsBool(cond, thn, els)
            | CaseRawBool(cond, thn, els) ->
                Set.union (atomUses cond) (Set.union (freeVRegsCached ctx thn) (freeVRegsCached ctx els))
            | Js.IR.LowIR.Return a ->
                atomUses a
            | Label(_, body) ->
                freeVRegsCached ctx body
            | Js.IR.LowIR.Goto name ->
                Map.tryFind name ctx.LabelLiveIns |> Option.defaultValue Set.empty
            | Js.IR.LowIR.GotoArgs(name, args) ->
                Set.union (atomsUse args) (Map.tryFind name ctx.LabelLiveIns |> Option.defaultValue Set.empty)
            | MultiLabel blocks ->
                blocks
                |> List.fold (fun acc (_, pars, body) ->
                    Set.union acc (Set.difference (freeVRegsCached ctx body) (Set.ofList pars))) Set.empty
            | Loop(loopVars, initValues, condition, body, after) ->
                let loopBound = Set.ofList loopVars
                Set.unionMany [
                    atomsUse initValues
                    atomUses condition
                    Set.difference (freeVRegsCached ctx body) loopBound
                    freeVRegsCached ctx after
                ]
            | CallDirect(v, _, args, b)
            | Call(v, _, args, b) ->
                Set.union (atomsUse args) (Set.remove v (freeVRegsCached ctx b))
            | CallIndirect(v, addr, args, b) ->
                Set.unionMany [atomUses addr; atomsUse args; Set.remove v (freeVRegsCached ctx b)]
            | JsCall(v, _, thisArg, args, b) ->
                Set.unionMany [atomUses thisArg; atomsUse args; Set.remove v (freeVRegsCached ctx b)]
            | JsCallIndirect(v, addr, thisArg, args, b) ->
                Set.unionMany [atomUses addr; atomUses thisArg; atomsUse args; Set.remove v (freeVRegsCached ctx b)]
            | LetAllocPtr(v, b) ->
                Set.remove v (freeVRegsCached ctx b)
            | SetAllocPtr(a, b) ->
                Set.union (atomUses a) (freeVRegsCached ctx b)
            | LetLoad(v, _, ptr, b) ->
                Set.union (atomUses ptr) (Set.remove v (freeVRegsCached ctx b))
            | Store(_, ptr, value, b) ->
                Set.unionMany [atomUses ptr; atomUses value; freeVRegsCached ctx b]
            | LetPtrAdd(v, ptr, offset, b) ->
                Set.unionMany [atomUses ptr; atomUses offset; Set.remove v (freeVRegsCached ctx b)]
            | LetHeapLoad(v, _, ptr, _, b) ->
                Set.union (atomUses ptr) (Set.remove v (freeVRegsCached ctx b))
            | HeapStore(_, ptr, _, value, b) ->
                Set.unionMany [atomUses ptr; atomUses value; freeVRegsCached ctx b]
            | LetICGet(v, obj, _, _, b) ->
                Set.union (atomUses obj) (Set.remove v (freeVRegsCached ctx b))
            | LetFuncAddr(v, _, b)
            | LetJsArgCount(v, b)
            | LetJsArgsBase(v, b) ->
                Set.remove v (freeVRegsCached ctx b)
            | Throw(_, value) ->
                atomUses value
            | PushCatchFrame(ctxAddr, _, body, afterBody) ->
                Set.unionMany [atomUses ctxAddr; freeVRegsCached ctx body; freeVRegsCached ctx afterBody]
            | PushCatch(_, b)
            | PopCatch(b) ->
                freeVRegsCached ctx b
            | ThrowWithUnwind(ctxAddr, value) ->
                Set.union (atomUses ctxAddr) (atomUses value)
            | LetJsPropGet(v, obj, _, b) ->
                Set.union (atomUses obj) (Set.remove v (freeVRegsCached ctx b))
            | LetJsPropGetDyn(v, obj, key, b)
            | LetJsArrayGet(v, obj, key, b) ->
                Set.unionMany [atomUses obj; atomUses key; Set.remove v (freeVRegsCached ctx b)]
            | JsPropSet(obj, _, value, b) ->
                Set.unionMany [atomUses obj; atomUses value; freeVRegsCached ctx b]
            | JsPropSetDyn(obj, key, value, b)
            | JsArraySet(obj, key, value, b) ->
                Set.unionMany [atomUses obj; atomUses key; atomUses value; freeVRegsCached ctx b]
            | LetJsNewArray(v, elems, b)
            | LetFSharpPackedAggregate(v, _, elems, b) ->
                Set.union (atomsUse elems) (Set.remove v (freeVRegsCached ctx b))
            | LetJsNewObject(v, props, b) ->
                let propFree = props |> List.fold (fun acc (_, value) -> Set.union acc (atomUses value)) Set.empty
                Set.union propFree (Set.remove v (freeVRegsCached ctx b))
        ctx.FreeVRegsCache.[expr] <- live
        live

let private collectLabelDefs (expr: Expr) : (string * VReg list * Expr) list =
    let defs = ResizeArray<string * VReg list * Expr>()
    let work = System.Collections.Generic.Stack<Expr>()
    work.Push expr
    while work.Count > 0 do
        let mutable cur = work.Pop()
        let mutable linear = true
        while linear do
            match cur with
            | Label(name, body) ->
                defs.Add(name, [], body)
                cur <- body
            | MultiLabel blocks ->
                for (name, pars, body) in blocks do
                    defs.Add(name, pars, body)
                    work.Push body
                linear <- false
            | CaseJsBool(_, thn, els)
            | CaseRawBool(_, thn, els) ->
                work.Push els
                cur <- thn
            | Loop(_, _, _, body, after) ->
                work.Push after
                cur <- body
            | PushCatchFrame(_, _, body, afterBody) ->
                work.Push afterBody
                cur <- body
            | LetAtom(_, _, b) | LetPrim(_, _, _, b) | LetLoad(_, _, _, b) | Store(_, _, _, b)
            | LetPtrAdd(_, _, _, b) | LetHeapLoad(_, _, _, _, b) | HeapStore(_, _, _, _, b)
            | LetAllocPtr(_, b) | SetAllocPtr(_, b)
            | LetJsArgCount(_, b) | LetJsArgsBase(_, b)
            | LetJsPropGet(_, _, _, b) | LetJsPropGetDyn(_, _, _, b)
            | JsPropSet(_, _, _, b) | JsPropSetDyn(_, _, _, b)
            | LetJsArrayGet(_, _, _, b) | JsArraySet(_, _, _, b)
            | LetJsNewArray(_, _, b) | LetFSharpPackedAggregate(_, _, _, b)
            | LetJsNewObject(_, _, b)
            | LetICGet(_, _, _, _, b)
            | Call(_, _, _, b) | CallIndirect(_, _, _, b) | CallDirect(_, _, _, b)
            | JsCall(_, _, _, _, b) | JsCallIndirect(_, _, _, _, b)
            | PushCatch(_, b) | PopCatch(b) | LetFuncAddr(_, _, b) ->
                cur <- b
            | Js.IR.LowIR.Return _ | Js.IR.LowIR.Goto _ | Js.IR.LowIR.GotoArgs _ | Throw _ | ThrowWithUnwind _ ->
                linear <- false
    defs |> Seq.toList

let private computeLabelLiveIns (expr: Expr) : Map<string, Set<VReg>> =
    let defs = collectLabelDefs expr
    let defsWithParamSets =
        defs
        |> List.map (fun (name, pars, body) -> name, Set.ofList pars, body)
    let mutable liveIns = Map.empty
    let mutable changed = true
    while changed do
        let freeCache = emptyFreeVRegsCache()
        changed <- false
        for (name, pars, body) in defsWithParamSets do
            let computed = Set.difference (freeVRegsWithLabelsCached freeCache liveIns body) pars
            let old = Map.tryFind name liveIns |> Option.defaultValue Set.empty
            if old <> computed then
                liveIns <- Map.add name computed liveIns
                changed <- true
    liveIns

let private releaseDeadAtomUsesWithLive (ctx: AllocCtx) (liveAfter: Set<VReg>) (atoms: Atom list) =
    if localRaEnabled() then
        for atom in atoms do
            match atom with
            | Vreg vr when not (Set.contains vr liveAfter) ->
                // GC roots are never released here: a root's stack home must stay live
                // for the collector until the frame is torn down.
                let isRoot =
                    match ctx.RootKinds.TryGetValue vr with
                    | true, value -> value
                    | false, _ -> false
                if not isRoot then
                    releaseVReg ctx vr
            | _ -> ()

let private releaseDeadAtomUses (ctx: AllocCtx) (body: Expr) (atoms: Atom list) =
    if localRaEnabled() && atoms.Length > 0 then
        let liveAfter = freeVRegsCached ctx body
        releaseDeadAtomUsesWithLive ctx liveAfter atoms

let private callerSavedRegsForLiveVRegs (ctx: AllocCtx) (live: Set<VReg>) : Reg list =
    let liveRegs = System.Collections.Generic.HashSet<Reg>()
    for vr in live do
        match ctx.VRegLoc.TryGetValue vr with
        | true, InReg reg when callerSavedRegSet.Contains reg ->
            liveRegs.Add reg |> ignore
        | _ -> ()
    allocatableRegs |> List.filter (fun reg -> liveRegs.Contains reg)

let private callerSavedNonRootRegsForLiveVRegs (ctx: AllocCtx) (live: Set<VReg>) : Reg list =
    let liveRegs = System.Collections.Generic.HashSet<Reg>()
    for vr in live do
        let isRoot =
            match ctx.RootKinds.TryGetValue vr with
            | true, true -> true
            | _ -> false
        if not isRoot then
            match ctx.VRegLoc.TryGetValue vr with
            | true, InReg reg when callerSavedRegSet.Contains reg ->
                liveRegs.Add reg |> ignore
            | _ -> ()
    allocatableRegs |> List.filter (fun reg -> liveRegs.Contains reg)

let private callerSavedRegsForBody (ctx: AllocCtx) (body: Expr) : Reg list =
    callerSavedRegsForLiveVRegs ctx (freeVRegsCached ctx body)

let private callerSavedRegsAfterBinding (ctx: AllocCtx) (bound: VReg) (body: Expr) : Reg list =
    callerSavedRegsForLiveVRegs ctx (Set.remove bound (freeVRegsCached ctx body))

let private liveCallerSavesEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_CODEGEN_LIVE_CALLER_SAVES") with
    | "0" | "false" | "FALSE" -> false
    | _ -> true

let private callRootFramesEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_CODEGEN_CALL_ROOT_FRAMES") with
    | "0" | "false" | "FALSE" -> false
    | _ -> true

let private callerSavedRegsForCall (ctx: AllocCtx) (bound: VReg) (body: Expr) =
    if liveCallerSavesEnabled() then
        callerSavedRegsAfterBinding ctx bound body
    else
        allocatableRegs

let private callerSavedRegsForAllocation (ctx: AllocCtx) (bound: VReg) (elems: Atom list) (body: Expr) =
    if liveCallerSavesEnabled() then
        let live =
            Set.union
                (atomsUse elems)
                (Set.remove bound (freeVRegsCached ctx body))
        callerSavedNonRootRegsForLiveVRegs ctx live
    else
        allocatableRegs

let private callerSavedRegsForPrimop (ctx: AllocCtx) (bound: VReg) (primop: Primop) (args: Atom list) (body: Expr) =
    match primop with
    | LowBuiltin "AllocBytes" -> callerSavedRegsForAllocation ctx bound args body
    | _ -> callerSavedRegsAfterBinding ctx bound body

let private callerSavedRegsForAllocSlowPath (ctx: AllocCtx) (bound: VReg) (body: Expr) =
    if liveCallerSavesEnabled() then
        callerSavedNonRootRegsForLiveVRegs ctx (Set.remove bound (freeVRegsCached ctx body))
    else
        allocatableRegs

let private directCallResultIsRoot (ctx: AllocCtx) (funcName: string) =
    Map.tryFind funcName ctx.FunctionReturnRoots |> Option.defaultValue true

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
    if callRootFramesEnabled() && maySafepoint then
        let extraRoots =
            extraRootAtoms
            |> List.choose (function
                | Vreg vr when atomIsRoot ctx (Vreg vr) -> Some vr
                | _ -> None)
            |> Set.ofList
        let liveRoots =
            Set.remove bound (freeVRegsCached ctx body)
            |> Set.union extraRoots
            |> Set.toArray
        let map = buildGcStackMap ctx liveRoots
        if shouldTraceGcRoots () then
            eprintfn
                "[gc-root-trace] func=%s kind=%s liveRoots=%d stackRootSlots=%d bitmapWords=%d base=%d slots=%d sampleLive=%A"
                currentCompileFuncName
                kind
                liveRoots.Length
                map.RootSlotCount
                map.BitmapWords.Length
                map.BaseOffset
                map.SlotCount
                (liveRoots |> Array.truncate 24)
            eprintfn "[gc-root-trace] func=%s kind=%s rootDetails=%s"
                currentCompileFuncName
                kind
                (formatRootMapDetails ctx liveRoots |> String.concat "; ")
        if map.RootSlotCount = 0 && not map.ArgsArea then None else Some map
    else
        None

let private callRootFrameSlots (mapOpt: GcStackMap option) =
    mapOpt
    |> Option.map (fun map -> gcBitmapFrameBytes map / 8)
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
let private icGetRootFrame (ctx: AllocCtx) (bound: VReg) (obj: Atom) (body: Expr) =
    tryBuildCallRootFrame ctx true "ic-get" bound body [obj]

let private icGetRootFramePad (map: GcStackMap) = (gcBitmapFrameBytes map / 8) % 2 = 1

let private enterICGetRootFrame (mapOpt: GcStackMap option) : S =
    match mapOpt with
    | None -> Nil
    | Some map ->
        seqList [
            yield storeRootHomes map
            if icGetRootFramePad map then yield pushStackAlignPad
            yield pushGcBitmapRootFrame map
        ]

/// The root frame of the function around the slow path of the JS operator being
/// compiled (the arithmetic operators: genArithSlowWithConversion). Set by the
/// LetPrim that binds the operator's result, which knows what is live after it.
let mutable private jsOpSlowPathRootFrame : GcStackMap option = None

let private withJsOpSlowPathRootFrame (ctx: AllocCtx) (bound: VReg) (primop: Primop) (args: Atom list) (body: Expr) (emit: unit -> S) : S =
    match primop with
    | LowJsOp _ ->
        let saved = jsOpSlowPathRootFrame
        jsOpSlowPathRootFrame <- tryBuildCallRootFrame ctx true "jsop" bound body args
        try emit ()
        finally jsOpSlowPathRootFrame <- saved
    | _ -> emit ()

let private enterJsOpSlowPathRootFrame (mapOpt: GcStackMap option) : S = enterICGetRootFrame mapOpt

/// Clobbers RDX only; the operator's result stays in RAX.
let private leaveJsOpSlowPathRootFrame (mapOpt: GcStackMap option) : S =
    match mapOpt with
    | None -> Nil
    | Some map ->
        seqList [
            yield popGcBitmapRootFrame map
            if icGetRootFramePad map then yield Instr(X64.addImmBest Reg.RSP 8)
            yield reloadRootHomes map
        ]

/// Clobbers RDX only. The IC result is already in `resultLoc` (unlike a call,
/// whose result is stored after the reload), so a root that shared its register -
/// the object read from, dead after the read - is not reloaded over it.
let private leaveICGetRootFrame (mapOpt: GcStackMap option) (resultLoc: Location) : S =
    match mapOpt with
    | None -> Nil
    | Some map ->
        seqList [
            yield popGcBitmapRootFrame map
            if icGetRootFramePad map then yield Instr(X64.addImmBest Reg.RSP 8)
            for (loc, home) in map.RootHomes do
                match loc with
                | InReg reg when resultLoc <> InReg reg -> yield loadStackSlotToReg home reg
                | _ -> ()
        ]

let private canSkipDeadPrimResultStore (ctx: AllocCtx) (vr: VReg) (primop: Primop) (body: Expr) =
    if not (primHasOnlyDummyResult primop) then
        false
    else
        let bindCount =
            match ctx.VRegBindCounts.TryGetValue(vr) with
            | true, count -> count
            | false, _ -> 0
        bindCount = 1 && not (Set.contains vr (freeVRegsCached ctx body))

type private BranchTest =
    | BranchJsBool of Atom
    | BranchRawBool of Atom
    | BranchRaxJsBool
    | BranchRaxScalarBool
    | BranchIntCmp of width: Width * unsignedCmp: bool * cmpOp: CmpOp * left: Atom * right: Atom
    | BranchAsciiPredicate of name: string * value: Atom
    | BranchFSharpStringLitPredicate of name: string * value: Atom * length: int64 * chars: int list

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
    // through CaseRawBool; CaseJsBool branches compare exact JS false/true tags.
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

let private tryDirectBranchTest primop args =
    match primop, args with
    | LowBuiltin name, [value] when asciiPredicateBranchEnabled() && Option.isSome (tryAsciiPredicateSpec name) ->
        Some(BranchAsciiPredicate(name, value))
    | LowBuiltin name, value :: Lit length :: charAtoms
        when directPrimBranchEnabled() && Option.isSome (tryStringLitPredicateFlavor name) ->
        tryLiteralStringPredicateArgs length charAtoms
        |> Option.map (fun chars -> BranchFSharpStringLitPredicate(name, value, length, chars))
    | LowOp(ICmp(W64, cmpOp)), [left; right] when directCompareBranchEnabled() ->
        Some(BranchIntCmp(W64, false, cmpOp, left, right))
    | LowOp(ICmpU(W64, cmpOp)), [left; right] when directCompareBranchEnabled() ->
        Some(BranchIntCmp(W64, true, cmpOp, left, right))
    | LowOp(ICmp(W32, cmpOp)), [left; right]
        when directCompareBranchEnabled() && directCompareBranchW32Enabled() ->
        Some(BranchIntCmp(W32, false, cmpOp, left, right))
    | LowOp(ICmpU(W32, cmpOp)), [left; right]
        when directCompareBranchEnabled() && directCompareBranchW32Enabled() ->
        Some(BranchIntCmp(W32, true, cmpOp, left, right))
    | _ ->
        None

let private cmpBranchCondition width unsignedCmp cmpOp thenLabel elseLabel =
    let eq, neq, lt, gt, ult, ugt =
        match width with
        | W32 ->
            Cond.CEqual32(Reg.RAX, Reg.RCX),
            Cond.CNotEqual32(Reg.RAX, Reg.RCX),
            Cond.CLess32(Reg.RAX, Reg.RCX),
            Cond.CGreater32(Reg.RAX, Reg.RCX),
            Cond.CBelow32(Reg.RAX, Reg.RCX),
            Cond.CAbove32(Reg.RAX, Reg.RCX)
        | _ ->
            Cond.CEqual(Reg.RAX, Reg.RCX),
            Cond.CNotEqual(Reg.RAX, Reg.RCX),
            Cond.CLess(Reg.RAX, Reg.RCX),
            Cond.CGreater(Reg.RAX, Reg.RCX),
            Cond.CBelow(Reg.RAX, Reg.RCX),
            Cond.CAbove(Reg.RAX, Reg.RCX)
    match unsignedCmp, cmpOp with
    | _, Eq -> eq, thenLabel, elseLabel
    | _, Ne -> neq, thenLabel, elseLabel
    | false, Lt -> lt, thenLabel, elseLabel
    | false, Gt -> gt, thenLabel, elseLabel
    | false, Le -> gt, elseLabel, thenLabel
    | false, Ge -> lt, elseLabel, thenLabel
    | true, Lt -> ult, thenLabel, elseLabel
    | true, Gt -> ugt, thenLabel, elseLabel
    | true, Le -> ugt, elseLabel, thenLabel
    | true, Ge -> ult, elseLabel, thenLabel

let private tryCmpImm32 (n: int64) =
    if n >= int64 System.Int32.MinValue && n <= int64 System.Int32.MaxValue then
        Some(int32 n)
    else
        None

let private cmpBranchConditionImm unsignedCmp cmpOp reg imm thenLabel elseLabel =
    match unsignedCmp, cmpOp with
    | _, Eq -> Cond.CEqualImm32(reg, imm), thenLabel, elseLabel
    | _, Ne -> Cond.CNotEqualImm32(reg, imm), thenLabel, elseLabel
    | false, Lt -> Cond.CLessImm32(reg, imm), thenLabel, elseLabel
    | false, Gt -> Cond.CGreaterImm32(reg, imm), thenLabel, elseLabel
    | false, Le -> Cond.CGreaterImm32(reg, imm), elseLabel, thenLabel
    | false, Ge -> Cond.CLessImm32(reg, imm), elseLabel, thenLabel
    | true, Lt -> Cond.CBelowImm32(reg, imm), thenLabel, elseLabel
    | true, Gt -> Cond.CAboveImm32(reg, imm), thenLabel, elseLabel
    | true, Le -> Cond.CAboveImm32(reg, imm), elseLabel, thenLabel
    | true, Ge -> Cond.CBelowImm32(reg, imm), elseLabel, thenLabel

let private cmpBranchConditionLeftImm unsignedCmp cmpOp reg imm thenLabel elseLabel =
    match unsignedCmp, cmpOp with
    | _, Eq -> Cond.CEqualImm32(reg, imm), thenLabel, elseLabel
    | _, Ne -> Cond.CNotEqualImm32(reg, imm), thenLabel, elseLabel
    | false, Lt -> Cond.CGreaterImm32(reg, imm), thenLabel, elseLabel
    | false, Gt -> Cond.CLessImm32(reg, imm), thenLabel, elseLabel
    | false, Le -> Cond.CLessImm32(reg, imm), elseLabel, thenLabel
    | false, Ge -> Cond.CGreaterImm32(reg, imm), elseLabel, thenLabel
    | true, Lt -> Cond.CAboveImm32(reg, imm), thenLabel, elseLabel
    | true, Gt -> Cond.CBelowImm32(reg, imm), thenLabel, elseLabel
    | true, Le -> Cond.CBelowImm32(reg, imm), elseLabel, thenLabel
    | true, Ge -> Cond.CAboveImm32(reg, imm), elseLabel, thenLabel

let private tryCmpBranchImmediate width unsignedCmp cmpOp left right thenLabel elseLabel =
    match width, left, right with
    | W64, atom, Lit n ->
        tryCmpImm32 n
        |> Option.map (fun imm ->
            let cond, trueLabel, falseLabel =
                cmpBranchConditionImm unsignedCmp cmpOp Reg.RAX imm thenLabel elseLabel
            atom, cond, trueLabel, falseLabel)
    | W64, Lit n, atom ->
        tryCmpImm32 n
        |> Option.map (fun imm ->
            let cond, trueLabel, falseLabel =
                cmpBranchConditionLeftImm unsignedCmp cmpOp Reg.RAX imm thenLabel elseLabel
            atom, cond, trueLabel, falseLabel)
    | _ ->
        None

let private asciiPredicatePartBranch part successLabel nextLabel =
    match part with
    | AsciiEq code ->
        Br(Cond.CEqualImm32(Reg.RAX, int32 code), successLabel, nextLabel)
    | AsciiRange(lo, hi) ->
        seqList [
            Instr(X64.movRegReg Reg.RDX Reg.RAX)
            Instr(X64.subImmBest Reg.RDX lo)
            Br(Cond.CAboveImm32(Reg.RDX, int32 (hi - lo)), nextLabel, successLabel)
        ]

let private genAsciiPredicateBranch ctx name value thenLabel elseLabel =
    match tryAsciiPredicateSpec name with
    | None ->
        seqList [
            loadAtom ctx value
            Br(Cond.CZero Reg.RAX, elseLabel, thenLabel)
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
                                yield loadAtomTo ctx value Reg.RAX
                            yield asciiPredicatePartBranch parts.[i] successLabel nextLabel
                        ]
                    yield labels.[i], body
            ]

let private canBranchOnFreshPrimResult ctx vr thn els =
    let live =
        Set.union
            (freeVRegsCached ctx thn)
            (freeVRegsCached ctx els)
    not (Set.contains vr live)

let private tryBranchFromExpr ctx expr =
    match expr with
    | CaseJsBool(cond, thn, els) ->
        Some(BranchJsBool cond, thn, els)
    | CaseRawBool(cond, thn, els) ->
        Some(BranchRawBool cond, thn, els)
    | LetPrim(vr, primop, args, CaseJsBool(Vreg condVr, thn, els))
        when condVr = vr && not (primReturnsScalarBool primop) && canBranchOnFreshPrimResult ctx vr thn els ->
        match tryDirectBranchTest primop args with
        | Some test -> Some(test, thn, els)
        | None -> None
    | LetPrim(vr, primop, args, CaseRawBool(Vreg condVr, thn, els))
        when condVr = vr && canBranchOnFreshPrimResult ctx vr thn els ->
        match tryDirectBranchTest primop args with
        | Some test -> Some(test, thn, els)
        | None -> None
    | _ ->
        None

let private genBranchTest ctx test thenLabel elseLabel =
    match test with
    | BranchJsBool cond ->
        match cond with
        | Lit n when n = Tag.False -> Goto elseLabel
        | Lit n when n = Tag.True -> Goto thenLabel
        | _ ->
            seqList [
                loadAtom ctx cond
                Br(Cond.CEqualImm32(Reg.RAX, 4), elseLabel, thenLabel)
            ]
    | BranchRawBool cond ->
        match cond with
        | Lit 0L -> Goto elseLabel
        | Lit 1L -> Goto thenLabel
        | _ ->
            seqList [
                loadAtom ctx cond
                Br(Cond.CZero Reg.RAX, elseLabel, thenLabel)
            ]
    | BranchRaxJsBool ->
        seqList [
            Br(Cond.CEqualImm32(Reg.RAX, 4), elseLabel, thenLabel)
        ]
    | BranchRaxScalarBool ->
        Br(Cond.CZero Reg.RAX, elseLabel, thenLabel)
    | BranchIntCmp(width, unsignedCmp, cmpOp, left, right) ->
        match tryCmpBranchImmediate width unsignedCmp cmpOp left right thenLabel elseLabel with
        | Some(load, cond, trueLabel, falseLabel) ->
            seqList [
                loadAtomTo ctx load Reg.RAX
                Br(cond, trueLabel, falseLabel)
            ]
        | None ->
            let cond, trueLabel, falseLabel = cmpBranchCondition width unsignedCmp cmpOp thenLabel elseLabel
            seqList [
                loadAtomTo ctx left Reg.RAX
                loadAtomTo ctx right Reg.RCX
                Br(cond, trueLabel, falseLabel)
            ]
    | BranchAsciiPredicate(name, value) ->
        genAsciiPredicateBranch ctx name value thenLabel elseLabel
    | BranchFSharpStringLitPredicate(name, value, length, chars) ->
        match tryStringLitPredicateFlavor name with
        | None ->
            seqList [
                loadAtom ctx value
                Br(Cond.CZero Reg.RAX, elseLabel, thenLabel)
            ]
        | Some flavor ->
            let p = freshGuardLabel flavor.LabelPrefix
            let entry = p + "_entry"
            let nonZero = p + "_non_zero"
            let deref = p + "_deref"
            let lengthCheck = p + "_length"
            let compare = p + "_compare"
            let fail = p + "_false"
            let charBlocks =
                chars
                |> List.mapi (fun i ch ->
                    if flavor.IsEndsWith then
                        let suffixDistance = int (length - int64 i)
                        seqList [
                            Instr(movReg32Mem Reg.RDX Reg.RAX)
                            Instr(shrRegImm8 Reg.RDX 8uy)
                            Instr(X64.subImmBest Reg.RDX suffixDistance)
                            Instr(leaRegSib Reg.RDX Reg.RAX Reg.RDX 2)
                            Instr(X64.addImmBest Reg.RDX 4)
                            Instr(movzxRegMemWord Reg.RDX Reg.RDX)
                            if flavor.AsciiLower && asciiLowerLiteralCharNeedsFoldInt ch then Instr(X64.orImmBest Reg.RDX 32) else Nil
                            Instr(X64.subImmBest Reg.RDX ch)
                            Instr(orRegReg Reg.RCX Reg.RDX)
                        ]
                    else
                        seqList [
                            Instr(X64.movRegReg Reg.RDX Reg.RAX)
                            Instr(X64.addImmBest Reg.RDX (4 + i * 2))
                            Instr(movzxRegMemWord Reg.RDX Reg.RDX)
                            if flavor.AsciiLower && asciiLowerLiteralCharNeedsFoldInt ch then Instr(X64.orImmBest Reg.RDX 32) else Nil
                            Instr(X64.subImmBest Reg.RDX ch)
                            Instr(orRegReg Reg.RCX Reg.RDX)
                        ])
            LabelBlock [
                entry, seqList [
                    loadAtomTo ctx value Reg.RAX
                    Br(Cond.CZero Reg.RAX, fail, nonZero)
                ]
                nonZero, seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 7)
                    Br(Cond.CNotZero Reg.RDX, fail, deref)
                ]
                deref, seqList [
                    Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                    Goto lengthCheck
                ]
                lengthCheck, seqList [
                    Instr(movReg32Mem Reg.RDX Reg.RAX)
                    Instr(shrRegImm8 Reg.RDX 8uy)
                    Instr(movImmBest Reg.RCX length)
                    Br(Cond.CBelow(Reg.RDX, Reg.RCX), fail, compare)
                ]
                compare, seqList ([
                    Instr(X64.xorRegReg Reg.RCX Reg.RCX)
                ] @ charBlocks @ [
                    Instr(X64.testRegReg Reg.RCX Reg.RCX)
                    Br(Cond.CZero Reg.RCX, thenLabel, elseLabel)
                ])
                fail, Goto elseLabel
            ]

let private computeVRegBindCounts (expr: Expr) : System.Collections.Generic.Dictionary<VReg, int> =
    let counts = System.Collections.Generic.Dictionary<VReg, int>()
    let add v =
        match counts.TryGetValue(v) with
        | true, count -> counts.[v] <- count + 1
        | false, _ -> counts.[v] <- 1
    let work = System.Collections.Generic.Stack<Expr>()
    work.Push(expr)
    while work.Count > 0 do
        let mutable cur = work.Pop()
        let mutable linear = true
        while linear do
            match cur with
            | LetAtom(v, _, body)
            | LetPrim(v, _, _, body)
            | LetLoad(v, _, _, body)
            | LetPtrAdd(v, _, _, body)
            | LetHeapLoad(v, _, _, _, body)
            | LetAllocPtr(v, body)
            | LetFuncAddr(v, _, body)
            | LetJsArgCount(v, body)
            | LetJsArgsBase(v, body)
            | LetJsPropGet(v, _, _, body)
            | LetJsPropGetDyn(v, _, _, body)
            | LetJsArrayGet(v, _, _, body)
            | LetJsNewArray(v, _, body)
            | LetFSharpPackedAggregate(v, _, _, body)
            | LetJsNewObject(v, _, body)
            | LetICGet(v, _, _, _, body)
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
            | JsPropSet(_, _, _, body)
            | JsPropSetDyn(_, _, _, body)
            | JsArraySet(_, _, _, body)
            | PushCatch(_, body)
            | PopCatch(body)
            | Label(_, body) ->
                cur <- body
            | CaseJsBool(_, thn, els)
            | CaseRawBool(_, thn, els) ->
                work.Push(els)
                cur <- thn
            | MultiLabel blocks ->
                for (_, pars, body) in blocks do
                    for p in pars do add p
                    work.Push(body)
                linear <- false
            | Loop(loopVars, _, _, body, after) ->
                for v in loopVars do add v
                work.Push(after)
                cur <- body
            | PushCatchFrame(_, _, body, afterBody) ->
                work.Push(afterBody)
                cur <- body
            | LowIR.Return _
            | LowIR.Goto _
            | LowIR.GotoArgs _
            | Throw _
            | ThrowWithUnwind _ ->
                linear <- false
    counts

type private SafepointWorkItem =
    | VisitSafepoint of Expr
    | ReduceSafepoint of Expr

let private computeSafepointRoots
    (recordSafepoint: Expr -> Set<VReg> -> VReg array option)
    (labelLiveIns: Map<string, Set<VReg>>)
    (expr: Expr)
    : VReg array array =
    let work = System.Collections.Generic.Stack<SafepointWorkItem>()
    let results = System.Collections.Generic.Stack<Set<VReg> * (VReg array list)>()

    let popResult () = results.Pop()
    let mergeLists left right = left @ right

    work.Push(VisitSafepoint expr)

    while work.Count > 0 do
        match work.Pop() with
        | VisitSafepoint node ->
            work.Push(ReduceSafepoint node)
            match node with
            | LetAtom(_, _, b)
            | LetPrim(_, _, _, b)
            | Label(_, b)
            | Call(_, _, _, b)
            | CallIndirect(_, _, _, b)
            | CallDirect(_, _, _, b)
            | JsCall(_, _, _, _, b)
            | JsCallIndirect(_, _, _, _, b)
            | LetAllocPtr(_, b)
            | SetAllocPtr(_, b)
            | LetLoad(_, _, _, b)
            | Store(_, _, _, b)
            | LetPtrAdd(_, _, _, b)
            | LetHeapLoad(_, _, _, _, b)
            | HeapStore(_, _, _, _, b)
            | LetICGet(_, _, _, _, b)
            | LetFuncAddr(_, _, b)
            | LetJsArgCount(_, b)
            | LetJsArgsBase(_, b)
            | PushCatch(_, b)
            | PopCatch(b)
            | LetJsPropGet(_, _, _, b)
            | LetJsPropGetDyn(_, _, _, b)
            | LetJsArrayGet(_, _, _, b)
            | JsPropSet(_, _, _, b)
            | JsPropSetDyn(_, _, _, b)
            | JsArraySet(_, _, _, b)
            | LetJsNewArray(_, _, b)
            | LetFSharpPackedAggregate(_, _, _, b)
            | LetJsNewObject(_, _, b) ->
                work.Push(VisitSafepoint b)
            | CaseJsBool(_, thn, els)
            | CaseRawBool(_, thn, els) ->
                work.Push(VisitSafepoint els)
                work.Push(VisitSafepoint thn)
            | MultiLabel blocks ->
                for (_, _, body) in List.rev blocks do
                    work.Push(VisitSafepoint body)
            | Loop(_, _, _, body, after) ->
                work.Push(VisitSafepoint after)
                work.Push(VisitSafepoint body)
            | PushCatchFrame(_, _, body, afterBody) ->
                work.Push(VisitSafepoint afterBody)
                work.Push(VisitSafepoint body)
            | Js.IR.LowIR.Return _
            | Js.IR.LowIR.Goto _
            | Js.IR.LowIR.GotoArgs _
            | Throw _
            | ThrowWithUnwind _ -> ()
        | ReduceSafepoint node ->
            match node with
            | LetAtom(v, a, _) ->
                let (bodyFree, safepoints) = popResult ()
                results.Push(Set.union (atomUses a) (Set.remove v bodyFree), safepoints)
            | LetPrim(v, _, args, _) ->
                let (bodyFree, safepoints) = popResult ()
                let free = Set.union (atomsUse args) (Set.remove v bodyFree)
                let safepoints =
                    match recordSafepoint node bodyFree with
                    | Some roots -> roots :: safepoints
                    | None -> safepoints
                results.Push(free, safepoints)
            | CaseJsBool(cond, _, _)
            | CaseRawBool(cond, _, _) ->
                let (elsFree, elsSafepoints) = popResult ()
                let (thnFree, thnSafepoints) = popResult ()
                results.Push(
                    Set.union (atomUses cond) (Set.union thnFree elsFree),
                    mergeLists thnSafepoints elsSafepoints)
            | Js.IR.LowIR.Return a ->
                results.Push(atomUses a, [])
            | Label(_, _) ->
                let child = popResult ()
                results.Push child
            | Js.IR.LowIR.Goto name ->
                let live = Map.tryFind name labelLiveIns |> Option.defaultValue Set.empty
                results.Push(live, [])
            | Js.IR.LowIR.GotoArgs(name, args) ->
                let live = Map.tryFind name labelLiveIns |> Option.defaultValue Set.empty
                results.Push(Set.union (atomsUse args) live, [])
            | MultiLabel blocks ->
                let mutable free = Set.empty
                let mutable safepoints = []
                let blockResults =
                    blocks
                    |> List.rev
                    |> List.map (fun _ -> popResult ())
                    |> List.rev
                for ((_, pars, _), (bodyFree, bodySafepoints)) in List.zip blocks blockResults do
                    free <- Set.union free (Set.difference bodyFree (Set.ofList pars))
                    safepoints <- mergeLists safepoints bodySafepoints
                results.Push(free, safepoints)
            | Loop(loopVars, initValues, condition, _, _) ->
                let (afterFree, afterSafepoints) = popResult ()
                let (bodyFree, bodySafepoints) = popResult ()
                let loopBound = Set.ofList loopVars
                let free =
                    Set.unionMany [
                        atomsUse initValues
                        atomUses condition
                        Set.difference bodyFree loopBound
                        afterFree
                ]
                results.Push(free, mergeLists bodySafepoints afterSafepoints)
            | Call(v, _, args, _)
            | CallDirect(v, _, args, _) ->
                let (bodyFree, safepoints) = popResult ()
                // Offered to the callback for the raw-pointer lint; the stack-map
                // callbacks do not claim these nodes (their maps come from
                // currentRootVRegs at the call).
                let safepoints =
                    match recordSafepoint node bodyFree with
                    | Some roots -> roots :: safepoints
                    | None -> safepoints
                results.Push(Set.union (atomsUse args) (Set.remove v bodyFree), safepoints)
            | CallIndirect(v, addr, args, _) ->
                let (bodyFree, safepoints) = popResult ()
                let safepoints =
                    match recordSafepoint node bodyFree with
                    | Some roots -> roots :: safepoints
                    | None -> safepoints
                results.Push(Set.unionMany [atomUses addr; atomsUse args; Set.remove v bodyFree], safepoints)
            | JsCall(v, _, thisArg, args, _)
                ->
                let (bodyFree, safepoints) = popResult ()
                let free = Set.unionMany [atomUses thisArg; atomsUse args; Set.remove v bodyFree]
                let safepoints =
                    match recordSafepoint node bodyFree with
                    | Some roots -> roots :: safepoints
                    | None -> safepoints
                results.Push(free, safepoints)
            | JsCallIndirect(v, addr, thisArg, args, _) ->
                let (bodyFree, safepoints) = popResult ()
                let free = Set.unionMany [atomUses addr; atomUses thisArg; atomsUse args; Set.remove v bodyFree]
                let safepoints =
                    match recordSafepoint node bodyFree with
                    | Some roots -> roots :: safepoints
                    | None -> safepoints
                results.Push(free, safepoints)
            | LetAllocPtr(v, _) ->
                let (bodyFree, safepoints) = popResult ()
                let free = Set.remove v bodyFree
                let safepoints =
                    match recordSafepoint node bodyFree with
                    | Some roots -> roots :: safepoints
                    | None -> safepoints
                results.Push(free, safepoints)
            | SetAllocPtr(a, _) ->
                let (bodyFree, safepoints) = popResult ()
                results.Push(Set.union (atomUses a) bodyFree, safepoints)
            | LetLoad(v, _, ptr, _) ->
                let (bodyFree, safepoints) = popResult ()
                results.Push(Set.union (atomUses ptr) (Set.remove v bodyFree), safepoints)
            | Store(_, ptr, value, _) ->
                let (bodyFree, safepoints) = popResult ()
                results.Push(Set.unionMany [atomUses ptr; atomUses value; bodyFree], safepoints)
            | LetPtrAdd(v, ptr, offset, _) ->
                let (bodyFree, safepoints) = popResult ()
                results.Push(Set.unionMany [atomUses ptr; atomUses offset; Set.remove v bodyFree], safepoints)
            | LetHeapLoad(v, _, ptr, _, _) ->
                let (bodyFree, safepoints) = popResult ()
                results.Push(Set.union (atomUses ptr) (Set.remove v bodyFree), safepoints)
            | HeapStore(_, ptr, _, value, _) ->
                let (bodyFree, safepoints) = popResult ()
                results.Push(Set.unionMany [atomUses ptr; atomUses value; bodyFree], safepoints)
            | LetICGet(v, obj, _, _, _) ->
                let (bodyFree, safepoints) = popResult ()
                results.Push(Set.union (atomUses obj) (Set.remove v bodyFree), safepoints)
            | LetFuncAddr(v, _, _)
            | LetJsArgCount(v, _)
            | LetJsArgsBase(v, _) ->
                let (bodyFree, safepoints) = popResult ()
                results.Push(Set.remove v bodyFree, safepoints)
            | Throw(_, value) ->
                results.Push(atomUses value, [])
            | PushCatchFrame(ctxAddr, _, _, _) ->
                let (afterFree, afterSafepoints) = popResult ()
                let (bodyFree, bodySafepoints) = popResult ()
                results.Push(
                    Set.unionMany [atomUses ctxAddr; bodyFree; afterFree],
                    mergeLists bodySafepoints afterSafepoints)
            | PushCatch(_, _)
            | PopCatch(_) ->
                let child = popResult ()
                results.Push child
            | ThrowWithUnwind(ctxAddr, value) ->
                results.Push(Set.union (atomUses ctxAddr) (atomUses value), [])
            | LetJsPropGet(v, obj, _, _) ->
                let (bodyFree, safepoints) = popResult ()
                results.Push(Set.union (atomUses obj) (Set.remove v bodyFree), safepoints)
            | LetJsPropGetDyn(v, obj, key, _)
            | LetJsArrayGet(v, obj, key, _) ->
                let (bodyFree, safepoints) = popResult ()
                results.Push(Set.unionMany [atomUses obj; atomUses key; Set.remove v bodyFree], safepoints)
            | JsPropSet(obj, _, value, _) ->
                let (bodyFree, safepoints) = popResult ()
                results.Push(Set.unionMany [atomUses obj; atomUses value; bodyFree], safepoints)
            | JsPropSetDyn(obj, key, value, _)
            | JsArraySet(obj, key, value, _) ->
                let (bodyFree, safepoints) = popResult ()
                results.Push(Set.unionMany [atomUses obj; atomUses key; atomUses value; bodyFree], safepoints)
            | LetJsNewArray(v, elems, _) ->
                let (bodyFree, safepoints) = popResult ()
                let free = Set.union (atomsUse elems) (Set.remove v bodyFree)
                let safepoints =
                    match recordSafepoint node bodyFree with
                    | Some roots -> roots :: safepoints
                    | None -> safepoints
                results.Push(free, safepoints)
            | LetFSharpPackedAggregate(v, _, elems, _) ->
                let (bodyFree, safepoints) = popResult ()
                let free = Set.union (atomsUse elems) (Set.remove v bodyFree)
                let safepoints =
                    match recordSafepoint node bodyFree with
                    | Some roots -> roots :: safepoints
                    | None -> safepoints
                results.Push(free, safepoints)
            | LetJsNewObject(v, props, _) ->
                let (bodyFree, safepoints) = popResult ()
                let propFree = props |> List.fold (fun acc (_, value) -> Set.union acc (atomUses value)) Set.empty
                results.Push(Set.union propFree (Set.remove v bodyFree), safepoints)

    let (_, safepoints) = results.Pop()
    safepoints |> List.toArray

let private computeAllocSafepointRootsWithLabelLiveIns labelLiveIns (expr: Expr) : VReg array array =
    computeSafepointRoots
        (fun node bodyFree ->
            match node with
            | LetPrim(v, LowBuiltin "AllocPtr", args, _) ->
                Some (Set.union (atomsUse args) (Set.remove v bodyFree) |> Set.toArray)
            | LetPrim(v, LowBuiltin "AllocBytes", args, _) ->
                Some (Set.union (atomsUse args) (Set.remove v bodyFree) |> Set.toArray)
            | LetAllocPtr(v, _) -> Some (Set.remove v bodyFree |> Set.toArray)
            | LetPrim(v, LowBuiltin name, args, _)
                when isFSharpAggregateAllocationConstructor name ->
                Some (Set.union (atomsUse args) (Set.remove v bodyFree) |> Set.toArray)
            | LetJsNewArray(v, elems, _)
                when elems.Length < smallArrayLengthSentinel ->
                Some (Set.union (atomsUse elems) (Set.remove v bodyFree) |> Set.toArray)
            | LetFSharpPackedAggregate(v, _, elems, _) ->
                Some (Set.union (atomsUse elems) (Set.remove v bodyFree) |> Set.toArray)
            | _ -> None)
        labelLiveIns
        expr

let computeAllocSafepointRoots (expr: Expr) : VReg array array =
    computeAllocSafepointRootsWithLabelLiveIns (computeLabelLiveIns expr) expr

let computeAllocSafepointRootsForTesting (expr: Expr) : VReg array array =
    computeAllocSafepointRoots expr

let private registeredBuiltinMaySafepoint (builtins: BuiltinRegistry) name =
    BuiltinRegistry.isRegistered builtins name
    && not (match tryPackInlineBuiltin name with Some entry -> entry.NeverSafepoints | None -> false)
    && BuiltinRegistry.maySafepoint builtins name

let private lowBuiltinIsInlineOnlyCodegen name args =
    match name, args with
    | "NewRecord", _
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
    | "HeapBase", []
    | "CtxPtr", []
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

let private computeCallSafepointRootsWithLabelLiveIns (builtins: BuiltinRegistry) labelLiveIns (expr: Expr) : VReg array array =
    computeSafepointRoots
        (fun node bodyFree ->
            match node with
            | LetPrim(v, LowBuiltin name, args, _)
                when lowBuiltinEmitsCallSafepoint builtins name args ->
                Some (Set.union (atomsUse args) (Set.remove v bodyFree) |> Set.toArray)
            | LetJsNewArray(v, elems, _)
                when not (elems.Length < smallArrayLengthSentinel)
                     && registeredBuiltinMaySafepoint builtins "arr_alloc" ->
                Some (Set.union (atomsUse elems) (Set.remove v bodyFree) |> Set.toArray)
            | _ -> None)
        labelLiveIns
        expr

let computeCallSafepointRoots (builtins: BuiltinRegistry) (expr: Expr) : VReg array array =
    computeCallSafepointRootsWithLabelLiveIns builtins (computeLabelLiveIns expr) expr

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

// ---------------------------------------------------------------------------
// Raw integers are not roots
//
// A vreg is classified as a GC root by how it is defined: a W32 load is one,
// because a JS value in the heap is 32 bits wide. But runtime code loads plenty of
// 32-bit things that are not JS values - an array's length word, a header, a
// capacity - and the classification cannot tell them apart. Such an integer, live
// across a safepoint, sat in the stack map; when it happened to equal the heap
// offset of an object (a length of 32 is the reference 32) the collector
// "forwarded" it, and the loop bound came back as an address.
//
// The uses decide it. A vreg is a raw integer if no use treats it as a JS value:
// it is only multiplied, shifted, compared for order, used as a load address, or
// flows (copy, join, add/sub/and/or) into vregs of which the same is true.
// A JS-value use is anything else: an argument of a call or of a runtime builtin,
// a value stored to memory, the base of a heap access, an operand of `+ heapBase`,
// an equality comparison with another vreg, a return or throw value.
// ---------------------------------------------------------------------------

let private computeRawIntegerVRegs (paramCount: int) (expr: Expr) : System.Collections.Generic.HashSet<VReg> =
    let jsUsed = System.Collections.Generic.HashSet<VReg>()
    let defined = System.Collections.Generic.HashSet<VReg>()
    // flowsTo.[a] = vregs whose value is derived from a in a way that keeps "is a JS value" open
    let flowsTo = System.Collections.Generic.Dictionary<VReg, System.Collections.Generic.List<VReg>>()
    let heapBase = System.Collections.Generic.HashSet<VReg>()
    let mark = function Vreg v -> jsUsed.Add v |> ignore | Lit _ -> ()
    let markAll (atoms: Atom list) = for a in atoms do mark a
    let flow (src: Atom) (dst: VReg) =
        match src with
        | Vreg v ->
            match flowsTo.TryGetValue v with
            | true, list -> list.Add dst
            | false, _ ->
                let list = System.Collections.Generic.List<VReg>()
                list.Add dst
                flowsTo.[v] <- list
        | Lit _ -> ()
    // Parameters arrive from a caller that treats them as it likes.
    for i = 0 to paramCount - 1 do jsUsed.Add i |> ignore
    let prims = System.Collections.Generic.List<VReg * Op * Atom list>()
    let resolver = ContextLoadResolver()
    let loads = System.Collections.Generic.List<VReg * Width * Atom>()
    /// 64-bit stores: one into a context field that holds a JS value is a JS-value use.
    let contextStores = System.Collections.Generic.List<Atom * Atom>()
    let work = System.Collections.Generic.Stack<Expr>()
    work.Push expr
    while work.Count > 0 do
        match work.Pop() with
        | LetAtom(v, a, b) ->
            (match a with Lit n -> resolver.DefineLit(v, n) | Vreg _ -> resolver.Define v)
            defined.Add v |> ignore; flow a v; work.Push b
        | LetPrim(v, prim, args, b) ->
            defined.Add v |> ignore
            (match normalizeSemanticPrimop prim, args with
             | LowOp (IAdd W64), [x; y] -> resolver.DefineSum(v, x, y)
             | LowBuiltin "CtxPtr", [] when runtimeContextAddress <> 0L -> resolver.DefineLit(v, runtimeContextAddress)
             | _ -> resolver.Define v)
            match normalizeSemanticPrimop prim with
            | LowOp op -> prims.Add((v, op, args))
            | LowBuiltin "HeapBase" -> heapBase.Add v |> ignore
            | LowBuiltin ("AllocBytes" | "AllocPtrSet" | "MemCopy" | "AllocPtr" | "gc_addr_to_ref" | "heap_ref_from_abs_ptr") -> ()
            | LowBuiltin "gc_ref_to_addr" -> (match args with r :: _ -> mark r | [] -> ())
            | LowBuiltin name when LowIR.isFSharpAggregateAllocationConstructorName name ->
                let roots = fsharpAggregateOperandRoots name args.Length
                args |> List.iteri (fun i a -> if roots.[i] then mark a)
            | _ -> markAll args
            work.Push b
        | LetAllocPtr(v, b) | LetFuncAddr(v, _, b) | LetJsArgCount(v, b) | LetJsArgsBase(v, b) -> defined.Add v |> ignore; work.Push b
        | SetAllocPtr(_, b) -> work.Push b
        | LetLoad(v, w, ptr, b) -> defined.Add v |> ignore; loads.Add((v, w, ptr)); work.Push b
        | Store(w, ptr, value, b) ->
            (if w = W32 then mark value
             elif w = W64 then contextStores.Add((ptr, value)))
            work.Push b
        | LetPtrAdd(v, ptr, off, b) -> defined.Add v |> ignore; resolver.DefineSum(v, ptr, off); work.Push b
        | LetHeapLoad(v, _, ptr, _, b) -> defined.Add v |> ignore; mark ptr; work.Push b
        | HeapStore(w, ptr, _, value, b) -> mark ptr; (if w = W32 then mark value); work.Push b
        | LetICGet(v, o, _, _, b) -> defined.Add v |> ignore; mark o; work.Push b
        | Call(v, _, args, b) | CallDirect(v, _, args, b) -> defined.Add v |> ignore; markAll args; work.Push b
        | CallIndirect(v, addr, args, b) -> defined.Add v |> ignore; mark addr; markAll args; work.Push b
        | JsCall(v, _, t, args, b) -> defined.Add v |> ignore; mark t; markAll args; work.Push b
        | JsCallIndirect(v, addr, t, args, b) -> defined.Add v |> ignore; mark addr; mark t; markAll args; work.Push b
        | LetJsPropGet(v, o, _, b) -> defined.Add v |> ignore; mark o; work.Push b
        | LetJsPropGetDyn(v, o, k, b) | LetJsArrayGet(v, o, k, b) -> defined.Add v |> ignore; mark o; mark k; work.Push b
        | JsPropSet(o, _, value, b) -> mark o; mark value; work.Push b
        | JsPropSetDyn(o, k, value, b) | JsArraySet(o, k, value, b) -> mark o; mark k; mark value; work.Push b
        | LetJsNewArray(v, elems, b) -> defined.Add v |> ignore; markAll elems; work.Push b
        | LetFSharpPackedAggregate(v, ctorName, elems, b) ->
            defined.Add v |> ignore
            let roots = fsharpAggregateOperandRoots ctorName elems.Length
            elems |> List.iteri (fun i a -> if roots.[i] then mark a)
            work.Push b
        | LetJsNewObject(v, props, b) -> defined.Add v |> ignore; (for (_, a) in props do mark a); work.Push b
        | Label(_, b) | PushCatch(_, b) | PopCatch b -> work.Push b
        | CaseJsBool(c, t, e) -> mark c; work.Push t; work.Push e
        | CaseRawBool(_, t, e) -> work.Push t; work.Push e
        | MultiLabel blocks ->
            for (_, pars, body) in blocks do
                // A join parameter fed through GotoArgs that is still in this form:
                // unknown sources, keep it a JS value.
                for p in pars do defined.Add p |> ignore
                work.Push body
        | Loop(vars, inits, _, body, after) ->
            for (v, a) in List.zip (List.truncate inits.Length vars) (List.truncate vars.Length inits) do
                defined.Add v |> ignore
                flow a v
            work.Push body; work.Push after
        | PushCatchFrame(ctxAddr, _, body, after) -> mark ctxAddr; work.Push body; work.Push after
        | GotoArgs(_, args) -> markAll args
        | Js.IR.LowIR.Return a -> mark a
        | Throw(_, value) -> mark value
        | ThrowWithUnwind(ctxAddr, value) -> mark ctxAddr; mark value
        | Js.IR.LowIR.Goto _ -> ()
    // The heap base read through the context: `x + hb` makes x a reference.
    for (v, w, ptr) in loads do
        match resolver.Classify(w, ptr) with
        | Some LoadsHeapBase -> heapBase.Add v |> ignore
        | _ -> ()
    // A value parked in a context root slot (a scratch root, ExceptionValue, ...) is a
    // JS value: the collector scans the slot. Only 32-bit stores counted as a use, so a
    // value whose one use was `store64i (ctx + scratchRoot) v` - the getter and the
    // setter read out of a property descriptor - was a "raw integer", and a raw integer
    // is in no stack map whatever its kind says: it went stale at the next allocation
    // and the stale reference was then stored into the object.
    if runtimeContextAddress <> 0L && contextRootSlotOffsets.Count > 0 then
        for (ptr, value) in contextStores do
            match resolver.Const(ptr, 0) with
            | Some addr when contextRootSlotOffsets.Contains (addr - runtimeContextAddress) -> mark value
            | _ -> ()
    for (v, op, args) in prims do
        match op, args with
        | (IMul _ | IDiv _ | IDivU _ | IRem _ | IRemU _ | IShl _ | IShr _ | IShrU _), _ -> ()
        | (ICmp(_, (Lt | Le | Gt | Ge)) | ICmpU(_, (Lt | Le | Gt | Ge))), _ -> ()
        | (ICmp(_, (Eq | Ne)) | ICmpU(_, (Eq | Ne))), [Vreg a; Vreg b] ->
            // Identity of two values: both must be current.
            jsUsed.Add a |> ignore
            jsUsed.Add b |> ignore
        | (ICmp _ | ICmpU _), _ -> ()
        | IAdd _, [a; b] when (match a with Vreg x -> heapBase.Contains x | _ -> false) -> mark b
        | IAdd _, [a; b] when (match b with Vreg x -> heapBase.Contains x | _ -> false) -> mark a
        // The result of these cannot be a reference to the operand's object, so the
        // operand's fate does not depend on the result: adding a literal that is not
        // a multiple of 8 (a reference has tag bits 000), masking out a field, or-ing
        // in tag bits.
        | (IAdd _ | ISub _), ([Vreg _; Lit k] | [Lit k; Vreg _]) when k % 8L <> 0L -> ()
        | IAnd _, ([Vreg _; Lit m] | [Lit m; Vreg _]) when m >= 0L && m <> 0xFFFFFFFFL -> ()
        | (IOr _ | IXor _), ([Vreg _; Lit k] | [Lit k; Vreg _]) when k &&& 7L <> 0L -> ()
        | (IAdd _ | ISub _ | IAnd _ | IOr _ | IXor _), _ -> for a in args do flow a v
    let queue = System.Collections.Generic.Stack<VReg>()
    // Propagate backwards: a source of a JS-used vreg is JS-used.
    let sourcesOf = System.Collections.Generic.Dictionary<VReg, System.Collections.Generic.List<VReg>>()
    for kv in flowsTo do
        for dst in kv.Value do
            match sourcesOf.TryGetValue dst with
            | true, list -> list.Add kv.Key
            | false, _ ->
                let list = System.Collections.Generic.List<VReg>()
                list.Add kv.Key
                sourcesOf.[dst] <- list
    for v in jsUsed do queue.Push v
    while queue.Count > 0 do
        let v = queue.Pop()
        match sourcesOf.TryGetValue v with
        | true, sources ->
            for src in sources do
                if jsUsed.Add src then queue.Push src
        | false, _ -> ()
    let raw = System.Collections.Generic.HashSet<VReg>()
    // JS_GC_RAWINT=0 switches the refinement off (to demonstrate what it fixes).
    if System.Environment.GetEnvironmentVariable "JS_GC_RAWINT" <> "0" then
        for v in defined do
            if not (jsUsed.Contains v) then raw.Add v |> ignore
    raw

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
    | AddrInterior b -> sprintf "interior of v%d" b
    | AddrUnknownBase -> "interior, base unknown"

type private AddrAnalysis = {
    Classes: System.Collections.Generic.Dictionary<VReg, AddrClass>
    /// (callee, parameter index, class of the argument) for every Call with an address argument
    CallArgs: (string * int * AddrClass) list
    /// Vregs that certainly hold a JS value, by how the function uses them:
    ///   x in `x + heapBase` (it is dereferenced), unless x is itself arithmetic;
    ///   v in `v = a - heapBase` where a is the address of an object start;
    ///   x stored with a 32-bit store through a heap address (a slot of an object),
    ///     unless x is computed by an integer operation (a header, a packed word)
    ///     or is used as an integer somewhere (compared for order, multiplied,
    ///     divided: a length, a count). A raw integer that is only passed in and
    ///     stored into an object is indistinguishable from a reference and becomes
    ///     a root; that hazard is the one 32-bit loads already have (see "Raw
    ///     integers are not roots").
    KnownRefs: System.Collections.Generic.HashSet<VReg>
    /// Vregs holding the heap base.
    HeapBase: System.Collections.Generic.HashSet<VReg>
    /// How each vreg is defined, for the lint: "literal", "op", "copy", "load32",
    /// "load64", "load64 ctx+<offset>", "builtin <name>", "call <name>", "other".
    DefKinds: System.Collections.Generic.Dictionary<VReg, string>
}

let private analyseRawHeapAddresses (paramClasses: AddrClass option array) (expr: Expr) : AddrAnalysis =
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
    /// (address vreg, value vreg) of every 32-bit store
    let heapStores = System.Collections.Generic.List<VReg * VReg>()
    /// (address, value vreg) of every 64-bit store (a context field, when the address is one)
    let wideStores = System.Collections.Generic.List<Atom * VReg>()
    /// The object operand of every heap load / heap store node (`[R14 + ptr + offset]`).
    let heapDerefs = System.Collections.Generic.HashSet<VReg>()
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
        | LetPtrAdd(v, ptr, off, b) -> resolver.DefineSum(v, ptr, off); addDef v (Some (LowOp (IAdd W64))) [ptr; off]; countPlain v; work.Push b
        | Call(v, name, args, b) -> calls.Add((name, args)); countPlain v; work.Push b
        | LetLoad(v, w, ptr, b) -> loads.Add((v, w, ptr)); countPlain v; work.Push b
        | Store(W32, Vreg ptr, Vreg value, b) -> heapStores.Add((ptr, value)); work.Push b
        | Store(W64, ptr, Vreg value, b) -> wideStores.Add((ptr, value)); work.Push b
        | LetHeapLoad(v, _, ptr, _, b) ->
            (match ptr with Vreg r -> heapDerefs.Add r |> ignore | Lit _ -> ())
            countPlain v; work.Push b
        | HeapStore(_, ptr, _, _, b) ->
            (match ptr with Vreg r -> heapDerefs.Add r |> ignore | Lit _ -> ())
            work.Push b
        | LetICGet(v, _, _, _, b)
        | LetFuncAddr(v, _, b) | LetJsArgCount(v, b) | LetJsArgsBase(v, b)
        | LetJsPropGet(v, _, _, b) | LetJsPropGetDyn(v, _, _, b) | LetJsArrayGet(v, _, _, b)
        | LetJsNewArray(v, _, b) | LetFSharpPackedAggregate(v, _, _, b) | LetJsNewObject(v, _, b)
        | CallIndirect(v, _, _, b) | CallDirect(v, _, _, b)
        | JsCall(v, _, _, _, b) | JsCallIndirect(v, _, _, _, b) -> countPlain v; work.Push b
        | Label(_, b) | SetAllocPtr(_, b) | Store(_, _, _, b)
        | PushCatch(_, b) | PopCatch b
        | JsPropSet(_, _, _, b) | JsPropSetDyn(_, _, _, b) | JsArraySet(_, _, _, b) -> work.Push b
        | CaseJsBool(_, t, e) | CaseRawBool(_, t, e) -> work.Push t; work.Push e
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
        | Js.IR.LowIR.Return _ | Js.IR.LowIR.Goto _ | Throw _ | ThrowWithUnwind _ -> ()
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
    for i = 0 to paramClasses.Length - 1 do
        match paramClasses.[i] with
        | Some c -> cls.[i] <- c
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
                | Some (LowBuiltin ("heap_abs_from_ref" | "AllocBytes")), _ -> Some AddrObject
                | Some (LowBuiltin "AllocPtr"), _ -> Some AddrFresh
                | Some (LowOp (IAdd W64)), [a; b] ->
                    if isAddr a && not (isAddr b) then Some (derive a)
                    elif isAddr b && not (isAddr a) then Some (derive b)
                    elif isBase a && not (isLit b) && not (isBase b) then Some (if isArithmetic b then AddrUnknownBase else AddrObject)
                    elif isBase b && not (isLit a) && not (isBase a) then Some (if isArithmetic a then AddrUnknownBase else AddrObject)
                    else None
                | Some (LowOp (ISub W64)), [a; b] ->
                    if isAddr a && not (isAddr b) && not (isBase b) then Some (derive a) else None
                | Some (LowOp (IAnd W64)), [a; Lit m] when m < 0L -> if isAddr a then Some (derive a) else None
                | Some (LowOp (IAnd W64)), [Lit m; a] when m < 0L -> if isAddr a then Some (derive a) else None
                | None, [a] -> (match a with Vreg r when cls.ContainsKey r -> Some cls.[r] | _ -> None)
                | _ -> None
            match computed with
            | Some c ->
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
            | None -> ()
    let callArgs =
        [ for (name, args) in calls do
            for (i, a) in List.indexed args do
                match a with
                | Vreg v when cls.ContainsKey v ->
                    yield (name, i, (match cls.[v] with AddrObject -> AddrObject | AddrFresh -> AddrFresh | _ -> AddrUnknownBase))
                | _ -> () ]
    let knownRefs = System.Collections.Generic.HashSet<VReg>()
    for (v, prim, args) in defs do
        match prim, args with
        | Some (LowOp (IAdd W64)), [a; b] ->
            let deref x =
                match x with
                | Vreg r when not (arithmetic.Contains r) && not (heapBase.Contains r) && not (cls.ContainsKey r) ->
                    knownRefs.Add r |> ignore
                | _ -> ()
            if isBase a then deref b elif isBase b then deref a
        | Some (LowOp (ISub W64)), [Vreg a; b] when isBase b ->
            match cls.TryGetValue a with
            | true, (AddrObject | AddrFresh) -> knownRefs.Add v |> ignore
            | _ -> ()
        | _ -> ()
    // The object operand of a heap load / heap store is dereferenced by the node
    // itself: `[R14 + ptr + offset]` is the same dereference as `load (ptr + heapBase
    // + offset)`, only written as one node. QuoteLang code reads closure environments
    // and captured cells this way. The environment parameter of a lambda-lifted local
    // function (a direct-call function: its parameters are not roots by convention)
    // was dereferenced by nothing else, so it stayed in its register across every call
    // and allocation in the function - saved and restored like an integer - and the
    // next captured-variable access went through the environment's old copy
    // (BrowserNetworkRuntime.chainToTextAndRelease: `flushChunk` lost `out`, and a
    // 164 KB response body parsed as an object with no `streamingData`).
    // JS_GC_HEAPNODE_REFS=0 switches the rule off for comparison.
    if System.Environment.GetEnvironmentVariable "JS_GC_HEAPNODE_REFS" = "0" then heapDerefs.Clear()
    for r in heapDerefs do
        if not (arithmetic.Contains r) && not (heapBase.Contains r) && not (cls.ContainsKey r) then
            knownRefs.Add r |> ignore
    // Values computed by an integer operation, and copies of them.
    let opDefined = System.Collections.Generic.HashSet<VReg>()
    for (v, prim, _) in defs do
        match prim with
        | Some (LowOp _) -> opDefined.Add v |> ignore
        | _ -> ()
    let mutable grew = true
    while grew do
        grew <- false
        for (v, prim, args) in defs do
            match prim, args with
            | None, [Vreg a] when opDefined.Contains a && opDefined.Add v -> grew <- true
            | _ -> ()
    // Evidence that a value is an integer: it is compared for order, multiplied or
    // divided (a length, a count, an index). Shared between a vreg and its copies.
    let integerEvidence = System.Collections.Generic.HashSet<VReg>()
    for (_, prim, args) in defs do
        let integerOp =
            match prim with
            | Some (LowOp (ICmp(_, (Lt | Le | Gt | Ge)))) | Some (LowOp (ICmpU(_, (Lt | Le | Gt | Ge)))) -> true
            | Some (LowOp (IMul _ | IDiv _ | IDivU _ | IRem _ | IRemU _)) -> true
            | _ -> false
        if integerOp then
            for a in args do
                match a with
                | Vreg r -> integerEvidence.Add r |> ignore
                | Lit _ -> ()
    grew <- true
    while grew do
        grew <- false
        for (v, prim, args) in defs do
            match prim, args with
            | None, [Vreg a] ->
                if integerEvidence.Contains a && integerEvidence.Add v then grew <- true
                if integerEvidence.Contains v && integerEvidence.Add a then grew <- true
            | _ -> ()
    // `store32i slot (int32 x)` of a 64-bit x stores a width conversion of x:
    // (x << 32) >> 32, or x & 0xFFFFFFFF. The value stored is x.
    let singleDef = System.Collections.Generic.Dictionary<VReg, Primop option * Atom list>()
    for (v, prim, args) in defs do
        if (match plainDefCount.TryGetValue v with | true, 1 -> true | _ -> false) then singleDef.[v] <- (prim, args)
    let rec storedSource (v: VReg) (depth: int) : VReg =
        if depth > 4 then v
        else
            match singleDef.TryGetValue v with
            | true, (Some (LowOp (IShr W64 | IShrU W64)), [Vreg a; Lit 32L]) ->
                match singleDef.TryGetValue a with
                | true, (Some (LowOp (IShl W64)), [Vreg x; Lit 32L]) -> storedSource x (depth + 1)
                | _ -> v
            | true, (Some (LowOp (IAnd W64)), ([Vreg x; Lit 0xFFFFFFFFL] | [Lit 0xFFFFFFFFL; Vreg x])) -> storedSource x (depth + 1)
            | true, (None, [Vreg x]) -> storedSource x (depth + 1)
            | _ -> v
    for (ptr, stored) in heapStores do
        let value = storedSource stored 0
        if cls.ContainsKey ptr
           && not (opDefined.Contains value) && not (heapBase.Contains value) && not (cls.ContainsKey value)
           && not (integerEvidence.Contains value) then
            knownRefs.Add value |> ignore
    // A 64-bit load of a context field that holds a JS value.
    if runtimeContextAddress <> 0L && contextRootSlotOffsets.Count > 0 then
        for (v, w, ptr) in loads do
            match w, resolver.Const(ptr, 0) with
            | W64, Some addr when contextRootSlotOffsets.Contains (addr - runtimeContextAddress)
                                  && (match plainDefCount.TryGetValue v with | true, 1 -> true | _ -> false) ->
                knownRefs.Add v |> ignore
            | _ -> ()
    // A value stored into such a field is a JS value too: the field is scanned by the
    // collector, so storing anything else there would already be wrong. (The builtins
    // park an argument in a scratch root at entry and carry on with the parameter; a
    // parameter that was only parked and passed on - the setter of an accessor
    // definition - showed nothing and was no root in the callers either.)
    if runtimeContextAddress <> 0L && contextRootSlotOffsets.Count > 0 then
        for (ptr, stored) in wideStores do
            match resolver.Const(ptr, 0) with
            | Some addr when contextRootSlotOffsets.Contains (addr - runtimeContextAddress) ->
                let value = storedSource stored 0
                if not (opDefined.Contains value) && not (heapBase.Contains value) && not (cls.ContainsKey value)
                   && not (integerEvidence.Contains value) then
                    knownRefs.Add value |> ignore
            | _ -> ()
    // `int64 (load32i slot)` is the 32-bit load widened - `(x << 32) >> 32` or
    // `x & 0xFFFFFFFF` - and is the value the code goes on to use. The load itself is a
    // root by its kind; its widened form is the same JS value (unless it is used as an
    // integer). Only the load was a root: the getter read out of a property slot, held
    // in its widened form across the allocation of a descriptor object, was not.
    let load32 = System.Collections.Generic.HashSet<VReg>()
    for (v, w, _) in loads do
        if w = W32 then load32.Add v |> ignore
    for kv in singleDef do
        let v = kv.Key
        let source = storedSource v 0
        if source <> v && load32.Contains source
           && not (integerEvidence.Contains v) && not (integerEvidence.Contains source)
           && not (cls.ContainsKey v) && not (heapBase.Contains v) then
            knownRefs.Add v |> ignore
    // The same for a dereference: `(x & 0xFFFFFFFF) + heapBase` dereferences x.
    for v in Seq.toArray knownRefs do
        let source = storedSource v 0
        if source <> v && not (heapBase.Contains source) && not (cls.ContainsKey source)
           && not (arithmetic.Contains source) && not (integerEvidence.Contains source) then
            knownRefs.Add source |> ignore
    let defKinds = System.Collections.Generic.Dictionary<VReg, string>()
    for (v, prim, args) in defs do
        let kind =
            match prim, args with
            | None, [Lit _] -> "literal"
            | None, _ -> "copy"
            | Some (LowOp _), _ -> "op"
            | Some p, _ -> (match LowIR.primopBuiltinName p with Some name -> "builtin " + name | None -> "other")
        match defKinds.TryGetValue v with
        | true, old when old <> kind -> defKinds.[v] <- old + "|" + kind
        | _ -> defKinds.[v] <- kind
    for (v, w, ptr) in loads do
        let kind =
            match w, resolver.Const(ptr, 0) with
            | W64, Some addr when runtimeContextAddress <> 0L && addr >= runtimeContextAddress && addr < runtimeContextAddress + int64 Context.size ->
                sprintf "load64 ctx+%d" (addr - runtimeContextAddress)
            | W64, _ -> "load64"
            | W32, _ -> "load32"
            | _ -> "load8/16"
        defKinds.[v] <- kind
    for (name, _) in calls do ignore name
    { Classes = cls; CallArgs = callArgs; KnownRefs = knownRefs; HeapBase = heapBase; DefKinds = defKinds }

/// True if `node` is a point where the collector can run, as far as this function
/// can tell. `v` is the vreg the node binds.
let private safepointOfNode (builtins: BuiltinRegistry) (functionMaySafepoints: Map<string, bool>) (node: Expr) : (VReg * string) option =
    match node with
    | LetPrim(v, prim, args, _) ->
        match normalizeSemanticPrimop prim with
        | LowBuiltin ("AllocPtr" | "AllocBytes" as name) -> Some (v, name)
        | LowBuiltin name when isFSharpAggregateAllocationConstructor name || lowBuiltinEmitsCallSafepoint builtins name args ->
            Some (v, "call " + name)
        | LowJsOp op -> Some (v, sprintf "jsop %A" op)
        | _ -> None
    | LetAllocPtr(v, _) -> Some (v, "AllocPtr")
    | LetJsNewArray(v, _, _) | LetFSharpPackedAggregate(v, _, _, _) -> Some (v, "new-array")
    | Call(v, name, _, _) ->
        if Map.tryFind name functionMaySafepoints |> Option.defaultValue true then Some (v, "call-fn " + name) else None
    | CallDirect(v, _, _, _) -> Some (v, "call-direct")
    | CallIndirect(v, _, _, _) -> Some (v, "call-indirect")
    | JsCall(v, name, _, _, _) -> Some (v, "jscall " + name)
    | JsCallIndirect(v, _, _, _, _) -> Some (v, "jscall-indirect")
    | LetICGet(v, _, _, _, _) -> Some (v, "ic-get")
    | LetJsPropGet(v, _, _, _) | LetJsPropGetDyn(v, _, _, _) -> Some (v, "prop-get")
    | _ -> None

/// For every safepoint node of `body` (by reference): the raw addresses live after it.
let private addressesLiveAcrossSafepoints
    (builtins: BuiltinRegistry)
    (functionMaySafepoints: Map<string, bool>)
    labelLiveIns
    (classes: System.Collections.Generic.Dictionary<VReg, AddrClass>)
    (body: Expr)
    : System.Collections.Generic.List<Expr * string * VReg list> =
    let found = System.Collections.Generic.List<Expr * string * VReg list>()
    if classes.Count > 0 then
        computeSafepointRoots
            (fun node bodyFree ->
                match safepointOfNode builtins functionMaySafepoints node with
                | Some (v, kind) ->
                    let live = Set.remove v bodyFree |> Set.filter classes.ContainsKey |> Set.toList
                    if not live.IsEmpty then found.Add((node, kind, live))
                | None -> ()
                None)
            labelLiveIns
            body
        |> ignore
    found

/// Findings of the raw-heap-pointer lint, accumulated per process (tests read them).
let rawHeapPointerFindings = System.Collections.Generic.List<RawHeapPointerFinding>()

/// Rewrite `body` so that no raw heap address is live across a safepoint (see the
/// comment block above). Returns the body unchanged when there is nothing to do.
let private rematerializeAddressesInBody
    (builtins: BuiltinRegistry)
    (functionMaySafepoints: Map<string, bool>)
    (funcName: string)
    (paramCount: int)
    (paramClasses: AddrClass option array)
    (body: Expr)
    : Expr =
    let analysis = analyseRawHeapAddresses paramClasses body
    let classes = analysis.Classes
    // JS_GC_REMAT_DUMP=<substring of a function name>: print the function as the
    // safepoint passes see it, and what they classified (development aid).
    (match System.Environment.GetEnvironmentVariable "JS_GC_REMAT_DUMP" with
     | null | "" -> ()
     | wanted when funcName.Contains wanted ->
        eprintfn "[gc-remat-dump] func=%s ctx=0x%X classes=%s rawints=%s knownrefs=%s"
            funcName runtimeContextAddress
            (classes |> Seq.map (fun kv -> sprintf "v%d:%s" kv.Key (addrClassName kv.Value)) |> String.concat ",")
            (computeRawIntegerVRegs paramCount body |> Seq.sort |> Seq.map (sprintf "v%d") |> String.concat ",")
            (analysis.KnownRefs |> Seq.sort |> Seq.map (sprintf "v%d") |> String.concat ",")
        // One line per node (%A elides a deeply nested body).
        let atom = function Vreg v -> sprintf "v%d" v | Lit n -> sprintf "%d" n
        let atoms (xs: Atom list) = xs |> List.map atom |> String.concat ", "
        let rec dump (indent: string) (e: Expr) =
            let line fmt = Printf.kprintf (fun text -> eprintfn "[gc-remat-dump] %s%s" indent text) fmt
            match e with
            | LetAtom(v, a, b) -> line "v%d = %s" v (atom a); dump indent b
            | LetPrim(v, prim, args, b) -> line "v%d = %A(%s)" v prim (atoms args); dump indent b
            | LetLoad(v, w, ptr, b) -> line "v%d = load %A [%s]" v w (atom ptr); dump indent b
            | LetHeapLoad(v, w, ptr, off, b) -> line "v%d = heapload %A [%s+%d]" v w (atom ptr) off; dump indent b
            | LetPtrAdd(v, ptr, off, b) -> line "v%d = %s + %s" v (atom ptr) (atom off); dump indent b
            | LetAllocPtr(v, b) -> line "v%d = allocptr" v; dump indent b
            | Store(w, ptr, value, b) -> line "store %A [%s] <- %s" w (atom ptr) (atom value); dump indent b
            | HeapStore(w, ptr, off, value, b) -> line "heapstore %A [%s+%d] <- %s" w (atom ptr) off (atom value); dump indent b
            | Call(v, name, args, b) -> line "v%d = call %s(%s)" v name (atoms args); dump indent b
            | CallIndirect(v, addr, args, b) -> line "v%d = callindirect %s(%s)" v (atom addr) (atoms args); dump indent b
            | CaseRawBool(c, t, f) | CaseJsBool(c, t, f) ->
                line "if %s" (atom c); dump (indent + "  ") t
                line "else"; dump (indent + "  ") f
            | MultiLabel blocks ->
                for (name, pars, body) in blocks do
                    line "label %s(%s):" name (pars |> List.map (sprintf "v%d") |> String.concat ", ")
                    dump (indent + "  ") body
            | Loop(vars, inits, _, body, after) ->
                line "loop (%s) = (%s)" (vars |> List.map (sprintf "v%d") |> String.concat ", ") (atoms inits)
                dump (indent + "  ") body
                line "after loop"; dump indent after
            | GotoArgs(name, args) -> line "goto %s(%s)" name (atoms args)
            | LowIR.Goto name -> line "goto %s" name
            | LowIR.Return a -> line "return %s" (atom a)
            | Label(name, b) -> line "label %s" name; dump indent b
            | SetAllocPtr(a, b) -> line "setallocptr %s" (atom a); dump indent b
            | PushCatch(handler, b) -> line "pushcatch %s" handler; dump indent b
            | PopCatch b -> line "popcatch"; dump indent b
            | PushCatchFrame(_, handler, b, after) ->
                line "try (handler %s)" handler; dump (indent + "  ") b
                line "after try"; dump indent after
            | JsCall(v, name, thisArg, args, b) -> line "v%d = jscall %s(this=%s; %s)" v name (atom thisArg) (atoms args); dump indent b
            | JsCallIndirect(v, addr, thisArg, args, b) -> line "v%d = jscallindirect %s(this=%s; %s)" v (atom addr) (atom thisArg) (atoms args); dump indent b
            | LetFuncAddr(v, name, b) -> line "v%d = funcaddr %s" v name; dump indent b
            | Throw(label, value) -> line "throw %s -> %s" (atom value) label
            | ThrowWithUnwind(_, value) -> line "throw-unwind %s" (atom value)
            | other ->
                let text = sprintf "%A" other
                line "%s" (text.Substring(0, min text.Length 160).Replace("\n", " "))
        dump "  " body
     | _ -> ())
    if classes.Count = 0 then body
    else
        let labelLiveIns = computeLabelLiveIns body
        let sites = addressesLiveAcrossSafepoints builtins functionMaySafepoints labelLiveIns classes body
        if sites.Count = 0 then body
        else
            let bySite = System.Collections.Generic.Dictionary<Expr, string * VReg list>(HashIdentity.Reference)
            for (node, kind, live) in sites do bySite.[node] <- (kind, live)
            let mutable nextVReg =
                let counts = computeVRegBindCounts body
                let mutable m = paramCount - 1
                for kv in counts do if kv.Key > m then m <- kv.Key
                for kv in classes do if kv.Key > m then m <- kv.Key
                m + 1
            let fresh () =
                let v = nextVReg
                nextVReg <- nextVReg + 1
                v
            /// (code before the safepoint, code after it) as wrappers.
            let plan (kind: string) (live: VReg list) : (Expr -> Expr) * (Expr -> Expr) * VReg list =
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
                    let f =
                        { Function = funcName
                          Safepoint = kind
                          Live = unknown |> Seq.map (fun v -> v, addrClassName classes.[v]) |> List.ofSeq }
                    rawHeapPointerFindings.Add f
                    if rawPtrLintMode.Value <> 0 then
                        eprintfn "[gc-rawptr-lint] func=%s safepoint=%s live=%s"
                            f.Function f.Safepoint
                            (f.Live |> List.map (fun (v, how) -> sprintf "v%d(%s)" v how) |> String.concat ",")
                    if rawPtrLintMode.Value = 2 then
                        failwithf "raw heap address with no known base object is live across a safepoint (%s) in %s" kind funcName
                let offs = interiors |> Seq.map (fun (d, b) -> d, b, fresh ()) |> List.ofSeq
                let refs = objects |> Seq.map (fun o -> o, fresh ()) |> List.ofSeq
                let before (rest: Expr) =
                    let withRefs =
                        List.foldBack (fun (o, r) acc -> LetPrim(r, LowBuiltin gcAddrToRefBuiltin, [Vreg o], acc)) refs rest
                    List.foldBack (fun (d, b, off) acc -> LetPrim(off, LowOp (ISub W64), [Vreg d; Vreg b], acc)) offs withRefs
                let after (rest: Expr) =
                    let withInteriors =
                        List.foldBack (fun (d, b, off) acc -> LetPrim(d, LowOp (IAdd W64), [Vreg b; Vreg off], acc)) offs rest
                    List.foldBack (fun (o, r) acc -> LetPrim(o, LowBuiltin gcRefToAddrBuiltin, [Vreg r; Vreg o], acc)) refs withInteriors
                before, after, (objects |> Seq.filter (fun o -> classes.[o] = AddrFresh) |> List.ofSeq)
            let rec rewrite (expr: Expr) : Expr =
                let frames = System.Collections.Generic.Stack<Expr -> Expr>()
                let mutable cur = expr
                let mutable result = Unchecked.defaultof<Expr>
                let mutable finished = false
                /// A linear node: `rebuild` puts a new body under it.
                let linear (node: Expr) (b: Expr) (rebuild: Expr -> Expr) =
                    match bySite.TryGetValue node with
                    | true, (kind, live) ->
                        let (before, after, freshObjects) = plan kind live
                        // A read of the allocation pointer does not collect while one
                        // of these is an allocation in progress (genPrimop "AllocPtr").
                        let rebuild =
                            match node with
                            | LetAllocPtr(v, _) | LetPrim(v, LowBuiltin "AllocPtr", [], _) when not freshObjects.IsEmpty ->
                                fun b' -> LetPrim(v, LowBuiltin "AllocPtr", freshObjects |> List.map Vreg, b')
                            | _ -> rebuild
                        frames.Push(fun b' -> before (rebuild (after b')))
                    | false, _ -> frames.Push rebuild
                    cur <- b
                while not finished do
                    let node = cur
                    match node with
                    | LetAtom(v, a, b) -> linear node b (fun b' -> LetAtom(v, a, b'))
                    | LetPrim(v, p, args, b) -> linear node b (fun b' -> LetPrim(v, p, args, b'))
                    | Label(n, b) -> linear node b (fun b' -> Label(n, b'))
                    | Call(v, f, args, b) -> linear node b (fun b' -> Call(v, f, args, b'))
                    | CallIndirect(v, addr, args, b) -> linear node b (fun b' -> CallIndirect(v, addr, args, b'))
                    | CallDirect(v, addr, args, b) -> linear node b (fun b' -> CallDirect(v, addr, args, b'))
                    | JsCall(v, f, t, args, b) -> linear node b (fun b' -> JsCall(v, f, t, args, b'))
                    | JsCallIndirect(v, addr, t, args, b) -> linear node b (fun b' -> JsCallIndirect(v, addr, t, args, b'))
                    | LetAllocPtr(v, b) -> linear node b (fun b' -> LetAllocPtr(v, b'))
                    | SetAllocPtr(a, b) -> linear node b (fun b' -> SetAllocPtr(a, b'))
                    | LetLoad(v, w, ptr, b) -> linear node b (fun b' -> LetLoad(v, w, ptr, b'))
                    | Store(w, ptr, value, b) -> linear node b (fun b' -> Store(w, ptr, value, b'))
                    | LetPtrAdd(v, ptr, off, b) -> linear node b (fun b' -> LetPtrAdd(v, ptr, off, b'))
                    | LetHeapLoad(v, w, ptr, off, b) -> linear node b (fun b' -> LetHeapLoad(v, w, ptr, off, b'))
                    | HeapStore(w, ptr, off, value, b) -> linear node b (fun b' -> HeapStore(w, ptr, off, value, b'))
                    | LetICGet(v, o, h, ic, b) -> linear node b (fun b' -> LetICGet(v, o, h, ic, b'))
                    | LetFuncAddr(v, f, b) -> linear node b (fun b' -> LetFuncAddr(v, f, b'))
                    | LetJsArgCount(v, b) -> linear node b (fun b' -> LetJsArgCount(v, b'))
                    | LetJsArgsBase(v, b) -> linear node b (fun b' -> LetJsArgsBase(v, b'))
                    | PushCatch(h, b) -> linear node b (fun b' -> PushCatch(h, b'))
                    | PopCatch b -> linear node b (fun b' -> PopCatch b')
                    | LetJsPropGet(v, o, prop, b) -> linear node b (fun b' -> LetJsPropGet(v, o, prop, b'))
                    | LetJsPropGetDyn(v, o, k, b) -> linear node b (fun b' -> LetJsPropGetDyn(v, o, k, b'))
                    | JsPropSet(o, prop, value, b) -> linear node b (fun b' -> JsPropSet(o, prop, value, b'))
                    | JsPropSetDyn(o, k, value, b) -> linear node b (fun b' -> JsPropSetDyn(o, k, value, b'))
                    | LetJsArrayGet(v, a, i, b) -> linear node b (fun b' -> LetJsArrayGet(v, a, i, b'))
                    | JsArraySet(a, i, value, b) -> linear node b (fun b' -> JsArraySet(a, i, value, b'))
                    | LetJsNewArray(v, elems, b) -> linear node b (fun b' -> LetJsNewArray(v, elems, b'))
                    | LetFSharpPackedAggregate(v, c, elems, b) -> linear node b (fun b' -> LetFSharpPackedAggregate(v, c, elems, b'))
                    | LetJsNewObject(v, props, b) -> linear node b (fun b' -> LetJsNewObject(v, props, b'))
                    | CaseJsBool(c, t, e) ->
                        let t' = rewrite t
                        frames.Push(fun e' -> CaseJsBool(c, t', e'))
                        cur <- e
                    | CaseRawBool(c, t, e) ->
                        let t' = rewrite t
                        frames.Push(fun e' -> CaseRawBool(c, t', e'))
                        cur <- e
                    | MultiLabel blocks ->
                        result <- MultiLabel(blocks |> List.map (fun (n, pars, b) -> (n, pars, rewrite b)))
                        finished <- true
                    | Loop(vars, inits, cond, b, after) ->
                        let b' = rewrite b
                        frames.Push(fun after' -> Loop(vars, inits, cond, b', after'))
                        cur <- after
                    | PushCatchFrame(ctxAddr, h, b, after) ->
                        let b' = rewrite b
                        frames.Push(fun after' -> PushCatchFrame(ctxAddr, h, b', after'))
                        cur <- after
                    | Js.IR.LowIR.Return _ | Js.IR.LowIR.Goto _ | Js.IR.LowIR.GotoArgs _ | Throw _ | ThrowWithUnwind _ ->
                        result <- node
                        finished <- true
                while frames.Count > 0 do
                    result <- frames.Pop() result
                result
            rewrite body

/// Whole-program driver: parameter classes are propagated from call sites, then
/// each function body (and main) is rewritten.
/// References by use (AddrAnalysis.KnownRefs), per function and for "<main>". Run on
/// the program while join parameters are still parameters.
///
/// The int64-style runtime builtins have no types. A parameter or a 64-bit load was
/// a root only if the body passed it to something that demanded one; a parameter
/// that the body just dereferenced (`obj + heapBase`) was not, so a collection at
/// the builtin's first allocation left it pointing at the old copy - saved and
/// restored around the collector call like any other register.
let private computeKnownRefVRegs (prog: Program) : Map<string, System.Collections.Generic.HashSet<VReg>> =
    if runtimeContextAddress = 0L || System.Environment.GetEnvironmentVariable "JS_GC_KNOWNREFS" = "0" then Map.empty
    else
        let one (body: Expr) = (analyseRawHeapAddresses [||] body).KnownRefs
        (("<main>", one prog.Main) :: (prog.Functions |> List.map (fun f -> f.Name, one f.Body)))
        |> Map.ofList

/// Lint (JS_GC_RAWPTR_LINT): values that are live across a safepoint and are
/// neither roots, nor provably integers, nor addresses the rematerialisation
/// rebuilds, nor constants or arithmetic results. What is left is of unknown kind:
/// a hash, a count, a context address - or a reference that nothing proved to be
/// one (a parameter that is only passed on to an unknown callee, or returned; a
/// 64-bit load of a context slot that holds a JS value). The second kind is a bug
/// if the value is used after the safepoint; the list is the audit list.
type UnrootedValueFinding = {
    Function: string
    Safepoint: string
    Live: (VReg * string) list
}

let unrootedValueFindings = System.Collections.Generic.List<UnrootedValueFinding>()

let private lintUnrootedValuesInBody
    (builtins: BuiltinRegistry)
    (functionMaySafepoints: Map<string, bool>)
    (funcName: string)
    (paramCount: int)
    (paramRoots: bool array)
    (roots: Set<VReg>)
    (body: Expr) =
    let analysis = analyseRawHeapAddresses [||] body
    let raw = computeRawIntegerVRegs paramCount body
    let kindOf v =
        if v < paramCount then "param"
        else match analysis.DefKinds.TryGetValue v with | true, k -> k | _ -> "other"
    let suspicious v =
        not (Set.contains v roots)
        && not (v < paramCount && v < paramRoots.Length && paramRoots.[v])
        && not (raw.Contains v)
        && not (analysis.Classes.ContainsKey v)
        && not (analysis.HeapBase.Contains v)
        && (match kindOf v with
            | "literal" | "op" | "load8/16" -> false
            | k -> not (k.StartsWith "builtin AllocPtr") && not (k.StartsWith "builtin CtxPtr"))
    computeSafepointRoots
        (fun node bodyFree ->
            match safepointOfNode builtins functionMaySafepoints node with
            | Some (v, kind) ->
                let live = Set.remove v bodyFree |> Set.filter suspicious |> Set.toList
                if not live.IsEmpty then
                    let f = { Function = funcName; Safepoint = kind; Live = live |> List.map (fun v -> v, kindOf v) }
                    unrootedValueFindings.Add f
                    eprintfn "[gc-unrooted-lint] func=%s safepoint=%s live=%s"
                        funcName kind (f.Live |> List.map (fun (v, k) -> sprintf "v%d(%s)" v k) |> String.concat ",")
            | None -> ()
            None)
        (computeLabelLiveIns body)
        body
    |> ignore

let private knownRefsOf (knownRefs: Map<string, System.Collections.Generic.HashSet<VReg>>) (name: string) =
    match Map.tryFind name knownRefs with
    | Some set -> set
    | None -> System.Collections.Generic.HashSet<VReg>()

let private rematerializeAddressesAcrossSafepoints (builtins: BuiltinRegistry) (functionMaySafepoints: Map<string, bool>) (prog: Program) : Program =
    if not addressRematEnabled.Value then prog
    else
        let funcs = prog.Functions |> List.toArray
        let paramClasses = System.Collections.Generic.Dictionary<string, AddrClass option array>(System.StringComparer.Ordinal)
        for f in funcs do paramClasses.[f.Name] <- Array.create f.Params None
        let mutable changed = true
        let mutable rounds = 0
        // Only functions that are passed an address need more than the first round.
        let mutable pending = funcs |> Array.map (fun f -> f.Name) |> Set.ofArray
        while changed && rounds < 8 do
            changed <- false
            rounds <- rounds + 1
            let mutable next = Set.empty
            for f in funcs do
                if Set.contains f.Name pending then
                    let analysis = analyseRawHeapAddresses paramClasses.[f.Name] f.Body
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
                    { f with Body = rematerializeAddressesInBody builtins functionMaySafepoints f.Name f.Params paramClasses.[f.Name] f.Body })
            Main = rematerializeAddressesInBody builtins functionMaySafepoints "<main>" 0 [||] prog.Main }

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

    let rec exprMaySafepoint (known: Map<string, bool>) expr =
        match expr with
        | LetAtom(_, _, body)
        | LetLoad(_, _, _, body)
        | LetPtrAdd(_, _, _, body)
        | LetHeapLoad(_, _, _, _, body)
        | Store(_, _, _, body)
        | HeapStore(_, _, _, _, body)
        | SetAllocPtr(_, body)
        | LetFuncAddr(_, _, body)
        | LetJsArgCount(_, body)
        | LetJsArgsBase(_, body)
        | LetJsPropGet(_, _, _, body)
        | LetJsPropGetDyn(_, _, _, body)
        | LetJsArrayGet(_, _, _, body)
        | LetJsNewObject(_, _, body)
        | JsPropSet(_, _, _, body)
        | JsPropSetDyn(_, _, _, body)
        | JsArraySet(_, _, _, body)
        | PushCatch(_, body)
        | PopCatch body
        | Label(_, body) ->
            exprMaySafepoint known body
        | LetPrim(_, LowBuiltin name, args, body) ->
            name = "AllocPtr"
            // AllocBytes collects when the nursery has no room, exactly like AllocPtr
            // (genPrimop "alloc-bytes"). It was missing here, so a helper whose only
            // safepoint was an Arr.create / Str.create was called without a root frame.
            || name = "AllocBytes"
            || lowBuiltinEmitsCallSafepoint builtins name args
            || isFSharpAggregateAllocationConstructor name
            || (match tryPackInlineBuiltin name with Some entry -> entry.Allocates | None -> false)
            || exprMaySafepoint known body
        | LetPrim(_, _, _, body) ->
            exprMaySafepoint known body
        | LetICGet _ ->
            true
        | LetAllocPtr _ ->
            true
        | LetJsNewArray _ ->
            true
        | LetFSharpPackedAggregate _ ->
            true
        | Call(_, name, _, body)
        | JsCall(_, name, _, _, body) ->
            functionMaySafepoint known name || exprMaySafepoint known body
        | CallIndirect _
        | CallDirect _
        | JsCallIndirect _ ->
            true
        | PushCatchFrame(_, _, body, afterBody)
        | Loop(_, _, _, body, afterBody)
        | CaseJsBool(_, body, afterBody)
        | CaseRawBool(_, body, afterBody) ->
            exprMaySafepoint known body || exprMaySafepoint known afterBody
        | MultiLabel blocks ->
            blocks |> List.exists (fun (_, _, body) -> exprMaySafepoint known body)
        | LowIR.Return _
        | LowIR.Goto _
        | LowIR.GotoArgs _
        | LowIR.Throw _
        | LowIR.ThrowWithUnwind _ ->
            false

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

    match System.Environment.GetEnvironmentVariable("JS_CODEGEN_MAY_GC_TRACE") with
    | null | "" -> ()
    | filter ->
        known
        |> Map.toList
        |> List.filter (fun (name, _) -> filter = "1" || name.Contains(filter))
        |> List.iter (fun (name, mayGc) ->
            eprintfn "[codegen-may-gc] %s -> %b" name mayGc)

    known

let rec private ensurePopCatchOnNormalExit (localLabels: Set<string>) (expr: Expr) : Expr =
    match expr with
    | Js.IR.LowIR.Return _ ->
        PopCatch(expr)
    | Js.IR.LowIR.Goto name when not (Set.contains name localLabels) ->
        PopCatch(expr)
    | Js.IR.LowIR.GotoArgs(name, _) when not (Set.contains name localLabels) ->
        PopCatch(expr)
    | LetAtom(v, a, b) -> LetAtom(v, a, ensurePopCatchOnNormalExit localLabels b)
    | LetPrim(v, p, args, b) -> LetPrim(v, p, args, ensurePopCatchOnNormalExit localLabels b)
    | LetLoad(v, w, ptr, b) -> LetLoad(v, w, ptr, ensurePopCatchOnNormalExit localLabels b)
    | Store(w, ptr, value, b) -> Store(w, ptr, value, ensurePopCatchOnNormalExit localLabels b)
    | LetPtrAdd(v, ptr, off, b) -> LetPtrAdd(v, ptr, off, ensurePopCatchOnNormalExit localLabels b)
    | LetHeapLoad(v, w, ptr, off, b) -> LetHeapLoad(v, w, ptr, off, ensurePopCatchOnNormalExit localLabels b)
    | HeapStore(w, ptr, off, value, b) -> HeapStore(w, ptr, off, value, ensurePopCatchOnNormalExit localLabels b)
    | LetAllocPtr(v, b) -> LetAllocPtr(v, ensurePopCatchOnNormalExit localLabels b)
    | SetAllocPtr(a, b) -> SetAllocPtr(a, ensurePopCatchOnNormalExit localLabels b)
    | LetJsArgCount(v, b) -> LetJsArgCount(v, ensurePopCatchOnNormalExit localLabels b)
    | LetJsArgsBase(v, b) -> LetJsArgsBase(v, ensurePopCatchOnNormalExit localLabels b)
    | LetJsPropGet(v, o, p, b) -> LetJsPropGet(v, o, p, ensurePopCatchOnNormalExit localLabels b)
    | LetJsPropGetDyn(v, o, k, b) -> LetJsPropGetDyn(v, o, k, ensurePopCatchOnNormalExit localLabels b)
    | JsPropSet(o, p, value, b) -> JsPropSet(o, p, value, ensurePopCatchOnNormalExit localLabels b)
    | JsPropSetDyn(o, k, value, b) -> JsPropSetDyn(o, k, value, ensurePopCatchOnNormalExit localLabels b)
    | LetJsArrayGet(v, arr, idx, b) -> LetJsArrayGet(v, arr, idx, ensurePopCatchOnNormalExit localLabels b)
    | JsArraySet(arr, idx, value, b) -> JsArraySet(arr, idx, value, ensurePopCatchOnNormalExit localLabels b)
    | LetJsNewArray(v, elems, b) -> LetJsNewArray(v, elems, ensurePopCatchOnNormalExit localLabels b)
    | LetFSharpPackedAggregate(v, ctorName, elems, b) -> LetFSharpPackedAggregate(v, ctorName, elems, ensurePopCatchOnNormalExit localLabels b)
    | LetJsNewObject(v, props, b) -> LetJsNewObject(v, props, ensurePopCatchOnNormalExit localLabels b)
    | LetICGet(v, o, h, d, b) -> LetICGet(v, o, h, d, ensurePopCatchOnNormalExit localLabels b)
    | Call(v, f, args, b) -> Call(v, f, args, ensurePopCatchOnNormalExit localLabels b)
    | CallIndirect(v, addr, args, b) -> CallIndirect(v, addr, args, ensurePopCatchOnNormalExit localLabels b)
    | CallDirect(v, addr, args, b) -> CallDirect(v, addr, args, ensurePopCatchOnNormalExit localLabels b)
    | JsCall(v, f, thisArg, args, b) -> JsCall(v, f, thisArg, args, ensurePopCatchOnNormalExit localLabels b)
    | JsCallIndirect(v, addr, thisArg, args, b) -> JsCallIndirect(v, addr, thisArg, args, ensurePopCatchOnNormalExit localLabels b)
    | CaseJsBool(cond, thn, els) ->
        CaseJsBool(cond, ensurePopCatchOnNormalExit localLabels thn, ensurePopCatchOnNormalExit localLabels els)
    | CaseRawBool(cond, thn, els) ->
        CaseRawBool(cond, ensurePopCatchOnNormalExit localLabels thn, ensurePopCatchOnNormalExit localLabels els)
    | MultiLabel blocks ->
        MultiLabel(blocks |> List.map (fun (name, pars, b) -> (name, pars, ensurePopCatchOnNormalExit localLabels b)))
    | Loop(loopVars, initVals, cond, body, after) ->
        Loop(loopVars, initVals, cond, ensurePopCatchOnNormalExit localLabels body, ensurePopCatchOnNormalExit localLabels after)
    | Label(name, body) ->
        Label(name, ensurePopCatchOnNormalExit localLabels body)
    | PushCatchFrame(ctxAddr, handler, body, afterBody) ->
        PushCatchFrame(
            ctxAddr,
            handler,
            ensurePopCatchOnNormalExit localLabels body,
            ensurePopCatchOnNormalExit localLabels afterBody
        )
    // Already-popped region: keep as-is to avoid double-pop.
    | PopCatch _ ->
        expr
    | PushCatch(handler, body) ->
        PushCatch(handler, ensurePopCatchOnNormalExit localLabels body)
    | Js.IR.LowIR.Return _ | Js.IR.LowIR.Goto _ | Js.IR.LowIR.GotoArgs _ | Throw _ | ThrowWithUnwind _ | LetFuncAddr(_, _, _) ->
        expr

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

let genHeapWriteBarrierFromRaxRcx prefix writeResult =
    let ctxCardTableBase = 40
    let ctxYoungFromBase = 64
    let ctxYoungSize = 80
    let ctxOldGenBase = 88
    let ctxOldGenEnd = 104
    let ctxDirtyCardMin = 376
    let ctxDirtyCardMax = 384
    let p = freshGuardLabel prefix
    let entry = p + "_entry"
    let nonZero = p + "_non_zero"
    let oldEnd = p + "_old_end"
    let childBase = p + "_child_base"
    let childDelta = p + "_child_delta"
    let mark = p + "_mark"
    let minCheck = p + "_min_check"
    let minCompare = p + "_min_compare"
    let updateMin = p + "_update_min"
    let maxLoad = p + "_max_load"
    let maxCompare = p + "_max_compare"
    let updateMax = p + "_update_max"
    let doneLabel = p + "_done"
    let doneBlock =
        if writeResult then
            Instr(X64.movImm64 Reg.RAX 3UL)
        else
            Nil
    LabelBlock [
        (entry, seqList [
            Instr(X64.testRegReg Reg.RCX Reg.RCX)
            Br(Cond.CZero Reg.RCX, doneLabel, nonZero)
        ])
        (nonZero, seqList [
            Instr(X64.movRegReg Reg.RDX Reg.RCX)
            Instr(andImmBest Reg.RDX 7)
            Br(Cond.CNotZero Reg.RDX, doneLabel, oldEnd)
        ])
        (oldEnd, seqList [
            loadContextField Reg.RDX ctxOldGenBase
            Br(Cond.CBelow(Reg.RAX, Reg.RDX), doneLabel, childBase)
        ])
        (childBase, seqList [
            loadContextField Reg.RDX ctxOldGenEnd
            Br(Cond.CBelow(Reg.RAX, Reg.RDX), childDelta, doneLabel)
        ])
        (childDelta, seqList [
            Instr(X64.addRegReg Reg.RCX heapBaseReg)
            loadContextField Reg.RDX ctxYoungFromBase
            Br(Cond.CBelow(Reg.RCX, Reg.RDX), doneLabel, mark)
        ])
        (mark, seqList [
            Instr(subRegReg Reg.RCX Reg.RDX)
            loadContextField Reg.RDX ctxYoungSize
            Br(Cond.CBelow(Reg.RCX, Reg.RDX), minCheck, doneLabel)
        ])
        (minCheck, seqList [
            Instr(subRegReg Reg.RAX heapBaseReg)
            Instr(X64.shrImm Reg.RAX 9)
            loadContextField Reg.RDX ctxCardTableBase
            Instr(X64.addRegReg Reg.RDX Reg.RAX)
            Instr(X64.movImm64 Reg.RCX 1UL)
            Instr(movMemReg8 Reg.RDX Reg.RCX)
            loadContextField Reg.RDX ctxDirtyCardMin
            Instr(X64.xorRegReg Reg.RCX Reg.RCX)
            Br(Cond.CLess(Reg.RDX, Reg.RCX), updateMin, minCompare)
        ])
        (minCompare, seqList [
            Br(Cond.CBelow(Reg.RAX, Reg.RDX), updateMin, maxLoad)
        ])
        (updateMin, seqList [
            storeContextField ctxDirtyCardMin Reg.RAX
            Goto maxLoad
        ])
        (maxLoad, seqList [
            loadContextField Reg.RDX ctxDirtyCardMax
            Instr(X64.xorRegReg Reg.RCX Reg.RCX)
            Br(Cond.CLess(Reg.RDX, Reg.RCX), updateMax, maxCompare)
        ])
        (maxCompare, seqList [
            Br(Cond.CBelow(Reg.RDX, Reg.RAX), updateMax, doneLabel)
        ])
        (updateMax, seqList [
            storeContextField ctxDirtyCardMax Reg.RAX
            Goto doneLabel
        ])
        (doneLabel, doneBlock)
    ]

let appendHeapWriteBarrierFromRaxRcxRaw (b: RawCodeBuilder) =
    let ctxCardTableBase = 40
    let ctxYoungFromBase = 64
    let ctxYoungSize = 80
    let ctxOldGenBase = 88
    let ctxOldGenEnd = 104
    let ctxDirtyCardMin = 376
    let ctxDirtyCardMax = 384
    let p = freshGuardLabel "fsharp_array_wb"
    let emit bytes = b.Emit(bytes)
    let label suffix = b.Label(p + "_" + suffix)
    let jmpNear suffix = b.Jmp(p + "_" + suffix)
    let jeNear suffix = b.Jcc(0x84uy, p + "_" + suffix)
    let jneNear suffix = b.Jcc(0x85uy, p + "_" + suffix)
    let jbNear suffix = b.Jcc(0x82uy, p + "_" + suffix)
    let jaeNear suffix = b.Jcc(0x83uy, p + "_" + suffix)
    let jlNear suffix = b.Jcc(0x8Cuy, p + "_" + suffix)

    emit (X64.testRegReg Reg.RCX Reg.RCX)
    jeNear "done"
    emit (X64.movRegReg Reg.RDX Reg.RCX)
    emit (andImmBest Reg.RDX 7)
    jneNear "done"

    emit (loadContextFieldBytes Reg.RDX ctxOldGenBase)
    emit (X64.cmpRegReg Reg.RAX Reg.RDX)
    jbNear "done"
    emit (loadContextFieldBytes Reg.RDX ctxOldGenEnd)
    emit (X64.cmpRegReg Reg.RAX Reg.RDX)
    jaeNear "done"

    emit (X64.addRegReg Reg.RCX heapBaseReg)
    emit (loadContextFieldBytes Reg.RDX ctxYoungFromBase)
    emit (X64.cmpRegReg Reg.RCX Reg.RDX)
    jbNear "done"
    emit (subRegReg Reg.RCX Reg.RDX)
    emit (loadContextFieldBytes Reg.RDX ctxYoungSize)
    emit (X64.cmpRegReg Reg.RCX Reg.RDX)
    jbNear "mark"
    jmpNear "done"

    label "mark"
    emit (subRegReg Reg.RAX heapBaseReg)
    emit (X64.shrImm Reg.RAX 9)
    emit (loadContextFieldBytes Reg.RDX ctxCardTableBase)
    emit (X64.addRegReg Reg.RDX Reg.RAX)
    emit (movImmBest Reg.RCX 1L)
    emit (movMemReg8 Reg.RDX Reg.RCX)
    emit (loadContextFieldBytes Reg.RDX ctxDirtyCardMin)
    emit (X64.xorRegReg Reg.RCX Reg.RCX)
    emit (X64.cmpRegReg Reg.RDX Reg.RCX)
    jlNear "update_min"
    emit (X64.cmpRegReg Reg.RAX Reg.RDX)
    jbNear "update_min"
    jmpNear "max_load"

    label "update_min"
    emit (storeContextFieldBytes ctxDirtyCardMin Reg.RAX)

    label "max_load"
    emit (loadContextFieldBytes Reg.RDX ctxDirtyCardMax)
    emit (X64.xorRegReg Reg.RCX Reg.RCX)
    emit (X64.cmpRegReg Reg.RDX Reg.RCX)
    jlNear "update_max"
    emit (X64.cmpRegReg Reg.RDX Reg.RAX)
    jbNear "update_max"
    jmpNear "done"

    label "update_max"
    emit (storeContextFieldBytes ctxDirtyCardMax Reg.RAX)

    label "done"

let private genArrGetIndexRaw (ctx: AllocCtx) (arr: Atom) (index: Atom) =
    let b = RawCodeBuilder()
    let emit bytes = b.Emit(bytes)
    let label name = b.Label(name)
    let jmp name = b.Jmp8(name)
    let jmpNear name = b.Jmp(name)
    let je name = b.Jcc8(0x74uy, name)
    let jne name = b.Jcc8(0x75uy, name)
    let jl name = b.Jcc8(0x7Cuy, name)
    let jae name = b.Jcc8(0x73uy, name)
    let jeNear name = b.Jcc(0x84uy, name)
    let jneNear name = b.Jcc(0x85uy, name)
    let jlNear name = b.Jcc(0x8Cuy, name)
    let jaeNear name = b.Jcc(0x83uy, name)

    emit (loadAtomToBytes ctx arr Reg.RDX)
    emit (leaRegSib Reg.RDX heapBaseReg Reg.RDX 1)

    label "arr_forward_check"
    emit (movzxRegMemByte Reg.RCX Reg.RDX)
    emit (X64.cmpImmBest Reg.RCX 7)
    je "arr_forwarded"

    emit (loadAtomToBytes ctx index Reg.RAX)
    emit (X64.cmpImmBest Reg.RAX 0)
    jlNear "undef"

    emit (movReg32Mem Reg.RCX Reg.RDX)
    emit (X64.shrImm Reg.RCX 16)
    emit (andImmBest Reg.RCX 0xFFFF)
    emit (X64.cmpImmBest Reg.RCX smallArrayLengthSentinel)
    je "large_len"

    emit (X64.cmpRegReg Reg.RAX Reg.RCX)
    jaeNear "undef"
    emit (movReg32MemSibDisp8 Reg.RAX Reg.RDX Reg.RAX 4 (sbyte Js.QuoteLang.TypedPtr.Offsets.ArrayData))
    jmpNear "normalize"

    label "arr_forwarded"
    emit (movReg32MemDisp8 Reg.RDX Reg.RDX 4y)
    emit (leaRegSib Reg.RDX heapBaseReg Reg.RDX 1)
    jmp "arr_forward_check"

    label "large_len"
    emit (movReg32MemDisp8 Reg.RCX Reg.RDX (sbyte Js.QuoteLang.TypedPtr.Offsets.LargeArrayLength))
    emit (X64.cmpRegReg Reg.RAX Reg.RCX)
    jaeNear "undef"
    emit (movReg32MemSibDisp8 Reg.RAX Reg.RDX Reg.RAX 4 (sbyte Js.QuoteLang.TypedPtr.Offsets.LargeArrayData))
    jmpNear "normalize"

    label "normalize"
    emit (X64.cmpImmBest Reg.RAX 7)
    jeNear "undef"
    emit (X64.testRegReg Reg.RAX Reg.RAX)
    je "done"
    emit (X64.movRegReg Reg.RCX Reg.RAX)
    emit (andImmBest Reg.RCX 7)
    jne "done"
    emit (leaRegSib Reg.RDX heapBaseReg Reg.RAX 1)

    label "value_forward_loop"
    emit (movzxRegMemByte Reg.RCX Reg.RDX)
    emit (X64.cmpImmBest Reg.RCX 7)
    jne "done"
    emit (movReg32MemDisp8 Reg.RAX Reg.RDX 4y)
    emit (leaRegSib Reg.RDX heapBaseReg Reg.RAX 1)
    jmp "value_forward_loop"

    label "undef"
    emit (movImmBest Reg.RAX 3L)

    label "done"
    b.ToArray()

let private genArrLenSmiRaw (ctx: AllocCtx) (arr: Atom) =
    let b = RawCodeBuilder()
    let emit bytes = b.Emit(bytes)
    let label name = b.Label(name)
    let jmp name = b.Jmp8(name)
    let je name = b.Jcc8(0x74uy, name)

    emit (loadAtomToBytes ctx arr Reg.RDX)
    emit (leaRegSib Reg.RDX heapBaseReg Reg.RDX 1)

    label "arr_forward_check"
    emit (movzxRegMemByte Reg.RCX Reg.RDX)
    emit (X64.cmpImmBest Reg.RCX 7)
    je "arr_forwarded"

    emit (movReg32Mem Reg.RAX Reg.RDX)
    emit (X64.shrImm Reg.RAX 16)
    emit (andImmBest Reg.RAX 0xFFFF)
    emit (X64.cmpImmBest Reg.RAX smallArrayLengthSentinel)
    je "large"

    label "encode"
    emit (X64.shlImm Reg.RAX 3)
    emit (X64.orImm32 Reg.RAX 1)
    jmp "done"

    label "arr_forwarded"
    emit (movReg32MemDisp8 Reg.RDX Reg.RDX 4y)
    emit (leaRegSib Reg.RDX heapBaseReg Reg.RDX 1)
    jmp "arr_forward_check"

    label "large"
    emit (movReg32MemDisp8 Reg.RAX Reg.RDX (sbyte Js.QuoteLang.TypedPtr.Offsets.LargeArrayLength))
    jmp "encode"

    label "done"
    b.ToArray()

let private genRegisteredBuiltinCall (ctx: AllocCtx) (builtins: BuiltinRegistry) (callerSavedRegs: Reg list option) (name: string) (args: Atom list) =
    let addr = BuiltinRegistry.getAddress builtins name
    let allocatedCallerSaved = defaultArg callerSavedRegs allocatableRegs
    let pushArgs =
        args
        |> List.rev
        |> List.map (fun arg ->
            seqList [
                loadCallValueTo ctx arg Reg.RCX
                Instr(X64.push Reg.RCX)
            ])
    let argBytes = List.length args * 8
    let useRootChain = BuiltinRegistry.maySafepoint builtins name
    if useRootChain then
        let stackMap = consumeCallSafepointStackMap ctx ("builtin:" + name)
        let rootFrameBytes = gcBitmapFrameBytes stackMap
        let totalPushes = allocatedCallerSaved.Length + List.length args + (rootFrameBytes / 8)
        let alignPad = if totalPushes % 2 = 1 then 8 else 0
        seqList [
            yield loadContextField Reg.RCX Context.AllocPtr
            yield Instr(X64.cmpRegReg Reg.RCX allocPtrReg)
            yield Instr(X64.jleRel32 3)
            yield Instr(X64.movRegReg allocPtrReg Reg.RCX)
            yield Context.syncAllocPtr
            yield! allocatedCallerSaved |> List.map (fun reg -> Instr(X64.push reg))
            yield storeGcSiteDiagnostic ctx ("builtin:" + name) 0 stackMap
            yield storeRootHomes stackMap
            yield pushGcBitmapRootFrame stackMap
            yield (if alignPad > 0 then pushStackAlignPad else Nil)
            yield! pushArgs
            yield CallAddr addr
            if argBytes + alignPad > 0 then
                yield Instr(X64.addImmBest Reg.RSP (argBytes + alignPad))
            yield popGcBitmapRootFrame stackMap
            yield! allocatedCallerSaved |> List.rev |> List.map (fun reg -> Instr(X64.pop reg))
            yield reloadRootHomes stackMap
            yield Context.reloadAllocPtr
        ]
    else
        let totalPushes = allocatedCallerSaved.Length + List.length args
        let alignPad = if totalPushes % 2 = 1 then 8 else 0
        seqList [
            // Sync R12->context[0] before call. Use MAX(R12, context[0])
            // because CPS builtins may advance context[0] via store64i without
            // updating R12.
            yield loadContextField Reg.RCX Context.AllocPtr
            yield Instr(X64.cmpRegReg Reg.RCX allocPtrReg)
            yield Instr(X64.jleRel32 3)
            yield Instr(X64.movRegReg allocPtrReg Reg.RCX)
            yield Context.syncAllocPtr
            yield! allocatedCallerSaved |> List.map (fun reg -> Instr(X64.push reg))
            yield (if alignPad > 0 then pushStackAlignPad else Nil)
            yield! pushArgs
            yield CallAddr addr
            if argBytes + alignPad > 0 then
                yield Instr(X64.addImmBest Reg.RSP (argBytes + alignPad))
            yield! allocatedCallerSaved |> List.rev |> List.map (fun reg -> Instr(X64.pop reg))
            yield Context.reloadAllocPtr
        ]

let private genArrPushFastPathRaw (ctx: AllocCtx) (arr: Atom) (value: Atom) =
    let ctxOldGenBase = 88
    let ctxOldGenEnd = 104
    let b = RawCodeBuilder()
    let emit bytes = b.Emit(bytes)
    let label name = b.Label(name)
    let jmp name = b.Jmp8(name)
    let je name = b.Jcc8(0x74uy, name)
    let jne name = b.Jcc8(0x75uy, name)
    let jl name = b.Jcc8(0x7Cuy, name)
    let jmpNear name = b.Jmp(name)
    let jbNear name = b.Jcc(0x82uy, name)
    let jeNear name = b.Jcc(0x84uy, name)
    let jneNear name = b.Jcc(0x85uy, name)

    emit (loadAtomToBytes ctx arr Reg.RDX)
    emit (X64.testRegReg Reg.RDX Reg.RDX)
    jeNear "fail"

    emit (X64.movRegReg Reg.RCX Reg.RDX)
    emit (andImmBest Reg.RCX 7)
    jneNear "fail"

    emit (leaRegSib Reg.RDX heapBaseReg Reg.RDX 1)

    label "arr_forward_check"
    emit (movzxRegMemByte Reg.RCX Reg.RDX)
    emit (X64.cmpImmBest Reg.RCX 7)
    je "arr_forwarded"

    emit (movReg32Mem Reg.RAX Reg.RDX)
    emit (X64.shrImm Reg.RAX 16)
    emit (andImmBest Reg.RAX 0xFFFF)
    emit (X64.cmpImmBest Reg.RAX smallArrayLengthSentinel)
    jeNear "fail"

    emit (movReg32MemDisp8 Reg.RCX Reg.RDX 4y)
    emit (andImmBest Reg.RCX 7)
    emit (X64.cmpImmBest Reg.RCX 1)
    jneNear "fail"

    emit (movReg32MemDisp8 Reg.RCX Reg.RDX 4y)
    emit (X64.shrImm Reg.RCX 3)
    emit (X64.cmpRegReg Reg.RAX Reg.RCX)
    jl "old_gen_check"
    jmpNear "fail"

    label "arr_forwarded"
    emit (movReg32MemDisp8 Reg.RDX Reg.RDX 4y)
    emit (leaRegSib Reg.RDX heapBaseReg Reg.RDX 1)
    jmp "arr_forward_check"

    label "old_gen_check"
    emit (loadContextFieldBytes Reg.RCX ctxOldGenBase)
    emit (X64.cmpRegReg Reg.RDX Reg.RCX)
    jbNear "write"
    emit (loadContextFieldBytes Reg.RCX ctxOldGenEnd)
    emit (X64.cmpRegReg Reg.RDX Reg.RCX)
    jbNear "fail"

    label "write"
    emit (loadAtomToBytes ctx value Reg.RCX)
    emit (movMemSibDisp8Reg32 Reg.RDX Reg.RAX 4 (sbyte Js.QuoteLang.TypedPtr.Offsets.ArrayData) Reg.RCX)
    emit (X64.addImmBest Reg.RAX 1)
    emit (movReg32Mem Reg.RCX Reg.RDX)
    emit (andImmBest Reg.RCX 0xFFFF)
    emit (X64.shlImm Reg.RAX 16)
    emit (orRegReg Reg.RAX Reg.RCX)
    emit (movMemReg32 Reg.RDX Reg.RAX)
    emit (movReg32Mem Reg.RAX Reg.RDX)
    emit (X64.shrImm Reg.RAX 16)
    emit (X64.shlImm Reg.RAX 3)
    emit (X64.orImm32 Reg.RAX 1)
    emit (movImmBest Reg.RDX 1L)
    jmp "done"

    label "fail"
    emit (X64.xorRegReg Reg.RDX Reg.RDX)

    label "done"
    b.ToArray()

let private genArrPushFastPath (ctx: AllocCtx) (builtins: BuiltinRegistry) (callerSavedRegs: Reg list option) (arr: Atom) (value: Atom) =
    let p = freshGuardLabel "arr_push"
    let entry = p + "_entry"
    let fallback = p + "_fallback"
    let doneLabel = p + "_done"
    LabelBlock [
        (entry, seqList [
            Instr(genArrPushFastPathRaw ctx arr value)
            Br(Cond.CZero Reg.RDX, fallback, doneLabel)
        ])
        (fallback, seqList [
            genRegisteredBuiltinCall ctx builtins callerSavedRegs "method_arr_push" [arr; value]
            Goto doneLabel
        ])
        (doneLabel, Nil)
    ]

/// Compile Low IR to machine code
/// Generate primop code (helper for compile)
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

    let pushScratchRegs regs =
        regs |> List.map (fun reg -> Instr(X64.push reg))

    let popScratchRegs regs =
        regs |> List.rev |> List.map (fun reg -> Instr(X64.pop reg))

    // Normalize bool/null to Smi before arithmetic: true(5)→Smi(1), false(4)→Smi(0), null(2)→Smi(0)
    // Returns a LabelBlock that normalizes RAX and RCX, then falls through to nextLabel.
    let jsArithNorm (nextLabel: string) : (string * S) list =
        let normOne pfx (reg: Reg) (doneLabel: string) = [
            (pfx + "_chk", seqList [
                Instr(X64.movRegReg Reg.RDX reg)
                Instr(andImmBest Reg.RDX 0xFE)
                Instr(X64.subImmBest Reg.RDX 4)
                Br(Cond.CZero(Reg.RDX), pfx + "_bool", pfx + "_null")
            ])
            (pfx + "_bool", seqList [
                Instr(andImmBest reg 1)
                Instr(X64.shlImm reg 3)
                Instr(X64.addImmBest reg 1)
                Goto doneLabel
            ])
            (pfx + "_null", seqList [
                Instr(X64.movRegReg Reg.RDX reg)
                Instr(X64.subImmBest Reg.RDX 2)
                Br(Cond.CZero(Reg.RDX), pfx + "_zero", doneLabel)
            ])
            (pfx + "_zero", seqList [
                Instr(X64.xorRegReg reg reg)
                Instr(X64.addImmBest reg 1)
                Goto doneLabel
            ])
        ]
        normOne "na" Reg.RAX "nb_chk" @ normOne "nb" Reg.RCX nextLabel

    /// Generate the slow path label blocks for arithmetic operators (sub, mul, div, mod)
    /// that includes valueOf/toPrimitive conversion before calling the slow builtin.
    /// Returns label blocks: ("slow", ...), conversion blocks, ("slow_call", ...).
    /// The slow_call block jumps to doneLabel when finished.
    let genArithSlowWithConversion (slowAddr: int64) (doneLabel: string) : (string * S) list =
        let hasConversion = (toPrimStrAddr <> 0L || toPrimNumAddr <> 0L) && fnApplyAddr <> 0L
        // GC roots of the slow path. Everything it calls collects: to_primitive_*,
        // a user valueOf/toString through fn_apply, the slow builtin itself.
        //  - The function's live references: its root frame brackets the path
        //    (jsOpSlowPathRootFrame, set by the LetPrim that is being compiled) - they
        //    go to their homes before the registers are pushed and are reloaded from
        //    them after the registers are popped.
        //  - The two operands, original or already converted, live in a counted root
        //    frame `[rsp] prev  [rsp+8] 2  [rsp+16] a  [rsp+24] b` and are re-read from
        //    it after every call. (They used to sit in plain pushes: converting one
        //    operand left the other pointing at where its object had been.)
        // RSP is at the counted frame at every block boundary; with the seven saved
        // registers and the (even-sized) function frame every call below is made at
        // the stack parity the old sequence had.
        let functionFrame = jsOpSlowPathRootFrame
        let slotA = 16
        let slotB = 24
        let loadSlot reg slot = Instr(movRegMemDisp32 reg Reg.RSP slot)
        let storeSlot slot reg = Instr(movMemDisp32Reg Reg.RSP slot reg)
        let callFnApplyOn slot =
            // rax = the conversion function; `this` = the operand in its slot.
            [ loadSlot Reg.RDX slot
              Context.syncAllocPtr
              Instr(X64.movImm64 Reg.RSI 3UL)  // undefined
              Instr(X64.push Reg.RSI)          // argsArray = undefined
              Instr(X64.push Reg.RDX)          // thisArg = the operand
              Instr(X64.push Reg.RAX)          // fn
              CallAddr fnApplyAddr
              Instr(X64.addImmBest Reg.RSP 24)
              Context.reloadAllocPtr ]
        let callToPrimStr pfx slot =
            // rax = the operand (from its slot) -> rax = its toString function or 0.
            seqList [
                loadSlot Reg.RAX slot
                Instr(X64.push Reg.RAX)
                CallAddr toPrimStrAddr
                Instr(X64.addImmBest Reg.RSP 8)
                Context.reloadAllocPtr
                Br(Cond.CNotZero(Reg.RAX), pfx + "_hasToStr", pfx + "_noToStr")
            ]
        let convert (pfx: string) (slot: int) (next: string) : (string * S) list =
            [
                (pfx + "_chkTag", seqList [
                    loadSlot Reg.RAX slot
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 7)
                    Br(Cond.CNotZero(Reg.RDX), pfx + "_done", pfx + "_chkNull")
                ])
                (pfx + "_chkNull", seqList [
                    if toPrimNumAddr <> 0L then
                        Br(Cond.CNotZero(Reg.RAX), pfx + "_callPrimNum", pfx + "_done")
                    else
                        Br(Cond.CNotZero(Reg.RAX), pfx + "_callPrimStr", pfx + "_done")
                ])
                (pfx + "_callPrimNum", seqList [
                    if toPrimNumAddr <> 0L then
                        Instr(X64.push Reg.RAX)
                        CallAddr toPrimNumAddr
                        Instr(X64.addImmBest Reg.RSP 8)
                        Context.reloadAllocPtr
                        Br(Cond.CNotZero(Reg.RAX), pfx + "_hasValOf", pfx + "_noValOf")
                    else
                        Goto (pfx + "_done")
                ])
                (pfx + "_noValOf",
                    (if toPrimStrAddr <> 0L then callToPrimStr pfx slot else Goto (pfx + "_done")))
                (pfx + "_hasValOf", seqList [
                    yield! callFnApplyOn slot
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 7)
                    Br(Cond.CNotZero(Reg.RDX), pfx + "_valof_prim", pfx + "_valof_chkobj")
                ])
                (pfx + "_valof_chkobj", Br(Cond.CNotZero(Reg.RAX), pfx + "_valof_isobj", pfx + "_valof_prim"))
                // valueOf returned an object: the operand stays what it was, try toString.
                (pfx + "_valof_isobj",
                    (if toPrimStrAddr <> 0L then callToPrimStr pfx slot else Goto (pfx + "_done")))
                (pfx + "_valof_prim", seqList [
                    storeSlot slot Reg.RAX
                    Goto (pfx + "_done")
                ])
                (pfx + "_callPrimStr", callToPrimStr pfx slot)
                (pfx + "_noToStr", Goto (pfx + "_done"))
                (pfx + "_hasToStr", seqList [
                    yield! callFnApplyOn slot
                    storeSlot slot Reg.RAX
                    Goto (pfx + "_done")
                ])
                (pfx + "_done", seqList [
                    Context.syncAllocPtr
                    Goto next
                ])
            ]
        [
            ("slow", seqList [
                Context.syncAllocPtr
                enterJsOpSlowPathRootFrame functionFrame
                yield! allocatableRegs |> List.map (fun reg -> Instr(X64.push reg))
                Instr(X64.push Reg.RCX)   // b
                Instr(X64.push Reg.RAX)   // a
                pushImm64Best 2L
                loadContextField Reg.RDX Context.GcRootSpillBase
                Instr(X64.push Reg.RDX)
                Instr(X64.movRegReg Reg.RDX Reg.RSP)
                storeContextField Context.GcRootSpillBase Reg.RDX
                Goto (if hasConversion then "conv_a_chkTag" else "slow_call")
            ])
        ] @
        (if hasConversion then convert "conv_a" slotA "conv_b_chkTag" @ convert "conv_b" slotB "slow_call" else []) @
        [
            ("slow_call", seqList [
                loadSlot Reg.RAX slotA
                loadSlot Reg.RCX slotB
                // 7 saves + 4 frame words + 2 args = 13 pushes, pad for alignment
                Instr(X64.subImmBest Reg.RSP 8)
                Instr(X64.push Reg.RCX)  // b
                Instr(X64.push Reg.RAX)  // a
                CallAddr slowAddr
                Instr(X64.addImmBest Reg.RSP 24)  // 2 args + 8 pad
                // Unlink and drop the operand frame.
                Instr(movRegMem Reg.RDX Reg.RSP)
                storeContextField Context.GcRootSpillBase Reg.RDX
                Instr(X64.addImmBest Reg.RSP 32)
                yield! allocatableRegs |> List.rev |> List.map (fun reg -> Instr(X64.pop reg))
                leaveJsOpSlowPathRootFrame functionFrame
                Context.reloadAllocPtr
                Goto doneLabel
            ])
        ]

    // Helper: relational operator with Smi, string (lexicographic), and float paths
    let jsRelational a b smiCC strCC strLenCC floatCC =
        let relcmpAddr = BuiltinRegistry.getAddress builtins "js_relcmp"
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            // Both-SMI check: verify both tags are exactly 1 (not 3=undefined or 5=true)
            Instr(X64.movRegReg Reg.RDX Reg.RAX)
            Instr(andImmBest Reg.RDX 7)
            Instr(X64.subImmBest Reg.RDX 1)
            LabelBlock [
                ("smi_chkA", Br(Cond.CZero(Reg.RDX), "smi_chkB", "not_both_smi"))
                ("smi_chkB", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImmBest Reg.RDX 7)
                    Instr(X64.subImmBest Reg.RDX 1)
                    Br(Cond.CZero(Reg.RDX), "smi", "not_both_smi")
                ])
                ("smi", seqList [
                    // 32-bit CMP so signed conditions use bit 31 as sign
                    Instr(X64.cmpRegReg32 Reg.RAX Reg.RCX)
                    Instr(smiCC Reg.RAX)
                    Instr(movzxRegByte Reg.RAX Reg.RAX)
                    Instr(X64.addImmBest Reg.RAX 4)
                    Goto "done"
                ])
                // Not both SMI: save originals on stack, then classify types
                ("not_both_smi", seqList [
                    Instr(X64.push Reg.RAX)  // save original a
                    Instr(X64.push Reg.RCX)  // save original b
                    // Classify A: check low 3-bit tag (0=heap, 1=smi, 2+=null/undef/bool → slow)
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 7)
                    Br(Cond.CZero(Reg.RDX), "chk_a_heap", "chk_a_smi_or_special")
                ])
                ("chk_a_smi_or_special", seqList [
                    // RDX = tag & 7; if tag == 1 → SMI, else (2,3,4,5) → special → slow
                    Instr(X64.subImmBest Reg.RDX 1)
                    Br(Cond.CZero(Reg.RDX), "a_is_smi", "cmp_slow")
                ])
                // A is SMI: check if B is a heap number → fast float path
                ("a_is_smi", seqList [
                    // B could be heap, null, undefined, bool — check tag
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImmBest Reg.RDX 7)
                    Br(Cond.CZero(Reg.RDX), "a_smi_b_heap", "cmp_slow")
                ])
                ("a_smi_b_heap", seqList [
                    // B is heap: check heap tag for HeapNumber
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Heap.addBase Reg.RDX
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    // HeapTag 0 = Number → float fast path
                    Br(Cond.CZero(Reg.RDX), "float_a_smi", "cmp_slow")
                ])
                // A is heap: check heap tag
                ("chk_a_heap", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Heap.addBase Reg.RDX
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    // 0=Number, 1=String, other=slow
                    Br(Cond.CZero(Reg.RDX), "a_is_num", "chk_a_str")
                ])
                // A is HeapNumber: check B type (tag & 7)
                ("a_is_num", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImmBest Reg.RDX 7)
                    Br(Cond.CZero(Reg.RDX), "chk_b_for_anum", "chk_b_smi_for_anum")
                ])
                ("chk_b_smi_for_anum", seqList [
                    Instr(X64.subImmBest Reg.RDX 1)
                    Br(Cond.CZero(Reg.RDX), "float_a_heap_b_smi", "cmp_slow")
                ])
                ("chk_b_for_anum", seqList [
                    // B is heap: check if HeapNumber
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Heap.addBase Reg.RDX
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    Br(Cond.CZero(Reg.RDX), "float_both_heap", "cmp_slow")
                ])
                // A has HeapTag != 0: check if string
                ("chk_a_str", seqList [
                    Instr(X64.subImmBest Reg.RDX 1)
                    Br(Cond.CZero(Reg.RDX), "a_is_str", "cmp_slow")
                ])
                // A is string: check if B is also a string (check tag & 7 first)
                ("a_is_str", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImmBest Reg.RDX 7)
                    Br(Cond.CZero(Reg.RDX), "chk_b_str_tag", "cmp_slow")
                ])
                ("chk_b_str_tag", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Heap.addBase Reg.RDX
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    Instr(X64.subImmBest Reg.RDX 1)
                    Br(Cond.CZero(Reg.RDX), "str_cmp", "cmp_slow")
                ])
                // Both strings: lexicographic comparison
                ("str_cmp", seqList [
                    Instr(X64.push Reg.R8)
                    Instr(X64.push Reg.R9)
                    Instr(X64.push Reg.R10)
                    Instr(X64.push Reg.R11)
                    Heap.addBase Reg.RAX
                    Heap.addBase Reg.RCX
                    Instr(movRegMem Reg.R8 Reg.RAX)
                    Instr(X64.shrImm Reg.R8 8)
                    Instr(movRegMem Reg.R9 Reg.RCX)
                    Instr(X64.shrImm Reg.R9 8)
                    Instr(X64.movRegReg Reg.RDX Reg.R8)
                ])
                ("str_min", Br(Cond.CBelow(Reg.R9, Reg.RDX), "str_use_b", "str_loop_init"))
                ("str_use_b", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.R9)
                    Goto "str_loop_init"
                ])
                ("str_loop_init", seqList [
                    Instr(X64.addImmBest Reg.RAX 4)
                    Instr(X64.addImmBest Reg.RCX 4)
                ])
                ("str_loop_test", Br(Cond.CZero(Reg.RDX), "str_len_cmp", "str_loop_body"))
                ("str_loop_body", seqList [
                    Instr(movzxRegMemWord Reg.R10 Reg.RAX)
                    Instr(movzxRegMemWord Reg.R11 Reg.RCX)
                ])
                ("str_char_eq", Br(Cond.CEqual(Reg.R10, Reg.R11), "str_next", "str_diff"))
                ("str_diff", seqList [
                    Instr(X64.cmpRegReg Reg.R10 Reg.R11)
                    Instr(strCC Reg.RAX)
                    Instr(movzxRegByte Reg.RAX Reg.RAX)
                    Instr(X64.addImmBest Reg.RAX 4)
                    Instr(X64.pop Reg.R11)
                    Instr(X64.pop Reg.R10)
                    Instr(X64.pop Reg.R9)
                    Instr(X64.pop Reg.R8)
                    Instr(X64.addImmBest Reg.RSP 16)  // discard saved originals
                    Goto "done"
                ])
                ("str_next", seqList [
                    Instr(X64.addImmBest Reg.RAX 2)
                    Instr(X64.addImmBest Reg.RCX 2)
                    Instr(X64.subImmBest Reg.RDX 1)
                    Goto "str_loop_test"
                ])
                ("str_len_cmp", seqList [
                    Instr(X64.cmpRegReg Reg.R8 Reg.R9)
                    Instr(strLenCC Reg.RAX)
                    Instr(movzxRegByte Reg.RAX Reg.RAX)
                    Instr(X64.addImmBest Reg.RAX 4)
                    Instr(X64.pop Reg.R11)
                    Instr(X64.pop Reg.R10)
                    Instr(X64.pop Reg.R9)
                    Instr(X64.pop Reg.R8)
                    Instr(X64.addImmBest Reg.RSP 16)  // discard saved originals
                    Goto "done"
                ])
                // Numeric float paths: A=SMI, B=HeapNumber
                ("float_a_smi", seqList [
                    Instr(X64.movsxd Reg.RAX)
                    Instr(X64.sarImm Reg.RAX 3)
                    Instr(cvtsi2sdXmmReg Xmm.Xmm0 Reg.RAX)
                    Heap.addBase Reg.RCX
                    Instr(movsdXmmMemDisp8 Xmm.Xmm1 Reg.RCX 4y)
                    Goto "float_op"
                ])
                // A=HeapNumber, B=SMI
                ("float_a_heap_b_smi", seqList [
                    Heap.addBase Reg.RAX
                    Instr(movsdXmmMemDisp8 Xmm.Xmm0 Reg.RAX 4y)
                    Instr(X64.movsxd Reg.RCX)
                    Instr(X64.sarImm Reg.RCX 3)
                    Instr(cvtsi2sdXmmReg Xmm.Xmm1 Reg.RCX)
                    Goto "float_op"
                ])
                // Both HeapNumber
                ("float_both_heap", seqList [
                    Heap.addBase Reg.RAX
                    Instr(movsdXmmMemDisp8 Xmm.Xmm0 Reg.RAX 4y)
                    Heap.addBase Reg.RCX
                    Instr(movsdXmmMemDisp8 Xmm.Xmm1 Reg.RCX 4y)
                    Goto "float_op"
                ])
                ("float_op", seqList [
                    Instr(ucomisd Xmm.Xmm0 Xmm.Xmm1)
                    Instr(floatCC Reg.RAX)
                    Instr(setnp Reg.RDX)       // RDX=1 if not NaN
                    Instr(andRegReg Reg.RAX Reg.RDX) // clear result if NaN
                    Instr(movzxRegByte Reg.RAX Reg.RAX)
                    Instr(X64.addImmBest Reg.RAX 4)
                    Instr(X64.addImmBest Reg.RSP 16)  // discard saved originals
                    Goto "done"
                ])
                // Slow path: restore originals, ToPrimitive conversion, then call js_relcmp(a, b)
                ("cmp_slow", seqList [
                    Instr(X64.pop Reg.RCX)   // restore original b
                    Instr(X64.pop Reg.RAX)   // restore original a
                    Context.syncAllocPtr
                    yield! allocatableRegs |> List.map (fun reg -> Instr(X64.push reg))
                    if (toPrimNumAddr <> 0L || toPrimStrAddr <> 0L) && fnApplyAddr <> 0L then
                        Instr(X64.push Reg.RCX)   // save b
                        Goto "rel_conv_a_chk"
                    else
                        Goto "rel_call"
                ])
                // --- ToPrimitive conversion for operand A (in RAX) ---
                ("rel_conv_a_chk", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 7)
                    Br(Cond.CNotZero(Reg.RDX), "rel_conv_a_done", "rel_conv_a_null")
                ])
                ("rel_conv_a_null", seqList [
                    Br(Cond.CNotZero(Reg.RAX), "rel_conv_a_prim", "rel_conv_a_done")
                ])
                ("rel_conv_a_prim", seqList [
                    Instr(X64.push Reg.RAX)   // save original a
                    Instr(X64.push Reg.RAX)   // arg for to_primitive_number
                    CallAddr toPrimNumAddr
                    Instr(X64.addImmBest Reg.RSP 8)
                    Context.reloadAllocPtr
                    Br(Cond.CNotZero(Reg.RAX), "rel_conv_a_call", "rel_conv_a_noval")
                ])
                ("rel_conv_a_noval", seqList [
                    Instr(X64.pop Reg.RAX)   // restore original a
                    Goto "rel_conv_a_done"
                ])
                ("rel_conv_a_call", seqList [
                    Instr(X64.pop Reg.RDX)   // RDX = original a (thisArg)
                    Context.syncAllocPtr
                    Instr(X64.movImm64 Reg.RSI 3UL)  // undefined
                    Instr(X64.push Reg.RSI)  // argsArray
                    Instr(X64.push Reg.RDX)  // thisArg
                    Instr(X64.push Reg.RAX)  // fn
                    CallAddr fnApplyAddr
                    Instr(X64.addImmBest Reg.RSP 24)
                    Context.reloadAllocPtr
                    Goto "rel_conv_a_done"
                ])
                ("rel_conv_a_done", seqList [
                    Instr(X64.pop Reg.RCX)    // restore b
                    Instr(X64.push Reg.RAX)   // save converted a
                    Instr(X64.movRegReg Reg.RAX Reg.RCX)
                    Context.syncAllocPtr
                    Goto "rel_conv_b_chk"
                ])
                // --- ToPrimitive conversion for operand B (in RAX) ---
                ("rel_conv_b_chk", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 7)
                    Br(Cond.CNotZero(Reg.RDX), "rel_conv_b_done", "rel_conv_b_null")
                ])
                ("rel_conv_b_null", seqList [
                    Br(Cond.CNotZero(Reg.RAX), "rel_conv_b_prim", "rel_conv_b_done")
                ])
                ("rel_conv_b_prim", seqList [
                    Instr(X64.push Reg.RAX)   // save original b
                    Instr(X64.push Reg.RAX)   // arg for to_primitive_number
                    CallAddr toPrimNumAddr
                    Instr(X64.addImmBest Reg.RSP 8)
                    Context.reloadAllocPtr
                    Br(Cond.CNotZero(Reg.RAX), "rel_conv_b_call", "rel_conv_b_noval")
                ])
                ("rel_conv_b_noval", seqList [
                    Instr(X64.pop Reg.RAX)   // restore original b
                    Goto "rel_conv_b_done"
                ])
                ("rel_conv_b_call", seqList [
                    Instr(X64.pop Reg.RDX)   // RDX = original b (thisArg)
                    Context.syncAllocPtr
                    Instr(X64.movImm64 Reg.RSI 3UL)
                    Instr(X64.push Reg.RSI)
                    Instr(X64.push Reg.RDX)
                    Instr(X64.push Reg.RAX)
                    CallAddr fnApplyAddr
                    Instr(X64.addImmBest Reg.RSP 24)
                    Context.reloadAllocPtr
                    Goto "rel_conv_b_done"
                ])
                ("rel_conv_b_done", seqList [
                    Instr(X64.movRegReg Reg.RCX Reg.RAX)  // RCX = converted b
                    Instr(X64.pop Reg.RAX)    // RAX = converted a
                    Goto "rel_call"
                ])
                // Call js_relcmp with converted operands
                ("rel_call", seqList [
                    Instr(X64.push Reg.RCX)   // arg b
                    Instr(X64.push Reg.RAX)   // arg a
                    CallAddr relcmpAddr
                    Instr(X64.addImmBest Reg.RSP 16)   // pop 2 args
                    Context.reloadAllocPtr
                    // Result is tagged: either SMI 0 or heap Number with difference
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 7)
                    Br(Cond.CNotZero(Reg.RDX), "slow_smi", "slow_heap")
                ])
                ("slow_smi", seqList [
                    Instr(X64.movsxd Reg.RAX)
                    Instr(X64.sarImm Reg.RAX 3)
                    Instr(cvtsi2sdXmmReg Xmm.Xmm0 Reg.RAX)
                    Goto "slow_cmp"
                ])
                ("slow_heap", seqList [
                    Heap.addBase Reg.RAX
                    Instr(movsdXmmMemDisp8 Xmm.Xmm0 Reg.RAX 4y)
                    Goto "slow_cmp"
                ])
                ("slow_cmp", seqList [
                    Instr(X64.xorRegReg Reg.RAX Reg.RAX)
                    Instr(cvtsi2sdXmmReg Xmm.Xmm1 Reg.RAX)
                    Instr(ucomisd Xmm.Xmm0 Xmm.Xmm1)
                    Instr(floatCC Reg.RAX)
                    Instr(setnp Reg.RDX)       // RDX=1 if not NaN
                    Instr(andRegReg Reg.RAX Reg.RDX) // clear result if NaN
                    Instr(movzxRegByte Reg.RAX Reg.RAX)
                    Instr(X64.addImmBest Reg.RAX 4)
                    yield! allocatableRegs |> List.rev |> List.map (fun reg -> Instr(X64.pop reg))
                    Goto "done"
                ])
                ("done", Nil)
            ]
        ]

    match primop, args with
    // Sized arithmetic operations
    | LowOp(IAdd W64), [a; Lit n] when tryImm32 n |> Option.isSome ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            Instr(X64.addImmBest Reg.RAX (tryImm32 n |> Option.get))
        ]
    | LowOp(IAdd W64), [Lit n; b] when tryImm32 n |> Option.isSome ->
        seqList [
            loadAtomTo ctx b Reg.RAX
            Instr(X64.addImmBest Reg.RAX (tryImm32 n |> Option.get))
        ]
    | LowOp(IAdd W32), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(X64.addRegReg32 Reg.RAX Reg.RCX)
        ]
    | LowOp(IAdd _), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(X64.addRegReg Reg.RAX Reg.RCX)
        ]
    | LowOp(ISub W64), [a; Lit n] when tryImm32 n |> Option.isSome ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            Instr(X64.subImmBest Reg.RAX (tryImm32 n |> Option.get))
        ]
    | LowOp(ISub W32), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(subRegReg32 Reg.RAX Reg.RCX)
        ]
    | LowOp(ISub _), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(subRegReg Reg.RAX Reg.RCX)
        ]
    | LowOp(IMul W32), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(imulRegReg32 Reg.RAX Reg.RCX)
        ]
    | LowOp(IMul _), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(imulRegReg Reg.RAX Reg.RCX)
        ]
    | LowOp(IDiv W32), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            LabelBlock [
                ("idiv32_chk", Br(Cond.CZero(Reg.RCX), "idiv32_zero", "idiv32_ok"))
                ("idiv32_zero", seqList [Instr(X64.xorRegReg Reg.RAX Reg.RAX); Goto("idiv32_done")])
                ("idiv32_ok", seqList [Instr(cdq()); Instr(idivReg32 Reg.RCX)])
                ("idiv32_done", Nil)
            ]
        ]
    | LowOp(IDiv _), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            LabelBlock [
                ("idiv_chk", Br(Cond.CZero(Reg.RCX), "idiv_zero", "idiv_ok"))
                ("idiv_zero", seqList [Instr(X64.xorRegReg Reg.RAX Reg.RAX); Goto("idiv_done")])
                ("idiv_ok", seqList [Instr(cqo()); Instr(idivReg Reg.RCX)])
                ("idiv_done", Nil)
            ]
        ]
    | LowOp(IRem W32), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            LabelBlock [
                ("irem32_chk", Br(Cond.CZero(Reg.RCX), "irem32_zero", "irem32_ok"))
                ("irem32_zero", seqList [Instr(X64.xorRegReg Reg.RAX Reg.RAX); Goto("irem32_done")])
                ("irem32_ok", seqList [Instr(cdq()); Instr(idivReg32 Reg.RCX); Instr(X64.movRegReg Reg.RAX Reg.RDX)])
                ("irem32_done", Nil)
            ]
        ]
    | LowOp(IRem _), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            LabelBlock [
                ("irem_chk", Br(Cond.CZero(Reg.RCX), "irem_zero", "irem_ok"))
                ("irem_zero", seqList [Instr(X64.xorRegReg Reg.RAX Reg.RAX); Goto("irem_done")])
                ("irem_ok", seqList [Instr(cqo()); Instr(idivReg Reg.RCX); Instr(X64.movRegReg Reg.RAX Reg.RDX)])
                ("irem_done", Nil)
            ]
        ]
    // Bitwise operations
    | LowOp(IAnd W64), [a; Lit n] when tryImm32 n |> Option.isSome ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            Instr(andImmBest Reg.RAX (tryImm32 n |> Option.get))
        ]
    | LowOp(IAnd W64), [Lit n; b] when tryImm32 n |> Option.isSome ->
        seqList [
            loadAtomTo ctx b Reg.RAX
            Instr(andImmBest Reg.RAX (tryImm32 n |> Option.get))
        ]
    | LowOp(IAnd W32), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(andRegReg32 Reg.RAX Reg.RCX)
        ]
    | LowOp(IAnd _), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(andRegReg Reg.RAX Reg.RCX)
        ]
    | LowOp(IOr W64), [a; Lit n] when tryImm32 n |> Option.isSome ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            Instr(X64.orImmBest Reg.RAX (tryImm32 n |> Option.get))
        ]
    | LowOp(IOr W64), [Lit n; b] when tryImm32 n |> Option.isSome ->
        seqList [
            loadAtomTo ctx b Reg.RAX
            Instr(X64.orImmBest Reg.RAX (tryImm32 n |> Option.get))
        ]
    | LowOp(IOr W32), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(orRegReg32 Reg.RAX Reg.RCX)
        ]
    | LowOp(IOr _), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(orRegReg Reg.RAX Reg.RCX)
        ]
    | LowOp(IXor W32), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(xorRegReg32 Reg.RAX Reg.RCX)
        ]
    | LowOp(IXor _), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(xorRegReg Reg.RAX Reg.RCX)
        ]
    | LowOp(IShl W32), [a; Lit n] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            Instr(shlRegImm8_32 Reg.RAX (shiftCountImm n))
        ]
    | LowOp(IShl W32), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(shlRegCl32 Reg.RAX)
        ]
    | LowOp(IShl _), [a; Lit n] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            Instr(X64.shlImm Reg.RAX (int (shiftCountImm n)))
        ]
    | LowOp(IShl _), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(shlRegCl Reg.RAX)
        ]
    | LowOp(IShr W32), [a; Lit n] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            Instr(sarRegImm8_32 Reg.RAX (shiftCountImm n))
        ]
    | LowOp(IShr W32), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(sarRegCl32 Reg.RAX)
        ]
    | LowOp(IShr _), [a; Lit n] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            Instr(X64.sarImm Reg.RAX (int (shiftCountImm n)))
        ]
    | LowOp(IShr _), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(sarRegCl Reg.RAX)
        ]
    | LowOp(IShrU W32), [a; Lit n] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            Instr(shrRegImm8_32 Reg.RAX (shiftCountImm n))
        ]
    | LowOp(IShrU W32), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(shrRegCl32 Reg.RAX)
        ]
    | LowOp(IShrU _), [a; Lit n] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            Instr(X64.shrImm Reg.RAX (int (shiftCountImm n)))
        ]
    | LowOp(IShrU _), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(shrRegCl Reg.RAX)
        ]
    // Comparison operations
    | LowOp(ICmp(W32, cmpOp)), [a; b]
    | LowOp(ICmpU(W32, cmpOp)), [a; b] ->
        let setccBytes =
            match primop, cmpOp with
            | _, Eq -> sete Reg.RAX
            | _, Ne -> setne Reg.RAX
            | LowOp(ICmpU _), Lt -> setb Reg.RAX
            | LowOp(ICmpU _), Le -> setbe Reg.RAX
            | LowOp(ICmpU _), Gt -> seta Reg.RAX
            | LowOp(ICmpU _), Ge -> setae Reg.RAX
            | _, Lt -> setl Reg.RAX
            | _, Le -> setle Reg.RAX
            | _, Gt -> setg Reg.RAX
            | _, Ge -> setge Reg.RAX
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(cmpRegReg32 Reg.RAX Reg.RCX)
            Instr setccBytes
            Instr(movzxRegByte Reg.RAX Reg.RAX)
        ]
    | LowOp(ICmp(_, cmpOp)), [a; b]
    | LowOp(ICmpU(_, cmpOp)), [a; b] ->
        let setccBytes =
            match primop, cmpOp with
            | _, Eq -> sete Reg.RAX
            | _, Ne -> setne Reg.RAX
            | LowOp(ICmpU _), Lt -> setb Reg.RAX
            | LowOp(ICmpU _), Le -> setbe Reg.RAX
            | LowOp(ICmpU _), Gt -> seta Reg.RAX
            | LowOp(ICmpU _), Ge -> setae Reg.RAX
            | _, Lt -> setl Reg.RAX
            | _, Le -> setle Reg.RAX
            | _, Gt -> setg Reg.RAX
            | _, Ge -> setge Reg.RAX
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(X64.cmpRegReg Reg.RAX Reg.RCX)
            Instr setccBytes
            Instr(movzxRegByte Reg.RAX Reg.RAX)
        ]
    // CPU-level intrinsics
    | LowIntrinsic(MemBarrier), [] ->
        Instr(mfence())

    // Float intrinsics — inline SSE (no call needed)
    | LowIntrinsic(FloatSqrt), [bits] ->
        seqList [
            loadAtomTo ctx bits Reg.RAX
            Instr(movqXmmReg Xmm.Xmm0 Reg.RAX)
            Instr(sqrtsdXmm0())
            Instr(movqRegXmm Reg.RAX Xmm.Xmm0)
        ]
    | LowIntrinsic(FloatFromInt), [n] ->
        seqList [
            loadAtomTo ctx n Reg.RAX
            Instr(cvtsi2sdXmmReg Xmm.Xmm0 Reg.RAX)
            Instr(movqRegXmm Reg.RAX Xmm.Xmm0)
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
        let funcAddr =
            match intr with
            | FloatSin -> libmSin.Value | FloatCos -> libmCos.Value
            | FloatTan -> libmTan.Value | FloatLog -> libmLog.Value
            | FloatLog2 -> libmLog2.Value | FloatLog10 -> libmLog10.Value
            | FloatExp -> libmExp.Value | FloatCbrt -> libmCbrt.Value
            | FloatAsin -> libmAsin.Value | FloatAcos -> libmAcos.Value
            | FloatAtan -> libmAtan.Value | FloatSinh -> libmSinh.Value
            | FloatCosh -> libmCosh.Value | FloatTanh -> libmTanh.Value
            | FloatLog1p -> libmLog1p.Value | FloatExpm1 -> libmExpm1.Value
            | FloatAsinh -> libmAsinh.Value | FloatAcosh -> libmAcosh.Value
            | FloatAtanh -> libmAtanh.Value
            | _ -> 0L
        let callerSaved = ctx.AllocatedCallerSaved |> Seq.toList
        let extraStack = if callerSaved.Length % 2 = 1 then 8 else 0
        seqList [
            loadAtomTo ctx bits Reg.RAX
            yield! (callerSaved |> List.map (fun reg -> Instr(X64.push reg)))
            if extraStack > 0 then pushStackAlignPad else Nil
            Instr(movqXmmReg Xmm.Xmm0 Reg.RAX)
            CallAddr funcAddr
            Instr(movqRegXmm Reg.RAX Xmm.Xmm0)
            if extraStack > 0 then Instr(X64.addImmBest Reg.RSP extraStack) else Nil
            yield! (List.rev callerSaved |> List.map (fun reg -> Instr(X64.pop reg)))
        ]

    // Float intrinsics — binary libm calls (pow, atan2, hypot)
    | LowIntrinsic(intr), [bits1; bits2]
        when (match intr with FloatPow | FloatAtan2 | FloatHypot -> true | _ -> false) ->
        let funcAddr =
            match intr with
            | FloatPow -> libmPow.Value | FloatAtan2 -> libmAtan2.Value
            | FloatHypot -> libmHypot.Value | _ -> 0L
        let callerSaved = ctx.AllocatedCallerSaved |> Seq.toList
        let extraStack = if callerSaved.Length % 2 = 1 then 8 else 0
        seqList [
            loadAtomTo ctx bits1 Reg.RAX
            loadAtomTo ctx bits2 Reg.RCX
            yield! (callerSaved |> List.map (fun reg -> Instr(X64.push reg)))
            if extraStack > 0 then pushStackAlignPad else Nil
            Instr(movqXmmReg Xmm.Xmm0 Reg.RAX)
            Instr(movqXmmReg Xmm.Xmm1 Reg.RCX)
            CallAddr funcAddr
            Instr(movqRegXmm Reg.RAX Xmm.Xmm0)
            if extraStack > 0 then Instr(X64.addImmBest Reg.RSP extraStack) else Nil
            yield! (List.rev callerSaved |> List.map (fun reg -> Instr(X64.pop reg)))
        ]

    // Float arithmetic — inline SSE (add, sub, mul, div)
    | LowIntrinsic(intr), [a; b]
        when (match intr with FloatAdd | FloatSub | FloatMul | FloatDiv -> true | _ -> false) ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(movqXmmReg Xmm.Xmm0 Reg.RAX)
            Instr(movqXmmReg Xmm.Xmm1 Reg.RCX)
            (match intr with
             | FloatAdd -> Instr(addsdXmmXmm Xmm.Xmm0 Xmm.Xmm1)
             | FloatSub -> Instr(subsdXmmXmm Xmm.Xmm0 Xmm.Xmm1)
             | FloatMul -> Instr(mulsdXmmXmm Xmm.Xmm0 Xmm.Xmm1)
             | FloatDiv -> Instr(divsdXmmXmm Xmm.Xmm0 Xmm.Xmm1)
             | _ -> Nil)
            Instr(movqRegXmm Reg.RAX Xmm.Xmm0)
        ]

    // Float toInt — truncate double to int64
    | LowIntrinsic(FloatToInt), [bits] ->
        seqList [
            loadAtomTo ctx bits Reg.RAX
            Instr(movqXmmReg Xmm.Xmm0 Reg.RAX)
            Instr(cvttsd2siRegXmm Reg.RAX Xmm.Xmm0)
        ]

    // Float compare: -1 if a<b, 0 if equal, 1 if a>b
    | LowIntrinsic(FloatCmp), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(movqXmmReg Xmm.Xmm0 Reg.RAX)
            Instr(movqXmmReg Xmm.Xmm1 Reg.RCX)
            Instr(ucomisd Xmm.Xmm0 Xmm.Xmm1)
            Instr(seta Reg.RAX)
            Instr(movzxRegByte Reg.RAX Reg.RAX)
            Instr(setb Reg.RDX)
            Instr(movzxRegByte Reg.RDX Reg.RDX)
            Instr(subRegReg Reg.RAX Reg.RDX)
        ]

    // f64 rounding — SSE4.1 roundsd (ceil=0x0A, floor=0x09, trunc=0x0B, nearest=0x08)
    | LowIntrinsic(intr), [bits]
        when (match intr with FloatCeil | FloatFloor | FloatTrunc | FloatNearest -> true | _ -> false) ->
        let mode = match intr with FloatNearest -> 0x08uy | FloatFloor -> 0x09uy | FloatCeil -> 0x0Auy | FloatTrunc -> 0x0Buy | _ -> 0x08uy
        seqList [
            loadAtomTo ctx bits Reg.RAX
            Instr(movqXmmReg Xmm.Xmm0 Reg.RAX)
            Instr(roundsdXmm Xmm.Xmm0 Xmm.Xmm0 mode)
            Instr(movqRegXmm Reg.RAX Xmm.Xmm0)
        ]

    // f64 min/max — inline SSE
    | LowIntrinsic(FloatMin), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(movqXmmReg Xmm.Xmm0 Reg.RAX)
            Instr(movqXmmReg Xmm.Xmm1 Reg.RCX)
            Instr(minsdXmmXmm Xmm.Xmm0 Xmm.Xmm1)
            Instr(movqRegXmm Reg.RAX Xmm.Xmm0)
        ]
    | LowIntrinsic(FloatMax), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(movqXmmReg Xmm.Xmm0 Reg.RAX)
            Instr(movqXmmReg Xmm.Xmm1 Reg.RCX)
            Instr(maxsdXmmXmm Xmm.Xmm0 Xmm.Xmm1)
            Instr(movqRegXmm Reg.RAX Xmm.Xmm0)
        ]

    // ========== f32 (single-precision) intrinsics ==========
    // f32 values: 32-bit float bit pattern in low 32 bits of int64

    // f32 arithmetic — inline SSE single-precision
    | LowIntrinsic(intr), [a; b]
        when (match intr with Float32Add | Float32Sub | Float32Mul | Float32Div -> true | _ -> false) ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(movdXmmReg32 Xmm.Xmm0 Reg.RAX)
            Instr(movdXmmReg32 Xmm.Xmm1 Reg.RCX)
            (match intr with
             | Float32Add -> Instr(addssXmmXmm Xmm.Xmm0 Xmm.Xmm1)
             | Float32Sub -> Instr(subssXmmXmm Xmm.Xmm0 Xmm.Xmm1)
             | Float32Mul -> Instr(mulssXmmXmm Xmm.Xmm0 Xmm.Xmm1)
             | Float32Div -> Instr(divssXmmXmm Xmm.Xmm0 Xmm.Xmm1)
             | _ -> Nil)
            Instr(movdReg32Xmm Reg.RAX Xmm.Xmm0)
        ]

    // f32 sqrt
    | LowIntrinsic(Float32Sqrt), [bits] ->
        seqList [
            loadAtomTo ctx bits Reg.RAX
            Instr(movdXmmReg32 Xmm.Xmm0 Reg.RAX)
            Instr(sqrtssXmm Xmm.Xmm0 Xmm.Xmm0)
            Instr(movdReg32Xmm Reg.RAX Xmm.Xmm0)
        ]

    // f32 convert from int
    | LowIntrinsic(Float32FromInt), [n] ->
        seqList [
            loadAtomTo ctx n Reg.RAX
            Instr(cvtsi2ssXmmReg Xmm.Xmm0 Reg.RAX)
            Instr(movdReg32Xmm Reg.RAX Xmm.Xmm0)
        ]

    // f32 truncate to int
    | LowIntrinsic(Float32ToInt), [bits] ->
        seqList [
            loadAtomTo ctx bits Reg.RAX
            Instr(movdXmmReg32 Xmm.Xmm0 Reg.RAX)
            Instr(cvttss2siRegXmm Reg.RAX Xmm.Xmm0)
        ]

    // f32 compare: -1 if a<b, 0 if equal, 1 if a>b
    | LowIntrinsic(Float32Cmp), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(movdXmmReg32 Xmm.Xmm0 Reg.RAX)
            Instr(movdXmmReg32 Xmm.Xmm1 Reg.RCX)
            Instr(ucomiss Xmm.Xmm0 Xmm.Xmm1)
            Instr(seta Reg.RAX)
            Instr(movzxRegByte Reg.RAX Reg.RAX)
            Instr(setb Reg.RDX)
            Instr(movzxRegByte Reg.RDX Reg.RDX)
            Instr(subRegReg Reg.RAX Reg.RDX)
        ]

    // f32 rounding — SSE4.1 roundss
    | LowIntrinsic(intr), [bits]
        when (match intr with Float32Ceil | Float32Floor | Float32Trunc | Float32Nearest -> true | _ -> false) ->
        let mode = match intr with Float32Nearest -> 0x08uy | Float32Floor -> 0x09uy | Float32Ceil -> 0x0Auy | Float32Trunc -> 0x0Buy | _ -> 0x08uy
        seqList [
            loadAtomTo ctx bits Reg.RAX
            Instr(movdXmmReg32 Xmm.Xmm0 Reg.RAX)
            Instr(roundssXmm Xmm.Xmm0 Xmm.Xmm0 mode)
            Instr(movdReg32Xmm Reg.RAX Xmm.Xmm0)
        ]

    // f32 min/max
    | LowIntrinsic(Float32Min), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(movdXmmReg32 Xmm.Xmm0 Reg.RAX)
            Instr(movdXmmReg32 Xmm.Xmm1 Reg.RCX)
            Instr(minssXmmXmm Xmm.Xmm0 Xmm.Xmm1)
            Instr(movdReg32Xmm Reg.RAX Xmm.Xmm0)
        ]
    | LowIntrinsic(Float32Max), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(movdXmmReg32 Xmm.Xmm0 Reg.RAX)
            Instr(movdXmmReg32 Xmm.Xmm1 Reg.RCX)
            Instr(maxssXmmXmm Xmm.Xmm0 Xmm.Xmm1)
            Instr(movdReg32Xmm Reg.RAX Xmm.Xmm0)
        ]

    // Float conversions
    | LowIntrinsic(Float32ToFloat64), [bits] ->
        // f32 bits → promote to f64 bits
        seqList [
            loadAtomTo ctx bits Reg.RAX
            Instr(movdXmmReg32 Xmm.Xmm0 Reg.RAX)
            Instr(cvtss2sdXmm Xmm.Xmm0 Xmm.Xmm0)
            Instr(movqRegXmm Reg.RAX Xmm.Xmm0)
        ]
    | LowIntrinsic(Float64ToFloat32), [bits] ->
        // f64 bits → demote to f32 bits
        seqList [
            loadAtomTo ctx bits Reg.RAX
            Instr(movqXmmReg Xmm.Xmm0 Reg.RAX)
            Instr(cvtsd2ssXmm Xmm.Xmm0 Xmm.Xmm0)
            Instr(movdReg32Xmm Reg.RAX Xmm.Xmm0)
        ]

    // ========== Integer bit operations ==========

    // CLZ (count leading zeros) — use BSR + adjustment
    | LowIntrinsic(IClz W32), [a] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            LabelBlock [
                ("clz32_chk", Br(Cond.CZero(Reg.RAX), "clz32_zero", "clz32_nz"))
                ("clz32_zero", seqList [Instr(X64.movImm64 Reg.RAX 32UL); Goto("clz32_done")])
                ("clz32_nz", seqList [Instr(bsrRegReg32 Reg.RAX Reg.RAX); Instr(X64.movImm64 Reg.RCX 31UL); Instr(subRegReg Reg.RCX Reg.RAX); Instr(X64.movRegReg Reg.RAX Reg.RCX); Goto("clz32_done")])
                ("clz32_done", Nil)
            ]
        ]
    | LowIntrinsic(IClz W64), [a] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            LabelBlock [
                ("clz64_chk", Br(Cond.CZero(Reg.RAX), "clz64_zero", "clz64_nz"))
                ("clz64_zero", seqList [Instr(X64.movImm64 Reg.RAX 64UL); Goto("clz64_done")])
                ("clz64_nz", seqList [Instr(bsrRegReg Reg.RAX Reg.RAX); Instr(X64.movImm64 Reg.RCX 63UL); Instr(subRegReg Reg.RCX Reg.RAX); Instr(X64.movRegReg Reg.RAX Reg.RCX); Goto("clz64_done")])
                ("clz64_done", Nil)
            ]
        ]

    // CTZ (count trailing zeros) — use BSF
    | LowIntrinsic(ICtz W32), [a] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            LabelBlock [
                ("ctz32_chk", Br(Cond.CZero(Reg.RAX), "ctz32_zero", "ctz32_nz"))
                ("ctz32_zero", seqList [Instr(X64.movImm64 Reg.RAX 32UL); Goto("ctz32_done")])
                ("ctz32_nz", seqList [Instr(bsfRegReg32 Reg.RAX Reg.RAX); Goto("ctz32_done")])
                ("ctz32_done", Nil)
            ]
        ]
    | LowIntrinsic(ICtz W64), [a] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            LabelBlock [
                ("ctz64_chk", Br(Cond.CZero(Reg.RAX), "ctz64_zero", "ctz64_nz"))
                ("ctz64_zero", seqList [Instr(X64.movImm64 Reg.RAX 64UL); Goto("ctz64_done")])
                ("ctz64_nz", seqList [Instr(bsfRegReg Reg.RAX Reg.RAX); Goto("ctz64_done")])
                ("ctz64_done", Nil)
            ]
        ]

    // POPCNT
    | LowIntrinsic(IPopcnt W32), [a] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            Instr(popcntRegReg32 Reg.RAX Reg.RAX)
        ]
    | LowIntrinsic(IPopcnt W64), [a] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            Instr(popcntRegReg Reg.RAX Reg.RAX)
        ]
    | LowIntrinsic(IPopcnt _), [a] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            Instr(popcntRegReg Reg.RAX Reg.RAX)
        ]

    // ROL/ROR
    | LowIntrinsic(IRotl W32), [a; b] ->
        seqList [
            loadAtomTo ctx b Reg.RCX
            loadAtomTo ctx a Reg.RAX
            Instr(rolRegCl32 Reg.RAX)
        ]
    | LowIntrinsic(IRotl W64), [a; b] ->
        seqList [
            loadAtomTo ctx b Reg.RCX
            loadAtomTo ctx a Reg.RAX
            Instr(rolRegCl Reg.RAX)
        ]
    | LowIntrinsic(IRotl _), [a; b] ->
        seqList [
            loadAtomTo ctx b Reg.RCX
            loadAtomTo ctx a Reg.RAX
            Instr(rolRegCl Reg.RAX)
        ]
    | LowIntrinsic(IRotr W32), [a; b] ->
        seqList [
            loadAtomTo ctx b Reg.RCX
            loadAtomTo ctx a Reg.RAX
            Instr(rorRegCl32 Reg.RAX)
        ]
    | LowIntrinsic(IRotr W64), [a; b] ->
        seqList [
            loadAtomTo ctx b Reg.RCX
            loadAtomTo ctx a Reg.RAX
            Instr(rorRegCl Reg.RAX)
        ]
    | LowIntrinsic(IRotr _), [a; b] ->
        seqList [
            loadAtomTo ctx b Reg.RCX
            loadAtomTo ctx a Reg.RAX
            Instr(rorRegCl Reg.RAX)
        ]
    | LowIntrinsic(IClz _), [a] ->
        // Fallback for other widths
        seqList [
            loadAtomTo ctx a Reg.RAX
            LabelBlock [
                ("clz_chk", Br(Cond.CZero(Reg.RAX), "clz_zero", "clz_nz"))
                ("clz_zero", seqList [Instr(X64.movImm64 Reg.RAX 64UL); Goto("clz_done")])
                ("clz_nz", seqList [Instr(bsrRegReg Reg.RAX Reg.RAX); Instr(X64.movImm64 Reg.RCX 63UL); Instr(subRegReg Reg.RCX Reg.RAX); Instr(X64.movRegReg Reg.RAX Reg.RCX); Goto("clz_done")])
                ("clz_done", Nil)
            ]
        ]
    | LowIntrinsic(ICtz _), [a] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            LabelBlock [
                ("ctz_chk", Br(Cond.CZero(Reg.RAX), "ctz_zero", "ctz_nz"))
                ("ctz_zero", seqList [Instr(X64.movImm64 Reg.RAX 64UL); Goto("ctz_done")])
                ("ctz_nz", seqList [Instr(bsfRegReg Reg.RAX Reg.RAX); Goto("ctz_done")])
                ("ctz_done", Nil)
            ]
        ]

    // Unsigned division/remainder
    | LowOp(IDivU _), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            LabelBlock [
                ("udivc", Br(Cond.CZero(Reg.RCX), "udivz", "udivo"))
                ("udivz", seqList [Instr(X64.xorRegReg Reg.RAX Reg.RAX); Goto("udivd")])
                ("udivo", seqList [Instr(X64.xorRegReg Reg.RDX Reg.RDX); Instr(divReg Reg.RCX)])
                ("udivd", Nil)
            ]
        ]
    | LowOp(IRemU _), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            LabelBlock [
                ("uremc", Br(Cond.CZero(Reg.RCX), "uremz", "uremo"))
                ("uremz", seqList [Instr(X64.xorRegReg Reg.RAX Reg.RAX); Goto("uremd")])
                ("uremo", seqList [Instr(X64.xorRegReg Reg.RDX Reg.RDX); Instr(divReg Reg.RCX); Instr(X64.movRegReg Reg.RAX Reg.RDX)])
                ("uremd", Nil)
            ]
        ]

    // Builtins (runtime calls)
    | LowBuiltin("NewRecord"), fields ->
        let size = (List.length fields) * 8
        seqList [
            Instr(X64.subImmBest Reg.RSP size)
            Instr(X64.movRegReg Reg.RAX Reg.RSP)
            yield!
                fields |> List.mapi (fun i field ->
                    seqList [
                        loadAtomTo ctx field Reg.RCX
                        if i = 0 then
                            Instr(movMemReg Reg.RAX Reg.RCX)
                        else
                            let offset = i * 8
                            if offset <= 127 then
                                Instr(movMemDisp8Reg Reg.RAX (int8 offset) Reg.RCX)
                            else
                                Instr(movMemDisp32Reg Reg.RAX offset Reg.RCX)
                    ])
        ]
    | LowBuiltin("FieldGet"), [record; Lit idx] ->
        let offset = int idx * 8
        seqList [
            loadAtomTo ctx record Reg.RAX
            if offset = 0 then
                Instr(movRegMem Reg.RAX Reg.RAX)
            elif offset <= 127 then
                Instr(movRegMemDisp8 Reg.RAX Reg.RAX (int8 offset))
            else
                Instr(movRegMemDisp32 Reg.RAX Reg.RAX offset)
        ]
    | LowBuiltin("FieldSet"), [record; Lit idx; value] ->
        let offset = int idx * 8
        seqList [
            loadAtomTo ctx record Reg.RAX
            loadAtomTo ctx value Reg.RCX
            if offset = 0 then
                Instr(movMemReg Reg.RAX Reg.RCX)
            elif offset <= 127 then
                Instr(movMemDisp8Reg Reg.RAX (int8 offset) Reg.RCX)
            else
                Instr(movMemDisp32Reg Reg.RAX offset Reg.RCX)
            Instr(X64.movImm64 Reg.RAX 0UL)
        ]
    | LowBuiltin("NewArray"), [size; init] ->
        seqList [
            loadAtomTo ctx size Reg.RCX
            loadAtomTo ctx init Reg.RDX
            Instr(shlRegImm8 Reg.RCX 3uy)
            Instr(X64.movRegReg Reg.RAX Reg.RSP)
            Instr(subRegReg Reg.RSP Reg.RCX)
        ]
    | LowBuiltin("ArrayGet"), [arr; idx] ->
        seqList [
            loadAtomTo ctx arr Reg.RAX
            loadAtomTo ctx idx Reg.RCX
            Instr(shlRegImm8 Reg.RCX 3uy)
            Instr(X64.addRegReg Reg.RAX Reg.RCX)
            Instr(movRegMem Reg.RAX Reg.RAX)
        ]
    | LowBuiltin("ArraySet"), [array; index; value] ->
        seqList [
            loadAtomTo ctx array Reg.RAX
            loadAtomTo ctx index Reg.RCX
            loadAtomTo ctx value Reg.RDX
            Instr(leaRegSib Reg.RAX Reg.RAX Reg.RCX 8)
            Instr(movMemReg Reg.RAX Reg.RDX)
            Instr(X64.movImm64 Reg.RAX 0UL)
        ]

    // Allocation pointer operations (R12 is alloc ptr)
    | LowBuiltin("AllocBytes"), [byteLen] ->
        let allocatedCallerSaved = defaultArg callerSavedRegs allocatableRegs
        // The block is zero-filled: its only user is Arr.create, whose header
        // announces the full element count at once, so an array that is still being
        // filled when the collector runs must already hold valid JS values (0 is
        // "not a reference") rather than whatever the semispace held two
        // collections ago.
        let allocateFromCurrent =
            seqList [
                loadAtomTo ctx byteLen Reg.RDX
                Instr(X64.push Reg.RDI)
                Instr(X64.movRegReg Reg.RDI allocPtrReg)
                Instr(X64.movRegReg Reg.RCX Reg.RDX)
                Instr(X64.xorRegReg Reg.RAX Reg.RAX)
                Instr([| 0xFCuy |])          // cld
                Instr([| 0xF3uy; 0xAAuy |])  // rep stosb
                Instr(X64.pop Reg.RDI)
                Instr(X64.movRegReg Reg.RAX allocPtrReg)
                Instr(X64.addRegReg allocPtrReg Reg.RDX)
                Context.syncAllocPtr
            ]
        if gcTrampolineAddr <> 0L then
            gcCheckCount <- gcCheckCount + 1
            let lblGcCheck = freshGuardLabel "gc_alloc_bytes_c"
            let lblGcTrig = freshGuardLabel "gc_alloc_bytes_trig"
            let lblGcOk = freshGuardLabel "gc_alloc_bytes_ok"
            let lblGcFull = freshGuardLabel "gc_alloc_bytes_full"
            let stackMap = consumeAllocSafepointStackMap ctx "alloc-bytes"
            let saves =
                [ Instr(X64.push Reg.RBX) ] @
                (allocatedCallerSaved |> List.map (fun r -> Instr(X64.push r)))
            seqList [
                loadAtomTo ctx byteLen Reg.RDX
                Instr(X64.movRegReg Reg.RCX allocPtrReg)
                Instr(X64.addRegReg Reg.RCX Reg.RDX)
                loadContextField Reg.RAX Context.AllocEnd
                LabelBlock [
                    (lblGcCheck, Br(Cond.CLess(Reg.RCX, Reg.RAX), lblGcOk, lblGcTrig))
                    (lblGcTrig, seqList [
                        yield Context.syncAllocPtr
                        yield! saves
                        yield storeGcSiteDiagnostic ctx "alloc-bytes" 0 stackMap
                        yield storeRootHomes stackMap
                        yield pushGcBitmapRootFrame stackMap
                        yield Instr(X64.movRegReg Reg.RBX Reg.RSP)
                        yield Instr(X64.movRegReg Reg.RDI framePtr)
                        yield Instr(X64.movRegReg Reg.RSI Reg.RBX)
                        yield Instr(andImmBest Reg.RSP -16)
                        yield CallAddr gcTrampolineAddr
                        yield Instr(X64.movRegReg Reg.RSP Reg.RBX)
                        yield popGcBitmapRootFrame stackMap
                        yield! (allocatedCallerSaved |> List.rev |> List.map (fun r -> Instr(X64.pop r)))
                        yield Instr(X64.pop Reg.RBX)
                        yield reloadRootHomes stackMap
                        yield Context.reloadAllocPtr
                        // The second check, against the real end of the semispace
                        // (the limit may be the stress limit): a block of unbounded
                        // size that still does not fit must not be written.
                        if heapExhaustedAddr <> 0L then
                            yield loadAtomTo ctx byteLen Reg.RDX
                            yield Instr(X64.movRegReg Reg.RCX allocPtrReg)
                            yield Instr(X64.addRegReg Reg.RCX Reg.RDX)
                            yield loadContextField Reg.RAX Context.YoungFromBase
                            yield loadContextField Reg.RDX Context.YoungSize
                            yield Instr(X64.addRegReg Reg.RAX Reg.RDX)
                            yield Br(Cond.CLess(Reg.RCX, Reg.RAX), lblGcOk, lblGcFull)
                        else
                            yield Goto lblGcOk
                    ])
                    (lblGcFull, seqList [
                        // Nothing has been written and the heap is consistent (the
                        // collection is over): the request is simply larger than the
                        // heap can hold, which is the program's error, not the
                        // engine's end. Throw the RangeError (`new Array(1.4e8)`, a
                        // string of 300 MB). Only where the thrower does not exist yet
                        // (runtime start-up) or finds nobody to unwind to does the
                        // process end.
                        if BuiltinRegistry.isRegistered builtins "js_throw_range_error" then
                            CallAddr (BuiltinRegistry.getAddress builtins "js_throw_range_error")
                        Instr(andImmBest Reg.RSP -16)
                        pushImm64Best 2L
                        pushImm64Best 2L
                        CallAddr heapExhaustedAddr
                        Goto lblGcOk
                    ])
                    (lblGcOk, allocateFromCurrent)
                ]
            ]
        else
            allocateFromCurrent

    | LowBuiltin("AllocPtr"), guards ->
        // GC pre-check: if R12 >= AllocEnd, collect before allocating.
        //
        // `guards` (rematerializeAddressesAcrossSafepoints) are the object addresses
        // live across this read. One that is at or past the allocation pointer is an
        // allocation still in progress - `let p = allocPtr()` followed, before the
        // bump that commits it, by another `allocPtr()` - and a collection now would
        // lose it (nothing refers to it and it is not inside the allocated part of
        // the space). The read then returns the pointer without collecting.
        if gcTrampolineAddr <> 0L then
            gcCheckCount <- gcCheckCount + 1
            let stackMap = consumeAllocSafepointStackMap ctx "alloc-ptr"
            // Save live caller-saved regs plus RBX, then realign RSP before the reverse P/Invoke.
            let saves =
                [ Instr(X64.push Reg.RBX) ] @
                (allocatableRegs |> List.map (fun r -> Instr(X64.push r)))
            let guardLabels = guards |> List.map (fun _ -> freshGuardLabel "gc_guard")
            let firstTrigLabel = match guardLabels with first :: _ -> first | [] -> "gc_trig"
            let guardBlocks =
                List.zip guards guardLabels
                |> List.mapi (fun i (guard, label) ->
                    let next = if i + 1 < guardLabels.Length then guardLabels.[i + 1] else "gc_trig"
                    (label, seqList [
                        loadAtomTo ctx guard Reg.RAX
                        Br(Cond.CLess(Reg.RAX, allocPtrReg), next, "gc_ok")
                    ]))
            seqList [
                loadContextField Reg.RCX Context.AllocEnd  // AllocEnd at ctx offset 8
                LabelBlock [
                    yield ("gc_c", Br(Cond.CLess(allocPtrReg, Reg.RCX), "gc_ok", firstTrigLabel))
                    yield! guardBlocks
                    yield ("gc_trig", seqList [
                        Context.syncAllocPtr  // Write R12 to ctx.AllocPtr so GC sees real frontier
                        yield! saves
                        storeGcSiteDiagnostic ctx "alloc-ptr" 0 stackMap
                        storeRootHomes stackMap
                        pushGcBitmapRootFrame stackMap
                        Instr(X64.movRegReg Reg.RDX Reg.RSP)
                        Instr(X64.movRegReg Reg.RBX Reg.RSP)
                        Instr(X64.movRegReg Reg.RDI framePtr)
                        Instr(X64.movRegReg Reg.RSI Reg.RBX)
                        Instr(andImmBest Reg.RSP -16)
                        CallAddr gcTrampolineAddr
                        Instr(X64.movRegReg Reg.RSP Reg.RBX)
                        popGcBitmapRootFrame stackMap
                        yield! (allocatableRegs |> List.rev |> List.map (fun r -> Instr(X64.pop r)))
                        Instr(X64.pop Reg.RBX)
                        reloadRootHomes stackMap
                        Context.reloadAllocPtr  // Reload R12 after GC
                        Goto "gc_ok"
                    ])
                    yield ("gc_ok", Nil)
                ]
                Instr(X64.movRegReg Reg.RAX allocPtrReg)
            ]
        else
            Instr(X64.movRegReg Reg.RAX allocPtrReg)

    | LowBuiltin("AllocPtrSet"), [newValue] ->
        // The allocation pointer only moves forward. Every use is "the end of the
        // object I just built" (object address + size). That is the frontier as long
        // as the object is the last one allocated; once a collection has moved the
        // object it sits in the middle of the copied objects, and setting the
        // pointer to its end would hand the memory after it - live objects - to the
        // next allocation. A value behind the frontier is therefore ignored.
        //
        // An object built at the allocation pointer without a size check (a long
        // string, a grown property array) may have run past the end of the
        // semispace by the time its end is committed here. That cannot be undone;
        // it is at least not survived: a new allocation pointer beyond the limit is
        // compared with the real end, and beyond that the heap is exhausted.
        let p = freshGuardLabel "alloc_set"
        let entry = p + "_entry"
        let forward = p + "_forward"
        let beyondLimit = p + "_beyond_limit"
        let full = p + "_full"
        let doneLabel = p + "_done"
        LabelBlock [
            yield (entry, seqList [
                loadAtomTo ctx newValue Reg.RAX
                Br(Cond.CLess(Reg.RAX, allocPtrReg), doneLabel, forward)
            ])
            if heapExhaustedAddr <> 0L then
                yield (forward, seqList [
                    Instr(X64.movRegReg allocPtrReg Reg.RAX)
                    Context.syncAllocPtr
                    loadContextField Reg.RCX Context.AllocEnd
                    Br(Cond.CLess(Reg.RCX, Reg.RAX), beyondLimit, doneLabel)
                ])
                yield (beyondLimit, seqList [
                    loadContextField Reg.RCX Context.YoungFromBase
                    loadContextField Reg.RDX Context.YoungSize
                    Instr(X64.addRegReg Reg.RCX Reg.RDX)
                    Br(Cond.CLess(Reg.RCX, Reg.RAX), full, doneLabel)
                ])
                yield (full, seqList [
                    Instr(andImmBest Reg.RSP -16)
                    pushImm64Best 3L
                    pushImm64Best 3L
                    CallAddr heapExhaustedAddr
                    Goto doneLabel
                ])
            else
                yield (forward, seqList [
                    Instr(X64.movRegReg allocPtrReg Reg.RAX)
                    Context.syncAllocPtr
                    Goto doneLabel
                ])
            yield (doneLabel, Nil)
        ]

    // Heap base address (R14 register)
    | LowBuiltin("HeapBase"), [] ->
        // Return R14 (heap base register) in RAX
        let bytes = X64.movRegReg Reg.RAX heapBaseReg
        Instr(bytes)

    // Context pointer read — context is at [R14 - contextSize]
    | LowBuiltin("CtxPtr"), [] ->
        // Return (R14 - contextSize) in RAX
        seqList [
            Instr(X64.movRegReg Reg.RAX heapBaseReg)
            Instr(X64.subImmBest Reg.RAX contextSize)
        ]

    | LowBuiltin("MemCopy"), [dst; src; byteLen] ->
        seqList [
            Instr(X64.push Reg.RDI)
            Instr(X64.push Reg.RSI)
            // RDI/RSI are allocatable vreg homes. Stage operands through
            // non-allocatable scratches before clobbering the rep-movsb regs.
            loadAtomTo ctx dst Reg.RAX
            loadAtomTo ctx src Reg.RDX
            loadAtomTo ctx byteLen Reg.RCX
            Instr(X64.movRegReg Reg.RDI Reg.RAX)
            Instr(X64.movRegReg Reg.RSI Reg.RDX)
            Instr([| 0xFCuy |])       // cld
            Instr([| 0xF3uy; 0xA4uy |]) // rep movsb
            Instr(X64.pop Reg.RSI)
            Instr(X64.pop Reg.RDI)
            Instr(X64.xorRegReg Reg.RAX Reg.RAX)
        ]

    | LowBuiltin("heap_ref_from_abs_ptr"), [ptr] ->
        seqList [
            loadAtomTo ctx ptr Reg.RAX
            Instr(subRegReg Reg.RAX heapBaseReg)
        ]

    | LowBuiltin("gc_addr_to_ref"), [addr] ->
        // rax = addr < allocPtr ? addr - heapBase : 0
        let p = freshGuardLabel "gc_a2r"
        let entry = p + "_entry"
        let allocated = p + "_allocated"
        let notAllocated = p + "_frontier"
        let doneLabel = p + "_done"
        LabelBlock [
            (entry, seqList [
                loadAtomTo ctx addr Reg.RAX
                Br(Cond.CLess(Reg.RAX, allocPtrReg), allocated, notAllocated)
            ])
            (allocated, seqList [
                Instr(subRegReg Reg.RAX heapBaseReg)
                Goto doneLabel
            ])
            (notAllocated, seqList [
                Instr(X64.xorRegReg Reg.RAX Reg.RAX)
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
                loadAtomTo ctx ref Reg.RAX
                Br(Cond.CZero Reg.RAX, kept, moved)
            ])
            (moved, seqList [
                Instr(X64.addRegReg Reg.RAX heapBaseReg)
                Goto doneLabel
            ])
            (kept, seqList [
                loadAtomTo ctx addr Reg.RAX
                Goto doneLabel
            ])
            (doneLabel, Nil)
        ]

    | LowBuiltin("heap_abs_from_ref"), [ref] ->
        let p = freshGuardLabel "heap_abs"
        let entry = p + "_entry"
        let checkTag = p + "_check_tag"
        let forwarded = p + "_forwarded"
        let doneLabel = p + "_done"
        LabelBlock [
            (entry, seqList [
                loadAtomTo ctx ref Reg.RAX
                Instr(X64.truncate32 Reg.RAX)
                Instr(X64.addRegReg Reg.RAX heapBaseReg)
                Goto checkTag
            ])
            (checkTag, seqList [
                Instr(movzxRegMemByte Reg.RDX Reg.RAX)
                Instr(X64.subImmBest Reg.RDX 7)
                Br(Cond.CZero Reg.RDX, forwarded, doneLabel)
            ])
            (forwarded, seqList [
                Instr(movReg32MemDisp8 Reg.RAX Reg.RAX 4y)
                Instr(X64.addRegReg Reg.RAX heapBaseReg)
                Goto checkTag
            ])
            (doneLabel, Nil)
        ]

    // JS semantics operations
    | LowJsOp(JsAdd), [a; b] ->
        let slowAddr = BuiltinRegistry.getAddress builtins "js_add_slow"
        // JsAdd does NOT use jsArithNorm: we must pass original tagged values to
        // js_add_slow so it can distinguish string coercion (true→"true") from
        // number coercion (true→1). Use strict Smi check: (v & 7) == 1 to avoid
        // treating true(101) or undefined(011) as Smi.
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            LabelBlock [
                // Strict Smi check for a: (a & 7) == 1
                ("smi_chkA", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 7)
                    Instr(X64.subImmBest Reg.RDX 1)
                    Br(Cond.CNotZero(Reg.RDX), "slow", "smi_chkB")
                ])
                // Strict Smi check for b: (b & 7) == 1
                ("smi_chkB", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImmBest Reg.RDX 7)
                    Instr(X64.subImmBest Reg.RDX 1)
                    Br(Cond.CNotZero(Reg.RDX), "slow", "smi")
                ])
                ("smi", seqList [
                    // Both Smi: add tagged values, subtract tag
                    // Save originals for overflow fallback
                    Instr(X64.push Reg.RAX)
                    Instr(X64.push Reg.RCX)
                    // Sign-extend 32-bit tagged values to 64-bit before arithmetic
                    Instr(X64.movsxd Reg.RAX)
                    Instr(X64.movsxd Reg.RCX)
                    Instr(X64.addRegReg Reg.RAX Reg.RCX)
                    Instr(X64.subImmBest Reg.RAX 1)
                    // Check overflow: does result fit in signed 32 bits?
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(X64.movsxd Reg.RDX)
                    Br(Cond.CNotEqual(Reg.RAX, Reg.RDX), "add_overflow", "add_ok")
                ])
                ("add_ok", seqList [
                    Instr(X64.addImmBest Reg.RSP 16)  // discard saved values
                    Instr(X64.truncate32 Reg.RAX)
                    Goto "done"
                ])
                ("add_overflow", seqList [
                    Instr(X64.pop Reg.RCX)   // restore original tagged b
                    Instr(X64.pop Reg.RAX)   // restore original tagged a
                    Goto "slow"
                ])
                yield! genArithSlowWithConversion slowAddr "done"
                ("done", Nil)
            ]
        ]

    | LowJsOp(JsSub), [a; b] ->
        let slowAddr = BuiltinRegistry.getAddress builtins "js_sub_slow"
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            LabelBlock [
                ("smi_chkA", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 7)
                    Instr(X64.subImmBest Reg.RDX 1)
                    Br(Cond.CNotZero(Reg.RDX), "slow", "smi_chkB")
                ])
                ("smi_chkB", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImmBest Reg.RDX 7)
                    Instr(X64.subImmBest Reg.RDX 1)
                    Br(Cond.CNotZero(Reg.RDX), "slow", "smi")
                ])
                ("smi", seqList [
                    // Save originals for overflow fallback
                    Instr(X64.push Reg.RAX)
                    Instr(X64.push Reg.RCX)
                    // Sign-extend 32-bit tagged values to 64-bit before arithmetic
                    Instr(X64.movsxd Reg.RAX)
                    Instr(X64.movsxd Reg.RCX)
                    Instr(subRegReg Reg.RAX Reg.RCX)
                    Instr(X64.addImmBest Reg.RAX 1)
                    // Check overflow: does result fit in signed 32 bits?
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(X64.movsxd Reg.RDX)
                    Br(Cond.CNotEqual(Reg.RAX, Reg.RDX), "sub_overflow", "sub_ok")
                ])
                ("sub_ok", seqList [
                    Instr(X64.addImmBest Reg.RSP 16)
                    Instr(X64.truncate32 Reg.RAX)
                    Goto "done"
                ])
                ("sub_overflow", seqList [
                    Instr(X64.pop Reg.RCX)
                    Instr(X64.pop Reg.RAX)
                    Goto "slow"
                ])
                yield! genArithSlowWithConversion slowAddr "done"
                ("done", Nil)
            ]
        ]

    | LowJsOp(JsMul), [a; b] ->
        let slowAddr = BuiltinRegistry.getAddress builtins "js_mul_slow"
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            LabelBlock [
                ("smi_chkA", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 7)
                    Instr(X64.subImmBest Reg.RDX 1)
                    Br(Cond.CNotZero(Reg.RDX), "slow", "smi_chkB")
                ])
                ("smi_chkB", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImmBest Reg.RDX 7)
                    Instr(X64.subImmBest Reg.RDX 1)
                    Br(Cond.CNotZero(Reg.RDX), "slow", "smi")
                ])
                ("smi", seqList [
                    // Save original tagged values for overflow fallback
                    Instr(X64.push Reg.RAX)
                    Instr(X64.push Reg.RCX)
                    Instr(X64.movsxd Reg.RAX)
                    Instr(X64.sarImm Reg.RAX 3)
                    Instr(X64.movsxd Reg.RCX)
                    Instr(X64.sarImm Reg.RCX 3)
                    Instr(X64.imulRegReg Reg.RAX Reg.RCX)
                    Instr(X64.shlImm Reg.RAX 3)
                    Instr(X64.orImmBest Reg.RAX 1)
                    // Check if tagged result fits in signed 32-bit range
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(X64.movsxd Reg.RDX)
                    Br(Cond.CNotEqual(Reg.RAX, Reg.RDX), "mul_overflow", "mul_ok")
                ])
                ("mul_ok", seqList [
                    Instr(X64.addImmBest Reg.RSP 16)  // discard saved values
                    Instr(X64.truncate32 Reg.RAX)
                    Goto "done"
                ])
                ("mul_overflow", seqList [
                    Instr(X64.pop Reg.RCX)   // restore original tagged b
                    Instr(X64.pop Reg.RAX)   // restore original tagged a
                    Goto "slow"
                ])
                yield! genArithSlowWithConversion slowAddr "done"
                ("done", Nil)
            ]
        ]

    | LowJsOp(JsDiv), [a; b] ->
        let slowAddr = BuiltinRegistry.getAddress builtins "js_div_slow"
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            LabelBlock [
                ("smi_chkA", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 7)
                    Instr(X64.subImmBest Reg.RDX 1)
                    Br(Cond.CNotZero(Reg.RDX), "slow", "smi_chkB")
                ])
                ("smi_chkB", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImmBest Reg.RDX 7)
                    Instr(X64.subImmBest Reg.RDX 1)
                    Br(Cond.CNotZero(Reg.RDX), "slow", "smi")
                ])
                ("smi", seqList [
                    Instr(X64.movsxd Reg.RAX)
                    Instr(X64.sarImm Reg.RAX 3)
                    Instr(X64.movsxd Reg.RCX)
                    Instr(X64.sarImm Reg.RCX 3)
                    Br(Cond.CZero(Reg.RCX), "zero", "do_div")
                ])
                ("zero", seqList [
                    Instr(testRegReg Reg.RAX Reg.RAX)
                    Br(Cond.CZero Reg.RAX, "zero_num", "pos_inf")
                ])
                ("zero_num", seqList [
                    Instr(X64.xorRegReg Reg.RDX Reg.RDX)
                    Alloc.storeHeaderWord32 0 Reg.RDX
                    Instr(X64.movImm64 Reg.RCX 0x7FF8000000000000UL)
                    Alloc.storeHeaderWord32 4 Reg.RCX
                    Alloc.takeRef Reg.RAX
                    Alloc.bump 16
                    Context.syncAllocPtr
                    Goto "done"
                ])
                ("pos_inf", seqList [
                    Instr(X64.xorRegReg Reg.RDX Reg.RDX)
                    Br(Cond.CLess(Reg.RAX, Reg.RDX), "neg_inf", "pos_inf_alloc")
                ])
                ("neg_inf", seqList [
                    Instr(X64.xorRegReg Reg.RDX Reg.RDX)
                    Alloc.storeHeaderWord32 0 Reg.RDX
                    Instr(X64.movImm64 Reg.RCX 0xFFF0000000000000UL)
                    Alloc.storeHeaderWord32 4 Reg.RCX
                    Alloc.takeRef Reg.RAX
                    Alloc.bump 16
                    Context.syncAllocPtr
                    Goto "done"
                ])
                ("pos_inf_alloc", seqList [
                    Instr(X64.xorRegReg Reg.RDX Reg.RDX)
                    Alloc.storeHeaderWord32 0 Reg.RDX
                    Instr(X64.movImm64 Reg.RCX 0x7FF0000000000000UL)
                    Alloc.storeHeaderWord32 4 Reg.RCX
                    Alloc.takeRef Reg.RAX
                    Alloc.bump 16
                    Context.syncAllocPtr
                    Goto "done"
                ])
                ("do_div", seqList [
                    Instr(X64.push Reg.RAX)
                    Instr(X64.push Reg.RCX)
                    Instr(cqo())
                    Instr(idivReg Reg.RCX)
                    Br(Cond.CZero Reg.RDX, "do_div_exact", "do_div_frac")
                ])
                ("do_div_exact", seqList [
                    Instr(X64.pop Reg.RCX)
                    Instr(X64.pop Reg.RCX)
                    Instr(X64.shlImm Reg.RAX 3)
                    Instr(X64.orImmBest Reg.RAX 1)
                    Instr(X64.truncate32 Reg.RAX)
                    Goto "done"
                ])
                ("do_div_frac", seqList [
                    Instr(X64.pop Reg.RCX)
                    Instr(X64.pop Reg.RAX)
                    Instr(cvtsi2sdXmmReg Xmm.Xmm0 Reg.RAX)
                    Instr(cvtsi2sdXmmReg Xmm.Xmm1 Reg.RCX)
                    Instr(divsdXmmXmm Xmm.Xmm0 Xmm.Xmm1)
                    Instr(movqRegXmm Reg.RAX Xmm.Xmm0)
                    Instr(X64.xorRegReg Reg.RDX Reg.RDX)
                    Alloc.storeHeaderWord32 0 Reg.RDX
                    Alloc.storeHeaderWord32 4 Reg.RAX
                    Alloc.takeRef Reg.RAX
                    Alloc.bump 16
                    Context.syncAllocPtr
                    Goto "done"
                ])
                yield! genArithSlowWithConversion slowAddr "done"
                ("done", Nil)
            ]
        ]

    | LowJsOp(JsMod), [a; b] ->
        let slowAddr = BuiltinRegistry.getAddress builtins "js_mod_slow"
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            LabelBlock [
                ("smi_chkA", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 7)
                    Instr(X64.subImmBest Reg.RDX 1)
                    Br(Cond.CNotZero(Reg.RDX), "slow", "smi_chkB")
                ])
                ("smi_chkB", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImmBest Reg.RDX 7)
                    Instr(X64.subImmBest Reg.RDX 1)
                    Br(Cond.CNotZero(Reg.RDX), "slow", "smi")
                ])
                ("smi", seqList [
                    Instr(X64.movsxd Reg.RAX)
                    Instr(X64.sarImm Reg.RAX 3)
                    Instr(X64.movsxd Reg.RCX)
                    Instr(X64.sarImm Reg.RCX 3)
                    Br(Cond.CZero(Reg.RCX), "zero", "ok")
                ])
                ("zero", seqList [
                    // mod by zero → NaN
                    Instr(X64.xorRegReg Reg.RDX Reg.RDX)
                    Alloc.storeHeaderWord32 0 Reg.RDX
                    Instr(X64.movImm64 Reg.RCX 0x7FF8000000000000UL)
                    Alloc.storeHeaderWord32 4 Reg.RCX
                    Alloc.takeRef Reg.RAX
                    Alloc.bump 16
                    Context.syncAllocPtr
                    Goto "done"
                ])
                ("ok", seqList [
                    Instr(cqo())
                    Instr(idivReg Reg.RCX)
                    Instr(X64.movRegReg Reg.RAX Reg.RDX)
                    Instr(X64.shlImm Reg.RAX 3)
                    Instr(X64.orImmBest Reg.RAX 1)
                    Instr(X64.truncate32 Reg.RAX)
                    Goto "done"
                ])
                yield! genArithSlowWithConversion slowAddr "done"
                ("done", Nil)
            ]
        ]

    | LowJsOp(JsStrictEq), [a; b] ->
        // Strict equality:
        // 1. Bit-equal → true (handles null===null, undef===undef, same-ptr strings, same Smi)
        // 2. (a|b) & 6 != 0 → false (at least one is null/undefined/bool, bit-equal failed)
        // 3. Both Smi → false (bit-equal already failed)
        // 4. At least one heap: check heap tags for string or number comparison
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            // Truncate to 32-bit so negative Smi literals (sign-extended) match
            // computed values (zero-extended after truncate32 in arithmetic paths)
            Instr(X64.truncate32 Reg.RAX)
            Instr(X64.truncate32 Reg.RCX)
            LabelBlock [
                // 1. Bit-equal fast path (must check for NaN: NaN === NaN should be false)
                ("entry", Br(Cond.CEqual(Reg.RAX, Reg.RCX), "bit_eq_nan_chk", "not_bit_eq"))
                // Bit-equal: check if it's a heap number (tag 0) that might be NaN
                ("bit_eq_nan_chk", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 1)
                ])
                // tag & 1 != 0 → Smi/bool/null/undef, safe to return true
                ("bit_eq_tag", Br(Cond.CNotZero(Reg.RDX), "true", "bit_eq_small_imm_limit"))
                ("bit_eq_small_imm_limit", seqList [
                    Instr(X64.movImm64 Reg.RDX 8UL)
                ])
                ("bit_eq_small_imm", Br(Cond.CBelow(Reg.RAX, Reg.RDX), "true", "bit_eq_heap"))
                // It's a heap object. Check heap tag byte for Number (0)
                ("bit_eq_heap", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Heap.addBase Reg.RDX
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                ])
                // heapTag != 0 → not a number (string/object/etc), true
                ("bit_eq_numchk", Br(Cond.CNotZero(Reg.RDX), "true", "bit_eq_nan"))
                // It's a heap number. Load the float and check for NaN via ucomisd
                ("bit_eq_nan", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Heap.addBase Reg.RDX
                    Instr(movsdXmmMemDisp8 Xmm.Xmm0 Reg.RDX 4y)
                    Instr(ucomisd Xmm.Xmm0 Xmm.Xmm0)  // NaN != NaN sets parity
                    Instr(setnp Reg.RDX)
                    Instr(movzxRegByte Reg.RDX Reg.RDX)
                    Instr(X64.addImmBest Reg.RDX 4)  // 4=false (NaN), 5=true (normal)
                    Instr(X64.movRegReg Reg.RAX Reg.RDX)
                    Goto "done"
                ])
                // 2. Type filter: (a | b) & 6 — if any bits 1-2 set, non-numeric singleton
                ("not_bit_eq", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(orRegReg Reg.RDX Reg.RCX)
                    Instr(andImmBest Reg.RDX 6)
                ])
                ("type_filter", Br(Cond.CNotZero(Reg.RDX), "false", "check_both_smi"))
                // 3. Both tags are 0 or 1. If both Smi (both & 1 = 1), false
                ("check_both_smi", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andRegReg Reg.RDX Reg.RCX)
                    Instr(andImmBest Reg.RDX 1)
                ])
                ("both_smi", Br(Cond.CNotZero(Reg.RDX), "false", "heap_check"))
                // 4. At least one is heap (tag 0). Check if it's a string.
                //    We need to find a heap value to read its heap tag.
                //    Check a first: if a is heap (tag & 1 = 0), read its heap tag.
                ("heap_check", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 1)
                ])
                ("a_tag", Br(Cond.CNotZero(Reg.RDX), "a_smi_check_b", "a_is_heap"))
                // a is Smi, b must be heap (tag 0). Check b's heap tag is Number (0).
                ("a_smi_check_b", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Heap.addBase Reg.RDX
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                ])
                ("a_smi_b_numchk", Br(Cond.CZero(Reg.RDX), "float", "false"))
                // a is heap: read heap tag (byte 0 of header)
                ("a_is_heap", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Heap.addBase Reg.RDX
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    // heap tag 1 = String
                    Instr(X64.subImmBest Reg.RDX 1)
                ])
                // RDX = heapTag - 1. If string (1), RDX=0 → str_check_b
                // If number (0), RDX=0xFFFFFFFF. If object/fn/array (2+), RDX=1+
                ("a_str_chk", Br(Cond.CNotZero(Reg.RDX), "a_num_chk", "str_check_b"))
                // Only boxed numbers go to float; objects/functions/arrays → false
                ("a_num_chk", seqList [
                    Instr(X64.addImmBest Reg.RDX 1)
                ])
                ("a_is_num", Br(Cond.CZero(Reg.RDX), "a_num_check_b", "false"))
                // a is Number. b could be Smi (tag 1) → float, or heap → check heap tag
                ("a_num_check_b", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImmBest Reg.RDX 1)
                ])
                ("a_num_b_tag", Br(Cond.CNotZero(Reg.RDX), "float", "a_num_b_heap"))
                // b is heap. Check b's heap tag is Number (0).
                ("a_num_b_heap", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Heap.addBase Reg.RDX
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                ])
                ("a_num_b_numchk", Br(Cond.CZero(Reg.RDX), "float", "false"))
                // a is string. Check if b is also a string.
                ("str_check_b", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImmBest Reg.RDX 1)
                ])
                ("b_tag_str", Br(Cond.CNotZero(Reg.RDX), "false", "b_is_heap_str"))
                ("b_is_heap_str", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Heap.addBase Reg.RDX
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    Instr(X64.subImmBest Reg.RDX 1)
                ])
                ("b_str_chk", Br(Cond.CNotZero(Reg.RDX), "false", "str_compare"))
                // Both are strings. Compare content.
                // RAX = offset a (tag 0), RCX = offset b (tag 0)
                // Save allocatable registers used as scratch (R8, R9)
                ("str_compare", seqList [
                    Instr(X64.push Reg.R8)
                    Instr(X64.push Reg.R9)
                    Heap.addBase Reg.RAX  // abs ptr a
                    Heap.addBase Reg.RCX  // abs ptr b
                    // Read lengths from headers (bits 16-31 of 32-bit header)
                    Instr(movReg32Mem Reg.RDX Reg.RAX)      // header a (32-bit load)
                    Instr(X64.shrImm Reg.RDX 8)         // length a
                    Instr(movReg32Mem Reg.R8 Reg.RCX)       // header b
                    Instr(X64.shrImm Reg.R8 8)          // length b
                    Instr(X64.cmpRegReg Reg.RDX Reg.R8)
                ])
                ("str_len_cmp", Br(Cond.CNotEqual(Reg.RDX, Reg.R8), "str_exit_false", "str_loop_init"))
                // Same length (RDX). Point to first char (offset 4).
                ("str_loop_init", seqList [
                    Instr(X64.addImmBest Reg.RAX 4)
                    Instr(X64.addImmBest Reg.RCX 4)
                ])
                ("str_loop_test", Br(Cond.CZero(Reg.RDX), "str_exit_true", "str_cmp_char"))
                ("str_cmp_char", seqList [
                    Instr(movzxRegMemWord Reg.R8 Reg.RAX)  // char a
                    Instr(movzxRegMemWord Reg.R9 Reg.RCX)  // char b
                    Instr(X64.cmpRegReg Reg.R8 Reg.R9)
                ])
                ("str_char_cmp", Br(Cond.CNotEqual(Reg.R8, Reg.R9), "str_exit_false", "str_next"))
                ("str_next", seqList [
                    Instr(X64.addImmBest Reg.RAX 2)
                    Instr(X64.addImmBest Reg.RCX 2)
                    Instr(X64.subImmBest Reg.RDX 1)
                    Goto "str_loop_test"
                ])
                // String comparison exit paths (restore R8/R9 before shared labels)
                ("str_exit_true", seqList [
                    Instr(X64.pop Reg.R9)
                    Instr(X64.pop Reg.R8)
                    Goto "true"
                ])
                ("str_exit_false", seqList [
                    Instr(X64.pop Reg.R9)
                    Instr(X64.pop Reg.R8)
                    Goto "false"
                ])
                // Numeric float comparison path
                ("float", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 1)
                    Br(Cond.CZero(Reg.RDX), "float_a_heap", "float_a_smi")
                ])
                ("float_a_smi", seqList [
                    Instr(X64.movsxd Reg.RAX)
                    Instr(X64.sarImm Reg.RAX 3)
                    Instr(cvtsi2sdXmmReg Xmm.Xmm0 Reg.RAX)
                    Goto ("float_cvtB")
                ])
                ("float_a_heap", seqList [
                    Heap.addBase Reg.RAX
                    Instr(movsdXmmMemDisp8 Xmm.Xmm0 Reg.RAX 4y)
                    Goto ("float_cvtB")
                ])
                ("float_cvtB", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImmBest Reg.RDX 1)
                    Br(Cond.CZero(Reg.RDX), "float_b_heap", "float_b_smi")
                ])
                ("float_b_smi", seqList [
                    Instr(X64.movsxd Reg.RCX)
                    Instr(X64.sarImm Reg.RCX 3)
                    Instr(cvtsi2sdXmmReg Xmm.Xmm1 Reg.RCX)
                    Goto ("float_op")
                ])
                ("float_b_heap", seqList [
                    Heap.addBase Reg.RCX
                    Instr(movsdXmmMemDisp8 Xmm.Xmm1 Reg.RCX 4y)
                    Goto ("float_op")
                ])
                ("float_op", seqList [
                    Instr(ucomisd Xmm.Xmm0 Xmm.Xmm1)
                    Instr(sete Reg.RAX)
                    Instr(movzxRegByte Reg.RAX Reg.RAX)
                    Instr(setnp Reg.RDX)
                    Instr(movzxRegByte Reg.RDX Reg.RDX)
                    Instr(andRegReg Reg.RAX Reg.RDX)
                    Instr(X64.addImmBest Reg.RAX 4)
                    Goto "done"
                ])
                ("true", seqList [
                    Instr(X64.movImm32 Reg.RAX 5u)  // JS true
                    Goto "done"
                ])
                ("false", seqList [
                    Instr(X64.movImm32 Reg.RAX 4u)  // JS false
                    Goto "done"
                ])
                ("done", Nil)
            ]
        ]

    | LowJsOp(JsStrictNe), [a; b] ->
        // Strict not-equal: inverse of strict-eq with same type-aware logic.
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(X64.truncate32 Reg.RAX)
            Instr(X64.truncate32 Reg.RCX)
            LabelBlock [
                // 1. Bit-equal → check for NaN (NaN !== NaN must be true)
                ("entry", Br(Cond.CEqual(Reg.RAX, Reg.RCX), "bit_eq_nan_chk", "not_bit_eq"))
                // Bit-equal: check if it's a heap number that might be NaN
                ("bit_eq_nan_chk", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 1)
                ])
                // tag & 1 != 0 → Smi/bool/null/undef, not NaN → false
                ("bit_eq_tag", Br(Cond.CNotZero(Reg.RDX), "false", "bit_eq_small_imm_limit"))
                ("bit_eq_small_imm_limit", seqList [
                    Instr(X64.movImm64 Reg.RDX 8UL)
                ])
                ("bit_eq_small_imm", Br(Cond.CBelow(Reg.RAX, Reg.RDX), "false", "bit_eq_heap"))
                // It's a heap object. Check heap tag byte for Number (0)
                ("bit_eq_heap", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Heap.addBase Reg.RDX
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                ])
                // heapTag != 0 → not a number, bit-equal means false
                ("bit_eq_numchk", Br(Cond.CNotZero(Reg.RDX), "false", "bit_eq_nan"))
                // It's a heap number. Check for NaN
                ("bit_eq_nan", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Heap.addBase Reg.RDX
                    Instr(movsdXmmMemDisp8 Xmm.Xmm0 Reg.RDX 4y)
                    Instr(ucomisd Xmm.Xmm0 Xmm.Xmm0)  // NaN sets parity
                    Instr(setp Reg.RDX)   // 1 if NaN (parity set)
                    Instr(movzxRegByte Reg.RDX Reg.RDX)
                    Instr(X64.addImmBest Reg.RDX 4)  // 5=true (NaN), 4=false (normal)
                    Instr(X64.movRegReg Reg.RAX Reg.RDX)
                    Goto "done"
                ])
                // 2. Type filter: (a | b) & 6 — non-numeric singleton → true
                ("not_bit_eq", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(orRegReg Reg.RDX Reg.RCX)
                    Instr(andImmBest Reg.RDX 6)
                ])
                ("type_filter", Br(Cond.CNotZero(Reg.RDX), "true", "check_both_smi"))
                // 3. Both Smi and bit-equal failed → true
                ("check_both_smi", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andRegReg Reg.RDX Reg.RCX)
                    Instr(andImmBest Reg.RDX 1)
                ])
                ("both_smi", Br(Cond.CNotZero(Reg.RDX), "true", "heap_check"))
                // 4. Check heap tag of a
                ("heap_check", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 1)
                ])
                ("a_tag", Br(Cond.CNotZero(Reg.RDX), "a_smi_check_b", "a_is_heap"))
                // a is Smi, b must be heap. Check b's heap tag is Number (0).
                ("a_smi_check_b", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Heap.addBase Reg.RDX
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                ])
                ("a_smi_b_numchk", Br(Cond.CZero(Reg.RDX), "float", "true"))
                ("a_is_heap", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Heap.addBase Reg.RDX
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    Instr(X64.subImmBest Reg.RDX 1)
                ])
                // RDX = heapTag - 1. String(1)→0, Number(0)→0xFFFFFFFF, Object+(2+)→1+
                ("a_str_chk", Br(Cond.CNotZero(Reg.RDX), "a_num_chk", "str_check_b"))
                ("a_num_chk", seqList [
                    Instr(X64.addImmBest Reg.RDX 1)
                ])
                ("a_is_num", Br(Cond.CZero(Reg.RDX), "a_num_check_b", "true"))
                // a is Number. b could be Smi (tag 1) → float, or heap → check heap tag
                ("a_num_check_b", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImmBest Reg.RDX 1)
                ])
                ("a_num_b_tag", Br(Cond.CNotZero(Reg.RDX), "float", "a_num_b_heap"))
                // b is heap. Check b's heap tag is Number (0).
                ("a_num_b_heap", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Heap.addBase Reg.RDX
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                ])
                ("a_num_b_numchk", Br(Cond.CZero(Reg.RDX), "float", "true"))
                ("str_check_b", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImmBest Reg.RDX 1)
                ])
                ("b_tag_str", Br(Cond.CNotZero(Reg.RDX), "true", "b_is_heap_str"))
                ("b_is_heap_str", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Heap.addBase Reg.RDX
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    Instr(X64.subImmBest Reg.RDX 1)
                ])
                ("b_str_chk", Br(Cond.CNotZero(Reg.RDX), "true", "str_compare"))
                // String content comparison (inverted result)
                // Save allocatable registers used as scratch (R8, R9)
                ("str_compare", seqList [
                    Instr(X64.push Reg.R8)
                    Instr(X64.push Reg.R9)
                    Heap.addBase Reg.RAX
                    Heap.addBase Reg.RCX
                    Instr(movReg32Mem Reg.RDX Reg.RAX)
                    Instr(X64.shrImm Reg.RDX 8)
                    Instr(movReg32Mem Reg.R8 Reg.RCX)
                    Instr(X64.shrImm Reg.R8 8)
                    Instr(X64.cmpRegReg Reg.RDX Reg.R8)
                ])
                ("str_len_cmp", Br(Cond.CNotEqual(Reg.RDX, Reg.R8), "str_exit_true", "str_loop_init"))
                ("str_loop_init", seqList [
                    Instr(X64.addImmBest Reg.RAX 4)
                    Instr(X64.addImmBest Reg.RCX 4)
                ])
                ("str_loop_test", Br(Cond.CZero(Reg.RDX), "str_exit_false", "str_cmp_char"))
                ("str_cmp_char", seqList [
                    Instr(movzxRegMemWord Reg.R8 Reg.RAX)
                    Instr(movzxRegMemWord Reg.R9 Reg.RCX)
                    Instr(X64.cmpRegReg Reg.R8 Reg.R9)
                ])
                ("str_char_cmp", Br(Cond.CNotEqual(Reg.R8, Reg.R9), "str_exit_true", "str_next"))
                ("str_next", seqList [
                    Instr(X64.addImmBest Reg.RAX 2)
                    Instr(X64.addImmBest Reg.RCX 2)
                    Instr(X64.subImmBest Reg.RDX 1)
                    Goto "str_loop_test"
                ])
                // String comparison exit paths (restore R8/R9 before shared labels)
                ("str_exit_true", seqList [
                    Instr(X64.pop Reg.R9)
                    Instr(X64.pop Reg.R8)
                    Goto "true"
                ])
                ("str_exit_false", seqList [
                    Instr(X64.pop Reg.R9)
                    Instr(X64.pop Reg.R8)
                    Goto "false"
                ])
                // Numeric float comparison
                ("float", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 1)
                    Br(Cond.CZero(Reg.RDX), "float_a_heap", "float_a_smi")
                ])
                ("float_a_smi", seqList [
                    Instr(X64.movsxd Reg.RAX)
                    Instr(X64.sarImm Reg.RAX 3)
                    Instr(cvtsi2sdXmmReg Xmm.Xmm0 Reg.RAX)
                    Goto ("float_cvtB")
                ])
                ("float_a_heap", seqList [
                    Heap.addBase Reg.RAX
                    Instr(movsdXmmMemDisp8 Xmm.Xmm0 Reg.RAX 4y)
                    Goto ("float_cvtB")
                ])
                ("float_cvtB", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImmBest Reg.RDX 1)
                    Br(Cond.CZero(Reg.RDX), "float_b_heap", "float_b_smi")
                ])
                ("float_b_smi", seqList [
                    Instr(X64.movsxd Reg.RCX)
                    Instr(X64.sarImm Reg.RCX 3)
                    Instr(cvtsi2sdXmmReg Xmm.Xmm1 Reg.RCX)
                    Goto ("float_op")
                ])
                ("float_b_heap", seqList [
                    Heap.addBase Reg.RCX
                    Instr(movsdXmmMemDisp8 Xmm.Xmm1 Reg.RCX 4y)
                    Goto ("float_op")
                ])
                ("float_op", seqList [
                    Instr(ucomisd Xmm.Xmm0 Xmm.Xmm1)
                    Instr(sete Reg.RAX)
                    Instr(movzxRegByte Reg.RAX Reg.RAX)
                    Instr(setnp Reg.RDX)
                    Instr(movzxRegByte Reg.RDX Reg.RDX)
                    Instr(andRegReg Reg.RAX Reg.RDX)
                    // RAX = 1 if equal, 0 if not-equal. Invert: 5 - RAX
                    Instr(X64.movImm64 Reg.RDX 5UL)
                    Instr(subRegReg Reg.RDX Reg.RAX)
                    Instr(X64.movRegReg Reg.RAX Reg.RDX)
                    Goto "done"
                ])
                ("true", seqList [
                    Instr(X64.movImm32 Reg.RAX 5u)  // JS true
                    Goto "done"
                ])
                ("false", seqList [
                    Instr(X64.movImm32 Reg.RAX 4u)  // JS false
                    Goto "done"
                ])
                ("done", Nil)
            ]
        ]

    | LowJsOp(JsEq), [a; b] ->
        // Loose equality: fast inline checks + slow builtin fallback
        let slowAddr = BuiltinRegistry.getAddress builtins "loose_eq"
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            LabelBlock [
                ("eq_chk", Br(Cond.CEqual(Reg.RAX, Reg.RCX), "eq_bit_eq_nan", "eq_smi_chk"))
                // Bit-equal: check for NaN (NaN == NaN must be false). Only a heap
                // reference can be a number: every immediate (small integer, null,
                // undefined, booleans, well-known symbols - any non-zero tag) and the
                // zero word are equal to themselves. (Testing bit 0 alone sent null and
                // `false` to the heap-number test below, which then read the first words
                // of the heap as a double: `null == null` was false whenever those bytes
                // happened to be a NaN pattern - e.g. after JS_GC_POISON filled them.)
                ("eq_bit_eq_nan", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 7)
                ])
                ("eq_bit_eq_tag", Br(Cond.CNotZero(Reg.RDX), "eq_true", "eq_bit_eq_zero"))
                ("eq_bit_eq_zero", Br(Cond.CZero(Reg.RAX), "eq_true", "eq_bit_eq_heap"))
                ("eq_bit_eq_heap", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Heap.addBase Reg.RDX
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                ])
                // HeapTag.Number = 0; if not number, equal
                ("eq_bit_eq_numchk", Br(Cond.CNotZero(Reg.RDX), "eq_true", "eq_bit_eq_nantest"))
                ("eq_bit_eq_nantest", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Heap.addBase Reg.RDX
                    Instr(movsdXmmMemDisp8 Xmm.Xmm0 Reg.RDX 4y)
                    Instr(ucomisd Xmm.Xmm0 Xmm.Xmm0)
                    Instr(setp Reg.RDX)   // 1 if NaN
                    Instr(movzxRegByte Reg.RDX Reg.RDX)
                ])
                ("eq_bit_eq_result", Br(Cond.CNotZero(Reg.RDX), "eq_false", "eq_true"))
                // Both Smi (tag & 7 == 1): different values means not equal
                ("eq_smi_chk", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(orRegReg Reg.RDX Reg.RCX)
                    Instr(andImmBest Reg.RDX 1)
                ])
                ("eq_smi_chk2", Br(Cond.CNotZero(Reg.RDX), "eq_pre_slow", "eq_nul_a"))
                // Check if a is null/undefined: (a & ~1) - 2 == 0
                ("eq_nul_a", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX -2)
                    Instr(X64.subImmBest Reg.RDX 2)
                ])
                ("eq_nul_a2", Br(Cond.CNotZero(Reg.RDX), "eq_pre_slow", "eq_nul_b"))
                // Check if b is null/undefined
                ("eq_nul_b", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImmBest Reg.RDX -2)
                    Instr(X64.subImmBest Reg.RDX 2)
                ])
                ("eq_nul_b2", Br(Cond.CNotZero(Reg.RDX), "eq_false", "eq_true"))
                // Save registers before ToPrimitive conversion + loose_eq
                ("eq_pre_slow", seqList [
                    Context.syncAllocPtr
                    yield! allocatableRegs |> List.map (fun reg -> Instr(X64.push reg))
                    if toPrimStrAddr <> 0L && fnApplyAddr <> 0L then
                        Goto "eq_conv_a"
                    else
                        Goto "eq_slow"
                ])
                // ToPrimitive conversion for operand A (RAX=a, RCX=b)
                ("eq_conv_a", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 7)
                    Br(Cond.CNotZero(Reg.RDX), "eq_conv_b", "eq_conv_a_chknull")
                ])
                ("eq_conv_a_chknull", Br(Cond.CNotZero(Reg.RAX), "eq_conv_a_chkht", "eq_conv_b"))
                ("eq_conv_a_chkht", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Heap.addBase Reg.RDX
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    // heapTag & 0xFE: 0 for Number(0)/String(1), non-zero for Object/Array/etc.
                    Instr(andImmBest Reg.RDX 0xFE)
                ])
                ("eq_conv_a_isobj", Br(Cond.CZero(Reg.RDX), "eq_conv_b", "eq_conv_a_chkb"))
                // a is an object: only convert if b is a primitive
                ("eq_conv_a_chkb", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImmBest Reg.RDX 7)
                    Br(Cond.CNotZero(Reg.RDX), "eq_conv_a_call", "eq_conv_a_chkb2")
                ])
                ("eq_conv_a_chkb2", seqList [
                    // b is also tag=0 heap: check if it's a primitive (Number/String)
                    Br(Cond.CNotZero(Reg.RCX), "eq_conv_a_chkb_ht", "eq_slow")
                ])
                ("eq_conv_a_chkb_ht", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Heap.addBase Reg.RDX
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    Instr(andImmBest Reg.RDX 0xFE)
                    // 0 = Number/String (primitive) → convert a; nonzero = Object/Array → both objects, skip
                    Br(Cond.CZero(Reg.RDX), "eq_conv_a_call", "eq_slow")
                ])
                ("eq_conv_a_call", seqList [
                    Instr(X64.push Reg.RCX)   // save b
                    Instr(X64.push Reg.RAX)   // save original a for thisArg
                    Context.syncAllocPtr
                    // Try valueOf first (ToPrimitive default hint = "number" for objects)
                    if toPrimNumAddr <> 0L then
                        Instr(X64.push Reg.RAX)   // arg for to_primitive_number
                        CallAddr toPrimNumAddr
                        Instr(X64.addImmBest Reg.RSP 8)
                        Context.reloadAllocPtr
                        Br(Cond.CNotZero(Reg.RAX), "eq_conv_a_apply", "eq_conv_a_trystr")
                    else
                        Goto "eq_conv_a_trystr"
                ])
                ("eq_conv_a_trystr", seqList [
                    // valueOf not found, try toString — original a still on stack top
                    Instr(X64.pop Reg.RAX)    // pop original a
                    Instr(X64.push Reg.RAX)   // re-push for later use
                    Context.syncAllocPtr
                    Instr(X64.push Reg.RAX)   // arg for to_primitive_string
                    CallAddr toPrimStrAddr
                    Instr(X64.addImmBest Reg.RSP 8)
                    Context.reloadAllocPtr
                    Br(Cond.CNotZero(Reg.RAX), "eq_conv_a_apply", "eq_conv_a_nofn")
                ])
                ("eq_conv_a_nofn", seqList [
                    Instr(X64.pop Reg.RAX)   // restore original a
                    Instr(X64.pop Reg.RCX)   // restore b
                    Goto "eq_conv_b"
                ])
                ("eq_conv_a_apply", seqList [
                    // Stack: [original a][b]; RAX = found fn
                    Instr(X64.pop Reg.RDX)   // RDX = original a (thisArg)
                    Instr(X64.push Reg.RDX)  // re-push original a (for toString fallback)
                    Context.syncAllocPtr
                    Instr(X64.movImm64 Reg.RSI 3UL)  // undefined
                    Instr(X64.push Reg.RSI)   // argsArray = undefined
                    Instr(X64.push Reg.RDX)   // thisArg = original a
                    Instr(X64.push Reg.RAX)   // fn
                    CallAddr fnApplyAddr
                    Instr(X64.addImmBest Reg.RSP 24)
                    Context.reloadAllocPtr
                    // RAX = result of ToPrimitive call; check if still an object
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 7)
                    Br(Cond.CNotZero(Reg.RDX), "eq_conv_a_prim_ok", "eq_conv_a_chk_result")
                ])
                ("eq_conv_a_chk_result", seqList [
                    // tag=0: could be null(0), HeapNumber(ht=0), HeapString(ht=1), or still an Object
                    Br(Cond.CNotZero(Reg.RAX), "eq_conv_a_chk_ht", "eq_conv_a_prim_ok") // null is primitive
                ])
                ("eq_conv_a_chk_ht", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Heap.addBase Reg.RDX
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    // ht 0=Number, 1=String → primitive; ht >= 2 → still object, try toString
                    Instr(X64.movImm32 Reg.RSI 2u)
                    Br(Cond.CBelow(Reg.RDX, Reg.RSI), "eq_conv_a_prim_ok", "eq_conv_a_fallback_str")
                ])
                ("eq_conv_a_fallback_str", seqList [
                    // valueOf returned an object; try toString on original a
                    Instr(X64.pop Reg.RAX)   // pop original a (re-pushed earlier)
                    Instr(X64.push Reg.RAX)  // re-push again
                    Context.syncAllocPtr
                    Instr(X64.push Reg.RAX)   // arg for to_primitive_string
                    CallAddr toPrimStrAddr
                    Instr(X64.addImmBest Reg.RSP 8)
                    Context.reloadAllocPtr
                    Br(Cond.CNotZero(Reg.RAX), "eq_conv_a_apply_str", "eq_conv_a_prim_ok_orig")
                ])
                ("eq_conv_a_apply_str", seqList [
                    Instr(X64.pop Reg.RDX)   // RDX = original a (thisArg)
                    Context.syncAllocPtr
                    Instr(X64.movImm64 Reg.RSI 3UL)
                    Instr(X64.push Reg.RSI)
                    Instr(X64.push Reg.RDX)
                    Instr(X64.push Reg.RAX)
                    CallAddr fnApplyAddr
                    Instr(X64.addImmBest Reg.RSP 24)
                    Context.reloadAllocPtr
                    // RAX = toString result
                    Instr(X64.pop Reg.RCX)   // restore b
                    Goto "eq_conv_b"
                ])
                ("eq_conv_a_prim_ok_orig", seqList [
                    // toString not found either; use original a
                    Instr(X64.pop Reg.RAX)   // pop original a
                    Instr(X64.pop Reg.RCX)   // pop b
                    Goto "eq_conv_b"
                ])
                ("eq_conv_a_prim_ok", seqList [
                    // RAX has a primitive result
                    Instr(X64.addImmBest Reg.RSP 8)  // discard saved original a
                    Instr(X64.pop Reg.RCX)   // restore b
                    Goto "eq_conv_b"
                ])
                // ToPrimitive conversion for operand B (RAX=a, RCX=b)
                ("eq_conv_b", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImmBest Reg.RDX 7)
                    Br(Cond.CNotZero(Reg.RDX), "eq_slow", "eq_conv_b_chknull")
                ])
                ("eq_conv_b_chknull", Br(Cond.CNotZero(Reg.RCX), "eq_conv_b_chkht", "eq_slow"))
                ("eq_conv_b_chkht", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Heap.addBase Reg.RDX
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    Instr(andImmBest Reg.RDX 0xFE)
                ])
                ("eq_conv_b_isobj", Br(Cond.CZero(Reg.RDX), "eq_slow", "eq_conv_b_call"))
                ("eq_conv_b_call", seqList [
                    Instr(X64.push Reg.RAX)   // save converted a
                    Instr(X64.push Reg.RCX)   // save original b for thisArg
                    Context.syncAllocPtr
                    // Try valueOf first (ToPrimitive default hint = "number" for objects)
                    if toPrimNumAddr <> 0L then
                        Instr(X64.push Reg.RCX)   // arg for to_primitive_number
                        CallAddr toPrimNumAddr
                        Instr(X64.addImmBest Reg.RSP 8)
                        Context.reloadAllocPtr
                        Br(Cond.CNotZero(Reg.RAX), "eq_conv_b_apply", "eq_conv_b_trystr")
                    else
                        Goto "eq_conv_b_trystr"
                ])
                ("eq_conv_b_trystr", seqList [
                    // valueOf not found, try toString — original b still on stack top
                    Instr(X64.pop Reg.RCX)    // pop original b
                    Instr(X64.push Reg.RCX)   // re-push for later use
                    Context.syncAllocPtr
                    Instr(X64.push Reg.RCX)   // arg for to_primitive_string
                    CallAddr toPrimStrAddr
                    Instr(X64.addImmBest Reg.RSP 8)
                    Context.reloadAllocPtr
                    Br(Cond.CNotZero(Reg.RAX), "eq_conv_b_apply", "eq_conv_b_nofn")
                ])
                ("eq_conv_b_nofn", seqList [
                    Instr(X64.pop Reg.RCX)   // restore original b
                    Instr(X64.pop Reg.RAX)   // restore converted a
                    Goto "eq_slow"
                ])
                ("eq_conv_b_apply", seqList [
                    // Stack: [original b][converted a]; RAX = found fn
                    Instr(X64.pop Reg.RDX)   // RDX = original b (thisArg)
                    Instr(X64.push Reg.RDX)  // re-push original b (for toString fallback)
                    Context.syncAllocPtr
                    Instr(X64.movImm64 Reg.RSI 3UL)
                    Instr(X64.push Reg.RSI)
                    Instr(X64.push Reg.RDX)
                    Instr(X64.push Reg.RAX)
                    CallAddr fnApplyAddr
                    Instr(X64.addImmBest Reg.RSP 24)
                    Context.reloadAllocPtr
                    // Check if result is still an object
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 7)
                    Br(Cond.CNotZero(Reg.RDX), "eq_conv_b_prim_ok", "eq_conv_b_chk_result")
                ])
                ("eq_conv_b_chk_result", seqList [
                    Br(Cond.CNotZero(Reg.RAX), "eq_conv_b_chk_ht2", "eq_conv_b_prim_ok")
                ])
                ("eq_conv_b_chk_ht2", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Heap.addBase Reg.RDX
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    Instr(X64.movImm32 Reg.RSI 2u)
                    Br(Cond.CBelow(Reg.RDX, Reg.RSI), "eq_conv_b_prim_ok", "eq_conv_b_fallback_str")
                ])
                ("eq_conv_b_fallback_str", seqList [
                    // valueOf returned object; try toString on original b
                    Instr(X64.pop Reg.RCX)   // pop original b
                    Instr(X64.push Reg.RCX)  // re-push
                    Context.syncAllocPtr
                    Instr(X64.push Reg.RCX)
                    CallAddr toPrimStrAddr
                    Instr(X64.addImmBest Reg.RSP 8)
                    Context.reloadAllocPtr
                    Br(Cond.CNotZero(Reg.RAX), "eq_conv_b_apply_str", "eq_conv_b_prim_ok_orig")
                ])
                ("eq_conv_b_apply_str", seqList [
                    Instr(X64.pop Reg.RDX)   // original b (thisArg)
                    Context.syncAllocPtr
                    Instr(X64.movImm64 Reg.RSI 3UL)
                    Instr(X64.push Reg.RSI)
                    Instr(X64.push Reg.RDX)
                    Instr(X64.push Reg.RAX)
                    CallAddr fnApplyAddr
                    Instr(X64.addImmBest Reg.RSP 24)
                    Context.reloadAllocPtr
                    Instr(X64.movRegReg Reg.RCX Reg.RAX)
                    Instr(X64.pop Reg.RAX)   // restore converted a
                    Goto "eq_slow"
                ])
                ("eq_conv_b_prim_ok_orig", seqList [
                    Instr(X64.pop Reg.RCX)   // pop original b (use as-is)
                    Instr(X64.pop Reg.RAX)   // restore converted a
                    Goto "eq_slow"
                ])
                ("eq_conv_b_prim_ok", seqList [
                    Instr(X64.movRegReg Reg.RCX Reg.RAX)  // b = converted result
                    Instr(X64.addImmBest Reg.RSP 8)  // discard saved original b
                    Instr(X64.pop Reg.RAX)   // restore converted a
                    Goto "eq_slow"
                ])
                // Slow path: handles boolean coercion, string-to-number, etc.
                // allocatableRegs already pushed by eq_pre_slow
                ("eq_slow", seqList [
                    Context.syncAllocPtr
                    Instr(X64.subImmBest Reg.RSP 8)
                    Instr(X64.push Reg.RCX)
                    Instr(X64.push Reg.RAX)
                    CallAddr slowAddr
                    Instr(X64.addImmBest Reg.RSP 24)
                    yield! allocatableRegs |> List.rev |> List.map (fun reg -> Instr(X64.pop reg))
                    Context.reloadAllocPtr
                    Goto "eq_done"
                ])
                ("eq_true", seqList [
                    Instr(X64.movImm32 Reg.RAX 5u)  // JS true
                    Goto "eq_done"
                ])
                ("eq_false", seqList [
                    Instr(X64.movImm32 Reg.RAX 4u)  // JS false
                    Goto "eq_done"
                ])
                ("eq_done", Nil)
            ]
        ]

    | LowJsOp(JsNe), [a; b] ->
        // Loose inequality: inverse of loose_eq
        let slowAddr = BuiltinRegistry.getAddress builtins "loose_eq"
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            LabelBlock [
                ("ne_chk", Br(Cond.CEqual(Reg.RAX, Reg.RCX), "ne_bit_eq_nan", "ne_smi_chk"))
                // Bit-equal: check for NaN (NaN != NaN must be true)
                // (Any non-zero tag and the zero word are immediates: see JsEq.)
                ("ne_bit_eq_nan", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 7)
                ])
                ("ne_bit_eq_tag", Br(Cond.CNotZero(Reg.RDX), "ne_false", "ne_bit_eq_zero"))
                ("ne_bit_eq_zero", Br(Cond.CZero(Reg.RAX), "ne_false", "ne_bit_eq_heap"))
                ("ne_bit_eq_heap", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Heap.addBase Reg.RDX
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                ])
                // HeapTag.Number = 0; if not number, not-equal is false (they're equal)
                ("ne_bit_eq_numchk", Br(Cond.CNotZero(Reg.RDX), "ne_false", "ne_bit_eq_nantest"))
                ("ne_bit_eq_nantest", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Heap.addBase Reg.RDX
                    Instr(movsdXmmMemDisp8 Xmm.Xmm0 Reg.RDX 4y)
                    Instr(ucomisd Xmm.Xmm0 Xmm.Xmm0)
                    Instr(setp Reg.RDX)   // 1 if NaN
                    Instr(movzxRegByte Reg.RDX Reg.RDX)
                ])
                ("ne_bit_eq_result", Br(Cond.CNotZero(Reg.RDX), "ne_true", "ne_false"))
                // Both Smi: different values means not equal
                ("ne_smi_chk", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(orRegReg Reg.RDX Reg.RCX)
                    Instr(andImmBest Reg.RDX 1)
                ])
                ("ne_smi_chk2", Br(Cond.CNotZero(Reg.RDX), "ne_pre_slow", "ne_nul_a"))
                ("ne_nul_a", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX -2)
                    Instr(X64.subImmBest Reg.RDX 2)
                ])
                ("ne_nul_a2", Br(Cond.CNotZero(Reg.RDX), "ne_pre_slow", "ne_nul_b"))
                ("ne_nul_b", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImmBest Reg.RDX -2)
                    Instr(X64.subImmBest Reg.RDX 2)
                ])
                ("ne_nul_b2", Br(Cond.CNotZero(Reg.RDX), "ne_true", "ne_false"))
                ("ne_pre_slow", seqList [
                    Context.syncAllocPtr
                    yield! allocatableRegs |> List.map (fun reg -> Instr(X64.push reg))
                    if toPrimStrAddr <> 0L && fnApplyAddr <> 0L then
                        Goto "ne_conv_a"
                    else
                        Goto "ne_slow"
                ])
                // ToPrimitive conversion for operand A
                ("ne_conv_a", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 7)
                    Br(Cond.CNotZero(Reg.RDX), "ne_conv_b", "ne_conv_a_chknull")
                ])
                ("ne_conv_a_chknull", Br(Cond.CNotZero(Reg.RAX), "ne_conv_a_chkht", "ne_conv_b"))
                ("ne_conv_a_chkht", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Heap.addBase Reg.RDX
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    Instr(andImmBest Reg.RDX 0xFE)
                ])
                ("ne_conv_a_isobj", Br(Cond.CZero(Reg.RDX), "ne_conv_b", "ne_conv_a_chkb"))
                ("ne_conv_a_chkb", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImmBest Reg.RDX 7)
                    Br(Cond.CNotZero(Reg.RDX), "ne_conv_a_call", "ne_conv_a_chkb2")
                ])
                ("ne_conv_a_chkb2", seqList [
                    Br(Cond.CNotZero(Reg.RCX), "ne_conv_a_chkb_ht", "ne_slow")
                ])
                ("ne_conv_a_chkb_ht", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Heap.addBase Reg.RDX
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    Instr(andImmBest Reg.RDX 0xFE)
                    Br(Cond.CZero(Reg.RDX), "ne_conv_a_call", "ne_slow")
                ])
                ("ne_conv_a_call", seqList [
                    Instr(X64.push Reg.RCX)
                    Instr(X64.push Reg.RAX)
                    Context.syncAllocPtr
                    // Try valueOf first (ToPrimitive default hint = "number" for objects)
                    if toPrimNumAddr <> 0L then
                        Instr(X64.push Reg.RAX)
                        CallAddr toPrimNumAddr
                        Instr(X64.addImmBest Reg.RSP 8)
                        Context.reloadAllocPtr
                        Br(Cond.CNotZero(Reg.RAX), "ne_conv_a_apply", "ne_conv_a_trystr")
                    else
                        Goto "ne_conv_a_trystr"
                ])
                ("ne_conv_a_trystr", seqList [
                    Instr(X64.pop Reg.RAX)    // pop original a
                    Instr(X64.push Reg.RAX)   // re-push
                    Context.syncAllocPtr
                    Instr(X64.push Reg.RAX)
                    CallAddr toPrimStrAddr
                    Instr(X64.addImmBest Reg.RSP 8)
                    Context.reloadAllocPtr
                    Br(Cond.CNotZero(Reg.RAX), "ne_conv_a_apply", "ne_conv_a_nofn")
                ])
                ("ne_conv_a_nofn", seqList [
                    Instr(X64.pop Reg.RAX)
                    Instr(X64.pop Reg.RCX)
                    Goto "ne_conv_b"
                ])
                ("ne_conv_a_apply", seqList [
                    // Stack: [original a][b]; RAX = found fn
                    Instr(X64.pop Reg.RDX)   // original a
                    Instr(X64.push Reg.RDX)  // re-push for toString fallback
                    Context.syncAllocPtr
                    Instr(X64.movImm64 Reg.RSI 3UL)
                    Instr(X64.push Reg.RSI)
                    Instr(X64.push Reg.RDX)
                    Instr(X64.push Reg.RAX)
                    CallAddr fnApplyAddr
                    Instr(X64.addImmBest Reg.RSP 24)
                    Context.reloadAllocPtr
                    // Check if result is still an object
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 7)
                    Br(Cond.CNotZero(Reg.RDX), "ne_conv_a_prim_ok", "ne_conv_a_chk_result")
                ])
                ("ne_conv_a_chk_result", seqList [
                    Br(Cond.CNotZero(Reg.RAX), "ne_conv_a_chk_ht", "ne_conv_a_prim_ok")
                ])
                ("ne_conv_a_chk_ht", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Heap.addBase Reg.RDX
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    Instr(X64.movImm32 Reg.RSI 2u)
                    Br(Cond.CBelow(Reg.RDX, Reg.RSI), "ne_conv_a_prim_ok", "ne_conv_a_fallback_str")
                ])
                ("ne_conv_a_fallback_str", seqList [
                    Instr(X64.pop Reg.RAX)   // pop original a
                    Instr(X64.push Reg.RAX)  // re-push
                    Context.syncAllocPtr
                    Instr(X64.push Reg.RAX)
                    CallAddr toPrimStrAddr
                    Instr(X64.addImmBest Reg.RSP 8)
                    Context.reloadAllocPtr
                    Br(Cond.CNotZero(Reg.RAX), "ne_conv_a_apply_str", "ne_conv_a_prim_ok_orig")
                ])
                ("ne_conv_a_apply_str", seqList [
                    Instr(X64.pop Reg.RDX)
                    Context.syncAllocPtr
                    Instr(X64.movImm64 Reg.RSI 3UL)
                    Instr(X64.push Reg.RSI)
                    Instr(X64.push Reg.RDX)
                    Instr(X64.push Reg.RAX)
                    CallAddr fnApplyAddr
                    Instr(X64.addImmBest Reg.RSP 24)
                    Context.reloadAllocPtr
                    Instr(X64.pop Reg.RCX)
                    Goto "ne_conv_b"
                ])
                ("ne_conv_a_prim_ok_orig", seqList [
                    Instr(X64.pop Reg.RAX)
                    Instr(X64.pop Reg.RCX)
                    Goto "ne_conv_b"
                ])
                ("ne_conv_a_prim_ok", seqList [
                    Instr(X64.addImmBest Reg.RSP 8)  // discard saved original a
                    Instr(X64.pop Reg.RCX)
                    Goto "ne_conv_b"
                ])
                // ToPrimitive conversion for operand B
                ("ne_conv_b", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImmBest Reg.RDX 7)
                    Br(Cond.CNotZero(Reg.RDX), "ne_slow", "ne_conv_b_chknull")
                ])
                ("ne_conv_b_chknull", Br(Cond.CNotZero(Reg.RCX), "ne_conv_b_chkht", "ne_slow"))
                ("ne_conv_b_chkht", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Heap.addBase Reg.RDX
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    Instr(andImmBest Reg.RDX 0xFE)
                ])
                ("ne_conv_b_isobj", Br(Cond.CZero(Reg.RDX), "ne_slow", "ne_conv_b_call"))
                ("ne_conv_b_call", seqList [
                    Instr(X64.push Reg.RAX)
                    Instr(X64.push Reg.RCX)
                    Context.syncAllocPtr
                    // Try valueOf first (ToPrimitive default hint = "number" for objects)
                    if toPrimNumAddr <> 0L then
                        Instr(X64.push Reg.RCX)
                        CallAddr toPrimNumAddr
                        Instr(X64.addImmBest Reg.RSP 8)
                        Context.reloadAllocPtr
                        Br(Cond.CNotZero(Reg.RAX), "ne_conv_b_apply", "ne_conv_b_trystr")
                    else
                        Goto "ne_conv_b_trystr"
                ])
                ("ne_conv_b_trystr", seqList [
                    Instr(X64.pop Reg.RCX)    // pop original b
                    Instr(X64.push Reg.RCX)   // re-push
                    Context.syncAllocPtr
                    Instr(X64.push Reg.RCX)
                    CallAddr toPrimStrAddr
                    Instr(X64.addImmBest Reg.RSP 8)
                    Context.reloadAllocPtr
                    Br(Cond.CNotZero(Reg.RAX), "ne_conv_b_apply", "ne_conv_b_nofn")
                ])
                ("ne_conv_b_nofn", seqList [
                    Instr(X64.pop Reg.RCX)
                    Instr(X64.pop Reg.RAX)
                    Goto "ne_slow"
                ])
                ("ne_conv_b_apply", seqList [
                    // Stack: [original b][converted a]; RAX = found fn
                    Instr(X64.pop Reg.RDX)   // original b
                    Instr(X64.push Reg.RDX)  // re-push for toString fallback
                    Context.syncAllocPtr
                    Instr(X64.movImm64 Reg.RSI 3UL)
                    Instr(X64.push Reg.RSI)
                    Instr(X64.push Reg.RDX)
                    Instr(X64.push Reg.RAX)
                    CallAddr fnApplyAddr
                    Instr(X64.addImmBest Reg.RSP 24)
                    Context.reloadAllocPtr
                    // Check if result is still an object
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 7)
                    Br(Cond.CNotZero(Reg.RDX), "ne_conv_b_prim_ok", "ne_conv_b_chk_result")
                ])
                ("ne_conv_b_chk_result", seqList [
                    Br(Cond.CNotZero(Reg.RAX), "ne_conv_b_chk_ht2", "ne_conv_b_prim_ok")
                ])
                ("ne_conv_b_chk_ht2", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Heap.addBase Reg.RDX
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    Instr(X64.movImm32 Reg.RSI 2u)
                    Br(Cond.CBelow(Reg.RDX, Reg.RSI), "ne_conv_b_prim_ok", "ne_conv_b_fallback_str")
                ])
                ("ne_conv_b_fallback_str", seqList [
                    Instr(X64.pop Reg.RCX)   // pop original b
                    Instr(X64.push Reg.RCX)  // re-push
                    Context.syncAllocPtr
                    Instr(X64.push Reg.RCX)
                    CallAddr toPrimStrAddr
                    Instr(X64.addImmBest Reg.RSP 8)
                    Context.reloadAllocPtr
                    Br(Cond.CNotZero(Reg.RAX), "ne_conv_b_apply_str", "ne_conv_b_prim_ok_orig")
                ])
                ("ne_conv_b_apply_str", seqList [
                    Instr(X64.pop Reg.RDX)
                    Context.syncAllocPtr
                    Instr(X64.movImm64 Reg.RSI 3UL)
                    Instr(X64.push Reg.RSI)
                    Instr(X64.push Reg.RDX)
                    Instr(X64.push Reg.RAX)
                    CallAddr fnApplyAddr
                    Instr(X64.addImmBest Reg.RSP 24)
                    Context.reloadAllocPtr
                    Instr(X64.movRegReg Reg.RCX Reg.RAX)
                    Instr(X64.pop Reg.RAX)
                    Goto "ne_slow"
                ])
                ("ne_conv_b_prim_ok_orig", seqList [
                    Instr(X64.pop Reg.RCX)
                    Instr(X64.pop Reg.RAX)
                    Goto "ne_slow"
                ])
                ("ne_conv_b_prim_ok", seqList [
                    Instr(X64.movRegReg Reg.RCX Reg.RAX)
                    Instr(X64.addImmBest Reg.RSP 8)  // discard saved original b
                    Instr(X64.pop Reg.RAX)
                    Goto "ne_slow"
                ])
                ("ne_slow", seqList [
                    Context.syncAllocPtr
                    Instr(X64.subImmBest Reg.RSP 8)
                    Instr(X64.push Reg.RCX)
                    Instr(X64.push Reg.RAX)
                    CallAddr slowAddr
                    Instr(X64.addImmBest Reg.RSP 24)
                    yield! allocatableRegs |> List.rev |> List.map (fun reg -> Instr(X64.pop reg))
                    Context.reloadAllocPtr
                    // Invert: loose_eq returns 5(true)/4(false), flip bit 0
                    Instr(X64.movImm32 Reg.RDX 1u)
                    Instr(xorRegReg Reg.RAX Reg.RDX)
                    Goto "ne_done"
                ])
                ("ne_true", seqList [
                    Instr(X64.movImm32 Reg.RAX 5u)  // JS true
                    Goto "ne_done"
                ])
                ("ne_false", seqList [
                    Instr(X64.movImm32 Reg.RAX 4u)  // JS false
                    Goto "ne_done"
                ])
                ("ne_done", Nil)
            ]
        ]

    | LowJsOp(JsLt), [a; b] -> jsRelational a b setl setb setb setb

    | LowJsOp(JsLe), [a; b] -> jsRelational a b setle setb setbe setbe

    | LowJsOp(JsGt), [a; b] -> jsRelational a b setg seta seta seta

    | LowJsOp(JsGe), [a; b] -> jsRelational a b setge seta setae setae

    | LowJsOp(JsNeg), [a] ->
        // Negate: Smi fast path (2 - x) and HeapNumber float path (0.0 - x)
        // Special case: -0 must produce HeapNumber(-0.0), not Smi(0)
        seqList [
            loadAtomTo ctx a Reg.RCX
            Instr(X64.movRegReg Reg.RDX Reg.RCX)
            Instr(andImmBest Reg.RDX 1)
            LabelBlock [
                ("smi_chk", Br(Cond.CZero(Reg.RDX), "float", "smi"))
                ("smi", seqList [
                    // Check if Smi is 0 (tagged value = 1): -0 must be HeapNumber
                    // Subtract 1 from copy to check: (val - 1) == 0 means Smi(0)
                    Instr(X64.movRegReg Reg.RAX Reg.RCX)
                    Instr(X64.addImmBest Reg.RAX -1) // sub 1
                    LabelBlock [
                        ("zero_chk", Br(Cond.CZero(Reg.RAX), "neg_zero", "smi_neg"))
                        ("smi_neg", seqList [
                            Instr(X64.movImm64 Reg.RAX 2UL)
                            Instr(subRegReg Reg.RAX Reg.RCX)
                            Instr(X64.truncate32 Reg.RAX)
                            Goto "done_inner"
                        ])
                        ("neg_zero", seqList [
                            // Allocate HeapNumber with -0.0 (sign bit set, rest zero)
                            Instr(X64.xorRegReg Reg.RDX Reg.RDX)
                            Alloc.storeHeaderWord32 0 Reg.RDX // header: tag=0 (Number)
                            Instr(X64.movImm64 Reg.RAX 0x8000000000000000UL) // -0.0 bits
                            Alloc.storeHeaderWord32 4 Reg.RAX
                            Alloc.takeRef Reg.RAX
                            Alloc.bump 16
                            Context.syncAllocPtr
                            Goto "done_inner"
                        ])
                        ("done_inner", Goto "done")
                    ]
                ])
                ("float", seqList [
                    // HeapNumber: load float64, negate via 0.0 - x, alloc HeapNumber
                    Heap.addBase Reg.RCX
                    Instr(movsdXmmMemDisp8 Xmm.Xmm1 Reg.RCX 4y)
                    Instr(X64.xorRegReg Reg.RAX Reg.RAX)
                    Instr(cvtsi2sdXmmReg Xmm.Xmm0 Reg.RAX)
                    Instr(subsdXmmXmm Xmm.Xmm0 Xmm.Xmm1)
                    Instr(movqRegXmm Reg.RAX Xmm.Xmm0)
                    // Allocate HeapNumber
                    Instr(X64.xorRegReg Reg.RDX Reg.RDX)
                    Alloc.storeHeaderWord32 0 Reg.RDX
                    Alloc.storeHeaderWord32 4 Reg.RAX
                    Alloc.takeRef Reg.RAX
                    Alloc.bump 16
                    Context.syncAllocPtr
                    Goto "done"
                ])
                ("done", Nil)
            ]
        ]

    | LowJsOp(JsNot), [a] ->
        // Logical not: returns true (5) if falsy, false (4) if truthy
        // Falsy immediates: Smi 0 (1), null (2), undefined (3), false (4) = values 1-4
        // value < 5 (signed) catches all four
        seqList [
            loadAtomTo ctx a Reg.RAX
            Instr(X64.cmpImmBest Reg.RAX 5)
            Instr(setl Reg.RAX)
            Instr(movzxRegByte Reg.RAX Reg.RAX)
            Instr(X64.addImmBest Reg.RAX 4)
        ]

    | LowJsOp(JsAnd), [a; b] ->
        // Logical AND: returns a if falsy (value < 5), else b
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(X64.cmpImmBest Reg.RAX 5)
            Instr(X64.cmovge Reg.RAX Reg.RCX)
        ]

    | LowJsOp(JsOr), [a; b] ->
        // Logical OR: returns a if truthy (value >= 5), else b
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(X64.cmpImmBest Reg.RAX 5)
            Instr(X64.cmovl Reg.RAX Reg.RCX)
        ]

    | LowJsOp(JsNullCoalesce), [a; b] ->
        // Nullish coalescing: returns a unless a is null(2) or undefined(3)
        // Check: (a == 2 || a == 3) ? b : a
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            // Check for null (2)
            Instr(X64.cmpImmBest Reg.RAX 2)
            Instr(X64.cmove Reg.RAX Reg.RCX)
            // Check for undefined (3)
            Instr(X64.cmpImmBest Reg.RAX 3)
            Instr(X64.cmove Reg.RAX Reg.RCX)
        ]

    | LowJsOp(JsTypeOf), [a] ->
        genPrimopWithCallerSaved ctx builtins callerSavedRegs (LowBuiltin "js_typeof") [a]

    | LowJsOp(jsOp), _ ->
        failwithf "JsOp %A not yet implemented in LowCodeGen" jsOp

    // Exception payload - after ThrowWithUnwind jumps to handler, RAX has the exception value
    | LowBuiltin("get_exn_payload"), _ ->
        // RAX already contains the exception value from ThrowWithUnwind
        seqList []

    // Store exception value to context (for lexical throws before TGoto to handler)
    | LowBuiltin("store_exn_value"), [value] ->
        seqList [
            loadAtomTo ctx value Reg.RAX
            storeContextField Context.ExceptionValue Reg.RAX  // Context.ExceptionValue
        ]

    // Load and consume exception value from context (handler reads this after
    // throw). Once a catch binding has been materialized, the exception is
    // handled; leaving it in Context.ExceptionValue makes later protected
    // calls/microtasks observe a stale throw.
    | LowBuiltin("load_exn_value"), _ ->
        seqList [
            loadContextField Reg.RAX Context.ExceptionValue  // Context.ExceptionValue
            Instr(X64.xorRegReg Reg.RCX Reg.RCX)
            storeContextField Context.ExceptionValue Reg.RCX
        ]

    // Load globalThis from context and canonicalize it in generated code.
    // Must load at runtime (not bake as immediate) since GC can move globalThis.
    // QuoteLang install code can keep this value live across calls that normalize
    // context.GlobalThis internally, so returning the raw forwarded offset can
    // leak stale heap offsets into global properties such as window/self.
    | LowBuiltin("load_global_this"), _ ->
        let disp = 136 - contextSize  // ContextOffsets.GlobalThis=136
        let entry = freshGuardLabel "load_global_this"
        let checkNonNull = freshGuardLabel "load_global_this_non_null"
        let checkForward = freshGuardLabel "load_global_this_forward_check"
        let forwarded = freshGuardLabel "load_global_this_forwarded"
        let doneLabel = freshGuardLabel "load_global_this_done"
        LabelBlock [
            (entry, seqList [
                Instr(mov32RegMemDisp32 Reg.RAX heapBaseReg disp)
                Instr(X64.movRegReg Reg.RDX Reg.RAX)
                Instr(andImmBest Reg.RDX 7)
                Br(Cond.CNotZero Reg.RDX, doneLabel, checkNonNull)
            ])
            (checkNonNull,
                Br(Cond.CZero Reg.RAX, doneLabel, checkForward))
            (checkForward, seqList [
                Instr(X64.movRegReg Reg.RCX Reg.RAX)
                Instr(X64.addRegReg Reg.RCX heapBaseReg)
                Instr(movzxRegMemByte Reg.RDX Reg.RCX)
                Instr(X64.subImmBest Reg.RDX 7)
                Br(Cond.CZero Reg.RDX, forwarded, doneLabel)
            ])
            (forwarded, seqList [
                Instr(mov32RegMemDisp32 Reg.RAX Reg.RCX 4)
                Instr(movMemDisp32Reg32 heapBaseReg (int32 disp) Reg.RAX)
                Goto checkNonNull
            ])
            (doneLabel, Nil)
        ]

    | LowBuiltin("load_array_prototype"), _ ->
        loadContextField Reg.RAX Context.ArrayProtoAddr  // ContextOffsets.ArrayProtoAddr

    | LowBuiltin("load_string_prototype"), _ ->
        loadContextField Reg.RAX Context.StringProtoAddr  // ContextOffsets.StringProtoAddr

    | LowBuiltin("js_string_length_value"), [value] ->
        let p = freshGuardLabel "js_str_len"
        let entry = p + "_entry"
        let nonZero = p + "_non_zero"
        let deref = p + "_deref"
        let checkTag = p + "_check_tag"
        let forwarded = p + "_forwarded"
        let stringCheck = p + "_string_check"
        let length = p + "_length"
        let zero = p + "_zero"
        let doneLabel = p + "_done"
        LabelBlock [
            (entry, seqList [
                loadAtomTo ctx value Reg.RAX
                Br(Cond.CZero Reg.RAX, zero, nonZero)
            ])
            (nonZero, seqList [
                Instr(X64.movRegReg Reg.RDX Reg.RAX)
                Instr(andImmBest Reg.RDX 7)
                Br(Cond.CNotZero Reg.RDX, zero, deref)
            ])
            (deref, seqList [
                Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                Goto checkTag
            ])
            (checkTag, seqList [
                Instr(movzxRegMemByte Reg.RDX Reg.RAX)
                Instr(X64.subImmBest Reg.RDX 7)
                Br(Cond.CZero Reg.RDX, forwarded, stringCheck)
            ])
            (forwarded, seqList [
                Instr(movReg32MemDisp8 Reg.RAX Reg.RAX 4y)
                Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                Goto checkTag
            ])
            (stringCheck, seqList [
                Instr(movzxRegMemByte Reg.RDX Reg.RAX)
                Instr(X64.subImmBest Reg.RDX 1)
                Br(Cond.CZero Reg.RDX, length, zero)
            ])
            (length, seqList [
                Instr(movReg32Mem Reg.RAX Reg.RAX)
                Instr(shrRegImm8 Reg.RAX 8uy)
                Goto doneLabel
            ])
            (zero, seqList [
                Instr(X64.xorRegReg Reg.RAX Reg.RAX)
                Goto doneLabel
            ])
            (doneLabel, Nil)
        ]

    | LowBuiltin("js_string_char_code_at"), [value; index] ->
        let p = freshGuardLabel "js_str_char"
        let entry = p + "_entry"
        let nonZero = p + "_non_zero"
        let deref = p + "_deref"
        let checkTag = p + "_check_tag"
        let forwarded = p + "_forwarded"
        let stringCheck = p + "_string_check"
        let boundsCheck = p + "_bounds_check"
        let loadChar = p + "_load"
        let zero = p + "_zero"
        let doneLabel = p + "_done"
        LabelBlock [
            (entry, seqList [
                loadAtomTo ctx value Reg.RAX
                loadAtomTo ctx index Reg.RCX
                Br(Cond.CZero Reg.RAX, zero, nonZero)
            ])
            (nonZero, seqList [
                Instr(X64.movRegReg Reg.RDX Reg.RAX)
                Instr(andImmBest Reg.RDX 7)
                Br(Cond.CNotZero Reg.RDX, zero, deref)
            ])
            (deref, seqList [
                Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                Goto checkTag
            ])
            (checkTag, seqList [
                Instr(movzxRegMemByte Reg.RDX Reg.RAX)
                Instr(X64.subImmBest Reg.RDX 7)
                Br(Cond.CZero Reg.RDX, forwarded, stringCheck)
            ])
            (forwarded, seqList [
                Instr(movReg32MemDisp8 Reg.RAX Reg.RAX 4y)
                Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                Goto checkTag
            ])
            (stringCheck, seqList [
                Instr(movzxRegMemByte Reg.RDX Reg.RAX)
                Instr(X64.subImmBest Reg.RDX 1)
                Br(Cond.CZero Reg.RDX, boundsCheck, zero)
            ])
            (boundsCheck, seqList [
                Instr(movReg32Mem Reg.RDX Reg.RAX)
                Instr(shrRegImm8 Reg.RDX 8uy)
                Br(Cond.CBelow(Reg.RCX, Reg.RDX), loadChar, zero)
            ])
            (loadChar, seqList [
                Instr(leaRegSib Reg.RAX Reg.RAX Reg.RCX 2)
                Instr(X64.addImmBest Reg.RAX 4)
                Instr(movzxRegMemWord Reg.RAX Reg.RAX)
                Goto doneLabel
            ])
            (zero, seqList [
                Instr(X64.xorRegReg Reg.RAX Reg.RAX)
                Goto doneLabel
            ])
            (doneLabel, Nil)
        ]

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
        | None when BuiltinRegistry.isRegistered builtins name ->
            genRegisteredBuiltinCall ctx builtins callerSavedRegs name args
        | None -> failwithf "Invalid primop: %A with %d args" primop (List.length args)

    | LowBuiltin("arr_len_smi"), [arr] ->
        Instr(genArrLenSmiRaw ctx arr)

    | LowBuiltin("arr_get_index"), [arr; index] ->
        Instr(genArrGetIndexRaw ctx arr index)

    | LowBuiltin("method_arr_push"), [arr; value] when BuiltinRegistry.isRegistered builtins "method_arr_push" ->
        genArrPushFastPath ctx builtins callerSavedRegs arr value

    // Pre-compiled builtins - look up address and generate call
    // Must save/restore caller-saved registers (R8-R11, RDX) since builtins clobber them
    | LowBuiltin(name), _ when BuiltinRegistry.isRegistered builtins name ->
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

/// Process linear LowIR nodes in a tight loop, returning the first non-linear node.
let private compileLinear (ctx: AllocCtx) (builtins: BuiltinRegistry) (acc: ResizeArray<S>) (startExpr: Expr) : LinearTerminal =
    let mutable current = startExpr
    let mutable running = true
    let mutable terminal = None
    let advance body used =
        releaseDeadAtomUses ctx body used
        current <- body
    while running do
        match current with
        | LetAtom(vr, Vreg src, body) when tryCoalesceCopy ctx vr src ->
            advance body [Vreg src]
        | LetAtom(vr, atom, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- atomIsRoot ctx atom
            setKnownFactsFromAtom ctx vr atom
            acc.Add(loadAtom ctx atom)
            acc.Add(storeTo ctx loc)
            advance body [atom]
        | LetPrim(vr, LowBuiltin("AllocPtr"), [], body) ->
            current <- LetAllocPtr(vr, body)
        | LetPrim(vr, LowBuiltin name, args, body) when isFSharpAggregateAllocationConstructor name ->
            current <- LetFSharpPackedAggregate(vr, name, args, body)
        | LetPrim(vr, primop, args, CaseJsBool(Vreg condVr, thn, els))
            when condVr = vr && canBranchOnFreshPrimResult ctx vr thn els ->
            let body = CaseJsBool(Vreg condVr, thn, els)
            match tryDirectBranchTest primop args with
            | Some test when not (primReturnsScalarBool primop) ->
                terminal <- Some(TerminalBranch(test, thn, els))
                running <- false
            | _ when directPrimBranchEnabled() && not (primReturnsScalarBool primop) ->
                let callerSaved = callerSavedRegsForPrimop ctx vr primop args body
                acc.Add(withJsOpSlowPathRootFrame ctx vr primop args body (fun () -> genPrimopWithCallerSaved ctx builtins (Some callerSaved) primop args))
                releaseDeadAtomUses ctx body args
                terminal <- Some(TerminalBranch(BranchRaxJsBool, thn, els))
                running <- false
            | _ ->
                let loc = allocate ctx vr
                ctx.RootKinds.[vr] <- classifyPrimResult ctx primop || ctx.KnownRefVRegs.Contains vr
                setKnownFactsFromPrim ctx vr primop args
                let callerSaved = callerSavedRegsForPrimop ctx vr primop args body
                acc.Add(withJsOpSlowPathRootFrame ctx vr primop args body (fun () -> genPrimopWithCallerSaved ctx builtins (Some callerSaved) primop args))
                acc.Add(storeTo ctx loc)
                advance body args
        | LetPrim(vr, primop, args, CaseRawBool(Vreg condVr, thn, els))
            when condVr = vr && canBranchOnFreshPrimResult ctx vr thn els ->
            let body = CaseRawBool(Vreg condVr, thn, els)
            match tryDirectBranchTest primop args with
            | Some test ->
                terminal <- Some(TerminalBranch(test, thn, els))
                running <- false
            | None when directPrimBranchEnabled() ->
                let callerSaved = callerSavedRegsForPrimop ctx vr primop args body
                acc.Add(withJsOpSlowPathRootFrame ctx vr primop args body (fun () -> genPrimopWithCallerSaved ctx builtins (Some callerSaved) primop args))
                releaseDeadAtomUses ctx body args
                terminal <- Some(TerminalBranch(BranchRaxScalarBool, thn, els))
                running <- false
            | None ->
                let loc = allocate ctx vr
                ctx.RootKinds.[vr] <- classifyPrimResult ctx primop || ctx.KnownRefVRegs.Contains vr
                setKnownFactsFromPrim ctx vr primop args
                let callerSaved = callerSavedRegsForPrimop ctx vr primop args body
                acc.Add(withJsOpSlowPathRootFrame ctx vr primop args body (fun () -> genPrimopWithCallerSaved ctx builtins (Some callerSaved) primop args))
                acc.Add(storeTo ctx loc)
                advance body args
        | LetPrim(vr, primop, args, body) when canSkipDeadPrimResultStore ctx vr primop body ->
            let callerSaved = callerSavedRegsForBody ctx body
            acc.Add(withJsOpSlowPathRootFrame ctx vr primop args body (fun () -> genPrimopEffectOnlyWithCallerSaved ctx builtins (Some callerSaved) primop args))
            advance body args
        | LetPrim(vr, primop, args, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- classifyPrimResult ctx primop || ctx.KnownRefVRegs.Contains vr
            setKnownFactsFromPrim ctx vr primop args
            let callerSaved = callerSavedRegsForPrimop ctx vr primop args body
            acc.Add(withJsOpSlowPathRootFrame ctx vr primop args body (fun () -> genPrimopWithCallerSaved ctx builtins (Some callerSaved) primop args))
            acc.Add(storeTo ctx loc)
            advance body args
        | LetLoad(vr, width, ptr, body) ->
            let loc = allocate ctx vr
            // Only 32-bit loads can yield compressed heap refs; W8/W16 results
            // (chars, flag bytes) are raw ints and must never be root-marked —
            // a char code ≡ 0 mod 8 aliases a young-space offset and the GC
            // would "evacuate" it (see classifyPrimResult comment).
            ctx.RootKinds.[vr] <- (width = W32) || ctx.KnownRefVRegs.Contains vr
            acc.Add(loadAtomTo ctx ptr Reg.RAX)
            acc.Add(match width with
                    | W8 -> Instr(movzxRegMemByte Reg.RAX Reg.RAX)
                    | W16 -> Instr(movzxRegMemWord Reg.RAX Reg.RAX)
                    | W32 -> Instr(movReg32Mem Reg.RAX Reg.RAX)
                    | W64 -> Instr(movRegMem Reg.RAX Reg.RAX))
            acc.Add(storeTo ctx loc)
            advance body [ptr]
        | Store(width, ptr, value, body) ->
            acc.Add(loadAtomTo ctx ptr Reg.RAX)
            acc.Add(loadAtomTo ctx value Reg.RCX)
            acc.Add(match width with
                    | W8 -> Instr(movMemReg8 Reg.RAX Reg.RCX)
                    | W16 -> Instr(movMemReg16 Reg.RAX Reg.RCX)
                    | W32 -> Instr(movMemReg32 Reg.RAX Reg.RCX)
                    | W64 -> Instr(movMemReg Reg.RAX Reg.RCX))
            advance body [ptr; value]
        | LetPtrAdd(vr, ptr, offset, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- false
            acc.Add(loadAtomTo ctx ptr Reg.RAX)
            acc.Add(loadAtomTo ctx offset Reg.RCX)
            acc.Add(Instr(X64.addRegReg Reg.RAX Reg.RCX))
            acc.Add(storeTo ctx loc)
            advance body [ptr; offset]
        | LetHeapLoad(vr, width, ptr, offset, body) ->
            let loc = allocate ctx vr
            // W32 heap-field loads may be compressed refs; W8/W16 never are.
            ctx.RootKinds.[vr] <- (width = W32) || ctx.KnownRefVRegs.Contains vr
            // Guard invalid heap pointers to avoid hard crashes from unresolved boxed vars.
            let lblChk = freshGuardLabel "heap_ld_chk"
            let lblBad = freshGuardLabel "heap_ld_bad"
            let lblOk = freshGuardLabel "heap_ld_ok"
            let lblDone = freshGuardLabel "heap_ld_done"
            if isBoxValueAccess width offset then
                let lblAlias = freshGuardLabel "heap_ld_alias"
                let lblNormal = freshGuardLabel "heap_ld_normal"
                acc.Add(LabelBlock [
                    (lblChk, seqList [
                        loadAtomTo ctx ptr Reg.RAX
                        Instr(X64.movRegReg Reg.RDX Reg.RAX)
                        Instr(andImmBest Reg.RDX 7)
                        Br(Cond.CNotZero(Reg.RDX), lblBad, lblOk)
                    ])
                    (lblBad, seqList [
                        Instr(X64.movImm64 Reg.RAX 3UL) // undefined
                        storeTo ctx loc
                        Goto lblDone
                    ])
                    (lblOk, seqList [
                        Heap.absFromOffset Reg.RAX Reg.RAX
                        Instr(movReg32Mem Reg.RDX Reg.RAX)
                        Instr(X64.movImm64 Reg.RCX (uint64 boxAliasHeader))
                        Br(Cond.CEqual(Reg.RDX, Reg.RCX), lblAlias, lblNormal)
                    ])
                    (lblNormal, seqList [
                        Instr(X64.addImmBest Reg.RAX (int offset))
                        Instr(movReg32Mem Reg.RAX Reg.RAX)
                        storeTo ctx loc
                        Goto lblDone
                    ])
                    (lblAlias, seqList [
                        Instr(X64.addImmBest Reg.RAX boxAliasTargetOffset)
                        Instr(movReg32Mem Reg.RAX Reg.RAX)
                        Heap.absFromOffset Reg.RAX Reg.RAX
                        Instr(movReg32Mem Reg.RAX Reg.RAX)
                        storeTo ctx loc
                        Goto lblDone
                    ])
                    (lblDone, Nil)
                ])
            else
                acc.Add(LabelBlock [
                    (lblChk, seqList [
                        loadAtomTo ctx ptr Reg.RAX
                        Instr(X64.movRegReg Reg.RDX Reg.RAX)
                        Instr(andImmBest Reg.RDX 7)
                        Br(Cond.CNotZero(Reg.RDX), lblBad, lblOk)
                    ])
                    (lblBad, seqList [
                        Instr(X64.movImm64 Reg.RAX 3UL) // undefined
                        storeTo ctx loc
                        Goto lblDone
                    ])
                    (lblOk, seqList [
                        Heap.absFromOffset Reg.RAX Reg.RAX
                        if offset <> 0L then Instr(X64.addImmBest Reg.RAX (int offset)) else Nil
                        match width with
                        | W8 -> Instr(movzxRegMemByte Reg.RAX Reg.RAX)
                        | W16 -> Instr(movzxRegMemWord Reg.RAX Reg.RAX)
                        | W32 -> Instr(movReg32Mem Reg.RAX Reg.RAX)
                        | W64 -> Instr(movRegMem Reg.RAX Reg.RAX)
                        storeTo ctx loc
                        Goto lblDone
                    ])
                    (lblDone, Nil)
                ])
            advance body [ptr]
        | HeapStore(width, ptr, offset, value, body) ->
            let lblChk = freshGuardLabel "heap_st_chk"
            let lblOk = freshGuardLabel "heap_st_ok"
            let lblDone = freshGuardLabel "heap_st_done"
            if atomIsKnownFreshHeapRef ctx ptr then
                acc.Add(seqList [
                    loadAtomTo ctx ptr Reg.RAX
                    Heap.absFromOffset Reg.RAX Reg.RAX
                    if offset <> 0L then Instr(X64.addImmBest Reg.RAX (int offset)) else Nil
                    loadAtomTo ctx value Reg.RCX
                    match width with
                    | W8 -> Instr(movMemReg8 Reg.RAX Reg.RCX)
                    | W16 -> Instr(movMemReg16 Reg.RAX Reg.RCX)
                    | W32 -> Instr(movMemReg32 Reg.RAX Reg.RCX)
                    | W64 -> Instr(movMemReg Reg.RAX Reg.RCX)
                ])
            elif isBoxValueAccess width offset then
                let lblAlias = freshGuardLabel "heap_st_alias"
                let lblNormal = freshGuardLabel "heap_st_normal"
                acc.Add(LabelBlock [
                    (lblChk, seqList [
                        loadAtomTo ctx ptr Reg.RAX
                        Instr(X64.movRegReg Reg.RDX Reg.RAX)
                        Instr(andImmBest Reg.RDX 7)
                        Br(Cond.CNotZero(Reg.RDX), lblDone, lblOk)
                    ])
                    (lblOk, seqList [
                        Heap.absFromOffset Reg.RAX Reg.RAX
                        Instr(movReg32Mem Reg.RDX Reg.RAX)
                        Instr(X64.movImm64 Reg.RCX (uint64 boxAliasHeader))
                        Br(Cond.CEqual(Reg.RDX, Reg.RCX), lblAlias, lblNormal)
                    ])
                    (lblNormal, seqList [
                        Instr(X64.addImmBest Reg.RAX (int offset))
                        loadAtomTo ctx value Reg.RCX
                        Instr(movMemReg32 Reg.RAX Reg.RCX)
                        Goto lblDone
                    ])
                    (lblAlias, seqList [
                        Instr(X64.addImmBest Reg.RAX boxAliasTargetOffset)
                        Instr(movReg32Mem Reg.RAX Reg.RAX)
                        Heap.absFromOffset Reg.RAX Reg.RAX
                        loadAtomTo ctx value Reg.RCX
                        Instr(movMemReg32 Reg.RAX Reg.RCX)
                        Goto lblDone
                    ])
                    (lblDone, Nil)
                ])
            else
                acc.Add(LabelBlock [
                    (lblChk, seqList [
                        loadAtomTo ctx ptr Reg.RAX
                        Instr(X64.movRegReg Reg.RDX Reg.RAX)
                        Instr(andImmBest Reg.RDX 7)
                        Br(Cond.CNotZero(Reg.RDX), lblDone, lblOk)
                    ])
                    (lblOk, seqList [
                        Heap.absFromOffset Reg.RAX Reg.RAX
                        if offset <> 0L then Instr(X64.addImmBest Reg.RAX (int offset)) else Nil
                        loadAtomTo ctx value Reg.RCX
                        match width with
                        | W8 -> Instr(movMemReg8 Reg.RAX Reg.RCX)
                        | W16 -> Instr(movMemReg16 Reg.RAX Reg.RCX)
                        | W32 -> Instr(movMemReg32 Reg.RAX Reg.RCX)
                        | W64 -> Instr(movMemReg Reg.RAX Reg.RCX)
                        Goto lblDone
                    ])
                    (lblDone, Nil)
                ])
            advance body [ptr; value]
        | LetAllocPtr(vr, body) ->
            ctx.RootKinds.[vr] <- false
            setKnownAllocPtr ctx vr true
            setKnownFreshHeapRef ctx vr false
            // GC pre-check: if R12 >= AllocEnd, collect before allocating
            if gcTrampolineAddr <> 0L then
                gcCheckCount <- gcCheckCount + 1
                let lblGcCheck = freshGuardLabel "gc_c"
                let lblGcTrig = freshGuardLabel "gc_trig"
                let lblGcOk = freshGuardLabel "gc_ok"
                let stackMap = consumeAllocSafepointStackMap ctx "let-alloc-ptr"
                let rootFrameBytes = gcBitmapFrameBytes stackMap
                // Save live caller-saved regs plus RBX, then realign RSP before the reverse P/Invoke.
                let callerSaved = callerSavedRegsForAllocSlowPath ctx vr body
                let saves =
                    [ Instr(X64.push Reg.RBX) ] @
                    (callerSaved |> List.map (fun r -> Instr(X64.push r)))
                acc.Add(loadContextField Reg.RCX Context.AllocEnd)  // AllocEnd at ctx offset 8
                acc.Add(LabelBlock [
                    (lblGcCheck, Br(Cond.CLess(allocPtrReg, Reg.RCX), lblGcOk, lblGcTrig))
                    (lblGcTrig, seqList [
                        yield Context.syncAllocPtr  // Write R12 to ctx.AllocPtr so GC sees real frontier
                        yield! saves
                        yield storeGcSiteDiagnostic ctx "let-alloc-ptr" 0 stackMap
                        yield storeRootHomes stackMap
                        yield pushGcBitmapRootFrame stackMap
                        yield Instr(X64.movRegReg Reg.RBX Reg.RSP)
                        yield Instr(X64.movRegReg Reg.RDI framePtr)
                        yield Instr(X64.movRegReg Reg.RSI Reg.RBX)
                        yield Instr(andImmBest Reg.RSP -16)
                        yield CallAddr gcTrampolineAddr
                        yield Instr(X64.movRegReg Reg.RSP Reg.RBX)
                        yield popGcBitmapRootFrame stackMap
                        yield! (callerSaved |> List.rev |> List.map (fun r -> Instr(X64.pop r)))
                        yield Instr(X64.pop Reg.RBX)
                        yield reloadRootHomes stackMap
                        yield Context.reloadAllocPtr  // Reload R12 after GC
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
            | InReg reg -> acc.Add(Instr(X64.movRegReg reg allocPtrReg))
            | Stack offset -> acc.Add(Instr(X64.movRegReg Reg.RAX allocPtrReg)); acc.Add(storeRegToStackSlot offset Reg.RAX)
            current <- body
        | SetAllocPtr(value, body) ->
            acc.Add(loadAtomTo ctx value allocPtrReg)
            // Also write R12 to context so callers that reload from context
            // (e.g. after builtin calls) see the updated allocPtr.
            acc.Add(Context.syncAllocPtr)
            advance body [value]
        | LetFuncAddr(vr, funcName, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- false
            acc.Add(Js.Asm.StructuredAsm.LeaLabel(Reg.RAX, funcName))
            acc.Add(storeTo ctx loc)
            current <- body
        | LetJsArgCount(vr, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- false
            acc.Add(Frame.loadArgCount Reg.RAX)
            acc.Add(storeTo ctx loc)
            current <- body
        | LetJsArgsBase(vr, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- false
            // lea RAX, [RBP+32]
            acc.Add(Instr(X64.movRegReg Reg.RAX framePtr))
            acc.Add(Instr(X64.addImmBest Reg.RAX 32))
            acc.Add(storeTo ctx loc)
            current <- body
        | LetJsPropGet(vr, _, _, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- true
            acc.Add(Instr(X64.movImm64 Reg.RAX 0UL))
            acc.Add(storeTo ctx loc)
            current <- body
        | LetJsPropGetDyn(vr, _, _, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- true
            acc.Add(Instr(X64.movImm64 Reg.RAX 0UL))
            acc.Add(storeTo ctx loc)
            current <- body
        | LowIR.JsPropSet(_, _, _, body) ->
            current <- body
        | LowIR.JsPropSetDyn(_, _, _, body) ->
            current <- body
        | LetJsArrayGet(vr, arr, idx, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- true
            acc.Add(genPrimop ctx builtins (LowBuiltin "arr_get") [arr; idx])
            acc.Add(storeTo ctx loc)
            advance body [arr; idx]
        | LowIR.JsArraySet(arr, idx, value, body) ->
            acc.Add(genPrimop ctx builtins (LowBuiltin "arr_set") [arr; idx; value])
            advance body [arr; idx; value]
        | LetJsNewArray(vr, elems, body) ->
            let loc = allocate ctx vr
            if elems.Length < smallArrayLengthSentinel then
                ctx.RootKinds.[vr] <- false
                let cap = smallArrayCapacity elems.Length
                let allocationBytes = smallArrayAllocSize elems.Length
                let callerSaved = callerSavedRegsForAllocation ctx vr elems body
                acc.Add(structuredGcCheckForAllocation ctx callerSaved allocationBytes)
                acc.Add(seqList [
                    Instr(X64.movRegReg Reg.RDX allocPtrReg)
                    Instr(X64.movImm64 Reg.RAX (uint64 (smallArrayHeader elems.Length)))
                    Instr(movMemDisp32Reg32 Reg.RDX 0 Reg.RAX)
                    Instr(X64.movImm64 Reg.RAX (uint64 (smiBits cap)))
                    Instr(movMemDisp32Reg32 Reg.RDX 4 Reg.RAX)
                ])
                for i = 0 to elems.Length - 1 do
                    acc.Add(seqList [
                        loadAtomTo ctx elems.[i] Reg.RCX
                        Instr(movMemDisp32Reg32 Reg.RDX (8 + i * 4) Reg.RCX)
                    ])
                acc.Add(seqList [
                    Instr(X64.addImmBest allocPtrReg allocationBytes)
                    Context.syncAllocPtr
                    Instr(X64.movRegReg Reg.RAX Reg.RDX)
                    Instr(subRegReg Reg.RAX heapBaseReg)
                    storeTo ctx loc
                ])
                ctx.RootKinds.[vr] <- true
                setKnownAllocPtr ctx vr false
                setKnownFreshHeapRef ctx vr true
            else
                ctx.RootKinds.[vr] <- true
                setKnownAllocPtr ctx vr false
                setKnownFreshHeapRef ctx vr true
                let elementBase =
                    if elems.Length >= smallArrayLengthSentinel then
                        int Js.QuoteLang.TypedPtr.Offsets.LargeArrayData
                    else
                        int Js.QuoteLang.TypedPtr.Offsets.ArrayData
                acc.Add(genPrimop ctx builtins (LowBuiltin "arr_alloc") [smiLit elems.Length])
                acc.Add(storeTo ctx loc)
                for i = 0 to elems.Length - 1 do
                    acc.Add(seqList [
                        loadAtomTo ctx (Vreg vr) Reg.RAX
                        Heap.absFromOffset Reg.RAX Reg.RAX
                        loadAtomTo ctx elems.[i] Reg.RCX
                        Instr(movMemDisp32Reg32 Reg.RAX (elementBase + i * 4) Reg.RCX)
                    ])
            advance body elems
        | LetFSharpPackedAggregate(vr, ctorName, elems, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- false
            if isFSharpByteArrayConstructorName ctorName then
                let allocationBytes = fsharpByteArrayAllocSize elems.Length
                let callerSaved = callerSavedRegsForAllocation ctx vr elems body
                acc.Add(structuredGcCheckForAllocation ctx callerSaved allocationBytes)
                acc.Add(seqList [
                    Instr(X64.movRegReg Reg.RDX allocPtrReg)
                    storeImm32ToMemOffsetBest Reg.RDX 0 (int32 (fsharpByteArrayHeader elems.Length))
                    storeImm32ToMemOffsetBest Reg.RDX 4 0
                ])
                for i = 0 to elems.Length - 1 do
                    acc.Add(seqList [
                        loadAtomTo ctx elems.[i] Reg.RCX
                        Instr(andImmBest Reg.RCX 0xFF)
                        Instr(X64.movRegReg Reg.RAX Reg.RDX)
                        Instr(X64.addImmBest Reg.RAX (fsharpAggregateDataOffset + i))
                        Instr(movMemReg8 Reg.RAX Reg.RCX)
                    ])
                acc.Add(seqList [
                    Instr(X64.addImmBest allocPtrReg allocationBytes)
                    Context.syncAllocPtr
                    Instr(X64.movRegReg Reg.RAX Reg.RDX)
                    Instr(subRegReg Reg.RAX heapBaseReg)
                    storeTo ctx loc
                ])
            else
                let allocationBytes = fsharpAggregateAllocSize elems.Length
                let rootMask = fsharpAggregateRootMask ctorName elems.Length
                let callerSaved = callerSavedRegsForAllocation ctx vr elems body
                acc.Add(structuredGcCheckForAllocation ctx callerSaved allocationBytes)
                acc.Add(seqList [
                    Instr(X64.movRegReg Reg.RDX allocPtrReg)
                    storeImm32ToMemOffsetBest Reg.RDX 0 (int32 (fsharpAggregateHeader elems.Length))
                    storeImm32ToMemOffsetBest Reg.RDX 4 (int32 rootMask)
                ])
                for i = 0 to elems.Length - 1 do
                    acc.Add(seqList [
                        loadAtomTo ctx elems.[i] Reg.RCX
                        Instr(movMemDisp32Reg32 Reg.RDX (fsharpAggregateDataOffset + i * 4) Reg.RCX)
                    ])
                acc.Add(seqList [
                    Instr(X64.addImmBest allocPtrReg allocationBytes)
                    Context.syncAllocPtr
                    Instr(X64.movRegReg Reg.RAX Reg.RDX)
                    Instr(subRegReg Reg.RAX heapBaseReg)
                    storeTo ctx loc
                ])
            ctx.RootKinds.[vr] <- true
            setKnownAllocPtr ctx vr false
            setKnownFreshHeapRef ctx vr true
            advance body elems
        | LetJsNewObject(vr, _, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- true
            setKnownAllocPtr ctx vr false
            setKnownFreshHeapRef ctx vr false
            acc.Add(Instr(X64.movImm64 Reg.RAX 0UL))
            acc.Add(storeTo ctx loc)
            current <- body
        | Call(vr, funcName, args, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- directCallResultIsRoot ctx funcName
            let callRootFrame =
                tryBuildCallRootFrame
                    ctx
                    (directCallMaySafepoint ctx funcName)
                    ("call:" + funcName)
                    vr
                    body
                    (directCallExtraRootAtoms ctx funcName args)
            let allocatedCallerSaved = callerSavedRegsForCall ctx vr body
            let totalPushes = callRootFrameSlots callRootFrame + allocatedCallerSaved.Length + args.Length
            let alignPad = if totalPushes % 2 = 1 then 8 else 0
            callRootFrame |> Option.iter (fun map ->
                acc.Add(storeRootHomes map)
                acc.Add(pushGcBitmapRootFrame map))
            for reg in allocatedCallerSaved do acc.Add(Instr(X64.push reg))
            if alignPad > 0 then acc.Add(pushStackAlignPad)
            for arg in List.rev args do
                acc.Add(loadAtomTo ctx arg Reg.RCX)
                acc.Add(Instr(X64.push Reg.RCX))
            acc.Add(CallLabel funcName)
            let cleanup = args.Length * 8 + alignPad
            if cleanup > 0 then acc.Add(Instr(X64.addImmBest Reg.RSP cleanup))
            for reg in List.rev allocatedCallerSaved do acc.Add(Instr(X64.pop reg))
            callRootFrame |> Option.iter (fun map ->
                acc.Add(popGcBitmapRootFrame map)
                acc.Add(reloadRootHomes map))
            acc.Add(Context.reloadAllocPtr)
            acc.Add(storeTo ctx loc)
            advance body args
        | CallIndirect(vr, addr, args, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- true
            let callRootFrame = tryBuildCallRootFrame ctx true "call_indirect" vr body (addr :: args)
            let allocatedCallerSaved = callerSavedRegsForCall ctx vr body
            let targetSlotBytes = 8
            let totalPushes = callRootFrameSlots callRootFrame + allocatedCallerSaved.Length + args.Length + 1
            let alignPad = if totalPushes % 2 = 1 then 8 else 0
            callRootFrame |> Option.iter (fun map ->
                acc.Add(storeRootHomes map)
                acc.Add(pushGcBitmapRootFrame map))
            for reg in allocatedCallerSaved do acc.Add(Instr(X64.push reg))
            if alignPad > 0 then acc.Add(pushStackAlignPad)
            acc.Add(loadCallTargetTo ctx addr Reg.RAX)
            acc.Add(Instr(X64.push Reg.RAX))
            for arg in List.rev args do
                acc.Add(loadAtomTo ctx arg Reg.RCX)
                acc.Add(Instr(X64.push Reg.RCX))
            acc.Add(Instr(movRegMemDisp32 Reg.RAX Reg.RSP (args.Length * 8)))
            if indirectCallGuardStart < indirectCallGuardEnd then
                let chkHi = freshGuardLabel "join_K_calli_chk_hi"
                let okLbl = freshGuardLabel "join_K_calli_ok"
                let okCallLbl = freshGuardLabel "join_K_calli_ok_call"
                let badLbl = freshGuardLabel "join_K_calli_bad"
                let contLbl = freshGuardLabel "join_K_calli_cont"
                acc.Add(Instr(X64.movImm64 Reg.RDX (uint64 indirectCallGuardStart)))
                acc.Add(Br(Cond.CBelow(Reg.RAX, Reg.RDX), badLbl, chkHi))
                acc.Add(LabelBlock [
                    (chkHi, seqList [
                        Instr(X64.movImm64 Reg.RDX (uint64 indirectCallGuardEnd))
                        Br(Cond.CBelow(Reg.RAX, Reg.RDX), okLbl, badLbl)
                    ])
                    (badLbl, seqList [
                        if typeErrorThrowAddr <> 0L then
                            seqList [
                                Instr(X64.movImm64 Reg.RDX typeErrorDiagPropHashAddr)
                                Instr(X64.movImm64 Reg.RCX 0UL)
                                Instr(movMemReg Reg.RDX Reg.RCX)
                                Instr(X64.movImm64 Reg.RDX typeErrorDiagReasonAddr)
                                Instr(X64.movImm64 Reg.RCX 2UL)
                                Instr(movMemReg Reg.RDX Reg.RCX)
                                Instr(X64.movImm64 Reg.RDX typeErrorDiagAuxAddr)
                                Instr(movMemReg Reg.RDX Reg.RAX)
                                CallAddr typeErrorThrowAddr
                            ]
                        else Instr(X64.movImm64 Reg.RAX 3UL)
                    ])
                    (freshGuardLabel "join_K_calli_bad_fb", seqList [
                        Instr(X64.movImm64 Reg.RAX 3UL)
                        Goto contLbl
                    ])
                    // Range guard passed — target is in JIT region, skip redundant validator
                    (okLbl, Goto okCallLbl)
                    (okCallLbl, seqList [
                        Instr(callReg Reg.RAX)
                        Goto contLbl
                    ])
                    (contLbl, Nil)
                    ])
            else
                let okLbl = freshGuardLabel "join_K_calli_noguard_ok"
                let badLbl = freshGuardLabel "join_K_calli_noguard_bad"
                let contLbl = freshGuardLabel "join_K_calli_noguard_cont"
                // Inline null check instead of calling managed validator (avoids stack alignment issues)
                acc.Add(Br(Cond.CNotZero(Reg.RAX), okLbl, badLbl))
                acc.Add(LabelBlock [
                    (badLbl, seqList [
                        if typeErrorThrowAddr <> 0L then
                            seqList [
                                Instr(X64.movImm64 Reg.RDX typeErrorDiagPropHashAddr)
                                Instr(X64.movImm64 Reg.RCX 0UL)
                                Instr(movMemReg Reg.RDX Reg.RCX)
                                Instr(X64.movImm64 Reg.RDX typeErrorDiagReasonAddr)
                                Instr(X64.movImm64 Reg.RCX 2UL)
                                Instr(movMemReg Reg.RDX Reg.RCX)
                                Instr(X64.movImm64 Reg.RDX typeErrorDiagAuxAddr)
                                Instr(movMemReg Reg.RDX Reg.RAX)
                                CallAddr typeErrorThrowAddr
                            ]
                        else Instr(X64.movImm64 Reg.RAX 3UL)
                    ])
                    (freshGuardLabel "join_K_calli_noguard_bad_fb", seqList [
                        Instr(X64.movImm64 Reg.RAX 3UL)
                        Goto contLbl
                    ])
                    (okLbl, seqList [
                        Instr(callReg Reg.RAX)
                        Goto contLbl
                    ])
                    (contLbl, Nil)
                ])
            let cleanup = args.Length * 8 + targetSlotBytes + alignPad
            if cleanup > 0 then acc.Add(Instr(X64.addImmBest Reg.RSP cleanup))
            for reg in List.rev allocatedCallerSaved do acc.Add(Instr(X64.pop reg))
            callRootFrame |> Option.iter (fun map ->
                acc.Add(popGcBitmapRootFrame map)
                acc.Add(reloadRootHomes map))
            acc.Add(Context.reloadAllocPtr)
            acc.Add(storeTo ctx loc)
            advance body (addr :: args)
        | CallDirect(vr, addr, args, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- true
            let argRegs = [Reg.RCX; Reg.RDX; Reg.R8; Reg.R9]
            let stackArgs = if args.Length > 4 then args |> List.skip 4 else []
            for arg in List.rev stackArgs do
                acc.Add(loadAtomTo ctx arg Reg.RAX)
                acc.Add(Instr(X64.push Reg.RAX))
            acc.Add(Instr(X64.subImmBest Reg.RSP 32))
            for i, arg in args |> List.truncate 4 |> List.indexed do
                acc.Add(loadAtomTo ctx arg argRegs.[i])
            acc.Add(CallAddr addr)
            acc.Add(Instr(X64.addImmBest Reg.RSP 32))
            if stackArgs.Length > 0 then acc.Add(Instr(X64.addImmBest Reg.RSP (stackArgs.Length * 8)))
            acc.Add(storeTo ctx loc)
            advance body args
        | JsCall(vr, funcName, thisArg, args, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- true
            let callRootFrame =
                tryBuildCallRootFrame
                    ctx
                    (directCallMaySafepoint ctx funcName)
                    ("jscall:" + funcName)
                    vr
                    body
                    (jsCallExtraRootAtoms ctx funcName thisArg args)
            let allocatedCallerSaved = callerSavedRegsForCall ctx vr body
            let argCount = List.length args
            // Total pushes: saved regs + args + argCount + thisArg
            let totalPushes = callRootFrameSlots callRootFrame + allocatedCallerSaved.Length + argCount + 2
            let alignPad = if totalPushes % 2 = 1 then 8 else 0
            callRootFrame |> Option.iter (fun map ->
                acc.Add(storeRootHomes map)
                acc.Add(pushGcBitmapRootFrame map))
            for reg in allocatedCallerSaved do acc.Add(Instr(X64.push reg))
            if alignPad > 0 then acc.Add(pushStackAlignPad)
            for arg in List.rev args do
                acc.Add(loadCallValueTo ctx arg Reg.RAX)
                acc.Add(Instr(X64.push Reg.RAX))
            acc.Add(Instr(movImmBest Reg.RAX (int64 argCount)))
            acc.Add(Instr(X64.push Reg.RAX))
            acc.Add(loadCallValueTo ctx thisArg Reg.RAX)
            acc.Add(Instr(X64.push Reg.RAX))
            acc.Add(CallLabel funcName)
            let stackUsed = (argCount + 2) * 8 + alignPad
            if stackUsed > 0 then acc.Add(Instr(X64.addImmBest Reg.RSP stackUsed))
            for reg in List.rev allocatedCallerSaved do acc.Add(Instr(X64.pop reg))
            callRootFrame |> Option.iter (fun map ->
                acc.Add(popGcBitmapRootFrame map)
                acc.Add(reloadRootHomes map))
            acc.Add(Context.reloadAllocPtr)
            acc.Add(storeTo ctx loc)
            advance body (thisArg :: args)
        | JsCallIndirect(vr, addr, thisArg, args, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- true
            let callRootFrame = tryBuildCallRootFrame ctx true "jscall_indirect" vr body (addr :: thisArg :: args)
            let allocatedCallerSaved = callerSavedRegsForCall ctx vr body
            let argCount = List.length args
            let targetSlotBytes = 8
            let totalPushes = callRootFrameSlots callRootFrame + allocatedCallerSaved.Length + argCount + 3
            let alignPad = if totalPushes % 2 = 1 then 8 else 0
            callRootFrame |> Option.iter (fun map ->
                acc.Add(storeRootHomes map)
                acc.Add(pushGcBitmapRootFrame map))
            for reg in allocatedCallerSaved do acc.Add(Instr(X64.push reg))
            if alignPad > 0 then acc.Add(pushStackAlignPad)
            acc.Add(loadCallTargetTo ctx addr Reg.RCX)
            acc.Add(Instr(X64.push Reg.RCX))
            for arg in List.rev args do
                acc.Add(loadCallValueTo ctx arg Reg.RAX)
                acc.Add(Instr(X64.push Reg.RAX))
            acc.Add(Instr(movImmBest Reg.RAX (int64 argCount)))
            acc.Add(Instr(X64.push Reg.RAX))
            acc.Add(loadCallValueTo ctx thisArg Reg.RAX)
            acc.Add(Instr(X64.push Reg.RAX))
            acc.Add(Instr(movRegMemDisp32 Reg.RCX Reg.RSP ((argCount + 2) * 8)))
            if indirectCallGuardStart < indirectCallGuardEnd then
                let chkHi = freshGuardLabel "join_K_jscalli_chk_hi"
                let okLbl = freshGuardLabel "join_K_jscalli_ok"
                let okCallLbl = freshGuardLabel "join_K_jscalli_ok_call"
                let badLbl = freshGuardLabel "join_K_jscalli_bad"
                let contLbl = freshGuardLabel "join_K_jscalli_cont"
                acc.Add(Instr(X64.movImm64 Reg.RDX (uint64 indirectCallGuardStart)))
                acc.Add(Br(Cond.CBelow(Reg.RCX, Reg.RDX), badLbl, chkHi))
                acc.Add(LabelBlock [
                    (chkHi, seqList [
                        Instr(X64.movImm64 Reg.RDX (uint64 indirectCallGuardEnd))
                        Br(Cond.CBelow(Reg.RCX, Reg.RDX), okLbl, badLbl)
                    ])
                    (badLbl, seqList [
                        if typeErrorThrowAddr <> 0L then
                            seqList [
                                Instr(X64.movImm64 Reg.RDX typeErrorDiagPropHashAddr)
                                Instr(X64.movImm64 Reg.RAX 0UL)
                                Instr(movMemReg Reg.RDX Reg.RAX)
                                Instr(X64.movImm64 Reg.RDX typeErrorDiagReasonAddr)
                                Instr(X64.movImm64 Reg.RAX 2UL)
                                Instr(movMemReg Reg.RDX Reg.RAX)
                                Instr(X64.movImm64 Reg.RDX typeErrorDiagAuxAddr)
                                Instr(movMemReg Reg.RDX Reg.RCX)
                                CallAddr typeErrorThrowAddr
                            ]
                        else Instr(X64.movImm64 Reg.RAX 3UL)
                    ])
                    (freshGuardLabel "join_K_jscalli_bad_fb", seqList [
                        Instr(X64.movImm64 Reg.RAX 3UL)
                        Goto contLbl
                    ])
                    // Range guard passed — target is in JIT region, skip redundant validator
                    (okLbl, Goto okCallLbl)
                    (okCallLbl, seqList [
                        Instr(callReg Reg.RCX)
                        Goto contLbl
                    ])
                    (contLbl, Nil)
                    ])
            else
                let okLbl = freshGuardLabel "join_K_jscalli_noguard_ok"
                let badLbl = freshGuardLabel "join_K_jscalli_noguard_bad"
                let contLbl = freshGuardLabel "join_K_jscalli_noguard_cont"
                // Inline null check instead of calling managed validator
                acc.Add(Br(Cond.CNotZero(Reg.RCX), okLbl, badLbl))
                acc.Add(LabelBlock [
                    (badLbl, seqList [
                        if typeErrorThrowAddr <> 0L then
                            seqList [
                                Instr(X64.movImm64 Reg.RDX typeErrorDiagPropHashAddr)
                                Instr(X64.movImm64 Reg.RAX 0UL)
                                Instr(movMemReg Reg.RDX Reg.RAX)
                                Instr(X64.movImm64 Reg.RDX typeErrorDiagReasonAddr)
                                Instr(X64.movImm64 Reg.RAX 2UL)
                                Instr(movMemReg Reg.RDX Reg.RAX)
                                Instr(X64.movImm64 Reg.RDX typeErrorDiagAuxAddr)
                                Instr(movMemReg Reg.RDX Reg.RCX)
                                CallAddr typeErrorThrowAddr
                            ]
                        else Instr(X64.movImm64 Reg.RAX 3UL)
                    ])
                    (freshGuardLabel "join_K_jscalli_noguard_bad_fb", seqList [
                        Instr(X64.movImm64 Reg.RAX 3UL)
                        Goto contLbl
                    ])
                    (okLbl, seqList [
                        Instr(callReg Reg.RCX)
                        Goto contLbl
                    ])
                    (contLbl, Nil)
                ])
            let stackUsed = (argCount + 2) * 8 + targetSlotBytes + alignPad
            if stackUsed > 0 then acc.Add(Instr(X64.addImmBest Reg.RSP stackUsed))
            for reg in List.rev allocatedCallerSaved do acc.Add(Instr(X64.pop reg))
            callRootFrame |> Option.iter (fun map ->
                acc.Add(popGcBitmapRootFrame map)
                acc.Add(reloadRootHomes map))
            acc.Add(Context.reloadAllocPtr)
            acc.Add(storeTo ctx loc)
            advance body (addr :: thisArg :: args)
        | PopCatch(body) ->
            let exnChainOffset = Context.ExceptionHandlerChain
            acc.Add(seqList (
                [ Instr(movRegMem Reg.RDX Reg.RSP)             // load prev handler
                  storeContextField exnChainOffset Reg.RDX      // unlink chain
                  Instr(X64.addImmBest Reg.RSP CatchFrame.size) ] // pop catch frame
                @ unlinkCatchRootFrame                          // the try's root frame
                @ [ Instr(X64.addImmBest Reg.RSP catchSavedRegsBytes) ])) // saved regs
            current <- body
        | _ ->
            running <- false
    match terminal with
    | Some term -> term
    | None -> TerminalExpr current

/// Compile LowIR to structured assembly
let rec compile (ctx: AllocCtx) (builtins: BuiltinRegistry) (expr: Expr) : S =
    let acc = ResizeArray<S>()
    // Process the linear prefix
    let current = compileLinear ctx builtins acc expr
    let emitBranchChain firstTest firstThen firstElse =
        let cases = ResizeArray<_>()
        cases.Add((0, firstTest, firstThen))
        let mutable curElse = firstElse
        let mutable flattening = true
        while flattening do
            match tryBranchFromExpr ctx curElse with
            | Some(test, thn, els) ->
                cases.Add((cases.Count, test, thn))
                curElse <- els
            | None ->
                flattening <- false
        let blocks = ResizeArray<string * S>()
        for (i, test, thn) in cases do
            let checkLabel = sprintf "if_chk%d" i
            let thenLabel = sprintf "if_thn%d" i
            let nextLabel =
                if i < cases.Count - 1 then sprintf "if_chk%d" (i + 1)
                else "if_els"
            blocks.Add((checkLabel, genBranchTest ctx test thenLabel nextLabel))
            blocks.Add((thenLabel, withProtectedCurrentlyAllocated ctx (fun () -> compile ctx builtins thn)))
        blocks.Add(("if_els", withProtectedCurrentlyAllocated ctx (fun () -> compile ctx builtins curElse)))
        acc.Add(LabelBlock (List.ofSeq blocks))

    // Handle the terminal/branching node
    let emitExprTerminal current =
        match current with
        // === Terminal cases: accumulate final code, stop ===
        | Return(atom) ->
            if ctx.IsMainEntry then
                // Main entry point: save R12 to context, restore ALL callee-saved regs
                acc.Add(loadAtom ctx atom)
                acc.Add(Instr(X64.movRegReg Reg.RCX Reg.RAX))
                acc.Add(restoreEntryExnChain ctx)
                acc.Add(Context.syncAllocPtr)
                acc.Add(Instr(X64.movRegReg Reg.RAX Reg.RCX))
                acc.Add(Frame.restoreManagedPreserved)
                acc.Add(Frame.leave)
                acc.Add(Ret)
            else
                // Internal function: standard epilogue
                acc.Add(loadAtom ctx atom)
                acc.Add(restoreEntryExnChain ctx)
                acc.Add(Frame.leave)
                acc.Add(Ret)

        | Throw(contLabel, value) ->
            acc.Add(loadAtom ctx value)
            acc.Add(Js.Asm.StructuredAsm.Goto contLabel)

        | LowIR.Goto(name) ->
            acc.Add(Js.Asm.StructuredAsm.Goto name)

        | Label(name, body) ->
            // Compile body (recurses for tree structure, OK)
            acc.Add(LabelBlock [(name, compile ctx builtins body)])

        | MultiLabel(blocks) ->
            // Multiple named blocks (join points): first is entry, rest are jump targets
            // Pre-allocate parameter VRegs for all blocks so they're visible everywhere
            for (_, paramVregs, _) in blocks do
                for vr in paramVregs do
                    allocate ctx vr |> ignore
            // Compile all blocks sharing the same allocation context
            let compiled = blocks |> List.map (fun (name, paramVregs, body) ->
                initializeLabelParamRootKinds ctx paramVregs
                (name, withProtectedCurrentlyAllocated ctx (fun () -> compile ctx builtins body)))
            acc.Add(LabelBlock compiled)

        | Loop(_, _, _, _, _) ->
            failwith "Loop construct not yet implemented"

        // === Branching cases: flatten if-else chains iteratively ===
        | CaseJsBool(cond, thenBranch, elseBranch) ->
            // Flatten chained CaseJsBool(c1, t1, CaseJsBool(c2, t2, CaseJsBool(c3, t3, ...else)))
            let cases = ResizeArray<_>()
            let mutable idx = 0
            let mutable cur_cond = cond
            let mutable cur_then = thenBranch
            let mutable cur_else = elseBranch
            let mutable flattening = true
            while flattening do
                cases.Add((idx, cur_cond, cur_then))
                idx <- idx + 1
                match cur_else with
                | CaseJsBool(c, t, e) ->
                    cur_cond <- c
                    cur_then <- t
                    cur_else <- e
                | _ -> flattening <- false
            let blocks = ResizeArray<string * S>()
            for (i, c, t) in cases do
                let checkLabel = sprintf "if_chk%d" i
                let thenLabel = sprintf "if_thn%d" i
                let nextLabel =
                    if i < cases.Count - 1 then sprintf "if_chk%d" (i + 1)
                    else "if_els"
                blocks.Add((checkLabel, seqList [
                    loadAtom ctx c
                    Br(Cond.CEqualImm32(Reg.RAX, 4), nextLabel, thenLabel)
                ]))
                blocks.Add((thenLabel, withProtectedCurrentlyAllocated ctx (fun () -> compile ctx builtins t)))
            blocks.Add(("if_els", withProtectedCurrentlyAllocated ctx (fun () -> compile ctx builtins cur_else)))
            acc.Add(LabelBlock (List.ofSeq blocks))
        | CaseRawBool(cond, thenBranch, elseBranch) ->
            emitBranchChain (BranchRawBool cond) thenBranch elseBranch

        | PushCatchFrame(ctxAddr, handlerLabel, body, afterBody) ->
            let exnChainOffset = Context.ExceptionHandlerChain
            let saveInstrs = pushCatchSavedRegs ctx
            let restoreInstrs = allocatableRegs |> List.rev |> List.map (fun reg -> Instr(X64.pop reg))
            // Ensure normal exits from the try body always pop the catch frame before leaving scope.
            let bodyLocalLabels = collectLabelsInExpr body
            let bodyWithPop = ensurePopCatchOnNormalExit bodyLocalLabels body
            acc.Add(LabelBlock [
                ("push", seqList (
                    saveInstrs @ [
                    Instr(X64.subImmBest Reg.RSP CatchFrame.size)
                    loadContextField Reg.RDX exnChainOffset
                    Instr(movMemReg Reg.RSP Reg.RDX)
                    LeaLabel(Reg.RCX, handlerLabel)
                    CatchFrame.storeAtStackTop CatchFrame.handlerSlot Reg.RCX
                    CatchFrame.storeAtStackTop CatchFrame.savedFramePtrSlot framePtr
                    storeContextField exnChainOffset Reg.RSP
                    Js.Asm.StructuredAsm.Goto "body"
                ]))
                ("body", compile ctx builtins bodyWithPop)
                ("pop", seqList (
                    [ Instr(movRegMem Reg.RDX Reg.RSP)
                      storeContextField exnChainOffset Reg.RDX
                      Instr(X64.addImmBest Reg.RSP CatchFrame.size) ]
                    @ unlinkCatchRootFrame
                    @ [ Instr(X64.addImmBest Reg.RSP catchSavedRegsBytes)
                        Js.Asm.StructuredAsm.Goto "after" ]))
                (handlerLabel, seqList (
                    [Instr(movRegMem Reg.RDX Reg.RSP)
                     storeContextField exnChainOffset Reg.RDX
                     Instr(X64.addImmBest Reg.RSP CatchFrame.size)]
                    @ unlinkCatchRootFrame
                    @ restoreInstrs
                    @ [compile ctx builtins afterBody]
                ))
                ("after", seqList [])
            ])

        | PushCatch(handlerLabel, body) ->
            let exnChainOffset = Context.ExceptionHandlerChain
            // Save all allocatable registers before the catch frame.
            // ThrowWithUnwind only restores RSP/RBP; all other regs are trashed.
            // The handler stub pops these to restore register state from before the try
            // (as updated by any collection inside it: "try / catch and the collector").
            let saveInstrs = pushCatchSavedRegs ctx
            let restoreInstrs = allocatableRegs |> List.rev |> List.map (fun reg -> Instr(X64.pop reg))
            acc.Add(LabelBlock [
                ("pc_push", seqList (
                    saveInstrs @ [                                        // save all regs (56 bytes)
                    Instr(X64.subImmBest Reg.RSP CatchFrame.size)                       // allocate catch frame
                    loadContextField Reg.RDX exnChainOffset
                    Instr(movMemReg Reg.RSP Reg.RDX)                      // frame[0] = prev handler
                    LeaLabel(Reg.RCX, "pc_stub")
                    CatchFrame.storeAtStackTop CatchFrame.handlerSlot Reg.RCX             // frame[8] = handler stub addr
                    CatchFrame.storeAtStackTop CatchFrame.savedFramePtrSlot framePtr            // frame[16] = saved RBP
                    storeContextField exnChainOffset Reg.RSP               // link frame into chain
                    Goto "pc_body"
                ]))
                ("pc_body", compile ctx builtins body)
                ("pc_stub", seqList (
                    // Reached via ThrowWithUnwind. RSP = frame base.
                    // Chain already unlinked, RBP already restored, exn value in context.
                    [Instr(X64.addImmBest Reg.RSP CatchFrame.size)]                     // pop catch frame
                    @ unlinkCatchRootFrame                                // root-frame chain as at the try's entry
                    @ restoreInstrs                                       // restore all regs (56 bytes)
                    @ [Goto handlerLabel]                                 // jump to handler block
                ))
            ])

        | ThrowWithUnwind(ctxAddr, value) ->
            twuSiteCounter <- twuSiteCounter + 1
            let siteId = twuSiteCounter
            let exnChainOffset = Context.ExceptionHandlerChain
            let twuCountAddr = uint64 (int64 throwWithUnwindCountPtr)
            let twuValueAddr = uint64 (int64 throwWithUnwindCountPtr + 8L)
            let twuSiteIdAddr = uint64 (int64 throwWithUnwindCountPtr + 24L)
            acc.Add(LabelBlock [
                ("throw_start", seqList [
                    loadAtom ctx value
                    // Diagnostic: increment counter, store value and siteId
                    Instr(X64.push Reg.RCX)
                    Instr(X64.push Reg.RDX)
                    Instr(X64.movImm64 Reg.RCX twuCountAddr)
                    Instr([| 0xF0uy; 0x48uy; 0xFFuy; 0x01uy |])  // lock inc qword ptr [rcx]
                    Instr(X64.movImm64 Reg.RCX twuValueAddr)
                    Instr(movMemReg Reg.RCX Reg.RAX)  // store last exception value
                    Instr(X64.movImm64 Reg.RCX twuSiteIdAddr)
                    Instr(X64.movImm64 Reg.RDX (uint64 siteId))
                    Instr(movMemReg Reg.RCX Reg.RDX)  // store site ID
                    Instr(X64.pop Reg.RDX)
                    Instr(X64.pop Reg.RCX)
                    Instr(X64.push Reg.RAX)
                    loadContextField Reg.RDX exnChainOffset
                    Instr(testRegReg Reg.RDX Reg.RDX)
                    Br(Cond.CZero Reg.RDX, "throw_abort", "throw_unwind")
                ])
                ("throw_unwind", seqList [
                    CatchFrame.loadFrom Reg.R8 Reg.RDX CatchFrame.handlerSlot
                    CatchFrame.loadFrom framePtr Reg.RDX CatchFrame.savedFramePtrSlot
                    Instr(movRegMem Reg.R9 Reg.RDX)
                    storeContextField exnChainOffset Reg.R9
                    Instr(X64.pop Reg.RAX)
                    storeContextField Context.ExceptionValue Reg.RAX  // Store exception value to context.ExceptionValue
                    Instr(X64.movRegReg Reg.RSP Reg.RDX)
                    Instr(jmpReg Reg.R8)
                ])
                ("throw_abort", seqList [
                    // No catch frame in chain: abort current JS activation.
                    // Preserve exception payload and jump directly to the main-entry epilogue
                    // when one is active. Protected/runtime callback calls deliberately clear
                    // EntryRBP; in that case return through the current function frame so the
                    // caller can observe Context.ExceptionValue instead of dereferencing null.
                    Instr(X64.pop Reg.RAX)
                    storeContextField Context.ExceptionValue Reg.RAX
                    restoreEntryExnChain ctx
                    loadContextField Reg.RDI Context.EntryRBP  // EntryRBP from context
                    Context.syncAllocPtr   // sync alloc ptr before escaping
                    Br(Cond.CZero Reg.RDI, "throw_abort_no_entry", "throw_abort_entry")
                ])
                ("throw_abort_entry", seqList [
                    Frame.restoreManagedPreservedFrom Reg.RDI
                    Instr(X64.movRegReg Reg.RSP Reg.RDI)
                    Instr(X64.pop framePtr)
                    Ret
                ])
                ("throw_abort_no_entry", seqList [
                    Frame.leave
                    Ret
                ])
            ])

        | LetICGet(vr, obj, propHash, icDataAddr, body) ->
            let loc = allocate ctx vr
            // A property value is a JS value. (Every other node sets its result's kind
            // here; this one did not, so the result of a property read was in no stack
            // map at any later safepoint.)
            ctx.RootKinds.[vr] <- true
            let icRootFrame = if disableICGetForDebug then None else icGetRootFrame ctx vr obj body
            acc.Add(enterICGetRootFrame icRootFrame)
            if disableICGetForDebug then
                acc.Add(seqList [
                    Instr(X64.movImm64 Reg.RAX 3UL)
                    storeTo ctx loc
                    compile ctx builtins body
                ])
            elif not usePolymorphicIC then
                // Save ALL allocatable regs unconditionally. In loops, regs allocated
                // after the IC block (later in the loop body) are live on re-entry.
                // Only saving currently-allocated regs would miss those later allocations.
                let regsToSave = allocatableRegs
                let saveInstrs = regsToSave |> List.map (fun reg -> Instr(X64.push reg))
                let restoreInstrs = regsToSave |> List.rev |> List.map (fun reg -> Instr(X64.pop reg))

                // Monomorphic IC (but uses PolyICData format for compatibility)
                // IC data layout: [0:EntryCount][4:State][8:ShapeId(8B)][16:ByteOffset(4B)][20:ProtoValidity(4B)]
                let validityCellBaseOff = 144  // RuntimeContext.ValidityCellBase offset
                acc.Add(LabelBlock [
                    // Guard: if obj is not a heap pointer (tag != 0), return undefined
                    ("ic_start", seqList (
                        saveInstrs @ [
                        loadAtom ctx obj
                        Instr(X64.movRegReg Reg.RDX Reg.RAX)
                        Instr(andImmBest Reg.RDX 7)
                    ]))
                    ("ic_guard", Br(Cond.CNotZero(Reg.RDX), "ic_undef", "ic_fast"))
                    ("ic_undef", seqList [
                        // RDX = tag (obj & 7), RAX = original value
                        // Check null/undefined: (tag & ~1) == 2 → tag is 2 (null) or 3 (undefined)
                        Instr(X64.movRegReg Reg.RCX Reg.RDX)
                        Instr(andImmBest Reg.RCX -2)
                        Instr(X64.subImmBest Reg.RCX 2)
                    ])
                    ("ic_null_chk", Br(Cond.CZero Reg.RCX, "ic_throw_te", "ic_ret_undef"))
                    ("ic_throw_te", seqList [
                        // null or undefined → call trampoline which creates TypeError and throws.
                        // Save property hash to diagBuf, then call trampoline.
                        // CallAddr is a TERMINAL in S-tree — trampoline either unwinds or returns here.
                        Instr(X64.movImm64 Reg.RCX (uint64 propHash))
                        Instr(X64.movImm64 Reg.RDX typeErrorDiagPropHashAddr)
                        Instr(movMemReg Reg.RDX Reg.RCX)
                        Instr(X64.movImm64 Reg.RDX typeErrorDiagReasonAddr)
                        Instr(X64.movImm64 Reg.RCX 1UL)
                        Instr(movMemReg Reg.RDX Reg.RCX)
                        Instr(X64.movImm64 Reg.RDX typeErrorDiagAuxAddr)
                        Instr(movMemReg Reg.RDX Reg.RAX)
                        Instr(X64.push Reg.RAX)  // push original value as arg
                        if typeErrorThrowAddr <> 0L then CallAddr typeErrorThrowAddr
                        else Instr(X64.movImm32 Reg.RAX 3u)
                    ])
                    // Trampoline returned → abort case (no catch handler).
                    // Return undefined as the property value (graceful degradation).
                    ("ic_abort_fallback", seqList (
                        [Instr(X64.addImmBest Reg.RSP 8)   // pop arg
                         Instr(X64.movImm64 Reg.RCX 3UL)  // undefined
                        ] @ restoreInstrs @ [
                         Instr(X64.movRegReg Reg.RAX Reg.RCX)
                         storeTo ctx loc
                         Goto "ic_done"
                        ]))
                    ("ic_ret_undef", seqList [
                        // Non-null/undefined primitive (Smi, boolean, symbol)
                        // Redirect to slow path for prototype lookup
                        Instr(X64.push Reg.RAX)
                        Goto "ic_miss"
                    ])
                    ("ic_fast", seqList [
                        Instr(X64.push Reg.RAX)
                        Heap.absFromOffset Reg.RAX Reg.RAX
                        Instr(icLoadShapeRax())
                        Instr(X64.movImm64 Reg.RDX (uint64 (icDataAddr + 8L)))
                        Instr(icLoadDwordRdx())
                        Br(Cond.CNotEqual(Reg.RCX, Reg.RDX), "ic_miss", "ic_hit")
                    ])
                    ("ic_hit", seqList [
                            Instr(X64.movImm64 Reg.R8 (uint64 (icDataAddr + 16L)))
                            Instr(icLoadR11FromR8Disp8 4y)
                            Instr(icLoadDwordR8())
                            Br(Cond.CNotZero Reg.R11, "ic_check_cell", "ic_hit_own")
                        ])
                    ("ic_hit_own", seqList (
                        [
                            Instr(X64.pop Reg.RAX)
                            Heap.absFromOffset Reg.RAX Reg.RAX
                            Instr(movReg32MemSib Reg.RAX Reg.RAX Reg.R8)
                            Instr(X64.movRegReg Reg.RCX Reg.RAX)
                        ] @ restoreInstrs @ [
                            Instr(X64.movRegReg Reg.RAX Reg.RCX)
                            storeTo ctx loc
                            Goto "ic_done"
                        ]))
                    ("ic_check_cell", seqList [
                            loadContextField Reg.R9 validityCellBaseOff
                            Instr(movReg32MemSib Reg.R9 Reg.R9 Reg.R11)
                            Br(Cond.CZero Reg.R9, "ic_miss", "ic_hit_cached")
                        ])
                    ("ic_hit_cached", seqList (
                        [
                            Instr(X64.pop Reg.RAX)
                            Instr(X64.movRegReg Reg.RAX Reg.R8)
                            Instr(X64.movRegReg Reg.RCX Reg.RAX)
                        ] @ restoreInstrs @ [
                            Instr(X64.movRegReg Reg.RAX Reg.RCX)
                            storeTo ctx loc
                            Goto "ic_done"
                        ]))
                    ("ic_miss", seqList [
                            Instr(X64.pop Reg.RCX)
                            // Use MAX(R12, context[0]) — CPS builtins may advance context[0] without updating R12
                            Instr(X64.push Reg.RCX)
                            loadContextField Reg.RCX Context.AllocPtr
                            Instr(X64.cmpRegReg Reg.RCX allocPtrReg)
                            Instr(X64.jleRel32 3)
                            Instr(X64.movRegReg allocPtrReg Reg.RCX)
                            Context.syncAllocPtr
                            Instr(X64.pop Reg.RCX)
                            Instr(X64.movImm64 Reg.RAX (uint64 icDataAddr))
                            Instr(X64.push Reg.RAX)
                            Instr(X64.movImm64 Reg.RAX (uint64 propHash))
                            Instr(X64.push Reg.RAX)
                            Instr(X64.push Reg.RCX)
                            if icSlowPathAddr <> 0L then CallAddr icSlowPathAddr
                            else Instr(X64.movImm64 Reg.RAX 0UL)
                            Instr(X64.addImmBest Reg.RSP 24)
                            // Reload R12 from context[0] — the IC slow path is a CPS-compiled
                            // function that may advance context[0] via store64i (e.g. function
                            // prototype auto-creation) without updating R12.
                            Context.reloadAllocPtr
                            // Check for accessor sentinel (value == 0x7, tag 7 Reserved2)
                            Instr(X64.movRegReg Reg.RDX Reg.RAX)
                            Instr(andImmBest Reg.RDX 7)
                            Instr(X64.subImmBest Reg.RDX 7)
                        ])
                    ("ic_sentinel_chk", Br(Cond.CZero Reg.RDX, "ic_accessor", "ic_miss_normal"))
                    ("ic_accessor", seqList [
                            // Check ProxyTarget — if non-zero, this is a proxy get dispatch
                            loadContextField Reg.RDX Context.ProxyTarget   // ProxyTarget offset
                            Instr(X64.testRegReg Reg.RDX Reg.RDX)
                        ])
                    ("ic_proxy_chk", Br(Cond.CNotZero(Reg.RDX), "ic_proxy_get", "ic_accessor_normal"))
                    ("ic_proxy_get", seqList (
                        [
                            // Proxy get: call getTrap(target, propKey, receiver) via fn_apply
                            // Build args array: [target, propKey, receiver] at heap alloc ptr
                            loadContextField Reg.RAX Context.AllocPtr   // AllocPtr
                            // Array header: heapTag=4(Array), magic=0x42, length=3
                            Instr(X64.movImm64 Reg.RCX (uint64 (4L ||| (0x42L <<< 8) ||| (3L <<< 16))))
                            Instr(movMemReg32 Reg.RAX Reg.RCX)              // store header at [RAX]
                            Instr(X64.movImm64 Reg.RCX 0UL)
                            Instr(movMemDisp8Reg32 Reg.RAX 4y Reg.RCX)      // companion = null(0) at [RAX+4]
                            // Elements: target at +8, propKey at +12, receiver at +16
                            loadContextField Reg.RCX Context.ProxyTarget  // ProxyTarget
                            Instr(movMemDisp8Reg32 Reg.RAX 8y Reg.RCX)
                            loadContextField Reg.RCX Context.ProxyPropKey  // ProxyPropKey
                            Instr(movMemDisp8Reg32 Reg.RAX 12y Reg.RCX)
                            loadContextField Reg.RCX Context.ProxyReceiver  // ProxyReceiver
                            Instr(movMemDisp8Reg32 Reg.RAX 16y Reg.RCX)
                            // Convert allocPtr to heap offset for args array value
                            Heap.subBase Reg.RAX
                            Instr(X64.movRegReg Reg.RDX Reg.RAX)  // RDX = argsArray (heap offset)
                            // Bump AllocPtr past the array (24 bytes)
                            loadContextField Reg.RAX Context.AllocPtr
                            Instr(X64.addImmBest Reg.RAX 24)
                            storeContextField Context.AllocPtr Reg.RAX
                            Instr(X64.movRegReg allocPtrReg Reg.RAX)
                            // Clear ProxyTarget to prevent re-triggering
                            Instr(X64.movImm64 Reg.RCX 0UL)
                            storeContextField Context.ProxyTarget Reg.RCX
                            // Call fn_apply(fn=getTrap, thisArg=handler, argsArray)
                            loadContextField Reg.RAX Context.AccessorGetterFn   // AccessorGetterFn (getTrap fn)
                            loadContextField Reg.RCX Context.AccessorThisObj   // AccessorThisObj (handler)
                            Instr(X64.push Reg.RDX)        // push argsArray
                            Instr(X64.push Reg.RCX)        // push thisArg (handler)
                            Instr(X64.push Reg.RAX)        // push fn (getTrap)
                            if fnApplyAddr <> 0L then CallAddr fnApplyAddr
                            else Instr(X64.movImm64 Reg.RAX 3UL)
                            Instr(X64.addImmBest Reg.RSP 24)
                            Instr(X64.movRegReg Reg.RCX Reg.RAX)
                        ] @ restoreInstrs @ [
                            Context.reloadAllocPtr
                            Instr(X64.movRegReg Reg.RAX Reg.RCX)
                            storeTo ctx loc
                            Goto "ic_done"
                        ]))
                    ("ic_accessor_normal", seqList (
                        [
                            // Normal accessor: call the getter function
                            loadContextField Reg.RAX Context.AccessorGetterFn   // AccessorGetterFn offset
                            loadContextField Reg.RCX Context.AccessorThisObj   // AccessorThisObj offset
                            Instr(X64.movImm64 Reg.RDX 3UL)  // undefined (no args array)
                            Instr(X64.push Reg.RDX)        // push argsArray
                            Instr(X64.push Reg.RCX)        // push thisArg
                            Instr(X64.push Reg.RAX)        // push fn
                            if fnApplyAddr <> 0L then CallAddr fnApplyAddr
                            else Instr(X64.movImm64 Reg.RAX 3UL)  // fallback: undefined
                            Instr(X64.addImmBest Reg.RSP 24)
                            // RAX = getter return value
                            Instr(X64.movRegReg Reg.RCX Reg.RAX)
                        ] @ restoreInstrs @ [
                            Context.reloadAllocPtr
                            Instr(X64.movRegReg Reg.RAX Reg.RCX)
                            storeTo ctx loc
                            Goto "ic_done"
                        ]))
                    ("ic_miss_normal", seqList (
                        [
                            Instr(X64.movRegReg Reg.RCX Reg.RAX)
                        ] @ restoreInstrs @ [
                            // Reload R12 from context — slow path may have bumped AllocPtr
                            Context.reloadAllocPtr
                            Instr(X64.movRegReg Reg.RAX Reg.RCX)
                            storeTo ctx loc
                            Goto "ic_done"
                        ]))
                    ("ic_done", seqList [leaveICGetRootFrame icRootFrame loc; compile ctx builtins body])
                ])
            else
                // Polymorphic IC
                let picValidityCellBaseOff = 144  // RuntimeContext.ValidityCellBase offset
                // Save ALL allocatable regs unconditionally (same rationale as mono IC)
                let picRegsToSave = allocatableRegs
                let picSaveInstrs = picRegsToSave |> List.map (fun reg -> Instr(X64.push reg))
                let picRestoreInstrs = picRegsToSave |> List.rev |> List.map (fun reg -> Instr(X64.pop reg))
                acc.Add(LabelBlock [
                    // Guard: if obj is not a heap pointer (tag != 0), return undefined
                    ("pic_start", seqList (
                        picSaveInstrs @ [
                        loadAtom ctx obj
                        Instr(X64.movRegReg Reg.RDX Reg.RAX)
                        Instr(andImmBest Reg.RDX 7)
                    ]))
                    ("pic_guard", Br(Cond.CNotZero(Reg.RDX), "pic_undef", "pic_fast"))
                    ("pic_undef", seqList [
                        // RDX = tag (obj & 7), RAX = original value
                        // Check null/undefined: (tag & ~1) == 2 → tag is 2 (null) or 3 (undefined)
                        Instr(X64.movRegReg Reg.RCX Reg.RDX)
                        Instr(andImmBest Reg.RCX -2)
                        Instr(X64.subImmBest Reg.RCX 2)
                    ])
                    ("pic_null_chk", Br(Cond.CZero Reg.RCX, "pic_throw_te", "pic_ret_undef"))
                    ("pic_throw_te", seqList [
                        Instr(X64.movImm64 Reg.RCX (uint64 propHash))
                        Instr(X64.movImm64 Reg.RDX typeErrorDiagPropHashAddr)
                        Instr(movMemReg Reg.RDX Reg.RCX)
                        Instr(X64.movImm64 Reg.RDX typeErrorDiagReasonAddr)
                        Instr(X64.movImm64 Reg.RCX 1UL)
                        Instr(movMemReg Reg.RDX Reg.RCX)
                        Instr(X64.movImm64 Reg.RDX typeErrorDiagAuxAddr)
                        Instr(movMemReg Reg.RDX Reg.RAX)
                        Instr(X64.push Reg.RAX)
                        if typeErrorThrowAddr <> 0L then CallAddr typeErrorThrowAddr
                        else Instr(X64.movImm32 Reg.RAX 3u)
                    ])
                    ("pic_abort_fallback", seqList (
                        [Instr(X64.addImmBest Reg.RSP 8)
                         Instr(X64.movImm64 Reg.RCX 3UL)
                        ] @ picRestoreInstrs @ [
                         Instr(X64.movRegReg Reg.RAX Reg.RCX)
                         storeTo ctx loc
                         Goto "pic_done"
                        ]))
                    ("pic_ret_undef", seqList [
                        // Non-null/undefined primitive (Smi, boolean, symbol)
                        // Redirect to slow path for prototype lookup
                        Instr(X64.push Reg.RAX)
                        Goto "pic_miss"
                    ])
                    ("pic_fast", seqList [
                        Instr(X64.push Reg.RAX)
                        Heap.absFromOffset Reg.RAX Reg.RAX
                        Instr(icLoadShapeRax())
                        Instr(X64.movImm64 Reg.R8 (uint64 icDataAddr))
                        Instr(icLoadR9FromR8())
                        Goto "pic_chk0"
                    ])
                    ("pic_chk0", seqList [
                        Instr(icLoadEdxFromR8Disp8 8y)
                        Instr(X64.cmpRegReg Reg.RCX Reg.RDX)
                        Br(Cond.CEqual(Reg.RCX, Reg.RDX), "pic_hit0", "pic_chk1")
                    ])
                    ("pic_hit0", seqList [
                            Instr(icLoadR11FromR8Disp8 16y)
                            Instr(icLoadEdxFromR8Disp8 20y)
                            Br(Cond.CNotZero Reg.RDX, "pic_chkcell", "pic_own0")
                        ])
                    ("pic_own0", seqList (
                        [ Instr(X64.pop Reg.RAX); Heap.absFromOffset Reg.RAX Reg.RAX
                          Instr(movReg32MemSib Reg.RAX Reg.RAX Reg.R11); Instr(X64.movRegReg Reg.RCX Reg.RAX)
                        ] @ picRestoreInstrs @ [
                            Instr(X64.movRegReg Reg.RAX Reg.RCX); storeTo ctx loc
                            Goto "pic_done" ]))
                    ("pic_chk1", seqList [
                        Instr(X64.movImm64 Reg.RDX 2UL); Instr(X64.cmpRegReg Reg.R9 Reg.RDX)
                        Br(Cond.CLess(Reg.R9, Reg.RDX), "pic_miss", "pic_chk1l") ])
                    ("pic_chk1l", seqList [
                        Instr(icLoadEdxFromR8Disp8 24y); Instr(X64.cmpRegReg Reg.RCX Reg.RDX)
                        Br(Cond.CEqual(Reg.RCX, Reg.RDX), "pic_hit1", "pic_chk2") ])
                    ("pic_hit1", seqList [
                            Instr(icLoadR11FromR8Disp8 32y); Instr(icLoadEdxFromR8Disp8 36y)
                            Br(Cond.CNotZero Reg.RDX, "pic_chkcell", "pic_own1") ])
                    ("pic_own1", seqList (
                        [ Instr(X64.pop Reg.RAX); Heap.absFromOffset Reg.RAX Reg.RAX
                          Instr(movReg32MemSib Reg.RAX Reg.RAX Reg.R11); Instr(X64.movRegReg Reg.RCX Reg.RAX)
                        ] @ picRestoreInstrs @ [
                            Instr(X64.movRegReg Reg.RAX Reg.RCX); storeTo ctx loc
                            Goto "pic_done" ]))
                    ("pic_chk2", seqList [
                        Instr(X64.movImm64 Reg.RDX 3UL); Instr(X64.cmpRegReg Reg.R9 Reg.RDX)
                        Br(Cond.CLess(Reg.R9, Reg.RDX), "pic_miss", "pic_chk2l") ])
                    ("pic_chk2l", seqList [
                        Instr(icLoadEdxFromR8Disp8 40y); Instr(X64.cmpRegReg Reg.RCX Reg.RDX)
                        Br(Cond.CEqual(Reg.RCX, Reg.RDX), "pic_hit2", "pic_chk3") ])
                    ("pic_hit2", seqList [
                            Instr(icLoadR11FromR8Disp8 48y); Instr(icLoadEdxFromR8Disp8 52y)
                            Br(Cond.CNotZero Reg.RDX, "pic_chkcell", "pic_own2") ])
                    ("pic_own2", seqList (
                        [ Instr(X64.pop Reg.RAX); Heap.absFromOffset Reg.RAX Reg.RAX
                          Instr(movReg32MemSib Reg.RAX Reg.RAX Reg.R11); Instr(X64.movRegReg Reg.RCX Reg.RAX)
                        ] @ picRestoreInstrs @ [
                            Instr(X64.movRegReg Reg.RAX Reg.RCX); storeTo ctx loc
                            Goto "pic_done" ]))
                    ("pic_chk3", seqList [
                        Instr(X64.movImm64 Reg.RDX 4UL); Instr(X64.cmpRegReg Reg.R9 Reg.RDX)
                        Br(Cond.CLess(Reg.R9, Reg.RDX), "pic_miss", "pic_chk3l") ])
                    ("pic_chk3l", seqList [
                        Instr(icLoadEdxFromR8Disp8 56y); Instr(X64.cmpRegReg Reg.RCX Reg.RDX)
                        Br(Cond.CEqual(Reg.RCX, Reg.RDX), "pic_hit3", "pic_miss") ])
                    ("pic_hit3", seqList [
                            Instr(icLoadR11FromR8Disp8 64y); Instr(icLoadEdxFromR8Disp8 68y)
                            Br(Cond.CNotZero Reg.RDX, "pic_chkcell", "pic_own3") ])
                    ("pic_own3", seqList (
                        [ Instr(X64.pop Reg.RAX); Heap.absFromOffset Reg.RAX Reg.RAX
                          Instr(movReg32MemSib Reg.RAX Reg.RAX Reg.R11); Instr(X64.movRegReg Reg.RCX Reg.RAX)
                        ] @ picRestoreInstrs @ [
                            Instr(X64.movRegReg Reg.RAX Reg.RCX); storeTo ctx loc
                            Goto "pic_done" ]))
                    ("pic_chkcell", seqList [
                            loadContextField Reg.R9 picValidityCellBaseOff
                            Instr(movReg32MemSib Reg.R9 Reg.R9 Reg.RDX)
                            Br(Cond.CZero Reg.R9, "pic_miss", "pic_hitcache") ])
                    ("pic_hitcache", seqList (
                        [ Instr(X64.pop Reg.RAX); Instr(X64.movRegReg Reg.RAX Reg.R11)
                          Instr(X64.movRegReg Reg.RCX Reg.RAX)
                        ] @ picRestoreInstrs @ [
                            Instr(X64.movRegReg Reg.RAX Reg.RCX); storeTo ctx loc
                            Goto "pic_done" ]))
                    ("pic_miss", seqList (
                        [ Instr(X64.pop Reg.RCX)
                          // Use MAX(R12, context[0]) — CPS builtins may advance context[0] without updating R12
                          Instr(X64.push Reg.RCX)
                          loadContextField Reg.RCX Context.AllocPtr
                          Instr(X64.cmpRegReg Reg.RCX allocPtrReg)
                          Instr(X64.jleRel32 3)
                          Instr(X64.movRegReg allocPtrReg Reg.RCX)
                          Context.syncAllocPtr
                          Instr(X64.pop Reg.RCX)
                          Instr(X64.movImm64 Reg.RAX (uint64 icDataAddr)); Instr(X64.push Reg.RAX)
                          Instr(X64.movImm64 Reg.RAX (uint64 propHash)); Instr(X64.push Reg.RAX)
                          Instr(X64.push Reg.RCX)
                          if polyICSlowPathAddr <> 0L then CallAddr polyICSlowPathAddr
                          elif icSlowPathAddr <> 0L then CallAddr icSlowPathAddr
                          else Instr(X64.movImm64 Reg.RAX 0UL)
                          Instr(X64.addImmBest Reg.RSP 24)
                          Instr(X64.movRegReg Reg.RCX Reg.RAX)
                        ] @ picRestoreInstrs @ [
                            // Reload R12 from context — slow path may have bumped AllocPtr
                            Context.reloadAllocPtr
                            Instr(X64.movRegReg Reg.RAX Reg.RCX); storeTo ctx loc
                            Goto "pic_done" ]))
                    ("pic_done", seqList [leaveICGetRootFrame icRootFrame loc; compile ctx builtins body])
                ])

        | other ->
            failwithf "compileLinear returned unexpected node: %A" other

    match current with
    | TerminalBranch(test, thenBranch, elseBranch) ->
        emitBranchChain test thenBranch elseBranch
    | TerminalExpr expr ->
        emitExprTerminal expr

    // Return accumulated code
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

/// Compute frame size from ctx.StackOffset after compilation.
/// initialStackOffset: the StackOffset value at ctx creation (before any allocations).
/// Returns frame bytes (aligned to 16) to reserve via sub RSP.
let computeFrameSize (ctx: AllocCtx) (initialStackOffset: int) : int =
    let usedBytes = -(ctx.StackOffset) - (-initialStackOffset)
    if usedBytes <= 0 then 0
    else (usedBytes + 15) &&& ~~~15

/// Generate stack allocation with page probing for large frames.
/// For frames > 4KB, we need to touch each page sequentially so the OS can
/// grow the stack and the guard page is never skipped over.
/// For small frames, a single SUB RSP is fine.
let genStackAlloc (ownerName: string) (frameSize: int) : S =
    if frameSize <= 0 then Nil
    elif frameSize <= 4096 then
        Instr(X64.subImmBest Reg.RSP frameSize)
    else
        // For large frames, allocate in 4KB page increments and touch each page
        // so the OS has a chance to extend the stack mapping.
        let pages = frameSize / 4096
        let remainder = frameSize % 4096
        let items = ResizeArray<S>()
        for _ in 1 .. pages do
            items.Add(Instr(X64.subImmBest Reg.RSP 4096))
            // test [rsp], rsp — touch the new page (read access triggers guard)
            items.Add(Instr([| 0x48uy; 0x85uy; 0x24uy; 0x24uy |]))
        if remainder > 0 then
            items.Add(Instr(X64.subImmBest Reg.RSP remainder))
            items.Add(Instr([| 0x48uy; 0x85uy; 0x24uy; 0x24uy |]))
        if frameSize > 70000 then
            eprintfn "[genStackAlloc] func='%s' frameSize=%d pages=%d items=%d" ownerName frameSize pages items.Count
        seqList (items |> Seq.toList)

/// Frame slots are not proactively cleared. Exact GC stack maps publish only
/// live roots at safepoints, and non-root temporaries may contain arbitrary bits.
let genFrameInit (_ctx: AllocCtx) (_initialStackOffset: int) (_frameSize: int) : S =
    Nil

/// Compile a standalone function with internal calling convention
/// Used for builtins - no main wrapper, just the function itself
/// Args passed on stack at [rbp+16], [rbp+24], ...
let compileFunctionToBytes (backend: IBackend) (builtins: BuiltinRegistry) (func: FunDef) : byte[] =
    let func = { func with Body = LowIR.normalizeSemanticBuiltins func.Body }
    currentRootTraceFilter <- System.Environment.GetEnvironmentVariable("JS_GC_ROOT_TRACE_FUNC") |> Option.ofObj
    currentCompileFuncName <- func.Name
    let initialStackOffset = Frame.firstInternalSpillSlot
    let exnChainSlot = exnChainSlotFor initialStackOffset func.Body
    let labelLiveIns = computeLabelLiveIns func.Body
    let ctx = {
        FreeRegs = allocatableRegs
        FreeStackSlots = []
        VRegLoc = System.Collections.Generic.Dictionary()
        VRegBindCounts = computeVRegBindCounts func.Body
        RootKinds = System.Collections.Generic.Dictionary()
        KnownAllocPtrs = System.Collections.Generic.HashSet()
        KnownFreshHeapRefs = System.Collections.Generic.HashSet()
        GcHomes = System.Collections.Generic.Dictionary()
        ReleaseProtected = System.Collections.Generic.HashSet()
        LabelLiveIns = labelLiveIns
        FreeVRegsCache = emptyFreeVRegsCache()
        VRegRootFacts = Set.empty
        KnownRefVRegs = System.Collections.Generic.HashSet()
        LabelRefCounts = computeLabelRefCounts func.Body
        FunctionReturnRoots = Map.empty
        FunctionParamRoots = Map.empty
        FunctionMaySafepoints = Map.empty
        DirectRegCallAbiFunctions = Set.empty
        AllocSafepointRoots = computeAllocSafepointRootsWithLabelLiveIns labelLiveIns func.Body
        NextAllocSafepoint = 0
        JsCallSafepointRoots = computeCallSafepointRootsWithLabelLiveIns builtins labelLiveIns func.Body
        NextJsCallSafepoint = 0
        StackOffset = stackOffsetAfterReservedSlots initialStackOffset exnChainSlot
        InitialStackOffset = initialStackOffset
        ExnChainSlot = exnChainSlot
        IsMainEntry = false
        JsArgsAreaRoot = false
        RawIntegerVRegs = computeRawIntegerVRegs func.Params func.Body
        AllocatedCallerSaved = System.Collections.Generic.HashSet()
        GcStackMapCount = 0
        GcStackMapRootSlots = 0
        GcStackMapBitmapWords = 0
        LocalRaReleases = 0
        LocalRaRegReuses = 0
        LocalRaStackReuses = 0
    }

    initializeFunctionParamRootKinds ctx func

    // Load parameters from stack into vregs
    let loadParams =
        [0 .. func.Params - 1] |> List.map (fun i ->
            let offset = 16 + i * 8
            let loc = allocate ctx i
            match loc with
            | InReg reg ->
                Frame.loadSlot reg offset
            | Stack stackOffset ->
                seqList [
                    Frame.loadSlot Reg.RAX offset
                    storeTo ctx (Stack stackOffset)
                ]
        ) |> seqList

    let body = compile ctx builtins func.Body
    currentCompileFuncName <- ""

    // Compute exact frame size after compilation
    let frameSize = computeFrameSize ctx initialStackOffset
    let prologue = seqList [
        Frame.enter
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
    let paramLocs = [0 .. func.Params - 1] |> List.map (fun i -> allocate ctx i)
    // When ThisParam: param 0 from [RBP+16], params 1+ from [RBP+32+]
    let thisOff = if func.ThisParam then 1 else 0
    let envOff = if func.EnvParam then 1 else 0
    // "user params" here means everything loaded from [RBP+32+]: env + actual user params
    let allStackParams = func.Params - thisOff  // includes env if present
    let loadThisParam =
        if func.ThisParam then
            match paramLocs.[0] with
            | InReg reg -> Frame.loadSlot reg Frame.thisSlot
            | Stack stackOff ->
                seqList [
                    Frame.loadSlot Reg.RAX Frame.thisSlot
                    storeTo ctx (Stack stackOff)
                ]
        else Nil
    let loadStackParam i =  // i is 0-based index into [RBP+32+] (includes env at i=0 for closures)
        let offset = 32 + i * 8
        let paramIdx = i + thisOff
        match paramLocs.[paramIdx] with
        | InReg reg ->
            Frame.loadSlot reg offset
        | Stack stackOff ->
            seqList [
                Frame.loadSlot Reg.RAX offset
                storeTo ctx (Stack stackOff)
            ]
    let setStackUndefined i =
        let paramIdx = i + thisOff
        match paramLocs.[paramIdx] with
        | InReg reg -> Instr(X64.movImm64 reg 3UL)
        | Stack stackOff ->
            seqList [
                Instr(X64.movImm64 Reg.RAX 3UL)
                storeTo ctx (Stack stackOff)
            ]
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
                    Frame.loadArgCount Reg.RAX
                    // Need at least (1 + envOff) args to have the first user param
                    Instr(X64.movImm64 Reg.RCX (uint64 (1 + envOff)))
                    Br(Cond.CLess(Reg.RAX, Reg.RCX), pl "done", pl "s1")
                ])
            let loadBlocks =
                [0 .. userParamCount - 1] |> List.map (fun i ->
                    if i < userParamCount - 1 then
                        (pl (sprintf "s%d" (i + 1)), seqList [
                            loadStackParam (i + envOff)
                            Frame.loadArgCount Reg.RAX
                            Instr(X64.movImm64 Reg.RCX (uint64 (i + 2 + envOff)))
                            Br(Cond.CLess(Reg.RAX, Reg.RCX), pl "done", pl (sprintf "s%d" (i + 2)))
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
                    Frame.loadArgCount Reg.RAX
                    // argCount includes env; we need argCount >= userParamCount + envOff
                    Instr(X64.movImm64 Reg.RCX (uint64 (userParamCount + envOff)))
                    Br(Cond.CLess(Reg.RAX, Reg.RCX), pl "slow", pl "fast")
                ])
                (pl "fast", seqList [
                    yield! [0 .. userParamCount - 1] |> List.map (fun i -> loadStackParam (i + envOff))
                    Goto (pl "done")
                ])
            ] @ slowBlocks @ [(pl "done", Nil)])
        ]

let private usesDirectCallAbi (jsCallConvention: bool) (func: FunDef) =
    (not jsCallConvention) || func.DirectCallAbi

let private usesDirectRegCallAbi (directRegCallAbiFunctions: Set<string>) (func: FunDef) =
    Set.contains func.Name directRegCallAbiFunctions

let private directRegCallAbiFunctionsForProgram (prog: Program) =
    if directCallRegisterArgsEnabled() then
        prog.Functions
        |> List.choose (fun f ->
            if f.DirectCallAbi && not f.ThisParam && not f.EnvParam && f.Params <= directCallArgRegs.Length then Some f.Name
            else None)
        |> Set.ofList
    else
        Set.empty

// Test entry points for the safepoint passes (test-cps LowCodeGenSafepointPassTests).
let getRuntimeContextAddress () = runtimeContextAddress
let rematerializeAddressesForTesting (builtins: BuiltinRegistry) (prog: Program) : Program =
    rematerializeAddressesAcrossSafepoints builtins (inferFunctionMaySafepoints builtins prog) prog
let rawIntegerVRegsForTesting (paramCount: int) (expr: Expr) : Set<VReg> =
    computeRawIntegerVRegs paramCount expr |> Set.ofSeq
let knownReferenceVRegsForTesting (expr: Expr) : Set<VReg> =
    (analyseRawHeapAddresses [||] expr).KnownRefs |> Set.ofSeq
/// The parameter root mask the backend infers for `name` (a non-JS-convention unit).
let paramRootsForTesting (builtins: BuiltinRegistry) (prog: Program) (name: string) : bool array =
    let prog = LowIR.normalizeSemanticBuiltinProgram prog
    let prog = rematerializeAddressesAcrossSafepoints builtins (inferFunctionMaySafepoints builtins prog) prog
    let knownRefs = computeKnownRefVRegs prog
    let prog = prog |> LowIR.lowerProgramGotoArgsToAssignments
    let saved = externalBuiltinParamRoots |> Seq.map (fun kv -> kv.Key, kv.Value) |> Seq.toArray
    let info = inferFunctionRootInfo knownRefs prog false
    // A test program is not a runtime builtin: do not leave its masks behind.
    externalBuiltinParamRoots.Clear()
    for (k, v) in saved do externalBuiltinParamRoots.[k] <- v
    Map.tryFind name info.FunctionParamRoots |> Option.defaultValue [||]

/// Compile a program with function definitions
let compileProgramToBytes (backend: IBackend) (builtins: BuiltinRegistry) (prog: Program) (jsCallConvention: bool) : byte[] =
    let prog = LowIR.normalizeSemanticBuiltinProgram prog
    // Before join arguments become assignments: the address classification wants
    // join parameters as parameters.
    let prog = rematerializeAddressesAcrossSafepoints builtins (inferFunctionMaySafepoints builtins prog) prog
    let knownRefs = computeKnownRefVRegs prog
    let prog = prog |> LowIR.lowerProgramGotoArgsToAssignments
    let functionRootInfo = inferFunctionRootInfo knownRefs prog jsCallConvention
    let functionMaySafepoints = inferFunctionMaySafepoints builtins prog
    // In a JS-convention program (QuoteLang runtime modules, HL-compiled JS) the
    // parameters of an ordinary function are roots by convention; those of a
    // direct-call function (a lambda-lifted local function: environment first) are
    // roots only by use, so those functions are linted too.
    if rawPtrLintMode.Value <> 0 then
        for f in prog.Functions do
            if not jsCallConvention || f.DirectCallAbi then
                lintUnrootedValuesInBody builtins functionMaySafepoints f.Name f.Params
                    (Map.tryFind f.Name functionRootInfo.FunctionParamRoots |> Option.defaultValue [||])
                    (Map.tryFind f.Name functionRootInfo.FunctionVRegRoots |> Option.defaultValue Set.empty)
                    f.Body
        if not jsCallConvention then
            lintUnrootedValuesInBody builtins functionMaySafepoints "<main>" 0 [||] functionRootInfo.MainVRegRoots prog.Main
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
                | LetAllocPtr(_, b) | SetAllocPtr(_, b)
                | LetJsArgCount(_, b) | LetJsArgsBase(_, b)
                | LetJsPropGet(_, _, _, b) | LetJsPropGetDyn(_, _, _, b)
                | JsPropSet(_, _, _, b) | JsPropSetDyn(_, _, _, b)
                | LetJsArrayGet(_, _, _, b) | JsArraySet(_, _, _, b)
                | LetJsNewArray(_, _, b) | LetFSharpPackedAggregate(_, _, _, b)
                | LetJsNewObject(_, _, b)
                | LetICGet(_, _, _, _, b) | CallIndirect(_, _, _, b)
                | CallDirect(_, _, _, b) | JsCallIndirect(_, _, _, _, b)
                | PushCatch(_, b) | PopCatch(b) ->
                    cur <- b
                | LetFuncAddr(_, fn, b) ->
                    refs.Add(fn) |> ignore
                    cur <- b
                | Call(_, fn, _, b) | JsCall(_, fn, _, _, b) ->
                    refs.Add(fn) |> ignore
                    cur <- b
                | Label(_, b) ->
                    cur <- b
                | CaseJsBool(_, thn, els)
                | CaseRawBool(_, thn, els) ->
                    work.Push(els)
                    cur <- thn
                | MultiLabel blocks ->
                    for (_, _, b) in blocks do work.Push(b)
                    linear <- false
                | Loop(_, _, _, body, after) ->
                    work.Push(after)
                    cur <- body
                | PushCatchFrame(_, _, body, afterBody) ->
                    work.Push(afterBody)
                    cur <- body
                | LowIR.Return _ | LowIR.Goto _ | LowIR.GotoArgs _ | LowIR.Throw _ | LowIR.ThrowWithUnwind _ ->
                    linear <- false
        refs |> Seq.toList |> Set.ofList

    // Compile each function as a labeled block
    let swFuncs = System.Diagnostics.Stopwatch.StartNew()
    writeCpsEntryTraceMap prog.Functions
    let funcBlocks =
        let out = ResizeArray<_>()
        let totalFuncs = prog.Functions.Length
        for i = 0 to totalFuncs - 1 do
            if i > 0 && i % 100 = 0 then
                eprintfn "[codegen-funcs] %d/%d (%dms)" i totalFuncs swFuncs.ElapsedMilliseconds
            let func = prog.Functions.[i]
            let initialStackOffset = Frame.firstInternalSpillSlot
            let exnChainSlot = exnChainSlotFor initialStackOffset func.Body
            let labelLiveIns = computeLabelLiveIns func.Body
            let ctx = {
                FreeRegs = allocatableRegs
                FreeStackSlots = []
                VRegLoc = System.Collections.Generic.Dictionary()
                VRegBindCounts = computeVRegBindCounts func.Body
                RootKinds = System.Collections.Generic.Dictionary()
                KnownAllocPtrs = System.Collections.Generic.HashSet()
                KnownFreshHeapRefs = System.Collections.Generic.HashSet()
                GcHomes = System.Collections.Generic.Dictionary()
                ReleaseProtected = System.Collections.Generic.HashSet()
                LabelLiveIns = labelLiveIns
                FreeVRegsCache = emptyFreeVRegsCache()
                VRegRootFacts =
                    Map.tryFind func.Name functionRootInfo.FunctionVRegRoots
                    |> Option.defaultValue Set.empty
                KnownRefVRegs = knownRefsOf knownRefs func.Name
                LabelRefCounts = computeLabelRefCounts func.Body
                FunctionReturnRoots = functionRootInfo.FunctionReturnRoots
                FunctionParamRoots = functionRootInfo.FunctionParamRoots
                FunctionMaySafepoints = functionMaySafepoints
                DirectRegCallAbiFunctions = Set.empty
                AllocSafepointRoots = computeAllocSafepointRootsWithLabelLiveIns labelLiveIns func.Body
                NextAllocSafepoint = 0
                JsCallSafepointRoots = computeCallSafepointRootsWithLabelLiveIns builtins labelLiveIns func.Body
                NextJsCallSafepoint = 0
                StackOffset = stackOffsetAfterReservedSlots initialStackOffset exnChainSlot
                InitialStackOffset = initialStackOffset
                ExnChainSlot = exnChainSlot
                IsMainEntry = false
                JsArgsAreaRoot = argsAreaRootFrameEnabled.Value && not (usesDirectCallAbi jsCallConvention func) && exprReadsJsArgsArea func.Body
                RawIntegerVRegs = computeRawIntegerVRegs func.Params func.Body
                AllocatedCallerSaved = System.Collections.Generic.HashSet()
                GcStackMapCount = 0
                GcStackMapRootSlots = 0
                GcStackMapBitmapWords = 0
                LocalRaReleases = 0
                LocalRaRegReuses = 0
                LocalRaStackReuses = 0
            }

            // Load parameters into vregs
            initializeFunctionParamRootKinds ctx func
            let loadParams =
                if usesDirectCallAbi jsCallConvention func then
                    // Old Call convention: params at [RBP+16+i*8]
                    [0 .. func.Params - 1] |> List.map (fun i ->
                        let offset = 16 + i * 8
                        let loc = allocate ctx i
                        match loc with
                        | InReg reg ->
                            Frame.loadSlot reg offset
                        | Stack stackOffset ->
                            seqList [
                                Frame.loadSlot Reg.RAX offset
                                storeTo ctx (Stack stackOffset)
                            ]
                    ) |> seqList
                else
                    // JsCall convention: [RBP+16]=thisArg, [RBP+24]=argCount, [RBP+32+i*8]=args
                    genJsCallParamLoad ctx func

            // Function body
            let body =
                try
                    compile ctx builtins func.Body
                with ex ->
                    failwithf "Error compiling function '%s' with %d params: %s" func.Name func.Params ex.Message
            // Compute exact frame size after compilation
            let frameSize = computeFrameSize ctx initialStackOffset
            let prologue = seqList [
                Frame.enter
                genStackAlloc func.Name frameSize
                genCpsEntryTrace i
                genFrameInit ctx initialStackOffset frameSize
                saveEntryExnChain ctx
            ]
            out.Add((func.Name, seqList [prologue; loadParams; body]))
        out |> Seq.toList

    // Compile main (with context setup)
    let mainInitialStackOffset2 = -40  // 4 callee-saved pushes: R12[-8], R13[-16], R14[-24], R15[-32]
    let mainExnChainSlot2 = exnChainSlotFor mainInitialStackOffset2 prog.Main
    let mainLabelLiveIns2 = computeLabelLiveIns prog.Main
    let mainCtx = {
        FreeRegs = allocatableRegs
        FreeStackSlots = []
        VRegLoc = System.Collections.Generic.Dictionary()
        VRegBindCounts = computeVRegBindCounts prog.Main
        RootKinds = System.Collections.Generic.Dictionary()
        KnownAllocPtrs = System.Collections.Generic.HashSet()
        KnownFreshHeapRefs = System.Collections.Generic.HashSet()
        GcHomes = System.Collections.Generic.Dictionary()
        ReleaseProtected = System.Collections.Generic.HashSet()
        LabelLiveIns = mainLabelLiveIns2
        FreeVRegsCache = emptyFreeVRegsCache()
        VRegRootFacts = functionRootInfo.MainVRegRoots
        KnownRefVRegs = knownRefsOf knownRefs "<main>"
        LabelRefCounts = computeLabelRefCounts prog.Main
        FunctionReturnRoots = functionRootInfo.FunctionReturnRoots
        FunctionParamRoots = functionRootInfo.FunctionParamRoots
        FunctionMaySafepoints = functionMaySafepoints
        DirectRegCallAbiFunctions = Set.empty
        AllocSafepointRoots = computeAllocSafepointRootsWithLabelLiveIns mainLabelLiveIns2 prog.Main
        NextAllocSafepoint = 0
        JsCallSafepointRoots = computeCallSafepointRootsWithLabelLiveIns builtins mainLabelLiveIns2 prog.Main
        NextJsCallSafepoint = 0
        StackOffset = stackOffsetAfterReservedSlots mainInitialStackOffset2 mainExnChainSlot2
        InitialStackOffset = mainInitialStackOffset2
        ExnChainSlot = mainExnChainSlot2
        IsMainEntry = true
        JsArgsAreaRoot = false
        RawIntegerVRegs = computeRawIntegerVRegs 0 prog.Main
        AllocatedCallerSaved = System.Collections.Generic.HashSet()
        GcStackMapCount = 0
        GcStackMapRootSlots = 0
        GcStackMapBitmapWords = 0
        LocalRaReleases = 0
        LocalRaRegReuses = 0
        LocalRaStackReuses = 0
    }
    let argReg = entryContextReg
    currentRootTraceFilter <- System.Environment.GetEnvironmentVariable("JS_GC_ROOT_TRACE_FUNC") |> Option.ofObj
    currentCompileFuncName <- "<main>"
    let mainBody = compile mainCtx builtins prog.Main
    currentCompileFuncName <- ""
    let mainFrameSize2 = computeFrameSize mainCtx mainInitialStackOffset2
    let mainPrologue = seqList [
        Frame.enter
        Frame.saveManagedPreserved
        genStackAlloc "<main>" mainFrameSize2
        Context.loadPinnedRegsFrom argReg
        conditionalSetEntryRBP
        genCpsEntryTrace -1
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
                    | LetAllocPtr(_, b) | SetAllocPtr(_, b)
                    | LetJsArgCount(_, b) | LetJsArgsBase(_, b)
                    | LetJsPropGet(_, _, _, b) | LetJsPropGetDyn(_, _, _, b)
                    | JsPropSet(_, _, _, b) | JsPropSetDyn(_, _, _, b)
                    | LetJsArrayGet(_, _, _, b) | JsArraySet(_, _, _, b)
                    | LetJsNewArray(_, _, b) | LetFSharpPackedAggregate(_, _, _, b)
                    | LetJsNewObject(_, _, b)
                    | LetICGet(_, _, _, _, b) | CallIndirect(_, _, _, b)
                    | CallDirect(_, _, _, b) | JsCallIndirect(_, _, _, _, b)
                    | PushCatch(_, b) | PopCatch(b) | Label(_, b) ->
                        work.Push(b)
                    | LetFuncAddr(_, fn, b) ->
                        if fn = target then sources.Add(sprintf "%s:LetFuncAddr" owner)
                        work.Push(b)
                    | Call(_, fn, _, b) ->
                        if fn = target then sources.Add(sprintf "%s:Call" owner)
                        work.Push(b)
                    | JsCall(_, fn, _, _, b) ->
                        if fn = target then sources.Add(sprintf "%s:JsCall" owner)
                        work.Push(b)
                    | CaseJsBool(_, thn, els)
                    | CaseRawBool(_, thn, els) ->
                        work.Push(thn); work.Push(els)
                    | MultiLabel blocks ->
                        for (_, _, b) in blocks do work.Push(b)
                    | Loop(_, _, _, body, after) ->
                        work.Push(body); work.Push(after)
                    | PushCatchFrame(_, _, body, afterBody) ->
                        work.Push(body); work.Push(afterBody)
                    | LowIR.Return _ | LowIR.Goto _ | LowIR.GotoArgs _ | LowIR.Throw _ | LowIR.ThrowWithUnwind _ -> ()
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
    Labels: System.Collections.Generic.Dictionary<string, int>  // name → block index
    RootLabels: System.Collections.Generic.HashSet<string>
    mutable GcTrampolineHelper: int option
}

let private jitNewBlock (cfg: JitCfg) : int =
    let idx = cfg.Blocks.Count
    cfg.Blocks.Add({ Insns = ResizeArray(); BlockRefs = ResizeArray(); Term = None })
    idx

let private jitScopedLabelKey (name: string) =
    if System.String.IsNullOrEmpty(currentCompileFuncName) then name
    else currentCompileFuncName + "::" + name

let private jitEmit (cfg: JitCfg) (block: int) (instr: CInstr) =
    let b = cfg.Blocks.[block]
    match instr with
    | CCallLabel target
    | CLeaLabel(_, target) ->
        b.BlockRefs.Add(target)
    | _ -> ()
    b.Insns.Add(instr)

let private jitTerm (cfg: JitCfg) (block: int) (term: CTerm) =
    let b = cfg.Blocks.[block]
    if b.Term.IsNone then b.Term <- Some term
    // If already terminated, silently skip (dead code after Goto/Ret)

let private jitEmitIndirectCallBadTarget (cfg: JitCfg) (badLbl: int) (targetReg: Reg) (zeroReg: Reg) (contLbl: int) =
    if typeErrorThrowAddr <> 0L then
        jitEmit cfg badLbl (CRaw (X64.movImm64 Reg.RDX typeErrorDiagPropHashAddr))
        jitEmit cfg badLbl (CRaw (X64.movImm64 zeroReg 0UL))
        jitEmit cfg badLbl (CRaw (movMemReg Reg.RDX zeroReg))
        jitEmit cfg badLbl (CRaw (X64.movImm64 Reg.RDX typeErrorDiagReasonAddr))
        jitEmit cfg badLbl (CRaw (X64.movImm64 zeroReg 2UL))
        jitEmit cfg badLbl (CRaw (movMemReg Reg.RDX zeroReg))
        jitEmit cfg badLbl (CRaw (X64.movImm64 Reg.RDX typeErrorDiagAuxAddr))
        jitEmit cfg badLbl (CRaw (movMemReg Reg.RDX targetReg))
        jitEmit cfg badLbl (CCallAddr typeErrorThrowAddr)
    else
        jitEmit cfg badLbl (CRaw (X64.movImm64 Reg.RAX 3UL))
    jitEmit cfg badLbl (CRaw (X64.movImm64 Reg.RAX 3UL))
    jitTerm cfg badLbl (CJmp contLbl)

let private jitEmitExecIntervalGuard (cfg: JitCfg) (entryBlock: int) (targetReg: Reg) (okLbl: int) (badLbl: int) =
    let loopLbl = jitNewBlock cfg
    let checkEndLbl = jitNewBlock cfg
    let nextLbl = jitNewBlock cfg
    let countPtr = uint64 (int64 Js.Asm.Jit.JitCompiler.ExecIntervalCountAddress)
    let tablePtr = uint64 (int64 Js.Asm.Jit.JitCompiler.ExecIntervalTableAddress)
    jitEmit cfg entryBlock (CRaw (X64.movImm64 Reg.RDX countPtr))
    jitEmit cfg entryBlock (CRaw (movRegMem Reg.R11 Reg.RDX))
    jitEmit cfg entryBlock (CRaw (X64.movImm64 Reg.RDX tablePtr))
    jitTerm cfg entryBlock (CJmp loopLbl)
    jitEmit cfg loopLbl (CRaw (X64.testRegReg Reg.R11 Reg.R11))
    jitTerm cfg loopLbl (CJcc(Cond.CNotZero Reg.R11, checkEndLbl, badLbl))
    jitEmit cfg checkEndLbl (CRaw (ExecInterval.loadStartBytes Reg.R10 Reg.RDX))
    let upperLbl = jitNewBlock cfg
    jitTerm cfg checkEndLbl (CJcc(Cond.CBelow(targetReg, Reg.R10), nextLbl, upperLbl))
    jitEmit cfg upperLbl (CRaw (ExecInterval.loadEndBytes Reg.R10 Reg.RDX))
    jitTerm cfg upperLbl (CJcc(Cond.CBelow(targetReg, Reg.R10), okLbl, nextLbl))
    jitEmit cfg nextLbl (CRaw (ExecInterval.advanceBytes Reg.RDX))
    jitEmit cfg nextLbl (CRaw (X64.subImmBest Reg.R11 1))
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

let private jitEnsureGcTrampolineHelper (cfg: JitCfg) : int =
    match cfg.GcTrampolineHelper with
    | Some idx -> idx
    | None ->
        let idx = jitNewBlock cfg
        cfg.GcTrampolineHelper <- Some idx
        cfg.Labels.[jitGcTrampolineHelperLabel] <- idx
        // The call into this helper pushes a return address above the bitmap
        // frame. Preserve RBX inside the shared helper instead of at every
        // allocation slow path; after the push, the bitmap frame is at RSP+16.
        jitEmit cfg idx (CRaw (X64.push Reg.RBX))
        jitEmit cfg idx (CRaw (X64.movRegReg Reg.RBX Reg.RSP))
        jitEmit cfg idx (CRaw (X64.movRegReg Reg.RSI Reg.RSP))
        jitEmit cfg idx (CRaw (X64.addImmBest Reg.RSI 16))
        jitEmit cfg idx (CRaw (loadContextFieldBytes Reg.RDI Context.EntryRBP))
        jitEmit cfg idx (CRaw (andImmBest Reg.RSP -16))
        jitEmit cfg idx (CCallAddr gcTrampolineAddr)
        jitEmit cfg idx (CRaw (X64.movRegReg Reg.RSP Reg.RBX))
        jitEmit cfg idx (CRaw (X64.pop Reg.RBX))
        jitTerm cfg idx CRet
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

let rec private jitFlattenS (cfg: JitCfg) (block: int) (s: S) : int =
    let mutable cur = block
    let mutable stmt = s
    let mutable running = true
    while running do
        diagFlattenSCalls <- diagFlattenSCalls + 1
        match stmt with
        | Nil ->
            running <- false
        | Instr bytes ->
            jitEmit cfg cur (CRaw bytes)
            running <- false
        | CallAddr addr ->
            jitEmit cfg cur (CCallAddr addr)
            running <- false
        | MovAddrSlot(reg, addr) ->
            jitEmit cfg cur (CMovAddrSlot(reg, addr))
            running <- false
        | CallLabel label ->
            jitEmit cfg cur (CCallLabel (jitLabel cfg label))
            running <- false
        | LeaLabel(reg, label) ->
            jitEmit cfg cur (CLeaLabel(reg, jitLabel cfg label))
            running <- false
        | Seq(a, b) ->
            cur <- jitFlattenS cfg cur a
            stmt <- b
        | other ->
            diagFlattenSFallback <- diagFlattenSFallback + 1
            cur <- jitLowerS cfg cur other
            running <- false
    cur

/// Lower any S tree into CBlocks (handles LabelBlock/Br/Goto/Ret).
/// Returns continuation block index.
and private jitLowerS (cfg: JitCfg) (block: int) (s: S) : int =
    let scopes = ResizeArray<System.Collections.Generic.Dictionary<string, int>>()
    jitLowerSScoped cfg scopes block s

and private jitLowerSScoped (cfg: JitCfg) (scopes: ResizeArray<System.Collections.Generic.Dictionary<string, int>>) (block: int) (s: S) : int =
    let mutable cur = block
    let mutable stmt = s
    let mutable running = true
    while running do
        match stmt with
        | Nil -> running <- false
        | Instr bytes -> jitEmit cfg cur (CRaw bytes); running <- false
        | Seq(a, b) ->
            cur <- jitLowerSScoped cfg scopes cur a
            stmt <- b  // tail iterate
        | CallAddr addr -> jitEmit cfg cur (CCallAddr addr); running <- false
        | MovAddrSlot(reg, addr) -> jitEmit cfg cur (CMovAddrSlot(reg, addr)); running <- false
        | CallLabel label ->
            let idx = jitResolveLabelScoped cfg scopes label
            jitEmit cfg cur (CCallLabel idx); running <- false
        | LeaLabel(reg, label) ->
            let idx = jitResolveLabelScoped cfg scopes label
            jitEmit cfg cur (CLeaLabel(reg, idx)); running <- false
        | Ret ->
            jitTerm cfg cur CRet
            cur <- jitNewBlock cfg; running <- false
        | Goto label ->
            let tgt = jitResolveLabelScoped cfg scopes label
            jitTerm cfg cur (CJmp tgt)
            cur <- jitNewBlock cfg; running <- false
        | Br(cond, tLabel, fLabel) ->
            let t = jitResolveLabelScoped cfg scopes tLabel
            let f = jitResolveLabelScoped cfg scopes fLabel
            jitTerm cfg cur (CJcc(cond, t, f))
            cur <- jitNewBlock cfg; running <- false
        | LabelBlock items ->
            cur <- jitLowerLabelBlockScoped cfg scopes items cur
            running <- false
    cur

and private jitLowerLabelBlockScoped (cfg: JitCfg) (scopes: ResizeArray<System.Collections.Generic.Dictionary<string, int>>) (items: (string * S) list) (cur: int) : int =
    if items.IsEmpty then cur
    else
        // Create scoped labels — each LabelBlock gets its own scope
        // Also add to global cfg.Labels (like lowerToCfg's TopLevelLabels) for cross-scope access
        let scope = System.Collections.Generic.Dictionary<string, int>()
        for (label, _) in items do
            let blockIdx = jitNewBlock cfg
            scope.[label] <- blockIdx
            cfg.Labels.[jitScopedLabelKey label] <- blockIdx
        scopes.Add(scope)
        // If current block not terminated, jump to first label
        if cfg.Blocks.[cur].Term.IsNone then
            let firstBlock = scope.[fst items.[0]]
            jitTerm cfg cur (CJmp firstBlock)
        let mutable continuation = jitNewBlock cfg
        // Lower each label body
        for i = 0 to items.Length - 1 do
            let (label, body) = items.[i]
            let blockIdx = scope.[label]
            let mutable bodyCur = jitLowerSScoped cfg scopes blockIdx body
            let isLast = i = items.Length - 1
            if cfg.Blocks.[bodyCur].Term.IsNone then
                if not isLast then
                    let nextLabel = fst items.[i + 1]
                    jitTerm cfg bodyCur (CJmp scope.[nextLabel])
                else
                    continuation <- bodyCur
            elif isLast then
                continuation <- jitNewBlock cfg
        // Pop scope
        scopes.RemoveAt(scopes.Count - 1)
        continuation

let private jitEmitCallArgMove (ctx: AllocCtx) (cfg: JitCfg) (block: int) (source: CallArgSource) (dest: Reg) : int =
    match source with
    | CallArgReg reg ->
        if reg <> dest then
            jitEmit cfg block (CRaw (X64.movRegReg dest reg))
        block
    | CallArgScratch ->
        if dest <> Reg.RAX then
            jitEmit cfg block (CRaw (X64.movRegReg dest Reg.RAX))
        block
    | CallArgAtom atom ->
        jitFlattenS cfg block (loadAtomTo ctx atom dest)

let private jitLoadDirectCallRegisterArgs (ctx: AllocCtx) (cfg: JitCfg) (block: int) (args: Atom list) : int =
    let pending = ResizeArray<CallArgMove>()
    args
    |> List.iteri (fun i arg ->
        let dest = directCallArgRegs.[i]
        match callArgSource ctx arg with
        | CallArgReg reg when reg = dest -> ()
        | source -> pending.Add({ Dest = dest; Source = source }))
    let mutable cur = block
    while pending.Count > 0 do
        let sourceRegs =
            pending
            |> Seq.choose (fun move -> callArgSourceReg move.Source)
            |> Set.ofSeq
        let readyIndex =
            pending
            |> Seq.mapi (fun i move -> i, move)
            |> Seq.tryFind (fun (_, move) -> not (Set.contains move.Dest sourceRegs))
            |> Option.map fst
        match readyIndex with
        | Some i ->
            let move = pending.[i]
            cur <- jitEmitCallArgMove ctx cfg cur move.Source move.Dest
            pending.RemoveAt i
        | None ->
            let cycleSource =
                pending
                |> Seq.tryPick (fun move ->
                    match move.Source with
                    | CallArgReg reg -> Some reg
                    | _ -> None)
            match cycleSource with
            | Some reg ->
                jitEmit cfg cur (CRaw (X64.movRegReg Reg.RAX reg))
                for move in pending do
                    match move.Source with
                    | CallArgReg r when r = reg -> move.Source <- CallArgScratch
                    | _ -> ()
            | None ->
                let move = pending.[0]
                cur <- jitEmitCallArgMove ctx cfg cur move.Source move.Dest
                pending.RemoveAt 0
    cur

let private jitGcCheckForAllocation (ctx: AllocCtx) (cfg: JitCfg) (block: int) (callerSavedRegs: Reg list) (allocationBytes: int) : int =
    if gcTrampolineAddr = 0L then
        block
    else
        gcCheckCount <- gcCheckCount + 1
        let lblGcTrig = jitNewBlock cfg
        let lblGcOk = jitNewBlock cfg
        let stackMap = consumeAllocSafepointStackMap ctx "jit-inline-alloc"
        let mutable cur = block
        cur <- jitFlattenS cfg cur (Instr(X64.movRegReg Reg.RCX allocPtrReg))
        cur <- jitFlattenS cfg cur (Instr(X64.addImmBest Reg.RCX allocationBytes))
        cur <- jitFlattenS cfg cur (loadContextField Reg.RDX Context.AllocEnd)
        jitTerm cfg cur (CJcc(Cond.CLess(Reg.RCX, Reg.RDX), lblGcOk, lblGcTrig))

        jitFlattenS cfg lblGcTrig (Context.syncAllocPtr) |> ignore
        for r in callerSavedRegs do
            jitEmit cfg lblGcTrig (CRaw (X64.push r))
        jitFlattenS cfg lblGcTrig (storeGcSiteDiagnostic ctx "jit-inline-alloc" allocationBytes stackMap) |> ignore
        jitFlattenS cfg lblGcTrig (storeRootHomes stackMap) |> ignore
        jitFlattenS cfg lblGcTrig (pushGcBitmapRootFrame stackMap) |> ignore
        jitEmit cfg lblGcTrig (CCallLabel (jitEnsureGcTrampolineHelper cfg))
        jitFlattenS cfg lblGcTrig (popGcBitmapRootFrame stackMap) |> ignore
        for r in List.rev callerSavedRegs do
            jitEmit cfg lblGcTrig (CRaw (X64.pop r))
        jitFlattenS cfg lblGcTrig (reloadRootHomes stackMap) |> ignore
        jitFlattenS cfg lblGcTrig (Context.reloadAllocPtr) |> ignore
        jitTerm cfg lblGcTrig (CJmp lblGcOk)
        lblGcOk

let private jitEmitBranchTest (ctx: AllocCtx) (cfg: JitCfg) (block: int) test thenBlock elseBlock =
    match test with
    | BranchJsBool cond ->
        match cond with
        | Lit n when n = Tag.False ->
            jitTerm cfg block (CJmp elseBlock)
        | Lit n when n = Tag.True ->
            jitTerm cfg block (CJmp thenBlock)
        | _ ->
            let mutable cur = block
            cur <- jitFlattenS cfg cur (loadAtom ctx cond)
            jitTerm cfg cur (CJcc(Cond.CEqualImm32(Reg.RAX, 4), elseBlock, thenBlock))
    | BranchRawBool cond ->
        match cond with
        | Lit 0L ->
            jitTerm cfg block (CJmp elseBlock)
        | Lit 1L ->
            jitTerm cfg block (CJmp thenBlock)
        | _ ->
            let mutable cur = block
            cur <- jitFlattenS cfg cur (loadAtom ctx cond)
            jitTerm cfg cur (CJcc(Cond.CZero Reg.RAX, elseBlock, thenBlock))
    | BranchRaxJsBool ->
        jitTerm cfg block (CJcc(Cond.CEqualImm32(Reg.RAX, 4), elseBlock, thenBlock))
    | BranchRaxScalarBool ->
        jitTerm cfg block (CJcc(Cond.CZero Reg.RAX, elseBlock, thenBlock))
    | BranchIntCmp(width, unsignedCmp, cmpOp, left, right) ->
        match tryCmpBranchImmediate width unsignedCmp cmpOp left right thenBlock elseBlock with
        | Some(load, cond, trueBlock, falseBlock) ->
            let mutable cur = block
            cur <- jitFlattenS cfg cur (loadAtomTo ctx load Reg.RAX)
            jitTerm cfg cur (CJcc(cond, trueBlock, falseBlock))
        | None ->
            let mutable cur = block
            cur <- jitFlattenS cfg cur (loadAtomTo ctx left Reg.RAX)
            cur <- jitFlattenS cfg cur (loadAtomTo ctx right Reg.RCX)
            let cond, trueBlock, falseBlock = cmpBranchCondition width unsignedCmp cmpOp thenBlock elseBlock
            jitTerm cfg cur (CJcc(cond, trueBlock, falseBlock))
    | BranchAsciiPredicate(name, value) ->
        let mutable cur = block
        match tryAsciiPredicateSpec name with
        | None ->
            cur <- jitFlattenS cfg cur (loadAtom ctx value)
            jitTerm cfg cur (CJcc(Cond.CZero Reg.RAX, elseBlock, thenBlock))
        | Some(matchMeansTrue, parts) ->
            let successBlock = if matchMeansTrue then thenBlock else elseBlock
            let failureBlock = if matchMeansTrue then elseBlock else thenBlock
            cur <- jitFlattenS cfg cur (loadAtomTo ctx value Reg.RAX)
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
                        jitTerm cfg cur (CJcc(Cond.CEqualImm32(Reg.RAX, int32 code), successBlock, nextBlock))
                    | AsciiRange(lo, hi) ->
                        jitEmit cfg cur (CRaw (X64.movRegReg Reg.RDX Reg.RAX))
                        jitEmit cfg cur (CRaw (X64.subImmBest Reg.RDX lo))
                        jitTerm cfg cur (CJcc(Cond.CAboveImm32(Reg.RDX, int32 (hi - lo)), nextBlock, successBlock))
                    cur <- nextBlock
    | BranchFSharpStringLitPredicate(name, value, length, chars) ->
        match tryStringLitPredicateFlavor name with
        | None ->
            let mutable cur = block
            cur <- jitFlattenS cfg cur (loadAtom ctx value)
            jitTerm cfg cur (CJcc(Cond.CZero Reg.RAX, elseBlock, thenBlock))
        | Some flavor ->
            let nonZero = jitNewBlock cfg
            let deref = jitNewBlock cfg
            let lengthCheck = jitNewBlock cfg
            let compare = jitNewBlock cfg
            let fail = jitNewBlock cfg

            let mutable cur = block
            cur <- jitFlattenS cfg cur (loadAtomTo ctx value Reg.RAX)
            jitTerm cfg cur (CJcc(Cond.CZero Reg.RAX, fail, nonZero))

            jitEmit cfg nonZero (CRaw (X64.movRegReg Reg.RDX Reg.RAX))
            jitEmit cfg nonZero (CRaw (andImmBest Reg.RDX 7))
            jitTerm cfg nonZero (CJcc(Cond.CNotZero Reg.RDX, fail, deref))

            jitEmit cfg deref (CRaw (leaRegSib Reg.RAX heapBaseReg Reg.RAX 1))
            jitTerm cfg deref (CJmp lengthCheck)

            jitEmit cfg lengthCheck (CRaw (movReg32Mem Reg.RDX Reg.RAX))
            jitEmit cfg lengthCheck (CRaw (shrRegImm8 Reg.RDX 8uy))
            jitEmit cfg lengthCheck (CRaw (movImmBest Reg.RCX length))
            jitTerm cfg lengthCheck (CJcc(Cond.CBelow(Reg.RDX, Reg.RCX), fail, compare))

            jitEmit cfg compare (CRaw (X64.xorRegReg Reg.RCX Reg.RCX))
            for i, ch in chars |> List.indexed do
                if flavor.IsEndsWith then
                    let suffixDistance = int (length - int64 i)
                    jitEmit cfg compare (CRaw (movReg32Mem Reg.RDX Reg.RAX))
                    jitEmit cfg compare (CRaw (shrRegImm8 Reg.RDX 8uy))
                    jitEmit cfg compare (CRaw (X64.subImmBest Reg.RDX suffixDistance))
                    jitEmit cfg compare (CRaw (leaRegSib Reg.RDX Reg.RAX Reg.RDX 2))
                    jitEmit cfg compare (CRaw (X64.addImmBest Reg.RDX 4))
                    jitEmit cfg compare (CRaw (movzxRegMemWord Reg.RDX Reg.RDX))
                else
                    jitEmit cfg compare (CRaw (X64.movRegReg Reg.RDX Reg.RAX))
                    jitEmit cfg compare (CRaw (X64.addImmBest Reg.RDX (4 + i * 2)))
                    jitEmit cfg compare (CRaw (movzxRegMemWord Reg.RDX Reg.RDX))
                if flavor.AsciiLower && asciiLowerLiteralCharNeedsFoldInt ch then
                    jitEmit cfg compare (CRaw (X64.orImmBest Reg.RDX 32))
                jitEmit cfg compare (CRaw (X64.subImmBest Reg.RDX ch))
                jitEmit cfg compare (CRaw (orRegReg Reg.RCX Reg.RDX))
            jitEmit cfg compare (CRaw (X64.testRegReg Reg.RCX Reg.RCX))
            jitTerm cfg compare (CJcc(Cond.CZero Reg.RCX, thenBlock, elseBlock))

            jitTerm cfg fail (CJmp elseBlock)

/// JIT compile linear prefix — mirrors compileLinear but emits directly to JitCfg.
/// Returns (continuationBlock, terminal).
let rec private jitCompileLinear (ctx: AllocCtx) (builtins: BuiltinRegistry) (cfg: JitCfg) (startBlock: int) (startExpr: Expr) : int * LinearTerminal =
    let mutable block = startBlock
    let mutable current = startExpr
    let mutable running = true
    let mutable terminal = None
    let advance body used =
        releaseDeadAtomUses ctx body used
        current <- body
    while running do
        match current with
        | LetAtom(vr, Vreg src, body) when tryCoalesceCopy ctx vr src ->
            advance body [Vreg src]
        | LetAtom(vr, atom, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- atomIsRoot ctx atom
            setKnownFactsFromAtom ctx vr atom
            block <- jitFlattenS cfg block (loadAtom ctx atom)
            block <- jitFlattenS cfg block (storeTo ctx loc)
            advance body [atom]
        | LetPrim(vr, LowBuiltin("AllocPtr"), [], body) ->
            current <- LetAllocPtr(vr, body)
        | LetPrim(vr, LowBuiltin name, args, body) when isFSharpAggregateAllocationConstructor name ->
            current <- LetFSharpPackedAggregate(vr, name, args, body)
        | LetPrim(vr, primop, args, CaseJsBool(Vreg condVr, thn, els))
            when condVr = vr && canBranchOnFreshPrimResult ctx vr thn els ->
            let body = CaseJsBool(Vreg condVr, thn, els)
            match tryDirectBranchTest primop args with
            | Some test when not (primReturnsScalarBool primop) ->
                terminal <- Some(TerminalBranch(test, thn, els))
                running <- false
            | _ when directPrimBranchEnabled() && not (primReturnsScalarBool primop) ->
                let callerSaved = callerSavedRegsForPrimop ctx vr primop args body
                block <- jitFlattenS cfg block (withJsOpSlowPathRootFrame ctx vr primop args body (fun () -> genPrimopWithCallerSaved ctx builtins (Some callerSaved) primop args))
                releaseDeadAtomUses ctx body args
                terminal <- Some(TerminalBranch(BranchRaxJsBool, thn, els))
                running <- false
            | _ ->
                let loc = allocate ctx vr
                ctx.RootKinds.[vr] <- classifyPrimResult ctx primop || ctx.KnownRefVRegs.Contains vr
                setKnownFactsFromPrim ctx vr primop args
                let callerSaved = callerSavedRegsForPrimop ctx vr primop args body
                block <- jitFlattenS cfg block (withJsOpSlowPathRootFrame ctx vr primop args body (fun () -> genPrimopWithCallerSaved ctx builtins (Some callerSaved) primop args))
                block <- jitFlattenS cfg block (storeTo ctx loc)
                advance body args
        | LetPrim(vr, primop, args, CaseRawBool(Vreg condVr, thn, els))
            when condVr = vr && canBranchOnFreshPrimResult ctx vr thn els ->
            let body = CaseRawBool(Vreg condVr, thn, els)
            match tryDirectBranchTest primop args with
            | Some test ->
                terminal <- Some(TerminalBranch(test, thn, els))
                running <- false
            | None when directPrimBranchEnabled() ->
                let callerSaved = callerSavedRegsForPrimop ctx vr primop args body
                block <- jitFlattenS cfg block (withJsOpSlowPathRootFrame ctx vr primop args body (fun () -> genPrimopWithCallerSaved ctx builtins (Some callerSaved) primop args))
                releaseDeadAtomUses ctx body args
                terminal <- Some(TerminalBranch(BranchRaxScalarBool, thn, els))
                running <- false
            | None ->
                let loc = allocate ctx vr
                ctx.RootKinds.[vr] <- classifyPrimResult ctx primop || ctx.KnownRefVRegs.Contains vr
                setKnownFactsFromPrim ctx vr primop args
                let callerSaved = callerSavedRegsForPrimop ctx vr primop args body
                block <- jitFlattenS cfg block (withJsOpSlowPathRootFrame ctx vr primop args body (fun () -> genPrimopWithCallerSaved ctx builtins (Some callerSaved) primop args))
                block <- jitFlattenS cfg block (storeTo ctx loc)
                advance body args
        | LetPrim(vr, primop, args, body) when canSkipDeadPrimResultStore ctx vr primop body ->
            let callerSaved = callerSavedRegsForBody ctx body
            block <- jitFlattenS cfg block (withJsOpSlowPathRootFrame ctx vr primop args body (fun () -> genPrimopEffectOnlyWithCallerSaved ctx builtins (Some callerSaved) primop args))
            advance body args
        | LetPrim(vr, primop, args, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- classifyPrimResult ctx primop || ctx.KnownRefVRegs.Contains vr
            setKnownFactsFromPrim ctx vr primop args
            let callerSaved = callerSavedRegsForPrimop ctx vr primop args body
            block <- jitFlattenS cfg block (withJsOpSlowPathRootFrame ctx vr primop args body (fun () -> genPrimopWithCallerSaved ctx builtins (Some callerSaved) primop args))
            block <- jitFlattenS cfg block (storeTo ctx loc)
            advance body args
        | LetLoad(vr, width, ptr, body) ->
            let loc = allocate ctx vr
            // Only 32-bit loads can yield compressed heap refs; W8/W16 results
            // (chars, flag bytes) are raw ints and must never be root-marked —
            // a char code ≡ 0 mod 8 aliases a young-space offset and the GC
            // would "evacuate" it (see classifyPrimResult comment).
            ctx.RootKinds.[vr] <- (width = W32) || ctx.KnownRefVRegs.Contains vr
            block <- jitFlattenS cfg block (loadAtomTo ctx ptr Reg.RAX)
            let widthInstr = match width with | W8 -> movzxRegMemByte Reg.RAX Reg.RAX | W16 -> movzxRegMemWord Reg.RAX Reg.RAX | W32 -> movReg32Mem Reg.RAX Reg.RAX | W64 -> movRegMem Reg.RAX Reg.RAX
            jitEmit cfg block (CRaw widthInstr)
            block <- jitFlattenS cfg block (storeTo ctx loc)
            advance body [ptr]
        | Store(width, ptr, value, body) ->
            block <- jitFlattenS cfg block (loadAtomTo ctx ptr Reg.RAX)
            block <- jitFlattenS cfg block (loadAtomTo ctx value Reg.RCX)
            let widthInstr = match width with | W8 -> movMemReg8 Reg.RAX Reg.RCX | W16 -> movMemReg16 Reg.RAX Reg.RCX | W32 -> movMemReg32 Reg.RAX Reg.RCX | W64 -> movMemReg Reg.RAX Reg.RCX
            jitEmit cfg block (CRaw widthInstr)
            advance body [ptr; value]
        | LetPtrAdd(vr, ptr, offset, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- false
            block <- jitFlattenS cfg block (loadAtomTo ctx ptr Reg.RAX)
            block <- jitFlattenS cfg block (loadAtomTo ctx offset Reg.RCX)
            jitEmit cfg block (CRaw (X64.addRegReg Reg.RAX Reg.RCX))
            block <- jitFlattenS cfg block (storeTo ctx loc)
            advance body [ptr; offset]
        | LetHeapLoad(vr, width, ptr, offset, body) ->
            diagLetHeapLoad <- diagLetHeapLoad + 1
            let loc = allocate ctx vr
            // W32 heap-field loads may be compressed refs; W8/W16 never are.
            ctx.RootKinds.[vr] <- (width = W32) || ctx.KnownRefVRegs.Contains vr
            // Inline guard: emit tag check + heap load as single CRaw with forward jumps
            block <- jitFlattenS cfg block (loadAtomTo ctx ptr Reg.RAX)
            // Build the inline guard bytes:
            //   mov rdx, rax; and rdx, 7; jnz .bad; <heap load>; jmp .done; .bad: mov rax, 3; .done:
            let tagCheck = Array.append (X64.movRegReg Reg.RDX Reg.RAX) (andImmBest Reg.RDX 7)
            let badPath = X64.movImm64 Reg.RAX 3UL  // undefined
            let guardBytes =
                if isBoxValueAccess width offset then
                    let absAndHeader = Array.concat [|
                        Heap.absFromOffsetBytes Reg.RAX Reg.RAX
                        movReg32Mem Reg.RDX Reg.RAX
                        X64.cmpImmBest Reg.RDX boxAliasHeader
                    |]
                    let normalLoad = Array.concat [|
                        X64.addImmBest Reg.RAX (int offset)
                        movReg32Mem Reg.RAX Reg.RAX
                    |]
                    let aliasLoad = Array.concat [|
                        X64.addImmBest Reg.RAX boxAliasTargetOffset
                        movReg32Mem Reg.RAX Reg.RAX
                        Heap.absFromOffsetBytes Reg.RAX Reg.RAX
                        movReg32Mem Reg.RAX Reg.RAX
                    |]
                    let jnzOffset = absAndHeader.Length + 2 + normalLoad.Length + 2 + aliasLoad.Length + 2
                    let jeOffset = normalLoad.Length + 2
                    let normalJmpOffset = aliasLoad.Length + 2 + badPath.Length
                    let aliasJmpOffset = badPath.Length
                    Array.concat [|
                        tagCheck
                        [| 0x75uy; byte jnzOffset |]   // JNZ .bad
                        absAndHeader
                        [| 0x74uy; byte jeOffset |]    // JE .alias
                        normalLoad
                        [| 0xEBuy; byte normalJmpOffset |]
                        aliasLoad
                        [| 0xEBuy; byte aliasJmpOffset |]
                        badPath
                    |]
                else
                    let heapLoad =
                        let lea = Heap.absFromOffsetBytes Reg.RAX Reg.RAX  // 4 bytes
                        let addOff = if offset <> 0L then X64.addImmBest Reg.RAX (int offset) else [||]
                        let widthInstr = match width with | W8 -> movzxRegMemByte Reg.RAX Reg.RAX | W16 -> movzxRegMemWord Reg.RAX Reg.RAX | W32 -> movReg32Mem Reg.RAX Reg.RAX | W64 -> movRegMem Reg.RAX Reg.RAX
                        Array.concat [| lea; addOff; widthInstr |]
                    let jnzOffset = heapLoad.Length + 2
                    let jmpOffset = badPath.Length
                    Array.concat [|
                        tagCheck
                        [| 0x75uy; byte jnzOffset |]   // JNZ .bad
                        heapLoad
                        [| 0xEBuy; byte jmpOffset |]   // JMP .done
                        badPath
                    |]
            jitEmit cfg block (CRaw guardBytes)
            // RAX now has either heap-loaded value or undefined — storeTo in same block
            block <- jitFlattenS cfg block (storeTo ctx loc)
            advance body [ptr]
        | HeapStore(width, ptr, offset, value, body) ->
            diagHeapStore <- diagHeapStore + 1
            block <- jitFlattenS cfg block (loadAtomTo ctx ptr Reg.RAX)
            let valueLoadBytes = match loadAtomTo ctx value Reg.RCX with | Nil -> [||] | Instr b -> b | s -> failwithf "unexpected non-linear S from loadAtomTo in HeapStore: %A" s
            let guardBytes =
                if atomIsKnownFreshHeapRef ctx ptr then
                    let addOff = if offset <> 0L then X64.addImmBest Reg.RAX (int offset) else [||]
                    let stWidthInstr = match width with | W8 -> movMemReg8 Reg.RAX Reg.RCX | W16 -> movMemReg16 Reg.RAX Reg.RCX | W32 -> movMemReg32 Reg.RAX Reg.RCX | W64 -> movMemReg Reg.RAX Reg.RCX
                    Array.concat [|
                        Heap.absFromOffsetBytes Reg.RAX Reg.RAX
                        addOff
                        valueLoadBytes
                        stWidthInstr
                    |]
                else
                    // Inline guard: if tagged ptr, skip store entirely
                    let tagCheck = Array.append (X64.movRegReg Reg.RDX Reg.RAX) (andImmBest Reg.RDX 7)
                    if isBoxValueAccess width offset then
                        let absAndHeader = Array.concat [|
                            Heap.absFromOffsetBytes Reg.RAX Reg.RAX
                            movReg32Mem Reg.RDX Reg.RAX
                            X64.cmpImmBest Reg.RDX boxAliasHeader
                        |]
                        let normalStore = Array.concat [|
                            X64.addImmBest Reg.RAX (int offset)
                            valueLoadBytes
                            movMemReg32 Reg.RAX Reg.RCX
                        |]
                        let aliasStore = Array.concat [|
                            X64.addImmBest Reg.RAX boxAliasTargetOffset
                            movReg32Mem Reg.RAX Reg.RAX
                            Heap.absFromOffsetBytes Reg.RAX Reg.RAX
                            valueLoadBytes
                            movMemReg32 Reg.RAX Reg.RCX
                        |]
                        let jnzOffset = absAndHeader.Length + 2 + normalStore.Length + 2 + aliasStore.Length
                        let jeOffset = normalStore.Length + 2
                        let normalJmpOffset = aliasStore.Length
                        Array.concat [|
                            tagCheck
                            [| 0x75uy; byte jnzOffset |]
                            absAndHeader
                            [| 0x74uy; byte jeOffset |]
                            normalStore
                            [| 0xEBuy; byte normalJmpOffset |]
                            aliasStore
                        |]
                    else
                        let storeOp =
                            let lea = Heap.absFromOffsetBytes Reg.RAX Reg.RAX
                            let addOff = if offset <> 0L then X64.addImmBest Reg.RAX (int offset) else [||]
                            let stWidthInstr = match width with | W8 -> movMemReg8 Reg.RAX Reg.RCX | W16 -> movMemReg16 Reg.RAX Reg.RCX | W32 -> movMemReg32 Reg.RAX Reg.RCX | W64 -> movMemReg Reg.RAX Reg.RCX
                            Array.concat [| lea; addOff; valueLoadBytes; stWidthInstr |]
                        let jnzOffset = storeOp.Length
                        Array.concat [|
                            tagCheck
                            [| 0x75uy; byte jnzOffset |]   // JNZ .done (skip store if tagged)
                            storeOp
                        |]
            jitEmit cfg block (CRaw guardBytes)
            advance body [ptr; value]
        | LetAllocPtr(vr, body) ->
            diagLetAllocPtr <- diagLetAllocPtr + 1
            ctx.RootKinds.[vr] <- false
            setKnownAllocPtr ctx vr true
            setKnownFreshHeapRef ctx vr false
            // GC pre-check — direct block emission
            if gcTrampolineAddr <> 0L then
                gcCheckCount <- gcCheckCount + 1
                let lblGcTrig = jitNewBlock cfg
                let lblGcOk = jitNewBlock cfg
                let stackMap = consumeAllocSafepointStackMap ctx "let-alloc-ptr"
                let callerSaved = callerSavedRegsForAllocSlowPath ctx vr body
                block <- jitFlattenS cfg block (loadContextField Reg.RCX Context.AllocEnd)  // AllocEnd
                jitTerm cfg block (CJcc(Cond.CLess(allocPtrReg, Reg.RCX), lblGcOk, lblGcTrig))
                // Trig: save, GC call, restore
                jitFlattenS cfg lblGcTrig (Context.syncAllocPtr) |> ignore
                for r in callerSaved do jitEmit cfg lblGcTrig (CRaw (X64.push r))
                jitFlattenS cfg lblGcTrig (storeGcSiteDiagnostic ctx "let-alloc-ptr" 0 stackMap) |> ignore
                jitFlattenS cfg lblGcTrig (storeRootHomes stackMap) |> ignore
                jitFlattenS cfg lblGcTrig (pushGcBitmapRootFrame stackMap) |> ignore
                jitEmit cfg lblGcTrig (CCallLabel (jitEnsureGcTrampolineHelper cfg))
                jitFlattenS cfg lblGcTrig (popGcBitmapRootFrame stackMap) |> ignore
                for r in List.rev callerSaved do jitEmit cfg lblGcTrig (CRaw (X64.pop r))
                jitFlattenS cfg lblGcTrig (reloadRootHomes stackMap) |> ignore
                jitFlattenS cfg lblGcTrig (Context.reloadAllocPtr) |> ignore
                jitTerm cfg lblGcTrig (CJmp lblGcOk)
                block <- lblGcOk
            // CRITICAL: Copy R12 to a properly allocated location. R12 changes
            // with every subsequent allocation; leaving vr mapped to R12 causes
            // stale reads when vr is used after another allocation (nested new).
            let loc = allocate ctx vr
            match loc with
            | InReg reg ->
                block <- jitFlattenS cfg block (Instr(X64.movRegReg reg allocPtrReg))
            | Stack offset ->
                block <- jitFlattenS cfg block (Instr(X64.movRegReg Reg.RAX allocPtrReg))
                block <- jitFlattenS cfg block (storeRegToStackSlot offset Reg.RAX)
            current <- body
        | SetAllocPtr(value, body) ->
            block <- jitFlattenS cfg block (loadAtomTo ctx value allocPtrReg)
            // Also write R12 to context so callers that reload from context
            // (e.g. after builtin calls) see the updated allocPtr.
            block <- jitFlattenS cfg block (Context.syncAllocPtr)
            advance body [value]
        | LetFuncAddr(vr, funcName, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- false
            let idx = jitLabel cfg funcName
            jitEmit cfg block (CLeaLabel(Reg.RAX, idx))
            block <- jitFlattenS cfg block (storeTo ctx loc)
            current <- body
        | LetJsArgCount(vr, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- false
            jitEmit cfg block (CRaw (Frame.loadArgCountBytes Reg.RAX))
            block <- jitFlattenS cfg block (storeTo ctx loc)
            current <- body
        | LetJsArgsBase(vr, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- false
            jitEmit cfg block (CRaw (X64.movRegReg Reg.RAX framePtr))
            jitEmit cfg block (CRaw (X64.addImmBest Reg.RAX 32))
            block <- jitFlattenS cfg block (storeTo ctx loc)
            current <- body
        | LetJsPropGet(vr, _, _, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- true
            jitEmit cfg block (CRaw (X64.movImm64 Reg.RAX 0UL))
            block <- jitFlattenS cfg block (storeTo ctx loc)
            current <- body
        | LetJsPropGetDyn(vr, _, _, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- true
            jitEmit cfg block (CRaw (X64.movImm64 Reg.RAX 0UL))
            block <- jitFlattenS cfg block (storeTo ctx loc)
            current <- body
        | LowIR.JsPropSet(_, _, _, body) ->
            current <- body
        | LowIR.JsPropSetDyn(_, _, _, body) ->
            current <- body
        | LetJsArrayGet(vr, arr, idx, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- true
            block <- jitFlattenS cfg block (genPrimop ctx builtins (LowBuiltin "arr_get") [arr; idx])
            block <- jitFlattenS cfg block (storeTo ctx loc)
            advance body [arr; idx]
        | LowIR.JsArraySet(arr, idx, value, body) ->
            block <- jitFlattenS cfg block (genPrimop ctx builtins (LowBuiltin "arr_set") [arr; idx; value])
            advance body [arr; idx; value]
        | LetJsNewArray(vr, elems, body) ->
            let loc = allocate ctx vr
            if elems.Length < smallArrayLengthSentinel then
                ctx.RootKinds.[vr] <- false
                let cap = smallArrayCapacity elems.Length
                let allocationBytes = smallArrayAllocSize elems.Length
                let callerSaved = callerSavedRegsForAllocation ctx vr elems body
                block <- jitGcCheckForAllocation ctx cfg block callerSaved allocationBytes
                block <- jitFlattenS cfg block (seqList [
                    Instr(X64.movRegReg Reg.RDX allocPtrReg)
                    Instr(X64.movImm64 Reg.RAX (uint64 (smallArrayHeader elems.Length)))
                    Instr(movMemDisp32Reg32 Reg.RDX 0 Reg.RAX)
                    Instr(X64.movImm64 Reg.RAX (uint64 (smiBits cap)))
                    Instr(movMemDisp32Reg32 Reg.RDX 4 Reg.RAX)
                ])
                for i = 0 to elems.Length - 1 do
                    block <- jitFlattenS cfg block (seqList [
                        loadAtomTo ctx elems.[i] Reg.RCX
                        Instr(movMemDisp32Reg32 Reg.RDX (8 + i * 4) Reg.RCX)
                    ])
                block <- jitFlattenS cfg block (seqList [
                    Instr(X64.addImmBest allocPtrReg allocationBytes)
                    Context.syncAllocPtr
                    Instr(X64.movRegReg Reg.RAX Reg.RDX)
                    Instr(subRegReg Reg.RAX heapBaseReg)
                    storeTo ctx loc
                ])
                ctx.RootKinds.[vr] <- true
                setKnownAllocPtr ctx vr false
                setKnownFreshHeapRef ctx vr true
            else
                ctx.RootKinds.[vr] <- true
                setKnownAllocPtr ctx vr false
                setKnownFreshHeapRef ctx vr true
                let elementBase =
                    if elems.Length >= smallArrayLengthSentinel then
                        int Js.QuoteLang.TypedPtr.Offsets.LargeArrayData
                    else
                        int Js.QuoteLang.TypedPtr.Offsets.ArrayData
                block <- jitFlattenS cfg block (genPrimop ctx builtins (LowBuiltin "arr_alloc") [smiLit elems.Length])
                block <- jitFlattenS cfg block (storeTo ctx loc)
                for i = 0 to elems.Length - 1 do
                    block <- jitFlattenS cfg block (seqList [
                        loadAtomTo ctx (Vreg vr) Reg.RAX
                        Heap.absFromOffset Reg.RAX Reg.RAX
                        loadAtomTo ctx elems.[i] Reg.RCX
                        Instr(movMemDisp32Reg32 Reg.RAX (elementBase + i * 4) Reg.RCX)
                    ])
            advance body elems
        | LetFSharpPackedAggregate(vr, ctorName, elems, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- false
            if isFSharpByteArrayConstructorName ctorName then
                let allocationBytes = fsharpByteArrayAllocSize elems.Length
                let callerSaved = callerSavedRegsForAllocation ctx vr elems body
                block <- jitGcCheckForAllocation ctx cfg block callerSaved allocationBytes
                block <- jitFlattenS cfg block (seqList [
                    Instr(X64.movRegReg Reg.RDX allocPtrReg)
                    storeImm32ToMemOffsetBest Reg.RDX 0 (int32 (fsharpByteArrayHeader elems.Length))
                    storeImm32ToMemOffsetBest Reg.RDX 4 0
                ])
                for i = 0 to elems.Length - 1 do
                    block <- jitFlattenS cfg block (seqList [
                        loadAtomTo ctx elems.[i] Reg.RCX
                        Instr(andImmBest Reg.RCX 0xFF)
                        Instr(X64.movRegReg Reg.RAX Reg.RDX)
                        Instr(X64.addImmBest Reg.RAX (fsharpAggregateDataOffset + i))
                        Instr(movMemReg8 Reg.RAX Reg.RCX)
                    ])
                block <- jitFlattenS cfg block (seqList [
                    Instr(X64.addImmBest allocPtrReg allocationBytes)
                    Context.syncAllocPtr
                    Instr(X64.movRegReg Reg.RAX Reg.RDX)
                    Instr(subRegReg Reg.RAX heapBaseReg)
                    storeTo ctx loc
                ])
            else
                let allocationBytes = fsharpAggregateAllocSize elems.Length
                let rootMask = fsharpAggregateRootMask ctorName elems.Length
                let callerSaved = callerSavedRegsForAllocation ctx vr elems body
                block <- jitGcCheckForAllocation ctx cfg block callerSaved allocationBytes
                block <- jitFlattenS cfg block (seqList [
                    Instr(X64.movRegReg Reg.RDX allocPtrReg)
                    storeImm32ToMemOffsetBest Reg.RDX 0 (int32 (fsharpAggregateHeader elems.Length))
                    storeImm32ToMemOffsetBest Reg.RDX 4 (int32 rootMask)
                ])
                for i = 0 to elems.Length - 1 do
                    block <- jitFlattenS cfg block (seqList [
                        loadAtomTo ctx elems.[i] Reg.RCX
                        Instr(movMemDisp32Reg32 Reg.RDX (fsharpAggregateDataOffset + i * 4) Reg.RCX)
                    ])
                block <- jitFlattenS cfg block (seqList [
                    Instr(X64.addImmBest allocPtrReg allocationBytes)
                    Context.syncAllocPtr
                    Instr(X64.movRegReg Reg.RAX Reg.RDX)
                    Instr(subRegReg Reg.RAX heapBaseReg)
                    storeTo ctx loc
                ])
            ctx.RootKinds.[vr] <- true
            setKnownAllocPtr ctx vr false
            setKnownFreshHeapRef ctx vr true
            advance body elems
        | LetJsNewObject(vr, _, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- true
            setKnownAllocPtr ctx vr false
            setKnownFreshHeapRef ctx vr false
            jitEmit cfg block (CRaw (X64.movImm64 Reg.RAX 0UL))
            block <- jitFlattenS cfg block (storeTo ctx loc)
            current <- body
        | Call(vr, funcName, args, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- directCallResultIsRoot ctx funcName
            let callRootFrame =
                tryBuildCallRootFrame
                    ctx
                    (directCallMaySafepoint ctx funcName)
                    ("call:" + funcName)
                    vr
                    body
                    (directCallExtraRootAtoms ctx funcName args)
            let allocatedCallerSaved = callerSavedRegsForCall ctx vr body
            let useRegArgs =
                Set.contains funcName ctx.DirectRegCallAbiFunctions
                && args.Length <= directCallArgRegs.Length
            let argStackSlots = if useRegArgs then 0 else args.Length
            let totalPushes = callRootFrameSlots callRootFrame + allocatedCallerSaved.Length + argStackSlots
            let alignPad = if totalPushes % 2 = 1 then 8 else 0
            callRootFrame |> Option.iter (fun map ->
                block <- jitFlattenS cfg block (storeRootHomes map)
                block <- jitFlattenS cfg block (pushGcBitmapRootFrame map))
            for reg in allocatedCallerSaved do jitEmit cfg block (CRaw (X64.push reg))
            if alignPad > 0 then jitEmit cfg block (CRaw pushStackAlignPadBytes)
            if useRegArgs then
                block <- jitLoadDirectCallRegisterArgs ctx cfg block args
            else
                for arg in List.rev args do
                    block <- jitFlattenS cfg block (loadAtomTo ctx arg Reg.RCX)
                    jitEmit cfg block (CRaw (X64.push Reg.RCX))
            let funcIdx = jitLabel cfg funcName
            jitEmit cfg block (CCallLabel funcIdx)
            let cleanup = argStackSlots * 8 + alignPad
            if cleanup > 0 then jitEmit cfg block (CRaw (X64.addImmBest Reg.RSP cleanup))
            for reg in List.rev allocatedCallerSaved do jitEmit cfg block (CRaw (X64.pop reg))
            callRootFrame |> Option.iter (fun map ->
                block <- jitFlattenS cfg block (popGcBitmapRootFrame map)
                block <- jitFlattenS cfg block (reloadRootHomes map))
            block <- jitFlattenS cfg block (Context.reloadAllocPtr)
            block <- jitFlattenS cfg block (storeTo ctx loc)
            advance body args
        | CallIndirect(vr, addr, args, body) ->
            diagCallIndirect <- diagCallIndirect + 1
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- true
            let callRootFrame = tryBuildCallRootFrame ctx true "call_indirect" vr body (addr :: args)
            let allocatedCallerSaved = callerSavedRegsForCall ctx vr body
            let targetSlotBytes = 8
            let totalPushes = callRootFrameSlots callRootFrame + allocatedCallerSaved.Length + args.Length + 1
            let alignPad = if totalPushes % 2 = 1 then 8 else 0
            callRootFrame |> Option.iter (fun map ->
                block <- jitFlattenS cfg block (storeRootHomes map)
                block <- jitFlattenS cfg block (pushGcBitmapRootFrame map))
            for reg in allocatedCallerSaved do jitEmit cfg block (CRaw (X64.push reg))
            if alignPad > 0 then jitEmit cfg block (CRaw pushStackAlignPadBytes)
            block <- jitFlattenS cfg block (loadCallTargetTo ctx addr Reg.RAX)
            jitEmit cfg block (CRaw (X64.push Reg.RAX))
            for arg in List.rev args do
                block <- jitFlattenS cfg block (loadAtomTo ctx arg Reg.RCX)
                jitEmit cfg block (CRaw (X64.push Reg.RCX))
            jitEmit cfg block (CRaw (movRegMemDisp32 Reg.RAX Reg.RSP (args.Length * 8)))
            let okCallLbl = jitNewBlock cfg
            let badLbl = jitNewBlock cfg
            let contLbl = jitNewBlock cfg
            jitEmitExecIntervalGuard cfg block Reg.RAX okCallLbl badLbl
            jitEmitIndirectCallBadTarget cfg badLbl Reg.RAX Reg.RCX contLbl
            // The interval guard clobbers scratch registers that may also hold
            // the vreg backing `addr`.  Keep using the already validated target
            // in RAX instead of reloading it from a possibly clobbered home.
            jitEmit cfg okCallLbl (CRaw (callReg Reg.RAX))
            jitTerm cfg okCallLbl (CJmp contLbl)
            block <- contLbl
            let cleanup = args.Length * 8 + targetSlotBytes + alignPad
            if cleanup > 0 then jitEmit cfg block (CRaw (X64.addImmBest Reg.RSP cleanup))
            for reg in List.rev allocatedCallerSaved do jitEmit cfg block (CRaw (X64.pop reg))
            callRootFrame |> Option.iter (fun map ->
                block <- jitFlattenS cfg block (popGcBitmapRootFrame map)
                block <- jitFlattenS cfg block (reloadRootHomes map))
            block <- jitFlattenS cfg block (Context.reloadAllocPtr)
            block <- jitFlattenS cfg block (storeTo ctx loc)
            advance body (addr :: args)
        | CallDirect(vr, addr, args, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- true
            let argRegs = [Reg.RCX; Reg.RDX; Reg.R8; Reg.R9]
            let stackArgs = if args.Length > 4 then args |> List.skip 4 else []
            for arg in List.rev stackArgs do
                block <- jitFlattenS cfg block (loadAtomTo ctx arg Reg.RAX)
                jitEmit cfg block (CRaw (X64.push Reg.RAX))
            jitEmit cfg block (CRaw (X64.subImmBest Reg.RSP 32))
            for i, arg in args |> List.truncate 4 |> List.indexed do
                block <- jitFlattenS cfg block (loadAtomTo ctx arg argRegs.[i])
            jitEmit cfg block (CCallAddr addr)
            jitEmit cfg block (CRaw (X64.addImmBest Reg.RSP 32))
            if stackArgs.Length > 0 then jitEmit cfg block (CRaw (X64.addImmBest Reg.RSP (stackArgs.Length * 8)))
            block <- jitFlattenS cfg block (storeTo ctx loc)
            advance body args
        | JsCall(vr, funcName, thisArg, args, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- true
            let callRootFrame =
                tryBuildCallRootFrame
                    ctx
                    (directCallMaySafepoint ctx funcName)
                    ("jscall:" + funcName)
                    vr
                    body
                    (jsCallExtraRootAtoms ctx funcName thisArg args)
            let allocatedCallerSaved = callerSavedRegsForCall ctx vr body
            let argCount = List.length args
            let totalPushes = callRootFrameSlots callRootFrame + allocatedCallerSaved.Length + argCount + 2
            let alignPad = if totalPushes % 2 = 1 then 8 else 0
            callRootFrame |> Option.iter (fun map ->
                block <- jitFlattenS cfg block (storeRootHomes map)
                block <- jitFlattenS cfg block (pushGcBitmapRootFrame map))
            for reg in allocatedCallerSaved do jitEmit cfg block (CRaw (X64.push reg))
            if alignPad > 0 then jitEmit cfg block (CRaw pushStackAlignPadBytes)
            for arg in List.rev args do
                block <- jitFlattenS cfg block (loadCallValueTo ctx arg Reg.RAX)
                jitEmit cfg block (CRaw (X64.push Reg.RAX))
            jitEmit cfg block (CRaw (movImmBest Reg.RAX (int64 argCount)))
            jitEmit cfg block (CRaw (X64.push Reg.RAX))
            block <- jitFlattenS cfg block (loadCallValueTo ctx thisArg Reg.RAX)
            jitEmit cfg block (CRaw (X64.push Reg.RAX))
            let funcIdx = jitLabel cfg funcName
            jitEmit cfg block (CCallLabel funcIdx)
            let stackUsed = (argCount + 2) * 8 + alignPad
            if stackUsed > 0 then jitEmit cfg block (CRaw (X64.addImmBest Reg.RSP stackUsed))
            for reg in List.rev allocatedCallerSaved do jitEmit cfg block (CRaw (X64.pop reg))
            callRootFrame |> Option.iter (fun map ->
                block <- jitFlattenS cfg block (popGcBitmapRootFrame map)
                block <- jitFlattenS cfg block (reloadRootHomes map))
            block <- jitFlattenS cfg block (Context.reloadAllocPtr)
            block <- jitFlattenS cfg block (storeTo ctx loc)
            advance body (thisArg :: args)
        | JsCallIndirect(vr, addr, thisArg, args, body) ->
            diagJsCallIndirect <- diagJsCallIndirect + 1
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- true
            let callRootFrame = tryBuildCallRootFrame ctx true "jscall_indirect" vr body (addr :: thisArg :: args)
            let allocatedCallerSaved = callerSavedRegsForCall ctx vr body
            let argCount = List.length args
            let targetSlotBytes = 8
            let totalPushes = callRootFrameSlots callRootFrame + allocatedCallerSaved.Length + argCount + 3
            let alignPad = if totalPushes % 2 = 1 then 8 else 0
            callRootFrame |> Option.iter (fun map ->
                block <- jitFlattenS cfg block (storeRootHomes map)
                block <- jitFlattenS cfg block (pushGcBitmapRootFrame map))
            for reg in allocatedCallerSaved do jitEmit cfg block (CRaw (X64.push reg))
            if alignPad > 0 then jitEmit cfg block (CRaw pushStackAlignPadBytes)
            block <- jitFlattenS cfg block (loadCallTargetTo ctx addr Reg.RCX)
            jitEmit cfg block (CRaw (X64.push Reg.RCX))
            for arg in List.rev args do
                block <- jitFlattenS cfg block (loadCallValueTo ctx arg Reg.RAX)
                jitEmit cfg block (CRaw (X64.push Reg.RAX))
            jitEmit cfg block (CRaw (movImmBest Reg.RAX (int64 argCount)))
            jitEmit cfg block (CRaw (X64.push Reg.RAX))
            block <- jitFlattenS cfg block (loadCallValueTo ctx thisArg Reg.RAX)
            jitEmit cfg block (CRaw (X64.push Reg.RAX))
            jitEmit cfg block (CRaw (movRegMemDisp32 Reg.RCX Reg.RSP ((argCount + 2) * 8)))
            let okCallLbl = jitNewBlock cfg
            let badLbl = jitNewBlock cfg
            let contLbl = jitNewBlock cfg
            jitEmitExecIntervalGuard cfg block Reg.RCX okCallLbl badLbl
            jitEmitIndirectCallBadTarget cfg badLbl Reg.RCX Reg.RAX contLbl
            // The interval guard clobbers scratch registers that may also hold
            // the vreg backing `addr`.  Keep using the already validated target
            // in RCX instead of reloading it from a possibly clobbered home.
            jitEmit cfg okCallLbl (CRaw (callReg Reg.RCX))
            jitTerm cfg okCallLbl (CJmp contLbl)
            block <- contLbl
            let stackUsed = (argCount + 2) * 8 + targetSlotBytes + alignPad
            if stackUsed > 0 then jitEmit cfg block (CRaw (X64.addImmBest Reg.RSP stackUsed))
            for reg in List.rev allocatedCallerSaved do jitEmit cfg block (CRaw (X64.pop reg))
            callRootFrame |> Option.iter (fun map ->
                block <- jitFlattenS cfg block (popGcBitmapRootFrame map)
                block <- jitFlattenS cfg block (reloadRootHomes map))
            block <- jitFlattenS cfg block (Context.reloadAllocPtr)
            block <- jitFlattenS cfg block (storeTo ctx loc)
            advance body (addr :: thisArg :: args)
        | PopCatch(body) ->
            let exnChainOffset = Context.ExceptionHandlerChain
            block <- jitFlattenS cfg block (Instr(movRegMem Reg.RDX Reg.RSP))
            block <- jitFlattenS cfg block (storeContextField exnChainOffset Reg.RDX)
            jitEmit cfg block (CRaw (X64.addImmBest Reg.RSP CatchFrame.size))
            for s in unlinkCatchRootFrame do block <- jitFlattenS cfg block s
            jitEmit cfg block (CRaw (X64.addImmBest Reg.RSP catchSavedRegsBytes))
            current <- body
        | _ ->
            running <- false
    match terminal with
    | Some term -> (block, term)
    | None -> (block, TerminalExpr current)

/// JIT compile LetICGet — builds IC S tree and lowers it, returns the done block index.
and private jitCompileICGet (ctx: AllocCtx) (builtins: BuiltinRegistry) (cfg: JitCfg) (curBlock: int) (loc: Location) (obj: Atom) (propHash: int64) (icDataAddr: int64) : int =
    if useConservativeJitICGet then
        let regsToSave = allocatableRegs
        let saveInstrs = regsToSave |> List.map (fun reg -> Instr(X64.push reg))
        let restoreInstrs = regsToSave |> List.rev |> List.map (fun reg -> Instr(X64.pop reg))
        let safeICGet =
            seqList (
                saveInstrs @
                [ loadAtom ctx obj
                  Instr(X64.push Reg.RAX)
                  loadContextField Reg.RCX Context.AllocPtr
                  Instr(X64.cmpRegReg Reg.RCX allocPtrReg)
                  Instr(X64.jleRel32 3)
                  Instr(X64.movRegReg allocPtrReg Reg.RCX)
                  Context.syncAllocPtr
                  Instr(X64.pop Reg.RCX)
                  Instr(X64.movImm64 Reg.RAX (uint64 icDataAddr))
                  Instr(X64.push Reg.RAX)
                  Instr(X64.movImm64 Reg.RAX (uint64 propHash))
                  Instr(X64.push Reg.RAX)
                  Instr(X64.push Reg.RCX)
                  if icSlowPathAddr <> 0L then CallAddr icSlowPathAddr
                  else Instr(X64.movImm64 Reg.RAX 3UL)
                  Instr(X64.addImmBest Reg.RSP 24)
                  Context.reloadAllocPtr
                  Instr(X64.movRegReg Reg.RCX Reg.RAX) ] @
                restoreInstrs @
                [ Instr(X64.movRegReg Reg.RAX Reg.RCX)
                  storeTo ctx loc ])
        jitFlattenS cfg curBlock safeICGet |> ignore
        curBlock
    elif disableICGetForDebug then
        jitEmit cfg curBlock (CRaw (X64.movImm64 Reg.RAX 3UL))
        jitFlattenS cfg curBlock (storeTo ctx loc) |> ignore
        curBlock
    elif not usePolymorphicIC then
        // Monomorphic IC — build S tree with unique labels, convert via jitLowerS
        let icId = guardLabelCounter
        guardLabelCounter <- guardLabelCounter + 1
        let il name = sprintf "%s_%d" name icId
        let regsToSave = allocatableRegs
        let saveInstrs = regsToSave |> List.map (fun reg -> Instr(X64.push reg))
        let restoreInstrs = regsToSave |> List.rev |> List.map (fun reg -> Instr(X64.pop reg))
        let validityCellBaseOff = 144
        let icS = LabelBlock [
            (il "ic_start", seqList (
                saveInstrs @ [
                loadAtom ctx obj
                Instr(X64.movRegReg Reg.RDX Reg.RAX)
                Instr(andImmBest Reg.RDX 7)
            ]))
            (il "ic_guard", Br(Cond.CNotZero(Reg.RDX), il "ic_undef", il "ic_fast"))
            (il "ic_undef", seqList [
                Instr(X64.movRegReg Reg.RCX Reg.RDX)
                Instr(andImmBest Reg.RCX -2)
                Instr(X64.subImmBest Reg.RCX 2)
            ])
            (il "ic_null_chk", Br(Cond.CZero Reg.RCX, il "ic_throw_te", il "ic_ret_undef"))
            (il "ic_throw_te", seqList (
                // Diagnostic: save property hash to diagBuf+8
                [Instr(X64.movImm64 Reg.RCX (uint64 propHash))
                 Instr(X64.movImm64 Reg.RDX typeErrorDiagPropHashAddr)
                 Instr(movMemReg Reg.RDX Reg.RCX)
                 Instr(X64.movImm64 Reg.RDX typeErrorDiagReasonAddr)
                 Instr(X64.movImm64 Reg.RCX 1UL)
                 Instr(movMemReg Reg.RDX Reg.RCX)
                 Instr(X64.movImm64 Reg.RDX typeErrorDiagAuxAddr)
                 Instr(movMemReg Reg.RDX Reg.RAX)
                 Instr(X64.push Reg.RAX)
                 if typeErrorThrowAddr <> 0L then CallAddr typeErrorThrowAddr
                 else Instr(X64.movImm32 Reg.RAX 3u)
                ]))
            (il "ic_abort_fb", seqList (
                [Instr(X64.addImmBest Reg.RSP 8)
                 Instr(X64.movImm64 Reg.RCX 3UL)
                ] @ restoreInstrs @ [
                 Instr(X64.movRegReg Reg.RAX Reg.RCX)
                 storeTo ctx loc
                 Goto (il "ic_done")
                ]))
            (il "ic_ret_undef", seqList [
                Instr(X64.push Reg.RAX)
                Goto (il "ic_miss")
            ])
            (il "ic_fast", seqList [
                Instr(X64.push Reg.RAX)
                Heap.absFromOffset Reg.RAX Reg.RAX
                Instr(icLoadShapeRax())
                Instr(X64.movImm64 Reg.RDX (uint64 (icDataAddr + 8L)))
                Instr(icLoadDwordRdx())
                Br(Cond.CNotEqual(Reg.RCX, Reg.RDX), il "ic_miss", il "ic_hit")
            ])
            (il "ic_hit", seqList [
                    Instr(X64.movImm64 Reg.R8 (uint64 (icDataAddr + 16L)))
                    Instr(icLoadR11FromR8Disp8 4y)
                    Instr(icLoadDwordR8())
                    Br(Cond.CNotZero Reg.R11, il "ic_check_cell", il "ic_hit_own")
                ])
            (il "ic_hit_own", seqList (
                [
                    Instr(X64.pop Reg.RAX)
                    Heap.absFromOffset Reg.RAX Reg.RAX
                    Instr(movReg32MemSib Reg.RAX Reg.RAX Reg.R8)
                    Instr(X64.movRegReg Reg.RCX Reg.RAX)
                ] @ restoreInstrs @ [
                    Instr(X64.movRegReg Reg.RAX Reg.RCX)
                    storeTo ctx loc
                    Goto (il "ic_done")
                ]))
            (il "ic_check_cell", seqList [
                    loadContextField Reg.R9 validityCellBaseOff
                    Instr(movReg32MemSib Reg.R9 Reg.R9 Reg.R11)
                    Br(Cond.CZero Reg.R9, il "ic_miss", il "ic_hit_cached")
                ])
            (il "ic_hit_cached", seqList (
                [
                    Instr(X64.pop Reg.RAX)
                    Instr(X64.movRegReg Reg.RAX Reg.R8)
                    Instr(X64.movRegReg Reg.RCX Reg.RAX)
                ] @ restoreInstrs @ [
                    Instr(X64.movRegReg Reg.RAX Reg.RCX)
                    storeTo ctx loc
                    Goto (il "ic_done")
                ]))
            (il "ic_miss", seqList [
                    Instr(X64.pop Reg.RCX)
                    // Use MAX(R12, context[0]) — CPS builtins (e.g. obj_create) may
                    // advance context[0] via store64i without updating R12.
                    Instr(X64.push Reg.RCX)
                    loadContextField Reg.RCX Context.AllocPtr
                    Instr(X64.cmpRegReg Reg.RCX allocPtrReg)
                    Instr(X64.jleRel32 3)
                    Instr(X64.movRegReg allocPtrReg Reg.RCX)
                    Context.syncAllocPtr
                    Instr(X64.pop Reg.RCX)
                    Instr(X64.movImm64 Reg.RAX (uint64 icDataAddr))
                    Instr(X64.push Reg.RAX)
                    Instr(X64.movImm64 Reg.RAX (uint64 propHash))
                    Instr(X64.push Reg.RAX)
                    Instr(X64.push Reg.RCX)
                    if icSlowPathAddr <> 0L then CallAddr icSlowPathAddr
                    else Instr(X64.movImm64 Reg.RAX 0UL)
                    Instr(X64.addImmBest Reg.RSP 24)
                    // Reload R12 from context[0] — IC slow path may advance it
                    Context.reloadAllocPtr
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 7)
                    Instr(X64.subImmBest Reg.RDX 7)
                ])
            (il "ic_sentinel_chk", Br(Cond.CZero Reg.RDX, il "ic_accessor", il "ic_miss_normal"))
            (il "ic_accessor", seqList [
                    loadContextField Reg.RDX Context.ProxyTarget
                    Instr(X64.testRegReg Reg.RDX Reg.RDX)
                ])
            (il "ic_proxy_chk", Br(Cond.CNotZero(Reg.RDX), il "ic_proxy_get", il "ic_accessor_normal"))
            (il "ic_proxy_get", seqList (
                [
                    loadContextField Reg.RAX Context.AllocPtr
                    Instr(X64.movImm64 Reg.RCX (uint64 (4L ||| (0x42L <<< 8) ||| (3L <<< 16))))
                    Instr(movMemReg32 Reg.RAX Reg.RCX)
                    Instr(X64.movImm64 Reg.RCX 0UL)
                    Instr(movMemDisp8Reg32 Reg.RAX 4y Reg.RCX)
                    loadContextField Reg.RCX Context.ProxyTarget
                    Instr(movMemDisp8Reg32 Reg.RAX 8y Reg.RCX)
                    loadContextField Reg.RCX Context.ProxyPropKey
                    Instr(movMemDisp8Reg32 Reg.RAX 12y Reg.RCX)
                    loadContextField Reg.RCX Context.ProxyReceiver
                    Instr(movMemDisp8Reg32 Reg.RAX 16y Reg.RCX)
                    Heap.subBase Reg.RAX
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    loadContextField Reg.RAX Context.AllocPtr
                    Instr(X64.addImmBest Reg.RAX 24)
                    storeContextField Context.AllocPtr Reg.RAX
                    Instr(X64.movRegReg allocPtrReg Reg.RAX)
                    Instr(X64.movImm64 Reg.RCX 0UL)
                    storeContextField Context.ProxyTarget Reg.RCX
                    loadContextField Reg.RAX Context.AccessorGetterFn
                    loadContextField Reg.RCX Context.AccessorThisObj
                    Instr(X64.push Reg.RDX)
                    Instr(X64.push Reg.RCX)
                    Instr(X64.push Reg.RAX)
                    if fnApplyAddr <> 0L then CallAddr fnApplyAddr
                    else Instr(X64.movImm64 Reg.RAX 3UL)
                    Instr(X64.addImmBest Reg.RSP 24)
                    Instr(X64.movRegReg Reg.RCX Reg.RAX)
                ] @ restoreInstrs @ [
                    Context.reloadAllocPtr
                    Instr(X64.movRegReg Reg.RAX Reg.RCX)
                    storeTo ctx loc
                    Goto (il "ic_done")
                ]))
            (il "ic_accessor_normal", seqList (
                [
                    loadContextField Reg.RAX Context.AccessorGetterFn
                    loadContextField Reg.RCX Context.AccessorThisObj
                    Instr(X64.movImm64 Reg.RDX 3UL)
                    Instr(X64.push Reg.RDX)
                    Instr(X64.push Reg.RCX)
                    Instr(X64.push Reg.RAX)
                    if fnApplyAddr <> 0L then CallAddr fnApplyAddr
                    else Instr(X64.movImm64 Reg.RAX 3UL)
                    Instr(X64.addImmBest Reg.RSP 24)
                    Instr(X64.movRegReg Reg.RCX Reg.RAX)
                ] @ restoreInstrs @ [
                    Context.reloadAllocPtr
                    Instr(X64.movRegReg Reg.RAX Reg.RCX)
                    storeTo ctx loc
                    Goto (il "ic_done")
                ]))
            (il "ic_miss_normal", seqList (
                [
                    Instr(X64.movRegReg Reg.RCX Reg.RAX)
                ] @ restoreInstrs @ [
                    Context.reloadAllocPtr
                    Instr(X64.movRegReg Reg.RAX Reg.RCX)
                    storeTo ctx loc
                    Goto (il "ic_done")
                ]))
            (il "ic_done", Instr([| 0x90uy |]))
        ]
        let _ = jitLowerS cfg curBlock icS
        cfg.Labels.[jitScopedLabelKey (il "ic_done")]
    else
        // Polymorphic IC — build S tree with unique labels, convert via jitLowerS
        let picId = guardLabelCounter
        guardLabelCounter <- guardLabelCounter + 1
        let pl name = sprintf "%s_%d" name picId
        let picRegsToSave = allocatableRegs
        let picSaveInstrs = picRegsToSave |> List.map (fun reg -> Instr(X64.push reg))
        let picRestoreInstrs = picRegsToSave |> List.rev |> List.map (fun reg -> Instr(X64.pop reg))
        let picValidityCellBaseOff = 144
        let picS = LabelBlock [
            (pl "pic_start", seqList (
                picSaveInstrs @ [
                loadAtom ctx obj
                Instr(X64.movRegReg Reg.RDX Reg.RAX)
                Instr(andImmBest Reg.RDX 7)
            ]))
            (pl "pic_guard", Br(Cond.CNotZero(Reg.RDX), pl "pic_undef", pl "pic_fast"))
            (pl "pic_undef", seqList [
                Instr(X64.movRegReg Reg.RCX Reg.RDX)
                Instr(andImmBest Reg.RCX -2)
                Instr(X64.subImmBest Reg.RCX 2)
            ])
            (pl "pic_null_chk", Br(Cond.CZero Reg.RCX, pl "pic_throw_te", pl "pic_ret_undef"))
            (pl "pic_throw_te", seqList [
                Instr(X64.movImm64 Reg.RCX (uint64 propHash))
                Instr(X64.movImm64 Reg.RDX typeErrorDiagPropHashAddr)
                Instr(movMemReg Reg.RDX Reg.RCX)
                Instr(X64.movImm64 Reg.RDX typeErrorDiagReasonAddr)
                Instr(X64.movImm64 Reg.RCX 1UL)
                Instr(movMemReg Reg.RDX Reg.RCX)
                Instr(X64.movImm64 Reg.RDX typeErrorDiagAuxAddr)
                Instr(movMemReg Reg.RDX Reg.RAX)
                Instr(X64.push Reg.RAX)
                if typeErrorThrowAddr <> 0L then CallAddr typeErrorThrowAddr
                else Instr(X64.movImm32 Reg.RAX 3u)
            ])
            (pl "pic_abort_fb", seqList (
                [Instr(X64.addImmBest Reg.RSP 8)
                 Instr(X64.movImm64 Reg.RCX 3UL)
                ] @ picRestoreInstrs @ [
                 Instr(X64.movRegReg Reg.RAX Reg.RCX)
                 storeTo ctx loc
                 Goto (pl "pic_done")
                ]))
            (pl "pic_ret_undef", seqList [
                Instr(X64.push Reg.RAX)
                Goto (pl "pic_miss")
            ])
            (pl "pic_fast", seqList [
                Instr(X64.push Reg.RAX)
                Heap.absFromOffset Reg.RAX Reg.RAX
                Instr(icLoadShapeRax())
                Instr(X64.movImm64 Reg.R8 (uint64 icDataAddr))
                Instr(icLoadR9FromR8())
                Goto (pl "pic_chk0")
            ])
            (pl "pic_chk0", seqList [
                Instr(icLoadEdxFromR8Disp8 8y)
                Instr(X64.cmpRegReg Reg.RCX Reg.RDX)
                Br(Cond.CEqual(Reg.RCX, Reg.RDX), pl "pic_hit0", pl "pic_chk1")
            ])
            (pl "pic_hit0", seqList [
                    Instr(icLoadR11FromR8Disp8 16y)
                    Instr(icLoadEdxFromR8Disp8 20y)
                    Br(Cond.CNotZero Reg.RDX, pl "pic_chkcell", pl "pic_own0")
                ])
            (pl "pic_own0", seqList (
                [ Instr(X64.pop Reg.RAX); Heap.absFromOffset Reg.RAX Reg.RAX
                  Instr(movReg32MemSib Reg.RAX Reg.RAX Reg.R11); Instr(X64.movRegReg Reg.RCX Reg.RAX)
                ] @ picRestoreInstrs @ [
                    Instr(X64.movRegReg Reg.RAX Reg.RCX); storeTo ctx loc
                    Goto (pl "pic_done") ]))
            (pl "pic_chk1", seqList [
                Instr(X64.movImm64 Reg.RDX 2UL); Instr(X64.cmpRegReg Reg.R9 Reg.RDX)
                Br(Cond.CLess(Reg.R9, Reg.RDX), pl "pic_miss", pl "pic_chk1l") ])
            (pl "pic_chk1l", seqList [
                Instr(icLoadEdxFromR8Disp8 24y); Instr(X64.cmpRegReg Reg.RCX Reg.RDX)
                Br(Cond.CEqual(Reg.RCX, Reg.RDX), pl "pic_hit1", pl "pic_chk2") ])
            (pl "pic_hit1", seqList [
                    Instr(icLoadR11FromR8Disp8 32y); Instr(icLoadEdxFromR8Disp8 36y)
                    Br(Cond.CNotZero Reg.RDX, pl "pic_chkcell", pl "pic_own1") ])
            (pl "pic_own1", seqList (
                [ Instr(X64.pop Reg.RAX); Heap.absFromOffset Reg.RAX Reg.RAX
                  Instr(movReg32MemSib Reg.RAX Reg.RAX Reg.R11); Instr(X64.movRegReg Reg.RCX Reg.RAX)
                ] @ picRestoreInstrs @ [
                    Instr(X64.movRegReg Reg.RAX Reg.RCX); storeTo ctx loc
                    Goto (pl "pic_done") ]))
            (pl "pic_chk2", seqList [
                Instr(X64.movImm64 Reg.RDX 3UL); Instr(X64.cmpRegReg Reg.R9 Reg.RDX)
                Br(Cond.CLess(Reg.R9, Reg.RDX), pl "pic_miss", pl "pic_chk2l") ])
            (pl "pic_chk2l", seqList [
                Instr(icLoadEdxFromR8Disp8 40y); Instr(X64.cmpRegReg Reg.RCX Reg.RDX)
                Br(Cond.CEqual(Reg.RCX, Reg.RDX), pl "pic_hit2", pl "pic_chk3") ])
            (pl "pic_hit2", seqList [
                    Instr(icLoadR11FromR8Disp8 48y); Instr(icLoadEdxFromR8Disp8 52y)
                    Br(Cond.CNotZero Reg.RDX, pl "pic_chkcell", pl "pic_own2") ])
            (pl "pic_own2", seqList (
                [ Instr(X64.pop Reg.RAX); Heap.absFromOffset Reg.RAX Reg.RAX
                  Instr(movReg32MemSib Reg.RAX Reg.RAX Reg.R11); Instr(X64.movRegReg Reg.RCX Reg.RAX)
                ] @ picRestoreInstrs @ [
                    Instr(X64.movRegReg Reg.RAX Reg.RCX); storeTo ctx loc
                    Goto (pl "pic_done") ]))
            (pl "pic_chk3", seqList [
                Instr(X64.movImm64 Reg.RDX 4UL); Instr(X64.cmpRegReg Reg.R9 Reg.RDX)
                Br(Cond.CLess(Reg.R9, Reg.RDX), pl "pic_miss", pl "pic_chk3l") ])
            (pl "pic_chk3l", seqList [
                Instr(icLoadEdxFromR8Disp8 56y); Instr(X64.cmpRegReg Reg.RCX Reg.RDX)
                Br(Cond.CEqual(Reg.RCX, Reg.RDX), pl "pic_hit3", pl "pic_miss") ])
            (pl "pic_hit3", seqList [
                    Instr(icLoadR11FromR8Disp8 64y); Instr(icLoadEdxFromR8Disp8 68y)
                    Br(Cond.CNotZero Reg.RDX, pl "pic_chkcell", pl "pic_own3") ])
            (pl "pic_own3", seqList (
                [ Instr(X64.pop Reg.RAX); Heap.absFromOffset Reg.RAX Reg.RAX
                  Instr(movReg32MemSib Reg.RAX Reg.RAX Reg.R11); Instr(X64.movRegReg Reg.RCX Reg.RAX)
                ] @ picRestoreInstrs @ [
                    Instr(X64.movRegReg Reg.RAX Reg.RCX); storeTo ctx loc
                    Goto (pl "pic_done") ]))
            (pl "pic_chkcell", seqList [
                    loadContextField Reg.R9 picValidityCellBaseOff
                    Instr(movReg32MemSib Reg.R9 Reg.R9 Reg.RDX)
                    Br(Cond.CZero Reg.R9, pl "pic_miss", pl "pic_hitcache") ])
            (pl "pic_hitcache", seqList (
                [ Instr(X64.pop Reg.RAX); Instr(X64.movRegReg Reg.RAX Reg.R11)
                  Instr(X64.movRegReg Reg.RCX Reg.RAX)
                ] @ picRestoreInstrs @ [
                    Instr(X64.movRegReg Reg.RAX Reg.RCX); storeTo ctx loc
                    Goto (pl "pic_done") ]))
            (pl "pic_miss", seqList (
                [ Instr(X64.pop Reg.RCX)
                  // Use MAX(R12, context[0]) — CPS builtins may advance context[0] without updating R12
                  Instr(X64.push Reg.RCX)
                  loadContextField Reg.RCX Context.AllocPtr
                  Instr(X64.cmpRegReg Reg.RCX allocPtrReg)
                  Instr(X64.jleRel32 3)
                  Instr(X64.movRegReg allocPtrReg Reg.RCX)
                  Context.syncAllocPtr
                  Instr(X64.pop Reg.RCX)
                  Instr(X64.movImm64 Reg.RAX (uint64 icDataAddr)); Instr(X64.push Reg.RAX)
                  Instr(X64.movImm64 Reg.RAX (uint64 propHash)); Instr(X64.push Reg.RAX)
                  Instr(X64.push Reg.RCX)
                  if polyICSlowPathAddr <> 0L then CallAddr polyICSlowPathAddr
                  elif icSlowPathAddr <> 0L then CallAddr icSlowPathAddr
                  else Instr(X64.movImm64 Reg.RAX 0UL)
                  Instr(X64.addImmBest Reg.RSP 24)
                  Instr(X64.movRegReg Reg.RCX Reg.RAX)
                ] @ picRestoreInstrs @ [
                    Context.reloadAllocPtr
                    Instr(X64.movRegReg Reg.RAX Reg.RCX); storeTo ctx loc
                    Goto (pl "pic_done") ]))
            (pl "pic_done", Instr([| 0x90uy |]))
        ]
        let _ = jitLowerS cfg curBlock picS
        cfg.Labels.[jitScopedLabelKey (pl "pic_done")]

/// JIT compile LowIR to JitCfg blocks — mirrors compile but emits directly.
/// LetICGet is extracted to jitCompileICGet to reduce stack frame size.
type private JitCompileWorkItem =
    | CompileExpr of int * Expr * (int -> unit)
    | DeliverCont of (int -> unit) * int

let private jitCompile (ctx: AllocCtx) (builtins: BuiltinRegistry) (cfg: JitCfg) (block: int) (expr: Expr) : int =
    let work = System.Collections.Generic.Stack<JitCompileWorkItem>()
    let mutable result = 0
    let push block expr cont = work.Push(CompileExpr(block, expr, cont))
    let deliver cont nextBlock = work.Push(DeliverCont(cont, nextBlock))
    let pushProtected block expr cont =
        let unprotect = protectCurrentlyAllocated ctx
        push block expr (fun nextBlock ->
            unprotect()
            cont nextBlock)

    push block expr (fun nextBlock -> result <- nextBlock)

    while work.Count > 0 do
        match work.Pop() with
        | DeliverCont(cont, nextBlock) ->
            cont nextBlock

        | CompileExpr(block, expr, itemCont) ->
            let mutable iterBlock = block
            let mutable iterExpr = expr
            let mutable iterating = true
            while iterating do
                let (curBlock, terminal) = jitCompileLinear ctx builtins cfg iterBlock iterExpr
                let emitBranchChain firstTest firstThen firstElse =
                    let cases = ResizeArray<_>()
                    cases.Add((0, firstTest, firstThen))
                    let mutable curElse = firstElse
                    let mutable flattening = true
                    while flattening do
                        match tryBranchFromExpr ctx curElse with
                        | Some(test, thn, els) ->
                            cases.Add((cases.Count, test, thn))
                            curElse <- els
                        | None ->
                            flattening <- false
                    let checkBlocks = Array.init cases.Count (fun _ -> jitNewBlock cfg)
                    let thenBlocks = Array.init cases.Count (fun _ -> jitNewBlock cfg)
                    let elseBlock = jitNewBlock cfg
                    let doneBlock = jitNewBlock cfg
                    if cfg.Blocks.[curBlock].Term.IsNone then
                        jitTerm cfg curBlock (CJmp checkBlocks.[0])
                    for i = 0 to cases.Count - 1 do
                        let (_, test, _) = cases.[i]
                        let nextCheck = if i < cases.Count - 1 then checkBlocks.[i + 1] else elseBlock
                        jitEmitBranchTest ctx cfg checkBlocks.[i] test thenBlocks.[i] nextCheck
                    let rec enqueueThen i =
                        if i >= cases.Count then
                            pushProtected elseBlock curElse (fun elseCont ->
                                if cfg.Blocks.[elseCont].Term.IsNone then
                                    jitTerm cfg elseCont (CJmp doneBlock)
                                deliver itemCont doneBlock)
                        else
                            let (_, _, thn) = cases.[i]
                            pushProtected thenBlocks.[i] thn (fun cont ->
                                if cfg.Blocks.[cont].Term.IsNone then
                                    jitTerm cfg cont (CJmp doneBlock)
                                enqueueThen (i + 1))
                    enqueueThen 0
                    iterating <- false

                match terminal with
                | TerminalBranch(test, thenBranch, elseBranch) ->
                    emitBranchChain test thenBranch elseBranch

                | TerminalExpr(Return(atom)) ->
                    if ctx.IsMainEntry then
                        jitFlattenS cfg curBlock (loadAtom ctx atom) |> ignore
                        jitEmit cfg curBlock (CRaw (X64.movRegReg Reg.RCX Reg.RAX))
                        jitFlattenS cfg curBlock (restoreEntryExnChain ctx) |> ignore
                        jitFlattenS cfg curBlock (Context.syncAllocPtr) |> ignore
                        jitEmit cfg curBlock (CRaw (X64.movRegReg Reg.RAX Reg.RCX))
                        jitFlattenS cfg curBlock (Frame.restoreManagedPreservedFrom framePtr) |> ignore
                        jitFlattenS cfg curBlock Frame.leave |> ignore
                        jitTerm cfg curBlock CRet
                    else
                        jitFlattenS cfg curBlock (loadAtom ctx atom) |> ignore
                        jitFlattenS cfg curBlock (restoreEntryExnChain ctx) |> ignore
                        jitFlattenS cfg curBlock Frame.leave |> ignore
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
                        for (_, paramVregs, _) in blocks do
                            for vr in paramVregs do
                                allocate ctx vr |> ignore
                        let firstName =
                            match blocks with
                            | (name, _, _) :: _ -> name
                            | [] -> ""
                        let inlineFirst =
                            inlineUnreferencedMultiLabelEntryEnabled()
                            && cfg.Blocks.[curBlock].Term.IsNone
                            && labelRefCount ctx firstName = 0
                        let labelBlocks =
                            blocks
                            |> List.mapi (fun i (name, _, _) ->
                                if i = 0 && inlineFirst then
                                    curBlock
                                else
                                    jitLabel cfg (jitScopedLabelKey name))
                            |> List.toArray
                        if not inlineFirst && cfg.Blocks.[curBlock].Term.IsNone then
                            jitTerm cfg curBlock (CJmp labelBlocks.[0])
                        let continuation = ref (jitNewBlock cfg)
                        let rec enqueueBlock i =
                            if i >= blocks.Length then
                                deliver itemCont !continuation
                            else
                                let (_, paramVregs, body) = blocks.[i]
                                let blockIdx = labelBlocks.[i]
                                initializeLabelParamRootKinds ctx paramVregs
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

                | TerminalExpr(CaseJsBool(cond, thenBranch, elseBranch)) ->
                    emitBranchChain (BranchJsBool cond) thenBranch elseBranch
                | TerminalExpr(CaseRawBool(cond, thenBranch, elseBranch)) ->
                    emitBranchChain (BranchRawBool cond) thenBranch elseBranch

                | TerminalExpr(PushCatchFrame(ctxAddr, handlerLabel, body, afterBody)) ->
                    let exnChainOffset = Context.ExceptionHandlerChain
                    let bodyLocalLabels = collectLabelsInExpr body
                    let bodyWithPop = ensurePopCatchOnNormalExit bodyLocalLabels body
                    let bodyBlock = jitNewBlock cfg
                    let popBlock = jitNewBlock cfg
                    let handlerBlock = jitLabel cfg handlerLabel
                    let afterBlock = jitNewBlock cfg
                    for s in pushCatchSavedRegs ctx do jitFlattenS cfg curBlock s |> ignore
                    jitEmit cfg curBlock (CRaw (X64.subImmBest Reg.RSP CatchFrame.size))
                    jitFlattenS cfg curBlock (loadContextField Reg.RDX exnChainOffset) |> ignore
                    jitEmit cfg curBlock (CRaw (movMemReg Reg.RSP Reg.RDX))
                    jitEmit cfg curBlock (CLeaLabel(Reg.RCX, handlerBlock))
                    jitEmit cfg curBlock (CRaw (CatchFrame.storeAtStackTopBytes CatchFrame.handlerSlot Reg.RCX))
                    jitEmit cfg curBlock (CRaw (CatchFrame.storeAtStackTopBytes CatchFrame.savedFramePtrSlot framePtr))
                    jitFlattenS cfg curBlock (storeContextField exnChainOffset Reg.RSP) |> ignore
                    jitTerm cfg curBlock (CJmp bodyBlock)
                    pushProtected bodyBlock bodyWithPop (fun bodyCont ->
                        if cfg.Blocks.[bodyCont].Term.IsNone then
                            jitTerm cfg bodyCont (CJmp popBlock)
                        jitEmit cfg popBlock (CRaw (movRegMem Reg.RDX Reg.RSP))
                        jitFlattenS cfg popBlock (storeContextField exnChainOffset Reg.RDX) |> ignore
                        jitEmit cfg popBlock (CRaw (X64.addImmBest Reg.RSP CatchFrame.size))
                        for s in unlinkCatchRootFrame do jitFlattenS cfg popBlock s |> ignore
                        jitEmit cfg popBlock (CRaw (X64.addImmBest Reg.RSP catchSavedRegsBytes))
                        jitTerm cfg popBlock (CJmp afterBlock)
                        jitEmit cfg handlerBlock (CRaw (movRegMem Reg.RDX Reg.RSP))
                        jitFlattenS cfg handlerBlock (storeContextField exnChainOffset Reg.RDX) |> ignore
                        jitEmit cfg handlerBlock (CRaw (X64.addImmBest Reg.RSP CatchFrame.size))
                        for s in unlinkCatchRootFrame do jitFlattenS cfg handlerBlock s |> ignore
                        for reg in List.rev allocatableRegs do jitEmit cfg handlerBlock (CRaw (X64.pop reg))
                        pushProtected handlerBlock afterBody (fun handlerCont ->
                            if cfg.Blocks.[handlerCont].Term.IsNone then
                                jitTerm cfg handlerCont (CJmp afterBlock)
                            deliver itemCont afterBlock))
                    iterating <- false

                | TerminalExpr(PushCatch(handlerLabel, body)) ->
                    let exnChainOffset = Context.ExceptionHandlerChain
                    let bodyBlock = jitNewBlock cfg
                    let stubBlock = jitNewBlock cfg
                    for s in pushCatchSavedRegs ctx do jitFlattenS cfg curBlock s |> ignore
                    jitEmit cfg curBlock (CRaw (X64.subImmBest Reg.RSP CatchFrame.size))
                    jitFlattenS cfg curBlock (loadContextField Reg.RDX exnChainOffset) |> ignore
                    jitEmit cfg curBlock (CRaw (movMemReg Reg.RSP Reg.RDX))
                    jitEmit cfg curBlock (CLeaLabel(Reg.RCX, stubBlock))
                    jitEmit cfg curBlock (CRaw (CatchFrame.storeAtStackTopBytes CatchFrame.handlerSlot Reg.RCX))
                    jitEmit cfg curBlock (CRaw (CatchFrame.storeAtStackTopBytes CatchFrame.savedFramePtrSlot framePtr))
                    jitFlattenS cfg curBlock (storeContextField exnChainOffset Reg.RSP) |> ignore
                    jitTerm cfg curBlock (CJmp bodyBlock)
                    pushProtected bodyBlock body (fun bodyCont ->
                        jitEmit cfg stubBlock (CRaw (X64.addImmBest Reg.RSP CatchFrame.size))
                        for s in unlinkCatchRootFrame do jitFlattenS cfg stubBlock s |> ignore
                        for reg in List.rev allocatableRegs do jitEmit cfg stubBlock (CRaw (X64.pop reg))
                        let handlerBlockIdx = jitLabel cfg (jitScopedLabelKey handlerLabel)
                        jitTerm cfg stubBlock (CJmp handlerBlockIdx)
                        deliver itemCont bodyCont)
                    iterating <- false

                | TerminalExpr(ThrowWithUnwind(ctxAddr, value)) ->
                    twuSiteCounter <- twuSiteCounter + 1
                    let siteId = twuSiteCounter
                    let exnChainOffset = Context.ExceptionHandlerChain
                    let twuCountAddr = uint64 (int64 throwWithUnwindCountPtr)
                    let twuValueAddr = uint64 (int64 throwWithUnwindCountPtr + 8L)
                    let twuSiteIdAddr = uint64 (int64 throwWithUnwindCountPtr + 24L)
                    jitFlattenS cfg curBlock (loadAtom ctx value) |> ignore
                    jitEmit cfg curBlock (CRaw (X64.push Reg.RCX))
                    jitEmit cfg curBlock (CRaw (X64.movImm64 Reg.RCX twuCountAddr))
                    jitEmit cfg curBlock (CRaw [| 0xF0uy; 0x48uy; 0xFFuy; 0x01uy |])
                    jitEmit cfg curBlock (CRaw (X64.movImm64 Reg.RCX twuValueAddr))
                    jitEmit cfg curBlock (CRaw (movMemReg Reg.RCX Reg.RAX))
                    jitEmit cfg curBlock (CRaw (X64.movImm64 Reg.RCX twuSiteIdAddr))
                    jitEmit cfg curBlock (CRaw (X64.push Reg.RDX))
                    jitEmit cfg curBlock (CRaw (X64.movImm64 Reg.RDX (uint64 siteId)))
                    jitEmit cfg curBlock (CRaw (movMemReg Reg.RCX Reg.RDX))
                    jitEmit cfg curBlock (CRaw (X64.pop Reg.RDX))
                    jitEmit cfg curBlock (CRaw (X64.pop Reg.RCX))
                    jitEmit cfg curBlock (CRaw (X64.push Reg.RAX))
                    jitFlattenS cfg curBlock (loadContextField Reg.RDX exnChainOffset) |> ignore
                    let twuChainAddr = uint64 (int64 throwWithUnwindCountPtr + 32L)
                    jitEmit cfg curBlock (CRaw (X64.push Reg.RCX))
                    jitEmit cfg curBlock (CRaw (X64.movImm64 Reg.RCX twuChainAddr))
                    jitEmit cfg curBlock (CRaw (movMemReg Reg.RCX Reg.RDX))
                    jitEmit cfg curBlock (CRaw (X64.pop Reg.RCX))
                    jitEmit cfg curBlock (CRaw (testRegReg Reg.RDX Reg.RDX))
                    let abortBlock = jitNewBlock cfg
                    let unwindBlock = jitNewBlock cfg
                    jitTerm cfg curBlock (CJcc(Cond.CZero Reg.RDX, abortBlock, unwindBlock))
                    jitEmit cfg unwindBlock (CRaw (CatchFrame.loadFromBytes Reg.R8 Reg.RDX CatchFrame.handlerSlot))
                    jitEmit cfg unwindBlock (CRaw (CatchFrame.loadFromBytes framePtr Reg.RDX CatchFrame.savedFramePtrSlot))
                    jitEmit cfg unwindBlock (CRaw (movRegMem Reg.R9 Reg.RDX))
                    jitFlattenS cfg unwindBlock (storeContextField exnChainOffset Reg.R9) |> ignore
                    jitEmit cfg unwindBlock (CRaw (X64.pop Reg.RAX))
                    jitFlattenS cfg unwindBlock (storeContextField Context.ExceptionValue Reg.RAX) |> ignore
                    jitEmit cfg unwindBlock (CRaw (X64.movRegReg Reg.RSP Reg.RDX))
                    jitEmit cfg unwindBlock (CRaw (jmpReg Reg.R8))
                    jitTerm cfg unwindBlock CRet
                    let twuAbortAddr = uint64 (int64 throwWithUnwindCountPtr + 40L)
                    jitEmit cfg abortBlock (CRaw (X64.push Reg.RCX))
                    jitEmit cfg abortBlock (CRaw (X64.movImm64 Reg.RCX twuAbortAddr))
                    jitEmit cfg abortBlock (CRaw [| 0xF0uy; 0x48uy; 0xFFuy; 0x01uy |])
                    jitEmit cfg abortBlock (CRaw (X64.pop Reg.RCX))
                    jitEmit cfg abortBlock (CRaw (X64.pop Reg.RAX))
                    jitFlattenS cfg abortBlock (storeContextField Context.ExceptionValue Reg.RAX) |> ignore
                    jitFlattenS cfg abortBlock (restoreEntryExnChain ctx) |> ignore
                    jitFlattenS cfg abortBlock (loadContextField Reg.RDI Context.EntryRBP) |> ignore
                    jitFlattenS cfg abortBlock (Context.syncAllocPtr) |> ignore
                    jitEmit cfg abortBlock (CRaw (testRegReg Reg.RDI Reg.RDI))
                    let abortEntryBlock = jitNewBlock cfg
                    let abortNoEntryBlock = jitNewBlock cfg
                    jitTerm cfg abortBlock (CJcc(Cond.CZero Reg.RDI, abortNoEntryBlock, abortEntryBlock))
                    jitFlattenS cfg abortEntryBlock (Frame.restoreManagedPreservedFrom Reg.RDI) |> ignore
                    jitEmit cfg abortEntryBlock (CRaw (X64.movRegReg Reg.RSP Reg.RDI))
                    jitEmit cfg abortEntryBlock (CRaw (X64.pop framePtr))
                    jitTerm cfg abortEntryBlock CRet
                    jitFlattenS cfg abortNoEntryBlock Frame.leave |> ignore
                    jitTerm cfg abortNoEntryBlock CRet
                    deliver itemCont (jitNewBlock cfg)
                    iterating <- false

                | TerminalExpr(LetICGet(vr, obj, propHash, icDataAddr, body)) ->
                    icGetCounter <- icGetCounter + 1
                    icPropHashes.[icDataAddr] <- propHash
                    let loc = allocate ctx vr
                    ctx.RootKinds.[vr] <- true
                    let icRootFrame = if disableICGetForDebug then None else icGetRootFrame ctx vr obj body
                    let icEntryBlock = jitFlattenS cfg curBlock (enterICGetRootFrame icRootFrame)
                    let icDoneBlock = jitCompileICGet ctx builtins cfg icEntryBlock loc obj propHash icDataAddr
                    let icDoneBlock = jitFlattenS cfg icDoneBlock (leaveICGetRootFrame icRootFrame loc)
                    iterBlock <- icDoneBlock
                    iterExpr <- body

                | TerminalExpr(Loop(_, _, _, _, _)) ->
                    failwith "Loop construct not yet implemented"

                | other ->
                    failwithf "jitCompile: unexpected terminal node: %A" other
    result


let compileProgramToBytesWithLabels (backend: IBackend) (builtins: BuiltinRegistry) (prog: Program) (jsCallConvention: bool) : byte[] * AddrPatch list * Map<string, int> =
    let swTotal = System.Diagnostics.Stopwatch.StartNew()
    let prog = LowIR.normalizeSemanticBuiltinProgram prog
    // Before join arguments become assignments: the address classification wants
    // join parameters as parameters.
    let prog = rematerializeAddressesAcrossSafepoints builtins (inferFunctionMaySafepoints builtins prog) prog
    let knownRefs = computeKnownRefVRegs prog
    let prog = prog |> LowIR.lowerProgramGotoArgsToAssignments
    let functionRootInfo = inferFunctionRootInfo knownRefs prog jsCallConvention
    let functionMaySafepoints = inferFunctionMaySafepoints builtins prog
    // In a JS-convention program (QuoteLang runtime modules, HL-compiled JS) the
    // parameters of an ordinary function are roots by convention; those of a
    // direct-call function (a lambda-lifted local function: environment first) are
    // roots only by use, so those functions are linted too.
    if rawPtrLintMode.Value <> 0 then
        for f in prog.Functions do
            if not jsCallConvention || f.DirectCallAbi then
                lintUnrootedValuesInBody builtins functionMaySafepoints f.Name f.Params
                    (Map.tryFind f.Name functionRootInfo.FunctionParamRoots |> Option.defaultValue [||])
                    (Map.tryFind f.Name functionRootInfo.FunctionVRegRoots |> Option.defaultValue Set.empty)
                    f.Body
        if not jsCallConvention then
            lintUnrootedValuesInBody builtins functionMaySafepoints "<main>" 0 [||] functionRootInfo.MainVRegRoots prog.Main
    let traceCodegenFuncs =
        match System.Environment.GetEnvironmentVariable("JS_CODEGEN_FUNC_TRACE") with
        | "1" | "true" | "TRUE" | "True" -> true
        | _ -> false
    let codegenPhaseTrace =
        match System.Environment.GetEnvironmentVariable("JS_CODEGEN_PHASE_TRACE") with
        | "1" | "true" | "TRUE" | "True" -> true
        | _ -> false
    let codegenPhaseTraceThresholdMs =
        match System.Int64.TryParse(System.Environment.GetEnvironmentVariable("JS_CODEGEN_PHASE_TRACE_MS")) with
        | true, value when value >= 0L -> value
        | _ -> 500L
    let directRegCallAbiFunctions = directRegCallAbiFunctionsForProgram prog
    let cfg =
        { Blocks = ResizeArray<CBlock>()
          Labels = System.Collections.Generic.Dictionary<string, int>()
          RootLabels = System.Collections.Generic.HashSet<string>()
          GcTrampolineHelper = None }

    // Pre-allocate entry blocks for main + all functions
    let _ = jitRootLabel cfg "<main>"

    // Deduplicate functions (keep last definition)
    let dedupedFuncs =
        let seen = System.Collections.Generic.Dictionary<string, int>()
        let funcs = prog.Functions |> List.toArray
        for i = 0 to funcs.Length - 1 do
            seen.[funcs.[i].Name] <- i
        let uniqueIndices = seen.Values |> Seq.toArray |> Array.sort
        uniqueIndices |> Array.map (fun i -> funcs.[i]) |> Array.toList

    for func in dedupedFuncs do
        jitRootLabel cfg func.Name |> ignore

    // Compile each function
    let swFuncs = System.Diagnostics.Stopwatch.StartNew()
    writeCpsEntryTraceMap dedupedFuncs
    let totalFuncs = dedupedFuncs.Length
    for fi = 0 to totalFuncs - 1 do
        if fi > 0 && fi % 100 = 0 then
            eprintfn "[jit-codegen-funcs] %d/%d (%dms)" fi totalFuncs swFuncs.ElapsedMilliseconds
        let func = dedupedFuncs.[fi]
        if traceCodegenFuncs then
            eprintfn "[jit-codegen-func-start] %d/%d '%s'" (fi + 1) totalFuncs func.Name
        let swFuncTotal = System.Diagnostics.Stopwatch.StartNew()
        let markFunc () = swFuncTotal.ElapsedMilliseconds
        currentRootTraceFilter <- System.Environment.GetEnvironmentVariable("JS_GC_ROOT_TRACE_FUNC") |> Option.ofObj
        currentCompileFuncName <- func.Name
        match System.Environment.GetEnvironmentVariable("JS_DEBUG_LOWIR_FUNC") with
        | null | "" -> ()
        | target when func.Name.Contains target ->
            match System.Environment.GetEnvironmentVariable("JS_DEBUG_LOWIR_FILE") with
            | null | "" ->
                eprintfn "[lowir-dump] func=%s params=%d this=%b env=%b directAbi=%b body=%A"
                    func.Name func.Params func.ThisParam func.EnvParam func.DirectCallAbi func.Body
            | path ->
                System.IO.File.WriteAllText(
                    path,
                    sprintf "[lowir-dump] func=%s params=%d this=%b env=%b directAbi=%b\n%A\n"
                        func.Name func.Params func.ThisParam func.EnvParam func.DirectCallAbi func.Body)
        | _ -> ()
        let twuBefore = twuSiteCounter
        let initialStackOffset = Frame.firstInternalSpillSlot
        let exnChainSlot = exnChainSlotFor initialStackOffset func.Body
        let tExn = markFunc ()
        let labelLiveIns = computeLabelLiveIns func.Body
        let tLabelLiveIns = markFunc ()
        let vregBindCounts = computeVRegBindCounts func.Body
        let tBindCounts = markFunc ()
        let labelRefCounts = computeLabelRefCounts func.Body
        let tLabelRefs = markFunc ()
        let allocSafepointRoots = computeAllocSafepointRootsWithLabelLiveIns labelLiveIns func.Body
        let tAllocRoots = markFunc ()
        let jsCallSafepointRoots = computeCallSafepointRootsWithLabelLiveIns builtins labelLiveIns func.Body
        let tCallRoots = markFunc ()
        let ctx = {
            FreeRegs = allocatableRegs
            FreeStackSlots = []
            VRegLoc = System.Collections.Generic.Dictionary()
            VRegBindCounts = vregBindCounts
            RootKinds = System.Collections.Generic.Dictionary()
            KnownAllocPtrs = System.Collections.Generic.HashSet()
            KnownFreshHeapRefs = System.Collections.Generic.HashSet()
            GcHomes = System.Collections.Generic.Dictionary()
            ReleaseProtected = System.Collections.Generic.HashSet()
            LabelLiveIns = labelLiveIns
            FreeVRegsCache = emptyFreeVRegsCache()
            VRegRootFacts =
                Map.tryFind func.Name functionRootInfo.FunctionVRegRoots
                |> Option.defaultValue Set.empty
            KnownRefVRegs = knownRefsOf knownRefs func.Name
            LabelRefCounts = labelRefCounts
            FunctionReturnRoots = functionRootInfo.FunctionReturnRoots
            FunctionParamRoots = functionRootInfo.FunctionParamRoots
            FunctionMaySafepoints = functionMaySafepoints
            DirectRegCallAbiFunctions = directRegCallAbiFunctions
            AllocSafepointRoots = allocSafepointRoots
            NextAllocSafepoint = 0
            JsCallSafepointRoots = jsCallSafepointRoots
            NextJsCallSafepoint = 0
            StackOffset = stackOffsetAfterReservedSlots initialStackOffset exnChainSlot
            InitialStackOffset = initialStackOffset
            ExnChainSlot = exnChainSlot
            IsMainEntry = false
            JsArgsAreaRoot = argsAreaRootFrameEnabled.Value && not (usesDirectRegCallAbi directRegCallAbiFunctions func) && not (usesDirectCallAbi jsCallConvention func) && exprReadsJsArgsArea func.Body
            RawIntegerVRegs = computeRawIntegerVRegs func.Params func.Body
            AllocatedCallerSaved = System.Collections.Generic.HashSet()
            GcStackMapCount = 0
            GcStackMapRootSlots = 0
            GcStackMapBitmapWords = 0
            LocalRaReleases = 0
            LocalRaRegReuses = 0
            LocalRaStackReuses = 0
        }
        let tCtx = markFunc ()
        // Step 1: allocate params and build loadParams S tree
        initializeFunctionParamRootKinds ctx func
        let loadParams =
            if usesDirectRegCallAbi directRegCallAbiFunctions func then
                directRegParamLoad ctx func.Params
            elif usesDirectCallAbi jsCallConvention func then
                [0 .. func.Params - 1] |> List.map (fun i ->
                    let offset = 16 + i * 8
                    let loc = allocate ctx i
                    match loc with
                    | InReg reg ->
                        Frame.loadSlot reg offset
                    | Stack stackOffset ->
                        seqList [
                            Frame.loadSlot Reg.RAX offset
                            storeTo ctx (Stack stackOffset)
                        ]
                ) |> seqList
            else
                genJsCallParamLoad ctx func
        let tParams = markFunc ()
        // Step 2: compile body to a temporary block
        let bodyStartBlock = jitNewBlock cfg
        let swFunc = System.Diagnostics.Stopwatch.StartNew()
        let icBefore = icGetCounter
        let blocksBefore = cfg.Blocks.Count
        let flatBefore = diagFlattenSCalls
        let flatFallBefore = diagFlattenSFallback
        let hlBefore = diagLetHeapLoad
        let hsBefore = diagHeapStore
        let apBefore = diagLetAllocPtr
        let ciBefore = diagCallIndirect
        let jcBefore = diagJsCallIndirect
        try jitCompile ctx builtins cfg bodyStartBlock func.Body |> ignore
        with ex -> failwithf "Error compiling function '%s' with %d params: %s" func.Name func.Params ex.Message
        currentCompileFuncName <- ""
        let twuAfter = twuSiteCounter
        let tFunc = swFunc.ElapsedMilliseconds
        let icCount = icGetCounter - icBefore
        let blocksCreated = cfg.Blocks.Count - blocksBefore
        match System.Environment.GetEnvironmentVariable("JS_DEBUG_TWU_FUNC_RANGES") with
        | null | "" -> ()
        | _ when twuAfter > twuBefore ->
            eprintfn "[twu-range] func=%s sites=%d..%d frame=%d blocks=%d" func.Name (twuBefore + 1) twuAfter (computeFrameSize ctx initialStackOffset) blocksCreated
        | _ -> ()
        if tFunc > 500L then
            eprintfn "[jit-codegen-func] '%s' compiled in %dms (frame=%d blocks=%d)" func.Name tFunc (computeFrameSize ctx initialStackOffset) blocksCreated
            eprintfn "  icgets=%d heapload=%d heapstore=%d allocptr=%d callind=%d jscallind=%d" icCount (diagLetHeapLoad-hlBefore) (diagHeapStore-hsBefore) (diagLetAllocPtr-apBefore) (diagCallIndirect-ciBefore) (diagJsCallIndirect-jcBefore)
            eprintfn "  flattenS calls=%d fallbacks=%d" (diagFlattenSCalls-flatBefore) (diagFlattenSFallback-flatFallBefore)
        // Step 3: compute frame size
        let frameSize = computeFrameSize ctx initialStackOffset
        match System.Environment.GetEnvironmentVariable("JS_DEBUG_VREG_MAP_FUNC") with
        | null | "" -> ()
        | target when target = func.Name ->
            let entries =
                ctx.VRegLoc
                |> Seq.map (fun kv -> kv.Key, kv.Value)
                |> Seq.sortBy fst
                |> Seq.toList
            eprintfn "[vreg-map] func=%s frame=%d" func.Name frameSize
            for (vr, loc) in entries do
                eprintfn "  v%d -> %A" vr loc
        | _ -> ()
        // Step 4: build prologue S tree
        let prologue = seqList [
            Frame.enter
            genStackAlloc func.Name frameSize
            genCpsEntryTrace fi
            genFrameInit ctx initialStackOffset frameSize
            saveEntryExnChain ctx
        ]
        // Step 5: emit prologue + loadParams to entry block, connect to body
        let funcEntryBlock = cfg.Labels.[func.Name]
        let afterPrologue = jitFlattenS cfg funcEntryBlock prologue
        let afterParams = jitLowerS cfg afterPrologue loadParams
        if cfg.Blocks.[afterParams].Term.IsNone then
            jitTerm cfg afterParams (CJmp bodyStartBlock)
        let tTotalFunc = markFunc ()
        if codegenPhaseTrace && tTotalFunc >= codegenPhaseTraceThresholdMs then
            eprintfn
                "[jit-codegen-phase] '%s' total=%dms exn=%dms liveIns=%dms bindCounts=%dms labelRefs=%dms allocRoots=%dms callRoots=%dms ctx=%dms params=%dms body=%dms prologue=%dms blocks=%d frame=%d"
                func.Name
                tTotalFunc
                tExn
                (tLabelLiveIns - tExn)
                (tBindCounts - tLabelLiveIns)
                (tLabelRefs - tBindCounts)
                (tAllocRoots - tLabelRefs)
                (tCallRoots - tAllocRoots)
                (tCtx - tCallRoots)
                (tParams - tCtx)
                tFunc
                (tTotalFunc - tParams - tFunc)
                blocksCreated
                frameSize

    let tFuncs = swFuncs.ElapsedMilliseconds
    if tFuncs > 100L then
        eprintfn "[jit-codegen] %d functions compiled in %dms" totalFuncs tFuncs

    // Compile main
    let mainInitialStackOffset = -40
    let mainExnChainSlot = exnChainSlotFor mainInitialStackOffset prog.Main
    let mainLabelLiveIns = computeLabelLiveIns prog.Main
    let mainCtx = {
        FreeRegs = allocatableRegs
        FreeStackSlots = []
        VRegLoc = System.Collections.Generic.Dictionary()
        VRegBindCounts = computeVRegBindCounts prog.Main
        RootKinds = System.Collections.Generic.Dictionary()
        KnownAllocPtrs = System.Collections.Generic.HashSet()
        KnownFreshHeapRefs = System.Collections.Generic.HashSet()
        GcHomes = System.Collections.Generic.Dictionary()
        ReleaseProtected = System.Collections.Generic.HashSet()
        LabelLiveIns = mainLabelLiveIns
        FreeVRegsCache = emptyFreeVRegsCache()
        VRegRootFacts = functionRootInfo.MainVRegRoots
        KnownRefVRegs = knownRefsOf knownRefs "<main>"
        LabelRefCounts = computeLabelRefCounts prog.Main
        FunctionReturnRoots = functionRootInfo.FunctionReturnRoots
        FunctionParamRoots = functionRootInfo.FunctionParamRoots
        FunctionMaySafepoints = functionMaySafepoints
        DirectRegCallAbiFunctions = directRegCallAbiFunctions
        AllocSafepointRoots = computeAllocSafepointRootsWithLabelLiveIns mainLabelLiveIns prog.Main
        NextAllocSafepoint = 0
        JsCallSafepointRoots = computeCallSafepointRootsWithLabelLiveIns builtins mainLabelLiveIns prog.Main
        NextJsCallSafepoint = 0
        StackOffset = stackOffsetAfterReservedSlots mainInitialStackOffset mainExnChainSlot
        InitialStackOffset = mainInitialStackOffset
        ExnChainSlot = mainExnChainSlot
        IsMainEntry = true
        JsArgsAreaRoot = false
        RawIntegerVRegs = computeRawIntegerVRegs 0 prog.Main
        AllocatedCallerSaved = System.Collections.Generic.HashSet()
        GcStackMapCount = 0
        GcStackMapRootSlots = 0
        GcStackMapBitmapWords = 0
        LocalRaReleases = 0
        LocalRaRegReuses = 0
        LocalRaStackReuses = 0
    }
    let argReg = entryContextReg
    let mainBodyStartBlock = jitNewBlock cfg
    let swMain = System.Diagnostics.Stopwatch.StartNew()
    currentRootTraceFilter <- System.Environment.GetEnvironmentVariable("JS_GC_ROOT_TRACE_FUNC") |> Option.ofObj
    currentCompileFuncName <- "<main>"
    jitCompile mainCtx builtins cfg mainBodyStartBlock prog.Main |> ignore
    currentCompileFuncName <- ""
    let tMainCompile = swMain.ElapsedMilliseconds
    let mainFrameSize = computeFrameSize mainCtx mainInitialStackOffset
    match System.Environment.GetEnvironmentVariable("JS_DEBUG_VREG_MAP_FUNC") with
    | "<main>" ->
        let entries =
            mainCtx.VRegLoc
            |> Seq.map (fun kv -> kv.Key, kv.Value)
            |> Seq.sortBy fst
            |> Seq.toList
        eprintfn "[vreg-map] func=<main> frame=%d" mainFrameSize
        for (vr, loc) in entries do
            eprintfn "  v%d -> %A" vr loc
    | _ -> ()
    if tMainCompile > 100L then
        eprintfn "[jit-codegen] main body compiled in %dms" tMainCompile
    let mainPrologue = seqList [
        Frame.enter
        Frame.saveManagedPreserved
        genStackAlloc "<main>" mainFrameSize
        Context.loadPinnedRegsFrom argReg
        conditionalSetEntryRBP
        genCpsEntryTrace -1
        genFrameInit mainCtx mainInitialStackOffset mainFrameSize
        saveEntryExnChain mainCtx
    ]
    let mainEntryBlock = cfg.Labels.["<main>"]
    let afterMainPrologue = jitFlattenS cfg mainEntryBlock mainPrologue
    if cfg.Blocks.[afterMainPrologue].Term.IsNone then
        jitTerm cfg afterMainPrologue (CJmp mainBodyStartBlock)

    // Build CFunc and emit. Placement roots stay limited to <main> and real
    // function entries; LabelMap is diagnostic and may include scoped local
    // labels/helper blocks so tests can inspect generated code shape without
    // making those labels executable roots.
    let labelMap =
        cfg.Labels
        |> Seq.map (fun kv -> kv.Key, kv.Value)
        |> Map.ofSeq
    let placementRoots =
        cfg.RootLabels
        |> Seq.map (fun name -> cfg.Labels.[name])
        |> Set.ofSeq
    let cfunc =
        { Blocks = cfg.Blocks.ToArray()
          Entry = mainEntryBlock
          LabelMap = labelMap
          PlacementRoots = placementRoots }
    let tBuild = swTotal.ElapsedMilliseconds
    let (code, addrPatches, labelOffsets) = Js.Asm.StructuredAsm.emitWithAddrPatches backend cfunc
    let tTotal = swTotal.ElapsedMilliseconds
    if tTotal > 200L then
        eprintfn "[jit-codegen] total=%dms (compile=%dms emit=%dms) blocks=%d codeSize=%d" tTotal tBuild (tTotal-tBuild) cfg.Blocks.Count code.Length
    // Diagnostic: dump addresses for key Vue functions
    for name in ["wa"; "Ta"; "ma"; "va"; "ga"] do
        match Map.tryFind name labelOffsets with
        | Some offset -> eprintfn "[jit-addr] %s → offset=0x%X" name offset
        | None -> ()
    (code, addrPatches, labelOffsets)
