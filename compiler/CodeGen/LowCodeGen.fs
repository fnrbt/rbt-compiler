/// Code generator for Low IR
module Js.IR.LowCodeGen

open Js.IR.Types
open Js.IR.LowIR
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

/// Allocation context
type AllocCtx = {
    mutable FreeRegs: Reg list
    VRegLoc: System.Collections.Generic.Dictionary<VReg, Location>
    RootKinds: System.Collections.Generic.Dictionary<VReg, bool>
    AllocSafepointRoots: VReg array array
    mutable NextAllocSafepoint: int
    JsCallSafepointRoots: VReg array array
    mutable NextJsCallSafepoint: int
    mutable StackOffset: int
    ExnChainSlot: int option
    /// True for main entry point (saves R12 to heapState on return)
    /// False for internal functions (R12 is preserved across calls)
    IsMainEntry: bool
    /// Track which caller-saved registers have been allocated (avoids O(n) scan of VRegLoc)
    AllocatedCallerSaved: System.Collections.Generic.HashSet<Reg>
}

// Entry context pointer register for generated entrypoints.
// This is part of the engine's internal calling contract and is OS-independent.
let private entryContextReg = Reg.RDI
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

/// Allocation pointer register (pinned)
let allocPtrReg = Reg.R12

/// Heap base register (pinned)
/// All JS heap pointers are 32-bit offsets from this base.
/// Context lives at negative offsets: [R14 - contextSize + fieldOffset]
/// To dereference heap ptr: lea rax, [r14 + offset]
let heapBaseReg = Reg.R14

let contextSize = RuntimeContextLayout.ContextSize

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
let mutable private diagFlattenSFallback = 0
let mutable private diagFlattenSCalls = 0
let mutable private diagBlocksBefore = 0
let mutable private currentCompileFuncName = ""
let mutable private currentRootTraceFilter : string option = None
let private shouldTraceGcRoots () =
    match currentRootTraceFilter with
    | Some s when s <> "" -> currentCompileFuncName.Contains(s)
    | _ -> false

let configureIndirectCallGuard (startAddr: int64) (endAddr: int64) =
    indirectCallGuardStart <- startAddr
    indirectCallGuardEnd <- endAddr

let configureIndirectCallValidator (validatorAddr: int64) =
    indirectCallValidatorAddr <- validatorAddr

let private freshGuardLabel (prefix: string) =
    guardLabelCounter <- guardLabelCounter + 1
    sprintf "%s_%d" prefix guardLabelCounter

/// Load a field from RuntimeContext (via R14 negative offset) into a register
/// Context is at [R14 - contextSize + offset], so displacement = offset - contextSize
/// Generates: mov dest, [r14 + (offset - contextSize)]
let loadContextField (dest: Reg) (offset: int) : S =
    let disp = offset - contextSize
    if disp >= -128 && disp <= 127 then
        Instr(movRegMemDisp8 dest Reg.R14 (int8 disp))
    else
        Instr(movRegMemDisp32 dest Reg.R14 disp)

/// Store a value to a RuntimeContext field (via R14 negative offset)
/// Generates: mov [r14 + (offset - contextSize)], src
let storeContextField (offset: int) (src: Reg) : S =
    let disp = offset - contextSize
    if disp >= -128 && disp <= 127 then
        Instr(movMemDisp8Reg Reg.R14 (int8 disp) src)
    else
        Instr(movMemDisp32Reg Reg.R14 disp src)

/// Convert a JS heap offset in RAX to an absolute address by adding R14 (heap base).
/// Used when dereferencing a heap pointer to access object fields/slots.
/// lea rax, [r14 + rax]
let derefHeapPtr () : S list =
    [
        Instr(leaRegSib Reg.RAX Reg.R14 Reg.RAX 1)    // lea rax, [r14 + rax*1]
    ]

/// Conditionally set EntryRBP in context: only if it's currently 0.
/// When called from managed code, EntryRBP is 0 and we set it to RBP.
/// When called from JIT code (e.g., builtin called from user program),
/// EntryRBP is already set to the outermost JIT frame — leave it alone
/// so GC scans the entire JIT stack, not just the innermost frame.
/// Uses RAX as scratch (safe at entry before any other code).
let conditionalSetEntryRBP : S =
    seqList [
        loadContextField Reg.RAX 168           // RAX = current EntryRBP
        Instr(X64.cmpImm32 Reg.RAX 0)         // is it zero?
        Instr(X64.cmove Reg.RAX Reg.RBP)      // if zero, RAX = RBP
        storeContextField 168 Reg.RAX          // store (either RBP or old value)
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
let icAbortFallthroughCountPtr = icAbortFallthroughCountBuf
let getIcAbortFallthroughCount () = Marshal.ReadInt64(icAbortFallthroughCountBuf)

/// Counter for ThrowWithUnwind instruction (raw, pinned for JIT)
let private throwWithUnwindCountBuf = Js.Asm.Memory.StableAlloc.alloc 48  // [count:8][lastValue:8][lastIP:8][lastSiteId:8][lastChain:8][tookAbort:8]
do for i in 0..5 do Marshal.WriteInt64(throwWithUnwindCountBuf + nativeint (i * 8), 0L)
let throwWithUnwindCountPtr = throwWithUnwindCountBuf
let getThrowWithUnwindCount () = Marshal.ReadInt64(throwWithUnwindCountBuf)
let getThrowWithUnwindLastValue () = Marshal.ReadInt64(throwWithUnwindCountBuf + 8n)
let getThrowWithUnwindLastIP () = Marshal.ReadInt64(throwWithUnwindCountBuf + 16n)
let getThrowWithUnwindLastSiteId () = Marshal.ReadInt64(throwWithUnwindCountBuf + 24n)
let getThrowWithUnwindLastChain () = Marshal.ReadInt64(throwWithUnwindCountBuf + 32n)
let getThrowWithUnwindTookAbort () = Marshal.ReadInt64(throwWithUnwindCountBuf + 40n)
let mutable private twuSiteCounter = 0

let private smiLit (n: int) : Atom =
    Lit (int64 ((n <<< 3) ||| 1))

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

// IC instruction helpers
/// Mask 3 low tag bits: and rax, 0xFFFFFFF8
let icMaskTags () = andImm32 Reg.RAX -8

/// Load 32-bit shape ID from [rax+4]: mov ecx, [rax+4] (after uniform header)
let icLoadShapeRax () = movReg32MemDisp8 Reg.RCX Reg.RAX 4y

/// Load 32-bit value from [rdx]: mov edx, [rdx]
let icLoadDwordRdx () = movReg32Mem Reg.RDX Reg.RDX

/// Load 32-bit value from [r8]: mov r8d, [r8]
let icLoadDwordR8 () = movReg32Mem Reg.R8 Reg.R8

/// Load 32-bit value from [r8]: mov r9d, [r8]
let icLoadR9FromR8 () = movReg32Mem Reg.R9 Reg.R8

/// Load 32-bit value from [r8+disp8]: mov r8d, [r8+disp8]
let icLoadR8Disp8 (disp: int8) = movReg32MemDisp8 Reg.R8 Reg.R8 disp

/// Load 32-bit value from [r8+disp8]: mov r11d, [r8+disp8]
let icLoadR11FromR8Disp8 (disp: int8) = movReg32MemDisp8 Reg.R11 Reg.R8 disp

/// Load 32-bit value from [r8+disp8]: mov edx, [r8+disp8]
let icLoadEdxFromR8Disp8 (disp: int8) = movReg32MemDisp8 Reg.RDX Reg.R8 disp

/// Load 32-bit value from [r8+disp8]: mov r9d, [r8+disp8]
let icLoadR9FromR8Disp8 (disp: int8) = movReg32MemDisp8 Reg.R9 Reg.R8 disp

/// Sign-extend load dword from [rax+r8]: movsxd rax, dword [rax+r8]
let icMovsxdRaxR8 () = movsxdRegMemSib Reg.RAX Reg.RAX Reg.R8

/// Sign-extend load dword from [rax+r11]: movsxd rax, dword [rax+r11]
let icMovsxdRaxR11 () = movsxdRegMemSib Reg.RAX Reg.RAX Reg.R11

/// Caller-saved registers that need save/restore around calls
let private callerSavedRegSet = System.Collections.Generic.HashSet([Reg.R8; Reg.R9; Reg.R10; Reg.R11; Reg.RSI; Reg.RDI; Reg.R13; Reg.RDX])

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
            let offset = ctx.StackOffset
            ctx.StackOffset <- ctx.StackOffset - 8
            let loc = Stack offset
            ctx.VRegLoc.[vr] <- loc
            loc

/// Load atom into RAX
let loadAtom (ctx: AllocCtx) (atom: Atom) : S =
    match atom with
    | Lit n -> Instr(X64.movImm64 Reg.RAX (uint64 n))
    | Vreg vr ->
        match ctx.VRegLoc.TryGetValue(vr) with
        | true, InReg reg ->
            if reg = Reg.RAX then Nil
            else Instr(X64.movRegReg Reg.RAX reg)
        | true, Stack offset ->
            if offset >= -128 && offset <= 127 then
                Instr(movRegMemDisp8 Reg.RAX Reg.RBP (int8 offset))
            else
                Instr(movRegMemDisp32 Reg.RAX Reg.RBP offset)
        | false, _ ->
            // VReg not yet allocated — allocate on the stack as fallback
            eprintfn "WARNING: VReg %d not allocated in loadAtom, allocating fallback" vr
            let loc = allocate ctx vr
            match loc with
            | InReg reg -> Instr(X64.movRegReg Reg.RAX reg)
            | Stack offset ->
                if offset >= -128 && offset <= 127 then
                    Instr(movRegMemDisp8 Reg.RAX Reg.RBP (int8 offset))
                else
                    Instr(movRegMemDisp32 Reg.RAX Reg.RBP offset)

/// Load atom into specific register
let loadAtomTo (ctx: AllocCtx) (atom: Atom) (dest: Reg) : S =
    match atom with
    | Lit n -> Instr(X64.movImm64 dest (uint64 n))
    | Vreg vr ->
        match ctx.VRegLoc.TryGetValue(vr) with
        | true, InReg reg ->
            if reg = dest then Nil
            else Instr(X64.movRegReg dest reg)
        | true, Stack offset ->
            if offset >= -128 && offset <= 127 then
                Instr(movRegMemDisp8 dest Reg.RBP (int8 offset))
            else
                Instr(movRegMemDisp32 dest Reg.RBP offset)
        | false, _ ->
            // VReg not yet allocated — allocate on the stack as fallback
            eprintfn "WARNING: VReg %d not allocated in loadAtomTo, allocating fallback" vr
            let loc = allocate ctx vr
            match loc with
            | InReg reg -> Instr(X64.movRegReg dest reg)
            | Stack offset ->
                if offset >= -128 && offset <= 127 then
                    Instr(movRegMemDisp8 dest Reg.RBP (int8 offset))
                else
                    Instr(movRegMemDisp32 dest Reg.RBP offset)

/// Store RAX to location
let storeTo (ctx: AllocCtx) (loc: Location) : S =
    match loc with
    | InReg reg ->
        if reg = Reg.RAX then Nil
        else Instr(X64.movRegReg reg Reg.RAX)
    | Stack offset ->
        if offset >= -128 && offset <= 127 then
            Instr(movMemDisp8Reg Reg.RBP (int8 offset) Reg.RAX)
        else
            Instr(movMemDisp32Reg Reg.RBP offset Reg.RAX)

let private loadStackSlotToReg (offset: int) (dst: Reg) : S =
    if offset >= -128 && offset <= 127 then
        Instr(movRegMemDisp8 dst Reg.RBP (int8 offset))
    else
        Instr(movRegMemDisp32 dst Reg.RBP offset)

let private storeRegToStackSlot (offset: int) (src: Reg) : S =
    if offset >= -128 && offset <= 127 then
        Instr(movMemDisp8Reg Reg.RBP (int8 offset) src)
    else
        Instr(movMemDisp32Reg Reg.RBP offset src)

let private loadLocToReg (loc: Location) (dst: Reg) : S =
    match loc with
    | InReg reg ->
        if reg = dst then Nil
        else Instr(X64.movRegReg dst reg)
    | Stack offset -> loadStackSlotToReg offset dst

let private storeRegToLoc (loc: Location) (src: Reg) : S =
    match loc with
    | InReg reg ->
        if reg = src then Nil
        else Instr(X64.movRegReg reg src)
    | Stack offset -> storeRegToStackSlot offset src

let private atomIsRoot (ctx: AllocCtx) (atom: Atom) : bool =
    match atom with
    | Lit _ -> false
    | Vreg vr ->
        match ctx.RootKinds.TryGetValue(vr) with
        | true, isRoot -> isRoot
        | _ -> false

let private classifyPrimResult (ctx: AllocCtx) (primop: Primop) : bool =
    match primop with
    | LowBuiltin "AllocPtr"
    | LowBuiltin "HeapBase"
    | LowBuiltin "CtxPtr"
    | LowBuiltin "MemCopy" -> false
    // Builtins that return RAW int64 (node ids, string chains, packed
    // kind|id words, kinds, lengths, char codes) — never heap refs.
    // Root-marking them poisons the GC root frame: any raw int ≡ 0 mod 8
    // whose value lands inside the young from-space offset window (e.g. a
    // JS-minted node id JsIdBit+n, a string length of 16, char code 0x40,
    // kind 8) is numerically indistinguishable from a tag-0 compressed
    // heap ref, so the collector would "evacuate" it — rewriting the raw
    // int in place AND stomping a forward marker into the interior of
    // whatever live object sits at that offset, corrupting the heap.
    // dom_weak_get is the one exception in the dom_ namespace: it returns
    // a JS value (the cached wrapper) and must stay rooted.
    | LowBuiltin "dom_weak_get" -> true
    | LowBuiltin name when name.StartsWith "dom_" -> false
    | LowBuiltin "js_value_kind"
    | LowBuiltin "js_string_length_value"
    | LowBuiltin "js_string_char_code_at"
    | LowBuiltin "js_array_length_value" -> false
    | LowIntrinsic _ -> false
    | LowOp _ -> false
    | LowBuiltin _ -> true
    | LowJsOp _ -> true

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

let rec private collectLabelsInExpr (expr: Expr) : Set<string> =
    let inline union2 a b = Set.union a b
    match expr with
    | Label(name, body) ->
        Set.add name (collectLabelsInExpr body)
    | MultiLabel blocks ->
        let names = blocks |> List.map (fun (name, _, _) -> name) |> Set.ofList
        blocks
        |> List.fold (fun acc (_, _, body) -> union2 acc (collectLabelsInExpr body)) names
    | Case(_, thn, els) ->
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
    | LetJsNewArray(_, _, b) | LetJsNewObject(_, _, b)
    | LetICGet(_, _, _, _, b)
    | Call(_, _, _, b) | CallIndirect(_, _, _, b) | CallDirect(_, _, _, b)
    | JsCall(_, _, _, _, b) | JsCallIndirect(_, _, _, _, b)
    | PushCatch(_, b) | PopCatch(b) | LetFuncAddr(_, _, b) ->
        collectLabelsInExpr b
    | Js.IR.LowIR.Return _ | Js.IR.LowIR.Goto _ | Throw _ | ThrowWithUnwind _ ->
        Set.empty

let private atomUses (atom: Atom) : Set<VReg> =
    match atom with
    | Lit _ -> Set.empty
    | Vreg vr -> Set.singleton vr

let private atomsUse (atoms: Atom list) : Set<VReg> =
    atoms |> List.fold (fun acc atom -> Set.union acc (atomUses atom)) Set.empty

let rec private freeVRegs (expr: Expr) : Set<VReg> =
    match expr with
    | LetAtom(v, a, b) ->
        Set.union (atomUses a) (Set.remove v (freeVRegs b))
    | LetPrim(v, _, args, b) ->
        Set.union (atomsUse args) (Set.remove v (freeVRegs b))
    | Case(cond, thn, els) ->
        Set.union (atomUses cond) (Set.union (freeVRegs thn) (freeVRegs els))
    | Js.IR.LowIR.Return a ->
        atomUses a
    | Label(_, body) ->
        freeVRegs body
    | Js.IR.LowIR.Goto _ ->
        Set.empty
    | MultiLabel blocks ->
        blocks
        |> List.fold (fun acc (_, pars, body) ->
            Set.union acc (Set.difference (freeVRegs body) (Set.ofList pars))) Set.empty
    | Loop(loopVars, initValues, condition, body, after) ->
        let loopBound = Set.ofList loopVars
        Set.unionMany [
            atomsUse initValues
            atomUses condition
            Set.difference (freeVRegs body) loopBound
            freeVRegs after
        ]
    | Call(v, _, args, b)
    | CallIndirect(v, _, args, b)
    | CallDirect(v, _, args, b) ->
        Set.union (atomsUse args) (Set.remove v (freeVRegs b))
    | JsCall(v, _, thisArg, args, b)
    | JsCallIndirect(v, _, thisArg, args, b) ->
        Set.unionMany [atomUses thisArg; atomsUse args; Set.remove v (freeVRegs b)]
    | LetAllocPtr(v, b) ->
        Set.remove v (freeVRegs b)
    | SetAllocPtr(a, b) ->
        Set.union (atomUses a) (freeVRegs b)
    | LetLoad(v, _, ptr, b) ->
        Set.union (atomUses ptr) (Set.remove v (freeVRegs b))
    | Store(_, ptr, value, b) ->
        Set.unionMany [atomUses ptr; atomUses value; freeVRegs b]
    | LetPtrAdd(v, ptr, offset, b) ->
        Set.unionMany [atomUses ptr; atomUses offset; Set.remove v (freeVRegs b)]
    | LetHeapLoad(v, _, ptr, _, b) ->
        Set.union (atomUses ptr) (Set.remove v (freeVRegs b))
    | HeapStore(_, ptr, _, value, b) ->
        Set.unionMany [atomUses ptr; atomUses value; freeVRegs b]
    | LetICGet(v, obj, _, _, b) ->
        Set.union (atomUses obj) (Set.remove v (freeVRegs b))
    | LetFuncAddr(v, _, b)
    | LetJsArgCount(v, b)
    | LetJsArgsBase(v, b) ->
        Set.remove v (freeVRegs b)
    | Throw(_, value) ->
        atomUses value
    | PushCatchFrame(ctxAddr, _, body, afterBody) ->
        Set.unionMany [atomUses ctxAddr; freeVRegs body; freeVRegs afterBody]
    | PushCatch(_, b)
    | PopCatch(b) ->
        freeVRegs b
    | ThrowWithUnwind(ctxAddr, value) ->
        Set.union (atomUses ctxAddr) (atomUses value)
    | LetJsPropGet(v, obj, _, b) ->
        Set.union (atomUses obj) (Set.remove v (freeVRegs b))
    | LetJsPropGetDyn(v, obj, key, b)
    | LetJsArrayGet(v, obj, key, b) ->
        Set.unionMany [atomUses obj; atomUses key; Set.remove v (freeVRegs b)]
    | JsPropSet(obj, _, value, b) ->
        Set.unionMany [atomUses obj; atomUses value; freeVRegs b]
    | JsPropSetDyn(obj, key, value, b)
    | JsArraySet(obj, key, value, b) ->
        Set.unionMany [atomUses obj; atomUses key; atomUses value; freeVRegs b]
    | LetJsNewArray(v, elems, b) ->
        Set.union (atomsUse elems) (Set.remove v (freeVRegs b))
    | LetJsNewObject(v, props, b) ->
        let propFree = props |> List.fold (fun acc (_, value) -> Set.union acc (atomUses value)) Set.empty
        Set.union propFree (Set.remove v (freeVRegs b))

type private SafepointWorkItem =
    | VisitSafepoint of Expr
    | ReduceSafepoint of Expr

let private computeSafepointRoots
    (recordSafepoint: Expr -> Set<VReg> -> VReg array option)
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
            | LetJsNewObject(_, _, b) ->
                work.Push(VisitSafepoint b)
            | Case(_, thn, els) ->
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
            | Throw _
            | ThrowWithUnwind _ -> ()
        | ReduceSafepoint node ->
            match node with
            | LetAtom(v, a, _) ->
                let (bodyFree, safepoints) = popResult ()
                results.Push(Set.union (atomUses a) (Set.remove v bodyFree), safepoints)
            | LetPrim(v, _, args, _) ->
                let (bodyFree, safepoints) = popResult ()
                results.Push(Set.union (atomsUse args) (Set.remove v bodyFree), safepoints)
            | Case(cond, _, _) ->
                let (thnFree, thnSafepoints) = popResult ()
                let (elsFree, elsSafepoints) = popResult ()
                results.Push(
                    Set.union (atomUses cond) (Set.union thnFree elsFree),
                    mergeLists thnSafepoints elsSafepoints)
            | Js.IR.LowIR.Return a ->
                results.Push(atomUses a, [])
            | Label(_, _) ->
                let child = popResult ()
                results.Push child
            | Js.IR.LowIR.Goto _ ->
                results.Push(Set.empty, [])
            | MultiLabel blocks ->
                let mutable free = Set.empty
                let mutable safepoints = []
                for (_, pars, _) in blocks do
                    let (bodyFree, bodySafepoints) = popResult ()
                    free <- Set.union free (Set.difference bodyFree (Set.ofList pars))
                    safepoints <- mergeLists safepoints bodySafepoints
                results.Push(free, safepoints)
            | Loop(loopVars, initValues, condition, _, _) ->
                let (bodyFree, bodySafepoints) = popResult ()
                let (afterFree, afterSafepoints) = popResult ()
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
            | CallIndirect(v, _, args, _)
            | CallDirect(v, _, args, _) ->
                let (bodyFree, safepoints) = popResult ()
                results.Push(Set.union (atomsUse args) (Set.remove v bodyFree), safepoints)
            | JsCall(v, _, thisArg, args, _)
            | JsCallIndirect(v, _, thisArg, args, _) ->
                let (bodyFree, safepoints) = popResult ()
                let free = Set.unionMany [atomUses thisArg; atomsUse args; Set.remove v bodyFree]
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
                let (bodyFree, bodySafepoints) = popResult ()
                let (afterFree, afterSafepoints) = popResult ()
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
                results.Push(Set.union (atomsUse elems) (Set.remove v bodyFree), safepoints)
            | LetJsNewObject(v, props, _) ->
                let (bodyFree, safepoints) = popResult ()
                let propFree = props |> List.fold (fun acc (_, value) -> Set.union acc (atomUses value)) Set.empty
                results.Push(Set.union propFree (Set.remove v bodyFree), safepoints)

    let (_, safepoints) = results.Pop()
    safepoints |> List.toArray

let computeAllocSafepointRoots (expr: Expr) : VReg array array =
    computeSafepointRoots
        (fun node bodyFree ->
            match node with
            | LetAllocPtr(v, _) -> Some (Set.remove v bodyFree |> Set.toArray)
            | _ -> None)
        expr

let computeJsCallSafepointRoots (expr: Expr) : VReg array array =
    computeSafepointRoots
        (fun node bodyFree ->
            match node with
            | JsCall(v, _, _, _, _)
            | JsCallIndirect(v, _, _, _, _) -> Some (Set.remove v bodyFree |> Set.toArray)
            | _ -> None)
        expr

let rec private ensurePopCatchOnNormalExit (localLabels: Set<string>) (expr: Expr) : Expr =
    match expr with
    | Js.IR.LowIR.Return _ ->
        PopCatch(expr)
    | Js.IR.LowIR.Goto name when not (Set.contains name localLabels) ->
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
    | LetJsNewObject(v, props, b) -> LetJsNewObject(v, props, ensurePopCatchOnNormalExit localLabels b)
    | LetICGet(v, o, h, d, b) -> LetICGet(v, o, h, d, ensurePopCatchOnNormalExit localLabels b)
    | Call(v, f, args, b) -> Call(v, f, args, ensurePopCatchOnNormalExit localLabels b)
    | CallIndirect(v, addr, args, b) -> CallIndirect(v, addr, args, ensurePopCatchOnNormalExit localLabels b)
    | CallDirect(v, addr, args, b) -> CallDirect(v, addr, args, ensurePopCatchOnNormalExit localLabels b)
    | JsCall(v, f, thisArg, args, b) -> JsCall(v, f, thisArg, args, ensurePopCatchOnNormalExit localLabels b)
    | JsCallIndirect(v, addr, thisArg, args, b) -> JsCallIndirect(v, addr, thisArg, args, ensurePopCatchOnNormalExit localLabels b)
    | Case(cond, thn, els) ->
        Case(cond, ensurePopCatchOnNormalExit localLabels thn, ensurePopCatchOnNormalExit localLabels els)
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
    | Js.IR.LowIR.Return _ | Js.IR.LowIR.Goto _ | Throw _ | ThrowWithUnwind _ | LetFuncAddr(_, _, _) ->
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

/// Set the normalizeArgs intrinsic address
let setNormalizeArgs (addr: int64) =
    normalizeArgsAddr <- addr

/// Generate JS function prologue
/// declaredParams: number of declared parameters
/// needsArguments: whether function uses 'arguments' object
/// Returns: prologue code and stack offset for first local after params
let genJsPrologue (declaredParams: int) (needsArguments: bool) : S * int =
    // Stack layout for local params: [RBP - 8], [RBP - 16], ...
    let paramSlotsSize = declaredParams * 8
    let localParamsBase = -8  // First param at [RBP - 8]

    let prologue = LabelBlock [
        ("js_prologue", seqList [
            // Standard frame setup
            Instr(X64.push Reg.RBP)
            Instr(X64.movRegReg Reg.RBP Reg.RSP)
            // Reserve space for local param slots + locals
            Instr(X64.subImm32 Reg.RSP (paramSlotsSize + 2048))

            // Load argCount from [RBP + 24]
            Instr(movRegMemDisp8 Reg.RAX Reg.RBP 24y)

            // Compare with declared param count
            Instr(X64.movImm64 Reg.RCX (uint64 declaredParams))
            Instr(X64.cmpRegReg Reg.RAX Reg.RCX)
            Br(Cond.CEqual(Reg.RAX, Reg.RCX), "js_fast_path", "js_slow_path")
        ])

        // Fast path: argCount == declaredParams, copy directly
        ("js_fast_path", seqList [
            yield! [0 .. declaredParams - 1] |> List.map (fun i ->
                let srcOffset = 32 + i * 8   // [RBP + 32 + i*8]
                let dstOffset = localParamsBase - i * 8  // [RBP - 8 - i*8]
                seqList [
                    // Load from stack arg
                    if srcOffset <= 127 then
                        Instr(movRegMemDisp8 Reg.RAX Reg.RBP (int8 srcOffset))
                    else
                        Instr(movRegMemDisp32 Reg.RAX Reg.RBP srcOffset)
                    // Store to local slot
                    Instr(movMemDisp8Reg Reg.RBP (int8 dstOffset) Reg.RAX)
                ])
            Js.Asm.StructuredAsm.Goto "js_prologue_done"
        ])

        // Slow path: call normalizeArgs intrinsic
        ("js_slow_path", seqList [
            // Args: declaredCount (RCX), argCount (RDX), srcPtr (R8), destPtr (R9)
            Instr(X64.movImm64 Reg.RCX (uint64 declaredParams))  // declaredCount
            Instr(movRegMemDisp8 Reg.RDX Reg.RBP 24y)            // argCount from [RBP+24]
            // srcPtr = RBP + 32
            Instr(X64.movRegReg Reg.R8 Reg.RBP)
            Instr(X64.addImm32 Reg.R8 32)
            // destPtr = RBP + localParamsBase (negative offset)
            Instr(X64.movRegReg Reg.R9 Reg.RBP)
            Instr(X64.addImm32 Reg.R9 localParamsBase)
            // Shadow space
            Instr(X64.subImm32 Reg.RSP 32)
            // Call normalizeArgs
            if normalizeArgsAddr <> 0L then CallAddr normalizeArgsAddr
            else Nil
            Instr(X64.addImm32 Reg.RSP 32)
            Js.Asm.StructuredAsm.Goto "js_prologue_done"
        ])

        ("js_prologue_done", Nil)
    ]

    // Return prologue and stack offset after params
    (prologue, localParamsBase - declaredParams * 8)

/// Compile Low IR to machine code
/// Generate primop code (helper for compile)
let rec private genPrimop (ctx: AllocCtx) (builtins: BuiltinRegistry) (primop: Primop) (args: Atom list) : S =
    // Normalize bool/null to Smi before arithmetic: true(5)→Smi(1), false(4)→Smi(0), null(2)→Smi(0)
    // Returns a LabelBlock that normalizes RAX and RCX, then falls through to nextLabel.
    let jsArithNorm (nextLabel: string) : (string * S) list =
        let normOne pfx (reg: Reg) (doneLabel: string) = [
            (pfx + "_chk", seqList [
                Instr(X64.movRegReg Reg.RDX reg)
                Instr(andImm32 Reg.RDX 0xFE)
                Instr(X64.subImm32 Reg.RDX 4)
                Br(Cond.CZero(Reg.RDX), pfx + "_bool", pfx + "_null")
            ])
            (pfx + "_bool", seqList [
                Instr(andImm32 reg 1)
                Instr(X64.shlImm reg 3)
                Instr(X64.addImm32 reg 1)
                Goto doneLabel
            ])
            (pfx + "_null", seqList [
                Instr(X64.movRegReg Reg.RDX reg)
                Instr(X64.subImm32 Reg.RDX 2)
                Br(Cond.CZero(Reg.RDX), pfx + "_zero", doneLabel)
            ])
            (pfx + "_zero", seqList [
                Instr(X64.xorRegReg reg reg)
                Instr(X64.addImm32 reg 1)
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
        [
            ("slow", seqList [
                storeContextField 0 allocPtrReg
                yield! allocatableRegs |> List.map (fun reg -> Instr(X64.push reg))
                if hasConversion then
                    Instr(X64.push Reg.RCX)   // save b on stack
                    Goto "conv_a_chkTag"
                else
                    Goto "slow_call"
            ])
        ] @
        (if hasConversion then
            [
                // --- Convert operand A (in RAX) ---
                ("conv_a_chkTag", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImm32 Reg.RDX 7)
                    Br(Cond.CNotZero(Reg.RDX), "conv_a_done", "conv_a_chkNull")
                ])
                ("conv_a_chkNull", seqList [
                    if toPrimNumAddr <> 0L then
                        Br(Cond.CNotZero(Reg.RAX), "conv_a_callPrimNum", "conv_a_done")
                    else
                        Br(Cond.CNotZero(Reg.RAX), "conv_a_callPrimStr", "conv_a_done")
                ])
                ("conv_a_callPrimNum", seqList [
                    if toPrimNumAddr <> 0L then
                        Instr(X64.push Reg.RAX)   // save original a for thisArg
                        Instr(X64.push Reg.RAX)   // arg for to_primitive_number
                        Instr(X64.movImm64 Reg.RAX (uint64 toPrimNumAddr))
                        Instr(X64.callReg Reg.RAX)
                        Instr(X64.addImm32 Reg.RSP 8)   // pop arg
                        loadContextField allocPtrReg 0
                        Br(Cond.CNotZero(Reg.RAX), "conv_a_hasValOf", "conv_a_noValOf")
                    else
                        Goto "conv_a_done"
                ])
                ("conv_a_noValOf", seqList [
                    if toPrimStrAddr <> 0L then
                        Instr(X64.pop Reg.RAX)   // restore original a
                        Instr(X64.push Reg.RAX)
                        Instr(X64.push Reg.RAX)  // arg for to_primitive_string
                        Instr(X64.movImm64 Reg.RAX (uint64 toPrimStrAddr))
                        Instr(X64.callReg Reg.RAX)
                        Instr(X64.addImm32 Reg.RSP 8)
                        loadContextField allocPtrReg 0
                        Br(Cond.CNotZero(Reg.RAX), "conv_a_hasToStr", "conv_a_noToStr")
                    else
                        Instr(X64.pop Reg.RAX)
                        Goto "conv_a_done"
                ])
                ("conv_a_hasValOf", seqList [
                    Instr(X64.pop Reg.RDX)   // RDX = original a (thisArg)
                    Instr(X64.push Reg.RDX)  // save original a for fallback
                    storeContextField 0 allocPtrReg
                    Instr(X64.movImm64 Reg.RSI 3UL)  // undefined
                    Instr(X64.push Reg.RSI)  // argsArray = undefined
                    Instr(X64.push Reg.RDX)  // thisArg = original a
                    Instr(X64.push Reg.RAX)  // fn = closure
                    Instr(X64.movImm64 Reg.RAX (uint64 fnApplyAddr))
                    Instr(X64.callReg Reg.RAX)
                    Instr(X64.addImm32 Reg.RSP 24)  // pop 3 args
                    loadContextField allocPtrReg 0
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImm32 Reg.RDX 7)
                    Br(Cond.CNotZero(Reg.RDX), "conv_a_valof_prim", "conv_a_valof_chkobj")
                ])
                ("conv_a_valof_chkobj", seqList [
                    Br(Cond.CNotZero(Reg.RAX), "conv_a_valof_isobj", "conv_a_valof_prim")
                ])
                ("conv_a_valof_isobj", seqList [
                    Instr(X64.pop Reg.RAX)   // restore original a
                    if toPrimStrAddr <> 0L then
                        Instr(X64.push Reg.RAX)
                        Instr(X64.push Reg.RAX)
                        Instr(X64.movImm64 Reg.RAX (uint64 toPrimStrAddr))
                        Instr(X64.callReg Reg.RAX)
                        Instr(X64.addImm32 Reg.RSP 8)
                        loadContextField allocPtrReg 0
                        Br(Cond.CNotZero(Reg.RAX), "conv_a_hasToStr", "conv_a_noToStr")
                    else
                        Goto "conv_a_done"
                ])
                ("conv_a_valof_prim", seqList [
                    Instr(X64.addImm32 Reg.RSP 8)  // discard saved original a
                    Goto "conv_a_done"
                ])
                ("conv_a_callPrimStr", seqList [
                    Instr(X64.push Reg.RAX)
                    Instr(X64.push Reg.RAX)
                    Instr(X64.movImm64 Reg.RAX (uint64 toPrimStrAddr))
                    Instr(X64.callReg Reg.RAX)
                    Instr(X64.addImm32 Reg.RSP 8)
                    loadContextField allocPtrReg 0
                    Br(Cond.CNotZero(Reg.RAX), "conv_a_hasToStr", "conv_a_noToStr")
                ])
                ("conv_a_noToStr", seqList [
                    Instr(X64.pop Reg.RAX)
                    Goto "conv_a_done"
                ])
                ("conv_a_hasToStr", seqList [
                    Instr(X64.pop Reg.RDX)
                    storeContextField 0 allocPtrReg
                    Instr(X64.movImm64 Reg.RSI 3UL)
                    Instr(X64.push Reg.RSI)
                    Instr(X64.push Reg.RDX)
                    Instr(X64.push Reg.RAX)
                    Instr(X64.movImm64 Reg.RAX (uint64 fnApplyAddr))
                    Instr(X64.callReg Reg.RAX)
                    Instr(X64.addImm32 Reg.RSP 24)
                    loadContextField allocPtrReg 0
                    Goto "conv_a_done"
                ])
                ("conv_a_done", seqList [
                    Instr(X64.pop Reg.RCX)    // restore b
                    Instr(X64.push Reg.RAX)   // save converted a
                    Instr(X64.movRegReg Reg.RAX Reg.RCX)
                    storeContextField 0 allocPtrReg
                    Goto "conv_b_chkTag"
                ])
                // --- Convert operand B (in RAX) ---
                ("conv_b_chkTag", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImm32 Reg.RDX 7)
                    Br(Cond.CNotZero(Reg.RDX), "conv_b_done", "conv_b_chkNull")
                ])
                ("conv_b_chkNull", seqList [
                    if toPrimNumAddr <> 0L then
                        Br(Cond.CNotZero(Reg.RAX), "conv_b_callPrimNum", "conv_b_done")
                    else
                        Br(Cond.CNotZero(Reg.RAX), "conv_b_callPrimStr", "conv_b_done")
                ])
                ("conv_b_callPrimNum", seqList [
                    if toPrimNumAddr <> 0L then
                        Instr(X64.push Reg.RAX)
                        Instr(X64.push Reg.RAX)
                        Instr(X64.movImm64 Reg.RAX (uint64 toPrimNumAddr))
                        Instr(X64.callReg Reg.RAX)
                        Instr(X64.addImm32 Reg.RSP 8)
                        loadContextField allocPtrReg 0
                        Br(Cond.CNotZero(Reg.RAX), "conv_b_hasValOf", "conv_b_noValOf")
                    else
                        Goto "conv_b_done"
                ])
                ("conv_b_noValOf", seqList [
                    if toPrimStrAddr <> 0L then
                        Instr(X64.pop Reg.RAX)
                        Instr(X64.push Reg.RAX)
                        Instr(X64.push Reg.RAX)
                        Instr(X64.movImm64 Reg.RAX (uint64 toPrimStrAddr))
                        Instr(X64.callReg Reg.RAX)
                        Instr(X64.addImm32 Reg.RSP 8)
                        loadContextField allocPtrReg 0
                        Br(Cond.CNotZero(Reg.RAX), "conv_b_hasToStr", "conv_b_noToStr")
                    else
                        Instr(X64.pop Reg.RAX)
                        Goto "conv_b_done"
                ])
                ("conv_b_hasValOf", seqList [
                    Instr(X64.pop Reg.RDX)
                    Instr(X64.push Reg.RDX)
                    storeContextField 0 allocPtrReg
                    Instr(X64.movImm64 Reg.RSI 3UL)
                    Instr(X64.push Reg.RSI)
                    Instr(X64.push Reg.RDX)
                    Instr(X64.push Reg.RAX)
                    Instr(X64.movImm64 Reg.RAX (uint64 fnApplyAddr))
                    Instr(X64.callReg Reg.RAX)
                    Instr(X64.addImm32 Reg.RSP 24)
                    loadContextField allocPtrReg 0
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImm32 Reg.RDX 7)
                    Br(Cond.CNotZero(Reg.RDX), "conv_b_valof_prim", "conv_b_valof_chkobj")
                ])
                ("conv_b_valof_chkobj", seqList [
                    Br(Cond.CNotZero(Reg.RAX), "conv_b_valof_isobj", "conv_b_valof_prim")
                ])
                ("conv_b_valof_isobj", seqList [
                    Instr(X64.pop Reg.RAX)
                    if toPrimStrAddr <> 0L then
                        Instr(X64.push Reg.RAX)
                        Instr(X64.push Reg.RAX)
                        Instr(X64.movImm64 Reg.RAX (uint64 toPrimStrAddr))
                        Instr(X64.callReg Reg.RAX)
                        Instr(X64.addImm32 Reg.RSP 8)
                        loadContextField allocPtrReg 0
                        Br(Cond.CNotZero(Reg.RAX), "conv_b_hasToStr", "conv_b_noToStr")
                    else
                        Goto "conv_b_done"
                ])
                ("conv_b_valof_prim", seqList [
                    Instr(X64.addImm32 Reg.RSP 8)
                    Goto "conv_b_done"
                ])
                ("conv_b_callPrimStr", seqList [
                    Instr(X64.push Reg.RAX)
                    Instr(X64.push Reg.RAX)
                    Instr(X64.movImm64 Reg.RAX (uint64 toPrimStrAddr))
                    Instr(X64.callReg Reg.RAX)
                    Instr(X64.addImm32 Reg.RSP 8)
                    loadContextField allocPtrReg 0
                    Br(Cond.CNotZero(Reg.RAX), "conv_b_hasToStr", "conv_b_noToStr")
                ])
                ("conv_b_noToStr", seqList [
                    Instr(X64.pop Reg.RAX)
                    Goto "conv_b_done"
                ])
                ("conv_b_hasToStr", seqList [
                    Instr(X64.pop Reg.RDX)
                    storeContextField 0 allocPtrReg
                    Instr(X64.movImm64 Reg.RSI 3UL)
                    Instr(X64.push Reg.RSI)
                    Instr(X64.push Reg.RDX)
                    Instr(X64.push Reg.RAX)
                    Instr(X64.movImm64 Reg.RAX (uint64 fnApplyAddr))
                    Instr(X64.callReg Reg.RAX)
                    Instr(X64.addImm32 Reg.RSP 24)
                    loadContextField allocPtrReg 0
                    Goto "conv_b_done"
                ])
                ("conv_b_done", seqList [
                    Instr(X64.movRegReg Reg.RCX Reg.RAX)  // RCX = converted b
                    Instr(X64.pop Reg.RAX)    // RAX = converted a
                    Goto "slow_call"
                ])
            ]
        else
            []) @
        [
            ("slow_call", seqList [
                // 7 saves + 2 args = 9 pushes, pad for alignment
                Instr(X64.subImm32 Reg.RSP 8)
                Instr(X64.push Reg.RCX)  // b
                Instr(X64.push Reg.RAX)  // a
                Instr(X64.movImm64 Reg.RAX (uint64 slowAddr))
                Instr(X64.callReg Reg.RAX)
                Instr(X64.addImm32 Reg.RSP 24)  // 2 args + 8 pad
                yield! allocatableRegs |> List.rev |> List.map (fun reg -> Instr(X64.pop reg))
                loadContextField allocPtrReg 0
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
            Instr(andImm32 Reg.RDX 7)
            Instr(X64.subImm32 Reg.RDX 1)
            LabelBlock [
                ("smi_chkA", Br(Cond.CZero(Reg.RDX), "smi_chkB", "not_both_smi"))
                ("smi_chkB", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImm32 Reg.RDX 7)
                    Instr(X64.subImm32 Reg.RDX 1)
                    Br(Cond.CZero(Reg.RDX), "smi", "not_both_smi")
                ])
                ("smi", seqList [
                    // 32-bit CMP so signed conditions use bit 31 as sign
                    Instr(X64.cmpRegReg32 Reg.RAX Reg.RCX)
                    Instr(smiCC Reg.RAX)
                    Instr(movzxRegByte Reg.RAX Reg.RAX)
                    Instr(X64.addImm32 Reg.RAX 4)
                    Goto "done"
                ])
                // Not both SMI: save originals on stack, then classify types
                ("not_both_smi", seqList [
                    Instr(X64.push Reg.RAX)  // save original a
                    Instr(X64.push Reg.RCX)  // save original b
                    // Classify A: check low 3-bit tag (0=heap, 1=smi, 2+=null/undef/bool → slow)
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImm32 Reg.RDX 7)
                    Br(Cond.CZero(Reg.RDX), "chk_a_heap", "chk_a_smi_or_special")
                ])
                ("chk_a_smi_or_special", seqList [
                    // RDX = tag & 7; if tag == 1 → SMI, else (2,3,4,5) → special → slow
                    Instr(X64.subImm32 Reg.RDX 1)
                    Br(Cond.CZero(Reg.RDX), "a_is_smi", "cmp_slow")
                ])
                // A is SMI: check if B is a heap number → fast float path
                ("a_is_smi", seqList [
                    // B could be heap, null, undefined, bool — check tag
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImm32 Reg.RDX 7)
                    Br(Cond.CZero(Reg.RDX), "a_smi_b_heap", "cmp_slow")
                ])
                ("a_smi_b_heap", seqList [
                    // B is heap: check heap tag for HeapNumber
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(X64.addRegReg Reg.RDX Reg.R14)
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    // HeapTag 0 = Number → float fast path
                    Br(Cond.CZero(Reg.RDX), "float_a_smi", "cmp_slow")
                ])
                // A is heap: check heap tag
                ("chk_a_heap", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(X64.addRegReg Reg.RDX Reg.R14)
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    // 0=Number, 1=String, other=slow
                    Br(Cond.CZero(Reg.RDX), "a_is_num", "chk_a_str")
                ])
                // A is HeapNumber: check B type (tag & 7)
                ("a_is_num", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImm32 Reg.RDX 7)
                    Br(Cond.CZero(Reg.RDX), "chk_b_for_anum", "chk_b_smi_for_anum")
                ])
                ("chk_b_smi_for_anum", seqList [
                    Instr(X64.subImm32 Reg.RDX 1)
                    Br(Cond.CZero(Reg.RDX), "float_a_heap_b_smi", "cmp_slow")
                ])
                ("chk_b_for_anum", seqList [
                    // B is heap: check if HeapNumber
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(X64.addRegReg Reg.RDX Reg.R14)
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    Br(Cond.CZero(Reg.RDX), "float_both_heap", "cmp_slow")
                ])
                // A has HeapTag != 0: check if string
                ("chk_a_str", seqList [
                    Instr(X64.subImm32 Reg.RDX 1)
                    Br(Cond.CZero(Reg.RDX), "a_is_str", "cmp_slow")
                ])
                // A is string: check if B is also a string (check tag & 7 first)
                ("a_is_str", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImm32 Reg.RDX 7)
                    Br(Cond.CZero(Reg.RDX), "chk_b_str_tag", "cmp_slow")
                ])
                ("chk_b_str_tag", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(X64.addRegReg Reg.RDX Reg.R14)
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    Instr(X64.subImm32 Reg.RDX 1)
                    Br(Cond.CZero(Reg.RDX), "str_cmp", "cmp_slow")
                ])
                // Both strings: lexicographic comparison
                ("str_cmp", seqList [
                    Instr(X64.push Reg.R8)
                    Instr(X64.push Reg.R9)
                    Instr(X64.push Reg.R10)
                    Instr(X64.push Reg.R11)
                    Instr(X64.addRegReg Reg.RAX Reg.R14)
                    Instr(X64.addRegReg Reg.RCX Reg.R14)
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
                    Instr(X64.addImm32 Reg.RAX 4)
                    Instr(X64.addImm32 Reg.RCX 4)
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
                    Instr(X64.addImm32 Reg.RAX 4)
                    Instr(X64.pop Reg.R11)
                    Instr(X64.pop Reg.R10)
                    Instr(X64.pop Reg.R9)
                    Instr(X64.pop Reg.R8)
                    Instr(X64.addImm32 Reg.RSP 16)  // discard saved originals
                    Goto "done"
                ])
                ("str_next", seqList [
                    Instr(X64.addImm32 Reg.RAX 2)
                    Instr(X64.addImm32 Reg.RCX 2)
                    Instr(X64.subImm32 Reg.RDX 1)
                    Goto "str_loop_test"
                ])
                ("str_len_cmp", seqList [
                    Instr(X64.cmpRegReg Reg.R8 Reg.R9)
                    Instr(strLenCC Reg.RAX)
                    Instr(movzxRegByte Reg.RAX Reg.RAX)
                    Instr(X64.addImm32 Reg.RAX 4)
                    Instr(X64.pop Reg.R11)
                    Instr(X64.pop Reg.R10)
                    Instr(X64.pop Reg.R9)
                    Instr(X64.pop Reg.R8)
                    Instr(X64.addImm32 Reg.RSP 16)  // discard saved originals
                    Goto "done"
                ])
                // Numeric float paths: A=SMI, B=HeapNumber
                ("float_a_smi", seqList [
                    Instr(X64.movsxd Reg.RAX)
                    Instr(X64.sarImm Reg.RAX 3)
                    Instr(cvtsi2sdXmmReg Xmm.Xmm0 Reg.RAX)
                    Instr(X64.addRegReg Reg.RCX Reg.R14)
                    Instr(movsdXmmMemDisp8 Xmm.Xmm1 Reg.RCX 4y)
                    Goto "float_op"
                ])
                // A=HeapNumber, B=SMI
                ("float_a_heap_b_smi", seqList [
                    Instr(X64.addRegReg Reg.RAX Reg.R14)
                    Instr(movsdXmmMemDisp8 Xmm.Xmm0 Reg.RAX 4y)
                    Instr(X64.movsxd Reg.RCX)
                    Instr(X64.sarImm Reg.RCX 3)
                    Instr(cvtsi2sdXmmReg Xmm.Xmm1 Reg.RCX)
                    Goto "float_op"
                ])
                // Both HeapNumber
                ("float_both_heap", seqList [
                    Instr(X64.addRegReg Reg.RAX Reg.R14)
                    Instr(movsdXmmMemDisp8 Xmm.Xmm0 Reg.RAX 4y)
                    Instr(X64.addRegReg Reg.RCX Reg.R14)
                    Instr(movsdXmmMemDisp8 Xmm.Xmm1 Reg.RCX 4y)
                    Goto "float_op"
                ])
                ("float_op", seqList [
                    Instr(ucomisd Xmm.Xmm0 Xmm.Xmm1)
                    Instr(floatCC Reg.RAX)
                    Instr(setnp Reg.RDX)       // RDX=1 if not NaN
                    Instr(andRegReg Reg.RAX Reg.RDX) // clear result if NaN
                    Instr(movzxRegByte Reg.RAX Reg.RAX)
                    Instr(X64.addImm32 Reg.RAX 4)
                    Instr(X64.addImm32 Reg.RSP 16)  // discard saved originals
                    Goto "done"
                ])
                // Slow path: restore originals, ToPrimitive conversion, then call js_relcmp(a, b)
                ("cmp_slow", seqList [
                    Instr(X64.pop Reg.RCX)   // restore original b
                    Instr(X64.pop Reg.RAX)   // restore original a
                    storeContextField 0 allocPtrReg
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
                    Instr(andImm32 Reg.RDX 7)
                    Br(Cond.CNotZero(Reg.RDX), "rel_conv_a_done", "rel_conv_a_null")
                ])
                ("rel_conv_a_null", seqList [
                    Br(Cond.CNotZero(Reg.RAX), "rel_conv_a_prim", "rel_conv_a_done")
                ])
                ("rel_conv_a_prim", seqList [
                    Instr(X64.push Reg.RAX)   // save original a
                    Instr(X64.push Reg.RAX)   // arg for to_primitive_number
                    Instr(X64.movImm64 Reg.RAX (uint64 toPrimNumAddr))
                    Instr(X64.callReg Reg.RAX)
                    Instr(X64.addImm32 Reg.RSP 8)
                    loadContextField allocPtrReg 0
                    Br(Cond.CNotZero(Reg.RAX), "rel_conv_a_call", "rel_conv_a_noval")
                ])
                ("rel_conv_a_noval", seqList [
                    Instr(X64.pop Reg.RAX)   // restore original a
                    Goto "rel_conv_a_done"
                ])
                ("rel_conv_a_call", seqList [
                    Instr(X64.pop Reg.RDX)   // RDX = original a (thisArg)
                    storeContextField 0 allocPtrReg
                    Instr(X64.movImm64 Reg.RSI 3UL)  // undefined
                    Instr(X64.push Reg.RSI)  // argsArray
                    Instr(X64.push Reg.RDX)  // thisArg
                    Instr(X64.push Reg.RAX)  // fn
                    Instr(X64.movImm64 Reg.RAX (uint64 fnApplyAddr))
                    Instr(X64.callReg Reg.RAX)
                    Instr(X64.addImm32 Reg.RSP 24)
                    loadContextField allocPtrReg 0
                    Goto "rel_conv_a_done"
                ])
                ("rel_conv_a_done", seqList [
                    Instr(X64.pop Reg.RCX)    // restore b
                    Instr(X64.push Reg.RAX)   // save converted a
                    Instr(X64.movRegReg Reg.RAX Reg.RCX)
                    storeContextField 0 allocPtrReg
                    Goto "rel_conv_b_chk"
                ])
                // --- ToPrimitive conversion for operand B (in RAX) ---
                ("rel_conv_b_chk", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImm32 Reg.RDX 7)
                    Br(Cond.CNotZero(Reg.RDX), "rel_conv_b_done", "rel_conv_b_null")
                ])
                ("rel_conv_b_null", seqList [
                    Br(Cond.CNotZero(Reg.RAX), "rel_conv_b_prim", "rel_conv_b_done")
                ])
                ("rel_conv_b_prim", seqList [
                    Instr(X64.push Reg.RAX)   // save original b
                    Instr(X64.push Reg.RAX)   // arg for to_primitive_number
                    Instr(X64.movImm64 Reg.RAX (uint64 toPrimNumAddr))
                    Instr(X64.callReg Reg.RAX)
                    Instr(X64.addImm32 Reg.RSP 8)
                    loadContextField allocPtrReg 0
                    Br(Cond.CNotZero(Reg.RAX), "rel_conv_b_call", "rel_conv_b_noval")
                ])
                ("rel_conv_b_noval", seqList [
                    Instr(X64.pop Reg.RAX)   // restore original b
                    Goto "rel_conv_b_done"
                ])
                ("rel_conv_b_call", seqList [
                    Instr(X64.pop Reg.RDX)   // RDX = original b (thisArg)
                    storeContextField 0 allocPtrReg
                    Instr(X64.movImm64 Reg.RSI 3UL)
                    Instr(X64.push Reg.RSI)
                    Instr(X64.push Reg.RDX)
                    Instr(X64.push Reg.RAX)
                    Instr(X64.movImm64 Reg.RAX (uint64 fnApplyAddr))
                    Instr(X64.callReg Reg.RAX)
                    Instr(X64.addImm32 Reg.RSP 24)
                    loadContextField allocPtrReg 0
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
                    Instr(X64.movImm64 Reg.RAX (uint64 relcmpAddr))
                    Instr(X64.callReg Reg.RAX)
                    Instr(X64.addImm32 Reg.RSP 16)   // pop 2 args
                    loadContextField allocPtrReg 0
                    // Result is tagged: either SMI 0 or heap Number with difference
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImm32 Reg.RDX 7)
                    Br(Cond.CNotZero(Reg.RDX), "slow_smi", "slow_heap")
                ])
                ("slow_smi", seqList [
                    Instr(X64.movsxd Reg.RAX)
                    Instr(X64.sarImm Reg.RAX 3)
                    Instr(cvtsi2sdXmmReg Xmm.Xmm0 Reg.RAX)
                    Goto "slow_cmp"
                ])
                ("slow_heap", seqList [
                    Instr(X64.addRegReg Reg.RAX Reg.R14)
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
                    Instr(X64.addImm32 Reg.RAX 4)
                    yield! allocatableRegs |> List.rev |> List.map (fun reg -> Instr(X64.pop reg))
                    Goto "done"
                ])
                ("done", Nil)
            ]
        ]
    match primop, args with
    // Sized arithmetic operations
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
    | LowOp(IShl W32), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(shlRegCl32 Reg.RAX)
        ]
    | LowOp(IShl _), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(shlRegCl Reg.RAX)
        ]
    | LowOp(IShr W32), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(sarRegCl32 Reg.RAX)
        ]
    | LowOp(IShr _), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(sarRegCl Reg.RAX)
        ]
    | LowOp(IShrU W32), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(shrRegCl32 Reg.RAX)
        ]
    | LowOp(IShrU _), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(shrRegCl Reg.RAX)
        ]
    // Comparison operations
    | LowOp(ICmp(W32, cmpOp)), [a; b] ->
        let setccBytes =
            match cmpOp with
            | Eq -> sete Reg.RAX
            | Ne -> setne Reg.RAX
            | Lt -> setl Reg.RAX
            | Le -> setle Reg.RAX
            | Gt -> setg Reg.RAX
            | Ge -> setge Reg.RAX
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(cmpRegReg32 Reg.RAX Reg.RCX)
            Instr setccBytes
            Instr(movzxRegByte Reg.RAX Reg.RAX)
        ]
    | LowOp(ICmp(_, cmpOp)), [a; b] ->
        let setccBytes =
            match cmpOp with
            | Eq -> sete Reg.RAX
            | Ne -> setne Reg.RAX
            | Lt -> setl Reg.RAX
            | Le -> setle Reg.RAX
            | Gt -> setg Reg.RAX
            | Ge -> setge Reg.RAX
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
            if extraStack > 0 then Instr(X64.subImm32 Reg.RSP extraStack) else Nil
            Instr(movqXmmReg Xmm.Xmm0 Reg.RAX)
            CallAddr funcAddr
            Instr(movqRegXmm Reg.RAX Xmm.Xmm0)
            if extraStack > 0 then Instr(X64.addImm32 Reg.RSP extraStack) else Nil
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
            if extraStack > 0 then Instr(X64.subImm32 Reg.RSP extraStack) else Nil
            Instr(movqXmmReg Xmm.Xmm0 Reg.RAX)
            Instr(movqXmmReg Xmm.Xmm1 Reg.RCX)
            CallAddr funcAddr
            Instr(movqRegXmm Reg.RAX Xmm.Xmm0)
            if extraStack > 0 then Instr(X64.addImm32 Reg.RSP extraStack) else Nil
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
                ("clz32_chk", seqList [Instr(X64.testRegReg Reg.RAX Reg.RAX); Br(Cond.CZero(Reg.RAX), "clz32_zero", "clz32_nz")])
                ("clz32_zero", seqList [Instr(X64.movImm64 Reg.RAX 32UL); Goto("clz32_done")])
                ("clz32_nz", seqList [Instr(bsrRegReg32 Reg.RAX Reg.RAX); Instr(X64.movImm64 Reg.RCX 31UL); Instr(subRegReg Reg.RCX Reg.RAX); Instr(X64.movRegReg Reg.RAX Reg.RCX); Goto("clz32_done")])
                ("clz32_done", Nil)
            ]
        ]
    | LowIntrinsic(IClz W64), [a] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            LabelBlock [
                ("clz64_chk", seqList [Instr(X64.testRegReg Reg.RAX Reg.RAX); Br(Cond.CZero(Reg.RAX), "clz64_zero", "clz64_nz")])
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
                ("ctz32_chk", seqList [Instr(X64.testRegReg Reg.RAX Reg.RAX); Br(Cond.CZero(Reg.RAX), "ctz32_zero", "ctz32_nz")])
                ("ctz32_zero", seqList [Instr(X64.movImm64 Reg.RAX 32UL); Goto("ctz32_done")])
                ("ctz32_nz", seqList [Instr(bsfRegReg32 Reg.RAX Reg.RAX); Goto("ctz32_done")])
                ("ctz32_done", Nil)
            ]
        ]
    | LowIntrinsic(ICtz W64), [a] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            LabelBlock [
                ("ctz64_chk", seqList [Instr(X64.testRegReg Reg.RAX Reg.RAX); Br(Cond.CZero(Reg.RAX), "ctz64_zero", "ctz64_nz")])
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
                ("clz_chk", seqList [Instr(X64.testRegReg Reg.RAX Reg.RAX); Br(Cond.CZero(Reg.RAX), "clz_zero", "clz_nz")])
                ("clz_zero", seqList [Instr(X64.movImm64 Reg.RAX 64UL); Goto("clz_done")])
                ("clz_nz", seqList [Instr(bsrRegReg Reg.RAX Reg.RAX); Instr(X64.movImm64 Reg.RCX 63UL); Instr(subRegReg Reg.RCX Reg.RAX); Instr(X64.movRegReg Reg.RAX Reg.RCX); Goto("clz_done")])
                ("clz_done", Nil)
            ]
        ]
    | LowIntrinsic(ICtz _), [a] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            LabelBlock [
                ("ctz_chk", seqList [Instr(X64.testRegReg Reg.RAX Reg.RAX); Br(Cond.CZero(Reg.RAX), "ctz_zero", "ctz_nz")])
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
            Instr(X64.subImm32 Reg.RSP size)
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
    | LowBuiltin("AllocPtr"), [] ->
        // GC pre-check: if R12 >= AllocEnd, collect before allocating
        if gcTrampolineAddr <> 0L then
            gcCheckCount <- gcCheckCount + 1
            let rootLocs =
                ctx.RootKinds
                |> Seq.choose (fun kv ->
                    if kv.Value then
                        match ctx.VRegLoc.TryGetValue(kv.Key) with
                        | true, loc -> Some loc
                        | _ -> None
                    else None)
                |> Seq.distinct
                |> Seq.toArray
            let rootCount = rootLocs.Length
            let rootBytes = rootCount * 8
            let rootFrameBytes = 16 + rootBytes
            // Save caller-saved regs plus RBX, then realign RSP before the reverse P/Invoke.
            let saves =
                [ Instr(X64.push Reg.RBX); Instr(X64.push Reg.RAX) ] @
                (allocatableRegs |> List.map (fun r -> Instr(X64.push r)))
            let restores =
                (allocatableRegs |> List.rev |> List.map (fun r -> Instr(X64.pop r))) @
                [ Instr(X64.pop Reg.RAX); Instr(X64.pop Reg.RBX) ]
            seqList [
                loadContextField Reg.RCX 8  // AllocEnd at ctx offset 8
                LabelBlock [
                    ("gc_c", Br(Cond.CLess(allocPtrReg, Reg.RCX), "gc_ok", "gc_trig"))
                    ("gc_trig", seqList [
                        storeContextField 0 allocPtrReg  // Write R12 to ctx.AllocPtr so GC sees real frontier
                        yield! saves
                        Instr(X64.subImm32 Reg.RSP rootFrameBytes)
                        loadContextField Reg.RDX 392
                        Instr(movMemReg Reg.RSP Reg.RDX)
                        Instr(X64.movImm64 Reg.RDX (uint64 rootCount))
                        Instr(movMemDisp8Reg Reg.RSP 8y Reg.RDX)
                        if rootCount > 0 then
                            seqList [
                                for i = 0 to rootCount - 1 do
                                    yield loadLocToReg rootLocs.[i] Reg.RDX
                                    let off = 16 + i * 8
                                    if off >= -128 && off <= 127 then
                                        yield Instr(movMemDisp8Reg Reg.RSP (int8 off) Reg.RDX)
                                    else
                                        yield Instr(movMemDisp32Reg Reg.RSP off Reg.RDX)
                            ]
                        else Nil
                        Instr(X64.movRegReg Reg.RDX Reg.RSP)
                        storeContextField 392 Reg.RDX
                        Instr(X64.movImm64 Reg.RDX (uint64 rootCount))
                        storeContextField 400 Reg.RDX
                        Instr(X64.movRegReg Reg.RBX Reg.RSP)
                        Instr(X64.movRegReg Reg.RDI Reg.RBP)
                        Instr(X64.movRegReg Reg.RSI Reg.RBX)
                        Instr(andImm32 Reg.RSP -16)
                        CallAddr gcTrampolineAddr
                        Instr(X64.movRegReg Reg.RSP Reg.RBX)
                        Instr(X64.movRegReg Reg.R15 Reg.RSP)
                        Instr(movRegMem Reg.RDX Reg.R15)
                        storeContextField 392 Reg.RDX
                        if rootFrameBytes > 0 then Instr(X64.addImm32 Reg.RSP rootFrameBytes) else Nil
                        yield! (allocatableRegs |> List.rev |> List.map (fun r -> Instr(X64.pop r)))
                        Instr(X64.pop Reg.RAX)
                        if rootCount > 0 then
                            seqList [
                                for i = 0 to rootCount - 1 do
                                    let off = 16 + i * 8
                                    if off >= -128 && off <= 127 then
                                        yield Instr(movRegMemDisp8 Reg.RDX Reg.R15 (int8 off))
                                    else
                                        yield Instr(movRegMemDisp32 Reg.RDX Reg.R15 off)
                                    yield storeRegToLoc rootLocs.[i] Reg.RDX
                            ]
                        else Nil
                        Instr(X64.pop Reg.RBX)
                        Instr(X64.xorRegReg Reg.RDX Reg.RDX)
                        storeContextField 400 Reg.RDX
                        loadContextField allocPtrReg 0  // Reload R12 after GC
                        Goto "gc_ok"
                    ])
                    ("gc_ok", Nil)
                ]
                Instr(X64.movRegReg Reg.RAX allocPtrReg)
            ]
        else
            Instr(X64.movRegReg Reg.RAX allocPtrReg)

    | LowBuiltin("AllocPtrSet"), [newValue] ->
        seqList [
            loadAtomTo ctx newValue Reg.RAX
            Instr(X64.movRegReg allocPtrReg Reg.RAX)
            storeContextField 0 allocPtrReg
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
            Instr(X64.subImm32 Reg.RAX contextSize)
        ]

    | LowBuiltin("MemCopy"), [dst; src; byteLen] ->
        seqList [
            Instr(X64.push Reg.RDI)
            Instr(X64.push Reg.RSI)
            loadAtomTo ctx dst Reg.RDI
            loadAtomTo ctx src Reg.RSI
            loadAtomTo ctx byteLen Reg.RCX
            Instr([| 0xFCuy |])       // cld
            Instr([| 0xF3uy; 0xA4uy |]) // rep movsb
            Instr(X64.pop Reg.RSI)
            Instr(X64.pop Reg.RDI)
            Instr(X64.xorRegReg Reg.RAX Reg.RAX)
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
                    Instr(andImm32 Reg.RDX 7)
                    Instr(X64.subImm32 Reg.RDX 1)
                    Br(Cond.CNotZero(Reg.RDX), "slow", "smi_chkB")
                ])
                // Strict Smi check for b: (b & 7) == 1
                ("smi_chkB", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImm32 Reg.RDX 7)
                    Instr(X64.subImm32 Reg.RDX 1)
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
                    Instr(X64.subImm32 Reg.RAX 1)
                    // Check overflow: does result fit in signed 32 bits?
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(X64.movsxd Reg.RDX)
                    Br(Cond.CNotEqual(Reg.RAX, Reg.RDX), "add_overflow", "add_ok")
                ])
                ("add_ok", seqList [
                    Instr(X64.addImm32 Reg.RSP 16)  // discard saved values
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
                    Instr(andImm32 Reg.RDX 7)
                    Instr(X64.subImm32 Reg.RDX 1)
                    Br(Cond.CNotZero(Reg.RDX), "slow", "smi_chkB")
                ])
                ("smi_chkB", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImm32 Reg.RDX 7)
                    Instr(X64.subImm32 Reg.RDX 1)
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
                    Instr(X64.addImm32 Reg.RAX 1)
                    // Check overflow: does result fit in signed 32 bits?
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(X64.movsxd Reg.RDX)
                    Br(Cond.CNotEqual(Reg.RAX, Reg.RDX), "sub_overflow", "sub_ok")
                ])
                ("sub_ok", seqList [
                    Instr(X64.addImm32 Reg.RSP 16)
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
                    Instr(andImm32 Reg.RDX 7)
                    Instr(X64.subImm32 Reg.RDX 1)
                    Br(Cond.CNotZero(Reg.RDX), "slow", "smi_chkB")
                ])
                ("smi_chkB", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImm32 Reg.RDX 7)
                    Instr(X64.subImm32 Reg.RDX 1)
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
                    Instr(X64.orImm32 Reg.RAX 1)
                    // Check if tagged result fits in signed 32-bit range
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(X64.movsxd Reg.RDX)
                    Br(Cond.CNotEqual(Reg.RAX, Reg.RDX), "mul_overflow", "mul_ok")
                ])
                ("mul_ok", seqList [
                    Instr(X64.addImm32 Reg.RSP 16)  // discard saved values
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
                    Instr(andImm32 Reg.RDX 7)
                    Instr(X64.subImm32 Reg.RDX 1)
                    Br(Cond.CNotZero(Reg.RDX), "slow", "smi_chkB")
                ])
                ("smi_chkB", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImm32 Reg.RDX 7)
                    Instr(X64.subImm32 Reg.RDX 1)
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
                    Instr(movMemDisp32Reg Reg.R12 0 Reg.RDX)
                    Instr(X64.movImm64 Reg.RCX 0x7FF8000000000000UL)
                    Instr(movMemDisp32Reg Reg.R12 4 Reg.RCX)
                    Instr(X64.movRegReg Reg.RAX Reg.R12)
                    Instr(subRegReg Reg.RAX Reg.R14)
                    Instr(X64.addImm32 Reg.R12 16)
                    Goto "done"
                ])
                ("pos_inf", seqList [
                    Instr(X64.xorRegReg Reg.RDX Reg.RDX)
                    Br(Cond.CLess(Reg.RAX, Reg.RDX), "neg_inf", "pos_inf_alloc")
                ])
                ("neg_inf", seqList [
                    Instr(X64.xorRegReg Reg.RDX Reg.RDX)
                    Instr(movMemDisp32Reg Reg.R12 0 Reg.RDX)
                    Instr(X64.movImm64 Reg.RCX 0xFFF0000000000000UL)
                    Instr(movMemDisp32Reg Reg.R12 4 Reg.RCX)
                    Instr(X64.movRegReg Reg.RAX Reg.R12)
                    Instr(subRegReg Reg.RAX Reg.R14)
                    Instr(X64.addImm32 Reg.R12 16)
                    Goto "done"
                ])
                ("pos_inf_alloc", seqList [
                    Instr(X64.xorRegReg Reg.RDX Reg.RDX)
                    Instr(movMemDisp32Reg Reg.R12 0 Reg.RDX)
                    Instr(X64.movImm64 Reg.RCX 0x7FF0000000000000UL)
                    Instr(movMemDisp32Reg Reg.R12 4 Reg.RCX)
                    Instr(X64.movRegReg Reg.RAX Reg.R12)
                    Instr(subRegReg Reg.RAX Reg.R14)
                    Instr(X64.addImm32 Reg.R12 16)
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
                    Instr(X64.orImm32 Reg.RAX 1)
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
                    Instr(movMemDisp32Reg Reg.R12 0 Reg.RDX)
                    Instr(movMemDisp32Reg Reg.R12 4 Reg.RAX)
                    Instr(X64.movRegReg Reg.RAX Reg.R12)
                    Instr(subRegReg Reg.RAX Reg.R14)
                    Instr(X64.addImm32 Reg.R12 16)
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
                    Instr(andImm32 Reg.RDX 7)
                    Instr(X64.subImm32 Reg.RDX 1)
                    Br(Cond.CNotZero(Reg.RDX), "slow", "smi_chkB")
                ])
                ("smi_chkB", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImm32 Reg.RDX 7)
                    Instr(X64.subImm32 Reg.RDX 1)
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
                    Instr(movMemDisp32Reg Reg.R12 0 Reg.RDX)
                    Instr(X64.movImm64 Reg.RCX 0x7FF8000000000000UL)
                    Instr(movMemDisp32Reg Reg.R12 4 Reg.RCX)
                    Instr(X64.movRegReg Reg.RAX Reg.R12)
                    Instr(subRegReg Reg.RAX Reg.R14)
                    Instr(X64.addImm32 Reg.R12 16)
                    Goto "done"
                ])
                ("ok", seqList [
                    Instr(cqo())
                    Instr(idivReg Reg.RCX)
                    Instr(X64.movRegReg Reg.RAX Reg.RDX)
                    Instr(X64.shlImm Reg.RAX 3)
                    Instr(X64.orImm32 Reg.RAX 1)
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
                    Instr(andImm32 Reg.RDX 1)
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
                    Instr(X64.addRegReg Reg.RDX Reg.R14)
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                ])
                // heapTag != 0 → not a number (string/object/etc), true
                ("bit_eq_numchk", Br(Cond.CNotZero(Reg.RDX), "true", "bit_eq_nan"))
                // It's a heap number. Load the float and check for NaN via ucomisd
                ("bit_eq_nan", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(X64.addRegReg Reg.RDX Reg.R14)
                    Instr(movsdXmmMemDisp8 Xmm.Xmm0 Reg.RDX 4y)
                    Instr(ucomisd Xmm.Xmm0 Xmm.Xmm0)  // NaN != NaN sets parity
                    Instr(setnp Reg.RDX)
                    Instr(movzxRegByte Reg.RDX Reg.RDX)
                    Instr(X64.addImm32 Reg.RDX 4)  // 4=false (NaN), 5=true (normal)
                    Instr(X64.movRegReg Reg.RAX Reg.RDX)
                    Goto "done"
                ])
                // 2. Type filter: (a | b) & 6 — if any bits 1-2 set, non-numeric singleton
                ("not_bit_eq", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(orRegReg Reg.RDX Reg.RCX)
                    Instr(andImm32 Reg.RDX 6)
                ])
                ("type_filter", Br(Cond.CNotZero(Reg.RDX), "false", "check_both_smi"))
                // 3. Both tags are 0 or 1. If both Smi (both & 1 = 1), false
                ("check_both_smi", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andRegReg Reg.RDX Reg.RCX)
                    Instr(andImm32 Reg.RDX 1)
                ])
                ("both_smi", Br(Cond.CNotZero(Reg.RDX), "false", "heap_check"))
                // 4. At least one is heap (tag 0). Check if it's a string.
                //    We need to find a heap value to read its heap tag.
                //    Check a first: if a is heap (tag & 1 = 0), read its heap tag.
                ("heap_check", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImm32 Reg.RDX 1)
                ])
                ("a_tag", Br(Cond.CNotZero(Reg.RDX), "a_smi_check_b", "a_is_heap"))
                // a is Smi, b must be heap (tag 0). Check b's heap tag is Number (0).
                ("a_smi_check_b", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(X64.addRegReg Reg.RDX Reg.R14)
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                ])
                ("a_smi_b_numchk", Br(Cond.CZero(Reg.RDX), "float", "false"))
                // a is heap: read heap tag (byte 0 of header)
                ("a_is_heap", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(X64.addRegReg Reg.RDX Reg.R14)
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    // heap tag 1 = String
                    Instr(X64.subImm32 Reg.RDX 1)
                ])
                // RDX = heapTag - 1. If string (1), RDX=0 → str_check_b
                // If number (0), RDX=0xFFFFFFFF. If object/fn/array (2+), RDX=1+
                ("a_str_chk", Br(Cond.CNotZero(Reg.RDX), "a_num_chk", "str_check_b"))
                // Only boxed numbers go to float; objects/functions/arrays → false
                ("a_num_chk", seqList [
                    Instr(X64.addImm32 Reg.RDX 1)
                ])
                ("a_is_num", Br(Cond.CZero(Reg.RDX), "a_num_check_b", "false"))
                // a is Number. b could be Smi (tag 1) → float, or heap → check heap tag
                ("a_num_check_b", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImm32 Reg.RDX 1)
                ])
                ("a_num_b_tag", Br(Cond.CNotZero(Reg.RDX), "float", "a_num_b_heap"))
                // b is heap. Check b's heap tag is Number (0).
                ("a_num_b_heap", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(X64.addRegReg Reg.RDX Reg.R14)
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                ])
                ("a_num_b_numchk", Br(Cond.CZero(Reg.RDX), "float", "false"))
                // a is string. Check if b is also a string.
                ("str_check_b", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImm32 Reg.RDX 1)
                ])
                ("b_tag_str", Br(Cond.CNotZero(Reg.RDX), "false", "b_is_heap_str"))
                ("b_is_heap_str", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(X64.addRegReg Reg.RDX Reg.R14)
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    Instr(X64.subImm32 Reg.RDX 1)
                ])
                ("b_str_chk", Br(Cond.CNotZero(Reg.RDX), "false", "str_compare"))
                // Both are strings. Compare content.
                // RAX = offset a (tag 0), RCX = offset b (tag 0)
                // Save allocatable registers used as scratch (R8, R9)
                ("str_compare", seqList [
                    Instr(X64.push Reg.R8)
                    Instr(X64.push Reg.R9)
                    Instr(X64.addRegReg Reg.RAX Reg.R14)  // abs ptr a
                    Instr(X64.addRegReg Reg.RCX Reg.R14)  // abs ptr b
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
                    Instr(X64.addImm32 Reg.RAX 4)
                    Instr(X64.addImm32 Reg.RCX 4)
                ])
                ("str_loop_test", Br(Cond.CZero(Reg.RDX), "str_exit_true", "str_cmp_char"))
                ("str_cmp_char", seqList [
                    Instr(movzxRegMemWord Reg.R8 Reg.RAX)  // char a
                    Instr(movzxRegMemWord Reg.R9 Reg.RCX)  // char b
                    Instr(X64.cmpRegReg Reg.R8 Reg.R9)
                ])
                ("str_char_cmp", Br(Cond.CNotEqual(Reg.R8, Reg.R9), "str_exit_false", "str_next"))
                ("str_next", seqList [
                    Instr(X64.addImm32 Reg.RAX 2)
                    Instr(X64.addImm32 Reg.RCX 2)
                    Instr(X64.subImm32 Reg.RDX 1)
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
                    Instr(andImm32 Reg.RDX 1)
                    Br(Cond.CZero(Reg.RDX), "float_a_heap", "float_a_smi")
                ])
                ("float_a_smi", seqList [
                    Instr(X64.movsxd Reg.RAX)
                    Instr(X64.sarImm Reg.RAX 3)
                    Instr(cvtsi2sdXmmReg Xmm.Xmm0 Reg.RAX)
                    Goto ("float_cvtB")
                ])
                ("float_a_heap", seqList [
                    Instr(X64.addRegReg Reg.RAX Reg.R14)
                    Instr(movsdXmmMemDisp8 Xmm.Xmm0 Reg.RAX 4y)
                    Goto ("float_cvtB")
                ])
                ("float_cvtB", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImm32 Reg.RDX 1)
                    Br(Cond.CZero(Reg.RDX), "float_b_heap", "float_b_smi")
                ])
                ("float_b_smi", seqList [
                    Instr(X64.movsxd Reg.RCX)
                    Instr(X64.sarImm Reg.RCX 3)
                    Instr(cvtsi2sdXmmReg Xmm.Xmm1 Reg.RCX)
                    Goto ("float_op")
                ])
                ("float_b_heap", seqList [
                    Instr(X64.addRegReg Reg.RCX Reg.R14)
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
                    Instr(X64.addImm32 Reg.RAX 4)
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
                    Instr(andImm32 Reg.RDX 1)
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
                    Instr(X64.addRegReg Reg.RDX Reg.R14)
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                ])
                // heapTag != 0 → not a number, bit-equal means false
                ("bit_eq_numchk", Br(Cond.CNotZero(Reg.RDX), "false", "bit_eq_nan"))
                // It's a heap number. Check for NaN
                ("bit_eq_nan", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(X64.addRegReg Reg.RDX Reg.R14)
                    Instr(movsdXmmMemDisp8 Xmm.Xmm0 Reg.RDX 4y)
                    Instr(ucomisd Xmm.Xmm0 Xmm.Xmm0)  // NaN sets parity
                    Instr(setp Reg.RDX)   // 1 if NaN (parity set)
                    Instr(movzxRegByte Reg.RDX Reg.RDX)
                    Instr(X64.addImm32 Reg.RDX 4)  // 5=true (NaN), 4=false (normal)
                    Instr(X64.movRegReg Reg.RAX Reg.RDX)
                    Goto "done"
                ])
                // 2. Type filter: (a | b) & 6 — non-numeric singleton → true
                ("not_bit_eq", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(orRegReg Reg.RDX Reg.RCX)
                    Instr(andImm32 Reg.RDX 6)
                ])
                ("type_filter", Br(Cond.CNotZero(Reg.RDX), "true", "check_both_smi"))
                // 3. Both Smi and bit-equal failed → true
                ("check_both_smi", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andRegReg Reg.RDX Reg.RCX)
                    Instr(andImm32 Reg.RDX 1)
                ])
                ("both_smi", Br(Cond.CNotZero(Reg.RDX), "true", "heap_check"))
                // 4. Check heap tag of a
                ("heap_check", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImm32 Reg.RDX 1)
                ])
                ("a_tag", Br(Cond.CNotZero(Reg.RDX), "a_smi_check_b", "a_is_heap"))
                // a is Smi, b must be heap. Check b's heap tag is Number (0).
                ("a_smi_check_b", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(X64.addRegReg Reg.RDX Reg.R14)
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                ])
                ("a_smi_b_numchk", Br(Cond.CZero(Reg.RDX), "float", "true"))
                ("a_is_heap", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(X64.addRegReg Reg.RDX Reg.R14)
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    Instr(X64.subImm32 Reg.RDX 1)
                ])
                // RDX = heapTag - 1. String(1)→0, Number(0)→0xFFFFFFFF, Object+(2+)→1+
                ("a_str_chk", Br(Cond.CNotZero(Reg.RDX), "a_num_chk", "str_check_b"))
                ("a_num_chk", seqList [
                    Instr(X64.addImm32 Reg.RDX 1)
                ])
                ("a_is_num", Br(Cond.CZero(Reg.RDX), "a_num_check_b", "true"))
                // a is Number. b could be Smi (tag 1) → float, or heap → check heap tag
                ("a_num_check_b", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImm32 Reg.RDX 1)
                ])
                ("a_num_b_tag", Br(Cond.CNotZero(Reg.RDX), "float", "a_num_b_heap"))
                // b is heap. Check b's heap tag is Number (0).
                ("a_num_b_heap", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(X64.addRegReg Reg.RDX Reg.R14)
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                ])
                ("a_num_b_numchk", Br(Cond.CZero(Reg.RDX), "float", "true"))
                ("str_check_b", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImm32 Reg.RDX 1)
                ])
                ("b_tag_str", Br(Cond.CNotZero(Reg.RDX), "true", "b_is_heap_str"))
                ("b_is_heap_str", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(X64.addRegReg Reg.RDX Reg.R14)
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    Instr(X64.subImm32 Reg.RDX 1)
                ])
                ("b_str_chk", Br(Cond.CNotZero(Reg.RDX), "true", "str_compare"))
                // String content comparison (inverted result)
                // Save allocatable registers used as scratch (R8, R9)
                ("str_compare", seqList [
                    Instr(X64.push Reg.R8)
                    Instr(X64.push Reg.R9)
                    Instr(X64.addRegReg Reg.RAX Reg.R14)
                    Instr(X64.addRegReg Reg.RCX Reg.R14)
                    Instr(movReg32Mem Reg.RDX Reg.RAX)
                    Instr(X64.shrImm Reg.RDX 8)
                    Instr(movReg32Mem Reg.R8 Reg.RCX)
                    Instr(X64.shrImm Reg.R8 8)
                    Instr(X64.cmpRegReg Reg.RDX Reg.R8)
                ])
                ("str_len_cmp", Br(Cond.CNotEqual(Reg.RDX, Reg.R8), "str_exit_true", "str_loop_init"))
                ("str_loop_init", seqList [
                    Instr(X64.addImm32 Reg.RAX 4)
                    Instr(X64.addImm32 Reg.RCX 4)
                ])
                ("str_loop_test", Br(Cond.CZero(Reg.RDX), "str_exit_false", "str_cmp_char"))
                ("str_cmp_char", seqList [
                    Instr(movzxRegMemWord Reg.R8 Reg.RAX)
                    Instr(movzxRegMemWord Reg.R9 Reg.RCX)
                    Instr(X64.cmpRegReg Reg.R8 Reg.R9)
                ])
                ("str_char_cmp", Br(Cond.CNotEqual(Reg.R8, Reg.R9), "str_exit_true", "str_next"))
                ("str_next", seqList [
                    Instr(X64.addImm32 Reg.RAX 2)
                    Instr(X64.addImm32 Reg.RCX 2)
                    Instr(X64.subImm32 Reg.RDX 1)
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
                    Instr(andImm32 Reg.RDX 1)
                    Br(Cond.CZero(Reg.RDX), "float_a_heap", "float_a_smi")
                ])
                ("float_a_smi", seqList [
                    Instr(X64.movsxd Reg.RAX)
                    Instr(X64.sarImm Reg.RAX 3)
                    Instr(cvtsi2sdXmmReg Xmm.Xmm0 Reg.RAX)
                    Goto ("float_cvtB")
                ])
                ("float_a_heap", seqList [
                    Instr(X64.addRegReg Reg.RAX Reg.R14)
                    Instr(movsdXmmMemDisp8 Xmm.Xmm0 Reg.RAX 4y)
                    Goto ("float_cvtB")
                ])
                ("float_cvtB", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImm32 Reg.RDX 1)
                    Br(Cond.CZero(Reg.RDX), "float_b_heap", "float_b_smi")
                ])
                ("float_b_smi", seqList [
                    Instr(X64.movsxd Reg.RCX)
                    Instr(X64.sarImm Reg.RCX 3)
                    Instr(cvtsi2sdXmmReg Xmm.Xmm1 Reg.RCX)
                    Goto ("float_op")
                ])
                ("float_b_heap", seqList [
                    Instr(X64.addRegReg Reg.RCX Reg.R14)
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
                // Bit-equal: check for NaN (NaN == NaN must be false)
                ("eq_bit_eq_nan", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImm32 Reg.RDX 1)
                ])
                ("eq_bit_eq_tag", Br(Cond.CNotZero(Reg.RDX), "eq_true", "eq_bit_eq_heap"))
                ("eq_bit_eq_heap", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(X64.addRegReg Reg.RDX Reg.R14)
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                ])
                // HeapTag.Number = 0; if not number, equal
                ("eq_bit_eq_numchk", Br(Cond.CNotZero(Reg.RDX), "eq_true", "eq_bit_eq_nantest"))
                ("eq_bit_eq_nantest", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(X64.addRegReg Reg.RDX Reg.R14)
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
                    Instr(andImm32 Reg.RDX 1)
                ])
                ("eq_smi_chk2", Br(Cond.CNotZero(Reg.RDX), "eq_pre_slow", "eq_nul_a"))
                // Check if a is null/undefined: (a & ~1) - 2 == 0
                ("eq_nul_a", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImm32 Reg.RDX -2)
                    Instr(X64.subImm32 Reg.RDX 2)
                ])
                ("eq_nul_a2", Br(Cond.CNotZero(Reg.RDX), "eq_pre_slow", "eq_nul_b"))
                // Check if b is null/undefined
                ("eq_nul_b", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImm32 Reg.RDX -2)
                    Instr(X64.subImm32 Reg.RDX 2)
                ])
                ("eq_nul_b2", Br(Cond.CNotZero(Reg.RDX), "eq_false", "eq_true"))
                // Save registers before ToPrimitive conversion + loose_eq
                ("eq_pre_slow", seqList [
                    storeContextField 0 allocPtrReg
                    yield! allocatableRegs |> List.map (fun reg -> Instr(X64.push reg))
                    if toPrimStrAddr <> 0L && fnApplyAddr <> 0L then
                        Goto "eq_conv_a"
                    else
                        Goto "eq_slow"
                ])
                // ToPrimitive conversion for operand A (RAX=a, RCX=b)
                ("eq_conv_a", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImm32 Reg.RDX 7)
                    Br(Cond.CNotZero(Reg.RDX), "eq_conv_b", "eq_conv_a_chknull")
                ])
                ("eq_conv_a_chknull", Br(Cond.CNotZero(Reg.RAX), "eq_conv_a_chkht", "eq_conv_b"))
                ("eq_conv_a_chkht", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(X64.addRegReg Reg.RDX Reg.R14)
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    // heapTag & 0xFE: 0 for Number(0)/String(1), non-zero for Object/Array/etc.
                    Instr(andImm32 Reg.RDX 0xFE)
                ])
                ("eq_conv_a_isobj", Br(Cond.CZero(Reg.RDX), "eq_conv_b", "eq_conv_a_chkb"))
                // a is an object: only convert if b is a primitive
                ("eq_conv_a_chkb", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImm32 Reg.RDX 7)
                    Br(Cond.CNotZero(Reg.RDX), "eq_conv_a_call", "eq_conv_a_chkb2")
                ])
                ("eq_conv_a_chkb2", seqList [
                    // b is also tag=0 heap: check if it's a primitive (Number/String)
                    Br(Cond.CNotZero(Reg.RCX), "eq_conv_a_chkb_ht", "eq_slow")
                ])
                ("eq_conv_a_chkb_ht", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(X64.addRegReg Reg.RDX Reg.R14)
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    Instr(andImm32 Reg.RDX 0xFE)
                    // 0 = Number/String (primitive) → convert a; nonzero = Object/Array → both objects, skip
                    Br(Cond.CZero(Reg.RDX), "eq_conv_a_call", "eq_slow")
                ])
                ("eq_conv_a_call", seqList [
                    Instr(X64.push Reg.RCX)   // save b
                    Instr(X64.push Reg.RAX)   // save original a for thisArg
                    storeContextField 0 allocPtrReg
                    // Try valueOf first (ToPrimitive default hint = "number" for objects)
                    if toPrimNumAddr <> 0L then
                        Instr(X64.push Reg.RAX)   // arg for to_primitive_number
                        Instr(X64.movImm64 Reg.RAX (uint64 toPrimNumAddr))
                        Instr(X64.callReg Reg.RAX)
                        Instr(X64.addImm32 Reg.RSP 8)
                        loadContextField allocPtrReg 0
                        Br(Cond.CNotZero(Reg.RAX), "eq_conv_a_apply", "eq_conv_a_trystr")
                    else
                        Goto "eq_conv_a_trystr"
                ])
                ("eq_conv_a_trystr", seqList [
                    // valueOf not found, try toString — original a still on stack top
                    Instr(X64.pop Reg.RAX)    // pop original a
                    Instr(X64.push Reg.RAX)   // re-push for later use
                    storeContextField 0 allocPtrReg
                    Instr(X64.push Reg.RAX)   // arg for to_primitive_string
                    Instr(X64.movImm64 Reg.RAX (uint64 toPrimStrAddr))
                    Instr(X64.callReg Reg.RAX)
                    Instr(X64.addImm32 Reg.RSP 8)
                    loadContextField allocPtrReg 0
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
                    storeContextField 0 allocPtrReg
                    Instr(X64.movImm64 Reg.RSI 3UL)  // undefined
                    Instr(X64.push Reg.RSI)   // argsArray = undefined
                    Instr(X64.push Reg.RDX)   // thisArg = original a
                    Instr(X64.push Reg.RAX)   // fn
                    Instr(X64.movImm64 Reg.RAX (uint64 fnApplyAddr))
                    Instr(X64.callReg Reg.RAX)
                    Instr(X64.addImm32 Reg.RSP 24)
                    loadContextField allocPtrReg 0
                    // RAX = result of ToPrimitive call; check if still an object
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImm32 Reg.RDX 7)
                    Br(Cond.CNotZero(Reg.RDX), "eq_conv_a_prim_ok", "eq_conv_a_chk_result")
                ])
                ("eq_conv_a_chk_result", seqList [
                    // tag=0: could be null(0), HeapNumber(ht=0), HeapString(ht=1), or still an Object
                    Br(Cond.CNotZero(Reg.RAX), "eq_conv_a_chk_ht", "eq_conv_a_prim_ok") // null is primitive
                ])
                ("eq_conv_a_chk_ht", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(X64.addRegReg Reg.RDX Reg.R14)
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    // ht 0=Number, 1=String → primitive; ht >= 2 → still object, try toString
                    Instr(X64.movImm32 Reg.RSI 2u)
                    Br(Cond.CBelow(Reg.RDX, Reg.RSI), "eq_conv_a_prim_ok", "eq_conv_a_fallback_str")
                ])
                ("eq_conv_a_fallback_str", seqList [
                    // valueOf returned an object; try toString on original a
                    Instr(X64.pop Reg.RAX)   // pop original a (re-pushed earlier)
                    Instr(X64.push Reg.RAX)  // re-push again
                    storeContextField 0 allocPtrReg
                    Instr(X64.push Reg.RAX)   // arg for to_primitive_string
                    Instr(X64.movImm64 Reg.RAX (uint64 toPrimStrAddr))
                    Instr(X64.callReg Reg.RAX)
                    Instr(X64.addImm32 Reg.RSP 8)
                    loadContextField allocPtrReg 0
                    Br(Cond.CNotZero(Reg.RAX), "eq_conv_a_apply_str", "eq_conv_a_prim_ok_orig")
                ])
                ("eq_conv_a_apply_str", seqList [
                    Instr(X64.pop Reg.RDX)   // RDX = original a (thisArg)
                    storeContextField 0 allocPtrReg
                    Instr(X64.movImm64 Reg.RSI 3UL)
                    Instr(X64.push Reg.RSI)
                    Instr(X64.push Reg.RDX)
                    Instr(X64.push Reg.RAX)
                    Instr(X64.movImm64 Reg.RAX (uint64 fnApplyAddr))
                    Instr(X64.callReg Reg.RAX)
                    Instr(X64.addImm32 Reg.RSP 24)
                    loadContextField allocPtrReg 0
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
                    Instr(X64.addImm32 Reg.RSP 8)  // discard saved original a
                    Instr(X64.pop Reg.RCX)   // restore b
                    Goto "eq_conv_b"
                ])
                // ToPrimitive conversion for operand B (RAX=a, RCX=b)
                ("eq_conv_b", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImm32 Reg.RDX 7)
                    Br(Cond.CNotZero(Reg.RDX), "eq_slow", "eq_conv_b_chknull")
                ])
                ("eq_conv_b_chknull", Br(Cond.CNotZero(Reg.RCX), "eq_conv_b_chkht", "eq_slow"))
                ("eq_conv_b_chkht", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(X64.addRegReg Reg.RDX Reg.R14)
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    Instr(andImm32 Reg.RDX 0xFE)
                ])
                ("eq_conv_b_isobj", Br(Cond.CZero(Reg.RDX), "eq_slow", "eq_conv_b_call"))
                ("eq_conv_b_call", seqList [
                    Instr(X64.push Reg.RAX)   // save converted a
                    Instr(X64.push Reg.RCX)   // save original b for thisArg
                    storeContextField 0 allocPtrReg
                    // Try valueOf first (ToPrimitive default hint = "number" for objects)
                    if toPrimNumAddr <> 0L then
                        Instr(X64.push Reg.RCX)   // arg for to_primitive_number
                        Instr(X64.movImm64 Reg.RAX (uint64 toPrimNumAddr))
                        Instr(X64.callReg Reg.RAX)
                        Instr(X64.addImm32 Reg.RSP 8)
                        loadContextField allocPtrReg 0
                        Br(Cond.CNotZero(Reg.RAX), "eq_conv_b_apply", "eq_conv_b_trystr")
                    else
                        Goto "eq_conv_b_trystr"
                ])
                ("eq_conv_b_trystr", seqList [
                    // valueOf not found, try toString — original b still on stack top
                    Instr(X64.pop Reg.RCX)    // pop original b
                    Instr(X64.push Reg.RCX)   // re-push for later use
                    storeContextField 0 allocPtrReg
                    Instr(X64.push Reg.RCX)   // arg for to_primitive_string
                    Instr(X64.movImm64 Reg.RAX (uint64 toPrimStrAddr))
                    Instr(X64.callReg Reg.RAX)
                    Instr(X64.addImm32 Reg.RSP 8)
                    loadContextField allocPtrReg 0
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
                    storeContextField 0 allocPtrReg
                    Instr(X64.movImm64 Reg.RSI 3UL)
                    Instr(X64.push Reg.RSI)
                    Instr(X64.push Reg.RDX)
                    Instr(X64.push Reg.RAX)
                    Instr(X64.movImm64 Reg.RAX (uint64 fnApplyAddr))
                    Instr(X64.callReg Reg.RAX)
                    Instr(X64.addImm32 Reg.RSP 24)
                    loadContextField allocPtrReg 0
                    // Check if result is still an object
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImm32 Reg.RDX 7)
                    Br(Cond.CNotZero(Reg.RDX), "eq_conv_b_prim_ok", "eq_conv_b_chk_result")
                ])
                ("eq_conv_b_chk_result", seqList [
                    Br(Cond.CNotZero(Reg.RAX), "eq_conv_b_chk_ht2", "eq_conv_b_prim_ok")
                ])
                ("eq_conv_b_chk_ht2", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(X64.addRegReg Reg.RDX Reg.R14)
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    Instr(X64.movImm32 Reg.RSI 2u)
                    Br(Cond.CBelow(Reg.RDX, Reg.RSI), "eq_conv_b_prim_ok", "eq_conv_b_fallback_str")
                ])
                ("eq_conv_b_fallback_str", seqList [
                    // valueOf returned object; try toString on original b
                    Instr(X64.pop Reg.RCX)   // pop original b
                    Instr(X64.push Reg.RCX)  // re-push
                    storeContextField 0 allocPtrReg
                    Instr(X64.push Reg.RCX)
                    Instr(X64.movImm64 Reg.RAX (uint64 toPrimStrAddr))
                    Instr(X64.callReg Reg.RAX)
                    Instr(X64.addImm32 Reg.RSP 8)
                    loadContextField allocPtrReg 0
                    Br(Cond.CNotZero(Reg.RAX), "eq_conv_b_apply_str", "eq_conv_b_prim_ok_orig")
                ])
                ("eq_conv_b_apply_str", seqList [
                    Instr(X64.pop Reg.RDX)   // original b (thisArg)
                    storeContextField 0 allocPtrReg
                    Instr(X64.movImm64 Reg.RSI 3UL)
                    Instr(X64.push Reg.RSI)
                    Instr(X64.push Reg.RDX)
                    Instr(X64.push Reg.RAX)
                    Instr(X64.movImm64 Reg.RAX (uint64 fnApplyAddr))
                    Instr(X64.callReg Reg.RAX)
                    Instr(X64.addImm32 Reg.RSP 24)
                    loadContextField allocPtrReg 0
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
                    Instr(X64.addImm32 Reg.RSP 8)  // discard saved original b
                    Instr(X64.pop Reg.RAX)   // restore converted a
                    Goto "eq_slow"
                ])
                // Slow path: handles boolean coercion, string-to-number, etc.
                // allocatableRegs already pushed by eq_pre_slow
                ("eq_slow", seqList [
                    storeContextField 0 allocPtrReg
                    Instr(X64.subImm32 Reg.RSP 8)
                    Instr(X64.push Reg.RCX)
                    Instr(X64.push Reg.RAX)
                    Instr(X64.movImm64 Reg.RAX (uint64 slowAddr))
                    Instr(X64.callReg Reg.RAX)
                    Instr(X64.addImm32 Reg.RSP 24)
                    yield! allocatableRegs |> List.rev |> List.map (fun reg -> Instr(X64.pop reg))
                    loadContextField allocPtrReg 0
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
                ("ne_bit_eq_nan", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImm32 Reg.RDX 1)
                ])
                ("ne_bit_eq_tag", Br(Cond.CNotZero(Reg.RDX), "ne_false", "ne_bit_eq_heap"))
                ("ne_bit_eq_heap", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(X64.addRegReg Reg.RDX Reg.R14)
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                ])
                // HeapTag.Number = 0; if not number, not-equal is false (they're equal)
                ("ne_bit_eq_numchk", Br(Cond.CNotZero(Reg.RDX), "ne_false", "ne_bit_eq_nantest"))
                ("ne_bit_eq_nantest", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(X64.addRegReg Reg.RDX Reg.R14)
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
                    Instr(andImm32 Reg.RDX 1)
                ])
                ("ne_smi_chk2", Br(Cond.CNotZero(Reg.RDX), "ne_pre_slow", "ne_nul_a"))
                ("ne_nul_a", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImm32 Reg.RDX -2)
                    Instr(X64.subImm32 Reg.RDX 2)
                ])
                ("ne_nul_a2", Br(Cond.CNotZero(Reg.RDX), "ne_pre_slow", "ne_nul_b"))
                ("ne_nul_b", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImm32 Reg.RDX -2)
                    Instr(X64.subImm32 Reg.RDX 2)
                ])
                ("ne_nul_b2", Br(Cond.CNotZero(Reg.RDX), "ne_true", "ne_false"))
                ("ne_pre_slow", seqList [
                    storeContextField 0 allocPtrReg
                    yield! allocatableRegs |> List.map (fun reg -> Instr(X64.push reg))
                    if toPrimStrAddr <> 0L && fnApplyAddr <> 0L then
                        Goto "ne_conv_a"
                    else
                        Goto "ne_slow"
                ])
                // ToPrimitive conversion for operand A
                ("ne_conv_a", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImm32 Reg.RDX 7)
                    Br(Cond.CNotZero(Reg.RDX), "ne_conv_b", "ne_conv_a_chknull")
                ])
                ("ne_conv_a_chknull", Br(Cond.CNotZero(Reg.RAX), "ne_conv_a_chkht", "ne_conv_b"))
                ("ne_conv_a_chkht", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(X64.addRegReg Reg.RDX Reg.R14)
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    Instr(andImm32 Reg.RDX 0xFE)
                ])
                ("ne_conv_a_isobj", Br(Cond.CZero(Reg.RDX), "ne_conv_b", "ne_conv_a_chkb"))
                ("ne_conv_a_chkb", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImm32 Reg.RDX 7)
                    Br(Cond.CNotZero(Reg.RDX), "ne_conv_a_call", "ne_conv_a_chkb2")
                ])
                ("ne_conv_a_chkb2", seqList [
                    Br(Cond.CNotZero(Reg.RCX), "ne_conv_a_chkb_ht", "ne_slow")
                ])
                ("ne_conv_a_chkb_ht", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(X64.addRegReg Reg.RDX Reg.R14)
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    Instr(andImm32 Reg.RDX 0xFE)
                    Br(Cond.CZero(Reg.RDX), "ne_conv_a_call", "ne_slow")
                ])
                ("ne_conv_a_call", seqList [
                    Instr(X64.push Reg.RCX)
                    Instr(X64.push Reg.RAX)
                    storeContextField 0 allocPtrReg
                    // Try valueOf first (ToPrimitive default hint = "number" for objects)
                    if toPrimNumAddr <> 0L then
                        Instr(X64.push Reg.RAX)
                        Instr(X64.movImm64 Reg.RAX (uint64 toPrimNumAddr))
                        Instr(X64.callReg Reg.RAX)
                        Instr(X64.addImm32 Reg.RSP 8)
                        loadContextField allocPtrReg 0
                        Br(Cond.CNotZero(Reg.RAX), "ne_conv_a_apply", "ne_conv_a_trystr")
                    else
                        Goto "ne_conv_a_trystr"
                ])
                ("ne_conv_a_trystr", seqList [
                    Instr(X64.pop Reg.RAX)    // pop original a
                    Instr(X64.push Reg.RAX)   // re-push
                    storeContextField 0 allocPtrReg
                    Instr(X64.push Reg.RAX)
                    Instr(X64.movImm64 Reg.RAX (uint64 toPrimStrAddr))
                    Instr(X64.callReg Reg.RAX)
                    Instr(X64.addImm32 Reg.RSP 8)
                    loadContextField allocPtrReg 0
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
                    storeContextField 0 allocPtrReg
                    Instr(X64.movImm64 Reg.RSI 3UL)
                    Instr(X64.push Reg.RSI)
                    Instr(X64.push Reg.RDX)
                    Instr(X64.push Reg.RAX)
                    Instr(X64.movImm64 Reg.RAX (uint64 fnApplyAddr))
                    Instr(X64.callReg Reg.RAX)
                    Instr(X64.addImm32 Reg.RSP 24)
                    loadContextField allocPtrReg 0
                    // Check if result is still an object
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImm32 Reg.RDX 7)
                    Br(Cond.CNotZero(Reg.RDX), "ne_conv_a_prim_ok", "ne_conv_a_chk_result")
                ])
                ("ne_conv_a_chk_result", seqList [
                    Br(Cond.CNotZero(Reg.RAX), "ne_conv_a_chk_ht", "ne_conv_a_prim_ok")
                ])
                ("ne_conv_a_chk_ht", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(X64.addRegReg Reg.RDX Reg.R14)
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    Instr(X64.movImm32 Reg.RSI 2u)
                    Br(Cond.CBelow(Reg.RDX, Reg.RSI), "ne_conv_a_prim_ok", "ne_conv_a_fallback_str")
                ])
                ("ne_conv_a_fallback_str", seqList [
                    Instr(X64.pop Reg.RAX)   // pop original a
                    Instr(X64.push Reg.RAX)  // re-push
                    storeContextField 0 allocPtrReg
                    Instr(X64.push Reg.RAX)
                    Instr(X64.movImm64 Reg.RAX (uint64 toPrimStrAddr))
                    Instr(X64.callReg Reg.RAX)
                    Instr(X64.addImm32 Reg.RSP 8)
                    loadContextField allocPtrReg 0
                    Br(Cond.CNotZero(Reg.RAX), "ne_conv_a_apply_str", "ne_conv_a_prim_ok_orig")
                ])
                ("ne_conv_a_apply_str", seqList [
                    Instr(X64.pop Reg.RDX)
                    storeContextField 0 allocPtrReg
                    Instr(X64.movImm64 Reg.RSI 3UL)
                    Instr(X64.push Reg.RSI)
                    Instr(X64.push Reg.RDX)
                    Instr(X64.push Reg.RAX)
                    Instr(X64.movImm64 Reg.RAX (uint64 fnApplyAddr))
                    Instr(X64.callReg Reg.RAX)
                    Instr(X64.addImm32 Reg.RSP 24)
                    loadContextField allocPtrReg 0
                    Instr(X64.pop Reg.RCX)
                    Goto "ne_conv_b"
                ])
                ("ne_conv_a_prim_ok_orig", seqList [
                    Instr(X64.pop Reg.RAX)
                    Instr(X64.pop Reg.RCX)
                    Goto "ne_conv_b"
                ])
                ("ne_conv_a_prim_ok", seqList [
                    Instr(X64.addImm32 Reg.RSP 8)  // discard saved original a
                    Instr(X64.pop Reg.RCX)
                    Goto "ne_conv_b"
                ])
                // ToPrimitive conversion for operand B
                ("ne_conv_b", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImm32 Reg.RDX 7)
                    Br(Cond.CNotZero(Reg.RDX), "ne_slow", "ne_conv_b_chknull")
                ])
                ("ne_conv_b_chknull", Br(Cond.CNotZero(Reg.RCX), "ne_conv_b_chkht", "ne_slow"))
                ("ne_conv_b_chkht", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(X64.addRegReg Reg.RDX Reg.R14)
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    Instr(andImm32 Reg.RDX 0xFE)
                ])
                ("ne_conv_b_isobj", Br(Cond.CZero(Reg.RDX), "ne_slow", "ne_conv_b_call"))
                ("ne_conv_b_call", seqList [
                    Instr(X64.push Reg.RAX)
                    Instr(X64.push Reg.RCX)
                    storeContextField 0 allocPtrReg
                    // Try valueOf first (ToPrimitive default hint = "number" for objects)
                    if toPrimNumAddr <> 0L then
                        Instr(X64.push Reg.RCX)
                        Instr(X64.movImm64 Reg.RAX (uint64 toPrimNumAddr))
                        Instr(X64.callReg Reg.RAX)
                        Instr(X64.addImm32 Reg.RSP 8)
                        loadContextField allocPtrReg 0
                        Br(Cond.CNotZero(Reg.RAX), "ne_conv_b_apply", "ne_conv_b_trystr")
                    else
                        Goto "ne_conv_b_trystr"
                ])
                ("ne_conv_b_trystr", seqList [
                    Instr(X64.pop Reg.RCX)    // pop original b
                    Instr(X64.push Reg.RCX)   // re-push
                    storeContextField 0 allocPtrReg
                    Instr(X64.push Reg.RCX)
                    Instr(X64.movImm64 Reg.RAX (uint64 toPrimStrAddr))
                    Instr(X64.callReg Reg.RAX)
                    Instr(X64.addImm32 Reg.RSP 8)
                    loadContextField allocPtrReg 0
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
                    storeContextField 0 allocPtrReg
                    Instr(X64.movImm64 Reg.RSI 3UL)
                    Instr(X64.push Reg.RSI)
                    Instr(X64.push Reg.RDX)
                    Instr(X64.push Reg.RAX)
                    Instr(X64.movImm64 Reg.RAX (uint64 fnApplyAddr))
                    Instr(X64.callReg Reg.RAX)
                    Instr(X64.addImm32 Reg.RSP 24)
                    loadContextField allocPtrReg 0
                    // Check if result is still an object
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImm32 Reg.RDX 7)
                    Br(Cond.CNotZero(Reg.RDX), "ne_conv_b_prim_ok", "ne_conv_b_chk_result")
                ])
                ("ne_conv_b_chk_result", seqList [
                    Br(Cond.CNotZero(Reg.RAX), "ne_conv_b_chk_ht2", "ne_conv_b_prim_ok")
                ])
                ("ne_conv_b_chk_ht2", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(X64.addRegReg Reg.RDX Reg.R14)
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    Instr(X64.movImm32 Reg.RSI 2u)
                    Br(Cond.CBelow(Reg.RDX, Reg.RSI), "ne_conv_b_prim_ok", "ne_conv_b_fallback_str")
                ])
                ("ne_conv_b_fallback_str", seqList [
                    Instr(X64.pop Reg.RCX)   // pop original b
                    Instr(X64.push Reg.RCX)  // re-push
                    storeContextField 0 allocPtrReg
                    Instr(X64.push Reg.RCX)
                    Instr(X64.movImm64 Reg.RAX (uint64 toPrimStrAddr))
                    Instr(X64.callReg Reg.RAX)
                    Instr(X64.addImm32 Reg.RSP 8)
                    loadContextField allocPtrReg 0
                    Br(Cond.CNotZero(Reg.RAX), "ne_conv_b_apply_str", "ne_conv_b_prim_ok_orig")
                ])
                ("ne_conv_b_apply_str", seqList [
                    Instr(X64.pop Reg.RDX)
                    storeContextField 0 allocPtrReg
                    Instr(X64.movImm64 Reg.RSI 3UL)
                    Instr(X64.push Reg.RSI)
                    Instr(X64.push Reg.RDX)
                    Instr(X64.push Reg.RAX)
                    Instr(X64.movImm64 Reg.RAX (uint64 fnApplyAddr))
                    Instr(X64.callReg Reg.RAX)
                    Instr(X64.addImm32 Reg.RSP 24)
                    loadContextField allocPtrReg 0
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
                    Instr(X64.addImm32 Reg.RSP 8)  // discard saved original b
                    Instr(X64.pop Reg.RAX)
                    Goto "ne_slow"
                ])
                ("ne_slow", seqList [
                    storeContextField 0 allocPtrReg
                    Instr(X64.subImm32 Reg.RSP 8)
                    Instr(X64.push Reg.RCX)
                    Instr(X64.push Reg.RAX)
                    Instr(X64.movImm64 Reg.RAX (uint64 slowAddr))
                    Instr(X64.callReg Reg.RAX)
                    Instr(X64.addImm32 Reg.RSP 24)
                    yield! allocatableRegs |> List.rev |> List.map (fun reg -> Instr(X64.pop reg))
                    loadContextField allocPtrReg 0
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
            Instr(andImm32 Reg.RDX 1)
            LabelBlock [
                ("smi_chk", Br(Cond.CZero(Reg.RDX), "float", "smi"))
                ("smi", seqList [
                    // Check if Smi is 0 (tagged value = 1): -0 must be HeapNumber
                    // Subtract 1 from copy to check: (val - 1) == 0 means Smi(0)
                    Instr(X64.movRegReg Reg.RAX Reg.RCX)
                    Instr(X64.addImm32 Reg.RAX -1) // sub 1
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
                            Instr(movMemDisp32Reg Reg.R12 0 Reg.RDX) // header: tag=0 (Number)
                            Instr(X64.movImm64 Reg.RAX 0x8000000000000000UL) // -0.0 bits
                            Instr(movMemDisp32Reg Reg.R12 4 Reg.RAX)
                            Instr(X64.movRegReg Reg.RAX Reg.R12)
                            Instr(subRegReg Reg.RAX Reg.R14)
                            Instr(X64.addImm32 Reg.R12 16)
                            Goto "done_inner"
                        ])
                        ("done_inner", Goto "done")
                    ]
                ])
                ("float", seqList [
                    // HeapNumber: load float64, negate via 0.0 - x, alloc HeapNumber
                    Instr(X64.addRegReg Reg.RCX Reg.R14)
                    Instr(movsdXmmMemDisp8 Xmm.Xmm1 Reg.RCX 4y)
                    Instr(X64.xorRegReg Reg.RAX Reg.RAX)
                    Instr(cvtsi2sdXmmReg Xmm.Xmm0 Reg.RAX)
                    Instr(subsdXmmXmm Xmm.Xmm0 Xmm.Xmm1)
                    Instr(movqRegXmm Reg.RAX Xmm.Xmm0)
                    // Allocate HeapNumber
                    Instr(X64.xorRegReg Reg.RDX Reg.RDX)
                    Instr(movMemDisp32Reg Reg.R12 0 Reg.RDX)
                    Instr(movMemDisp32Reg Reg.R12 4 Reg.RAX)
                    Instr(X64.movRegReg Reg.RAX Reg.R12)
                    Instr(subRegReg Reg.RAX Reg.R14)
                    Instr(X64.addImm32 Reg.R12 16)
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
            Instr(X64.cmpImm32 Reg.RAX 5)
            Instr(setl Reg.RAX)
            Instr(movzxRegByte Reg.RAX Reg.RAX)
            Instr(X64.addImm32 Reg.RAX 4)
        ]

    | LowJsOp(JsAnd), [a; b] ->
        // Logical AND: returns a if falsy (value < 5), else b
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(X64.cmpImm32 Reg.RAX 5)
            Instr(X64.cmovge Reg.RAX Reg.RCX)
        ]

    | LowJsOp(JsOr), [a; b] ->
        // Logical OR: returns a if truthy (value >= 5), else b
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(X64.cmpImm32 Reg.RAX 5)
            Instr(X64.cmovl Reg.RAX Reg.RCX)
        ]

    | LowJsOp(JsNullCoalesce), [a; b] ->
        // Nullish coalescing: returns a unless a is null(2) or undefined(3)
        // Check: (a == 2 || a == 3) ? b : a
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            // Check for null (2)
            Instr(X64.cmpImm32 Reg.RAX 2)
            Instr(X64.cmove Reg.RAX Reg.RCX)
            // Check for undefined (3)
            Instr(X64.cmpImm32 Reg.RAX 3)
            Instr(X64.cmove Reg.RAX Reg.RCX)
        ]

    | LowJsOp(JsTypeOf), [a] ->
        genPrimop ctx builtins (LowBuiltin "js_typeof") [a]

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
            storeContextField 192 Reg.RAX  // Context.ExceptionValue
        ]

    // Load and consume exception value from context (handler reads this after
    // throw). Once a catch binding has been materialized, the exception is
    // handled; leaving it in Context.ExceptionValue makes later protected
    // calls/microtasks observe a stale throw.
    | LowBuiltin("load_exn_value"), _ ->
        seqList [
            loadContextField Reg.RAX 192  // Context.ExceptionValue
            Instr(X64.xorRegReg Reg.RCX Reg.RCX)
            storeContextField 192 Reg.RCX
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
                Instr(andImm32 Reg.RDX 7)
                Br(Cond.CNotZero Reg.RDX, doneLabel, checkNonNull)
            ])
            (checkNonNull,
                Br(Cond.CZero Reg.RAX, doneLabel, checkForward))
            (checkForward, seqList [
                Instr(X64.movRegReg Reg.RCX Reg.RAX)
                Instr(X64.addRegReg Reg.RCX heapBaseReg)
                Instr(movzxRegMemByte Reg.RDX Reg.RCX)
                Instr(X64.subImm32 Reg.RDX 7)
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
        loadContextField Reg.RAX 224  // ContextOffsets.ArrayProtoAddr

    | LowBuiltin("load_string_prototype"), _ ->
        loadContextField Reg.RAX 200  // ContextOffsets.StringProtoAddr

    // Pre-compiled builtins - look up address and generate call
    // Must save/restore caller-saved registers (R8-R11, RDX) since builtins clobber them
    | LowBuiltin(name), _ when BuiltinRegistry.isRegistered builtins name ->
        let addr = BuiltinRegistry.getAddress builtins name
        // Save ALL allocatable regs unconditionally. In loops, regs allocated
        // after this call (later in the loop body) are live on re-entry.
        let allocatedCallerSaved = allocatableRegs
        // Push args in reverse order (stack calling convention)
        // Use RCX for loading args to avoid clobbering saved registers
        let pushArgs = args |> List.rev |> List.map (fun arg ->
            seqList [
                loadAtomTo ctx arg Reg.RCX
                Instr(X64.push Reg.RCX)
            ])
        let argBytes = List.length args * 8
        // Only calls that can safepoint need to publish a temporary root frame.
        // Register preservation is still unconditional because this is a normal
        // call across the JIT/runtime ABI.
        let useRootChain = BuiltinRegistry.maySafepoint builtins name
        if useRootChain then
            let rootLocs =
                ctx.RootKinds
                |> Seq.choose (fun kv ->
                    if kv.Value then
                        match ctx.VRegLoc.TryGetValue(kv.Key) with
                        | true, loc -> Some loc
                        | _ -> None
                    else None)
                |> Seq.distinct
                |> Seq.toArray
            let rootCount = rootLocs.Length
            let rootBytes = rootCount * 8
            let rootFrameBytes = 16 + rootBytes
            let totalPushes = allocatedCallerSaved.Length + List.length args + (rootFrameBytes / 8)
            let alignPad = if totalPushes % 2 = 1 then 8 else 0
            seqList [
                yield loadContextField Reg.RCX 0
                yield Instr(X64.cmpRegReg Reg.RCX allocPtrReg)
                yield Instr(X64.jleRel32 3)
                yield Instr(X64.movRegReg allocPtrReg Reg.RCX)
                yield storeContextField 0 allocPtrReg
                yield! allocatedCallerSaved |> List.map (fun reg -> Instr(X64.push reg))
                yield Instr(X64.subImm32 Reg.RSP rootFrameBytes)
                yield loadContextField Reg.RDX 392
                yield Instr(movMemReg Reg.RSP Reg.RDX)
                yield Instr(X64.movImm64 Reg.RDX (uint64 rootCount))
                yield Instr(movMemDisp8Reg Reg.RSP 8y Reg.RDX)
                for i = 0 to rootCount - 1 do
                    yield loadLocToReg rootLocs.[i] Reg.RDX
                    let off = 16 + i * 8
                    if off >= -128 && off <= 127 then
                        yield Instr(movMemDisp8Reg Reg.RSP (int8 off) Reg.RDX)
                    else
                        yield Instr(movMemDisp32Reg Reg.RSP off Reg.RDX)
                yield Instr(X64.movRegReg Reg.RDX Reg.RSP)
                yield storeContextField 392 Reg.RDX
                yield Instr(X64.movImm64 Reg.RDX (uint64 rootCount))
                yield storeContextField 400 Reg.RDX
                yield (if alignPad > 0 then Instr(X64.subImm32 Reg.RSP alignPad) else Nil)
                yield! pushArgs
                yield Instr(X64.movImm64 Reg.RAX (uint64 addr))
                yield Instr(X64.callReg Reg.RAX)
                if argBytes + alignPad > 0 then
                    yield Instr(X64.addImm32 Reg.RSP (argBytes + alignPad))
                yield Instr(X64.movRegReg Reg.R15 Reg.RSP)
                yield Instr(movRegMem Reg.RDX Reg.R15)
                yield storeContextField 392 Reg.RDX
                yield Instr(X64.addImm32 Reg.RSP rootFrameBytes)
                yield! allocatedCallerSaved |> List.rev |> List.map (fun reg -> Instr(X64.pop reg))
                for i = 0 to rootCount - 1 do
                    let off = 16 + i * 8
                    if off >= -128 && off <= 127 then
                        yield Instr(movRegMemDisp8 Reg.RDX Reg.R15 (int8 off))
                    else
                        yield Instr(movRegMemDisp32 Reg.RDX Reg.R15 off)
                    yield storeRegToLoc rootLocs.[i] Reg.RDX
                yield Instr(X64.xorRegReg Reg.RDX Reg.RDX)
                yield storeContextField 400 Reg.RDX
                yield loadContextField allocPtrReg 0
            ]
        else
            let totalPushes = allocatedCallerSaved.Length + List.length args
            let alignPad = if totalPushes % 2 = 1 then 8 else 0
            seqList [
                // Sync R12→context[0] before call. Use MAX(R12, context[0]) because
                // CPS builtins may advance context[0] via store64i without updating R12.
                yield loadContextField Reg.RCX 0
                yield Instr(X64.cmpRegReg Reg.RCX allocPtrReg)
                yield Instr(X64.jleRel32 3)
                yield Instr(X64.movRegReg allocPtrReg Reg.RCX)
                yield storeContextField 0 allocPtrReg
                yield! allocatedCallerSaved |> List.map (fun reg -> Instr(X64.push reg))
                yield (if alignPad > 0 then Instr(X64.subImm32 Reg.RSP alignPad) else Nil)
                yield! pushArgs
                yield Instr(X64.movImm64 Reg.RAX (uint64 addr))
                yield Instr(X64.callReg Reg.RAX)
                if argBytes + alignPad > 0 then
                    yield Instr(X64.addImm32 Reg.RSP (argBytes + alignPad))
                yield! allocatedCallerSaved |> List.rev |> List.map (fun reg -> Instr(X64.pop reg))
                yield loadContextField allocPtrReg 0
            ]

    | _ -> failwithf "Invalid primop: %A with %d args" primop (List.length args)

/// Process linear LowIR nodes in a tight loop, returning the first non-linear node.
let compileLinear (ctx: AllocCtx) (builtins: BuiltinRegistry) (acc: ResizeArray<S>) (startExpr: Expr) : Expr =
    let mutable current = startExpr
    let mutable running = true
    while running do
        match current with
        | LetAtom(vr, atom, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- atomIsRoot ctx atom
            acc.Add(loadAtom ctx atom)
            acc.Add(storeTo ctx loc)
            current <- body
        | LetPrim(vr, LowBuiltin("AllocPtr"), [], body) ->
            current <- LetAllocPtr(vr, body)
        | LetPrim(vr, primop, args, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- classifyPrimResult ctx primop
            acc.Add(genPrimop ctx builtins primop args)
            acc.Add(storeTo ctx loc)
            current <- body
        | LetLoad(vr, width, ptr, body) ->
            let loc = allocate ctx vr
            // Only 32-bit loads can yield compressed heap refs; W8/W16 results
            // (chars, flag bytes) are raw ints and must never be root-marked —
            // a char code ≡ 0 mod 8 aliases a young-space offset and the GC
            // would "evacuate" it (see classifyPrimResult comment).
            ctx.RootKinds.[vr] <- (width = W32)
            acc.Add(loadAtomTo ctx ptr Reg.RAX)
            acc.Add(match width with
                    | W8 -> Instr(movzxRegMemByte Reg.RAX Reg.RAX)
                    | W16 -> Instr(movzxRegMemWord Reg.RAX Reg.RAX)
                    | W32 -> Instr(movReg32Mem Reg.RAX Reg.RAX)
                    | W64 -> Instr(movRegMem Reg.RAX Reg.RAX))
            acc.Add(storeTo ctx loc)
            current <- body
        | Store(width, ptr, value, body) ->
            acc.Add(loadAtomTo ctx ptr Reg.RAX)
            acc.Add(loadAtomTo ctx value Reg.RCX)
            acc.Add(match width with
                    | W8 -> Instr(movMemReg8 Reg.RAX Reg.RCX)
                    | W16 -> Instr(movMemReg16 Reg.RAX Reg.RCX)
                    | W32 -> Instr(movMemReg32 Reg.RAX Reg.RCX)
                    | W64 -> Instr(movMemReg Reg.RAX Reg.RCX))
            current <- body
        | LetPtrAdd(vr, ptr, offset, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- false
            acc.Add(loadAtomTo ctx ptr Reg.RAX)
            acc.Add(loadAtomTo ctx offset Reg.RCX)
            acc.Add(Instr(X64.addRegReg Reg.RAX Reg.RCX))
            acc.Add(storeTo ctx loc)
            current <- body
        | LetHeapLoad(vr, width, ptr, offset, body) ->
            let loc = allocate ctx vr
            // W32 heap-field loads may be compressed refs; W8/W16 never are.
            ctx.RootKinds.[vr] <- (width = W32)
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
                        Instr(andImm32 Reg.RDX 7)
                        Br(Cond.CNotZero(Reg.RDX), lblBad, lblOk)
                    ])
                    (lblBad, seqList [
                        Instr(X64.movImm64 Reg.RAX 3UL) // undefined
                        storeTo ctx loc
                        Goto lblDone
                    ])
                    (lblOk, seqList [
                        Instr(leaRegSib Reg.RAX Reg.R14 Reg.RAX 1)
                        Instr(movReg32Mem Reg.RDX Reg.RAX)
                        Instr(X64.movImm64 Reg.RCX (uint64 boxAliasHeader))
                        Br(Cond.CEqual(Reg.RDX, Reg.RCX), lblAlias, lblNormal)
                    ])
                    (lblNormal, seqList [
                        Instr(X64.addImm32 Reg.RAX (int offset))
                        Instr(movReg32Mem Reg.RAX Reg.RAX)
                        storeTo ctx loc
                        Goto lblDone
                    ])
                    (lblAlias, seqList [
                        Instr(X64.addImm32 Reg.RAX boxAliasTargetOffset)
                        Instr(movReg32Mem Reg.RAX Reg.RAX)
                        Instr(leaRegSib Reg.RAX Reg.R14 Reg.RAX 1)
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
                        Instr(andImm32 Reg.RDX 7)
                        Br(Cond.CNotZero(Reg.RDX), lblBad, lblOk)
                    ])
                    (lblBad, seqList [
                        Instr(X64.movImm64 Reg.RAX 3UL) // undefined
                        storeTo ctx loc
                        Goto lblDone
                    ])
                    (lblOk, seqList [
                        Instr(leaRegSib Reg.RAX Reg.R14 Reg.RAX 1)
                        if offset <> 0L then Instr(X64.addImm32 Reg.RAX (int offset)) else Nil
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
            current <- body
        | HeapStore(width, ptr, offset, value, body) ->
            let lblChk = freshGuardLabel "heap_st_chk"
            let lblOk = freshGuardLabel "heap_st_ok"
            let lblDone = freshGuardLabel "heap_st_done"
            if isBoxValueAccess width offset then
                let lblAlias = freshGuardLabel "heap_st_alias"
                let lblNormal = freshGuardLabel "heap_st_normal"
                acc.Add(LabelBlock [
                    (lblChk, seqList [
                        loadAtomTo ctx ptr Reg.RAX
                        Instr(X64.movRegReg Reg.RDX Reg.RAX)
                        Instr(andImm32 Reg.RDX 7)
                        Br(Cond.CNotZero(Reg.RDX), lblDone, lblOk)
                    ])
                    (lblOk, seqList [
                        Instr(leaRegSib Reg.RAX Reg.R14 Reg.RAX 1)
                        Instr(movReg32Mem Reg.RDX Reg.RAX)
                        Instr(X64.movImm64 Reg.RCX (uint64 boxAliasHeader))
                        Br(Cond.CEqual(Reg.RDX, Reg.RCX), lblAlias, lblNormal)
                    ])
                    (lblNormal, seqList [
                        Instr(X64.addImm32 Reg.RAX (int offset))
                        loadAtomTo ctx value Reg.RCX
                        Instr(movMemReg32 Reg.RAX Reg.RCX)
                        Goto lblDone
                    ])
                    (lblAlias, seqList [
                        Instr(X64.addImm32 Reg.RAX boxAliasTargetOffset)
                        Instr(movReg32Mem Reg.RAX Reg.RAX)
                        Instr(leaRegSib Reg.RAX Reg.R14 Reg.RAX 1)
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
                        Instr(andImm32 Reg.RDX 7)
                        Br(Cond.CNotZero(Reg.RDX), lblDone, lblOk)
                    ])
                    (lblOk, seqList [
                        Instr(leaRegSib Reg.RAX Reg.R14 Reg.RAX 1)
                        if offset <> 0L then Instr(X64.addImm32 Reg.RAX (int offset)) else Nil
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
            current <- body
        | LetAllocPtr(vr, body) ->
            ctx.RootKinds.[vr] <- false
            // GC pre-check: if R12 >= AllocEnd, collect before allocating
            if gcTrampolineAddr <> 0L then
                gcCheckCount <- gcCheckCount + 1
                let lblGcCheck = freshGuardLabel "gc_c"
                let lblGcTrig = freshGuardLabel "gc_trig"
                let lblGcOk = freshGuardLabel "gc_ok"
                let liveRoots =
                    if ctx.NextAllocSafepoint < ctx.AllocSafepointRoots.Length then
                        let roots = ctx.AllocSafepointRoots.[ctx.NextAllocSafepoint]
                        ctx.NextAllocSafepoint <- ctx.NextAllocSafepoint + 1
                        roots
                    else
                        [||]
                let rootLocs =
                    liveRoots
                    |> Array.choose (fun vr ->
                        match ctx.RootKinds.TryGetValue(vr), ctx.VRegLoc.TryGetValue(vr) with
                        | (true, true), (true, loc) -> Some loc
                        | _ -> None)
                    |> Seq.distinct
                    |> Seq.toArray
                if shouldTraceGcRoots () then
                    let fmtLoc = function | InReg r -> sprintf "reg:%A" r | Stack off -> sprintf "stack:%d" off
                    eprintfn "[gc-root-trace] func=%s ap=%d liveRoots=%A rootLocs=%A"
                        currentCompileFuncName ctx.NextAllocSafepoint liveRoots (rootLocs |> Array.map fmtLoc)
                let rootCount = rootLocs.Length
                let rootBytes = rootCount * 8
                let rootFrameBytes = 16 + rootBytes
                let rootFrameBytes = 16 + rootBytes
                let rootFrameBytes = 16 + rootBytes
                // Save caller-saved regs plus RBX, then realign RSP before the reverse P/Invoke.
                let saves =
                    [ Instr(X64.push Reg.RBX); Instr(X64.push Reg.RAX) ] @
                    (allocatableRegs |> List.map (fun r -> Instr(X64.push r)))
                let restores =
                    (allocatableRegs |> List.rev |> List.map (fun r -> Instr(X64.pop r))) @
                    [ Instr(X64.pop Reg.RAX); Instr(X64.pop Reg.RBX) ]
                acc.Add(loadContextField Reg.RCX 8)  // AllocEnd at ctx offset 8
                acc.Add(LabelBlock [
                    (lblGcCheck, Br(Cond.CLess(allocPtrReg, Reg.RCX), lblGcOk, lblGcTrig))
                    (lblGcTrig, seqList [
                        yield storeContextField 0 allocPtrReg  // Write R12 to ctx.AllocPtr so GC sees real frontier
                        yield! saves
                        yield Instr(X64.subImm32 Reg.RSP rootFrameBytes)
                        yield loadContextField Reg.RDX 392
                        yield Instr(movMemReg Reg.RSP Reg.RDX)
                        yield Instr(X64.movImm64 Reg.RDX (uint64 rootCount))
                        yield Instr(movMemDisp8Reg Reg.RSP 8y Reg.RDX)
                        if rootCount > 0 then
                            yield seqList [
                                for i = 0 to rootCount - 1 do
                                    yield loadLocToReg rootLocs.[i] Reg.RDX
                                    let off = 16 + i * 8
                                    if off >= -128 && off <= 127 then
                                        yield Instr(movMemDisp8Reg Reg.RSP (int8 off) Reg.RDX)
                                    else
                                        yield Instr(movMemDisp32Reg Reg.RSP off Reg.RDX)
                            ]
                        else yield Nil
                        yield Instr(X64.movRegReg Reg.RDX Reg.RSP)
                        yield storeContextField 392 Reg.RDX
                        yield Instr(X64.movImm64 Reg.RDX (uint64 rootCount))
                        yield storeContextField 400 Reg.RDX
                        yield Instr(X64.movRegReg Reg.RBX Reg.RSP)
                        yield Instr(X64.movRegReg Reg.RDI Reg.RBP)
                        yield Instr(X64.movRegReg Reg.RSI Reg.RBX)
                        yield Instr(andImm32 Reg.RSP -16)
                        yield CallAddr gcTrampolineAddr
                        yield Instr(X64.movRegReg Reg.RSP Reg.RBX)
                        yield Instr(X64.movRegReg Reg.R15 Reg.RSP)
                        yield Instr(movRegMem Reg.RDX Reg.R15)
                        yield storeContextField 392 Reg.RDX
                        yield Instr(X64.addImm32 Reg.RSP rootFrameBytes)
                        yield! (allocatableRegs |> List.rev |> List.map (fun r -> Instr(X64.pop r)))
                        yield Instr(X64.pop Reg.RAX)
                        if rootCount > 0 then
                            yield seqList [
                                for i = 0 to rootCount - 1 do
                                    let off = 16 + i * 8
                                    if off >= -128 && off <= 127 then
                                        yield Instr(movRegMemDisp8 Reg.RDX Reg.R15 (int8 off))
                                    else
                                        yield Instr(movRegMemDisp32 Reg.RDX Reg.R15 off)
                                    yield storeRegToLoc rootLocs.[i] Reg.RDX
                            ]
                        else yield Nil
                        yield Instr(X64.pop Reg.RBX)
                        yield Instr(X64.xorRegReg Reg.RDX Reg.RDX)
                        yield storeContextField 400 Reg.RDX
                        yield loadContextField allocPtrReg 0  // Reload R12 after GC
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
            acc.Add(storeContextField 0 allocPtrReg)
            current <- body
        | LetFuncAddr(vr, funcName, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- false
            acc.Add(Js.Asm.StructuredAsm.LeaLabel(Reg.RAX, funcName))
            acc.Add(storeTo ctx loc)
            current <- body
        | LetJsArgCount(vr, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- false
            acc.Add(Instr(movRegMemDisp8 Reg.RAX Reg.RBP 24y))
            acc.Add(storeTo ctx loc)
            current <- body
        | LetJsArgsBase(vr, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- false
            // lea RAX, [RBP+32]
            acc.Add(Instr(X64.movRegReg Reg.RAX Reg.RBP))
            acc.Add(Instr(X64.addImm32 Reg.RAX 32))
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
            current <- body
        | LowIR.JsArraySet(arr, idx, value, body) ->
            acc.Add(genPrimop ctx builtins (LowBuiltin "arr_set") [arr; idx; value])
            current <- body
        | LetJsNewArray(vr, elems, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- true
            acc.Add(genPrimop ctx builtins (LowBuiltin "arr_alloc") [smiLit elems.Length])
            acc.Add(storeTo ctx loc)
            for i = 0 to elems.Length - 1 do
                acc.Add(seqList [
                    loadAtomTo ctx (Vreg vr) Reg.RAX
                    Instr(leaRegSib Reg.RAX Reg.R14 Reg.RAX 1)
                    loadAtomTo ctx elems.[i] Reg.RCX
                    Instr(movMemDisp32Reg32 Reg.RAX (8 + i * 4) Reg.RCX)
                ])
            current <- body
        | LetJsNewObject(vr, _, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- true
            acc.Add(Instr(X64.movImm64 Reg.RAX 0UL))
            acc.Add(storeTo ctx loc)
            current <- body
        | Call(vr, funcName, args, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- true
            let allocatedCallerSaved = allocatableRegs
            let totalPushes = allocatedCallerSaved.Length + args.Length
            let alignPad = if totalPushes % 2 = 1 then 8 else 0
            for reg in allocatedCallerSaved do acc.Add(Instr(X64.push reg))
            if alignPad > 0 then acc.Add(Instr(X64.subImm32 Reg.RSP alignPad))
            for arg in List.rev args do
                acc.Add(loadAtomTo ctx arg Reg.RCX)
                acc.Add(Instr(X64.push Reg.RCX))
            acc.Add(CallLabel funcName)
            let cleanup = args.Length * 8 + alignPad
            if cleanup > 0 then acc.Add(Instr(X64.addImm32 Reg.RSP cleanup))
            for reg in List.rev allocatedCallerSaved do acc.Add(Instr(X64.pop reg))
            // Reload R12 from context — callee may have bumped allocPtr
            acc.Add(loadContextField allocPtrReg 0)
            acc.Add(storeTo ctx loc)
            current <- body
        | CallIndirect(vr, addr, args, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- true
            let allocatedCallerSaved = allocatableRegs
            let totalPushes = allocatedCallerSaved.Length + args.Length
            let alignPad = if totalPushes % 2 = 1 then 8 else 0
            for reg in allocatedCallerSaved do acc.Add(Instr(X64.push reg))
            if alignPad > 0 then acc.Add(Instr(X64.subImm32 Reg.RSP alignPad))
            for arg in List.rev args do
                acc.Add(loadAtomTo ctx arg Reg.RCX)
                acc.Add(Instr(X64.push Reg.RCX))
            acc.Add(loadAtomTo ctx addr Reg.RAX)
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
                        loadAtomTo ctx addr Reg.RAX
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
                        loadAtomTo ctx addr Reg.RAX
                        Instr(callReg Reg.RAX)
                        Goto contLbl
                    ])
                    (contLbl, Nil)
                ])
            let cleanup = args.Length * 8 + alignPad
            if cleanup > 0 then acc.Add(Instr(X64.addImm32 Reg.RSP cleanup))
            for reg in List.rev allocatedCallerSaved do acc.Add(Instr(X64.pop reg))
            // Reload R12 from context — callee may have bumped allocPtr
            acc.Add(loadContextField allocPtrReg 0)
            acc.Add(storeTo ctx loc)
            current <- body
        | CallDirect(vr, addr, args, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- true
            let argRegs = [Reg.RCX; Reg.RDX; Reg.R8; Reg.R9]
            let stackArgs = if args.Length > 4 then args |> List.skip 4 else []
            for arg in List.rev stackArgs do
                acc.Add(loadAtomTo ctx arg Reg.RAX)
                acc.Add(Instr(X64.push Reg.RAX))
            acc.Add(Instr(X64.subImm32 Reg.RSP 32))
            for i, arg in args |> List.truncate 4 |> List.indexed do
                acc.Add(loadAtomTo ctx arg argRegs.[i])
            acc.Add(CallAddr addr)
            acc.Add(Instr(X64.addImm32 Reg.RSP 32))
            if stackArgs.Length > 0 then acc.Add(Instr(X64.addImm32 Reg.RSP (stackArgs.Length * 8)))
            acc.Add(storeTo ctx loc)
            current <- body
        | JsCall(vr, funcName, thisArg, args, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- true
            let allocatedCallerSaved = allocatableRegs
            let argCount = List.length args
            // Total pushes: saved regs + args + argCount + thisArg
            let totalPushes = allocatedCallerSaved.Length + argCount + 2
            let alignPad = if totalPushes % 2 = 1 then 8 else 0
            for reg in allocatedCallerSaved do acc.Add(Instr(X64.push reg))
            if alignPad > 0 then acc.Add(Instr(X64.subImm32 Reg.RSP alignPad))
            for arg in List.rev args do
                acc.Add(loadAtomTo ctx arg Reg.RAX)
                acc.Add(Instr(X64.push Reg.RAX))
            acc.Add(Instr(X64.movImm64 Reg.RAX (uint64 argCount)))
            acc.Add(Instr(X64.push Reg.RAX))
            acc.Add(loadAtomTo ctx thisArg Reg.RAX)
            acc.Add(Instr(X64.push Reg.RAX))
            acc.Add(CallLabel funcName)
            let stackUsed = (argCount + 2) * 8 + alignPad
            if stackUsed > 0 then acc.Add(Instr(X64.addImm32 Reg.RSP stackUsed))
            for reg in List.rev allocatedCallerSaved do acc.Add(Instr(X64.pop reg))
            // Reload R12 from context — callee may have bumped allocPtr
            acc.Add(loadContextField allocPtrReg 0)
            acc.Add(storeTo ctx loc)
            current <- body
        | JsCallIndirect(vr, addr, thisArg, args, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- true
            let allocatedCallerSaved = allocatableRegs
            let argCount = List.length args
            let totalPushes = allocatedCallerSaved.Length + argCount + 2
            let alignPad = if totalPushes % 2 = 1 then 8 else 0
            for reg in allocatedCallerSaved do acc.Add(Instr(X64.push reg))
            if alignPad > 0 then acc.Add(Instr(X64.subImm32 Reg.RSP alignPad))
            for arg in List.rev args do
                acc.Add(loadAtomTo ctx arg Reg.RAX)
                acc.Add(Instr(X64.push Reg.RAX))
            acc.Add(Instr(X64.movImm64 Reg.RAX (uint64 argCount)))
            acc.Add(Instr(X64.push Reg.RAX))
            acc.Add(loadAtomTo ctx thisArg Reg.RAX)
            acc.Add(Instr(X64.push Reg.RAX))
            acc.Add(loadAtomTo ctx addr Reg.RCX)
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
                        loadAtomTo ctx addr Reg.RCX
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
                        loadAtomTo ctx addr Reg.RCX
                        Instr(callReg Reg.RCX)
                        Goto contLbl
                    ])
                    (contLbl, Nil)
                ])
            let stackUsed = (argCount + 2) * 8 + alignPad
            if stackUsed > 0 then acc.Add(Instr(X64.addImm32 Reg.RSP stackUsed))
            for reg in List.rev allocatedCallerSaved do acc.Add(Instr(X64.pop reg))
            // Reload R12 from context — callee may have bumped allocPtr
            acc.Add(loadContextField allocPtrReg 0)
            acc.Add(storeTo ctx loc)
            current <- body
        | PopCatch(body) ->
            let exnChainOffset = 112  // RuntimeContext.ExceptionHandlerChain offset
            let savedRegsSize = allocatableRegs.Length * 8    // 56 bytes for 7 saved regs
            acc.Add(seqList [
                Instr(movRegMem Reg.RDX Reg.RSP)             // load prev handler
                storeContextField exnChainOffset Reg.RDX      // unlink chain
                Instr(X64.addImm32 Reg.RSP (24 + savedRegsSize)) // pop catch frame + saved regs
            ])
            current <- body
        | _ ->
            running <- false
    current

/// Compile LowIR to structured assembly
let rec compile (ctx: AllocCtx) (builtins: BuiltinRegistry) (expr: Expr) : S =
    let acc = ResizeArray<S>()
    // Process the linear prefix
    let current = compileLinear ctx builtins acc expr
    // Handle the terminal/branching node
    match current with
        // === Terminal cases: accumulate final code, stop ===
        | Return(atom) ->
            if ctx.IsMainEntry then
                // Main entry point: save R12 to context, restore ALL callee-saved regs
                acc.Add(loadAtom ctx atom)
                acc.Add(Instr(X64.movRegReg Reg.RCX Reg.RAX))
                acc.Add(restoreEntryExnChain ctx)
                // Write R12 (allocPtr) back to context AllocPtr field.
                acc.Add(storeContextField 0 Reg.R12)
                acc.Add(Instr(X64.movRegReg Reg.RAX Reg.RCX))
                // Restore callee-saved regs
                // Push order: RBP, R12[-8], R13[-16], R14[-24], R15[-32]
                acc.Add(Instr(movRegMemDisp8 Reg.R15 Reg.RBP -32y))
                acc.Add(Instr(movRegMemDisp8 Reg.R14 Reg.RBP -24y))
                acc.Add(Instr(movRegMemDisp8 Reg.R13 Reg.RBP -16y))
                acc.Add(Instr(movRegMemDisp8 Reg.R12 Reg.RBP -8y))
                acc.Add(Instr(X64.movRegReg Reg.RSP Reg.RBP))
                acc.Add(Instr(X64.pop Reg.RBP))
                acc.Add(Ret)
            else
                // Internal function: standard epilogue
                acc.Add(loadAtom ctx atom)
                acc.Add(restoreEntryExnChain ctx)
                acc.Add(Instr(X64.movRegReg Reg.RSP Reg.RBP))
                acc.Add(Instr(X64.pop Reg.RBP))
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
            let compiled = blocks |> List.map (fun (name, _, body) ->
                (name, compile ctx builtins body))
            acc.Add(LabelBlock compiled)

        | Loop(_, _, _, _, _) ->
            failwith "Loop construct not yet implemented"

        // === Branching cases: flatten if-else chains iteratively ===
        | Case(cond, thenBranch, elseBranch) ->
            // Flatten chained Case(c1, t1, Case(c2, t2, Case(c3, t3, ...else)))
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
                | Case(c, t, e) ->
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
                    Instr(X64.orImm32 Reg.RAX 4)
                    Instr(X64.movImm64 Reg.RCX 4UL)
                    Br(Cond.CEqual(Reg.RAX, Reg.RCX), nextLabel, thenLabel)
                ]))
                blocks.Add((thenLabel, compile ctx builtins t))
            blocks.Add(("if_els", compile ctx builtins cur_else))
            acc.Add(LabelBlock (List.ofSeq blocks))

        | PushCatchFrame(ctxAddr, handlerLabel, body, afterBody) ->
            let exnChainOffset = 112  // RuntimeContext.ExceptionHandlerChain offset
            let saveInstrs = allocatableRegs |> List.map (fun reg -> Instr(X64.push reg))
            let restoreInstrs = allocatableRegs |> List.rev |> List.map (fun reg -> Instr(X64.pop reg))
            let savedRegsSize = allocatableRegs.Length * 8
            // Ensure normal exits from the try body always pop the catch frame before leaving scope.
            let bodyLocalLabels = collectLabelsInExpr body
            let bodyWithPop = ensurePopCatchOnNormalExit bodyLocalLabels body
            acc.Add(LabelBlock [
                ("push", seqList (
                    saveInstrs @ [
                    Instr(X64.subImm32 Reg.RSP 24)
                    loadContextField Reg.RDX exnChainOffset
                    Instr(movMemReg Reg.RSP Reg.RDX)
                    LeaLabel(Reg.RCX, handlerLabel)
                    Instr(movMemDisp8Reg Reg.RSP 8y Reg.RCX)
                    Instr(movMemDisp8Reg Reg.RSP 16y Reg.RBP)
                    storeContextField exnChainOffset Reg.RSP
                    Js.Asm.StructuredAsm.Goto "body"
                ]))
                ("body", compile ctx builtins bodyWithPop)
                ("pop", seqList [
                    Instr(movRegMem Reg.RDX Reg.RSP)
                    storeContextField exnChainOffset Reg.RDX
                    Instr(X64.addImm32 Reg.RSP (24 + savedRegsSize))
                    Js.Asm.StructuredAsm.Goto "after"
                ])
                (handlerLabel, seqList (
                    [Instr(movRegMem Reg.RDX Reg.RSP)
                     storeContextField exnChainOffset Reg.RDX
                     Instr(X64.addImm32 Reg.RSP 24)]
                    @ restoreInstrs
                    @ [compile ctx builtins afterBody]
                ))
                ("after", seqList [])
            ])

        | PushCatch(handlerLabel, body) ->
            let exnChainOffset = 112  // RuntimeContext.ExceptionHandlerChain offset
            // Save all allocatable registers before the catch frame.
            // ThrowWithUnwind only restores RSP/RBP; all other regs are trashed.
            // The handler stub pops these to restore register state from before the try.
            let saveInstrs = allocatableRegs |> List.map (fun reg -> Instr(X64.push reg))
            let restoreInstrs = allocatableRegs |> List.rev |> List.map (fun reg -> Instr(X64.pop reg))
            acc.Add(LabelBlock [
                ("pc_push", seqList (
                    saveInstrs @ [                                        // save all regs (56 bytes)
                    Instr(X64.subImm32 Reg.RSP 24)                       // allocate catch frame
                    loadContextField Reg.RDX exnChainOffset
                    Instr(movMemReg Reg.RSP Reg.RDX)                      // frame[0] = prev handler
                    LeaLabel(Reg.RCX, "pc_stub")
                    Instr(movMemDisp8Reg Reg.RSP 8y Reg.RCX)             // frame[8] = handler stub addr
                    Instr(movMemDisp8Reg Reg.RSP 16y Reg.RBP)            // frame[16] = saved RBP
                    storeContextField exnChainOffset Reg.RSP               // link frame into chain
                    Goto "pc_body"
                ]))
                ("pc_body", compile ctx builtins body)
                ("pc_stub", seqList (
                    // Reached via ThrowWithUnwind. RSP = frame base.
                    // Chain already unlinked, RBP already restored, exn value in context.
                    [Instr(X64.addImm32 Reg.RSP 24)]                     // pop catch frame
                    @ restoreInstrs                                       // restore all regs (56 bytes)
                    @ [Goto handlerLabel]                                 // jump to handler block
                ))
            ])

        | ThrowWithUnwind(ctxAddr, value) ->
            twuSiteCounter <- twuSiteCounter + 1
            let siteId = twuSiteCounter
            let exnChainOffset = 112  // RuntimeContext.ExceptionHandlerChain offset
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
                    Instr(movRegMemDisp8 Reg.R8 Reg.RDX 8y)
                    Instr(movRegMemDisp8 Reg.RBP Reg.RDX 16y)
                    Instr(movRegMem Reg.R9 Reg.RDX)
                    storeContextField exnChainOffset Reg.R9
                    Instr(X64.pop Reg.RAX)
                    storeContextField 192 Reg.RAX  // Store exception value to context.ExceptionValue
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
                    storeContextField 192 Reg.RAX
                    restoreEntryExnChain ctx
                    loadContextField Reg.RDI 168  // EntryRBP from context
                    storeContextField 0 Reg.R12   // sync alloc ptr before escaping
                    Br(Cond.CZero Reg.RDI, "throw_abort_no_entry", "throw_abort_entry")
                ])
                ("throw_abort_entry", seqList [
                    Instr(movRegMemDisp8 Reg.R15 Reg.RDI -32y)
                    Instr(movRegMemDisp8 Reg.R14 Reg.RDI -24y)
                    Instr(movRegMemDisp8 Reg.R13 Reg.RDI -16y)
                    Instr(movRegMemDisp8 Reg.R12 Reg.RDI -8y)
                    Instr(X64.movRegReg Reg.RSP Reg.RDI)
                    Instr(X64.pop Reg.RBP)
                    Ret
                ])
                ("throw_abort_no_entry", seqList [
                    Instr(X64.movRegReg Reg.RSP Reg.RBP)
                    Instr(X64.pop Reg.RBP)
                    Ret
                ])
            ])

        | LetICGet(vr, obj, propHash, icDataAddr, body) ->
            let loc = allocate ctx vr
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
                        Instr(andImm32 Reg.RDX 7)
                    ]))
                    ("ic_guard", Br(Cond.CNotZero(Reg.RDX), "ic_undef", "ic_fast"))
                    ("ic_undef", seqList [
                        // RDX = tag (obj & 7), RAX = original value
                        // Check null/undefined: (tag & ~1) == 2 → tag is 2 (null) or 3 (undefined)
                        Instr(X64.movRegReg Reg.RCX Reg.RDX)
                        Instr(andImm32 Reg.RCX -2)
                        Instr(X64.subImm32 Reg.RCX 2)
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
                        [Instr(X64.addImm32 Reg.RSP 8)   // pop arg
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
                        Instr(leaRegSib Reg.RAX Reg.R14 Reg.RAX 1)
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
                            Instr(leaRegSib Reg.RAX Reg.R14 Reg.RAX 1)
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
                            loadContextField Reg.RCX 0
                            Instr(X64.cmpRegReg Reg.RCX allocPtrReg)
                            Instr(X64.jleRel32 3)
                            Instr(X64.movRegReg allocPtrReg Reg.RCX)
                            storeContextField 0 allocPtrReg
                            Instr(X64.pop Reg.RCX)
                            Instr(X64.movImm64 Reg.RAX (uint64 icDataAddr))
                            Instr(X64.push Reg.RAX)
                            Instr(X64.movImm64 Reg.RAX (uint64 propHash))
                            Instr(X64.push Reg.RAX)
                            Instr(X64.push Reg.RCX)
                            if icSlowPathAddr <> 0L then CallAddr icSlowPathAddr
                            else Instr(X64.movImm64 Reg.RAX 0UL)
                            Instr(X64.addImm32 Reg.RSP 24)
                            // Reload R12 from context[0] — the IC slow path is a CPS-compiled
                            // function that may advance context[0] via store64i (e.g. function
                            // prototype auto-creation) without updating R12.
                            loadContextField allocPtrReg 0
                            // Check for accessor sentinel (value == 0x7, tag 7 Reserved2)
                            Instr(X64.movRegReg Reg.RDX Reg.RAX)
                            Instr(andImm32 Reg.RDX 7)
                            Instr(X64.subImm32 Reg.RDX 7)
                        ])
                    ("ic_sentinel_chk", Br(Cond.CZero Reg.RDX, "ic_accessor", "ic_miss_normal"))
                    ("ic_accessor", seqList [
                            // Check ProxyTarget — if non-zero, this is a proxy get dispatch
                            loadContextField Reg.RDX 304   // ProxyTarget offset
                            Instr(X64.testRegReg Reg.RDX Reg.RDX)
                        ])
                    ("ic_proxy_chk", Br(Cond.CNotZero(Reg.RDX), "ic_proxy_get", "ic_accessor_normal"))
                    ("ic_proxy_get", seqList (
                        [
                            // Proxy get: call getTrap(target, propKey, receiver) via fn_apply
                            // Build args array: [target, propKey, receiver] at heap alloc ptr
                            loadContextField Reg.RAX 0   // AllocPtr
                            // Array header: heapTag=4(Array), magic=0x42, length=3
                            Instr(X64.movImm64 Reg.RCX (uint64 (4L ||| (0x42L <<< 8) ||| (3L <<< 16))))
                            Instr(movMemReg32 Reg.RAX Reg.RCX)              // store header at [RAX]
                            Instr(X64.movImm64 Reg.RCX 0UL)
                            Instr(movMemDisp8Reg32 Reg.RAX 4y Reg.RCX)      // companion = null(0) at [RAX+4]
                            // Elements: target at +8, propKey at +12, receiver at +16
                            loadContextField Reg.RCX 304  // ProxyTarget
                            Instr(movMemDisp8Reg32 Reg.RAX 8y Reg.RCX)
                            loadContextField Reg.RCX 312  // ProxyPropKey
                            Instr(movMemDisp8Reg32 Reg.RAX 12y Reg.RCX)
                            loadContextField Reg.RCX 320  // ProxyReceiver
                            Instr(movMemDisp8Reg32 Reg.RAX 16y Reg.RCX)
                            // Convert allocPtr to heap offset for args array value
                            Instr(subRegReg Reg.RAX Reg.R14)
                            Instr(X64.movRegReg Reg.RDX Reg.RAX)  // RDX = argsArray (heap offset)
                            // Bump AllocPtr past the array (24 bytes)
                            loadContextField Reg.RAX 0
                            Instr(X64.addImm32 Reg.RAX 24)
                            storeContextField 0 Reg.RAX
                            Instr(X64.movRegReg allocPtrReg Reg.RAX)
                            // Clear ProxyTarget to prevent re-triggering
                            Instr(X64.movImm64 Reg.RCX 0UL)
                            storeContextField 304 Reg.RCX
                            // Call fn_apply(fn=getTrap, thisArg=handler, argsArray)
                            loadContextField Reg.RAX 256   // AccessorGetterFn (getTrap fn)
                            loadContextField Reg.RCX 264   // AccessorThisObj (handler)
                            Instr(X64.push Reg.RDX)        // push argsArray
                            Instr(X64.push Reg.RCX)        // push thisArg (handler)
                            Instr(X64.push Reg.RAX)        // push fn (getTrap)
                            if fnApplyAddr <> 0L then CallAddr fnApplyAddr
                            else Instr(X64.movImm64 Reg.RAX 3UL)
                            Instr(X64.addImm32 Reg.RSP 24)
                            Instr(X64.movRegReg Reg.RCX Reg.RAX)
                        ] @ restoreInstrs @ [
                            loadContextField allocPtrReg 0
                            Instr(X64.movRegReg Reg.RAX Reg.RCX)
                            storeTo ctx loc
                            Goto "ic_done"
                        ]))
                    ("ic_accessor_normal", seqList (
                        [
                            // Normal accessor: call the getter function
                            loadContextField Reg.RAX 256   // AccessorGetterFn offset
                            loadContextField Reg.RCX 264   // AccessorThisObj offset
                            Instr(X64.movImm64 Reg.RDX 3UL)  // undefined (no args array)
                            Instr(X64.push Reg.RDX)        // push argsArray
                            Instr(X64.push Reg.RCX)        // push thisArg
                            Instr(X64.push Reg.RAX)        // push fn
                            if fnApplyAddr <> 0L then CallAddr fnApplyAddr
                            else Instr(X64.movImm64 Reg.RAX 3UL)  // fallback: undefined
                            Instr(X64.addImm32 Reg.RSP 24)
                            // RAX = getter return value
                            Instr(X64.movRegReg Reg.RCX Reg.RAX)
                        ] @ restoreInstrs @ [
                            loadContextField allocPtrReg 0
                            Instr(X64.movRegReg Reg.RAX Reg.RCX)
                            storeTo ctx loc
                            Goto "ic_done"
                        ]))
                    ("ic_miss_normal", seqList (
                        [
                            Instr(X64.movRegReg Reg.RCX Reg.RAX)
                        ] @ restoreInstrs @ [
                            // Reload R12 from context — slow path may have bumped AllocPtr
                            loadContextField allocPtrReg 0
                            Instr(X64.movRegReg Reg.RAX Reg.RCX)
                            storeTo ctx loc
                            Goto "ic_done"
                        ]))
                    ("ic_done", compile ctx builtins body)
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
                        Instr(andImm32 Reg.RDX 7)
                    ]))
                    ("pic_guard", Br(Cond.CNotZero(Reg.RDX), "pic_undef", "pic_fast"))
                    ("pic_undef", seqList [
                        // RDX = tag (obj & 7), RAX = original value
                        // Check null/undefined: (tag & ~1) == 2 → tag is 2 (null) or 3 (undefined)
                        Instr(X64.movRegReg Reg.RCX Reg.RDX)
                        Instr(andImm32 Reg.RCX -2)
                        Instr(X64.subImm32 Reg.RCX 2)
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
                        [Instr(X64.addImm32 Reg.RSP 8)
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
                        Instr(leaRegSib Reg.RAX Reg.R14 Reg.RAX 1)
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
                        [ Instr(X64.pop Reg.RAX); Instr(leaRegSib Reg.RAX Reg.R14 Reg.RAX 1)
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
                        [ Instr(X64.pop Reg.RAX); Instr(leaRegSib Reg.RAX Reg.R14 Reg.RAX 1)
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
                        [ Instr(X64.pop Reg.RAX); Instr(leaRegSib Reg.RAX Reg.R14 Reg.RAX 1)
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
                        [ Instr(X64.pop Reg.RAX); Instr(leaRegSib Reg.RAX Reg.R14 Reg.RAX 1)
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
                          loadContextField Reg.RCX 0
                          Instr(X64.cmpRegReg Reg.RCX allocPtrReg)
                          Instr(X64.jleRel32 3)
                          Instr(X64.movRegReg allocPtrReg Reg.RCX)
                          storeContextField 0 allocPtrReg
                          Instr(X64.pop Reg.RCX)
                          Instr(X64.movImm64 Reg.RAX (uint64 icDataAddr)); Instr(X64.push Reg.RAX)
                          Instr(X64.movImm64 Reg.RAX (uint64 propHash)); Instr(X64.push Reg.RAX)
                          Instr(X64.push Reg.RCX)
                          if polyICSlowPathAddr <> 0L then CallAddr polyICSlowPathAddr
                          elif icSlowPathAddr <> 0L then CallAddr icSlowPathAddr
                          else Instr(X64.movImm64 Reg.RAX 0UL)
                          Instr(X64.addImm32 Reg.RSP 24)
                          Instr(X64.movRegReg Reg.RCX Reg.RAX)
                        ] @ picRestoreInstrs @ [
                            // Reload R12 from context — slow path may have bumped AllocPtr
                            loadContextField allocPtrReg 0
                            Instr(X64.movRegReg Reg.RAX Reg.RCX); storeTo ctx loc
                            Goto "pic_done" ]))
                    ("pic_done", compile ctx builtins body)
                ])

        | other ->
            failwithf "compileLinear returned unexpected node: %A" other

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
        Instr(X64.subImm32 Reg.RSP frameSize)
    else
        // For large frames, allocate in 4KB page increments and touch each page
        // so the OS has a chance to extend the stack mapping.
        let pages = frameSize / 4096
        let remainder = frameSize % 4096
        let items = ResizeArray<S>()
        for _ in 1 .. pages do
            items.Add(Instr(X64.subImm32 Reg.RSP 4096))
            // test [rsp], rsp — touch the new page (read access triggers guard)
            items.Add(Instr([| 0x48uy; 0x85uy; 0x24uy; 0x24uy |]))
        if remainder > 0 then
            items.Add(Instr(X64.subImm32 Reg.RSP remainder))
            items.Add(Instr([| 0x48uy; 0x85uy; 0x24uy; 0x24uy |]))
        if frameSize > 70000 then
            eprintfn "[genStackAlloc] func='%s' frameSize=%d pages=%d items=%d" ownerName frameSize pages items.Count
        seqList (items |> Seq.toList)

/// Generate zero-init instructions for all stack slots.
/// Zeroes from initialStackOffset down to (ctx.StackOffset + 8).
let genZeroInit (ctx: AllocCtx) (initialStackOffset: int) (frameSize: int) : S =
    let firstSlot = initialStackOffset
    let lastSlot = ctx.StackOffset + 8
    if lastSlot >= firstSlot then Nil
    else
        let slotCount = (firstSlot - lastSlot) / 8 + 1
        if slotCount > 128 then
            let qwordCount = frameSize / 8
            // Use rep stosq for large frames: zero RCX qwords starting at RDI.
            // Zeroing from RSP covers the exact probed frame and avoids large
            // negative-RBP offset math on giant functions.
            seqList [
                Instr(X64.xorRegReg Reg.RAX Reg.RAX)         // rax = 0 (value to store)
                Instr(X64.movRegReg Reg.RDI Reg.RSP)
                // mov ecx, qwordCount
                Instr([| 0xB9uy;
                         byte (qwordCount &&& 0xFF); byte ((qwordCount >>> 8) &&& 0xFF);
                         byte ((qwordCount >>> 16) &&& 0xFF); byte ((qwordCount >>> 24) &&& 0xFF) |])
                // rep stosq
                Instr([| 0xF3uy; 0x48uy; 0xABuy |])
            ]
        else
            seqList [
                Instr(X64.xorRegReg Reg.RAX Reg.RAX)
                yield! [firstSlot .. -8 .. lastSlot] |> List.map (fun off ->
                    if off >= -128 && off <= 127 then
                        Instr(movMemDisp8Reg Reg.RBP (int8 off) Reg.RAX)
                    else
                        Instr(movMemDisp32Reg Reg.RBP off Reg.RAX))
            ]

/// Compile to executable bytes
/// Generated function signature: nativeint (contextPtr) -> int64
/// contextPtr points to RuntimeContext (immediately before heap base)
let compileToBytes (backend: IBackend) (builtins: BuiltinRegistry) (expr: Expr) : byte[] =
    currentRootTraceFilter <- System.Environment.GetEnvironmentVariable("JS_GC_ROOT_TRACE_FUNC") |> Option.ofObj
    currentCompileFuncName <- "<main>"
    let initialStackOffset = -40  // 4 callee-saved pushes: R12[-8], R13[-16], R14[-24], R15[-32]
    let exnChainSlot = initialStackOffset
    let ctx = {
        FreeRegs = allocatableRegs
        VRegLoc = System.Collections.Generic.Dictionary()
        RootKinds = System.Collections.Generic.Dictionary()
        AllocSafepointRoots = computeAllocSafepointRoots expr
        NextAllocSafepoint = 0
        JsCallSafepointRoots = computeJsCallSafepointRoots expr
        NextJsCallSafepoint = 0
        StackOffset = initialStackOffset - 8
        ExnChainSlot = Some exnChainSlot
        IsMainEntry = true
        AllocatedCallerSaved = System.Collections.Generic.HashSet()
    }

    let body = compile ctx builtins expr
    currentCompileFuncName <- ""
    let argReg = entryContextReg
    let frameSize = computeFrameSize ctx initialStackOffset
    eprintfn "[codegen-main] frame=%d bytes (%d stack slots)" frameSize (frameSize / 8)

    let full = seqList [
        Instr(X64.push Reg.RBP)
        Instr(X64.movRegReg Reg.RBP Reg.RSP)
        Instr(X64.push Reg.R12)
        Instr(X64.push Reg.R13)   // .NET expects this preserved across calls
        Instr(X64.push Reg.R14)
        Instr(X64.push Reg.R15)   // .NET expects this preserved across calls
        genStackAlloc "<main>" frameSize
        Instr(movRegMemDisp8 Reg.R14 argReg 48y)
        Instr(movRegMemDisp8 Reg.R12 argReg 0y)
        // Store entry RBP in context for GC stack scanning
        conditionalSetEntryRBP
        genZeroInit ctx initialStackOffset frameSize
        saveEntryExnChain ctx
        body
    ]

    Js.Asm.StructuredAsm.compile backend "<main>" full

/// Compile to executable bytes with patches for direct calls
/// Generated function signature: nativeint (contextPtr) -> int64
let compileToBytesWithPatches (backend: IBackend) (builtins: BuiltinRegistry) (expr: Expr) : byte[] * AddrPatch list =
    currentRootTraceFilter <- System.Environment.GetEnvironmentVariable("JS_GC_ROOT_TRACE_FUNC") |> Option.ofObj
    currentCompileFuncName <- "<main>"
    let initialStackOffset = -40  // 4 callee-saved pushes: R12[-8], R13[-16], R14[-24], R15[-32]
    let exnChainSlot = initialStackOffset
    let ctx = {
        FreeRegs = allocatableRegs
        VRegLoc = System.Collections.Generic.Dictionary()
        RootKinds = System.Collections.Generic.Dictionary()
        AllocSafepointRoots = computeAllocSafepointRoots expr
        NextAllocSafepoint = 0
        JsCallSafepointRoots = computeJsCallSafepointRoots expr
        NextJsCallSafepoint = 0
        StackOffset = initialStackOffset - 8
        ExnChainSlot = Some exnChainSlot
        IsMainEntry = true
        AllocatedCallerSaved = System.Collections.Generic.HashSet()
    }

    let body = compile ctx builtins expr
    currentCompileFuncName <- ""
    let argReg = entryContextReg
    let frameSize = computeFrameSize ctx initialStackOffset
    eprintfn "[codegen-main-p] frame=%d bytes (%d stack slots)" frameSize (frameSize / 8)

    let full = seqList [
        Instr(X64.push Reg.RBP)
        Instr(X64.movRegReg Reg.RBP Reg.RSP)
        Instr(X64.push Reg.R12)
        Instr(X64.push Reg.R13)   // .NET expects this preserved across calls
        Instr(X64.push Reg.R14)
        Instr(X64.push Reg.R15)   // .NET expects this preserved across calls
        genStackAlloc "<main>" frameSize
        Instr(movRegMemDisp8 Reg.R14 argReg 48y)
        Instr(movRegMemDisp8 Reg.R12 argReg 0y)
        conditionalSetEntryRBP
        genZeroInit ctx initialStackOffset frameSize
        saveEntryExnChain ctx
        body
    ]

    Js.Asm.StructuredAsm.compileWithPatches backend "<main>" full

/// Compile a standalone function with internal calling convention
/// Used for builtins - no main wrapper, just the function itself
/// Args passed on stack at [rbp+16], [rbp+24], ...
let compileFunctionToBytes (backend: IBackend) (builtins: BuiltinRegistry) (func: FunDef) : byte[] =
    currentRootTraceFilter <- System.Environment.GetEnvironmentVariable("JS_GC_ROOT_TRACE_FUNC") |> Option.ofObj
    currentCompileFuncName <- func.Name
    let initialStackOffset = -8
    let exnChainSlot = initialStackOffset
    let ctx = {
        FreeRegs = allocatableRegs
        VRegLoc = System.Collections.Generic.Dictionary()
        RootKinds = System.Collections.Generic.Dictionary()
        AllocSafepointRoots = computeAllocSafepointRoots func.Body
        NextAllocSafepoint = 0
        JsCallSafepointRoots = computeJsCallSafepointRoots func.Body
        NextJsCallSafepoint = 0
        StackOffset = initialStackOffset - 8
        ExnChainSlot = Some exnChainSlot
        IsMainEntry = false
        AllocatedCallerSaved = System.Collections.Generic.HashSet()
    }

    // Load parameters from stack into vregs
    let loadParams =
        [0 .. func.Params - 1] |> List.map (fun i ->
            let offset = 16 + i * 8
            let loc = allocate ctx i
            match loc with
            | InReg reg ->
                if offset <= 127 then
                    Instr(movRegMemDisp8 reg Reg.RBP (int8 offset))
                else
                    Instr(movRegMemDisp32 reg Reg.RBP offset)
            | Stack stackOffset ->
                seqList [
                    if offset <= 127 then
                        Instr(movRegMemDisp8 Reg.RAX Reg.RBP (int8 offset))
                    else
                        Instr(movRegMemDisp32 Reg.RAX Reg.RBP offset)
                    storeTo ctx (Stack stackOffset)
                ]
        ) |> seqList

    let body = compile ctx builtins func.Body
    currentCompileFuncName <- ""

    // Compute exact frame size after compilation
    let frameSize = computeFrameSize ctx initialStackOffset
    let prologue = seqList [
        Instr(X64.push Reg.RBP)
        Instr(X64.movRegReg Reg.RBP Reg.RSP)
        genStackAlloc func.Name frameSize
        genZeroInit ctx initialStackOffset frameSize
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
            | InReg reg -> Instr(movRegMemDisp8 reg Reg.RBP 16y)
            | Stack stackOff ->
                seqList [
                    Instr(movRegMemDisp8 Reg.RAX Reg.RBP 16y)
                    storeTo ctx (Stack stackOff)
                ]
        else Nil
    let loadStackParam i =  // i is 0-based index into [RBP+32+] (includes env at i=0 for closures)
        let offset = 32 + i * 8
        let paramIdx = i + thisOff
        match paramLocs.[paramIdx] with
        | InReg reg ->
            if offset <= 127 then Instr(movRegMemDisp8 reg Reg.RBP (int8 offset))
            else Instr(movRegMemDisp32 reg Reg.RBP offset)
        | Stack stackOff ->
            seqList [
                if offset <= 127 then Instr(movRegMemDisp8 Reg.RAX Reg.RBP (int8 offset))
                else Instr(movRegMemDisp32 Reg.RAX Reg.RBP offset)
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
                    Instr(movRegMemDisp8 Reg.RAX Reg.RBP 24y)
                    // Need at least (1 + envOff) args to have the first user param
                    Instr(X64.movImm64 Reg.RCX (uint64 (1 + envOff)))
                    Br(Cond.CLess(Reg.RAX, Reg.RCX), pl "done", pl "s1")
                ])
            let loadBlocks =
                [0 .. userParamCount - 1] |> List.map (fun i ->
                    if i < userParamCount - 1 then
                        (pl (sprintf "s%d" (i + 1)), seqList [
                            loadStackParam (i + envOff)
                            Instr(movRegMemDisp8 Reg.RAX Reg.RBP 24y)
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
                    Instr(movRegMemDisp8 Reg.RAX Reg.RBP 24y)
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

/// Compile a program with function definitions
let compileProgramToBytes (backend: IBackend) (builtins: BuiltinRegistry) (prog: Program) (jsCallConvention: bool) : byte[] =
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
                | LetJsNewArray(_, _, b) | LetJsNewObject(_, _, b)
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
                | Case(_, thn, els) ->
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
                | LowIR.Return _ | LowIR.Goto _ | LowIR.Throw _ | LowIR.ThrowWithUnwind _ ->
                    linear <- false
        refs |> Seq.toList |> Set.ofList

    // Compile each function as a labeled block
    let swFuncs = System.Diagnostics.Stopwatch.StartNew()
    let funcBlocks =
        let out = ResizeArray<_>()
        let totalFuncs = prog.Functions.Length
        for i = 0 to totalFuncs - 1 do
            if i > 0 && i % 100 = 0 then
                eprintfn "[codegen-funcs] %d/%d (%dms)" i totalFuncs swFuncs.ElapsedMilliseconds
            let func = prog.Functions.[i]
            let initialStackOffset = -8
            let exnChainSlot = initialStackOffset
            let ctx = {
                FreeRegs = allocatableRegs
                VRegLoc = System.Collections.Generic.Dictionary()
                RootKinds = System.Collections.Generic.Dictionary()
                AllocSafepointRoots = computeAllocSafepointRoots func.Body
                NextAllocSafepoint = 0
                JsCallSafepointRoots = computeJsCallSafepointRoots func.Body
                NextJsCallSafepoint = 0
                StackOffset = initialStackOffset - 8
                ExnChainSlot = Some exnChainSlot
                IsMainEntry = false
                AllocatedCallerSaved = System.Collections.Generic.HashSet()
            }

            // Load parameters into vregs
            let loadParams =
                if not jsCallConvention then
                    // Old Call convention: params at [RBP+16+i*8]
                    [0 .. func.Params - 1] |> List.map (fun i ->
                        let offset = 16 + i * 8
                        let loc = allocate ctx i
                        match loc with
                        | InReg reg ->
                            if offset <= 127 then
                                Instr(movRegMemDisp8 reg Reg.RBP (int8 offset))
                            else
                                Instr(movRegMemDisp32 reg Reg.RBP offset)
                        | Stack stackOffset ->
                            seqList [
                                if offset <= 127 then
                                    Instr(movRegMemDisp8 Reg.RAX Reg.RBP (int8 offset))
                                else
                                    Instr(movRegMemDisp32 Reg.RAX Reg.RBP offset)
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
                Instr(X64.push Reg.RBP)
                Instr(X64.movRegReg Reg.RBP Reg.RSP)
                genStackAlloc func.Name frameSize
                genZeroInit ctx initialStackOffset frameSize
                saveEntryExnChain ctx
            ]
            out.Add((func.Name, seqList [prologue; loadParams; body]))
        out |> Seq.toList

    // Compile main (with context setup)
    let mainInitialStackOffset2 = -40  // 4 callee-saved pushes: R12[-8], R13[-16], R14[-24], R15[-32]
    let mainExnChainSlot2 = mainInitialStackOffset2
    let mainCtx = {
        FreeRegs = allocatableRegs
        VRegLoc = System.Collections.Generic.Dictionary()
        RootKinds = System.Collections.Generic.Dictionary()
        AllocSafepointRoots = computeAllocSafepointRoots prog.Main
        NextAllocSafepoint = 0
        JsCallSafepointRoots = computeJsCallSafepointRoots prog.Main
        NextJsCallSafepoint = 0
        StackOffset = mainInitialStackOffset2 - 8
        ExnChainSlot = Some mainExnChainSlot2
        IsMainEntry = true
        AllocatedCallerSaved = System.Collections.Generic.HashSet()
    }
    let argReg = entryContextReg
    currentRootTraceFilter <- System.Environment.GetEnvironmentVariable("JS_GC_ROOT_TRACE_FUNC") |> Option.ofObj
    currentCompileFuncName <- "<main>"
    let mainBody = compile mainCtx builtins prog.Main
    currentCompileFuncName <- ""
    let mainFrameSize2 = computeFrameSize mainCtx mainInitialStackOffset2
    let mainPrologue = seqList [
        Instr(X64.push Reg.RBP)
        Instr(X64.movRegReg Reg.RBP Reg.RSP)
        Instr(X64.push Reg.R12)
        Instr(X64.push Reg.R13)   // .NET expects this preserved across calls
        Instr(X64.push Reg.R14)
        Instr(X64.push Reg.R15)   // .NET expects this preserved across calls
        genStackAlloc "<main>" mainFrameSize2
        Instr(movRegMemDisp8 Reg.R14 argReg 48y)
        Instr(movRegMemDisp8 Reg.R12 argReg 0y)
        conditionalSetEntryRBP
        genZeroInit mainCtx mainInitialStackOffset2 mainFrameSize2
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
                    | LetJsNewArray(_, _, b) | LetJsNewObject(_, _, b)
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
                    | Case(_, thn, els) ->
                        work.Push(thn); work.Push(els)
                    | MultiLabel blocks ->
                        for (_, _, b) in blocks do work.Push(b)
                    | Loop(_, _, _, body, after) ->
                        work.Push(body); work.Push(after)
                    | PushCatchFrame(_, _, body, afterBody) ->
                        work.Push(body); work.Push(afterBody)
                    | LowIR.Return _ | LowIR.Goto _ | LowIR.Throw _ | LowIR.ThrowWithUnwind _ -> ()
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
    jitEmit cfg checkEndLbl (CRaw (movRegMem Reg.R10 Reg.RDX))
    let upperLbl = jitNewBlock cfg
    jitTerm cfg checkEndLbl (CJcc(Cond.CBelow(targetReg, Reg.R10), nextLbl, upperLbl))
    jitEmit cfg upperLbl (CRaw (movRegMemDisp8 Reg.R10 Reg.RDX 8y))
    jitTerm cfg upperLbl (CJcc(Cond.CBelow(targetReg, Reg.R10), okLbl, nextLbl))
    jitEmit cfg nextLbl (CRaw (X64.addImm32 Reg.RDX 16))
    jitEmit cfg nextLbl (CRaw (X64.subImm32 Reg.R11 1))
    jitTerm cfg nextLbl (CJmp loopLbl)

/// Resolve or pre-allocate a named block in the JitCfg
let private jitLabel (cfg: JitCfg) (name: string) : int =
    match cfg.Labels.TryGetValue(name) with
    | true, idx -> idx
    | false, _ ->
        let idx = jitNewBlock cfg
        cfg.Labels.[name] <- idx
        idx

/// Flatten a linear S tree (Instr/Seq/Nil/CallAddr/CallLabel/LeaLabel) into CInstrs.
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
    diagFlattenSCalls <- diagFlattenSCalls + 1
    match s with
    | Nil -> block
    | Instr bytes -> jitEmit cfg block (CRaw bytes); block
    | CallAddr addr -> jitEmit cfg block (CCallAddr addr); block
    | CallLabel label -> jitEmit cfg block (CCallLabel (jitLabel cfg label)); block
    | LeaLabel(reg, label) -> jitEmit cfg block (CLeaLabel(reg, jitLabel cfg label)); block
    | Seq(a, b) ->
        let block' = jitFlattenS cfg block a
        jitFlattenS cfg block' b
    | other ->
        diagFlattenSFallback <- diagFlattenSFallback + 1
        jitLowerS cfg block other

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

/// JIT compile linear prefix — mirrors compileLinear but emits directly to JitCfg.
/// Returns (continuationBlock, terminalExpr).
let rec private jitCompileLinear (ctx: AllocCtx) (builtins: BuiltinRegistry) (cfg: JitCfg) (startBlock: int) (startExpr: Expr) : int * Expr =
    let mutable block = startBlock
    let mutable current = startExpr
    let mutable running = true
    while running do
        match current with
        | LetAtom(vr, atom, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- atomIsRoot ctx atom
            block <- jitFlattenS cfg block (loadAtom ctx atom)
            block <- jitFlattenS cfg block (storeTo ctx loc)
            current <- body
        | LetPrim(vr, LowBuiltin("AllocPtr"), [], body) ->
            current <- LetAllocPtr(vr, body)
        | LetPrim(vr, primop, args, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- classifyPrimResult ctx primop
            block <- jitFlattenS cfg block (genPrimop ctx builtins primop args)
            block <- jitFlattenS cfg block (storeTo ctx loc)
            current <- body
        | LetLoad(vr, width, ptr, body) ->
            let loc = allocate ctx vr
            // Only 32-bit loads can yield compressed heap refs; W8/W16 results
            // (chars, flag bytes) are raw ints and must never be root-marked —
            // a char code ≡ 0 mod 8 aliases a young-space offset and the GC
            // would "evacuate" it (see classifyPrimResult comment).
            ctx.RootKinds.[vr] <- (width = W32)
            block <- jitFlattenS cfg block (loadAtomTo ctx ptr Reg.RAX)
            let widthInstr = match width with | W8 -> movzxRegMemByte Reg.RAX Reg.RAX | W16 -> movzxRegMemWord Reg.RAX Reg.RAX | W32 -> movReg32Mem Reg.RAX Reg.RAX | W64 -> movRegMem Reg.RAX Reg.RAX
            jitEmit cfg block (CRaw widthInstr)
            block <- jitFlattenS cfg block (storeTo ctx loc)
            current <- body
        | Store(width, ptr, value, body) ->
            block <- jitFlattenS cfg block (loadAtomTo ctx ptr Reg.RAX)
            block <- jitFlattenS cfg block (loadAtomTo ctx value Reg.RCX)
            let widthInstr = match width with | W8 -> movMemReg8 Reg.RAX Reg.RCX | W16 -> movMemReg16 Reg.RAX Reg.RCX | W32 -> movMemReg32 Reg.RAX Reg.RCX | W64 -> movMemReg Reg.RAX Reg.RCX
            jitEmit cfg block (CRaw widthInstr)
            current <- body
        | LetPtrAdd(vr, ptr, offset, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- false
            block <- jitFlattenS cfg block (loadAtomTo ctx ptr Reg.RAX)
            block <- jitFlattenS cfg block (loadAtomTo ctx offset Reg.RCX)
            jitEmit cfg block (CRaw (X64.addRegReg Reg.RAX Reg.RCX))
            block <- jitFlattenS cfg block (storeTo ctx loc)
            current <- body
        | LetHeapLoad(vr, width, ptr, offset, body) ->
            diagLetHeapLoad <- diagLetHeapLoad + 1
            let loc = allocate ctx vr
            // W32 heap-field loads may be compressed refs; W8/W16 never are.
            ctx.RootKinds.[vr] <- (width = W32)
            // Inline guard: emit tag check + heap load as single CRaw with forward jumps
            block <- jitFlattenS cfg block (loadAtomTo ctx ptr Reg.RAX)
            // Build the inline guard bytes:
            //   mov rdx, rax; and rdx, 7; jnz .bad; <heap load>; jmp .done; .bad: mov rax, 3; .done:
            let tagCheck = Array.append (X64.movRegReg Reg.RDX Reg.RAX) (andImm32 Reg.RDX 7) // 3+7=10
            let badPath = X64.movImm64 Reg.RAX 3UL  // undefined
            let guardBytes =
                if isBoxValueAccess width offset then
                    let absAndHeader = Array.concat [|
                        leaRegSib Reg.RAX Reg.R14 Reg.RAX 1
                        movReg32Mem Reg.RDX Reg.RAX
                        X64.cmpImm32 Reg.RDX boxAliasHeader
                    |]
                    let normalLoad = Array.concat [|
                        X64.addImm32 Reg.RAX (int offset)
                        movReg32Mem Reg.RAX Reg.RAX
                    |]
                    let aliasLoad = Array.concat [|
                        X64.addImm32 Reg.RAX boxAliasTargetOffset
                        movReg32Mem Reg.RAX Reg.RAX
                        leaRegSib Reg.RAX Reg.R14 Reg.RAX 1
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
                        let lea = leaRegSib Reg.RAX Reg.R14 Reg.RAX 1  // 4 bytes
                        let addOff = if offset <> 0L then X64.addImm32 Reg.RAX (int offset) else [||]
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
            current <- body
        | HeapStore(width, ptr, offset, value, body) ->
            diagHeapStore <- diagHeapStore + 1
            // Inline guard: if tagged ptr, skip store entirely
            block <- jitFlattenS cfg block (loadAtomTo ctx ptr Reg.RAX)
            let valueLoadBytes = match loadAtomTo ctx value Reg.RCX with | Nil -> [||] | Instr b -> b | s -> failwithf "unexpected non-linear S from loadAtomTo in HeapStore: %A" s
            let tagCheck = Array.append (X64.movRegReg Reg.RDX Reg.RAX) (andImm32 Reg.RDX 7)
            let guardBytes =
                if isBoxValueAccess width offset then
                    let absAndHeader = Array.concat [|
                        leaRegSib Reg.RAX Reg.R14 Reg.RAX 1
                        movReg32Mem Reg.RDX Reg.RAX
                        X64.cmpImm32 Reg.RDX boxAliasHeader
                    |]
                    let normalStore = Array.concat [|
                        X64.addImm32 Reg.RAX (int offset)
                        valueLoadBytes
                        movMemReg32 Reg.RAX Reg.RCX
                    |]
                    let aliasStore = Array.concat [|
                        X64.addImm32 Reg.RAX boxAliasTargetOffset
                        movReg32Mem Reg.RAX Reg.RAX
                        leaRegSib Reg.RAX Reg.R14 Reg.RAX 1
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
                        let lea = leaRegSib Reg.RAX Reg.R14 Reg.RAX 1
                        let addOff = if offset <> 0L then X64.addImm32 Reg.RAX (int offset) else [||]
                        let stWidthInstr = match width with | W8 -> movMemReg8 Reg.RAX Reg.RCX | W16 -> movMemReg16 Reg.RAX Reg.RCX | W32 -> movMemReg32 Reg.RAX Reg.RCX | W64 -> movMemReg Reg.RAX Reg.RCX
                        Array.concat [| lea; addOff; valueLoadBytes; stWidthInstr |]
                    let jnzOffset = storeOp.Length
                    Array.concat [|
                        tagCheck
                        [| 0x75uy; byte jnzOffset |]   // JNZ .done (skip store if tagged)
                        storeOp
                    |]
            jitEmit cfg block (CRaw guardBytes)
            current <- body
        | LetAllocPtr(vr, body) ->
            diagLetAllocPtr <- diagLetAllocPtr + 1
            ctx.RootKinds.[vr] <- false
            // GC pre-check — direct block emission
            if gcTrampolineAddr <> 0L then
                gcCheckCount <- gcCheckCount + 1
                let lblGcTrig = jitNewBlock cfg
                let lblGcOk = jitNewBlock cfg
                let liveRoots =
                    if ctx.NextAllocSafepoint < ctx.AllocSafepointRoots.Length then
                        let roots = ctx.AllocSafepointRoots.[ctx.NextAllocSafepoint]
                        ctx.NextAllocSafepoint <- ctx.NextAllocSafepoint + 1
                        roots
                    else
                        [||]
                let rootLocs =
                    liveRoots
                    |> Array.choose (fun vr ->
                        match ctx.RootKinds.TryGetValue(vr), ctx.VRegLoc.TryGetValue(vr) with
                        | (true, true), (true, loc) -> Some loc
                        | _ -> None)
                    |> Seq.distinct
                    |> Seq.toArray
                let rootCount = rootLocs.Length
                let rootBytes = rootCount * 8
                let rootFrameBytes = 16 + rootBytes
                block <- jitFlattenS cfg block (loadContextField Reg.RCX 8)  // AllocEnd
                jitTerm cfg block (CJcc(Cond.CLess(allocPtrReg, Reg.RCX), lblGcOk, lblGcTrig))
                // Trig: save, GC call, restore
                jitFlattenS cfg lblGcTrig (storeContextField 0 allocPtrReg) |> ignore
                jitEmit cfg lblGcTrig (CRaw (X64.push Reg.RBX))
                jitEmit cfg lblGcTrig (CRaw (X64.push Reg.RAX))
                for r in allocatableRegs do jitEmit cfg lblGcTrig (CRaw (X64.push r))
                jitEmit cfg lblGcTrig (CRaw (X64.subImm32 Reg.RSP rootFrameBytes))
                jitFlattenS cfg lblGcTrig (loadContextField Reg.RDX 392) |> ignore
                jitEmit cfg lblGcTrig (CRaw (movMemReg Reg.RSP Reg.RDX))
                jitEmit cfg lblGcTrig (CRaw (X64.movImm64 Reg.RDX (uint64 rootCount)))
                jitEmit cfg lblGcTrig (CRaw (movMemDisp8Reg Reg.RSP 8y Reg.RDX))
                if rootCount > 0 then
                    for i = 0 to rootCount - 1 do
                        jitFlattenS cfg lblGcTrig (loadLocToReg rootLocs.[i] Reg.RDX) |> ignore
                        let off = 16 + i * 8
                        if off >= -128 && off <= 127 then
                            jitEmit cfg lblGcTrig (CRaw (movMemDisp8Reg Reg.RSP (int8 off) Reg.RDX))
                        else
                            jitEmit cfg lblGcTrig (CRaw (movMemDisp32Reg Reg.RSP off Reg.RDX))
                jitEmit cfg lblGcTrig (CRaw (X64.movRegReg Reg.RDX Reg.RSP))
                jitFlattenS cfg lblGcTrig (storeContextField 392 Reg.RDX) |> ignore
                jitEmit cfg lblGcTrig (CRaw (X64.movImm64 Reg.RDX (uint64 rootCount)))
                jitFlattenS cfg lblGcTrig (storeContextField 400 Reg.RDX) |> ignore
                jitEmit cfg lblGcTrig (CRaw (X64.movRegReg Reg.RBX Reg.RSP))
                jitFlattenS cfg lblGcTrig (loadContextField Reg.RDI 168) |> ignore
                jitEmit cfg lblGcTrig (CRaw (X64.movRegReg Reg.RSI Reg.RBX))
                jitEmit cfg lblGcTrig (CRaw (andImm32 Reg.RSP -16))
                jitEmit cfg lblGcTrig (CCallAddr gcTrampolineAddr)
                jitEmit cfg lblGcTrig (CRaw (X64.movRegReg Reg.RSP Reg.RBX))
                jitEmit cfg lblGcTrig (CRaw (X64.movRegReg Reg.R15 Reg.RSP))
                jitEmit cfg lblGcTrig (CRaw (movRegMem Reg.RDX Reg.R15))
                jitFlattenS cfg lblGcTrig (storeContextField 392 Reg.RDX) |> ignore
                jitEmit cfg lblGcTrig (CRaw (X64.addImm32 Reg.RSP rootFrameBytes))
                for r in List.rev allocatableRegs do jitEmit cfg lblGcTrig (CRaw (X64.pop r))
                jitEmit cfg lblGcTrig (CRaw (X64.pop Reg.RAX))
                if rootCount > 0 then
                    for i = 0 to rootCount - 1 do
                        let off = 16 + i * 8
                        if off >= -128 && off <= 127 then
                            jitEmit cfg lblGcTrig (CRaw (movRegMemDisp8 Reg.RDX Reg.R15 (int8 off)))
                        else
                            jitEmit cfg lblGcTrig (CRaw (movRegMemDisp32 Reg.RDX Reg.R15 off))
                        jitFlattenS cfg lblGcTrig (storeRegToLoc rootLocs.[i] Reg.RDX) |> ignore
                jitEmit cfg lblGcTrig (CRaw (X64.pop Reg.RBX))
                jitEmit cfg lblGcTrig (CRaw (X64.xorRegReg Reg.RDX Reg.RDX))
                jitFlattenS cfg lblGcTrig (storeContextField 400 Reg.RDX) |> ignore
                jitFlattenS cfg lblGcTrig (loadContextField allocPtrReg 0) |> ignore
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
            block <- jitFlattenS cfg block (storeContextField 0 allocPtrReg)
            current <- body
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
            jitEmit cfg block (CRaw (movRegMemDisp8 Reg.RAX Reg.RBP 24y))
            block <- jitFlattenS cfg block (storeTo ctx loc)
            current <- body
        | LetJsArgsBase(vr, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- false
            jitEmit cfg block (CRaw (X64.movRegReg Reg.RAX Reg.RBP))
            jitEmit cfg block (CRaw (X64.addImm32 Reg.RAX 32))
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
            current <- body
        | LowIR.JsArraySet(arr, idx, value, body) ->
            block <- jitFlattenS cfg block (genPrimop ctx builtins (LowBuiltin "arr_set") [arr; idx; value])
            current <- body
        | LetJsNewArray(vr, elems, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- true
            block <- jitFlattenS cfg block (genPrimop ctx builtins (LowBuiltin "arr_alloc") [smiLit elems.Length])
            block <- jitFlattenS cfg block (storeTo ctx loc)
            for i = 0 to elems.Length - 1 do
                block <- jitFlattenS cfg block (seqList [
                    loadAtomTo ctx (Vreg vr) Reg.RAX
                    Instr(leaRegSib Reg.RAX Reg.R14 Reg.RAX 1)
                    loadAtomTo ctx elems.[i] Reg.RCX
                    Instr(movMemDisp32Reg32 Reg.RAX (8 + i * 4) Reg.RCX)
                ])
            current <- body
        | LetJsNewObject(vr, _, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- true
            jitEmit cfg block (CRaw (X64.movImm64 Reg.RAX 0UL))
            block <- jitFlattenS cfg block (storeTo ctx loc)
            current <- body
        | Call(vr, funcName, args, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- true
            let allocatedCallerSaved = allocatableRegs
            let totalPushes = allocatedCallerSaved.Length + args.Length
            let alignPad = if totalPushes % 2 = 1 then 8 else 0
            for reg in allocatedCallerSaved do jitEmit cfg block (CRaw (X64.push reg))
            if alignPad > 0 then jitEmit cfg block (CRaw (X64.subImm32 Reg.RSP alignPad))
            for arg in List.rev args do
                block <- jitFlattenS cfg block (loadAtomTo ctx arg Reg.RCX)
                jitEmit cfg block (CRaw (X64.push Reg.RCX))
            let funcIdx = jitLabel cfg funcName
            jitEmit cfg block (CCallLabel funcIdx)
            let cleanup = args.Length * 8 + alignPad
            if cleanup > 0 then jitEmit cfg block (CRaw (X64.addImm32 Reg.RSP cleanup))
            for reg in List.rev allocatedCallerSaved do jitEmit cfg block (CRaw (X64.pop reg))
            // Reload R12 from context — callee may have bumped allocPtr
            block <- jitFlattenS cfg block (loadContextField allocPtrReg 0)
            block <- jitFlattenS cfg block (storeTo ctx loc)
            current <- body
        | CallIndirect(vr, addr, args, body) ->
            diagCallIndirect <- diagCallIndirect + 1
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- true
            let allocatedCallerSaved = allocatableRegs
            let totalPushes = allocatedCallerSaved.Length + args.Length
            let alignPad = if totalPushes % 2 = 1 then 8 else 0
            for reg in allocatedCallerSaved do jitEmit cfg block (CRaw (X64.push reg))
            if alignPad > 0 then jitEmit cfg block (CRaw (X64.subImm32 Reg.RSP alignPad))
            for arg in List.rev args do
                block <- jitFlattenS cfg block (loadAtomTo ctx arg Reg.RCX)
                jitEmit cfg block (CRaw (X64.push Reg.RCX))
            block <- jitFlattenS cfg block (loadAtomTo ctx addr Reg.RAX)
            let okCallLbl = jitNewBlock cfg
            let badLbl = jitNewBlock cfg
            let contLbl = jitNewBlock cfg
            jitEmitExecIntervalGuard cfg block Reg.RAX okCallLbl badLbl
            jitEmitIndirectCallBadTarget cfg badLbl Reg.RAX Reg.RCX contLbl
            jitFlattenS cfg okCallLbl (loadAtomTo ctx addr Reg.RAX) |> ignore
            jitEmit cfg okCallLbl (CRaw (callReg Reg.RAX))
            jitTerm cfg okCallLbl (CJmp contLbl)
            block <- contLbl
            let cleanup = args.Length * 8 + alignPad
            if cleanup > 0 then jitEmit cfg block (CRaw (X64.addImm32 Reg.RSP cleanup))
            for reg in List.rev allocatedCallerSaved do jitEmit cfg block (CRaw (X64.pop reg))
            // Reload R12 from context — callee may have bumped allocPtr
            block <- jitFlattenS cfg block (loadContextField allocPtrReg 0)
            block <- jitFlattenS cfg block (storeTo ctx loc)
            current <- body
        | CallDirect(vr, addr, args, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- true
            let argRegs = [Reg.RCX; Reg.RDX; Reg.R8; Reg.R9]
            let stackArgs = if args.Length > 4 then args |> List.skip 4 else []
            for arg in List.rev stackArgs do
                block <- jitFlattenS cfg block (loadAtomTo ctx arg Reg.RAX)
                jitEmit cfg block (CRaw (X64.push Reg.RAX))
            jitEmit cfg block (CRaw (X64.subImm32 Reg.RSP 32))
            for i, arg in args |> List.truncate 4 |> List.indexed do
                block <- jitFlattenS cfg block (loadAtomTo ctx arg argRegs.[i])
            jitEmit cfg block (CCallAddr addr)
            jitEmit cfg block (CRaw (X64.addImm32 Reg.RSP 32))
            if stackArgs.Length > 0 then jitEmit cfg block (CRaw (X64.addImm32 Reg.RSP (stackArgs.Length * 8)))
            block <- jitFlattenS cfg block (storeTo ctx loc)
            current <- body
        | JsCall(vr, funcName, thisArg, args, body) ->
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- true
            let allocatedCallerSaved = allocatableRegs
            let argCount = List.length args
            let totalPushes = allocatedCallerSaved.Length + argCount + 2
            let alignPad = if totalPushes % 2 = 1 then 8 else 0
            for reg in allocatedCallerSaved do jitEmit cfg block (CRaw (X64.push reg))
            if alignPad > 0 then jitEmit cfg block (CRaw (X64.subImm32 Reg.RSP alignPad))
            for arg in List.rev args do
                block <- jitFlattenS cfg block (loadAtomTo ctx arg Reg.RAX)
                jitEmit cfg block (CRaw (X64.push Reg.RAX))
            jitEmit cfg block (CRaw (X64.movImm64 Reg.RAX (uint64 argCount)))
            jitEmit cfg block (CRaw (X64.push Reg.RAX))
            block <- jitFlattenS cfg block (loadAtomTo ctx thisArg Reg.RAX)
            jitEmit cfg block (CRaw (X64.push Reg.RAX))
            let funcIdx = jitLabel cfg funcName
            jitEmit cfg block (CCallLabel funcIdx)
            let stackUsed = (argCount + 2) * 8 + alignPad
            if stackUsed > 0 then jitEmit cfg block (CRaw (X64.addImm32 Reg.RSP stackUsed))
            for reg in List.rev allocatedCallerSaved do jitEmit cfg block (CRaw (X64.pop reg))
            // Reload R12 from context — callee may have bumped allocPtr
            block <- jitFlattenS cfg block (loadContextField allocPtrReg 0)
            block <- jitFlattenS cfg block (storeTo ctx loc)
            current <- body
        | JsCallIndirect(vr, addr, thisArg, args, body) ->
            diagJsCallIndirect <- diagJsCallIndirect + 1
            let loc = allocate ctx vr
            ctx.RootKinds.[vr] <- true
            let allocatedCallerSaved = allocatableRegs
            let argCount = List.length args
            let totalPushes = allocatedCallerSaved.Length + argCount + 2
            let alignPad = if totalPushes % 2 = 1 then 8 else 0
            for reg in allocatedCallerSaved do jitEmit cfg block (CRaw (X64.push reg))
            if alignPad > 0 then jitEmit cfg block (CRaw (X64.subImm32 Reg.RSP alignPad))
            for arg in List.rev args do
                block <- jitFlattenS cfg block (loadAtomTo ctx arg Reg.RAX)
                jitEmit cfg block (CRaw (X64.push Reg.RAX))
            jitEmit cfg block (CRaw (X64.movImm64 Reg.RAX (uint64 argCount)))
            jitEmit cfg block (CRaw (X64.push Reg.RAX))
            block <- jitFlattenS cfg block (loadAtomTo ctx thisArg Reg.RAX)
            jitEmit cfg block (CRaw (X64.push Reg.RAX))
            block <- jitFlattenS cfg block (loadAtomTo ctx addr Reg.RCX)
            let okCallLbl = jitNewBlock cfg
            let badLbl = jitNewBlock cfg
            let contLbl = jitNewBlock cfg
            jitEmitExecIntervalGuard cfg block Reg.RCX okCallLbl badLbl
            jitEmitIndirectCallBadTarget cfg badLbl Reg.RCX Reg.RAX contLbl
            jitFlattenS cfg okCallLbl (loadAtomTo ctx addr Reg.RCX) |> ignore
            jitEmit cfg okCallLbl (CRaw (callReg Reg.RCX))
            jitTerm cfg okCallLbl (CJmp contLbl)
            block <- contLbl
            let stackUsed = (argCount + 2) * 8 + alignPad
            if stackUsed > 0 then jitEmit cfg block (CRaw (X64.addImm32 Reg.RSP stackUsed))
            for reg in List.rev allocatedCallerSaved do jitEmit cfg block (CRaw (X64.pop reg))
            // Reload R12 from context — callee may have bumped allocPtr
            block <- jitFlattenS cfg block (loadContextField allocPtrReg 0)
            block <- jitFlattenS cfg block (storeTo ctx loc)
            current <- body
        | PopCatch(body) ->
            let exnChainOffset = 112
            let savedRegsSize = allocatableRegs.Length * 8
            block <- jitFlattenS cfg block (Instr(movRegMem Reg.RDX Reg.RSP))
            block <- jitFlattenS cfg block (storeContextField exnChainOffset Reg.RDX)
            jitEmit cfg block (CRaw (X64.addImm32 Reg.RSP (24 + savedRegsSize)))
            current <- body
        | _ ->
            running <- false
    (block, current)

/// JIT compile LetICGet — builds IC S tree and lowers it, returns the done block index.
and private jitCompileICGet (ctx: AllocCtx) (builtins: BuiltinRegistry) (cfg: JitCfg) (curBlock: int) (loc: Location) (obj: Atom) (propHash: int64) (icDataAddr: int64) : int =
    if disableICGetForDebug then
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
                Instr(andImm32 Reg.RDX 7)
            ]))
            (il "ic_guard", Br(Cond.CNotZero(Reg.RDX), il "ic_undef", il "ic_fast"))
            (il "ic_undef", seqList [
                Instr(X64.movRegReg Reg.RCX Reg.RDX)
                Instr(andImm32 Reg.RCX -2)
                Instr(X64.subImm32 Reg.RCX 2)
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
                [Instr(X64.addImm32 Reg.RSP 8)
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
                Instr(leaRegSib Reg.RAX Reg.R14 Reg.RAX 1)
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
                    Instr(leaRegSib Reg.RAX Reg.R14 Reg.RAX 1)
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
                    loadContextField Reg.RCX 0
                    Instr(X64.cmpRegReg Reg.RCX allocPtrReg)
                    Instr(X64.jleRel32 3)
                    Instr(X64.movRegReg allocPtrReg Reg.RCX)
                    storeContextField 0 allocPtrReg
                    Instr(X64.pop Reg.RCX)
                    Instr(X64.movImm64 Reg.RAX (uint64 icDataAddr))
                    Instr(X64.push Reg.RAX)
                    Instr(X64.movImm64 Reg.RAX (uint64 propHash))
                    Instr(X64.push Reg.RAX)
                    Instr(X64.push Reg.RCX)
                    if icSlowPathAddr <> 0L then CallAddr icSlowPathAddr
                    else Instr(X64.movImm64 Reg.RAX 0UL)
                    Instr(X64.addImm32 Reg.RSP 24)
                    // Reload R12 from context[0] — IC slow path may advance it
                    loadContextField allocPtrReg 0
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImm32 Reg.RDX 7)
                    Instr(X64.subImm32 Reg.RDX 7)
                ])
            (il "ic_sentinel_chk", Br(Cond.CZero Reg.RDX, il "ic_accessor", il "ic_miss_normal"))
            (il "ic_accessor", seqList [
                    loadContextField Reg.RDX 304
                    Instr(X64.testRegReg Reg.RDX Reg.RDX)
                ])
            (il "ic_proxy_chk", Br(Cond.CNotZero(Reg.RDX), il "ic_proxy_get", il "ic_accessor_normal"))
            (il "ic_proxy_get", seqList (
                [
                    loadContextField Reg.RAX 0
                    Instr(X64.movImm64 Reg.RCX (uint64 (4L ||| (0x42L <<< 8) ||| (3L <<< 16))))
                    Instr(movMemReg32 Reg.RAX Reg.RCX)
                    Instr(X64.movImm64 Reg.RCX 0UL)
                    Instr(movMemDisp8Reg32 Reg.RAX 4y Reg.RCX)
                    loadContextField Reg.RCX 304
                    Instr(movMemDisp8Reg32 Reg.RAX 8y Reg.RCX)
                    loadContextField Reg.RCX 312
                    Instr(movMemDisp8Reg32 Reg.RAX 12y Reg.RCX)
                    loadContextField Reg.RCX 320
                    Instr(movMemDisp8Reg32 Reg.RAX 16y Reg.RCX)
                    Instr(subRegReg Reg.RAX Reg.R14)
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    loadContextField Reg.RAX 0
                    Instr(X64.addImm32 Reg.RAX 24)
                    storeContextField 0 Reg.RAX
                    Instr(X64.movRegReg allocPtrReg Reg.RAX)
                    Instr(X64.movImm64 Reg.RCX 0UL)
                    storeContextField 304 Reg.RCX
                    loadContextField Reg.RAX 256
                    loadContextField Reg.RCX 264
                    Instr(X64.push Reg.RDX)
                    Instr(X64.push Reg.RCX)
                    Instr(X64.push Reg.RAX)
                    if fnApplyAddr <> 0L then CallAddr fnApplyAddr
                    else Instr(X64.movImm64 Reg.RAX 3UL)
                    Instr(X64.addImm32 Reg.RSP 24)
                    Instr(X64.movRegReg Reg.RCX Reg.RAX)
                ] @ restoreInstrs @ [
                    loadContextField allocPtrReg 0
                    Instr(X64.movRegReg Reg.RAX Reg.RCX)
                    storeTo ctx loc
                    Goto (il "ic_done")
                ]))
            (il "ic_accessor_normal", seqList (
                [
                    loadContextField Reg.RAX 256
                    loadContextField Reg.RCX 264
                    Instr(X64.movImm64 Reg.RDX 3UL)
                    Instr(X64.push Reg.RDX)
                    Instr(X64.push Reg.RCX)
                    Instr(X64.push Reg.RAX)
                    if fnApplyAddr <> 0L then CallAddr fnApplyAddr
                    else Instr(X64.movImm64 Reg.RAX 3UL)
                    Instr(X64.addImm32 Reg.RSP 24)
                    Instr(X64.movRegReg Reg.RCX Reg.RAX)
                ] @ restoreInstrs @ [
                    loadContextField allocPtrReg 0
                    Instr(X64.movRegReg Reg.RAX Reg.RCX)
                    storeTo ctx loc
                    Goto (il "ic_done")
                ]))
            (il "ic_miss_normal", seqList (
                [
                    Instr(X64.movRegReg Reg.RCX Reg.RAX)
                ] @ restoreInstrs @ [
                    loadContextField allocPtrReg 0
                    Instr(X64.movRegReg Reg.RAX Reg.RCX)
                    storeTo ctx loc
                    Goto (il "ic_done")
                ]))
            (il "ic_done", Nil)
        ]
        let _ = jitLowerS cfg curBlock icS
        cfg.Labels.[il "ic_done"]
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
                Instr(andImm32 Reg.RDX 7)
            ]))
            (pl "pic_guard", Br(Cond.CNotZero(Reg.RDX), pl "pic_undef", pl "pic_fast"))
            (pl "pic_undef", seqList [
                Instr(X64.movRegReg Reg.RCX Reg.RDX)
                Instr(andImm32 Reg.RCX -2)
                Instr(X64.subImm32 Reg.RCX 2)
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
                [Instr(X64.addImm32 Reg.RSP 8)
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
                Instr(leaRegSib Reg.RAX Reg.R14 Reg.RAX 1)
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
                [ Instr(X64.pop Reg.RAX); Instr(leaRegSib Reg.RAX Reg.R14 Reg.RAX 1)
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
                [ Instr(X64.pop Reg.RAX); Instr(leaRegSib Reg.RAX Reg.R14 Reg.RAX 1)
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
                [ Instr(X64.pop Reg.RAX); Instr(leaRegSib Reg.RAX Reg.R14 Reg.RAX 1)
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
                [ Instr(X64.pop Reg.RAX); Instr(leaRegSib Reg.RAX Reg.R14 Reg.RAX 1)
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
                  loadContextField Reg.RCX 0
                  Instr(X64.cmpRegReg Reg.RCX allocPtrReg)
                  Instr(X64.jleRel32 3)
                  Instr(X64.movRegReg allocPtrReg Reg.RCX)
                  storeContextField 0 allocPtrReg
                  Instr(X64.pop Reg.RCX)
                  Instr(X64.movImm64 Reg.RAX (uint64 icDataAddr)); Instr(X64.push Reg.RAX)
                  Instr(X64.movImm64 Reg.RAX (uint64 propHash)); Instr(X64.push Reg.RAX)
                  Instr(X64.push Reg.RCX)
                  if polyICSlowPathAddr <> 0L then CallAddr polyICSlowPathAddr
                  elif icSlowPathAddr <> 0L then CallAddr icSlowPathAddr
                  else Instr(X64.movImm64 Reg.RAX 0UL)
                  Instr(X64.addImm32 Reg.RSP 24)
                  Instr(X64.movRegReg Reg.RCX Reg.RAX)
                ] @ picRestoreInstrs @ [
                    loadContextField allocPtrReg 0
                    Instr(X64.movRegReg Reg.RAX Reg.RCX); storeTo ctx loc
                    Goto (pl "pic_done") ]))
            (pl "pic_done", Nil)
        ]
        let _ = jitLowerS cfg curBlock picS
        cfg.Labels.[pl "pic_done"]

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
                match terminal with
                | Return(atom) ->
                    if ctx.IsMainEntry then
                        jitFlattenS cfg curBlock (loadAtom ctx atom) |> ignore
                        jitEmit cfg curBlock (CRaw (X64.movRegReg Reg.RCX Reg.RAX))
                        jitFlattenS cfg curBlock (restoreEntryExnChain ctx) |> ignore
                        jitFlattenS cfg curBlock (storeContextField 0 Reg.R12) |> ignore
                        jitEmit cfg curBlock (CRaw (X64.movRegReg Reg.RAX Reg.RCX))
                        jitEmit cfg curBlock (CRaw (movRegMemDisp8 Reg.R15 Reg.RBP -32y))
                        jitEmit cfg curBlock (CRaw (movRegMemDisp8 Reg.R14 Reg.RBP -24y))
                        jitEmit cfg curBlock (CRaw (movRegMemDisp8 Reg.R13 Reg.RBP -16y))
                        jitEmit cfg curBlock (CRaw (movRegMemDisp8 Reg.R12 Reg.RBP -8y))
                        jitEmit cfg curBlock (CRaw (X64.movRegReg Reg.RSP Reg.RBP))
                        jitEmit cfg curBlock (CRaw (X64.pop Reg.RBP))
                        jitTerm cfg curBlock CRet
                    else
                        jitFlattenS cfg curBlock (loadAtom ctx atom) |> ignore
                        jitFlattenS cfg curBlock (restoreEntryExnChain ctx) |> ignore
                        jitEmit cfg curBlock (CRaw (X64.movRegReg Reg.RSP Reg.RBP))
                        jitEmit cfg curBlock (CRaw (X64.pop Reg.RBP))
                        jitTerm cfg curBlock CRet
                    deliver itemCont (jitNewBlock cfg)
                    iterating <- false

                | Throw(contLabel, value) ->
                    jitFlattenS cfg curBlock (loadAtom ctx value) |> ignore
                    let tgt = jitLabel cfg (jitScopedLabelKey contLabel)
                    jitTerm cfg curBlock (CJmp tgt)
                    deliver itemCont (jitNewBlock cfg)
                    iterating <- false

                | LowIR.Goto(name) ->
                    let tgt = jitLabel cfg (jitScopedLabelKey name)
                    jitTerm cfg curBlock (CJmp tgt)
                    deliver itemCont (jitNewBlock cfg)
                    iterating <- false

                | Label(name, body) ->
                    let labelBlock = jitLabel cfg (jitScopedLabelKey name)
                    if cfg.Blocks.[curBlock].Term.IsNone then
                        jitTerm cfg curBlock (CJmp labelBlock)
                    iterBlock <- labelBlock
                    iterExpr <- body

                | MultiLabel(blocks) ->
                    for (_, paramVregs, _) in blocks do
                        for vr in paramVregs do
                            allocate ctx vr |> ignore
                    let labelBlocks = blocks |> List.map (fun (name, _, _) -> jitLabel cfg (jitScopedLabelKey name))
                    if cfg.Blocks.[curBlock].Term.IsNone then
                        jitTerm cfg curBlock (CJmp labelBlocks.[0])
                    let continuation = ref (jitNewBlock cfg)
                    let rec enqueueBlock i =
                        if i >= blocks.Length then
                            deliver itemCont !continuation
                        else
                            let (_, _, body) = blocks.[i]
                            let blockIdx = labelBlocks.[i]
                            push blockIdx body (fun bodyCont ->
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

                | Case(cond, thenBranch, elseBranch) ->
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
                        | Case(c, t, e) ->
                            cur_cond <- c
                            cur_then <- t
                            cur_else <- e
                        | _ -> flattening <- false
                    let checkBlocks = Array.init cases.Count (fun _ -> jitNewBlock cfg)
                    let thenBlocks = Array.init cases.Count (fun _ -> jitNewBlock cfg)
                    let elseBlock = jitNewBlock cfg
                    let doneBlock = jitNewBlock cfg
                    if cfg.Blocks.[curBlock].Term.IsNone then
                        jitTerm cfg curBlock (CJmp checkBlocks.[0])
                    for i = 0 to cases.Count - 1 do
                        let (_, c, _) = cases.[i]
                        let nextCheck = if i < cases.Count - 1 then checkBlocks.[i + 1] else elseBlock
                        jitFlattenS cfg checkBlocks.[i] (loadAtom ctx c) |> ignore
                        jitEmit cfg checkBlocks.[i] (CRaw (X64.orImm32 Reg.RAX 4))
                        jitEmit cfg checkBlocks.[i] (CRaw (X64.movImm64 Reg.RCX 4UL))
                        jitTerm cfg checkBlocks.[i] (CJcc(Cond.CEqual(Reg.RAX, Reg.RCX), nextCheck, thenBlocks.[i]))
                    let rec enqueueThen i =
                        if i >= cases.Count then
                            push elseBlock cur_else (fun elseCont ->
                                if cfg.Blocks.[elseCont].Term.IsNone then
                                    jitTerm cfg elseCont (CJmp doneBlock)
                                deliver itemCont doneBlock)
                        else
                            let (_, _, t) = cases.[i]
                            push thenBlocks.[i] t (fun cont ->
                                if cfg.Blocks.[cont].Term.IsNone then
                                    jitTerm cfg cont (CJmp doneBlock)
                                enqueueThen (i + 1))
                    enqueueThen 0
                    iterating <- false

                | PushCatchFrame(ctxAddr, handlerLabel, body, afterBody) ->
                    let exnChainOffset = 112
                    let savedRegsSize = allocatableRegs.Length * 8
                    let bodyLocalLabels = collectLabelsInExpr body
                    let bodyWithPop = ensurePopCatchOnNormalExit bodyLocalLabels body
                    let bodyBlock = jitNewBlock cfg
                    let popBlock = jitNewBlock cfg
                    let handlerBlock = jitLabel cfg handlerLabel
                    let afterBlock = jitNewBlock cfg
                    for reg in allocatableRegs do jitEmit cfg curBlock (CRaw (X64.push reg))
                    jitEmit cfg curBlock (CRaw (X64.subImm32 Reg.RSP 24))
                    jitFlattenS cfg curBlock (loadContextField Reg.RDX exnChainOffset) |> ignore
                    jitEmit cfg curBlock (CRaw (movMemReg Reg.RSP Reg.RDX))
                    jitEmit cfg curBlock (CLeaLabel(Reg.RCX, handlerBlock))
                    jitEmit cfg curBlock (CRaw (movMemDisp8Reg Reg.RSP 8y Reg.RCX))
                    jitEmit cfg curBlock (CRaw (movMemDisp8Reg Reg.RSP 16y Reg.RBP))
                    jitFlattenS cfg curBlock (storeContextField exnChainOffset Reg.RSP) |> ignore
                    jitTerm cfg curBlock (CJmp bodyBlock)
                    push bodyBlock bodyWithPop (fun bodyCont ->
                        if cfg.Blocks.[bodyCont].Term.IsNone then
                            jitTerm cfg bodyCont (CJmp popBlock)
                        jitEmit cfg popBlock (CRaw (movRegMem Reg.RDX Reg.RSP))
                        jitFlattenS cfg popBlock (storeContextField exnChainOffset Reg.RDX) |> ignore
                        jitEmit cfg popBlock (CRaw (X64.addImm32 Reg.RSP (24 + savedRegsSize)))
                        jitTerm cfg popBlock (CJmp afterBlock)
                        jitEmit cfg handlerBlock (CRaw (movRegMem Reg.RDX Reg.RSP))
                        jitFlattenS cfg handlerBlock (storeContextField exnChainOffset Reg.RDX) |> ignore
                        jitEmit cfg handlerBlock (CRaw (X64.addImm32 Reg.RSP 24))
                        for reg in List.rev allocatableRegs do jitEmit cfg handlerBlock (CRaw (X64.pop reg))
                        push handlerBlock afterBody (fun handlerCont ->
                            if cfg.Blocks.[handlerCont].Term.IsNone then
                                jitTerm cfg handlerCont (CJmp afterBlock)
                            deliver itemCont afterBlock))
                    iterating <- false

                | PushCatch(handlerLabel, body) ->
                    let exnChainOffset = 112
                    let bodyBlock = jitNewBlock cfg
                    let stubBlock = jitNewBlock cfg
                    for reg in allocatableRegs do jitEmit cfg curBlock (CRaw (X64.push reg))
                    jitEmit cfg curBlock (CRaw (X64.subImm32 Reg.RSP 24))
                    jitFlattenS cfg curBlock (loadContextField Reg.RDX exnChainOffset) |> ignore
                    jitEmit cfg curBlock (CRaw (movMemReg Reg.RSP Reg.RDX))
                    jitEmit cfg curBlock (CLeaLabel(Reg.RCX, stubBlock))
                    jitEmit cfg curBlock (CRaw (movMemDisp8Reg Reg.RSP 8y Reg.RCX))
                    jitEmit cfg curBlock (CRaw (movMemDisp8Reg Reg.RSP 16y Reg.RBP))
                    jitFlattenS cfg curBlock (storeContextField exnChainOffset Reg.RSP) |> ignore
                    jitTerm cfg curBlock (CJmp bodyBlock)
                    push bodyBlock body (fun bodyCont ->
                        jitEmit cfg stubBlock (CRaw (X64.addImm32 Reg.RSP 24))
                        for reg in List.rev allocatableRegs do jitEmit cfg stubBlock (CRaw (X64.pop reg))
                        let handlerBlockIdx = jitLabel cfg handlerLabel
                        jitTerm cfg stubBlock (CJmp handlerBlockIdx)
                        deliver itemCont bodyCont)
                    iterating <- false

                | ThrowWithUnwind(ctxAddr, value) ->
                    twuSiteCounter <- twuSiteCounter + 1
                    let siteId = twuSiteCounter
                    let exnChainOffset = 112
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
                    jitEmit cfg unwindBlock (CRaw (movRegMemDisp8 Reg.R8 Reg.RDX 8y))
                    jitEmit cfg unwindBlock (CRaw (movRegMemDisp8 Reg.RBP Reg.RDX 16y))
                    jitEmit cfg unwindBlock (CRaw (movRegMem Reg.R9 Reg.RDX))
                    jitFlattenS cfg unwindBlock (storeContextField exnChainOffset Reg.R9) |> ignore
                    jitEmit cfg unwindBlock (CRaw (X64.pop Reg.RAX))
                    jitFlattenS cfg unwindBlock (storeContextField 192 Reg.RAX) |> ignore
                    jitEmit cfg unwindBlock (CRaw (X64.movRegReg Reg.RSP Reg.RDX))
                    jitEmit cfg unwindBlock (CRaw (jmpReg Reg.R8))
                    jitTerm cfg unwindBlock CRet
                    let twuAbortAddr = uint64 (int64 throwWithUnwindCountPtr + 40L)
                    jitEmit cfg abortBlock (CRaw (X64.push Reg.RCX))
                    jitEmit cfg abortBlock (CRaw (X64.movImm64 Reg.RCX twuAbortAddr))
                    jitEmit cfg abortBlock (CRaw [| 0xF0uy; 0x48uy; 0xFFuy; 0x01uy |])
                    jitEmit cfg abortBlock (CRaw (X64.pop Reg.RCX))
                    jitEmit cfg abortBlock (CRaw (X64.pop Reg.RAX))
                    jitFlattenS cfg abortBlock (storeContextField 192 Reg.RAX) |> ignore
                    jitFlattenS cfg abortBlock (restoreEntryExnChain ctx) |> ignore
                    jitFlattenS cfg abortBlock (loadContextField Reg.RDI 168) |> ignore
                    jitFlattenS cfg abortBlock (storeContextField 0 Reg.R12) |> ignore
                    jitEmit cfg abortBlock (CRaw (testRegReg Reg.RDI Reg.RDI))
                    let abortEntryBlock = jitNewBlock cfg
                    let abortNoEntryBlock = jitNewBlock cfg
                    jitTerm cfg abortBlock (CJcc(Cond.CZero Reg.RDI, abortNoEntryBlock, abortEntryBlock))
                    jitEmit cfg abortEntryBlock (CRaw (movRegMemDisp8 Reg.R15 Reg.RDI -32y))
                    jitEmit cfg abortEntryBlock (CRaw (movRegMemDisp8 Reg.R14 Reg.RDI -24y))
                    jitEmit cfg abortEntryBlock (CRaw (movRegMemDisp8 Reg.R13 Reg.RDI -16y))
                    jitEmit cfg abortEntryBlock (CRaw (movRegMemDisp8 Reg.R12 Reg.RDI -8y))
                    jitEmit cfg abortEntryBlock (CRaw (X64.movRegReg Reg.RSP Reg.RDI))
                    jitEmit cfg abortEntryBlock (CRaw (X64.pop Reg.RBP))
                    jitTerm cfg abortEntryBlock CRet
                    jitEmit cfg abortNoEntryBlock (CRaw (X64.movRegReg Reg.RSP Reg.RBP))
                    jitEmit cfg abortNoEntryBlock (CRaw (X64.pop Reg.RBP))
                    jitTerm cfg abortNoEntryBlock CRet
                    deliver itemCont (jitNewBlock cfg)
                    iterating <- false

                | LetICGet(vr, obj, propHash, icDataAddr, body) ->
                    icGetCounter <- icGetCounter + 1
                    icPropHashes.[icDataAddr] <- propHash
                    let loc = allocate ctx vr
                    let icDoneBlock = jitCompileICGet ctx builtins cfg curBlock loc obj propHash icDataAddr
                    iterBlock <- icDoneBlock
                    iterExpr <- body

                | Loop(_, _, _, _, _) ->
                    failwith "Loop construct not yet implemented"

                | other ->
                    failwithf "jitCompile: unexpected terminal node: %A" other
    result


let compileProgramToBytesWithLabels (backend: IBackend) (builtins: BuiltinRegistry) (prog: Program) (jsCallConvention: bool) : byte[] * Map<string, int> =
    let swTotal = System.Diagnostics.Stopwatch.StartNew()
    let cfg = { Blocks = ResizeArray<CBlock>(); Labels = System.Collections.Generic.Dictionary<string, int>() }

    // Pre-allocate entry blocks for main + all functions
    let _ = jitLabel cfg "<main>"

    // Deduplicate functions (keep last definition)
    let dedupedFuncs =
        let seen = System.Collections.Generic.Dictionary<string, int>()
        let funcs = prog.Functions |> List.toArray
        for i = 0 to funcs.Length - 1 do
            seen.[funcs.[i].Name] <- i
        let uniqueIndices = seen.Values |> Seq.toArray |> Array.sort
        uniqueIndices |> Array.map (fun i -> funcs.[i]) |> Array.toList

    for func in dedupedFuncs do
        jitLabel cfg func.Name |> ignore

    // Compile each function
    let swFuncs = System.Diagnostics.Stopwatch.StartNew()
    let totalFuncs = dedupedFuncs.Length
    for fi = 0 to totalFuncs - 1 do
        if fi > 0 && fi % 100 = 0 then
            eprintfn "[jit-codegen-funcs] %d/%d (%dms)" fi totalFuncs swFuncs.ElapsedMilliseconds
        let func = dedupedFuncs.[fi]
        currentRootTraceFilter <- System.Environment.GetEnvironmentVariable("JS_GC_ROOT_TRACE_FUNC") |> Option.ofObj
        currentCompileFuncName <- func.Name
        let twuBefore = twuSiteCounter
        let initialStackOffset = -8
        let exnChainSlot = initialStackOffset
        let ctx = {
            FreeRegs = allocatableRegs
            VRegLoc = System.Collections.Generic.Dictionary()
            RootKinds = System.Collections.Generic.Dictionary()
            AllocSafepointRoots = computeAllocSafepointRoots func.Body
            NextAllocSafepoint = 0
            JsCallSafepointRoots = computeJsCallSafepointRoots func.Body
            NextJsCallSafepoint = 0
            StackOffset = initialStackOffset - 8
            ExnChainSlot = Some exnChainSlot
            IsMainEntry = false
            AllocatedCallerSaved = System.Collections.Generic.HashSet()
        }
        // Step 1: allocate params and build loadParams S tree
        let loadParams =
            if not jsCallConvention then
                [0 .. func.Params - 1] |> List.map (fun i ->
                    let offset = 16 + i * 8
                    let loc = allocate ctx i
                    match loc with
                    | InReg reg ->
                        if offset <= 127 then
                            Instr(movRegMemDisp8 reg Reg.RBP (int8 offset))
                        else
                            Instr(movRegMemDisp32 reg Reg.RBP offset)
                    | Stack stackOffset ->
                        seqList [
                            if offset <= 127 then
                                Instr(movRegMemDisp8 Reg.RAX Reg.RBP (int8 offset))
                            else
                                Instr(movRegMemDisp32 Reg.RAX Reg.RBP offset)
                            storeTo ctx (Stack stackOffset)
                        ]
                ) |> seqList
            else
                genJsCallParamLoad ctx func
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
            Instr(X64.push Reg.RBP)
            Instr(X64.movRegReg Reg.RBP Reg.RSP)
            genStackAlloc func.Name frameSize
            genZeroInit ctx initialStackOffset frameSize
            saveEntryExnChain ctx
        ]
        // Step 5: emit prologue + loadParams to entry block, connect to body
        let funcEntryBlock = cfg.Labels.[func.Name]
        let afterPrologue = jitFlattenS cfg funcEntryBlock prologue
        let afterParams = jitLowerS cfg afterPrologue loadParams
        if cfg.Blocks.[afterParams].Term.IsNone then
            jitTerm cfg afterParams (CJmp bodyStartBlock)

    let tFuncs = swFuncs.ElapsedMilliseconds
    if tFuncs > 100L then
        eprintfn "[jit-codegen] %d functions compiled in %dms" totalFuncs tFuncs

    // Compile main
    let mainInitialStackOffset = -40
    let mainExnChainSlot = mainInitialStackOffset
    let mainCtx = {
        FreeRegs = allocatableRegs
        VRegLoc = System.Collections.Generic.Dictionary()
        RootKinds = System.Collections.Generic.Dictionary()
        AllocSafepointRoots = computeAllocSafepointRoots prog.Main
        NextAllocSafepoint = 0
        JsCallSafepointRoots = computeJsCallSafepointRoots prog.Main
        NextJsCallSafepoint = 0
        StackOffset = mainInitialStackOffset - 8
        ExnChainSlot = Some mainExnChainSlot
        IsMainEntry = true
        AllocatedCallerSaved = System.Collections.Generic.HashSet()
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
        Instr(X64.push Reg.RBP)
        Instr(X64.movRegReg Reg.RBP Reg.RSP)
        Instr(X64.push Reg.R12)
        Instr(X64.push Reg.R13)
        Instr(X64.push Reg.R14)
        Instr(X64.push Reg.R15)
        genStackAlloc "<main>" mainFrameSize
        Instr(movRegMemDisp8 Reg.R14 argReg 48y)
        Instr(movRegMemDisp8 Reg.R12 argReg 0y)
        conditionalSetEntryRBP
        genZeroInit mainCtx mainInitialStackOffset mainFrameSize
        saveEntryExnChain mainCtx
    ]
    let mainEntryBlock = cfg.Labels.["<main>"]
    let afterMainPrologue = jitFlattenS cfg mainEntryBlock mainPrologue
    if cfg.Blocks.[afterMainPrologue].Term.IsNone then
        jitTerm cfg afterMainPrologue (CJmp mainBodyStartBlock)

    // Build CFunc and emit
    let labelMap = cfg.Labels |> Seq.map (fun kv -> kv.Key, kv.Value) |> Map.ofSeq
    let cfunc = { Blocks = cfg.Blocks.ToArray(); Entry = mainEntryBlock; LabelMap = labelMap }
    let tBuild = swTotal.ElapsedMilliseconds
    let (code, _, labelOffsets) = Js.Asm.StructuredAsm.emitWithAddrPatches backend cfunc
    let tTotal = swTotal.ElapsedMilliseconds
    if tTotal > 200L then
        eprintfn "[jit-codegen] total=%dms (compile=%dms emit=%dms) blocks=%d codeSize=%d" tTotal tBuild (tTotal-tBuild) cfg.Blocks.Count code.Length
    // Diagnostic: dump addresses for key Vue functions
    for name in ["wa"; "Ta"; "ma"; "va"; "ga"] do
        match Map.tryFind name labelOffsets with
        | Some offset -> eprintfn "[jit-addr] %s → offset=0x%X" name offset
        | None -> ()
    (code, labelOffsets)
