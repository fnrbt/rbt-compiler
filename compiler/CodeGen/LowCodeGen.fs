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

/// Register allocation: VReg -> physical location
type Location =
    | InReg of Reg     // Physical register
    | Stack of int     // Stack offset from RBP

/// Allocation context
type AllocCtx = {
    mutable FreeRegs: Reg list
    VRegLoc: System.Collections.Generic.Dictionary<VReg, Location>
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

/// Context size (must match Context.fs ContextSize)
let contextSize = 328

/// Optional guard range for indirect call targets [start, end).
/// When unset (start >= end), indirect calls are emitted without range checks.
let mutable private indirectCallGuardStart = 0L
let mutable private indirectCallGuardEnd = 0L
let mutable private indirectCallValidatorAddr = 0L
let mutable private guardLabelCounter = 0
let private heapOffsetGuardMax = 0x20000000L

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

/// fn_apply builtin address (for calling getter functions from IC accessor path)
let mutable private fnApplyAddr : int64 = 0L
let setFnApply (addr: int64) = fnApplyAddr <- addr
let getFnApply () = fnApplyAddr

/// to_primitive_string builtin address (for toString lookup in JsAdd slow path)
let mutable private toPrimStrAddr : int64 = 0L
let setToPrimStr (addr: int64) = toPrimStrAddr <- addr

/// to_primitive_number builtin address (for valueOf lookup in JsAdd slow path)
let mutable private toPrimNumAddr : int64 = 0L
let setToPrimNum (addr: int64) = toPrimNumAddr <- addr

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
let private genPrimop (ctx: AllocCtx) (builtins: BuiltinRegistry) (primop: Primop) (args: Atom list) : S =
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
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(X64.movRegReg Reg.RDX Reg.RAX)
            Instr(andImm32 Reg.RDX 1)
            LabelBlock [
                ("smi_chkA", Br(Cond.CZero(Reg.RDX), "float", "smi_chkB"))
                ("smi_chkB", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImm32 Reg.RDX 1)
                    Br(Cond.CZero(Reg.RDX), "float", "smi")
                ])
                ("smi", seqList [
                    // 32-bit CMP so signed conditions use bit 31 as sign
                    Instr(X64.cmpRegReg32 Reg.RAX Reg.RCX)
                    Instr(smiCC Reg.RAX)
                    Instr(movzxRegByte Reg.RAX Reg.RAX)
                    Instr(X64.addImm32 Reg.RAX 4)
                    Goto "done"
                ])
                // String check: if A is heap string, check if B is too
                ("float", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImm32 Reg.RDX 1)
                    Br(Cond.CZero(Reg.RDX), "chk_a_str", "float_a_smi")
                ])
                ("chk_a_str", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(X64.addRegReg Reg.RDX Reg.R14)
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    Instr(X64.subImm32 Reg.RDX 1)
                ])
                ("chk_a_str2", Br(Cond.CNotZero(Reg.RDX), "float_a_heap", "chk_b_str"))
                ("chk_b_str", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImm32 Reg.RDX 1)
                ])
                ("chk_b_heap", Br(Cond.CNotZero(Reg.RDX), "float_a_heap", "chk_b_str_tag"))
                ("chk_b_str_tag", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(X64.addRegReg Reg.RDX Reg.R14)
                    Instr(movzxRegMemByte Reg.RDX Reg.RDX)
                    Instr(X64.subImm32 Reg.RDX 1)
                ])
                ("chk_b_str2", Br(Cond.CNotZero(Reg.RDX), "float_a_heap", "str_cmp"))
                // Both strings: lexicographic comparison
                // Save allocatable registers used as scratch (R8-R11)
                ("str_cmp", seqList [
                    Instr(X64.push Reg.R8)
                    Instr(X64.push Reg.R9)
                    Instr(X64.push Reg.R10)
                    Instr(X64.push Reg.R11)
                    Instr(X64.addRegReg Reg.RAX Reg.R14)
                    Instr(X64.addRegReg Reg.RCX Reg.R14)
                    Instr(movRegMem Reg.R8 Reg.RAX)
                    Instr(X64.shrImm Reg.R8 16)
                    Instr(andImm32 Reg.R8 0xFFFF)
                    Instr(movRegMem Reg.R9 Reg.RCX)
                    Instr(X64.shrImm Reg.R9 16)
                    Instr(andImm32 Reg.R9 0xFFFF)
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
                    Goto "done"
                ])
                // Numeric float paths
                ("float_a_smi", seqList [
                    Instr(X64.movsxd Reg.RAX)
                    Instr(X64.sarImm Reg.RAX 3)
                    Instr(cvtsi2sdXmmReg Xmm.Xmm0 Reg.RAX)
                    Goto "float_cvtB"
                ])
                ("float_a_heap", seqList [
                    Instr(X64.addRegReg Reg.RAX Reg.R14)
                    Instr(movsdXmmMemDisp8 Xmm.Xmm0 Reg.RAX 4y)
                    Goto "float_cvtB"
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
                    Goto "float_op"
                ])
                ("float_b_heap", seqList [
                    Instr(X64.addRegReg Reg.RCX Reg.R14)
                    Instr(movsdXmmMemDisp8 Xmm.Xmm1 Reg.RCX 4y)
                    Goto "float_op"
                ])
                ("float_op", seqList [
                    Instr(ucomisd Xmm.Xmm0 Xmm.Xmm1)
                    Instr(floatCC Reg.RAX)
                    Instr(movzxRegByte Reg.RAX Reg.RAX)
                    Instr(X64.addImm32 Reg.RAX 4)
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
            // Push RAX as alignment padding + 7 allocatable regs = 8 pushes (64 bytes, preserves 16-byte alignment)
            let saves = Instr(X64.push Reg.RAX) :: (allocatableRegs |> List.map (fun r -> Instr(X64.push r)))
            let restores = (allocatableRegs |> List.rev |> List.map (fun r -> Instr(X64.pop r))) @ [Instr(X64.pop Reg.RAX)]
            seqList [
                loadContextField Reg.RCX 8  // AllocEnd at ctx offset 8
                LabelBlock [
                    ("gc_c", Br(Cond.CLess(allocPtrReg, Reg.RCX), "gc_ok", "gc_trig"))
                    ("gc_trig", seqList [
                        storeContextField 0 allocPtrReg  // Write R12 to ctx.AllocPtr so GC sees real frontier
                        yield! saves
                        loadContextField Reg.RDI 168  // EntryRBP from context
                        Instr(X64.movRegReg Reg.RSI Reg.RSP)
                        CallAddr gcTrampolineAddr
                        yield! restores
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
            // Keep context memory in sync so post-builtin-call reload sees correct value
            storeContextField 0 allocPtrReg
        ]

    // Heap base address (R14 register)
    | LowBuiltin("HeapBase"), [] ->
        // Return R14 (heap base register) in RAX
        Instr(X64.movRegReg Reg.RAX heapBaseReg)

    // Context pointer read — context is at [R14 - contextSize]
    | LowBuiltin("CtxPtr"), [] ->
        // Return (R14 - contextSize) in RAX
        seqList [
            Instr(X64.movRegReg Reg.RAX heapBaseReg)
            Instr(X64.subImm32 Reg.RAX contextSize)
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
                    Instr(X64.addRegReg Reg.RAX Reg.RCX)
                    Instr(X64.subImm32 Reg.RAX 1)
                    Instr(X64.truncate32 Reg.RAX)
                    Goto "done"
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
                    Instr(subRegReg Reg.RAX Reg.RCX)
                    Instr(X64.addImm32 Reg.RAX 1)
                    Instr(X64.truncate32 Reg.RAX)
                    Goto "done"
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
                    Instr(X64.movsxd Reg.RAX)
                    Instr(X64.sarImm Reg.RAX 3)
                    Instr(X64.movsxd Reg.RCX)
                    Instr(X64.sarImm Reg.RCX 3)
                    Instr(X64.imulRegReg Reg.RAX Reg.RCX)
                    Instr(X64.shlImm Reg.RAX 3)
                    Instr(X64.orImm32 Reg.RAX 1)
                    Instr(X64.truncate32 Reg.RAX)
                    Goto "done"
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
                ("bit_eq_tag", Br(Cond.CNotZero(Reg.RDX), "true", "bit_eq_heap"))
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
                ("a_tag", Br(Cond.CNotZero(Reg.RDX), "float", "a_is_heap"))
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
                ("a_is_num", Br(Cond.CZero(Reg.RDX), "float", "false"))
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
                    Instr(movRegMem Reg.RDX Reg.RAX)       // header a (64-bit load)
                    Instr(X64.shrImm Reg.RDX 16)
                    Instr(andImm32 Reg.RDX 0xFFFF)         // length a
                    Instr(movRegMem Reg.R8 Reg.RCX)        // header b
                    Instr(X64.shrImm Reg.R8 16)
                    Instr(andImm32 Reg.R8 0xFFFF)          // length b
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
                // 1. Bit-equal → false (same value)
                ("entry", Br(Cond.CEqual(Reg.RAX, Reg.RCX), "false", "not_bit_eq"))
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
                ("a_tag", Br(Cond.CNotZero(Reg.RDX), "float", "a_is_heap"))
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
                ("a_is_num", Br(Cond.CZero(Reg.RDX), "float", "true"))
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
                    Instr(movRegMem Reg.RDX Reg.RAX)
                    Instr(X64.shrImm Reg.RDX 16)
                    Instr(andImm32 Reg.RDX 0xFFFF)
                    Instr(movRegMem Reg.R8 Reg.RCX)
                    Instr(X64.shrImm Reg.R8 16)
                    Instr(andImm32 Reg.R8 0xFFFF)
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
                ("eq_chk", Br(Cond.CEqual(Reg.RAX, Reg.RCX), "eq_true", "eq_smi_chk"))
                // Both Smi (tag & 7 == 1): different values means not equal
                ("eq_smi_chk", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(orRegReg Reg.RDX Reg.RCX)
                    Instr(andImm32 Reg.RDX 1)
                ])
                ("eq_smi_chk2", Br(Cond.CNotZero(Reg.RDX), "eq_slow", "eq_nul_a"))
                // Check if a is null/undefined: (a & ~1) - 2 == 0
                ("eq_nul_a", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImm32 Reg.RDX -2)
                    Instr(X64.subImm32 Reg.RDX 2)
                ])
                ("eq_nul_a2", Br(Cond.CNotZero(Reg.RDX), "eq_slow", "eq_nul_b"))
                // Check if b is null/undefined
                ("eq_nul_b", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImm32 Reg.RDX -2)
                    Instr(X64.subImm32 Reg.RDX 2)
                ])
                ("eq_nul_b2", Br(Cond.CNotZero(Reg.RDX), "eq_false", "eq_true"))
                // Slow path: handles boolean coercion, string-to-number, etc.
                ("eq_slow", seqList [
                    storeContextField 0 allocPtrReg
                    yield! allocatableRegs |> List.map (fun reg -> Instr(X64.push reg))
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
                ("ne_chk", Br(Cond.CEqual(Reg.RAX, Reg.RCX), "ne_false", "ne_smi_chk"))
                // Both Smi: different values means not equal
                ("ne_smi_chk", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(orRegReg Reg.RDX Reg.RCX)
                    Instr(andImm32 Reg.RDX 1)
                ])
                ("ne_smi_chk2", Br(Cond.CNotZero(Reg.RDX), "ne_slow", "ne_nul_a"))
                ("ne_nul_a", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImm32 Reg.RDX -2)
                    Instr(X64.subImm32 Reg.RDX 2)
                ])
                ("ne_nul_a2", Br(Cond.CNotZero(Reg.RDX), "ne_slow", "ne_nul_b"))
                ("ne_nul_b", seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImm32 Reg.RDX -2)
                    Instr(X64.subImm32 Reg.RDX 2)
                ])
                ("ne_nul_b2", Br(Cond.CNotZero(Reg.RDX), "ne_true", "ne_false"))
                ("ne_slow", seqList [
                    storeContextField 0 allocPtrReg
                    yield! allocatableRegs |> List.map (fun reg -> Instr(X64.push reg))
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
        seqList [
            loadAtomTo ctx a Reg.RCX
            Instr(X64.movRegReg Reg.RDX Reg.RCX)
            Instr(andImm32 Reg.RDX 1)
            LabelBlock [
                ("smi_chk", Br(Cond.CZero(Reg.RDX), "float", "smi"))
                ("smi", seqList [
                    Instr(X64.movImm64 Reg.RAX 2UL)
                    Instr(subRegReg Reg.RAX Reg.RCX)
                    Instr(X64.truncate32 Reg.RAX)
                    Goto "done"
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

    // Load exception value from context (handler reads this after throw)
    | LowBuiltin("load_exn_value"), _ ->
        loadContextField Reg.RAX 192  // Context.ExceptionValue

    // Load globalThis from context — 32-bit load, zero-extends to 64-bit
    // Must load at runtime (not bake as immediate) since GC can move globalThis
    | LowBuiltin("load_global_this"), _ ->
        let disp = 136 - contextSize  // ContextOffsets.GlobalThis=136
        Instr(mov32RegMemDisp32 Reg.RAX heapBaseReg disp)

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
        let totalPushes = allocatedCallerSaved.Length + List.length args
        let alignPad = if totalPushes % 2 = 1 then 8 else 0
        seqList [
            // Sync R12 (AllocPtr) to context before call so builtins that read
            // AllocPtr from context memory see the current value.
            storeContextField 0 allocPtrReg
            // Save caller-saved registers
            yield! allocatedCallerSaved |> List.map (fun reg -> Instr(X64.push reg))
            // Align stack to 16 bytes before call
            if alignPad > 0 then Instr(X64.subImm32 Reg.RSP alignPad) else Nil
            // Push arguments
            yield! pushArgs
            // Load function address and call
            Instr(X64.movImm64 Reg.RAX (uint64 addr))
            Instr(X64.callReg Reg.RAX)
            // Clean up stack (caller cleanup)
            if argBytes + alignPad > 0 then
                Instr(X64.addImm32 Reg.RSP (argBytes + alignPad))
            // Restore caller-saved registers (reverse order)
            yield! allocatedCallerSaved |> List.rev |> List.map (fun reg -> Instr(X64.pop reg))
            // Reload R12 from context after call. Builtins that allocate via context
            // memory (obj_set_prop) bump context.AllocPtr; AllocPtrSet now also writes
            // to context. Either way context has the authoritative post-call value.
            loadContextField allocPtrReg 0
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
            acc.Add(loadAtom ctx atom)
            acc.Add(storeTo ctx loc)
            current <- body
        | LetPrim(vr, primop, args, body) ->
            let loc = allocate ctx vr
            acc.Add(genPrimop ctx builtins primop args)
            acc.Add(storeTo ctx loc)
            current <- body
        | LetLoad(vr, width, ptr, body) ->
            let loc = allocate ctx vr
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
            acc.Add(loadAtomTo ctx ptr Reg.RAX)
            acc.Add(loadAtomTo ctx offset Reg.RCX)
            acc.Add(Instr(X64.addRegReg Reg.RAX Reg.RCX))
            acc.Add(storeTo ctx loc)
            current <- body
        | LetHeapLoad(vr, width, ptr, offset, body) ->
            let loc = allocate ctx vr
            // Guard invalid heap pointers to avoid hard crashes from unresolved boxed vars.
            let lblChk = freshGuardLabel "heap_ld_chk"
            let lblBad = freshGuardLabel "heap_ld_bad"
            let lblOk = freshGuardLabel "heap_ld_ok"
            let lblDone = freshGuardLabel "heap_ld_done"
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
            // GC pre-check: if R12 >= AllocEnd, collect before allocating
            if gcTrampolineAddr <> 0L then
                gcCheckCount <- gcCheckCount + 1
                // Push RAX as alignment padding + 7 allocatable regs = 8 pushes (64 bytes, preserves 16-byte alignment)
                let saves = Instr(X64.push Reg.RAX) :: (allocatableRegs |> List.map (fun r -> Instr(X64.push r)))
                let restores = (allocatableRegs |> List.rev |> List.map (fun r -> Instr(X64.pop r))) @ [Instr(X64.pop Reg.RAX)]
                acc.Add(loadContextField Reg.RCX 8)  // AllocEnd at ctx offset 8
                acc.Add(LabelBlock [
                    ("gc_c", Br(Cond.CLess(allocPtrReg, Reg.RCX), "gc_ok", "gc_trig"))
                    ("gc_trig", seqList [
                        storeContextField 0 allocPtrReg  // Write R12 to ctx.AllocPtr so GC sees real frontier
                        yield! saves
                        loadContextField Reg.RDI 168  // EntryRBP from context
                        Instr(X64.movRegReg Reg.RSI Reg.RSP)
                        CallAddr gcTrampolineAddr
                        yield! restores
                        loadContextField allocPtrReg 0  // Reload R12 after GC
                        Goto "gc_ok"
                    ])
                    ("gc_ok", Nil)
                ])
            ctx.VRegLoc.[vr] <- InReg allocPtrReg
            current <- body
        | SetAllocPtr(value, body) ->
            acc.Add(loadAtomTo ctx value allocPtrReg)
            current <- body
        | LetFuncAddr(vr, funcName, body) ->
            let loc = allocate ctx vr
            acc.Add(Js.Asm.StructuredAsm.LeaLabel(Reg.RAX, funcName))
            acc.Add(storeTo ctx loc)
            current <- body
        | LetJsArgCount(vr, body) ->
            let loc = allocate ctx vr
            acc.Add(Instr(movRegMemDisp8 Reg.RAX Reg.RBP 24y))
            acc.Add(storeTo ctx loc)
            current <- body
        | LetJsArgsBase(vr, body) ->
            let loc = allocate ctx vr
            // lea RAX, [RBP+32]
            acc.Add(Instr(X64.movRegReg Reg.RAX Reg.RBP))
            acc.Add(Instr(X64.addImm32 Reg.RAX 32))
            acc.Add(storeTo ctx loc)
            current <- body
        | LetJsPropGet(vr, _, _, body) ->
            let loc = allocate ctx vr
            acc.Add(Instr(X64.movImm64 Reg.RAX 0UL))
            acc.Add(storeTo ctx loc)
            current <- body
        | LetJsPropGetDyn(vr, _, _, body) ->
            let loc = allocate ctx vr
            acc.Add(Instr(X64.movImm64 Reg.RAX 0UL))
            acc.Add(storeTo ctx loc)
            current <- body
        | LowIR.JsPropSet(_, _, _, body) ->
            current <- body
        | LowIR.JsPropSetDyn(_, _, _, body) ->
            current <- body
        | LetJsArrayGet(vr, _, _, body) ->
            let loc = allocate ctx vr
            acc.Add(Instr(X64.movImm64 Reg.RAX 0UL))
            acc.Add(storeTo ctx loc)
            current <- body
        | LowIR.JsArraySet(_, _, _, body) ->
            current <- body
        | LetJsNewArray(vr, _, body) ->
            let loc = allocate ctx vr
            acc.Add(Instr(X64.movImm64 Reg.RAX 0UL))
            acc.Add(storeTo ctx loc)
            current <- body
        | LetJsNewObject(vr, _, body) ->
            let loc = allocate ctx vr
            acc.Add(Instr(X64.movImm64 Reg.RAX 0UL))
            acc.Add(storeTo ctx loc)
            current <- body
        | Call(vr, funcName, args, body) ->
            let loc = allocate ctx vr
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
            acc.Add(storeTo ctx loc)
            current <- body
        | CallIndirect(vr, addr, args, body) ->
            let loc = allocate ctx vr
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
                        Instr(X64.movImm64 Reg.RAX 3UL)  // undefined
                        Goto contLbl
                    ])
                    (okLbl, seqList [
                        if indirectCallValidatorAddr <> 0L then
                            seqList [
                                Instr(X64.movRegReg Reg.RDI Reg.RAX)
                                Instr(X64.movImm64 Reg.RDX (uint64 indirectCallValidatorAddr))
                                Instr(X64.callReg Reg.RDX)
                                Br(Cond.CNotZero(Reg.RAX), okCallLbl, badLbl)
                            ]
                        else
                            Goto okCallLbl
                    ])
                    (okCallLbl, seqList [
                        // Validator call clobbers caller-saved regs; reload target before call.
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
                if indirectCallValidatorAddr <> 0L then
                    acc.Add(Instr(X64.movRegReg Reg.RDI Reg.RAX))
                    acc.Add(Instr(X64.movImm64 Reg.RDX (uint64 indirectCallValidatorAddr)))
                    acc.Add(Instr(X64.callReg Reg.RDX))
                    acc.Add(Br(Cond.CNotZero(Reg.RAX), okLbl, badLbl))
                else
                    acc.Add(Br(Cond.CNotZero(Reg.RAX), okLbl, badLbl))
                acc.Add(LabelBlock [
                    (badLbl, seqList [
                        Instr(X64.movImm64 Reg.RAX 3UL)  // undefined
                        Goto contLbl
                    ])
                    (okLbl, seqList [
                        // Validator call clobbers caller-saved regs; reload target before call.
                        loadAtomTo ctx addr Reg.RAX
                        Instr(callReg Reg.RAX)
                        Goto contLbl
                    ])
                    (contLbl, Nil)
                ])
            let cleanup = args.Length * 8 + alignPad
            if cleanup > 0 then acc.Add(Instr(X64.addImm32 Reg.RSP cleanup))
            for reg in List.rev allocatedCallerSaved do acc.Add(Instr(X64.pop reg))
            acc.Add(storeTo ctx loc)
            current <- body
        | CallDirect(vr, addr, args, body) ->
            let loc = allocate ctx vr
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
            acc.Add(storeTo ctx loc)
            current <- body
        | JsCallIndirect(vr, addr, thisArg, args, body) ->
            let loc = allocate ctx vr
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
                        Instr(X64.movImm64 Reg.RAX 3UL)  // undefined
                        Goto contLbl
                    ])
                    (okLbl, seqList [
                        if indirectCallValidatorAddr <> 0L then
                            seqList [
                                Instr(X64.movRegReg Reg.RDI Reg.RCX)
                                Instr(X64.movImm64 Reg.RDX (uint64 indirectCallValidatorAddr))
                                Instr(X64.callReg Reg.RDX)
                                Br(Cond.CNotZero(Reg.RAX), okCallLbl, badLbl)
                            ]
                        else
                            Goto okCallLbl
                    ])
                    (okCallLbl, seqList [
                        // Validator call clobbers caller-saved regs; reload target before call.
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
                if indirectCallValidatorAddr <> 0L then
                    acc.Add(Instr(X64.movRegReg Reg.RDI Reg.RCX))
                    acc.Add(Instr(X64.movImm64 Reg.RDX (uint64 indirectCallValidatorAddr)))
                    acc.Add(Instr(X64.callReg Reg.RDX))
                    acc.Add(Br(Cond.CNotZero(Reg.RAX), okLbl, badLbl))
                else
                    acc.Add(Br(Cond.CNotZero(Reg.RCX), okLbl, badLbl))
                acc.Add(LabelBlock [
                    (badLbl, seqList [
                        Instr(X64.movImm64 Reg.RAX 3UL)  // undefined
                        Goto contLbl
                    ])
                    (okLbl, seqList [
                        // Validator call clobbers caller-saved regs; reload target before call.
                        loadAtomTo ctx addr Reg.RCX
                        Instr(callReg Reg.RCX)
                        Goto contLbl
                    ])
                    (contLbl, Nil)
                ])
            let stackUsed = (argCount + 2) * 8 + alignPad
            if stackUsed > 0 then acc.Add(Instr(X64.addImm32 Reg.RSP stackUsed))
            for reg in List.rev allocatedCallerSaved do acc.Add(Instr(X64.pop reg))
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
                // Write R12 (allocPtr) back to context AllocPtr field [R14 - 192]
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
            let exnChainOffset = 112  // RuntimeContext.ExceptionHandlerChain offset
            acc.Add(LabelBlock [
                ("throw_start", seqList [
                    loadAtom ctx value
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
                    // Preserve exception payload and jump directly to the main-entry epilogue.
                    Instr(X64.pop Reg.RAX)
                    storeContextField 192 Reg.RAX
                    restoreEntryExnChain ctx
                    loadContextField Reg.RDI 168  // EntryRBP from context
                    storeContextField 0 Reg.R12   // sync alloc ptr before escaping
                    Instr(movRegMemDisp8 Reg.R15 Reg.RDI -32y)
                    Instr(movRegMemDisp8 Reg.R14 Reg.RDI -24y)
                    Instr(movRegMemDisp8 Reg.R13 Reg.RDI -16y)
                    Instr(movRegMemDisp8 Reg.R12 Reg.RDI -8y)
                    Instr(X64.movRegReg Reg.RSP Reg.RDI)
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
                    ("ic_guard", Br(Cond.CNotZero(Reg.RDX), "ic_undef", "ic_range"))
                    ("ic_range", seqList [
                        Instr(X64.movImm64 Reg.RCX (uint64 heapOffsetGuardMax))
                        Br(Cond.CBelow(Reg.RAX, Reg.RCX), "ic_fast", "ic_undef")
                    ])
                    ("ic_undef", seqList [
                        // RDX = tag (obj & 7), RAX = original value
                        // Check null/undefined: (tag & ~1) == 2 → tag is 2 (null) or 3 (undefined)
                        Instr(X64.movRegReg Reg.RCX Reg.RDX)
                        Instr(andImm32 Reg.RCX -2)
                        Instr(X64.subImm32 Reg.RCX 2)
                    ])
                    ("ic_null_chk", Br(Cond.CZero Reg.RCX, "ic_throw_te", "ic_ret_undef"))
                    ("ic_throw_te", seqList (
                        // null or undefined → call trampoline which creates TypeError and throws
                        // The trampoline NEVER RETURNS (it unwinds to catch handler or aborts)
                        [Instr(X64.push Reg.RAX)  // push original value as arg
                         if typeErrorThrowAddr <> 0L then CallAddr typeErrorThrowAddr
                         else Instr(X64.movImm32 Reg.RAX 3u)
                         // Unreachable if trampoline threw: fallback returns undefined
                         Instr(X64.addImm32 Reg.RSP 8)
                         Instr(X64.movRegReg Reg.RCX Reg.RAX)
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
                            // Sync R12 (alloc ptr) to context before slow path call —
                            // the slow path may allocate (e.g. prototype auto-creation)
                            storeContextField 0 allocPtrReg
                            Instr(X64.movImm64 Reg.RAX (uint64 icDataAddr))
                            Instr(X64.push Reg.RAX)
                            Instr(X64.movImm64 Reg.RAX (uint64 propHash))
                            Instr(X64.push Reg.RAX)
                            Instr(X64.push Reg.RCX)
                            if icSlowPathAddr <> 0L then CallAddr icSlowPathAddr
                            else Instr(X64.movImm64 Reg.RAX 0UL)
                            Instr(X64.addImm32 Reg.RSP 24)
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
                    ("pic_guard", Br(Cond.CNotZero(Reg.RDX), "pic_undef", "pic_range"))
                    ("pic_range", seqList [
                        Instr(X64.movImm64 Reg.RCX (uint64 heapOffsetGuardMax))
                        Br(Cond.CBelow(Reg.RAX, Reg.RCX), "pic_fast", "pic_undef")
                    ])
                    ("pic_undef", seqList [
                        // RDX = tag (obj & 7), RAX = original value
                        // Check null/undefined: (tag & ~1) == 2 → tag is 2 (null) or 3 (undefined)
                        Instr(X64.movRegReg Reg.RCX Reg.RDX)
                        Instr(andImm32 Reg.RCX -2)
                        Instr(X64.subImm32 Reg.RCX 2)
                    ])
                    ("pic_null_chk", Br(Cond.CZero Reg.RCX, "pic_throw_te", "pic_ret_undef"))
                    ("pic_throw_te", seqList (
                        // null or undefined → call trampoline which creates TypeError and throws
                        // The trampoline NEVER RETURNS (it unwinds to catch handler or aborts)
                        [Instr(X64.push Reg.RAX)  // push original value as arg
                         if typeErrorThrowAddr <> 0L then CallAddr typeErrorThrowAddr
                         else Instr(X64.movImm32 Reg.RAX 3u)
                         // Unreachable if trampoline threw: fallback returns undefined
                         Instr(X64.addImm32 Reg.RSP 8)
                         Instr(X64.movRegReg Reg.RCX Reg.RAX)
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
                          // Sync R12 (alloc ptr) to context before slow path call
                          storeContextField 0 allocPtrReg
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
let genStackAlloc (frameSize: int) : S =
    if frameSize <= 0 then Nil
    elif frameSize <= 4096 then
        Instr(X64.subImm32 Reg.RSP frameSize)
    else
        // For large frames, allocate in 4KB page increments and touch each page
        // so the OS has a chance to extend the stack mapping.
        let pages = frameSize / 4096
        let remainder = frameSize % 4096
        seqList [
            for _ in 1 .. pages do
                Instr(X64.subImm32 Reg.RSP 4096)
                // test [rsp], rsp — touch the new page (read access triggers guard)
                Instr([| 0x48uy; 0x85uy; 0x24uy; 0x24uy |])
            if remainder > 0 then
                Instr(X64.subImm32 Reg.RSP remainder)
                Instr([| 0x48uy; 0x85uy; 0x24uy; 0x24uy |])
        ]

/// Generate zero-init instructions for all stack slots.
/// Zeroes from initialStackOffset down to (ctx.StackOffset + 8).
let genZeroInit (ctx: AllocCtx) (initialStackOffset: int) : S =
    let firstSlot = initialStackOffset
    let lastSlot = ctx.StackOffset + 8
    if lastSlot >= firstSlot then Nil
    else
        let slotCount = (firstSlot - lastSlot) / 8 + 1
        if slotCount > 128 then
            // Use rep stosq for large frames: zero RCX qwords starting at RDI
            seqList [
                Instr(X64.xorRegReg Reg.RAX Reg.RAX)         // rax = 0 (value to store)
                // lea rdi, [rbp + lastSlot]
                Instr([| 0x48uy; 0x8Duy; 0xBDuy;
                         byte (lastSlot &&& 0xFF); byte ((lastSlot >>> 8) &&& 0xFF);
                         byte ((lastSlot >>> 16) &&& 0xFF); byte ((lastSlot >>> 24) &&& 0xFF) |])
                // mov ecx, slotCount
                Instr([| 0xB9uy;
                         byte (slotCount &&& 0xFF); byte ((slotCount >>> 8) &&& 0xFF);
                         byte ((slotCount >>> 16) &&& 0xFF); byte ((slotCount >>> 24) &&& 0xFF) |])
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
    let initialStackOffset = -40  // 4 callee-saved pushes: R12[-8], R13[-16], R14[-24], R15[-32]
    let exnChainSlot = initialStackOffset
    let ctx = {
        FreeRegs = allocatableRegs
        VRegLoc = System.Collections.Generic.Dictionary()
        StackOffset = initialStackOffset - 8
        ExnChainSlot = Some exnChainSlot
        IsMainEntry = true
        AllocatedCallerSaved = System.Collections.Generic.HashSet()

    }

    let body = compile ctx builtins expr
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
        genStackAlloc frameSize
        Instr(movRegMemDisp8 Reg.R14 argReg 48y)
        Instr(movRegMemDisp8 Reg.R12 argReg 0y)
        // Store entry RBP in context for GC stack scanning
        conditionalSetEntryRBP
        genZeroInit ctx initialStackOffset
        saveEntryExnChain ctx
        body
    ]

    Js.Asm.StructuredAsm.compile backend "main" full

/// Compile to executable bytes with patches for direct calls
/// Generated function signature: nativeint (contextPtr) -> int64
let compileToBytesWithPatches (backend: IBackend) (builtins: BuiltinRegistry) (expr: Expr) : byte[] * AddrPatch list =
    let initialStackOffset = -40  // 4 callee-saved pushes: R12[-8], R13[-16], R14[-24], R15[-32]
    let exnChainSlot = initialStackOffset
    let ctx = {
        FreeRegs = allocatableRegs
        VRegLoc = System.Collections.Generic.Dictionary()
        StackOffset = initialStackOffset - 8
        ExnChainSlot = Some exnChainSlot
        IsMainEntry = true
        AllocatedCallerSaved = System.Collections.Generic.HashSet()

    }

    let body = compile ctx builtins expr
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
        genStackAlloc frameSize
        Instr(movRegMemDisp8 Reg.R14 argReg 48y)
        Instr(movRegMemDisp8 Reg.R12 argReg 0y)
        conditionalSetEntryRBP
        genZeroInit ctx initialStackOffset
        saveEntryExnChain ctx
        body
    ]

    Js.Asm.StructuredAsm.compileWithPatches backend "main" full

/// Compile a standalone function with internal calling convention
/// Used for builtins - no main wrapper, just the function itself
/// Args passed on stack at [rbp+16], [rbp+24], ...
let compileFunctionToBytes (backend: IBackend) (builtins: BuiltinRegistry) (func: FunDef) : byte[] =
    let initialStackOffset = -8
    let exnChainSlot = initialStackOffset
    let ctx = {
        FreeRegs = allocatableRegs
        VRegLoc = System.Collections.Generic.Dictionary()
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

    // Compute exact frame size after compilation
    let frameSize = computeFrameSize ctx initialStackOffset
    let prologue = seqList [
        Instr(X64.push Reg.RBP)
        Instr(X64.movRegReg Reg.RBP Reg.RSP)
        genStackAlloc frameSize
        genZeroInit ctx initialStackOffset
        saveEntryExnChain ctx
    ]

    let full = seqList [prologue; loadParams; body]
    Js.Asm.StructuredAsm.compile backend func.Name full

/// Generate JsCall convention param loading for a function
let private genJsCallParamLoad (ctx: AllocCtx) (func: FunDef) : S =
    let paramLocs = [0 .. func.Params - 1] |> List.map (fun i -> allocate ctx i)
    // When ThisParam: param 0 from [RBP+16], params 1+ from [RBP+32+(i-1)*8]
    let thisOff = if func.ThisParam then 1 else 0
    let userParamCount = func.Params - thisOff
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
    let loadUserParam i =  // i is 0-based user param index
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
    let setUserUndefined i =
        let paramIdx = i + thisOff
        match paramLocs.[paramIdx] with
        | InReg reg -> Instr(X64.movImm64 reg 3UL)
        | Stack stackOff ->
            seqList [
                Instr(X64.movImm64 Reg.RAX 3UL)
                storeTo ctx (Stack stackOff)
            ]
    if userParamCount = 0 then loadThisParam
    else
        let pl s = func.Name + "_p" + s
        let slowBlocks =
            let initBlock =
                (pl "slow", seqList [
                    yield! [0 .. userParamCount - 1] |> List.map setUserUndefined
                    Instr(movRegMemDisp8 Reg.RAX Reg.RBP 24y)
                    Instr(X64.movImm64 Reg.RCX 1UL)
                    Br(Cond.CLess(Reg.RAX, Reg.RCX), pl "done", pl "s1")
                ])
            let loadBlocks =
                [0 .. userParamCount - 1] |> List.map (fun i ->
                    if i < userParamCount - 1 then
                        (pl (sprintf "s%d" (i + 1)), seqList [
                            loadUserParam i
                            Instr(movRegMemDisp8 Reg.RAX Reg.RBP 24y)
                            Instr(X64.movImm64 Reg.RCX (uint64 (i + 2)))
                            Br(Cond.CLess(Reg.RAX, Reg.RCX), pl "done", pl (sprintf "s%d" (i + 2)))
                        ])
                    else
                        (pl (sprintf "s%d" (i + 1)), seqList [
                            loadUserParam i
                            Goto (pl "done")
                        ])
                )
            initBlock :: loadBlocks
        seqList [
            loadThisParam
            LabelBlock ([
                (pl "chk", seqList [
                    Instr(movRegMemDisp8 Reg.RAX Reg.RBP 24y)
                    Instr(X64.movImm64 Reg.RCX (uint64 userParamCount))
                    Br(Cond.CLess(Reg.RAX, Reg.RCX), pl "slow", pl "fast")
                ])
                (pl "fast", seqList [
                    yield! [0 .. userParamCount - 1] |> List.map loadUserParam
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
                genStackAlloc frameSize
                genZeroInit ctx initialStackOffset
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
        StackOffset = mainInitialStackOffset2 - 8
        ExnChainSlot = Some mainExnChainSlot2
        IsMainEntry = true
        AllocatedCallerSaved = System.Collections.Generic.HashSet()

    }
    let argReg = entryContextReg
    let mainBody = compile mainCtx builtins prog.Main
    let mainFrameSize2 = computeFrameSize mainCtx mainInitialStackOffset2
    let mainPrologue = seqList [
        Instr(X64.push Reg.RBP)
        Instr(X64.movRegReg Reg.RBP Reg.RSP)
        Instr(X64.push Reg.R12)
        Instr(X64.push Reg.R13)   // .NET expects this preserved across calls
        Instr(X64.push Reg.R14)
        Instr(X64.push Reg.R15)   // .NET expects this preserved across calls
        genStackAlloc mainFrameSize2
        Instr(movRegMemDisp8 Reg.R14 argReg 48y)
        Instr(movRegMemDisp8 Reg.R12 argReg 0y)
        conditionalSetEntryRBP
        genZeroInit mainCtx mainInitialStackOffset2
        saveEntryExnChain mainCtx
    ]

    // Deduplicate function blocks (keep last definition)
    let deduped =
        let seen = System.Collections.Generic.Dictionary<string, int>()
        let blocks = funcBlocks |> List.toArray
        for i = 0 to blocks.Length - 1 do
            let (name, _) = blocks.[i]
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
        ("main", seqList [mainPrologue; mainBody]) :: deduped
    )

    let result = Js.Asm.StructuredAsm.compile backend "main" full
    result

/// Compile a program to machine code bytes, also returning label→byte-offset map
let compileProgramToBytesWithLabels (backend: IBackend) (builtins: BuiltinRegistry) (prog: Program) (jsCallConvention: bool) : byte[] * Map<string, int> =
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

    let funcBlocks =
        prog.Functions |> List.map (fun func ->
            let initialStackOffset = -8
            let exnChainSlot = initialStackOffset
            let ctx = {
                FreeRegs = allocatableRegs
                VRegLoc = System.Collections.Generic.Dictionary()
                StackOffset = initialStackOffset - 8
                ExnChainSlot = Some exnChainSlot
                IsMainEntry = false
                AllocatedCallerSaved = System.Collections.Generic.HashSet()
        
            }
            // Load parameters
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
            let body =
                try compile ctx builtins func.Body
                with ex -> failwithf "Error compiling function '%s' with %d params: %s" func.Name func.Params ex.Message
            let frameSize = computeFrameSize ctx initialStackOffset
            let prologue = seqList [
                Instr(X64.push Reg.RBP)
                Instr(X64.movRegReg Reg.RBP Reg.RSP)
                genStackAlloc frameSize
                genZeroInit ctx initialStackOffset
                saveEntryExnChain ctx
            ]
            (func.Name, seqList [prologue; loadParams; body]))
    let mainInitialStackOffset = -40  // 4 callee-saved pushes: R12[-8], R13[-16], R14[-24], R15[-32]
    let mainExnChainSlot = mainInitialStackOffset
    let mainCtx = {
        FreeRegs = allocatableRegs
        VRegLoc = System.Collections.Generic.Dictionary()
        StackOffset = mainInitialStackOffset - 8  // Skip saved callee-saved regs + exn-chain slot
        ExnChainSlot = Some mainExnChainSlot
        IsMainEntry = true
        AllocatedCallerSaved = System.Collections.Generic.HashSet()

    }
    let argReg = entryContextReg
    let mainBody = compile mainCtx builtins prog.Main
    let mainFrameSize = computeFrameSize mainCtx mainInitialStackOffset
    eprintfn "[codegen-main] frameSize=%d stackOffset=%d initialStackOffset=%d" mainFrameSize mainCtx.StackOffset mainInitialStackOffset
    let mainPrologue = seqList [
        Instr(X64.push Reg.RBP)
        Instr(X64.movRegReg Reg.RBP Reg.RSP)
        Instr(X64.push Reg.R12)
        Instr(X64.push Reg.R13)   // .NET expects this preserved across calls
        Instr(X64.push Reg.R14)
        Instr(X64.push Reg.R15)   // .NET expects this preserved across calls
        genStackAlloc mainFrameSize
        Instr(movRegMemDisp8 Reg.R14 argReg 48y)
        Instr(movRegMemDisp8 Reg.R12 argReg 0y)
        conditionalSetEntryRBP
        genZeroInit mainCtx mainInitialStackOffset
        saveEntryExnChain mainCtx
    ]
    // Deduplicate function blocks (keep last definition)
    let deduped =
        let seen = System.Collections.Generic.Dictionary<string, int>()
        let blocks = funcBlocks |> List.toArray
        for i = 0 to blocks.Length - 1 do
            let (name, _) = blocks.[i]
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
        eprintfn "WARNING: missing synthesized function labels (compileProgramToBytesWithLabels): %A; defs=%A" details knownSFn
    let full = LabelBlock (
        ("main", seqList [mainPrologue; mainBody]) :: deduped
    )
    let cfg = Js.Asm.StructuredAsm.lowerToCfg "main" Map.empty full
    let (code, _, labelOffsets) = Js.Asm.StructuredAsm.emitWithAddrPatches backend cfg
    eprintfn "[codegen] total code size: %d bytes" code.Length
    (code, labelOffsets)
