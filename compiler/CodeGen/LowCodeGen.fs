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

/// Register allocation: VReg -> physical location
type Location =
    | InReg of Reg     // Physical register
    | Stack of int     // Stack offset from RBP

/// Allocation context
type AllocCtx = {
    mutable FreeRegs: Reg list
    VRegLoc: System.Collections.Generic.Dictionary<VReg, Location>
    mutable StackOffset: int
    /// True for main entry point (saves R12 to heapState on return)
    /// False for internal functions (R12 is preserved across calls)
    IsMainEntry: bool
    /// Track which caller-saved registers have been allocated (avoids O(n) scan of VRegLoc)
    AllocatedCallerSaved: System.Collections.Generic.HashSet<Reg>
}

let private isWindows = System.Runtime.InteropServices.RuntimeInformation.IsOSPlatform(System.Runtime.InteropServices.OSPlatform.Windows)

/// Available registers for allocation
/// We reserve:
///   RAX - results and scratch in binary ops
///   RCX - scratch for binary ops
///   R12 - allocation pointer (callee-saved, pinned)
///   R13 - context pointer (callee-saved, pinned)
// RDX excluded: cqo/idiv clobber RDX, and some comparison ops use it as scratch
let allocatableRegs = [Reg.R8; Reg.R9; Reg.R10; Reg.R11]

/// Allocation pointer register (pinned)
let allocPtrReg = Reg.R12

/// Runtime context pointer register (pinned)
/// Points to RuntimeContext with shape table, IC data, GC state, etc.
/// Using R13 (callee-saved) for fast access instead of stack slot
let contextPtrReg = Reg.R13

/// Heap base register (pinned)
/// All JS heap pointers are 32-bit offsets from this base.
/// To dereference: lea rax, [r14 + offset]
let heapBaseReg = Reg.R14

/// Heap state pointer location on stack (offset from RBP) - DEPRECATED
/// Now using R13 register instead. Kept for compatibility during transition.
let heapStatePtrOffset = -8

/// Context pointer location on stack (offset from RBP) - DEPRECATED
/// Now using R13 register instead.
let contextPtrOffset = -16

/// Load a field from RuntimeContext (via R13) into a register
/// Generates: mov dest, [r13 + offset]
/// Note: We use disp8 even for offset=0 because x64 uses [r13] encoding for RIP-relative,
/// so we need [r13+0] form with explicit displacement byte.
let loadContextField (dest: Reg) (offset: int) : S =
    if offset >= -128 && offset <= 127 then
        Instr(movRegMemDisp8 dest Reg.R13 (int8 offset))
    else
        Instr(movRegMemDisp32 dest Reg.R13 offset)

/// Store a value to a RuntimeContext field (via R13)
/// Generates: mov [r13 + offset], src
/// Note: We use disp8 even for offset=0 because x64 uses [r13] encoding for RIP-relative,
/// so we need [r13+0] form with explicit displacement byte.
let storeContextField (offset: int) (src: Reg) : S =
    if offset >= -128 && offset <= 127 then
        Instr(movMemDisp8Reg Reg.R13 (int8 offset) src)
    else
        Instr(movMemDisp32Reg Reg.R13 offset src)

/// Convert a JS heap offset in RAX to an absolute address by adding R14 (heap base).
/// Used when dereferencing a heap pointer to access object fields/slots.
/// lea rax, [r14 + rax]
let derefHeapPtr () : S list =
    [
        Instr(leaRegSib Reg.RAX Reg.R14 Reg.RAX 1)    // lea rax, [r14 + rax*1]
    ]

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

/// Whether to use polymorphic IC (default: true)
/// DISABLED for debugging Math.min crash
let mutable usePolymorphicIC = false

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
let private callerSavedRegSet = System.Collections.Generic.HashSet([Reg.R8; Reg.R9; Reg.R10; Reg.R11; Reg.RDX])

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
            let allocated = ctx.VRegLoc.Keys |> Seq.sort |> Seq.map string |> String.concat ", "
            failwithf "VReg %d not allocated. Allocated VRegs: [%s]" vr allocated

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
            let allocated = ctx.VRegLoc.Keys |> Seq.sort |> Seq.map string |> String.concat ", "
            failwithf "VReg %d not allocated in loadAtomTo. Allocated VRegs: [%s]" vr allocated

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
            Instr(cqo())
            Instr(idivReg Reg.RCX)
        ]
    | LowOp(IRem _), [a; b] ->
        // idiv puts remainder in RDX, move it to RAX (result register)
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(cqo())
            Instr(idivReg Reg.RCX)
            Instr(X64.movRegReg Reg.RAX Reg.RDX)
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
              | FloatExp | FloatCbrt -> true | _ -> false) ->
        let funcAddr =
            match intr with
            | FloatSin -> libmSin.Value | FloatCos -> libmCos.Value
            | FloatTan -> libmTan.Value | FloatLog -> libmLog.Value
            | FloatLog2 -> libmLog2.Value | FloatLog10 -> libmLog10.Value
            | FloatExp -> libmExp.Value | FloatCbrt -> libmCbrt.Value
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
        // Return current R12 value in RAX (absolute address)
        Instr(X64.movRegReg Reg.RAX allocPtrReg)

    | LowBuiltin("AllocPtrSet"), [newValue] ->
        seqList [
            // Set R12 to new value, return old value in RAX
            loadAtomTo ctx newValue Reg.RAX
            Instr(X64.movRegReg allocPtrReg Reg.RAX)
        ]

    // Heap base address (R14 register)
    | LowBuiltin("HeapBase"), [] ->
        // Return R14 (heap base register) in RAX
        Instr(X64.movRegReg Reg.RAX heapBaseReg)

    // Context pointer read (R13 holds context pointer)
    | LowBuiltin("CtxPtr"), [] ->
        // Return R13 value in RAX
        Instr(X64.movRegReg Reg.RAX Reg.R13)

    // JS semantics operations - Smi fast path (TODO: add type checks and runtime fallback)
    | LowJsOp(JsAdd), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(X64.addRegReg Reg.RAX Reg.RCX)
            Instr(X64.subImm32 Reg.RAX 1)
        ]

    | LowJsOp(JsSub), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(subRegReg Reg.RAX Reg.RCX)
            Instr(X64.addImm32 Reg.RAX 1)
        ]

    | LowJsOp(JsMul), [a; b] ->
        // Smi mul: untag both, multiply, retag
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(X64.shrImm Reg.RAX 3)
            Instr(X64.shrImm Reg.RCX 3)
            Instr(X64.imulRegReg Reg.RAX Reg.RCX)
            Instr(X64.shlImm Reg.RAX 3)
            Instr(X64.orImm32 Reg.RAX 1)
        ]

    | LowJsOp(JsDiv), [a; b] ->
        // Smi div: untag both, divide, retag
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(X64.shrImm Reg.RAX 3)
            Instr(X64.shrImm Reg.RCX 3)
            Instr(cqo())
            Instr(idivReg Reg.RCX)
            Instr(X64.shlImm Reg.RAX 3)
            Instr(X64.orImm32 Reg.RAX 1)
        ]

    | LowJsOp(JsMod), [a; b] ->
        // Smi mod: untag both, divide, get remainder, retag
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(X64.shrImm Reg.RAX 3)
            Instr(X64.shrImm Reg.RCX 3)
            Instr(cqo())
            Instr(idivReg Reg.RCX)
            Instr(X64.movRegReg Reg.RAX Reg.RDX)
            Instr(X64.shlImm Reg.RAX 3)
            Instr(X64.orImm32 Reg.RAX 1)
        ]

    | LowJsOp(JsStrictEq), [a; b] ->
        // Strict equality: compare raw tagged values, return tagged bool (4=false, 5=true)
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(X64.cmpRegReg Reg.RAX Reg.RCX)
            Instr(sete Reg.RAX)
            Instr(movzxRegByte Reg.RAX Reg.RAX)
            Instr(X64.addImm32 Reg.RAX 4)
        ]

    | LowJsOp(JsStrictNe), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(X64.cmpRegReg Reg.RAX Reg.RCX)
            Instr(setne Reg.RAX)
            Instr(movzxRegByte Reg.RAX Reg.RAX)
            Instr(X64.addImm32 Reg.RAX 4)
        ]

    | LowJsOp(JsEq), [a; b] ->
        // Loose equality (for now, same as strict - TODO: type coercion)
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(X64.cmpRegReg Reg.RAX Reg.RCX)
            Instr(sete Reg.RAX)
            Instr(movzxRegByte Reg.RAX Reg.RAX)
            Instr(X64.addImm32 Reg.RAX 4)
        ]

    | LowJsOp(JsNe), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(X64.cmpRegReg Reg.RAX Reg.RCX)
            Instr(setne Reg.RAX)
            Instr(movzxRegByte Reg.RAX Reg.RAX)
            Instr(X64.addImm32 Reg.RAX 4)
        ]

    | LowJsOp(JsLt), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(X64.cmpRegReg Reg.RAX Reg.RCX)
            Instr(setl Reg.RAX)
            Instr(movzxRegByte Reg.RAX Reg.RAX)
            Instr(X64.addImm32 Reg.RAX 4)
        ]

    | LowJsOp(JsLe), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(X64.cmpRegReg Reg.RAX Reg.RCX)
            Instr(setle Reg.RAX)
            Instr(movzxRegByte Reg.RAX Reg.RAX)
            Instr(X64.addImm32 Reg.RAX 4)
        ]

    | LowJsOp(JsGt), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(X64.cmpRegReg Reg.RAX Reg.RCX)
            Instr(setg Reg.RAX)
            Instr(movzxRegByte Reg.RAX Reg.RAX)
            Instr(X64.addImm32 Reg.RAX 4)
        ]

    | LowJsOp(JsGe), [a; b] ->
        seqList [
            loadAtomTo ctx a Reg.RAX
            loadAtomTo ctx b Reg.RCX
            Instr(X64.cmpRegReg Reg.RAX Reg.RCX)
            Instr(setge Reg.RAX)
            Instr(movzxRegByte Reg.RAX Reg.RAX)
            Instr(X64.addImm32 Reg.RAX 4)
        ]

    | LowJsOp(JsNeg), [a] ->
        // Smi negate: 2 - x
        seqList [
            loadAtomTo ctx a Reg.RCX
            Instr(X64.movImm64 Reg.RAX 2UL)
            Instr(subRegReg Reg.RAX Reg.RCX)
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
        seqList [
            // Save caller-saved registers
            yield! allocatedCallerSaved |> List.map (fun reg -> Instr(X64.push reg))
            // Push arguments
            yield! pushArgs
            // Load function address and call
            Instr(X64.movImm64 Reg.RAX (uint64 addr))
            Instr(X64.callReg Reg.RAX)
            // Clean up stack (caller cleanup)
            if argBytes > 0 then
                Instr(X64.addImm32 Reg.RSP argBytes)
            // Restore caller-saved registers (reverse order)
            yield! allocatedCallerSaved |> List.rev |> List.map (fun reg -> Instr(X64.pop reg))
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
        | LetAllocPtr(vr, body) ->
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
        | LetThis(vr, body) ->
            let loc = allocate ctx vr
            acc.Add(Instr(movRegMemDisp8 Reg.RAX Reg.RBP 16y))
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
            for reg in allocatedCallerSaved do acc.Add(Instr(X64.push reg))
            for arg in List.rev args do
                acc.Add(loadAtomTo ctx arg Reg.RCX)
                acc.Add(Instr(X64.push Reg.RCX))
            acc.Add(CallLabel funcName)
            if args.Length > 0 then acc.Add(Instr(X64.addImm32 Reg.RSP (args.Length * 8)))
            for reg in List.rev allocatedCallerSaved do acc.Add(Instr(X64.pop reg))
            acc.Add(storeTo ctx loc)
            current <- body
        | CallIndirect(vr, addr, args, body) ->
            let loc = allocate ctx vr
            let allocatedCallerSaved = allocatableRegs
            for reg in allocatedCallerSaved do acc.Add(Instr(X64.push reg))
            for arg in List.rev args do
                acc.Add(loadAtomTo ctx arg Reg.RCX)
                acc.Add(Instr(X64.push Reg.RCX))
            acc.Add(loadAtomTo ctx addr Reg.RAX)
            acc.Add(Instr(callReg Reg.RAX))
            if args.Length > 0 then acc.Add(Instr(X64.addImm32 Reg.RSP (args.Length * 8)))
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
            for reg in allocatedCallerSaved do acc.Add(Instr(X64.push reg))
            let argCount = List.length args
            for arg in List.rev args do
                acc.Add(loadAtomTo ctx arg Reg.RAX)
                acc.Add(Instr(X64.push Reg.RAX))
            acc.Add(Instr(X64.movImm64 Reg.RAX (uint64 argCount)))
            acc.Add(Instr(X64.push Reg.RAX))
            acc.Add(loadAtomTo ctx thisArg Reg.RAX)
            acc.Add(Instr(X64.push Reg.RAX))
            acc.Add(CallLabel funcName)
            let stackUsed = (argCount + 2) * 8
            if stackUsed > 0 then acc.Add(Instr(X64.addImm32 Reg.RSP stackUsed))
            for reg in List.rev allocatedCallerSaved do acc.Add(Instr(X64.pop reg))
            acc.Add(storeTo ctx loc)
            current <- body
        | JsCallIndirect(vr, addr, thisArg, args, body) ->
            let loc = allocate ctx vr
            let allocatedCallerSaved = allocatableRegs
            for reg in allocatedCallerSaved do acc.Add(Instr(X64.push reg))
            let argCount = List.length args
            for arg in List.rev args do
                acc.Add(loadAtomTo ctx arg Reg.RAX)
                acc.Add(Instr(X64.push Reg.RAX))
            acc.Add(Instr(X64.movImm64 Reg.RAX (uint64 argCount)))
            acc.Add(Instr(X64.push Reg.RAX))
            acc.Add(loadAtomTo ctx thisArg Reg.RAX)
            acc.Add(Instr(X64.push Reg.RAX))
            acc.Add(loadAtomTo ctx addr Reg.RCX)
            acc.Add(Instr(callReg Reg.RCX))
            let stackUsed = (argCount + 2) * 8
            if stackUsed > 0 then acc.Add(Instr(X64.addImm32 Reg.RSP stackUsed))
            for reg in List.rev allocatedCallerSaved do acc.Add(Instr(X64.pop reg))
            acc.Add(storeTo ctx loc)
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
                // Main entry point: save R12 to context, restore callee-saved regs
                acc.Add(loadAtom ctx atom)
                acc.Add(Instr(X64.movRegReg Reg.RCX Reg.RAX))
                acc.Add(Instr(movMemDisp8Reg Reg.R13 0y Reg.R12))
                acc.Add(Instr(X64.movRegReg Reg.RAX Reg.RCX))
                acc.Add(Instr(X64.addImm32 Reg.RSP 4096))
                acc.Add(Instr(X64.pop Reg.R14))
                acc.Add(Instr(X64.pop Reg.R13))
                acc.Add(Instr(X64.pop Reg.R12))
                acc.Add(Instr(X64.pop Reg.RBP))
                acc.Add(Ret)
            else
                // Internal function: standard epilogue
                acc.Add(loadAtom ctx atom)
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
            // into a single LabelBlock with all branches at the same level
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
            // cur_else is the final else branch
            // VRegs are unique (SSA), so branches can share the allocation context
            // This avoids O(n) dictionary copy per branch (major perf win for large functions)
            let blocks = ResizeArray<string * S>()
            for (i, c, t) in cases do
                let checkLabel = if i = 0 then "if_check" else sprintf "if_check_%d" i
                let thenLabel = if i = 0 then "if_then" else sprintf "if_then_%d" i
                let nextLabel =
                    if i < cases.Count - 1 then
                        sprintf "if_check_%d" (i + 1)
                    else "if_else"
                blocks.Add((checkLabel, seqList [
                    loadAtom ctx c
                    Instr(X64.orImm32 Reg.RAX 4)
                    Instr(X64.movImm64 Reg.RCX 4UL)
                    Br(Cond.CEqual(Reg.RAX, Reg.RCX), nextLabel, thenLabel)
                ]))
                blocks.Add((thenLabel, compile ctx builtins t))
            blocks.Add(("if_else", compile ctx builtins cur_else))
            acc.Add(LabelBlock (List.ofSeq blocks))

        | PushCatchFrame(ctxAddr, handlerLabel, body, afterBody) ->
            let exnChainOffset = 112  // RuntimeContext.ExceptionHandlerChain offset
            acc.Add(LabelBlock [
                ("catch_push", seqList [
                    Instr(X64.subImm32 Reg.RSP 24)
                    loadContextField Reg.RDX exnChainOffset
                    Instr(movMemReg Reg.RSP Reg.RDX)                  // frame[0] = old chain
                    LeaLabel(Reg.RCX, handlerLabel)                    // RCX = handler address
                    Instr(movMemDisp8Reg Reg.RSP 8y Reg.RCX)          // frame[8] = handler addr
                    Instr(movMemDisp8Reg Reg.RSP 16y Reg.RBP)         // frame[16] = saved RBP
                    storeContextField exnChainOffset Reg.RSP           // link frame
                    Js.Asm.StructuredAsm.Goto "catch_body"
                ])
                ("catch_body", compile ctx builtins body)
                ("catch_pop", seqList [
                    Instr(movRegMem Reg.RDX Reg.RSP)
                    storeContextField exnChainOffset Reg.RDX
                    Instr(X64.addImm32 Reg.RSP 24)
                    Js.Asm.StructuredAsm.Goto "catch_after"
                ])
                (handlerLabel, seqList [
                    Instr(movRegMem Reg.RDX Reg.RSP)
                    storeContextField exnChainOffset Reg.RDX
                    Instr(X64.addImm32 Reg.RSP 24)
                    compile ctx builtins afterBody
                ])
                ("catch_after", seqList [])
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
                    Instr(X64.movRegReg Reg.RSP Reg.RDX)
                    Instr(jmpReg Reg.R8)
                ])
                ("throw_abort", seqList [
                    Instr(X64.pop Reg.RAX)
                    Instr(X64.movRegReg Reg.RSP Reg.RBP)
                    Instr(X64.pop Reg.RBP)
                    Ret
                ])
            ])

        | LetICGet(vr, obj, propHash, icDataAddr, body) ->
            let loc = allocate ctx vr
            if not usePolymorphicIC then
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
                    ("ic_start", seqList (
                        saveInstrs @ [
                        loadAtom ctx obj
                        Instr(X64.push Reg.RAX)
                        // Convert offset→absolute: lea rax, [r14 + rax] (heap dereference)
                        Instr(leaRegSib Reg.RAX Reg.R14 Reg.RAX 1)
                        Instr(icLoadShapeRax())  // mov ecx, [rax] (obj's shape ID)
                        Instr(X64.movImm64 Reg.RDX (uint64 (icDataAddr + 8L)))  // RDX = &IC.Entry0.ShapeId
                        Instr(icLoadDwordRdx())  // mov edx, [rdx] (expected shape, low 32 bits)
                        Br(Cond.CNotEqual(Reg.RCX, Reg.RDX), "ic_miss", "ic_hit")
                    ]))
                    ("ic_hit", seqList (
                        [
                            // Don't pop obj yet — need it on stack for potential validity miss
                            // IC data layout: [16:ByteOffset][20:ProtoValidity]
                            Instr(X64.movImm64 Reg.R8 (uint64 (icDataAddr + 16L)))  // R8 = &ByteOffset
                            Instr(icLoadR11FromR8Disp8 4y)  // r11d = [R8+4] = ProtoValidity
                            Instr(icLoadDwordR8())  // r8d = [R8] = ByteOffset (or cached value for proto)
                            Br(Cond.CNotZero Reg.R11, "ic_check_cell", "ic_hit_own")
                        ]))
                    ("ic_hit_own", seqList (
                        [
                            Instr(X64.pop Reg.RAX)  // pop obj
                            Instr(leaRegSib Reg.RAX Reg.R14 Reg.RAX 1)  // rax = obj absolute
                            Instr(movReg32MemSib Reg.RAX Reg.RAX Reg.R8)  // eax = obj[ByteOffset]
                            Instr(X64.movRegReg Reg.RCX Reg.RAX)
                        ] @ restoreInstrs @ [
                            Instr(X64.movRegReg Reg.RAX Reg.RCX)
                            storeTo ctx loc
                            Js.Asm.StructuredAsm.Goto "ic_done"
                        ]))
                    ("ic_check_cell", seqList (
                        [
                            // R11 = ProtoValidity (byte offset into validity cell array)
                            // R8 = cached value (32-bit tagged)
                            loadContextField Reg.R9 validityCellBaseOff  // r9 = ValidityCellBase
                            Instr(movReg32MemSib Reg.R9 Reg.R9 Reg.R11)  // r9d = cells[ProtoValidity]
                            Br(Cond.CZero Reg.R9, "ic_miss", "ic_hit_cached")
                        ]))
                    ("ic_hit_cached", seqList (
                        [
                            Instr(X64.pop Reg.RAX)  // pop and discard obj
                            Instr(X64.movRegReg Reg.RAX Reg.R8)  // RAX = cached value
                            Instr(X64.movRegReg Reg.RCX Reg.RAX)
                        ] @ restoreInstrs @ [
                            Instr(X64.movRegReg Reg.RAX Reg.RCX)
                            storeTo ctx loc
                            Js.Asm.StructuredAsm.Goto "ic_done"
                        ]))
                    ("ic_miss", seqList (
                        [
                            // Stack-based calling convention: push args in reverse order
                            // At entry: [rsp] = obj (pushed at IC start), saved regs below
                            Instr(X64.pop Reg.RCX)  // RCX = obj, remove from stack
                            // Push in reverse order (last arg first)
                            Instr(X64.movImm64 Reg.RAX (uint64 icDataAddr))
                            Instr(X64.push Reg.RAX)  // push icDataAddr (arg 2)
                            Instr(X64.movImm64 Reg.RAX (uint64 propHash))
                            Instr(X64.push Reg.RAX)  // push propHash (arg 1)
                            Instr(X64.push Reg.RCX)  // push obj (arg 0)
                            if icSlowPathAddr <> 0L then CallAddr icSlowPathAddr
                            else Instr(X64.movImm64 Reg.RAX 0UL)
                            Instr(X64.addImm32 Reg.RSP 24)  // clean up 3 args
                            // Result already a 32-bit offset (no decompression needed)
                            // Save to RCX, restore caller-saved regs, put result back
                            Instr(X64.movRegReg Reg.RCX Reg.RAX)
                        ] @ restoreInstrs @ [
                            Instr(X64.movRegReg Reg.RAX Reg.RCX)
                            storeTo ctx loc
                            Js.Asm.StructuredAsm.Goto "ic_done"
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
                    ("pic_start", seqList (
                        picSaveInstrs @ [
                        loadAtom ctx obj
                        Instr(X64.push Reg.RAX)
                        // Convert offset→absolute: lea rax, [r14 + rax]
                        Instr(leaRegSib Reg.RAX Reg.R14 Reg.RAX 1)
                        Instr(icLoadShapeRax())  // mov ecx, [rax] (obj's shape ID)
                        Instr(X64.movImm64 Reg.R8 (uint64 icDataAddr))
                        Instr(icLoadR9FromR8())  // mov r9d, [r8] - entry count
                        Js.Asm.StructuredAsm.Goto "pic_check0"
                    ]))
                    ("pic_check0", seqList [
                        Instr(icLoadEdxFromR8Disp8 8y)  // mov edx, [r8+8] - shape 0
                        Instr(X64.cmpRegReg Reg.RCX Reg.RDX)
                        Br(Cond.CEqual(Reg.RCX, Reg.RDX), "pic_hit0", "pic_check1")
                    ])
                    ("pic_hit0", seqList [
                            // obj still on stack
                            Instr(icLoadR11FromR8Disp8 16y)  // r11 = ByteOffset entry 0
                            Instr(icLoadEdxFromR8Disp8 20y)  // edx = ProtoValidity entry 0
                            Br(Cond.CNotZero Reg.RDX, "pic_check_cell", "pic_own0")
                        ])
                    ("pic_own0", seqList (
                        [
                            Instr(X64.pop Reg.RAX)
                            Instr(leaRegSib Reg.RAX Reg.R14 Reg.RAX 1)
                            Instr(movReg32MemSib Reg.RAX Reg.RAX Reg.R11)
                            Instr(X64.movRegReg Reg.RCX Reg.RAX)
                        ] @ picRestoreInstrs @ [
                            Instr(X64.movRegReg Reg.RAX Reg.RCX)
                            storeTo ctx loc
                            Js.Asm.StructuredAsm.Goto "pic_done"
                        ]))
                    ("pic_check1", seqList [
                        Instr(X64.movImm64 Reg.RDX 2UL)
                        Instr(X64.cmpRegReg Reg.R9 Reg.RDX)
                        Br(Cond.CLess(Reg.R9, Reg.RDX), "pic_miss", "pic_check1_load")
                    ])
                    ("pic_check1_load", seqList [
                        Instr(icLoadEdxFromR8Disp8 24y)  // mov edx, [r8+24] - shape 1
                        Instr(X64.cmpRegReg Reg.RCX Reg.RDX)
                        Br(Cond.CEqual(Reg.RCX, Reg.RDX), "pic_hit1", "pic_check2")
                    ])
                    ("pic_hit1", seqList [
                            Instr(icLoadR11FromR8Disp8 32y)  // r11 = ByteOffset entry 1
                            Instr(icLoadEdxFromR8Disp8 36y)  // edx = ProtoValidity entry 1
                            Br(Cond.CNotZero Reg.RDX, "pic_check_cell", "pic_own1")
                        ])
                    ("pic_own1", seqList (
                        [
                            Instr(X64.pop Reg.RAX)
                            Instr(leaRegSib Reg.RAX Reg.R14 Reg.RAX 1)
                            Instr(movReg32MemSib Reg.RAX Reg.RAX Reg.R11)
                            Instr(X64.movRegReg Reg.RCX Reg.RAX)
                        ] @ picRestoreInstrs @ [
                            Instr(X64.movRegReg Reg.RAX Reg.RCX)
                            storeTo ctx loc
                            Js.Asm.StructuredAsm.Goto "pic_done"
                        ]))
                    ("pic_check2", seqList [
                        Instr(X64.movImm64 Reg.RDX 3UL)
                        Instr(X64.cmpRegReg Reg.R9 Reg.RDX)
                        Br(Cond.CLess(Reg.R9, Reg.RDX), "pic_miss", "pic_check2_load")
                    ])
                    ("pic_check2_load", seqList [
                        Instr(icLoadEdxFromR8Disp8 40y)  // mov edx, [r8+40] - shape 2
                        Instr(X64.cmpRegReg Reg.RCX Reg.RDX)
                        Br(Cond.CEqual(Reg.RCX, Reg.RDX), "pic_hit2", "pic_check3")
                    ])
                    ("pic_hit2", seqList [
                            Instr(icLoadR11FromR8Disp8 48y)  // r11 = ByteOffset entry 2
                            Instr(icLoadEdxFromR8Disp8 52y)  // edx = ProtoValidity entry 2
                            Br(Cond.CNotZero Reg.RDX, "pic_check_cell", "pic_own2")
                        ])
                    ("pic_own2", seqList (
                        [
                            Instr(X64.pop Reg.RAX)
                            Instr(leaRegSib Reg.RAX Reg.R14 Reg.RAX 1)
                            Instr(movReg32MemSib Reg.RAX Reg.RAX Reg.R11)
                            Instr(X64.movRegReg Reg.RCX Reg.RAX)
                        ] @ picRestoreInstrs @ [
                            Instr(X64.movRegReg Reg.RAX Reg.RCX)
                            storeTo ctx loc
                            Js.Asm.StructuredAsm.Goto "pic_done"
                        ]))
                    ("pic_check3", seqList [
                        Instr(X64.movImm64 Reg.RDX 4UL)
                        Instr(X64.cmpRegReg Reg.R9 Reg.RDX)
                        Br(Cond.CLess(Reg.R9, Reg.RDX), "pic_miss", "pic_check3_load")
                    ])
                    ("pic_check3_load", seqList [
                        Instr(icLoadEdxFromR8Disp8 56y)  // mov edx, [r8+56] - shape 3
                        Instr(X64.cmpRegReg Reg.RCX Reg.RDX)
                        Br(Cond.CEqual(Reg.RCX, Reg.RDX), "pic_hit3", "pic_miss")
                    ])
                    ("pic_hit3", seqList [
                            Instr(icLoadR11FromR8Disp8 64y)  // r11 = ByteOffset entry 3
                            Instr(icLoadEdxFromR8Disp8 68y)  // edx = ProtoValidity entry 3
                            Br(Cond.CNotZero Reg.RDX, "pic_check_cell", "pic_own3")
                        ])
                    ("pic_own3", seqList (
                        [
                            Instr(X64.pop Reg.RAX)
                            Instr(leaRegSib Reg.RAX Reg.R14 Reg.RAX 1)
                            Instr(movReg32MemSib Reg.RAX Reg.RAX Reg.R11)
                            Instr(X64.movRegReg Reg.RCX Reg.RAX)
                        ] @ picRestoreInstrs @ [
                            Instr(X64.movRegReg Reg.RAX Reg.RCX)
                            storeTo ctx loc
                            Js.Asm.StructuredAsm.Goto "pic_done"
                        ]))
                    ("pic_check_cell", seqList [
                            // RDX = ProtoValidity (byte offset into validity cell array)
                            // R11 = cached value (32-bit tagged)
                            loadContextField Reg.R9 picValidityCellBaseOff  // r9 = ValidityCellBase
                            Instr(movReg32MemSib Reg.R9 Reg.R9 Reg.RDX)  // r9d = cells[ProtoValidity]
                            Br(Cond.CZero Reg.R9, "pic_miss", "pic_hit_cached")
                        ])
                    ("pic_hit_cached", seqList (
                        [
                            Instr(X64.pop Reg.RAX)  // pop and discard obj
                            Instr(X64.movRegReg Reg.RAX Reg.R11)  // RAX = cached value
                            Instr(X64.movRegReg Reg.RCX Reg.RAX)
                        ] @ picRestoreInstrs @ [
                            Instr(X64.movRegReg Reg.RAX Reg.RCX)
                            storeTo ctx loc
                            Js.Asm.StructuredAsm.Goto "pic_done"
                        ]))
                    ("pic_miss", seqList (
                        [
                            // Stack-based calling convention: push args in reverse order
                            // At entry: [rsp] = obj (pushed at PIC start)
                            Instr(X64.pop Reg.RCX)  // RCX = obj, remove from stack
                            // Push in reverse order (last arg first)
                            Instr(X64.movImm64 Reg.RAX (uint64 icDataAddr))
                            Instr(X64.push Reg.RAX)  // push icDataAddr (arg 2)
                            Instr(X64.movImm64 Reg.RAX (uint64 propHash))
                            Instr(X64.push Reg.RAX)  // push propHash (arg 1)
                            Instr(X64.push Reg.RCX)  // push obj (arg 0)
                            if polyICSlowPathAddr <> 0L then CallAddr polyICSlowPathAddr
                            elif icSlowPathAddr <> 0L then CallAddr icSlowPathAddr
                            else Instr(X64.movImm64 Reg.RAX 0UL)
                            Instr(X64.addImm32 Reg.RSP 24)  // clean up 3 args
                            // Save result to RCX, restore caller-saved regs, put result back
                            Instr(X64.movRegReg Reg.RCX Reg.RAX)
                        ] @ picRestoreInstrs @ [
                            Instr(X64.movRegReg Reg.RAX Reg.RCX)
                            storeTo ctx loc
                            Js.Asm.StructuredAsm.Goto "pic_done"
                        ]))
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

/// Compile to executable bytes
/// Generated function signature: nativeint (heapStatePtr) -> int64
/// heapStatePtr points to: [0:8] = allocation pointer
let compileToBytes (backend: IBackend) (builtins: BuiltinRegistry) (expr: Expr) : byte[] =
    let ctx = {
        // Windows x64 volatile registers only (safe to clobber without save/restore)
        // RAX (0) = result, RCX = scratch for binary ops
        // Allocatable: R8 (1), R9 (2), R10 (3), R11 (4), RDX (5)
        FreeRegs = allocatableRegs
        VRegLoc = System.Collections.Generic.Dictionary()
        StackOffset = -16  // Reserve space for heapStatePtr at -8
        IsMainEntry = true  // Main entry: handle R12 save/restore
        AllocatedCallerSaved = System.Collections.Generic.HashSet()
    }

    let body = compile ctx builtins expr

    // Argument register for heapStatePtr (first arg)
    let argReg = if isWindows then Reg.RCX else Reg.RDI

    let full = seqList [
        // Standard prologue
        Instr(X64.push Reg.RBP)
        Instr(X64.movRegReg Reg.RBP Reg.RSP)
        // Save callee-saved registers
        Instr(X64.push Reg.R12)  // Allocation pointer
        Instr(X64.push Reg.R13)  // Context pointer
        Instr(X64.push Reg.R14)  // Heap base
        // Allocate stack frame
        Instr(X64.subImm32 Reg.RSP 4096)
        // Store context pointer in R13 for fast access
        Instr(X64.movRegReg Reg.R13 argReg)
        // Load allocation pointer from context into R12
        // R12 = [R13 + 0] (ctx.AllocPtr is at offset 0)
        Instr(movRegMemDisp8 Reg.R12 Reg.R13 0y)  // Use disp8 form since R13 without disp is RIP-relative
        // Load heap base from context into R14
        // R14 = [R13 + 48] (ctx.HeapBase at ContextOffsets.HeapBase)
        Instr(movRegMemDisp8 Reg.R14 Reg.R13 48y)
        // Body
        body
    ]

    Js.Asm.StructuredAsm.compile backend "main" full

/// Compile to executable bytes with patches for direct calls
/// Generated function signature: nativeint (heapStatePtr) -> int64
let compileToBytesWithPatches (backend: IBackend) (builtins: BuiltinRegistry) (expr: Expr) : byte[] * AddrPatch list =
    let ctx = {
        FreeRegs = allocatableRegs
        VRegLoc = System.Collections.Generic.Dictionary()
        StackOffset = -16
        IsMainEntry = true
        AllocatedCallerSaved = System.Collections.Generic.HashSet()
    }

    let body = compile ctx builtins expr

    let argReg = if isWindows then Reg.RCX else Reg.RDI

    let full = seqList [
        Instr(X64.push Reg.RBP)
        Instr(X64.movRegReg Reg.RBP Reg.RSP)
        Instr(X64.push Reg.R12)
        Instr(X64.push Reg.R13)
        Instr(X64.push Reg.R14)
        Instr(X64.subImm32 Reg.RSP 4096)
        // Store context pointer in R13
        Instr(X64.movRegReg Reg.R13 argReg)
        // Load allocation pointer from context into R12
        Instr(movRegMemDisp8 Reg.R12 Reg.R13 0y)
        // Load heap base from context into R14
        Instr(movRegMemDisp8 Reg.R14 Reg.R13 48y)
        body
    ]

    Js.Asm.StructuredAsm.compileWithPatches backend "main" full

/// Compile a standalone function with internal calling convention
/// Used for builtins - no main wrapper, just the function itself
/// Args passed on stack at [rbp+16], [rbp+24], ...
let compileFunctionToBytes (backend: IBackend) (builtins: BuiltinRegistry) (func: FunDef) : byte[] =
    let ctx = {
        FreeRegs = allocatableRegs
        VRegLoc = System.Collections.Generic.Dictionary()
        StackOffset = -8
        IsMainEntry = false  // Internal function calling convention
        AllocatedCallerSaved = System.Collections.Generic.HashSet()
    }

    // Function prologue
    let prologue = seqList [
        Instr(X64.push Reg.RBP)
        Instr(X64.movRegReg Reg.RBP Reg.RSP)
        Instr(X64.subImm32 Reg.RSP 2048)
    ]

    // Load parameters from stack into vregs
    let loadParams =
        [0 .. func.Params - 1] |> List.map (fun i ->
            let offset = 16 + i * 8  // [rbp + 16 + i*8]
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

    // Full function
    let full = seqList [prologue; loadParams; body]
    Js.Asm.StructuredAsm.compile backend func.Name full

/// Compile a program with function definitions
let compileProgramToBytes (backend: IBackend) (builtins: BuiltinRegistry) (prog: Program) (jsCallConvention: bool) : byte[] =
    // Compile each function as a labeled block
    let funcBlocks =
        prog.Functions |> List.map (fun func ->
            let ctx = {
                FreeRegs = allocatableRegs
                VRegLoc = System.Collections.Generic.Dictionary()
                StackOffset = -8
                IsMainEntry = false  // Internal function: R12 preserved by caller
                AllocatedCallerSaved = System.Collections.Generic.HashSet()
            }

            // Function prologue
            let prologue = seqList [
                Instr(X64.push Reg.RBP)
                Instr(X64.movRegReg Reg.RBP Reg.RSP)
                Instr(X64.subImm32 Reg.RSP 2048)
            ]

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
                    let paramLocs = [0 .. func.Params - 1] |> List.map (fun i -> allocate ctx i)
                    let loadParam i =
                        let offset = 32 + i * 8
                        match paramLocs.[i] with
                        | InReg reg ->
                            if offset <= 127 then Instr(movRegMemDisp8 reg Reg.RBP (int8 offset))
                            else Instr(movRegMemDisp32 reg Reg.RBP offset)
                        | Stack stackOff ->
                            seqList [
                                if offset <= 127 then Instr(movRegMemDisp8 Reg.RAX Reg.RBP (int8 offset))
                                else Instr(movRegMemDisp32 Reg.RAX Reg.RBP offset)
                                storeTo ctx (Stack stackOff)
                            ]
                    let setUndefined i =
                        match paramLocs.[i] with
                        | InReg reg -> Instr(X64.movImm64 reg 3UL)
                        | Stack stackOff ->
                            seqList [
                                Instr(X64.movImm64 Reg.RAX 3UL)
                                storeTo ctx (Stack stackOff)
                            ]
                    if func.Params = 0 then Nil
                    else
                        let pl s = func.Name + "_p" + s
                        let slowBlocks =
                            let initBlock =
                                (pl "slow", seqList [
                                    yield! [0 .. func.Params - 1] |> List.map setUndefined
                                    Instr(movRegMemDisp8 Reg.RAX Reg.RBP 24y)
                                    Instr(X64.movImm64 Reg.RCX 1UL)
                                    Br(Cond.CLess(Reg.RAX, Reg.RCX), pl "done", pl "s1")
                                ])
                            let loadBlocks =
                                [0 .. func.Params - 1] |> List.map (fun i ->
                                    if i < func.Params - 1 then
                                        (pl (sprintf "s%d" (i + 1)), seqList [
                                            loadParam i
                                            Instr(movRegMemDisp8 Reg.RAX Reg.RBP 24y)
                                            Instr(X64.movImm64 Reg.RCX (uint64 (i + 2)))
                                            Br(Cond.CLess(Reg.RAX, Reg.RCX), pl "done", pl (sprintf "s%d" (i + 2)))
                                        ])
                                    else
                                        (pl (sprintf "s%d" (i + 1)), seqList [
                                            loadParam i
                                            Goto (pl "done")
                                        ])
                                )
                            initBlock :: loadBlocks
                        LabelBlock ([
                            (pl "chk", seqList [
                                Instr(movRegMemDisp8 Reg.RAX Reg.RBP 24y)
                                Instr(X64.movImm64 Reg.RCX (uint64 func.Params))
                                Br(Cond.CLess(Reg.RAX, Reg.RCX), pl "slow", pl "fast")
                            ])
                            (pl "fast", seqList [
                                yield! [0 .. func.Params - 1] |> List.map loadParam
                                Goto (pl "done")
                            ])
                        ] @ slowBlocks @ [(pl "done", Nil)])

            // Function body
            let body =
                try
                    compile ctx builtins func.Body
                with ex ->
                    failwithf "Error compiling function '%s' with %d params: %s" func.Name func.Params ex.Message
            (func.Name, seqList [prologue; loadParams; body]))

    // Compile main (with heap state setup)
    let mainCtx = {
        FreeRegs = allocatableRegs
        VRegLoc = System.Collections.Generic.Dictionary()
        StackOffset = -24  // Reserve space (adjusted for R13 push)
        IsMainEntry = true  // Main entry: handle R12/R13 save/restore
        AllocatedCallerSaved = System.Collections.Generic.HashSet()
    }
    let argReg = if isWindows then Reg.RCX else Reg.RDI
    let mainPrologue = seqList [
        Instr(X64.push Reg.RBP)
        Instr(X64.movRegReg Reg.RBP Reg.RSP)
        // Save callee-saved registers
        Instr(X64.push Reg.R12)  // Allocation pointer
        Instr(X64.push Reg.R13)  // Context pointer
        Instr(X64.push Reg.R14)  // Heap base
        // Allocate generous stack frame (many vregs may be spilled to stack)
        Instr(X64.subImm32 Reg.RSP 4096)
        // Store context pointer in R13 for fast access
        Instr(X64.movRegReg Reg.R13 argReg)
        // Load allocation pointer from context into R12
        Instr(movRegMemDisp8 Reg.R12 Reg.R13 0y)
        // Load heap base from context into R14
        Instr(movRegMemDisp8 Reg.R14 Reg.R13 48y)
    ]
    let mainBody = compile mainCtx builtins prog.Main

    // Assemble everything: main first, then functions
    let full = LabelBlock (
        ("main", seqList [mainPrologue; mainBody]) :: funcBlocks
    )

    let result = Js.Asm.StructuredAsm.compile backend "main" full
    result

/// Compile a program to machine code bytes, also returning label→byte-offset map
let compileProgramToBytesWithLabels (backend: IBackend) (builtins: BuiltinRegistry) (prog: Program) (jsCallConvention: bool) : byte[] * Map<string, int> =
    let funcBlocks =
        prog.Functions |> List.map (fun func ->
            let ctx = {
                FreeRegs = allocatableRegs
                VRegLoc = System.Collections.Generic.Dictionary()
                StackOffset = -8
                IsMainEntry = false
                AllocatedCallerSaved = System.Collections.Generic.HashSet()
            }
            let prologue = seqList [
                Instr(X64.push Reg.RBP)
                Instr(X64.movRegReg Reg.RBP Reg.RSP)
                Instr(X64.subImm32 Reg.RSP 2048)
            ]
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
                    let paramLocs = [0 .. func.Params - 1] |> List.map (fun i -> allocate ctx i)
                    let loadParam i =
                        let offset = 32 + i * 8
                        match paramLocs.[i] with
                        | InReg reg ->
                            if offset <= 127 then Instr(movRegMemDisp8 reg Reg.RBP (int8 offset))
                            else Instr(movRegMemDisp32 reg Reg.RBP offset)
                        | Stack stackOff ->
                            seqList [
                                if offset <= 127 then Instr(movRegMemDisp8 Reg.RAX Reg.RBP (int8 offset))
                                else Instr(movRegMemDisp32 Reg.RAX Reg.RBP offset)
                                storeTo ctx (Stack stackOff)
                            ]
                    let setUndefined i =
                        match paramLocs.[i] with
                        | InReg reg -> Instr(X64.movImm64 reg 3UL)
                        | Stack stackOff ->
                            seqList [
                                Instr(X64.movImm64 Reg.RAX 3UL)
                                storeTo ctx (Stack stackOff)
                            ]
                    if func.Params = 0 then Nil
                    else
                        let pl s = func.Name + "_p" + s
                        let slowBlocks =
                            let initBlock =
                                (pl "slow", seqList [
                                    yield! [0 .. func.Params - 1] |> List.map setUndefined
                                    Instr(movRegMemDisp8 Reg.RAX Reg.RBP 24y)
                                    Instr(X64.movImm64 Reg.RCX 1UL)
                                    Br(Cond.CLess(Reg.RAX, Reg.RCX), pl "done", pl "s1")
                                ])
                            let loadBlocks =
                                [0 .. func.Params - 1] |> List.map (fun i ->
                                    if i < func.Params - 1 then
                                        (pl (sprintf "s%d" (i + 1)), seqList [
                                            loadParam i
                                            Instr(movRegMemDisp8 Reg.RAX Reg.RBP 24y)
                                            Instr(X64.movImm64 Reg.RCX (uint64 (i + 2)))
                                            Br(Cond.CLess(Reg.RAX, Reg.RCX), pl "done", pl (sprintf "s%d" (i + 2)))
                                        ])
                                    else
                                        (pl (sprintf "s%d" (i + 1)), seqList [
                                            loadParam i
                                            Goto (pl "done")
                                        ])
                                )
                            initBlock :: loadBlocks
                        LabelBlock ([
                            (pl "chk", seqList [
                                Instr(movRegMemDisp8 Reg.RAX Reg.RBP 24y)
                                Instr(X64.movImm64 Reg.RCX (uint64 func.Params))
                                Br(Cond.CLess(Reg.RAX, Reg.RCX), pl "slow", pl "fast")
                            ])
                            (pl "fast", seqList [
                                yield! [0 .. func.Params - 1] |> List.map loadParam
                                Goto (pl "done")
                            ])
                        ] @ slowBlocks @ [(pl "done", Nil)])
            let body =
                try compile ctx builtins func.Body
                with ex -> failwithf "Error compiling function '%s' with %d params: %s" func.Name func.Params ex.Message
            (func.Name, seqList [prologue; loadParams; body]))
    let mainCtx = {
        FreeRegs = allocatableRegs
        VRegLoc = System.Collections.Generic.Dictionary()
        StackOffset = -24
        IsMainEntry = true
        AllocatedCallerSaved = System.Collections.Generic.HashSet()
    }
    let argReg = if isWindows then Reg.RCX else Reg.RDI
    let mainPrologue = seqList [
        Instr(X64.push Reg.RBP)
        Instr(X64.movRegReg Reg.RBP Reg.RSP)
        Instr(X64.push Reg.R12)
        Instr(X64.push Reg.R13)
        Instr(X64.push Reg.R14)
        Instr(X64.subImm32 Reg.RSP 4096)
        Instr(X64.movRegReg Reg.R13 argReg)
        Instr(movRegMemDisp8 Reg.R12 Reg.R13 0y)
        Instr(movRegMemDisp8 Reg.R14 Reg.R13 48y)
    ]
    let mainBody = compile mainCtx builtins prog.Main
    let full = LabelBlock (
        ("main", seqList [mainPrologue; mainBody]) :: funcBlocks
    )
    let cfg = Js.Asm.StructuredAsm.lowerToCfg "main" Map.empty full
    let (code, _, labelOffsets) = Js.Asm.StructuredAsm.emitWithAddrPatches backend cfg
    (code, labelOffsets)
