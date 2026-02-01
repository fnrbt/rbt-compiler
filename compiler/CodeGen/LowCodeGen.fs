/// Code generator for Low IR
module Js.IR.LowCodeGen

open Js.IR.Types
open Js.IR.LowIR
open Js.Asm.Encoding
open Js.Asm.StructuredAsm
open Js.Asm.BackendInterface
open Js.Asm.X64Codec

// Re-export CallAddr from StructuredAsm for direct calls
// CallAddr is already available via open Js.Asm.StructuredAsm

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
}

let private isWindows = System.Runtime.InteropServices.RuntimeInformation.IsOSPlatform(System.Runtime.InteropServices.OSPlatform.Windows)

/// Available registers for allocation (platform-specific)
/// Windows volatile: RAX, RCX, RDX, R8, R9, R10, R11
/// Linux volatile:   + RSI, RDI
/// We reserve:
///   RAX - results and scratch in binary ops
///   R12 - allocation pointer (callee-saved, pinned)
let allocatableRegs =
    if isWindows then
        [Reg.R8; Reg.R9; Reg.R10; Reg.R11; Reg.RDX]
    else
        [Reg.R8; Reg.R9; Reg.R10; Reg.R11; Reg.RDX; Reg.RSI; Reg.RDI]

/// Allocation pointer register (pinned)
let allocPtrReg = Reg.R12

/// Runtime context pointer register (pinned)
/// Points to RuntimeContext with shape table, IC data, GC state, etc.
/// Using R13 (callee-saved) for fast access instead of stack slot
let contextPtrReg = Reg.R13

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
let mutable usePolymorphicIC = true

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
        match ctx.VRegLoc.[vr] with
        | InReg reg ->
            if reg = Reg.RAX then Nil
            else Instr(X64.movRegReg Reg.RAX reg)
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
        match ctx.VRegLoc.[vr] with
        | InReg reg ->
            if reg = dest then Nil
            else Instr(X64.movRegReg dest reg)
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
            Instr(X64.subImm32 Reg.RSP (paramSlotsSize + 256))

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
let rec compile (ctx: AllocCtx) (expr: Expr) : S =
    match expr with
    | LetAtom(vr, atom, body) ->
        let loc = allocate ctx vr
        seqList [
            loadAtom ctx atom
            storeTo ctx loc
            compile ctx body
        ]

    | LetPrim(vr, primop, args, body) ->
        let loc = allocate ctx vr
        let code = match primop, args with
                   // Sized arithmetic operations
                   | LowOp(IAdd _), [a; b] ->
                       seqList [
                           loadAtomTo ctx a Reg.RAX
                           loadAtomTo ctx b Reg.RCX
                           Instr(X64.addRegReg Reg.RAX Reg.RCX)
                       ]
                   | LowOp(ISub _), [a; b] ->
                       seqList [
                           loadAtomTo ctx a Reg.RAX
                           loadAtomTo ctx b Reg.RCX
                           Instr(subRegReg Reg.RAX Reg.RCX)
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
                   // Bitwise operations
                   | LowOp(IAnd _), [a; b] ->
                       seqList [
                           loadAtomTo ctx a Reg.RAX
                           loadAtomTo ctx b Reg.RCX
                           Instr [| 0x48uy; 0x21uy; 0xC8uy |]  // and rax, rcx
                       ]
                   | LowOp(IOr _), [a; b] ->
                       seqList [
                           loadAtomTo ctx a Reg.RAX
                           loadAtomTo ctx b Reg.RCX
                           Instr [| 0x48uy; 0x09uy; 0xC8uy |]  // or rax, rcx
                       ]
                   | LowOp(IXor _), [a; b] ->
                       seqList [
                           loadAtomTo ctx a Reg.RAX
                           loadAtomTo ctx b Reg.RCX
                           Instr [| 0x48uy; 0x31uy; 0xC8uy |]  // xor rax, rcx
                       ]
                   | LowOp(IShl _), [a; b] ->
                       seqList [
                           loadAtomTo ctx a Reg.RAX
                           loadAtomTo ctx b Reg.RCX
                           Instr [| 0x48uy; 0xD3uy; 0xE0uy |]  // shl rax, cl
                       ]
                   | LowOp(IShr _), [a; b] ->
                       seqList [
                           loadAtomTo ctx a Reg.RAX
                           loadAtomTo ctx b Reg.RCX
                           Instr [| 0x48uy; 0xD3uy; 0xE8uy |]  // shr rax, cl
                       ]
                   // Comparison operations
                   | LowOp(ICmp(_, cmpOp)), [a; b] ->
                       let setcc = match cmpOp with
                                   | Eq -> [| 0x0Fuy; 0x94uy; 0xC0uy |]  // sete al
                                   | Ne -> [| 0x0Fuy; 0x95uy; 0xC0uy |]  // setne al
                                   | Lt -> [| 0x0Fuy; 0x9Cuy; 0xC0uy |]  // setl al
                                   | Le -> [| 0x0Fuy; 0x9Euy; 0xC0uy |]  // setle al
                                   | Gt -> [| 0x0Fuy; 0x9Fuy; 0xC0uy |]  // setg al
                                   | Ge -> [| 0x0Fuy; 0x9Duy; 0xC0uy |]  // setge al
                       seqList [
                           loadAtomTo ctx a Reg.RAX
                           loadAtomTo ctx b Reg.RCX
                           Instr(X64.cmpRegReg Reg.RAX Reg.RCX)
                           Instr setcc
                           Instr(movzxRegByte Reg.RAX Reg.RAX)
                       ]
                   // CPU-level intrinsics
                   | LowIntrinsic(MemRead64), [ptr; offset] ->
                       seqList [
                           loadAtomTo ctx ptr Reg.RAX
                           loadAtomTo ctx offset Reg.RCX
                           Instr(X64.addRegReg Reg.RAX Reg.RCX)
                           Instr(movRegMem Reg.RAX Reg.RAX)
                       ]
                   | LowIntrinsic(MemWrite64), [ptr; offset; value] ->
                       seqList [
                           loadAtomTo ctx ptr Reg.RAX
                           loadAtomTo ctx offset Reg.RCX
                           loadAtomTo ctx value Reg.RDX
                           Instr(X64.addRegReg Reg.RAX Reg.RCX)
                           Instr(movMemReg Reg.RAX Reg.RDX)
                           Instr(X64.movImm64 Reg.RAX 0UL)
                       ]
                   | LowIntrinsic(MemBarrier), [] ->
                       Instr [| 0x0Fuy; 0xAEuy; 0xF0uy |]  // mfence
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
                           Instr [| 0x48uy; 0xC1uy; 0xE1uy; 0x03uy |]  // shl rcx, 3
                           Instr(X64.movRegReg Reg.RAX Reg.RSP)
                           Instr [| 0x48uy; 0x29uy; 0xCCuy |]  // sub rsp, rcx
                       ]
                   | LowBuiltin("ArrayGet"), [arr; idx] ->
                       seqList [
                           loadAtomTo ctx arr Reg.RAX
                           loadAtomTo ctx idx Reg.RCX
                           Instr [| 0x48uy; 0xC1uy; 0xE1uy; 0x03uy |]  // shl rcx, 3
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
                       // Return current R12 value in RAX
                       Instr(X64.movRegReg Reg.RAX allocPtrReg)

                   | LowBuiltin("AllocPtrSet"), [newValue] ->
                       seqList [
                           // Set R12 to new value, return old value in RAX
                           loadAtomTo ctx newValue Reg.RAX
                           Instr(X64.movRegReg allocPtrReg Reg.RAX)
                       ]

                   // JS semantics operations - call runtime helpers
                   | LowJsOp(jsOp), args ->
                       // For now, just fail - JS ops need runtime support
                       failwithf "JsOp %A not yet implemented in LowCodeGen" jsOp
                   | _ -> failwithf "Invalid primop: %A with %d args" primop (List.length args)

        seqList [
            code
            storeTo ctx loc
            compile ctx body
        ]

    | Return(atom) ->
        if ctx.IsMainEntry then
            // Main entry point: save R12 to context, restore callee-saved regs
            seqList [
                loadAtom ctx atom
                // Save result in RCX temporarily
                Instr(X64.movRegReg Reg.RCX Reg.RAX)
                // Store R12 (alloc ptr) back to context: [R13+0] = R12
                Instr(movMemDisp8Reg Reg.R13 0y Reg.R12)  // Use disp8 since R13 without disp is RIP-relative
                // Restore result to RAX
                Instr(X64.movRegReg Reg.RAX Reg.RCX)
                // Epilogue: restore stack and callee-saved registers
                Instr(X64.addImm32 Reg.RSP 248)
                Instr(X64.pop Reg.R13)
                Instr(X64.pop Reg.R12)
                Instr(X64.pop Reg.RBP)
                Ret
            ]
        else
            // Internal function: standard epilogue (R12, R13 preserved by convention)
            seqList [
                loadAtom ctx atom
                Instr(X64.movRegReg Reg.RSP Reg.RBP)
                Instr(X64.pop Reg.RBP)
                Ret
            ]

    | Throw(contLabel, value) ->
        // Two-continuation exception: load value and jump to exception continuation
        // The continuation expects the value in RAX (same as return value convention)
        seqList [
            loadAtom ctx value
            Js.Asm.StructuredAsm.Goto contLabel
        ]

    | PushCatchFrame(ctxAddr, handlerLabel, body, afterBody) ->
        // Push a catch frame onto the exception handler chain
        // Frame layout on stack (24 bytes):
        //   [RSP+0]  = Previous handler (from ctx.ExceptionHandlerChain)
        //   [RSP+8]  = Handler address (address of handlerLabel)
        //   [RSP+16] = Saved RBP
        // ctx is in R13, so we access [R13 + 112] for handler chain
        let exnChainOffset = 112  // ContextOffsets.ExceptionHandlerChain
        LabelBlock [
            ("catch_push", seqList [
                // Allocate catch frame on stack (24 bytes)
                Instr(X64.subImm32 Reg.RSP 24)
                // Load previous handler: RDX = [R13 + 112]
                loadContextField Reg.RDX exnChainOffset
                // Store previous handler to frame: [RSP] = RDX
                Instr(movMemReg Reg.RSP Reg.RDX)
                // Store saved RBP to frame: [RSP+16] = RBP
                Instr(movMemDisp8Reg Reg.RSP 16y Reg.RBP)
                // Update handler chain: [R13 + 112] = RSP
                storeContextField exnChainOffset Reg.RSP
                // Fall through to body (handler address will be resolved by assembler)
                Js.Asm.StructuredAsm.Goto "catch_body"
            ])
            ("catch_body", seqList [
                compile ctx body  // Body may throw or complete normally
            ])
            ("catch_pop", seqList [
                // Pop catch frame (normal completion)
                // Load previous handler: RDX = [RSP]
                Instr(movRegMem Reg.RDX Reg.RSP)
                // Restore handler chain: [R13 + 112] = RDX
                storeContextField exnChainOffset Reg.RDX
                // Deallocate frame
                Instr(X64.addImm32 Reg.RSP 24)
                // Continue with after body
                Js.Asm.StructuredAsm.Goto "catch_after"
            ])
            (handlerLabel, seqList [
                // Exception handler entry point
                // Value is in RAX, frame is still on stack
                // Pop frame and continue with handler code
                Instr(movRegMem Reg.RDX Reg.RSP)
                storeContextField exnChainOffset Reg.RDX
                Instr(X64.addImm32 Reg.RSP 24)
                // RAX still has exception value
                // Now execute afterBody (which handles the exception)
                compile ctx afterBody
            ])
            ("catch_after", compile ctx afterBody)
        ]

    | ThrowWithUnwind(ctxAddr, value) ->
        // Throw with stack unwinding through handler chain
        // ctx is in R13, handler chain at [R13 + 112]
        // 1. Load handler chain from ctx
        // 2. If null, abort (uncaught exception)
        // 3. Load handler address and saved RBP
        // 4. Restore RBP and jump to handler
        let exnChainOffset = 112
        LabelBlock [
            ("throw_start", seqList [
                // Load value into RAX
                loadAtom ctx value
                // Save value
                Instr(X64.push Reg.RAX)
                // Load handler chain: RDX = [R13 + 112]
                loadContextField Reg.RDX exnChainOffset
                // Check if null (no handler) using test rdx, rdx
                Instr [| 0x48uy; 0x85uy; 0xD2uy |]  // test rdx, rdx
                Br(Cond.CZero Reg.RDX, "throw_abort", "throw_unwind")
            ])
            ("throw_unwind", seqList [
                // Handler frame at RDX:
                //   [RDX+0]  = Previous handler
                //   [RDX+8]  = Handler address
                //   [RDX+16] = Saved RBP
                // Load handler address into R8
                Instr(movRegMemDisp8 Reg.R8 Reg.RDX 8y)
                // Load saved RBP into RBP
                Instr(movRegMemDisp8 Reg.RBP Reg.RDX 16y)
                // Load previous handler for ctx update
                Instr(movRegMem Reg.R9 Reg.RDX)
                // Update ctx handler chain: [R13 + 112] = previous
                storeContextField exnChainOffset Reg.R9
                // Restore value to RAX
                Instr(X64.pop Reg.RAX)
                // Set RSP to frame location (where handler expects it)
                Instr(X64.movRegReg Reg.RSP Reg.RDX)
                // Jump to handler (indirect through R8)
                Instr [| 0x41uy; 0xFFuy; 0xE0uy |]  // jmp r8
            ])
            ("throw_abort", seqList [
                // No handler - halt with error
                Instr(X64.pop Reg.RAX)  // Restore value (error code)
                // For now, just return the value (caller handles uncaught)
                Instr(X64.movRegReg Reg.RSP Reg.RBP)
                Instr(X64.pop Reg.RBP)
                Ret
            ])
        ]

    | Case(cond, thenBranch, elseBranch) ->
        // Each branch needs its own allocation context (deep copy)
        let thenCtx = {
            FreeRegs = List.ofSeq ctx.FreeRegs  // Copy the list
            VRegLoc = System.Collections.Generic.Dictionary(ctx.VRegLoc)
            StackOffset = ctx.StackOffset
            IsMainEntry = ctx.IsMainEntry  // Inherit from parent
        }
        let elseCtx = {
            FreeRegs = List.ofSeq ctx.FreeRegs  // Copy the list
            VRegLoc = System.Collections.Generic.Dictionary(ctx.VRegLoc)
            StackOffset = ctx.StackOffset
            IsMainEntry = ctx.IsMainEntry  // Inherit from parent
        }
        // Load condition into RAX, test if zero (false), branch to else
        // Otherwise (non-zero/true), fall through or jump to then
        LabelBlock [
            ("if_check", seqList [
                loadAtom ctx cond
                // If RAX == 0 (false), goto else, otherwise goto then
                Br(Cond.CZero Reg.RAX, "if_else", "if_then")
            ])
            ("if_then", compile thenCtx thenBranch)    // Ends in Return
            ("if_else", compile elseCtx elseBranch)    // Ends in Return
        ]

    | Call(vr, funcName, args, body) ->
        let loc = allocate ctx vr
        // Simple calling convention: pass arguments on stack, result in RAX
        // For now: push args right-to-left, call function label, pop args

        // Save caller-saved registers that are currently allocated
        // R8-R11, RDX are caller-saved (volatile) on Windows x64
        let callerSavedRegs = [Reg.R8; Reg.R9; Reg.R10; Reg.R11; Reg.RDX]
        let allocatedCallerSaved =
            ctx.VRegLoc
            |> Seq.choose (fun kv ->
                match kv.Value with
                | InReg reg when List.contains reg callerSavedRegs -> Some reg
                | _ -> None)
            |> Seq.distinct
            |> Seq.toList

        let saveRegs =
            allocatedCallerSaved |> List.map (fun reg -> Instr(X64.push reg)) |> seqList

        let restoreRegs =
            allocatedCallerSaved |> List.rev |> List.map (fun reg -> Instr(X64.pop reg)) |> seqList

        let pushArgs =
            args |> List.rev |> List.map (fun arg ->
                seqList [
                    loadAtomTo ctx arg Reg.RCX
                    Instr(X64.push Reg.RCX)
                ])
            |> seqList

        let popArgs =
            if args.Length > 0 then
                // Adjust stack: add rsp, (argCount * 8)
                Instr(X64.addImm32 Reg.RSP (args.Length * 8))
            else
                Nil

        seqList [
            saveRegs      // Save caller-saved registers
            pushArgs
            CallLabel funcName  // Call internal function by label
            popArgs
            restoreRegs   // Restore caller-saved registers
            storeTo ctx loc
            compile ctx body
        ]

    | CallIndirect(vr, addr, args, body) ->
        let loc = allocate ctx vr
        // Windows x64 calling convention for indirect calls:
        // - First 4 args in RCX, RDX, R8, R9
        // - Additional args on stack
        // - Result in RAX
        // For simplicity, we use stack-based calling like direct calls

        // Push args right-to-left onto stack
        let pushArgs =
            args |> List.rev |> List.map (fun arg ->
                seqList [
                    loadAtomTo ctx arg Reg.RCX
                    Instr(X64.push Reg.RCX)
                ])
            |> seqList

        let popArgs =
            if args.Length > 0 then
                Instr(X64.addImm32 Reg.RSP (args.Length * 8))
            else
                Nil

        seqList [
            pushArgs
            // Load function address into RAX
            loadAtom ctx addr
            // Call through RAX: call rax (FF D0)
            Instr [| 0xFFuy; 0xD0uy |]
            popArgs
            storeTo ctx loc
            compile ctx body
        ]

    | CallDirect(vr, addr, args, body) ->
        let loc = allocate ctx vr
        // Direct call to absolute address
        // Uses Windows x64 calling convention: RCX, RDX, R8, R9 for first 4 args

        let argRegs = [Reg.RCX; Reg.RDX; Reg.R8; Reg.R9]

        // Load first 4 args into registers
        let loadRegArgs =
            args
            |> List.truncate 4
            |> List.mapi (fun i arg -> loadAtomTo ctx arg argRegs.[i])
            |> seqList

        // Push remaining args (if any) right-to-left
        let stackArgs = if args.Length > 4 then args |> List.skip 4 else []
        let pushStackArgs =
            stackArgs |> List.rev |> List.map (fun arg ->
                seqList [
                    loadAtomTo ctx arg Reg.RAX
                    Instr(X64.push Reg.RAX)
                ])
            |> seqList

        let popStackArgs =
            if stackArgs.Length > 0 then
                Instr(X64.addImm32 Reg.RSP (stackArgs.Length * 8))
            else
                Nil

        // Allocate shadow space (32 bytes required by Windows x64 ABI)
        let allocShadow = Instr(X64.subImm32 Reg.RSP 32)
        let freeShadow = Instr(X64.addImm32 Reg.RSP 32)

        seqList [
            pushStackArgs
            allocShadow
            loadRegArgs
            CallAddr addr
            freeShadow
            popStackArgs
            storeTo ctx loc
            compile ctx body
        ]

    | JsCall(vr, funcName, thisArg, args, body) ->
        // JavaScript calling convention:
        // Stack layout before call: [args...] [argCount] [this] <-- top
        // After call pushes return address: [args...] [argCount] [this] [retAddr]
        // After callee pushes RBP: [args...] [argCount] [this] [retAddr] [savedRBP]
        //
        // Callee can access:
        //   this    at [RBP + 16]
        //   argCount at [RBP + 24]
        //   args[0] at [RBP + 32]
        //   args[1] at [RBP + 40]
        //   etc.
        let loc = allocate ctx vr
        let argCount = List.length args

        // Push args right-to-left
        let pushArgs =
            args |> List.rev |> List.map (fun arg ->
                seqList [
                    loadAtomTo ctx arg Reg.RAX
                    Instr(X64.push Reg.RAX)
                ])
            |> seqList

        // Push argCount
        let pushArgCount =
            seqList [
                Instr(X64.movImm64 Reg.RAX (uint64 argCount))
                Instr(X64.push Reg.RAX)
            ]

        // Push this
        let pushThis =
            seqList [
                loadAtomTo ctx thisArg Reg.RAX
                Instr(X64.push Reg.RAX)
            ]

        // Total stack used: (args + 2) * 8 bytes (args + argCount + this)
        let stackUsed = (argCount + 2) * 8
        let popArgs =
            if stackUsed > 0 then
                Instr(X64.addImm32 Reg.RSP stackUsed)
            else
                Nil

        seqList [
            pushArgs
            pushArgCount
            pushThis
            CallLabel funcName
            popArgs
            storeTo ctx loc
            compile ctx body
        ]

    | JsCallIndirect(vr, addr, thisArg, args, body) ->
        // JavaScript indirect calling convention (same stack layout as JsCall)
        // Used for calling closures/function pointers
        let loc = allocate ctx vr
        let argCount = List.length args

        // Push args right-to-left
        let pushArgs =
            args |> List.rev |> List.map (fun arg ->
                seqList [
                    loadAtomTo ctx arg Reg.RAX
                    Instr(X64.push Reg.RAX)
                ])
            |> seqList

        // Push argCount
        let pushArgCount =
            seqList [
                Instr(X64.movImm64 Reg.RAX (uint64 argCount))
                Instr(X64.push Reg.RAX)
            ]

        // Push this
        let pushThis =
            seqList [
                loadAtomTo ctx thisArg Reg.RAX
                Instr(X64.push Reg.RAX)
            ]

        // Total stack used: (args + 2) * 8 bytes (args + argCount + this)
        let stackUsed = (argCount + 2) * 8
        let popArgs =
            if stackUsed > 0 then
                Instr(X64.addImm32 Reg.RSP stackUsed)
            else
                Nil

        seqList [
            pushArgs
            pushArgCount
            pushThis
            // Load function address into RCX (avoid RAX which has this)
            loadAtomTo ctx addr Reg.RCX
            // Call through RCX: call rcx (FF D1)
            Instr [| 0xFFuy; 0xD1uy |]
            popArgs
            storeTo ctx loc
            compile ctx body
        ]

    | LetAllocPtr(vr, body) ->
        // vr aliases R12 - map VReg directly to R12, no mov needed
        ctx.VRegLoc.[vr] <- InReg allocPtrReg
        compile ctx body

    | SetAllocPtr(value, body) ->
        // mov R12, value
        seqList [
            loadAtomTo ctx value allocPtrReg
            compile ctx body
        ]

    | LetLoad(vr, width, ptr, body) ->
        let loc = allocate ctx vr
        seqList [
            loadAtomTo ctx ptr Reg.RAX
            (match width with
             | W8 ->
                 // movzx rax, byte [rax] - zero-extend byte to 64-bit
                 Instr [| 0x48uy; 0x0Fuy; 0xB6uy; 0x00uy |]
             | W32 ->
                 // mov eax, [rax] - implicit zero-extend to 64-bit
                 Instr [| 0x8Buy; 0x00uy |]
             | W64 ->
                 // mov rax, [rax]
                 Instr(movRegMem Reg.RAX Reg.RAX))
            storeTo ctx loc
            compile ctx body
        ]

    | Store(width, ptr, value, body) ->
        seqList [
            loadAtomTo ctx ptr Reg.RAX
            loadAtomTo ctx value Reg.RCX
            (match width with
             | W8 ->
                 // mov [rax], cl
                 Instr [| 0x88uy; 0x08uy |]
             | W32 ->
                 // mov [rax], ecx
                 Instr [| 0x89uy; 0x08uy |]
             | W64 ->
                 // mov [rax], rcx
                 Instr(movMemReg Reg.RAX Reg.RCX))
            compile ctx body
        ]

    | LetPtrAdd(vr, ptr, offset, body) ->
        let loc = allocate ctx vr
        seqList [
            loadAtomTo ctx ptr Reg.RAX
            loadAtomTo ctx offset Reg.RCX
            Instr(X64.addRegReg Reg.RAX Reg.RCX)
            storeTo ctx loc
            compile ctx body
        ]

    | LetFuncAddr(vr, funcName, body) ->
        // LEA reg, [RIP + funcName] - get function address
        let loc = allocate ctx vr
        seqList [
            // Use RAX for the LEA, then store to final location
            Js.Asm.StructuredAsm.LeaLabel(Reg.RAX, funcName)
            storeTo ctx loc
            compile ctx body
        ]

    | LetThis(vr, body) ->
        // Load 'this' from stack frame
        // JS calling convention: [args...][argCount][this][retAddr][savedRBP]
        // After prologue: RBP points to saved RBP, so this is at [RBP+16]
        let loc = allocate ctx vr
        seqList [
            // mov RAX, [RBP+16]
            Instr [| 0x48uy; 0x8Buy; 0x45uy; 0x10uy |]  // mov rax, [rbp+16]
            storeTo ctx loc
            compile ctx body
        ]

    | LetICGet(vr, obj, propHash, icDataAddr, body) ->
        let loc = allocate ctx vr

        if not usePolymorphicIC then
            // Monomorphic IC (legacy)
            // IC data layout at icDataAddr:
            //   [0:8]  = cached shape pointer (0 if uninitialized)
            //   [8:4]  = cached byte offset (int32)
            LabelBlock [
                ("ic_start", seqList [
                    loadAtom ctx obj
                    Instr(X64.push Reg.RAX)
                    // Clear tag bit: and rax, -2
                    Instr [| 0x48uy; 0x25uy; 0xFEuy; 0xFFuy; 0xFFuy; 0xFFuy |]
                    // Load 32-bit shape from object: ECX = [RAX]
                    Instr [| 0x8Buy; 0x08uy |]
                    // Load cached shape from IC data
                    Instr(X64.movImm64 Reg.RDX (uint64 icDataAddr))
                    Instr [| 0x8Buy; 0x12uy |]
                    Br(Cond.CNotEqual(Reg.RCX, Reg.RDX), "ic_miss", "ic_hit")
                ])
                ("ic_hit", seqList [
                    Instr(X64.pop Reg.RAX)
                    Instr [| 0x48uy; 0x25uy; 0xFEuy; 0xFFuy; 0xFFuy; 0xFFuy |]
                    Instr(X64.movImm64 Reg.R8 (uint64 (icDataAddr + 8L)))
                    Instr [| 0x45uy; 0x8Buy; 0x00uy |]
                    Instr [| 0x4Auy; 0x63uy; 0x04uy; 0x00uy |]
                    storeTo ctx loc
                    Js.Asm.StructuredAsm.Goto "ic_done"
                ])
                ("ic_miss", seqList [
                    Instr(X64.pop Reg.RCX)
                    Instr(X64.movImm64 Reg.RDX (uint64 propHash))
                    Instr(X64.movImm64 Reg.R8 (uint64 icDataAddr))
                    Instr(X64.subImm32 Reg.RSP 32)
                    if icSlowPathAddr <> 0L then CallAddr icSlowPathAddr
                    else Instr(X64.movImm64 Reg.RAX 0UL)
                    Instr(X64.addImm32 Reg.RSP 32)
                    storeTo ctx loc
                    Js.Asm.StructuredAsm.Goto "ic_done"
                ])
                ("ic_done", compile ctx body)
            ]
        else
            // Polymorphic IC
            // IC data layout at icDataAddr:
            //   [0:4]  = entryCount (int32)
            //   [4:4]  = state (int32)
            //   [8:16] = entry0: [shapeId:8][byteOffset:4][pad:4]
            //   [24:16] = entry1
            //   [40:16] = entry2
            //   [56:16] = entry3
            //
            // Fast path: linear scan of entries
            // RCX = object shape (32-bit, zero-extended)
            // RAX = untagged object pointer (saved on stack for miss)
            // R8 = IC data address
            // RDX = scratch for comparison/loading

            LabelBlock [
                ("pic_start", seqList [
                    // Load object pointer into RAX
                    loadAtom ctx obj
                    // Save tagged object to stack for slow path
                    Instr(X64.push Reg.RAX)
                    // Clear tag bit: and rax, -2
                    Instr [| 0x48uy; 0x25uy; 0xFEuy; 0xFFuy; 0xFFuy; 0xFFuy |]
                    // Load 32-bit shape from object: ECX = [RAX] (zero-extends to RCX)
                    Instr [| 0x8Buy; 0x08uy |]
                    // Load IC data base address into R8
                    Instr(X64.movImm64 Reg.R8 (uint64 icDataAddr))
                    // Load entry count into R9d: R9d = [R8] (32-bit)
                    Instr [| 0x45uy; 0x8Buy; 0x08uy |]  // mov r9d, [r8]
                    // Jump to check entry 0
                    Js.Asm.StructuredAsm.Goto "pic_check0"
                ])

                // Check entry 0 (offset 8)
                ("pic_check0", seqList [
                    // Load entry0.shapeId (32-bit from [R8+8]): EDX = [R8+8]
                    Instr [| 0x41uy; 0x8Buy; 0x50uy; 0x08uy |]  // mov edx, [r8+8]
                    // Compare with object shape
                    Instr(X64.cmpRegReg Reg.RCX Reg.RDX)
                    Br(Cond.CEqual(Reg.RCX, Reg.RDX), "pic_hit0", "pic_check1")
                ])
                ("pic_hit0", seqList [
                    Instr(X64.pop Reg.RAX)
                    Instr [| 0x48uy; 0x25uy; 0xFEuy; 0xFFuy; 0xFFuy; 0xFFuy |]
                    // Load byte offset from entry0 (offset 16): R11d = [R8+16]
                    Instr [| 0x45uy; 0x8Buy; 0x58uy; 0x10uy |]  // mov r11d, [r8+16]
                    // Load property with sign-extend: movsxd rax, dword [rax + r11]
                    Instr [| 0x4Auy; 0x63uy; 0x04uy; 0x18uy |]  // movsxd rax, [rax+r11]
                    storeTo ctx loc
                    Js.Asm.StructuredAsm.Goto "pic_done"
                ])

                // Check entry 1 (offset 24)
                ("pic_check1", seqList [
                    // Skip if entryCount < 2
                    Instr(X64.movImm64 Reg.RDX 2UL)
                    Instr(X64.cmpRegReg Reg.R9 Reg.RDX)
                    Br(Cond.CLess(Reg.R9, Reg.RDX), "pic_miss", "pic_check1_load")
                ])
                ("pic_check1_load", seqList [
                    // Load entry1.shapeId (32-bit from [R8+24])
                    Instr [| 0x41uy; 0x8Buy; 0x50uy; 0x18uy |]  // mov edx, [r8+24]
                    Instr(X64.cmpRegReg Reg.RCX Reg.RDX)
                    Br(Cond.CEqual(Reg.RCX, Reg.RDX), "pic_hit1", "pic_check2")
                ])
                ("pic_hit1", seqList [
                    Instr(X64.pop Reg.RAX)
                    Instr [| 0x48uy; 0x25uy; 0xFEuy; 0xFFuy; 0xFFuy; 0xFFuy |]
                    // Load byte offset from entry1 (offset 32): R11d = [R8+32]
                    Instr [| 0x45uy; 0x8Buy; 0x58uy; 0x20uy |]  // mov r11d, [r8+32]
                    Instr [| 0x4Auy; 0x63uy; 0x04uy; 0x18uy |]
                    storeTo ctx loc
                    Js.Asm.StructuredAsm.Goto "pic_done"
                ])

                // Check entry 2 (offset 40)
                ("pic_check2", seqList [
                    Instr(X64.movImm64 Reg.RDX 3UL)
                    Instr(X64.cmpRegReg Reg.R9 Reg.RDX)
                    Br(Cond.CLess(Reg.R9, Reg.RDX), "pic_miss", "pic_check2_load")
                ])
                ("pic_check2_load", seqList [
                    // Load entry2.shapeId (32-bit from [R8+40])
                    Instr [| 0x41uy; 0x8Buy; 0x50uy; 0x28uy |]  // mov edx, [r8+40]
                    Instr(X64.cmpRegReg Reg.RCX Reg.RDX)
                    Br(Cond.CEqual(Reg.RCX, Reg.RDX), "pic_hit2", "pic_check3")
                ])
                ("pic_hit2", seqList [
                    Instr(X64.pop Reg.RAX)
                    Instr [| 0x48uy; 0x25uy; 0xFEuy; 0xFFuy; 0xFFuy; 0xFFuy |]
                    // Load byte offset from entry2 (offset 48): R11d = [R8+48]
                    Instr [| 0x45uy; 0x8Buy; 0x58uy; 0x30uy |]  // mov r11d, [r8+48]
                    Instr [| 0x4Auy; 0x63uy; 0x04uy; 0x18uy |]
                    storeTo ctx loc
                    Js.Asm.StructuredAsm.Goto "pic_done"
                ])

                // Check entry 3 (offset 56)
                ("pic_check3", seqList [
                    Instr(X64.movImm64 Reg.RDX 4UL)
                    Instr(X64.cmpRegReg Reg.R9 Reg.RDX)
                    Br(Cond.CLess(Reg.R9, Reg.RDX), "pic_miss", "pic_check3_load")
                ])
                ("pic_check3_load", seqList [
                    // Load entry3.shapeId (32-bit from [R8+56])
                    Instr [| 0x41uy; 0x8Buy; 0x50uy; 0x38uy |]  // mov edx, [r8+56]
                    Instr(X64.cmpRegReg Reg.RCX Reg.RDX)
                    Br(Cond.CEqual(Reg.RCX, Reg.RDX), "pic_hit3", "pic_miss")
                ])
                ("pic_hit3", seqList [
                    Instr(X64.pop Reg.RAX)
                    Instr [| 0x48uy; 0x25uy; 0xFEuy; 0xFFuy; 0xFFuy; 0xFFuy |]
                    // Load byte offset from entry3 (offset 64): R11d = [R8+64]
                    Instr [| 0x45uy; 0x8Buy; 0x58uy; 0x40uy |]  // mov r11d, [r8+64]
                    Instr [| 0x4Auy; 0x63uy; 0x04uy; 0x18uy |]
                    storeTo ctx loc
                    Js.Asm.StructuredAsm.Goto "pic_done"
                ])

                // Miss: call slow path
                ("pic_miss", seqList [
                    // Pop saved object into RCX (first arg)
                    Instr(X64.pop Reg.RCX)
                    // Load propHash into RDX (second arg)
                    Instr(X64.movImm64 Reg.RDX (uint64 propHash))
                    // Load icDataAddr into R8 (third arg)
                    Instr(X64.movImm64 Reg.R8 (uint64 icDataAddr))
                    // Allocate shadow space
                    Instr(X64.subImm32 Reg.RSP 32)
                    // Call polymorphic slow path
                    if polyICSlowPathAddr <> 0L then CallAddr polyICSlowPathAddr
                    elif icSlowPathAddr <> 0L then CallAddr icSlowPathAddr
                    else Instr(X64.movImm64 Reg.RAX 0UL)
                    // Free shadow space
                    Instr(X64.addImm32 Reg.RSP 32)
                    storeTo ctx loc
                    Js.Asm.StructuredAsm.Goto "pic_done"
                ])

                ("pic_done", compile ctx body)
            ]

    // JS structural operations - for now, emit placeholder/TODO
    // These will need proper runtime support
    | LetJsPropGet(vr, obj, prop, body) ->
        let loc = allocate ctx vr
        // TODO: Call JS property get runtime helper
        // For now, just load 0 as placeholder
        seqList [
            Instr(X64.movImm64 Reg.RAX 0UL)  // Placeholder
            storeTo ctx loc
            compile ctx body
        ]

    | LetJsPropGetDyn(vr, obj, key, body) ->
        let loc = allocate ctx vr
        // TODO: Call JS dynamic property get runtime helper
        seqList [
            Instr(X64.movImm64 Reg.RAX 0UL)  // Placeholder
            storeTo ctx loc
            compile ctx body
        ]

    | LowIR.JsPropSet(obj, prop, value, body) ->
        // TODO: Call JS property set runtime helper
        seqList [
            compile ctx body
        ]

    | LowIR.JsPropSetDyn(obj, key, value, body) ->
        // TODO: Call JS dynamic property set runtime helper
        seqList [
            compile ctx body
        ]

    | LetJsArrayGet(vr, arr, idx, body) ->
        let loc = allocate ctx vr
        // TODO: Call JS array get runtime helper
        seqList [
            Instr(X64.movImm64 Reg.RAX 0UL)  // Placeholder
            storeTo ctx loc
            compile ctx body
        ]

    | LowIR.JsArraySet(arr, idx, value, body) ->
        // TODO: Call JS array set runtime helper
        seqList [
            compile ctx body
        ]

    | LetJsNewArray(vr, elems, body) ->
        let loc = allocate ctx vr
        // TODO: Call JS new array runtime helper
        seqList [
            Instr(X64.movImm64 Reg.RAX 0UL)  // Placeholder
            storeTo ctx loc
            compile ctx body
        ]

    | LetJsNewObject(vr, props, body) ->
        let loc = allocate ctx vr
        // TODO: Call JS new object runtime helper
        seqList [
            Instr(X64.movImm64 Reg.RAX 0UL)  // Placeholder
            storeTo ctx loc
            compile ctx body
        ]

    | Label(name, body) ->
        // Define a label and compile the body
        LabelBlock [(name, compile ctx body)]

    | LowIR.Goto(name) ->
        // Jump to a label
        Js.Asm.StructuredAsm.Goto name

    | Loop(loopVars, initValues, condition, body, after) ->
        // TODO: Implement loop construct (currently unused, replaced by Label/Goto)
        failwith "Loop construct not yet implemented"

/// Compile to executable bytes
/// Generated function signature: nativeint (heapStatePtr) -> int64
/// heapStatePtr points to: [0:8] = allocation pointer
let compileToBytes (backend: IBackend) (expr: Expr) : byte[] =
    let ctx = {
        // Windows x64 volatile registers only (safe to clobber without save/restore)
        // RAX (0) = result, RCX = scratch for binary ops
        // Allocatable: R8 (1), R9 (2), R10 (3), R11 (4), RDX (5)
        FreeRegs = allocatableRegs
        VRegLoc = System.Collections.Generic.Dictionary()
        StackOffset = -16  // Reserve space for heapStatePtr at -8
        IsMainEntry = true  // Main entry: handle R12 save/restore
    }

    let body = compile ctx expr

    // Argument register for heapStatePtr (first arg)
    let argReg = if isWindows then Reg.RCX else Reg.RDI

    let full = seqList [
        // Standard prologue
        Instr(X64.push Reg.RBP)
        Instr(X64.movRegReg Reg.RBP Reg.RSP)
        // Save callee-saved registers
        Instr(X64.push Reg.R12)  // Allocation pointer
        Instr(X64.push Reg.R13)  // Context pointer
        // Allocate stack frame (adjusted for extra push)
        Instr(X64.subImm32 Reg.RSP 248)
        // Store context pointer in R13 for fast access
        Instr(X64.movRegReg Reg.R13 argReg)
        // Load allocation pointer from context into R12
        // R12 = [R13 + 0] (ctx.AllocPtr is at offset 0)
        Instr(movRegMemDisp8 Reg.R12 Reg.R13 0y)  // Use disp8 form since R13 without disp is RIP-relative
        // Body
        body
    ]

    Js.Asm.StructuredAsm.compile backend "main" full

/// Compile to executable bytes with patches for direct calls
/// Generated function signature: nativeint (heapStatePtr) -> int64
let compileToBytesWithPatches (backend: IBackend) (expr: Expr) : byte[] * AddrPatch list =
    let ctx = {
        FreeRegs = allocatableRegs
        VRegLoc = System.Collections.Generic.Dictionary()
        StackOffset = -16
        IsMainEntry = true
    }

    let body = compile ctx expr

    let argReg = if isWindows then Reg.RCX else Reg.RDI

    let full = seqList [
        Instr(X64.push Reg.RBP)
        Instr(X64.movRegReg Reg.RBP Reg.RSP)
        Instr(X64.push Reg.R12)
        Instr(X64.push Reg.R13)
        Instr(X64.subImm32 Reg.RSP 248)
        // Store context pointer in R13
        Instr(X64.movRegReg Reg.R13 argReg)
        // Load allocation pointer from context into R12
        Instr(movRegMemDisp8 Reg.R12 Reg.R13 0y)  // Use disp8 form since R13 without disp is RIP-relative
        body
    ]

    Js.Asm.StructuredAsm.compileWithPatches backend "main" full

/// Compile a program with function definitions
let compileProgramToBytes (backend: IBackend) (prog: Program) : byte[] =
    // Compile each function as a labeled block
    let funcBlocks =
        prog.Functions |> List.map (fun func ->
            let ctx = {
                FreeRegs = allocatableRegs
                VRegLoc = System.Collections.Generic.Dictionary()
                StackOffset = -8
                IsMainEntry = false  // Internal function: R12 preserved by caller
            }

            // Function prologue
            let prologue = seqList [
                Instr(X64.push Reg.RBP)
                Instr(X64.movRegReg Reg.RBP Reg.RSP)
                Instr(X64.subImm32 Reg.RSP 256)
            ]

            // Load parameters from stack into vregs
            // Parameters are at [rbp+16], [rbp+24], [rbp+32], ... (after call pushed return address and rbp)
            let loadParams =
                [0 .. func.Params - 1] |> List.map (fun i ->
                    // Allocate vreg for parameter
                    let loc = allocate ctx i
                    // Load from stack: mov dest, [rbp + (16 + i*8)]
                    let offset = 16 + i * 8
                    let loadInstr =
                        match loc with
                        | InReg reg ->
                            // mov reg, [rbp + offset]
                            if offset <= 127 then
                                Instr(movRegMemDisp8 reg Reg.RBP (int8 offset))
                            else
                                Instr(movRegMemDisp32 reg Reg.RBP offset)
                        | Stack stackOffset ->
                            // Load to RAX then store to stack
                            seqList [
                                if offset <= 127 then
                                    Instr(movRegMemDisp8 Reg.RAX Reg.RBP (int8 offset))
                                else
                                    Instr(movRegMemDisp32 Reg.RAX Reg.RBP offset)
                                storeTo ctx (Stack stackOffset)
                            ]
                    loadInstr
                ) |> seqList

            // Function body
            let body = compile ctx func.Body
            (func.Name, seqList [prologue; loadParams; body]))

    // Compile main (with heap state setup)
    let mainCtx = {
        FreeRegs = allocatableRegs
        VRegLoc = System.Collections.Generic.Dictionary()
        StackOffset = -24  // Reserve space (adjusted for R13 push)
        IsMainEntry = true  // Main entry: handle R12/R13 save/restore
    }
    let argReg = if isWindows then Reg.RCX else Reg.RDI
    let mainPrologue = seqList [
        Instr(X64.push Reg.RBP)
        Instr(X64.movRegReg Reg.RBP Reg.RSP)
        // Save callee-saved registers
        Instr(X64.push Reg.R12)  // Allocation pointer
        Instr(X64.push Reg.R13)  // Context pointer
        Instr(X64.subImm32 Reg.RSP 248)
        // Store context pointer in R13 for fast access
        Instr(X64.movRegReg Reg.R13 argReg)
        // Load allocation pointer from context into R12
        Instr(movRegMemDisp8 Reg.R12 Reg.R13 0y)  // Use disp8 form since R13 without disp is RIP-relative
    ]
    let mainBody = compile mainCtx prog.Main

    // Assemble everything: main first, then functions
    let full = LabelBlock (
        ("main", seqList [mainPrologue; mainBody]) :: funcBlocks
    )

    for (name, _) in funcBlocks do
        printfn "  - %s" name

    Js.Asm.StructuredAsm.compile backend "main" full
