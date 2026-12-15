/// Bounded direct-x64 baseline lowering for the Wasm floating-point families.
///
/// This helper owns every instruction whose operands or result are f32/f64:
/// constants, unary and binary arithmetic, comparisons (producing an i32 0/1),
/// rounding, square root, min/max/copysign, every int<->float conversion
/// (with the trapping narrowing conversions), and the four reinterpretation
/// instructions.
///
/// Values live as raw IEEE bits in the shared 8-byte operand slots: f32 in the
/// low 32 bits (`loadRaw32`/`storeRaw32`), f64 in all 64 (`loadRaw`/
/// `storeRaw`). f32 arithmetic therefore moves through the 32-bit SSE forms
/// (MOVD/ADDSS) and f64 through the 64-bit forms (MOVQ/ADDSD), so an i32 high
/// half is never treated as a float and vice versa. The emitters only use the
/// general-purpose registers RAX/RCX/RDX/R11 and XMM0/XMM1 as scratch, and
/// never read or write the instance register.
///
/// Semantics follow the WebAssembly core specification and the checked
/// interpreter (WasmToIR) rather than the instruction names of the host:
/// comparisons are false on unordered inputs except `ne`, which is true;
/// narrowing conversions test NaN first (invalid conversion trap) and then the
/// exact signed/unsigned range (integer overflow trap) before the machine
/// conversion runs; `min`/`max` distinguish NaN, signed zeros and ordinary
/// equality; rounding uses SSE4.1 ROUNDSS/ROUNDSD exactly as the checked tier
/// does, with its SSE2 fallback for f32 floor.
///
/// The interface is frozen: `classify` reports the stack effect, `emit` applies
/// exactly that effect and returns false without touching the context for any
/// instruction this file does not own.
module WasmEngine.BaselineFloat

open System
open Js.Asm.BinaryWriter
open Js.Asm.Encoding
open Js.Asm.X64Codec
open WasmEngine.Ast
open WasmEngine.BaselineCore

// ============================================================================
// Branch encodings
// ============================================================================

/// A 6-byte Jcc rel32 with a placeholder displacement, patched by Chunk.Jump.
let private jcc (opcode: byte) : byte[] = [| 0x0Fuy; opcode; 0uy; 0uy; 0uy; 0uy |]

let private jmpEnc = [| 0xE9uy; 0uy; 0uy; 0uy; 0uy |]
let private jbEnc = jcc 0x82uy
let private jbeEnc = jcc 0x86uy
let private jaEnc = jcc 0x87uy
let private jaeEnc = jcc 0x83uy
let private jeEnc = jcc 0x84uy
let private jneEnc = jcc 0x85uy
let private jsEnc = jcc 0x88uy
let private jpEnc = jcc 0x8Auy
let private jlEnc = jcc 0x8Cuy
let private jleEnc = jcc 0x8Euy
let private jgEnc = jcc 0x8Fuy

// ============================================================================
// Classification
// ============================================================================

let private effect pops pushes result =
    ValueSome { Pops = pops; Pushes = pushes; Result = ValueSome result }

/// Stack effect of every instruction this file owns, or ValueNone. Used both
/// for the live walk and for dead-code scanning, so it must agree with `emit`.
let classify (instr: Instr) : OpInfo voption =
    match instr with
    | F32Const _ -> effect 0 1 F32
    | F64Const _ -> effect 0 1 F64
    | F32Abs | F32Neg | F32Ceil | F32Floor | F32Trunc | F32Nearest | F32Sqrt -> effect 1 1 F32
    | F64Abs | F64Neg | F64Ceil | F64Floor | F64Trunc | F64Nearest | F64Sqrt -> effect 1 1 F64
    | F32Add | F32Sub | F32Mul | F32Div | F32Min | F32Max | F32Copysign -> effect 2 1 F32
    | F64Add | F64Sub | F64Mul | F64Div | F64Min | F64Max | F64Copysign -> effect 2 1 F64
    | F32Eq | F32Ne | F32Lt | F32Gt | F32Le | F32Ge -> effect 2 1 I32
    | F64Eq | F64Ne | F64Lt | F64Gt | F64Le | F64Ge -> effect 2 1 I32
    | I32TruncF32S | I32TruncF32U | I32TruncF64S | I32TruncF64U -> effect 1 1 I32
    | I64TruncF32S | I64TruncF32U | I64TruncF64S | I64TruncF64U -> effect 1 1 I64
    | I32TruncSatF32S | I32TruncSatF32U | I32TruncSatF64S | I32TruncSatF64U -> effect 1 1 I32
    | I64TruncSatF32S | I64TruncSatF32U | I64TruncSatF64S | I64TruncSatF64U -> effect 1 1 I64
    | F32ConvertI32S | F32ConvertI32U | F32ConvertI64S | F32ConvertI64U -> effect 1 1 F32
    | F64ConvertI32S | F64ConvertI32U | F64ConvertI64S | F64ConvertI64U -> effect 1 1 F64
    | F32DemoteF64 -> effect 1 1 F32
    | F64PromoteF32 -> effect 1 1 F64
    | I32ReinterpretF32 -> effect 1 1 I32
    | I64ReinterpretF64 -> effect 1 1 I64
    | F32ReinterpretI32 -> effect 1 1 F32
    | F64ReinterpretI64 -> effect 1 1 F64
    | _ -> ValueNone

// ============================================================================
// Small helpers
// ============================================================================

let private slotOf (ctx: EmitContext) (back: int) = ctx.Depth - back

/// Compare a 32-bit register with an unsigned 32-bit constant.
let private cmpConst32 (ctx: EmitContext) (reg: Reg) (value: uint32) =
    ctx.Chunk.Emit(X64.movImm32 Reg.R11 value)
    ctx.Chunk.Emit(cmpRegReg32 reg Reg.R11)

/// Compare a 64-bit register with an unsigned 64-bit constant.
let private cmpConst64 (ctx: EmitContext) (reg: Reg) (value: uint64) =
    ctx.Chunk.Emit(X64.movImm64 Reg.R11 value)
    ctx.Chunk.Emit(X64.cmpRegReg reg Reg.R11)

/// The high 32 bits of an f32 value never reach a logical result: every
/// consumer reads the low word. Slots are nevertheless written with a 4-byte
/// store by pushRax, which the contract marks as "upper half irrelevant".
let private storeF32 (ctx: EmitContext) =
    popN ctx 1
    pushRax ctx F32

let private storeF64 (ctx: EmitContext) =
    popN ctx 1
    pushRax ctx F64

let private storeXmm0F32 (ctx: EmitContext) =
    popN ctx 1
    pushXmm0 ctx F32

let private storeXmm0F64 (ctx: EmitContext) =
    popN ctx 1
    pushXmm0 ctx F64

let private storeI32 (ctx: EmitContext) =
    popN ctx 1
    pushRax ctx I32

let private storeI64 (ctx: EmitContext) =
    popN ctx 1
    pushRax ctx I64

let private label (start: int) (tag: string) = sprintf "flt_%d_%s" start tag

// ============================================================================
// Constants
// ============================================================================

let private emitF32Const (ctx: EmitContext) (value: float32) =
    let bits = BitConverter.SingleToUInt32Bits value
    pushConst32 ctx F32 bits

let private emitF64Const (ctx: EmitContext) (value: float) =
    let bits = BitConverter.DoubleToUInt64Bits value
    pushConst64 ctx F64 bits

// ============================================================================
// Unary arithmetic
// ============================================================================

let rec private emitUnary (ctx: EmitContext) (instr: Instr) =
    let start = ctx.Chunk.Position
    let slot = slotOf ctx 1
    match instr with
    | F32Abs ->
        // Clear the sign bit; the payload (including a signaling NaN) is kept.
        loadRaw32 ctx Reg.RAX slot
        ctx.Chunk.Emit(andImm32 Reg.RAX 0x7fffffff)
        storeF32 ctx
    | F32Neg ->
        loadRaw32 ctx Reg.RAX slot
        ctx.Chunk.Emit(X64.movImm32 Reg.RCX 0x80000000u)
        ctx.Chunk.Emit(xorRegReg32 Reg.RAX Reg.RCX)
        storeF32 ctx
    | F64Abs ->
        loadRaw ctx Reg.RAX slot
        ctx.Chunk.Emit(X64.movImm64 Reg.RCX 0x7fffffffffffffffUL)
        ctx.Chunk.Emit(andRegReg Reg.RAX Reg.RCX)
        storeF64 ctx
    | F64Neg ->
        loadRaw ctx Reg.RAX slot
        ctx.Chunk.Emit(X64.movImm64 Reg.RCX 0x8000000000000000UL)
        ctx.Chunk.Emit(xorRegReg Reg.RAX Reg.RCX)
        storeF64 ctx
    | F32Sqrt ->
        loadToXmm ctx Xmm.Xmm0 slot false
        ctx.Chunk.Emit(sqrtssXmm Xmm.Xmm0 Xmm.Xmm0)
        storeXmm0F32 ctx
    | F64Sqrt ->
        loadToXmm ctx Xmm.Xmm0 slot true
        ctx.Chunk.Emit(sqrtsdXmm0 ())
        storeXmm0F64 ctx
    | F32Ceil | F32Trunc | F32Nearest ->
        let mode =
            match instr with
            | F32Nearest -> 0x08uy
            | F32Ceil -> 0x0Auy
            | _ -> 0x0Buy
        loadToXmm ctx Xmm.Xmm0 slot false
        ctx.Chunk.Emit(roundssXmm Xmm.Xmm0 Xmm.Xmm0 mode)
        storeXmm0F32 ctx
    | F32Floor ->
        if System.Runtime.Intrinsics.X86.Sse41.IsSupported then
            loadToXmm ctx Xmm.Xmm0 slot false
            ctx.Chunk.Emit(roundssXmm Xmm.Xmm0 Xmm.Xmm0 0x09uy)
            storeXmm0F32 ctx
        else
            emitFloorF32Sse2 ctx start slot
    | F64Ceil | F64Trunc | F64Nearest ->
        let mode =
            match instr with
            | F64Nearest -> 0x08uy
            | F64Ceil -> 0x0Auy
            | _ -> 0x0Buy
        loadToXmm ctx Xmm.Xmm0 slot true
        ctx.Chunk.Emit(roundsdXmm Xmm.Xmm0 Xmm.Xmm0 mode)
        storeXmm0F64 ctx
    | F64Floor ->
        loadToXmm ctx Xmm.Xmm0 slot true
        ctx.Chunk.Emit(roundsdXmm Xmm.Xmm0 Xmm.Xmm0 0x09uy)
        storeXmm0F64 ctx
    | _ -> failwith "unreachable float unary"

/// The checked tier's SSE2 floor: ROUNDSS is SSE4.1, so truncate only in the
/// exactly-representable range and correct the sign. Large integral values,
/// infinities, zeros and NaNs pass through (a signaling NaN is quieted).
and private emitFloorF32Sse2 (ctx: EmitContext) (start: int) (slot: int) =
    let unchanged = label start "u"
    let below = label start "b"
    let doneL = label start "d"
    let plain = label start "p"
    loadRaw32 ctx Reg.RAX slot
    // magnitude in RDX; values >= 2^23 and zeros are unchanged
    ctx.Chunk.Emit(X64.movRegReg Reg.RDX Reg.RAX)
    ctx.Chunk.Emit(andImm32 Reg.RDX 0x7fffffff)
    cmpConst32 ctx Reg.RDX 0x4b000000u
    ctx.Chunk.Jump(jaeEnc, unchanged)
    ctx.Chunk.Emit(X64.testRegReg Reg.RDX Reg.RDX)
    ctx.Chunk.Jump(jeEnc, unchanged)
    // whole = int64(x); rounded = float32(whole)
    ctx.Chunk.Emit(movdXmmReg32 Xmm.Xmm0 Reg.RAX)
    ctx.Chunk.Emit(cvttss2siRegXmm Reg.RCX Xmm.Xmm0)
    ctx.Chunk.Emit(cvtsi2ssXmmReg Xmm.Xmm1 Reg.RCX)
    // x < rounded means the true floor is rounded - 1
    ctx.Chunk.Emit(ucomiss Xmm.Xmm0 Xmm.Xmm1)
    ctx.Chunk.Jump(jbEnc, below)
    ctx.Chunk.Emit(movdReg32Xmm Reg.RAX Xmm.Xmm1)
    ctx.Chunk.Jump(jmpEnc, doneL)
    ctx.Chunk.Label below
    // xmm1 holds `rounded`; the true floor is rounded - 1.0f.
    ctx.Chunk.Emit(X64.movImm32 Reg.RCX 0x3f800000u)
    ctx.Chunk.Emit(movdXmmReg32 Xmm.Xmm0 Reg.RCX)
    ctx.Chunk.Emit(subssXmmXmm Xmm.Xmm1 Xmm.Xmm0)
    ctx.Chunk.Emit(movdReg32Xmm Reg.RAX Xmm.Xmm1)
    ctx.Chunk.Jump(jmpEnc, doneL)
    ctx.Chunk.Label unchanged
    // Not a NaN iff magnitude <= +infinity.
    ctx.Chunk.Emit(X64.movRegReg Reg.RDX Reg.RAX)
    ctx.Chunk.Emit(andImm32 Reg.RDX 0x7fffffff)
    cmpConst32 ctx Reg.RDX 0x7f800000u
    ctx.Chunk.Jump(jbeEnc, plain)
    ctx.Chunk.Emit(X64.movImm32 Reg.RCX 0x00400000u)
    ctx.Chunk.Emit(orRegReg32 Reg.RAX Reg.RCX)
    ctx.Chunk.Jump(jmpEnc, doneL)
    ctx.Chunk.Label plain
    ctx.Chunk.Jump(jmpEnc, doneL)
    ctx.Chunk.Label doneL
    storeF32 ctx

// ============================================================================
// Binary arithmetic
// ============================================================================

let rec private emitBinary (ctx: EmitContext) (instr: Instr) =
    let aSlot = slotOf ctx 2
    let bSlot = slotOf ctx 1
    let isF64 = match instr with
                | F64Add | F64Sub | F64Mul | F64Div | F64Min | F64Max | F64Copysign -> true
                | _ -> false
    let isMinMax =
        match instr with
        | F32Min | F32Max | F64Min | F64Max -> true
        | _ -> false
    if isMinMax then
        let start = ctx.Chunk.Position
        emitMinMax ctx start isF64 (match instr with F32Min | F64Min -> true | _ -> false) aSlot bSlot
    else
        match instr with
        | F32Copysign | F64Copysign ->
            // (a & magnitudeMask) | (b & signMask)
            if isF64 then
                loadRaw ctx Reg.RAX aSlot
                loadRaw ctx Reg.RCX bSlot
                ctx.Chunk.Emit(X64.movImm64 Reg.R11 0x7fffffffffffffffUL)
                ctx.Chunk.Emit(andRegReg Reg.RAX Reg.R11)
                ctx.Chunk.Emit(X64.movImm64 Reg.R11 0x8000000000000000UL)
                ctx.Chunk.Emit(andRegReg Reg.RCX Reg.R11)
                ctx.Chunk.Emit(orRegReg Reg.RAX Reg.RCX)
                popN ctx 2
                pushRax ctx F64
            else
                loadRaw32 ctx Reg.RAX aSlot
                loadRaw32 ctx Reg.RCX bSlot
                ctx.Chunk.Emit(andImm32 Reg.RAX 0x7fffffff)
                ctx.Chunk.Emit(X64.movImm32 Reg.R11 0x80000000u)
                ctx.Chunk.Emit(andRegReg32 Reg.RCX Reg.R11)
                ctx.Chunk.Emit(orRegReg32 Reg.RAX Reg.RCX)
                popN ctx 2
                pushRax ctx F32
        | _ ->
            loadToXmm ctx Xmm.Xmm0 aSlot isF64
            let rhsXmm =
                match ctx.Locs.[bSlot] with
                | InXmm bx -> bx
                | _ ->
                    loadToXmm ctx Xmm.Xmm1 bSlot isF64
                    Xmm.Xmm1
            if isF64 then
                match instr with
                | F64Add -> ctx.Chunk.Emit(addsdXmmXmm Xmm.Xmm0 rhsXmm)
                | F64Sub -> ctx.Chunk.Emit(subsdXmmXmm Xmm.Xmm0 rhsXmm)
                | F64Mul -> ctx.Chunk.Emit(mulsdXmmXmm Xmm.Xmm0 rhsXmm)
                | F64Div -> ctx.Chunk.Emit(divsdXmmXmm Xmm.Xmm0 rhsXmm)
                | _ -> failwith "unreachable f64 binary"
                popN ctx 2
                pushXmm0 ctx F64
            else
                match instr with
                | F32Add -> ctx.Chunk.Emit(addssXmmXmm Xmm.Xmm0 rhsXmm)
                | F32Sub -> ctx.Chunk.Emit(subssXmmXmm Xmm.Xmm0 rhsXmm)
                | F32Mul -> ctx.Chunk.Emit(mulssXmmXmm Xmm.Xmm0 rhsXmm)
                | F32Div -> ctx.Chunk.Emit(divssXmmXmm Xmm.Xmm0 rhsXmm)
                | _ -> failwith "unreachable f32 binary"
                popN ctx 2
                pushXmm0 ctx F32

/// Wasm min/max differ from MINSS/MAXSS: a NaN operand yields a NaN, and the
/// signed-zero cases prefer -0 for min and +0 for max regardless of operand
/// order. The hardware forms return their second operand for either case, so
/// the ordered cases are selected explicitly here.
and private emitMinMax (ctx: EmitContext) (start: int) (isF64: bool) (isMin: bool) (aSlot: int) (bSlot: int) =
    if isF64 then
        loadRaw ctx Reg.RAX aSlot
        loadRaw ctx Reg.RCX bSlot
        ctx.Chunk.Emit(movqXmmReg Xmm.Xmm0 Reg.RAX)
        ctx.Chunk.Emit(movqXmmReg Xmm.Xmm1 Reg.RCX)
        ctx.Chunk.Emit(ucomisd Xmm.Xmm0 Xmm.Xmm1)
    else
        loadRaw32 ctx Reg.RAX aSlot
        loadRaw32 ctx Reg.RCX bSlot
        ctx.Chunk.Emit(movdXmmReg32 Xmm.Xmm0 Reg.RAX)
        ctx.Chunk.Emit(movdXmmReg32 Xmm.Xmm1 Reg.RCX)
        ctx.Chunk.Emit(ucomiss Xmm.Xmm0 Xmm.Xmm1)
    let nanL = label start "n"
    let takeA = label start "a"
    let takeB = label start "b"
    let equal = label start "e"
    let doneL = label start "d"
    ctx.Chunk.Jump(jpEnc, nanL)
    if isMin then
        ctx.Chunk.Jump(jbEnc, takeA)
        ctx.Chunk.Jump(jaEnc, takeB)
    else
        ctx.Chunk.Jump(jaEnc, takeA)
        ctx.Chunk.Jump(jbEnc, takeB)
    ctx.Chunk.Jump(jmpEnc, equal)
    ctx.Chunk.Label takeA
    ctx.Chunk.Jump(jmpEnc, doneL)
    ctx.Chunk.Label takeB
    ctx.Chunk.Emit(X64.movRegReg Reg.RAX Reg.RCX)
    ctx.Chunk.Jump(jmpEnc, doneL)
    ctx.Chunk.Label equal
    // Equal numerically: only the zero cases have a choice.
    if isF64 then
        ctx.Chunk.Emit(X64.movImm64 Reg.R11 0x7fffffffffffffffUL)
        ctx.Chunk.Emit(X64.movRegReg Reg.RDX Reg.RAX)
        ctx.Chunk.Emit(andRegReg Reg.RDX Reg.R11)
        ctx.Chunk.Emit(X64.testRegReg Reg.RDX Reg.RDX)
    else
        ctx.Chunk.Emit(X64.movRegReg Reg.RDX Reg.RAX)
        ctx.Chunk.Emit(andImm32 Reg.RDX 0x7fffffff)
        ctx.Chunk.Emit(X64.testRegReg Reg.RDX Reg.RDX)
    ctx.Chunk.Jump(jneEnc, doneL) // non-zero magnitude: either operand is the answer
    if isF64 then
        ctx.Chunk.Emit(X64.movRegReg Reg.RDX Reg.RAX)
        if isMin then ctx.Chunk.Emit(orRegReg Reg.RDX Reg.RCX)
        else ctx.Chunk.Emit(andRegReg Reg.RDX Reg.RCX)
        ctx.Chunk.Emit(X64.movImm64 Reg.R11 0x8000000000000000UL)
        ctx.Chunk.Emit(andRegReg Reg.RDX Reg.R11)
        ctx.Chunk.Emit(X64.movRegReg Reg.RAX Reg.RDX)
    else
        ctx.Chunk.Emit(X64.movRegReg Reg.RDX Reg.RAX)
        if isMin then ctx.Chunk.Emit(orRegReg32 Reg.RDX Reg.RCX)
        else ctx.Chunk.Emit(andRegReg32 Reg.RDX Reg.RCX)
        ctx.Chunk.Emit(X64.movImm32 Reg.R11 0x80000000u)
        ctx.Chunk.Emit(andRegReg32 Reg.RDX Reg.R11)
        ctx.Chunk.Emit(X64.movRegReg Reg.RAX Reg.RDX)
    ctx.Chunk.Jump(jmpEnc, doneL)
    ctx.Chunk.Label nanL
    // Return a NaN: the first NaN operand, with its quiet bit forced. Picking
    // the operand matters when only the second one is a NaN, where setting the
    // quiet bit of a finite first operand would not produce a NaN at all.
    let haveA = label start "na"
    if isF64 then
        ctx.Chunk.Emit(X64.movImm64 Reg.R11 0x7fffffffffffffffUL)
        ctx.Chunk.Emit(X64.movRegReg Reg.RDX Reg.RAX)
        ctx.Chunk.Emit(andRegReg Reg.RDX Reg.R11)
        ctx.Chunk.Emit(X64.movImm64 Reg.R11 0x7ff0000000000000UL)
        ctx.Chunk.Emit(X64.cmpRegReg Reg.RDX Reg.R11)
        ctx.Chunk.Jump(jaEnc, haveA)
        ctx.Chunk.Emit(X64.movRegReg Reg.RAX Reg.RCX)
        ctx.Chunk.Label haveA
        ctx.Chunk.Emit(X64.movImm64 Reg.RCX 0x0008000000000000UL)
        ctx.Chunk.Emit(orRegReg Reg.RAX Reg.RCX)
    else
        ctx.Chunk.Emit(X64.movRegReg Reg.RDX Reg.RAX)
        ctx.Chunk.Emit(andImm32 Reg.RDX 0x7fffffff)
        cmpConst32 ctx Reg.RDX 0x7f800000u
        ctx.Chunk.Jump(jaEnc, haveA)
        ctx.Chunk.Emit(X64.movRegReg Reg.RAX Reg.RCX)
        ctx.Chunk.Label haveA
        ctx.Chunk.Emit(X64.movImm32 Reg.RCX 0x00400000u)
        ctx.Chunk.Emit(orRegReg32 Reg.RAX Reg.RCX)
    ctx.Chunk.Label doneL
    popN ctx 2
    pushRax ctx (if isF64 then F64 else F32)

// ============================================================================
// Comparisons
// ============================================================================

let private emitCompare (ctx: EmitContext) (instr: Instr) =
    let start = ctx.Chunk.Position
    let isF64 =
        match instr with
        | F64Eq | F64Ne | F64Lt | F64Gt | F64Le | F64Ge -> true
        | _ -> false
    let aSlot = slotOf ctx 2
    let bSlot = slotOf ctx 1
    loadToXmm ctx Xmm.Xmm0 aSlot isF64
    let rhsXmm =
        match ctx.Locs.[bSlot] with
        | InXmm bx -> bx
        | _ ->
            loadToXmm ctx Xmm.Xmm1 bSlot isF64
            Xmm.Xmm1
    ctx.Chunk.Emit(if isF64 then ucomisd Xmm.Xmm0 rhsXmm else ucomiss Xmm.Xmm0 rhsXmm)
    let doneL = label start "d"
    let trueL = label start "t"
    match instr with
    | F32Eq | F64Eq ->
        // Unordered is not equal: only an ordered ZF=1 is true.
        ctx.Chunk.Emit(X64.movImm32 Reg.RAX 0u)
        ctx.Chunk.Jump(jpEnc, doneL)
        ctx.Chunk.Emit(sete Reg.RAX)
    | F32Ne | F64Ne ->
        // Unordered is not equal, so it is "ne" true.
        ctx.Chunk.Emit(X64.movImm32 Reg.RAX 0u)
        ctx.Chunk.Jump(jpEnc, trueL)
        ctx.Chunk.Emit(setne Reg.RAX)
        ctx.Chunk.Jump(jmpEnc, doneL)
        ctx.Chunk.Label trueL
        ctx.Chunk.Emit(X64.movImm32 Reg.RAX 1u)
    | F32Lt | F64Lt ->
        ctx.Chunk.Emit(X64.movImm32 Reg.RAX 0u)
        ctx.Chunk.Jump(jpEnc, doneL)
        ctx.Chunk.Emit(setb Reg.RAX)
    | F32Le | F64Le ->
        ctx.Chunk.Emit(X64.movImm32 Reg.RAX 0u)
        ctx.Chunk.Jump(jpEnc, doneL)
        ctx.Chunk.Emit(setbe Reg.RAX)
    | F32Gt | F64Gt ->
        // UCOMISS clears CF only for an ordered "above", so SETA is already
        // false on unordered.
        ctx.Chunk.Emit(X64.movImm32 Reg.RAX 0u)
        ctx.Chunk.Emit(seta Reg.RAX)
    | _ ->
        ctx.Chunk.Emit(X64.movImm32 Reg.RAX 0u)
        ctx.Chunk.Emit(setae Reg.RAX)
    ctx.Chunk.Label doneL
    popN ctx 2
    pushRax ctx I32

// ============================================================================
// Conversions: float -> integer (trapping)
// ============================================================================

/// NaN is an invalid conversion; every finite value outside the destination
/// range is an integer overflow. Both tests inspect the raw bits, so the
/// machine conversion is only reached with a representable value.
let private trapNaN32 (ctx: EmitContext) =
    ctx.Chunk.Emit(X64.movRegReg Reg.RDX Reg.RAX)
    ctx.Chunk.Emit(andImm32 Reg.RDX 0x7fffffff)
    cmpConst32 ctx Reg.RDX 0x7f800000u
    ctx.Chunk.Jump(jaEnc, "trapInvalidConversion")

let private trapNaN64 (ctx: EmitContext) =
    ctx.Chunk.Emit(X64.movImm64 Reg.R11 0x7fffffffffffffffUL)
    ctx.Chunk.Emit(X64.movRegReg Reg.RDX Reg.RAX)
    ctx.Chunk.Emit(andRegReg Reg.RDX Reg.R11)
    cmpConst64 ctx Reg.RDX 0x7ff0000000000000UL
    ctx.Chunk.Jump(jaEnc, "trapInvalidConversion")

let private convertF32ToI32 (ctx: EmitContext) (unsigned: bool) =
    let start = ctx.Chunk.Position
    let conv = label start "c"
    loadRaw32 ctx Reg.RAX (slotOf ctx 1)
    trapNaN32 ctx
    // Positive/zero encodings compare correctly as unsigned integers.
    cmpConst32 ctx Reg.RAX (if unsigned then 0x4f800000u else 0x4f000000u)
    ctx.Chunk.Jump(jbEnc, conv)
    // Negative: truncated value is in range down to -2^31, or above -1 for
    // the unsigned destination (both edges are exact f32 values).
    cmpConst32 ctx Reg.RAX (if unsigned then 0xbf800000u else 0xcf000000u)
    ctx.Chunk.Jump((if unsigned then jlEnc else jleEnc), conv)
    trap ctx "trapOverflow"
    ctx.Chunk.Label conv
    ctx.Chunk.Emit(movdXmmReg32 Xmm.Xmm0 Reg.RAX)
    ctx.Chunk.Emit(cvttss2siRegXmm Reg.RAX Xmm.Xmm0)
    popN ctx 1
    pushRax ctx I32

let private convertF64ToI32 (ctx: EmitContext) (unsigned: bool) =
    let start = ctx.Chunk.Position
    let conv = label start "c"
    loadRaw ctx Reg.RAX (slotOf ctx 1)
    trapNaN64 ctx
    cmpConst64 ctx Reg.RAX (if unsigned then 0x41f0000000000000UL else 0x41e0000000000000UL)
    ctx.Chunk.Jump(jbEnc, conv)
    // Signed: values down to -2147483649.0 still truncate into range. Unsigned:
    // anything at or below -1.0 is out of range.
    let negativeLimit =
        if unsigned then BitConverter.DoubleToUInt64Bits(-1.0)
        else BitConverter.DoubleToUInt64Bits(-2147483649.0)
    cmpConst64 ctx Reg.RAX negativeLimit
    ctx.Chunk.Jump(jlEnc, conv)
    trap ctx "trapOverflow"
    ctx.Chunk.Label conv
    ctx.Chunk.Emit(movqXmmReg Xmm.Xmm0 Reg.RAX)
    ctx.Chunk.Emit(cvttsd2siRegXmm Reg.RAX Xmm.Xmm0)
    popN ctx 1
    pushRax ctx I32

let private convertF32ToI64 (ctx: EmitContext) (unsigned: bool) =
    let start = ctx.Chunk.Position
    let conv = label start "c"
    let small = label start "s"
    let doneL = label start "d"
    loadRaw32 ctx Reg.RAX (slotOf ctx 1)
    trapNaN32 ctx
    if unsigned then
        // [0, 2^64)
        cmpConst32 ctx Reg.RAX 0x5f800000u
        ctx.Chunk.Jump(jbEnc, conv)
        cmpConst32 ctx Reg.RAX 0xbf800000u
        ctx.Chunk.Jump(jlEnc, conv)
        trap ctx "trapOverflow"
    else
        // [-2^63, 2^63)
        cmpConst32 ctx Reg.RAX 0x5f000000u
        ctx.Chunk.Jump(jbEnc, conv)
        cmpConst32 ctx Reg.RAX 0xdf000000u
        ctx.Chunk.Jump(jleEnc, conv)
        trap ctx "trapOverflow"
    ctx.Chunk.Label conv
    if unsigned then
        cmpConst32 ctx Reg.RAX 0x5f000000u
        ctx.Chunk.Jump(jbEnc, small)
        // High half: x - 2^63 converts to a non-negative signed value that is
        // biased back into the unsigned range.
        ctx.Chunk.Emit(movdXmmReg32 Xmm.Xmm0 Reg.RAX)
        ctx.Chunk.Emit(X64.movImm32 Reg.RCX 0x5f000000u)
        ctx.Chunk.Emit(movdXmmReg32 Xmm.Xmm1 Reg.RCX)
        ctx.Chunk.Emit(subssXmmXmm Xmm.Xmm0 Xmm.Xmm1)
        ctx.Chunk.Emit(cvttss2siRegXmm Reg.RAX Xmm.Xmm0)
        ctx.Chunk.Emit(X64.movImm64 Reg.RCX 0x8000000000000000UL)
        ctx.Chunk.Emit(X64.addRegReg Reg.RAX Reg.RCX)
        ctx.Chunk.Jump(jmpEnc, doneL)
        ctx.Chunk.Label small
        ctx.Chunk.Emit(movdXmmReg32 Xmm.Xmm0 Reg.RAX)
        ctx.Chunk.Emit(cvttss2siRegXmm Reg.RAX Xmm.Xmm0)
        ctx.Chunk.Label doneL
    else
        ctx.Chunk.Emit(movdXmmReg32 Xmm.Xmm0 Reg.RAX)
        ctx.Chunk.Emit(cvttss2siRegXmm Reg.RAX Xmm.Xmm0)
    popN ctx 1
    pushRax ctx I64

let private convertF64ToI64 (ctx: EmitContext) (unsigned: bool) =
    let start = ctx.Chunk.Position
    let conv = label start "c"
    let small = label start "s"
    let doneL = label start "d"
    loadRaw ctx Reg.RAX (slotOf ctx 1)
    trapNaN64 ctx
    if unsigned then
        cmpConst64 ctx Reg.RAX 0x43f0000000000000UL
        ctx.Chunk.Jump(jbEnc, conv)
        cmpConst64 ctx Reg.RAX (BitConverter.DoubleToUInt64Bits(-1.0))
        ctx.Chunk.Jump(jlEnc, conv)
        trap ctx "trapOverflow"
    else
        cmpConst64 ctx Reg.RAX 0x43e0000000000000UL
        ctx.Chunk.Jump(jbEnc, conv)
        cmpConst64 ctx Reg.RAX 0xc3e0000000000000UL
        ctx.Chunk.Jump(jleEnc, conv)
        trap ctx "trapOverflow"
    ctx.Chunk.Label conv
    if unsigned then
        cmpConst64 ctx Reg.RAX 0x43e0000000000000UL
        ctx.Chunk.Jump(jbEnc, small)
        ctx.Chunk.Emit(movqXmmReg Xmm.Xmm0 Reg.RAX)
        ctx.Chunk.Emit(X64.movImm64 Reg.RCX (BitConverter.DoubleToUInt64Bits 9223372036854775808.0))
        ctx.Chunk.Emit(movqXmmReg Xmm.Xmm1 Reg.RCX)
        ctx.Chunk.Emit(subsdXmmXmm Xmm.Xmm0 Xmm.Xmm1)
        ctx.Chunk.Emit(cvttsd2siRegXmm Reg.RAX Xmm.Xmm0)
        ctx.Chunk.Emit(X64.movImm64 Reg.RCX 0x8000000000000000UL)
        ctx.Chunk.Emit(X64.addRegReg Reg.RAX Reg.RCX)
        ctx.Chunk.Jump(jmpEnc, doneL)
        ctx.Chunk.Label small
        ctx.Chunk.Emit(movqXmmReg Xmm.Xmm0 Reg.RAX)
        ctx.Chunk.Emit(cvttsd2siRegXmm Reg.RAX Xmm.Xmm0)
        ctx.Chunk.Label doneL
    else
        ctx.Chunk.Emit(movqXmmReg Xmm.Xmm0 Reg.RAX)
        ctx.Chunk.Emit(cvttsd2siRegXmm Reg.RAX Xmm.Xmm0)
    popN ctx 1
    pushRax ctx I64

// ============================================================================
// Conversions: float -> integer (saturating)
// ============================================================================

let private emitTruncSatI32 (ctx: EmitContext) (isF64: bool) (unsigned: bool) =
    let start = ctx.Chunk.Position
    let nanL = label start "ts32_nan"
    let negL = label start "ts32_neg"
    let convL = label start "ts32_conv"
    let doneL = label start "ts32_done"
    if isF64 then
        loadRaw ctx Reg.RAX (slotOf ctx 1)
        ctx.Chunk.Emit(X64.movRegReg Reg.RDX Reg.RAX)
        ctx.Chunk.Emit(X64.movImm64 Reg.R11 0x7fffffffffffffffUL)
        ctx.Chunk.Emit(andRegReg Reg.RDX Reg.R11)
        cmpConst64 ctx Reg.RDX 0x7ff0000000000000UL
        ctx.Chunk.Jump(jaEnc, nanL)
        ctx.Chunk.Emit(X64.testRegReg Reg.RAX Reg.RAX)
        ctx.Chunk.Jump(jsEnc, negL)
        cmpConst64 ctx Reg.RAX (if unsigned then 0x41f0000000000000UL else 0x41e0000000000000UL)
        ctx.Chunk.Jump(jbEnc, convL)
        ctx.Chunk.Emit(X64.movImm32 Reg.RAX (if unsigned then 0xFFFFFFFFu else 0x7FFFFFFFu))
        ctx.Chunk.Jump(jmpEnc, doneL)
        ctx.Chunk.Label negL
        if unsigned then
            ctx.Chunk.Emit(xorRegReg32 Reg.RAX Reg.RAX)
            ctx.Chunk.Jump(jmpEnc, doneL)
        else
            cmpConst64 ctx Reg.RDX 0x41e0000000000000UL
            ctx.Chunk.Jump(jbEnc, convL)
            ctx.Chunk.Emit(X64.movImm32 Reg.RAX 0x80000000u)
            ctx.Chunk.Jump(jmpEnc, doneL)
        ctx.Chunk.Label nanL
        ctx.Chunk.Emit(xorRegReg32 Reg.RAX Reg.RAX)
        ctx.Chunk.Jump(jmpEnc, doneL)
        ctx.Chunk.Label convL
        ctx.Chunk.Emit(movqXmmReg Xmm.Xmm0 Reg.RAX)
        ctx.Chunk.Emit(cvttsd2siRegXmm Reg.RAX Xmm.Xmm0)
        ctx.Chunk.Label doneL
    else
        loadRaw32 ctx Reg.RAX (slotOf ctx 1)
        ctx.Chunk.Emit(X64.movRegReg Reg.RDX Reg.RAX)
        ctx.Chunk.Emit(andImm32 Reg.RDX 0x7fffffff)
        cmpConst32 ctx Reg.RDX 0x7f800000u
        ctx.Chunk.Jump(jaEnc, nanL)
        ctx.Chunk.Emit [| 0x85uy; 0xC0uy |] // test eax, eax
        ctx.Chunk.Jump(jsEnc, negL)
        cmpConst32 ctx Reg.RAX (if unsigned then 0x4f800000u else 0x4f000000u)
        ctx.Chunk.Jump(jbEnc, convL)
        ctx.Chunk.Emit(X64.movImm32 Reg.RAX (if unsigned then 0xFFFFFFFFu else 0x7FFFFFFFu))
        ctx.Chunk.Jump(jmpEnc, doneL)
        ctx.Chunk.Label negL
        if unsigned then
            ctx.Chunk.Emit(xorRegReg32 Reg.RAX Reg.RAX)
            ctx.Chunk.Jump(jmpEnc, doneL)
        else
            cmpConst32 ctx Reg.RDX 0x4f000000u
            ctx.Chunk.Jump(jbEnc, convL)
            ctx.Chunk.Emit(X64.movImm32 Reg.RAX 0x80000000u)
            ctx.Chunk.Jump(jmpEnc, doneL)
        ctx.Chunk.Label nanL
        ctx.Chunk.Emit(xorRegReg32 Reg.RAX Reg.RAX)
        ctx.Chunk.Jump(jmpEnc, doneL)
        ctx.Chunk.Label convL
        ctx.Chunk.Emit(movdXmmReg32 Xmm.Xmm0 Reg.RAX)
        ctx.Chunk.Emit(cvttss2siRegXmm Reg.RAX Xmm.Xmm0)
        ctx.Chunk.Label doneL
    popN ctx 1
    pushRax ctx I32

let private emitTruncSatI64 (ctx: EmitContext) (isF64: bool) (unsigned: bool) =
    let start = ctx.Chunk.Position
    let nanL = label start "ts64_nan"
    let negL = label start "ts64_neg"
    let convL = label start "ts64_conv"
    let smallL = label start "ts64_small"
    let doneL = label start "ts64_done"
    if isF64 then
        loadRaw ctx Reg.RAX (slotOf ctx 1)
        ctx.Chunk.Emit(X64.movRegReg Reg.RDX Reg.RAX)
        ctx.Chunk.Emit(X64.movImm64 Reg.R11 0x7fffffffffffffffUL)
        ctx.Chunk.Emit(andRegReg Reg.RDX Reg.R11)
        cmpConst64 ctx Reg.RDX 0x7ff0000000000000UL
        ctx.Chunk.Jump(jaEnc, nanL)
        ctx.Chunk.Emit(X64.testRegReg Reg.RAX Reg.RAX)
        ctx.Chunk.Jump(jsEnc, negL)
        cmpConst64 ctx Reg.RAX (if unsigned then 0x43f0000000000000UL else 0x43e0000000000000UL)
        ctx.Chunk.Jump(jbEnc, convL)
        ctx.Chunk.Emit(X64.movImm64 Reg.RAX (if unsigned then 0xFFFFFFFFFFFFFFFFUL else 0x7FFFFFFFFFFFFFFFUL))
        ctx.Chunk.Jump(jmpEnc, doneL)
        ctx.Chunk.Label negL
        if unsigned then
            ctx.Chunk.Emit(xorRegReg32 Reg.RAX Reg.RAX)
            ctx.Chunk.Jump(jmpEnc, doneL)
        else
            cmpConst64 ctx Reg.RDX 0x43e0000000000000UL
            ctx.Chunk.Jump(jbEnc, convL)
            ctx.Chunk.Emit(X64.movImm64 Reg.RAX 0x8000000000000000UL)
            ctx.Chunk.Jump(jmpEnc, doneL)
        ctx.Chunk.Label nanL
        ctx.Chunk.Emit(xorRegReg32 Reg.RAX Reg.RAX)
        ctx.Chunk.Jump(jmpEnc, doneL)
        ctx.Chunk.Label convL
        if unsigned then
            cmpConst64 ctx Reg.RAX 0x43e0000000000000UL
            ctx.Chunk.Jump(jbEnc, smallL)
            ctx.Chunk.Emit(movqXmmReg Xmm.Xmm0 Reg.RAX)
            ctx.Chunk.Emit(X64.movImm64 Reg.RCX 0x43e0000000000000UL)
            ctx.Chunk.Emit(movqXmmReg Xmm.Xmm1 Reg.RCX)
            ctx.Chunk.Emit(subsdXmmXmm Xmm.Xmm0 Xmm.Xmm1)
            ctx.Chunk.Emit(cvttsd2siRegXmm Reg.RAX Xmm.Xmm0)
            ctx.Chunk.Emit(X64.movImm64 Reg.RCX 0x8000000000000000UL)
            ctx.Chunk.Emit(X64.addRegReg Reg.RAX Reg.RCX)
            ctx.Chunk.Jump(jmpEnc, doneL)
            ctx.Chunk.Label smallL
            ctx.Chunk.Emit(movqXmmReg Xmm.Xmm0 Reg.RAX)
            ctx.Chunk.Emit(cvttsd2siRegXmm Reg.RAX Xmm.Xmm0)
        else
            ctx.Chunk.Emit(movqXmmReg Xmm.Xmm0 Reg.RAX)
            ctx.Chunk.Emit(cvttsd2siRegXmm Reg.RAX Xmm.Xmm0)
        ctx.Chunk.Label doneL
    else
        loadRaw32 ctx Reg.RAX (slotOf ctx 1)
        ctx.Chunk.Emit(X64.movRegReg Reg.RDX Reg.RAX)
        ctx.Chunk.Emit(andImm32 Reg.RDX 0x7fffffff)
        cmpConst32 ctx Reg.RDX 0x7f800000u
        ctx.Chunk.Jump(jaEnc, nanL)
        ctx.Chunk.Emit [| 0x85uy; 0xC0uy |] // test eax, eax
        ctx.Chunk.Jump(jsEnc, negL)
        cmpConst32 ctx Reg.RAX (if unsigned then 0x5f800000u else 0x5f000000u)
        ctx.Chunk.Jump(jbEnc, convL)
        ctx.Chunk.Emit(X64.movImm64 Reg.RAX (if unsigned then 0xFFFFFFFFFFFFFFFFUL else 0x7FFFFFFFFFFFFFFFUL))
        ctx.Chunk.Jump(jmpEnc, doneL)
        ctx.Chunk.Label negL
        if unsigned then
            ctx.Chunk.Emit(xorRegReg32 Reg.RAX Reg.RAX)
            ctx.Chunk.Jump(jmpEnc, doneL)
        else
            cmpConst32 ctx Reg.RDX 0x5f000000u
            ctx.Chunk.Jump(jbEnc, convL)
            ctx.Chunk.Emit(X64.movImm64 Reg.RAX 0x8000000000000000UL)
            ctx.Chunk.Jump(jmpEnc, doneL)
        ctx.Chunk.Label nanL
        ctx.Chunk.Emit(xorRegReg32 Reg.RAX Reg.RAX)
        ctx.Chunk.Jump(jmpEnc, doneL)
        ctx.Chunk.Label convL
        if unsigned then
            cmpConst32 ctx Reg.RAX 0x5f000000u
            ctx.Chunk.Jump(jbEnc, smallL)
            ctx.Chunk.Emit(movdXmmReg32 Xmm.Xmm0 Reg.RAX)
            ctx.Chunk.Emit(X64.movImm32 Reg.RCX 0x5f000000u)
            ctx.Chunk.Emit(movdXmmReg32 Xmm.Xmm1 Reg.RCX)
            ctx.Chunk.Emit(subssXmmXmm Xmm.Xmm0 Xmm.Xmm1)
            ctx.Chunk.Emit(cvttss2siRegXmm Reg.RAX Xmm.Xmm0)
            ctx.Chunk.Emit(X64.movImm64 Reg.RCX 0x8000000000000000UL)
            ctx.Chunk.Emit(X64.addRegReg Reg.RAX Reg.RCX)
            ctx.Chunk.Jump(jmpEnc, doneL)
            ctx.Chunk.Label smallL
            ctx.Chunk.Emit(movdXmmReg32 Xmm.Xmm0 Reg.RAX)
            ctx.Chunk.Emit(cvttss2siRegXmm Reg.RAX Xmm.Xmm0)
        else
            ctx.Chunk.Emit(movdXmmReg32 Xmm.Xmm0 Reg.RAX)
            ctx.Chunk.Emit(cvttss2siRegXmm Reg.RAX Xmm.Xmm0)
        ctx.Chunk.Label doneL
    popN ctx 1
    pushRax ctx I64

// ============================================================================
// Conversions: integer -> float
// ============================================================================

/// Unsigned 64-bit input whose sign bit is set cannot use CVTSI2S* directly.
/// Halving with a sticky low bit and doubling keeps the rounding of the
/// original value exact (the same construction as the checked tier).
let private i64ToFloatUnsigned (ctx: EmitContext) (isF64: bool) =
    let start = ctx.Chunk.Position
    let doneL = label start "d"
    let negL = label start "n"
    loadRaw ctx Reg.RAX (slotOf ctx 1)
    ctx.Chunk.Emit(X64.testRegReg Reg.RAX Reg.RAX)
    ctx.Chunk.Jump(jsEnc, negL)
    if isF64 then ctx.Chunk.Emit(cvtsi2sdXmmReg Xmm.Xmm0 Reg.RAX)
    else ctx.Chunk.Emit(cvtsi2ssXmmReg Xmm.Xmm0 Reg.RAX)
    ctx.Chunk.Jump(jmpEnc, doneL)
    ctx.Chunk.Label negL
    ctx.Chunk.Emit(X64.movRegReg Reg.RCX Reg.RAX)
    ctx.Chunk.Emit(X64.shrImm Reg.RCX 1)
    ctx.Chunk.Emit(andImm32 Reg.RAX 1)
    ctx.Chunk.Emit(orRegReg Reg.RCX Reg.RAX)
    if isF64 then
        ctx.Chunk.Emit(cvtsi2sdXmmReg Xmm.Xmm0 Reg.RCX)
        ctx.Chunk.Emit(addsdXmmXmm Xmm.Xmm0 Xmm.Xmm0)
    else
        ctx.Chunk.Emit(cvtsi2ssXmmReg Xmm.Xmm0 Reg.RCX)
        ctx.Chunk.Emit(addssXmmXmm Xmm.Xmm0 Xmm.Xmm0)
    ctx.Chunk.Label doneL
    if isF64 then storeXmm0F64 ctx else storeXmm0F32 ctx

let private intToFloat (ctx: EmitContext) (instr: Instr) =
    match instr with
    | F32ConvertI32S | F32ConvertI32U ->
        loadRaw32 ctx Reg.RAX (slotOf ctx 1)
        if instr = F32ConvertI32S then ctx.Chunk.Emit(X64.movsxd Reg.RAX)
        ctx.Chunk.Emit(cvtsi2ssXmmReg Xmm.Xmm0 Reg.RAX)
        storeXmm0F32 ctx
    | F64ConvertI32S | F64ConvertI32U ->
        loadRaw32 ctx Reg.RAX (slotOf ctx 1)
        if instr = F64ConvertI32S then ctx.Chunk.Emit(X64.movsxd Reg.RAX)
        ctx.Chunk.Emit(cvtsi2sdXmmReg Xmm.Xmm0 Reg.RAX)
        storeXmm0F64 ctx
    | F32ConvertI64S ->
        loadRaw ctx Reg.RAX (slotOf ctx 1)
        ctx.Chunk.Emit(cvtsi2ssXmmReg Xmm.Xmm0 Reg.RAX)
        storeXmm0F32 ctx
    | F64ConvertI64S ->
        loadRaw ctx Reg.RAX (slotOf ctx 1)
        ctx.Chunk.Emit(cvtsi2sdXmmReg Xmm.Xmm0 Reg.RAX)
        storeXmm0F64 ctx
    | F32ConvertI64U -> i64ToFloatUnsigned ctx false
    | F64ConvertI64U -> i64ToFloatUnsigned ctx true
    | _ -> failwith "unreachable integer to float"

// ============================================================================
// Promote / demote and reinterpretation
// ============================================================================

let private emitConvert (ctx: EmitContext) (instr: Instr) =
    match instr with
    | I32TruncF32S -> convertF32ToI32 ctx false
    | I32TruncF32U -> convertF32ToI32 ctx true
    | I32TruncF64S -> convertF64ToI32 ctx false
    | I32TruncF64U -> convertF64ToI32 ctx true
    | I64TruncF32S -> convertF32ToI64 ctx false
    | I64TruncF32U -> convertF32ToI64 ctx true
    | I64TruncF64S -> convertF64ToI64 ctx false
    | I64TruncF64U -> convertF64ToI64 ctx true
    | I32TruncSatF32S -> emitTruncSatI32 ctx false false
    | I32TruncSatF32U -> emitTruncSatI32 ctx false true
    | I32TruncSatF64S -> emitTruncSatI32 ctx true false
    | I32TruncSatF64U -> emitTruncSatI32 ctx true true
    | I64TruncSatF32S -> emitTruncSatI64 ctx false false
    | I64TruncSatF32U -> emitTruncSatI64 ctx false true
    | I64TruncSatF64S -> emitTruncSatI64 ctx true false
    | I64TruncSatF64U -> emitTruncSatI64 ctx true true
    | F32ConvertI32S | F32ConvertI32U | F32ConvertI64S | F32ConvertI64U
    | F64ConvertI32S | F64ConvertI32U | F64ConvertI64S | F64ConvertI64U -> intToFloat ctx instr
    | F64PromoteF32 ->
        loadToXmm ctx Xmm.Xmm0 (slotOf ctx 1) false
        ctx.Chunk.Emit(cvtss2sdXmm Xmm.Xmm0 Xmm.Xmm0)
        storeXmm0F64 ctx
    | F32DemoteF64 ->
        loadToXmm ctx Xmm.Xmm0 (slotOf ctx 1) true
        ctx.Chunk.Emit(cvtsd2ssXmm Xmm.Xmm0 Xmm.Xmm0)
        storeXmm0F32 ctx
    // Reinterpretation changes only the static type: the bits keep their location.
    | I32ReinterpretF32 | I64ReinterpretF64 | F32ReinterpretI32 | F64ReinterpretI64 ->
        let target =
            match instr with
            | I32ReinterpretF32 -> I32
            | I64ReinterpretF64 -> I64
            | F32ReinterpretI32 -> F32
            | _ -> F64
        reinterpretTop ctx target
    | _ -> failwith "unreachable conversion"

// ============================================================================
// Entry point
// ============================================================================

/// Apply exactly the stack effect `classify` reports. Returns false without
/// touching the context for any instruction this file does not own.
let emit (ctx: EmitContext) (instr: Instr) : bool =
    match instr with
    | F32Const value ->
        emitF32Const ctx value
        true
    | F64Const value ->
        emitF64Const ctx value
        true
    | F32Abs | F32Neg | F32Ceil | F32Floor | F32Trunc | F32Nearest | F32Sqrt
    | F64Abs | F64Neg | F64Ceil | F64Floor | F64Trunc | F64Nearest | F64Sqrt ->
        emitUnary ctx instr
        true
    | F32Add | F32Sub | F32Mul | F32Div | F32Min | F32Max | F32Copysign
    | F64Add | F64Sub | F64Mul | F64Div | F64Min | F64Max | F64Copysign ->
        emitBinary ctx instr
        true
    | F32Eq | F32Ne | F32Lt | F32Gt | F32Le | F32Ge
    | F64Eq | F64Ne | F64Lt | F64Gt | F64Le | F64Ge ->
        emitCompare ctx instr
        true
    | I32TruncF32S | I32TruncF32U | I32TruncF64S | I32TruncF64U
    | I64TruncF32S | I64TruncF32U | I64TruncF64S | I64TruncF64U
    | I32TruncSatF32S | I32TruncSatF32U | I32TruncSatF64S | I32TruncSatF64U
    | I64TruncSatF32S | I64TruncSatF32U | I64TruncSatF64S | I64TruncSatF64U
    | F32ConvertI32S | F32ConvertI32U | F32ConvertI64S | F32ConvertI64U
    | F64ConvertI32S | F64ConvertI32U | F64ConvertI64S | F64ConvertI64U
    | F32DemoteF64 | F64PromoteF32
    | I32ReinterpretF32 | I64ReinterpretF64 | F32ReinterpretI32 | F64ReinterpretI64 ->
        emitConvert ctx instr
        true
    | _ -> false
