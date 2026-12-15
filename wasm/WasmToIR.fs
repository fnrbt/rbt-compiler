/// WASM to HighLang Translation
/// Uses compile-time partial evaluation to recover expression trees from WASM stack bytecode
module WasmEngine.ToIR

open Js.IR.Types  // Width types: W8, W32, W64
open System.Collections.Generic
module Wasm = WasmEngine.Ast
module HL = Js.IR.HighLang
module Ident = Js.IR.Ident

let private requireWasmHighLangModule context (module': HL.Module) =
    { module' with Main = HL.requireWasmSemantics context module'.Main }

// ============================================================================
// Compile-Time Partial Evaluation
// ============================================================================
// WASM is statically height-checked - it's really a postfix serialization of
// expression trees. We recover the tree structure by "executing" at compile
// time with Expr as the domain instead of values.

/// Native pointers and the invocation's fuel and work counters precede the JIT context.
/// The common context itself must still end exactly where the JIT heap begins.
module internal InstanceLayout =
    /// A module-local native adapter implements this builtin for checked instances.
    [<Literal>]
    let ImportBuiltin = "wasm_import_call"
    [<Literal>]
    let LinkBuiltin = "wasm_link_call"
    [<Literal>]
    let LinkTableOffset = -88
    /// Prefix plus the common context start exactly where the JIT heap begins.
    /// Also a multiple of 16 and covers all instance prefix fields below.
    [<Literal>]
    let PrefixSize = 160
    [<Literal>]
    let DepthOffset = -80
    [<Literal>]
    let ImportBridgeOffset = -72
    [<Literal>]
    let MemoryLengthOffset = -64
    [<Literal>]
    let WorkOffset = -56
    [<Literal>]
    let TableOffset = -48
    [<Literal>]
    let GlobalsOffset = -40
    [<Literal>]
    let FuelOffset = -32
    [<Literal>]
    let MemoryOffset = -24
    [<Literal>]
    let ArgsOffset = -16
    [<Literal>]
    let TrapOffset = -8
    /// Shared per-module tier table (int64 pointer, 0 = tier-up off).
    [<Literal>]
    let HotOffset = -96
    /// Native hot-hook thunk (0 = tier-up off).
    [<Literal>]
    let HotHookOffset = -104
    /// Native atomic wait/notify bridge (C-ABI helper).
    [<Literal>]
    let AtomicBridgeOffset = -112
    /// Pointer to shared memory header ByteLength (int64*).
    [<Literal>]
    let SharedLengthPtrOffset = -120
    /// Native bulk memory bridge (C-ABI helper).
    [<Literal>]
    let BulkBridgeOffset = -128
    /// Live instance table length (uint32 zero-extended to int64).
    [<Literal>]
    let TableLengthOffset = -136
    /// Native external table function bridge (C-ABI helper).
    [<Literal>]
    let ExternalTableBridgeOffset = -144

module internal TrapReason =
    [<Literal>]
    let OutOfBounds = 1L
    [<Literal>]
    let FuelExhausted = 2L
    [<Literal>]
    let Unreachable = 3L
    [<Literal>]
    let DivideByZero = 4L
    [<Literal>]
    let IntegerOverflow = 5L
    [<Literal>]
    let TableBounds = 6L
    [<Literal>]
    let NullElement = 7L
    [<Literal>]
    let SignatureMismatch = 8L
    [<Literal>]
    let InvalidConversion = 9L
    [<Literal>]
    let CallDepth = 10L
    [<Literal>]
    let ImportFailure = 11L
    [<Literal>]
    let UnalignedAtomic = 12L
    [<Literal>]
    let ExpectedSharedMemory = 13L

let private instancePointer instance (offset: int) =
    HL.Load(W64, LoadKind.stated ValueKind.RawAddr, HL.PtrAdd(instance, HL.Const (int64 offset)))

let private globalSlot instance index =
    HL.PtrAdd(instancePointer instance InstanceLayout.GlobalsOffset, HL.Const (int64 index * 8L))

/// Only validated native instances use checked memory. Legacy translation keeps
/// its existing pointer-based behavior for the trusted compiler tests.
type CheckedMemory = {
    MaxPages: int
    HostMemory: bool
    IsShared: bool
    TaggedBytes: bool
    Instance: HL.Expr
    RemainingDepth: Ident.Ident
    /// Hoisted linear-memory base and length for leaf functions.
    CachedMemory: struct (Ident.Ident * Ident.Ident) voption
    /// Set during translation; functions with no checked accesses need no exit.
    mutable HasBoundsGuard: bool
    /// Largest checked (u32 static offset + width) for each captured i32 base
    /// on the current straight-line success path. Never caches a backing address.
    mutable CheckedEnds: System.Collections.Generic.Dictionary<Ident.Ident, int64> voption
}

/// Block kind for control flow
type BlockKind =
    | BlockBlock    // Block: break exits, no continue
    | BlockLoop     // Loop: continue restarts, break exits
    | BlockIf       // If: similar to block

/// Compilation context
type Context = {
    /// Expression stack (top = head) - the key insight is we track Expr, not variables
    Stack: HL.Expr list
    /// Indexed by local.get, local.set and local.tee in every translated body.
    Locals: Js.IR.Ident.Ident[]
    /// Snapshots valid in the current straight-line translation segment.
    LocalSnapshots: System.Collections.Generic.Dictionary<int, Ident.Ident>
    /// Global variable names
    Globals: Js.IR.Ident.Ident list
    /// Memory base pointer expression
    MemBase: HL.Expr
    /// Bounds and per-instance trap flag for validated native execution.
    CheckedMemory: CheckedMemory option
    /// Number of enclosing HL.Block/HL.Loop scopes between a checked memory
    /// access and its function's shared out-of-bounds exit.
    ColdExitDepth: int
    CanonicalTypes: int[]
    TableLength: int

    /// Function table base pointer expression (for call_indirect)
    FuncTable: HL.Expr
    /// Module function types
    FuncTypes: Wasm.FuncType[]
    /// Type index for each function
    FuncTypeIndices: int[]
    /// Number of imported functions
    NumImportedFuncs: int
    /// Control flow block stack (head = depth 0)
    Blocks: BlockKind list
    /// Fresh variable counter
    FreshCounter: int ref
}

let fresh (ctx: Context) (prefix: string) =
    let n = !ctx.FreshCounter
    ctx.FreshCounter := n + 1
    sprintf "%s_%d" prefix n

let push (ctx: Context) (e: HL.Expr) =
    { ctx with Stack = e :: ctx.Stack }
/// A control boundary must not carry snapshots into or out of a nested scope.
let private resetLocalSnapshots (ctx: Context) =
    { ctx with LocalSnapshots = System.Collections.Generic.Dictionary<int, Ident.Ident>() }


/// Capture an operand when its instruction executes, rather than reevaluating
/// it after later local writes, calls, or linear-memory stores.
let private pushEvaluated (ctx: Context) (expr: HL.Expr) =
    let value = Ident.genStated (fresh ctx "operand") ValueKind.Int
    let wrap body = HL.Let([value], expr, body)
    wrap, push ctx (HL.Var value)

let pop (ctx: Context) =
    match ctx.Stack with
    | e :: rest -> e, { ctx with Stack = rest }
    | [] -> failwith "Stack underflow"

let pop2 (ctx: Context) =
    let b, ctx1 = pop ctx
    let a, ctx2 = pop ctx1
    a, b, ctx2

let popN (n: int) (ctx: Context) =
    let rec go n ctx acc =
        if n = 0 then (acc, ctx)
        else
            let e, ctx' = pop ctx
            go (n - 1) ctx' (e :: acc)
    go n ctx []

let peek (ctx: Context) =
    match ctx.Stack with
    | e :: _ -> e
    | [] -> failwith "Stack underflow"

// ============================================================================
// Instruction Translation
// ============================================================================

/// Compute effective memory address: memBase + addr + offset
let private memAddr (ctx: Context) (memArg: Wasm.MemArg) (addr: HL.Expr) =
    if memArg.Offset = 0 then
        HL.PtrAdd(ctx.MemBase, addr)
    else
        HL.PtrAdd(ctx.MemBase, HL.Op(IAdd W64, [addr; HL.Const (int64 memArg.Offset)]))

let private trap (memory: CheckedMemory) reason =
    HL.Seq(HL.Store(W32, instancePointer memory.Instance InstanceLayout.TrapOffset, HL.Const reason),
           HL.Return [HL.Const 0L])

/// Only an out-of-bounds Break may reach the trap after this block. A
/// fallthrough from the translated body must not masquerade as a bounds fault.
let private withColdExit memory body =
    if memory.HasBoundsGuard then
        HL.Seq(HL.Block(HL.Seq(body, HL.Return [HL.Const 0L])),
               trap memory TrapReason.OutOfBounds)
    else body

let private trapPending (memory: CheckedMemory) =
    HL.Load(W32, LoadKind.stated ValueKind.Int, instancePointer memory.Instance InstanceLayout.TrapOffset)

/// The same slot is used by every callee. Putting this guard inside HL.Loop
/// charges the first iteration and every Continue, whatever its label depth.
let private chargeFuel _fuel (memory: CheckedMemory) body =
    let ok =
        HL.semanticBuiltin Js.IR.SemanticDomains.WasmSemantics WasmEngine.WasmPack.chargeFuelBuiltinName
            [memory.Instance; HL.Const (int64 InstanceLayout.FuelOffset)]
    HL.IfRawBool(ok, body, trap memory TrapReason.FuelExhausted)

/// Depth belongs to the call chain, not the instance: sibling calls see the
/// same allowance even when a callee returns early. Work is shared by all calls.
let private guardEntry memory weight body =
    let slot = HL.PtrAdd(memory.Instance, HL.Const (int64 InstanceLayout.WorkOffset))
    let work = Ident.genStated "entry_work" ValueKind.Int
    let fuel = Ident.genStated "entry_fuel" ValueKind.Int
    let cost = HL.Const (int64 weight)
    let enough = HL.Op(ICmp(W64, Ge), [HL.Var work; cost])
    let debit = HL.Store(W64, slot, HL.Op(ISub W64, [HL.Var work; cost]))
    HL.IfRawBool(HL.Var memory.RemainingDepth,
                 HL.Let([work], HL.Load(W64, LoadKind.stated ValueKind.Int, slot),
                        HL.IfRawBool(enough, HL.Seq(debit, chargeFuel fuel memory body),
                                     trap memory TrapReason.FuelExhausted)),
                 trap memory TrapReason.CallDepth)

let private unsignedI32 value = HL.Op(IAnd W64, [value; HL.Const 0xffffffffL])

let private extendToI32 bits value =
    let shift = HL.Const (64L - bits)
    unsignedI32 (HL.Op(IShr W64, [HL.Op(IShl W64, [value; shift]); shift]))

let private popcountI32 ctx value =
    if System.Runtime.Intrinsics.X86.Popcnt.IsSupported then
        HL.Intrinsic(IPopcnt W32, [value])
    else
        // Parallel bit sums: count each pair, nibble, then byte. Multiplying
        // by 0x01010101 adds the four byte counts into the high byte.
        let bind expr body =
            let slot = Ident.genStated (fresh ctx "popcount") ValueKind.Int
            HL.Let([slot], expr, body (HL.Var slot))
        let mask x m = HL.Op(IAnd W32, [x; HL.Const m])
        let shr x n = HL.Op(IShrU W32, [x; HL.Const n])
        bind value (fun x ->
            bind (HL.Op(ISub W32, [x; mask (shr x 1L) 0x55555555L])) (fun pairs ->
                bind (HL.Op(IAdd W32, [mask pairs 0x33333333L; mask (shr pairs 2L) 0x33333333L])) (fun nibbles ->
                    let bytes = mask (HL.Op(IAdd W32, [nibbles; shr nibbles 4L])) 0x0f0f0f0fL
                    shr (HL.Op(IMul W32, [bytes; HL.Const 0x01010101L])) 24L)))

let private popcountI64 ctx value =
    if System.Runtime.Intrinsics.X86.Popcnt.X64.IsSupported then
        HL.Intrinsic(IPopcnt W64, [value])
    else
        let bind expr body =
            let slot = Ident.genStated (fresh ctx "popcount") ValueKind.Int
            HL.Let([slot], expr, body (HL.Var slot))
        let mask x m = HL.Op(IAnd W64, [x; HL.Const m])
        let shr x n = HL.Op(IShrU W64, [x; HL.Const n])
        bind value (fun x ->
            bind (HL.Op(ISub W64, [x; mask (shr x 1L) 0x5555555555555555L])) (fun pairs ->
                bind (HL.Op(IAdd W64, [mask pairs 0x3333333333333333L; mask (shr pairs 2L) 0x3333333333333333L])) (fun nibbles ->
                    let bytes = mask (HL.Op(IAdd W64, [nibbles; shr nibbles 4L])) 0x0f0f0f0f0f0f0f0fL
                    shr (HL.Op(IMul W64, [bytes; HL.Const 0x0101010101010101L])) 56L)))

let private extendToI64 bits value =
    let shift = HL.Const (64L - bits)
    HL.Op(IShr W64, [HL.Op(IShl W64, [value; shift]); shift])

let private zeroExtendToI64 bits value =
    HL.Op(IAnd W64, [value; HL.Const ((1L <<< int bits) - 1L)])

/// Float values travel as IEEE bits in ordinary Wasm stack slots. Bind a
/// computed operand once when several tests or operations must inspect it.
let private withBits ctx expr body =
    match expr with
    | HL.Var _ | HL.Lit _ -> body expr
    | _ ->
        let slot = Ident.genStated (fresh ctx "bits") ValueKind.Int
        HL.Let([slot], expr, body (HL.Var slot))

let private floatIsNaN width bits =
    let mask, infinity =
        if width = W32 then 0x7fffffffL, 0x7f800000L
        else 0x7fffffffffffffffL, 0x7ff0000000000000L
    HL.Op(ICmpU(width, Gt), [HL.Op(IAnd width, [bits; HL.Const mask]); HL.Const infinity])

let private floatComparison ctx width relation =
    let a, b, rest = pop2 ctx
    let cmp = if width = W32 then Float32Cmp else FloatCmp
    let result =
        withBits ctx a (fun x -> withBits ctx b (fun y ->
            // The machine's three-way comparison has no unordered result.
            let unordered = HL.Op(IOr W32, [floatIsNaN width x; floatIsNaN width y])
            let ordered = HL.Op(ICmp(W64, relation), [HL.Intrinsic(cmp, [x; y]); HL.Const 0L])
            HL.IfRawBool(unordered, HL.Const (if relation = Ne then 1L else 0L), ordered)))
    id, push rest result

let private floorF32 ctx operand =
    if System.Runtime.Intrinsics.X86.Sse41.IsSupported then
        HL.Intrinsic(Float32Floor, [operand])
    else
        // ROUNDSS is SSE4.1. With SSE2, truncate only in the range where the
        // integer and its predecessor are exactly representable as f32.
        withBits ctx operand (fun x ->
            let magnitude = HL.Op(IAnd W32, [x; HL.Const 0x7fffffffL])
            withBits ctx magnitude (fun mag ->
                let finiteSmall = HL.Op(ICmpU(W32, Lt), [mag; HL.Const 0x4b000000L]) // 2^23
                let nonzero = HL.Op(ICmp(W32, Ne), [mag; HL.Const 0L])
                let whole = HL.Intrinsic(Float32ToInt, [x])
                let rounded = HL.Intrinsic(Float32FromInt, [whole])
                let adjusted =
                    withBits ctx rounded (fun r ->
                        let below = HL.Op(ICmp(W64, Lt), [HL.Intrinsic(Float32Cmp, [x; r]); HL.Const 0L])
                        HL.IfRawBool(below, HL.Intrinsic(Float32Sub, [r; HL.Const 0x3f800000L]), r))
                // Zeros (including -0), large integral values and infinities
                // are unchanged; signaling NaNs must produce a quiet NaN.
                let unchanged = HL.IfRawBool(floatIsNaN W32 x, HL.Op(IOr W32, [x; HL.Const 0x00400000L]), x)
                HL.IfRawBool(HL.Op(IAnd W32, [finiteSmall; nonzero]), adjusted, unchanged)))

/// Unsigned values with their high bit set cannot be passed directly to the
/// signed machine conversion. Halve with a sticky low bit so rounding the
/// half has exactly the original tie direction, then double exactly.
let private unsignedI64ToF64 ctx value =
    withBits ctx value (fun x ->
        let half = HL.Op(IOr W64, [HL.Op(IShrU W64, [x; HL.Const 1L]); HL.Op(IAnd W64, [x; HL.Const 1L])])
        let twice = withBits ctx (HL.Intrinsic(FloatFromInt, [half])) (fun h -> HL.Intrinsic(FloatAdd, [h; h]))
        HL.IfRawBool(HL.Op(ICmp(W64, Lt), [x; HL.Const 0L]), twice, HL.Intrinsic(FloatFromInt, [x])))

/// unsignedI64ToF64 for f32: the sticky halving keeps the single rounding.
let private unsignedI64ToF32 ctx value =
    withBits ctx value (fun x ->
        let half = HL.Op(IOr W64, [HL.Op(IShrU W64, [x; HL.Const 1L]); HL.Op(IAnd W64, [x; HL.Const 1L])])
        let twice = withBits ctx (HL.Intrinsic(Float32FromInt, [half])) (fun h -> HL.Intrinsic(Float32Add, [h; h]))
        HL.IfRawBool(HL.Op(ICmp(W64, Lt), [x; HL.Const 0L]), twice, HL.Intrinsic(Float32FromInt, [x])))

let private checkedTruncI32 ctx memory width signed =
    let operand, rest = pop ctx
    let bits (n: double) =
        if width = W32 then int64 (System.BitConverter.SingleToInt32Bits(float32 n))
        else System.BitConverter.DoubleToInt64Bits(n)
    let convert = if width = W32 then Float32ToInt else FloatToInt
    let wrapBits, x =
        match operand with
        | HL.Var _ | HL.Lit _ -> id, operand
        | _ ->
            let slot = Ident.genStated (fresh ctx "bits") ValueKind.Int
            (fun body -> HL.Let([slot], operand, body)), HL.Var slot
    // Positive IEEE encodings increase with magnitude. Negative ones do
    // too, but start at signed INT_MIN (-0.0). Exclude infinities and NaNs
    // of either sign before conversion.
    let positiveLimit = if signed then 2147483648.0 else 4294967296.0
    let positive = HL.Op(ICmpU(width, Lt), [x; HL.Const (bits positiveLimit)])
    let negativeTest, negativeLimit =
        if not signed then Lt, -1.0
        elif width = W32 then Le, -2147483648.0 // no f32 between this and the next lower integer
        else Lt, -2147483649.0 // truncation toward zero admits the fractional interval
    let negative = HL.Op(ICmp(width, negativeTest), [x; HL.Const (bits negativeLimit)])
    let invalid = HL.IfRawBool(floatIsNaN width x, trap memory TrapReason.InvalidConversion,
                               trap memory TrapReason.IntegerOverflow)
    let wrap, operands = pushEvaluated rest (unsignedI32 (HL.Intrinsic(convert, [x])))
    let test = HL.Op(IOr W32, [positive; negative])
    (fun body -> wrapBits (HL.IfRawBool(test, wrap body, invalid))), operands

/// i64.trunc_f32/f64_s/u: trap outside the target range (NaN: invalid
/// conversion, otherwise integer overflow), as checkedTruncI32 does. The
/// machine conversion is signed: an unsigned operand at or above 2^63 is
/// converted after subtracting 2^63 (exact in both widths), then the high bit
/// is set again.
let private checkedTruncI64 ctx memory width signed =
    let operand, rest = pop ctx
    let bits (n: double) =
        if width = W32 then int64 (System.BitConverter.SingleToInt32Bits(float32 n))
        else System.BitConverter.DoubleToInt64Bits(n)
    let convert = if width = W32 then Float32ToInt else FloatToInt
    let subtract = if width = W32 then Float32Sub else FloatSub
    let slot = Ident.genStated (fresh ctx "bits") ValueKind.Int
    let x = HL.Var slot
    let positiveLimit = if signed then 9223372036854775808.0 else 18446744073709551616.0
    let positive = HL.Op(ICmpU(width, Lt), [x; HL.Const (bits positiveLimit)])
    // Neither width has a value strictly between -2^63 - 1 and -2^63.
    let negative =
        if signed then HL.Op(ICmp(width, Le), [x; HL.Const (bits -9223372036854775808.0)])
        else HL.Op(ICmp(width, Lt), [x; HL.Const (bits -1.0)])
    let invalid = HL.IfRawBool(floatIsNaN width x, trap memory TrapReason.InvalidConversion,
                               trap memory TrapReason.IntegerOverflow)
    let converted =
        if signed then HL.Intrinsic(convert, [x])
        else
            let high = bits 9223372036854775808.0
            // Signed: a negative operand (above -1, so it truncates to 0) is small.
            let small = HL.Op(ICmp(width, Lt), [x; HL.Const high])
            let reduced = HL.Intrinsic(convert, [HL.Intrinsic(subtract, [x; HL.Const high])])
            HL.IfRawBool(small, HL.Intrinsic(convert, [x]),
                         HL.Op(IOr W64, [reduced; HL.Const System.Int64.MinValue]))
    let wrap, operands = pushEvaluated rest converted
    let test = HL.Op(IOr W32, [positive; negative])
    (fun body -> HL.Let([slot], operand, HL.IfRawBool(test, wrap body, invalid))), operands

let private truncSatI32 ctx width signed operand =
    let bits (n: double) =
        if width = W32 then int64 (System.BitConverter.SingleToInt32Bits(float32 n))
        else System.BitConverter.DoubleToInt64Bits(n)
    let absMask = if width = W32 then 0x7fffffffL else 0x7fffffffffffffffL
    let infBits = if width = W32 then 0x7f800000L else 0x7ff0000000000000L
    let signBit = if width = W32 then 0x80000000L else System.Int64.MinValue
    let convert = if width = W32 then Float32ToInt else FloatToInt
    withBits ctx operand (fun x ->
        withBits ctx (HL.Op(IAnd W64, [x; HL.Const absMask])) (fun mag ->
            let isNaN = HL.Op(ICmpU(width, Gt), [mag; HL.Const infBits])
            let isNeg = HL.Op(ICmp(W64, Ne), [HL.Op(IAnd W64, [x; HL.Const signBit]); HL.Const 0L])
            if signed then
                let limit = bits 2147483648.0
                let over = HL.Op(ICmpU(width, Ge), [mag; HL.Const limit])
                let saturated = HL.IfRawBool(isNeg, HL.Const (int64 (uint32 System.Int32.MinValue)), HL.Const (int64 System.Int32.MaxValue))
                let converted = unsignedI32 (HL.Intrinsic(convert, [x]))
                HL.IfRawBool(isNaN, HL.Const 0L, HL.IfRawBool(over, saturated, converted))
            else
                let limit = bits 4294967296.0
                let over = HL.Op(ICmpU(width, Ge), [mag; HL.Const limit])
                let converted = unsignedI32 (HL.Intrinsic(convert, [x]))
                HL.IfRawBool(isNaN, HL.Const 0L, HL.IfRawBool(isNeg, HL.Const 0L, HL.IfRawBool(over, HL.Const 0xFFFFFFFFL, converted)))))

let private truncSatI64 ctx width signed operand =
    let bits (n: double) =
        if width = W32 then int64 (System.BitConverter.SingleToInt32Bits(float32 n))
        else System.BitConverter.DoubleToInt64Bits(n)
    let absMask = if width = W32 then 0x7fffffffL else 0x7fffffffffffffffL
    let infBits = if width = W32 then 0x7f800000L else 0x7ff0000000000000L
    let signBit = if width = W32 then 0x80000000L else System.Int64.MinValue
    let convert = if width = W32 then Float32ToInt else FloatToInt
    let subtract = if width = W32 then Float32Sub else FloatSub
    withBits ctx operand (fun x ->
        withBits ctx (HL.Op(IAnd W64, [x; HL.Const absMask])) (fun mag ->
            let isNaN = HL.Op(ICmpU(width, Gt), [mag; HL.Const infBits])
            let isNeg = HL.Op(ICmp(W64, Ne), [HL.Op(IAnd W64, [x; HL.Const signBit]); HL.Const 0L])
            if signed then
                let limit = bits 9223372036854775808.0
                let over = HL.Op(ICmpU(width, Ge), [mag; HL.Const limit])
                let saturated = HL.IfRawBool(isNeg, HL.Const System.Int64.MinValue, HL.Const System.Int64.MaxValue)
                HL.IfRawBool(isNaN, HL.Const 0L, HL.IfRawBool(over, saturated, HL.Intrinsic(convert, [x])))
            else
                let limit = bits 18446744073709551616.0
                let high = bits 9223372036854775808.0
                let over = HL.Op(ICmpU(width, Ge), [mag; HL.Const limit])
                let isHigh = HL.Op(ICmpU(width, Ge), [mag; HL.Const high])
                let reduced = HL.Intrinsic(convert, [HL.Intrinsic(subtract, [x; HL.Const high])])
                let highConverted = HL.Op(IOr W64, [reduced; HL.Const System.Int64.MinValue])
                let converted = HL.IfRawBool(isHigh, highConverted, HL.Intrinsic(convert, [x]))
                HL.IfRawBool(isNaN, HL.Const 0L, HL.IfRawBool(isNeg, HL.Const 0L, HL.IfRawBool(over, HL.Const -1L, converted)))))

/// Guard machine division before evaluating it, including when Wasm drops its result.
let private checkedDivision ctx memory width signed remainder =
    let a, b, rest = pop2 ctx
    let lhs = Ident.genStated (fresh ctx "dividend") ValueKind.Int
    let rhs = Ident.genStated (fresh ctx "divisor") ValueKind.Int
    let x, y = HL.Var lhs, HL.Var rhs
    let eq value n = HL.Op(ICmp(width, Eq), [value; HL.Const n])
    let operation =
        match signed, remainder with
        | true, true -> HL.IfRawBool(eq y -1L, HL.Const 0L, HL.Op(IRem width, [x; y]))
        | true, false -> HL.Op(IDiv width, [x; y])
        | false, true -> HL.Op(IRemU W64, [x; y])
        | false, false -> HL.Op(IDivU W64, [x; y])
    let wrap, operands = pushEvaluated rest operation
    let operand = if signed || width = W64 then id else unsignedI32
    let guard body =
        let success = wrap body
        let nonzero =
            if signed && not remainder then
                let minValue = if width = W32 then -2147483648L else System.Int64.MinValue
                let overflow = HL.Op(IAnd W32, [eq x minValue; eq y -1L])
                HL.IfRawBool(overflow, trap memory TrapReason.IntegerOverflow, success)
            else success
        HL.Let([lhs], operand a,
               HL.Let([rhs], operand b,
                      HL.IfRawBool(eq y 0L, trap memory TrapReason.DivideByZero, nonzero)))
    guard, operands

let private memoryLengthSlot memory =
    HL.PtrAdd(memory.Instance, HL.Const (int64 InstanceLayout.MemoryLengthOffset))

let private memoryLength memory =
    if memory.IsShared then
        HL.semanticBuiltin Js.IR.SemanticDomains.WasmSemantics WasmEngine.WasmPack.sharedMemoryLengthBuiltinName
            [memory.Instance; HL.Const (int64 InstanceLayout.SharedLengthPtrOffset)]
    else
        HL.Load(W64, LoadKind.stated ValueKind.Int, memoryLengthSlot memory)

let private memoryPages memory = HL.Op(IShrU W64, [memoryLength memory; HL.Const 16L])

// Decide while scanning instructions forward, not when their wrappers are
// applied in reverse. A successful earlier access proves every smaller end
// for that same captured base. Never hoist a later check above a side effect.
let private needsBoundsGuard (memory: CheckedMemory) (memArg: Wasm.MemArg) widthBytes addr =
    match addr with
    | HL.Var baseValue ->
        let ending = int64 (uint32 memArg.Offset) + int64 widthBytes
        let ends =
            match memory.CheckedEnds with
            | ValueSome ends -> ends
            | ValueNone ->
                let ends = System.Collections.Generic.Dictionary<Ident.Ident, int64>()
                memory.CheckedEnds <- ValueSome ends
                ends
        match ends.TryGetValue baseValue with
        | true, previous when previous >= ending -> false
        | _ -> ends.[baseValue] <- ending; true
    | _ -> true

/// The pack keeps a full unsigned u32 base plus unsigned u32 static offset in
/// a u64 effective address. For zero offset it truncates the captured operand
/// at the bounds check and backing access, avoiding the effective-address
/// builtin; atomic operands also avoid its intermediate binding.
/// The successful branch alone reads the backing, so growth or an import can
/// change both length and base between accesses.
let private checkedAddressWithAlign (ctx: Context) (memory: CheckedMemory)
                                    (memArg: Wasm.MemArg) widthBytes addr guard requireAligned success =
    let baseIsI32 = memArg.Offset = 0
    let atomic =
        match addr with HL.Var _ | HL.Lit _ -> true | _ -> false
    let builtin name args =
        HL.semanticBuiltin Js.IR.SemanticDomains.WasmSemantics name args
    let access effective =
        let body = success baseIsI32 effective
        let bounded =
            if not guard then body
            else
                memory.HasBoundsGuard <- true
                let inBounds =
                    if memory.IsShared then
                        builtin
                            (if baseIsI32 then WasmEngine.WasmPack.inBoundsBaseSharedBuiltinName
                             else WasmEngine.WasmPack.inBoundsSharedBuiltinName)
                            [memory.Instance; effective; HL.Const (int64 widthBytes);
                             HL.Const (int64 InstanceLayout.SharedLengthPtrOffset)]
                    else
                        match memory.CachedMemory with
                        | ValueSome(struct (_, cachedLen)) ->
                            builtin
                                (if baseIsI32 then WasmEngine.WasmPack.inBoundsBaseCachedBuiltinName
                                 else WasmEngine.WasmPack.inBoundsCachedBuiltinName)
                                [HL.Var cachedLen; effective; HL.Const (int64 widthBytes)]
                        | ValueNone ->
                            builtin
                                (if baseIsI32 then WasmEngine.WasmPack.inBoundsBaseBuiltinName
                                 else WasmEngine.WasmPack.inBoundsBuiltinName)
                                [memory.Instance; effective; HL.Const (int64 widthBytes);
                                 HL.Const (int64 InstanceLayout.MemoryLengthOffset)]
                HL.IfRawBool(inBounds, body, HL.Break(ctx.ColdExitDepth, []))
        if requireAligned && widthBytes > 1 then
            let aligned =
                builtin WasmEngine.WasmPack.atomicAlignedBuiltinName [effective; HL.Const (int64 widthBytes)]
            HL.IfRawBool(aligned, bounded, trap memory TrapReason.UnalignedAtomic)
        else bounded
    if baseIsI32 then
        if atomic then access addr
        else
            let captured = Ident.genStated (fresh ctx "address") ValueKind.Int
            HL.Let([captured], addr, access (HL.Var captured))
    else
        let effective = Ident.genStated (fresh ctx "effective") ValueKind.Int
        HL.Let([effective],
               builtin WasmEngine.WasmPack.effectiveBuiltinName
                   [addr; HL.Const (int64 (uint32 memArg.Offset))],
               access (HL.Var effective))

let private checkedAddress (ctx: Context) (memory: CheckedMemory)
                           (memArg: Wasm.MemArg) widthBytes addr guard success =
    checkedAddressWithAlign ctx memory memArg widthBytes addr guard false success

let private backingAddress memory baseIsI32 effective =
    match memory.CachedMemory with
    | ValueSome(struct (cachedBase, _)) ->
        HL.semanticBuiltin Js.IR.SemanticDomains.WasmSemantics
            (if baseIsI32 then WasmEngine.WasmPack.addressBaseCachedBuiltinName
             else WasmEngine.WasmPack.addressCachedBuiltinName)
            [HL.Var cachedBase; effective]
    | ValueNone ->
        HL.semanticBuiltin Js.IR.SemanticDomains.WasmSemantics
            (if baseIsI32 then WasmEngine.WasmPack.addressBaseBuiltinName
             else WasmEngine.WasmPack.addressBuiltinName)
            [memory.Instance; effective; HL.Const (int64 InstanceLayout.MemoryOffset); HL.Const 1L]

// A checked exported backing holds each logical byte in a 32-bit Smi slot.
// The in-bounds arm assembles bytes directly from the current instance base
// and effective offset; no raw physical-address value crosses the frontend.
let private loadTaggedBytes memory baseIsI32 effective count =
    match memory.CachedMemory with
    | ValueSome(struct (cachedBase, _)) ->
        HL.semanticBuiltin Js.IR.SemanticDomains.WasmSemantics
            (if baseIsI32 then WasmEngine.WasmPack.loadBaseCachedBuiltinName count
             else WasmEngine.WasmPack.loadCachedBuiltinName count)
            [HL.Var cachedBase; effective]
    | ValueNone ->
        HL.semanticBuiltin Js.IR.SemanticDomains.WasmSemantics
            (if baseIsI32 then WasmEngine.WasmPack.loadBaseBuiltinName count
             else WasmEngine.WasmPack.loadBuiltinName count)
            [memory.Instance; effective; HL.Const (int64 InstanceLayout.MemoryOffset)]

let private storeTaggedBytes memory baseIsI32 effective count value body =
    let call =
        match memory.CachedMemory with
        | ValueSome(struct (cachedBase, _)) ->
            HL.semanticBuiltin Js.IR.SemanticDomains.WasmSemantics
                (if baseIsI32 then WasmEngine.WasmPack.storeBaseCachedBuiltinName count
                 else WasmEngine.WasmPack.storeCachedBuiltinName count)
                [HL.Var cachedBase; effective; value]
        | ValueNone ->
            HL.semanticBuiltin Js.IR.SemanticDomains.WasmSemantics
                (if baseIsI32 then WasmEngine.WasmPack.storeBaseBuiltinName count
                 else WasmEngine.WasmPack.storeBuiltinName count)
                [memory.Instance; effective; HL.Const (int64 InstanceLayout.MemoryOffset); value]
    HL.Seq(call, body)


let private translateLoad (ctx: Context) memArg width widthBytes extend addr =
    let kind = LoadKind.stated ValueKind.Int
    match ctx.CheckedMemory with
    | None -> pushEvaluated ctx (extend (HL.Load(width, kind, memAddr ctx memArg addr)))
    | Some memory ->
        let value = Ident.genStated (fresh ctx "operand") ValueKind.Int
        let guard = needsBoundsGuard memory memArg widthBytes addr
        let wrap body =
            checkedAddress ctx memory memArg widthBytes addr guard (fun baseIsI32 effective ->
                let bits =
                    if memory.TaggedBytes then loadTaggedBytes memory baseIsI32 effective widthBytes
                    else HL.Load(width, kind, backingAddress memory baseIsI32 effective)
                HL.Let([value], extend bits, body))
        wrap, push ctx (HL.Var value)

let private translateStore (ctx: Context) memArg width widthBytes addr value =
    match ctx.CheckedMemory with
    | None -> fun body -> HL.Seq(HL.Store(width, memAddr ctx memArg addr, value), body)
    | Some memory ->
        let guard = needsBoundsGuard memory memArg widthBytes addr
        fun body ->
            checkedAddress ctx memory memArg widthBytes addr guard (fun baseIsI32 effective ->
                if memory.TaggedBytes then storeTaggedBytes memory baseIsI32 effective widthBytes value body
                else HL.Seq(HL.Store(width, backingAddress memory baseIsI32 effective, value), body))

let private withBoundOperand (ctx: Context) (prefix: string) (expr: HL.Expr) (body: HL.Expr -> HL.Expr) =
    match expr with
    | HL.Var _ | HL.Lit _ -> body expr
    | _ ->
        let slot = Ident.genStated (fresh ctx prefix) ValueKind.Int
        HL.Let([slot], expr, body (HL.Var slot))

let private translateAtomicLoad (ctx: Context) memArg widthBytes addr =
    let kind = LoadKind.stated ValueKind.Int
    match ctx.CheckedMemory with
    | None ->
        let width = match widthBytes with 1 -> W8 | 2 -> W16 | 4 -> W32 | _ -> W64
        pushEvaluated ctx (HL.Load(width, kind, memAddr ctx memArg addr))
    | Some memory ->
        let value = Ident.genStated (fresh ctx "atomic_load") ValueKind.Int
        let guard = needsBoundsGuard memory memArg widthBytes addr
        let wrap body =
            checkedAddressWithAlign ctx memory memArg widthBytes addr guard true (fun baseIsI32 effective ->
                let physAddr = backingAddress memory baseIsI32 effective
                let loaded =
                    HL.semanticBuiltin Js.IR.SemanticDomains.WasmSemantics
                        (WasmEngine.WasmPack.atomicLoadBuiltinName widthBytes) [physAddr]
                HL.Let([value], loaded, body))
        wrap, push ctx (HL.Var value)

let private translateAtomicStore (ctx: Context) memArg widthBytes addr value =
    match ctx.CheckedMemory with
    | None ->
        let width = match widthBytes with 1 -> W8 | 2 -> W16 | 4 -> W32 | _ -> W64
        fun body -> HL.Seq(HL.Store(width, memAddr ctx memArg addr, value), body)
    | Some memory ->
        let guard = needsBoundsGuard memory memArg widthBytes addr
        fun body ->
            withBoundOperand ctx "atomic_val" value (fun boundVal ->
                checkedAddressWithAlign ctx memory memArg widthBytes addr guard true (fun baseIsI32 effective ->
                    let physAddr = backingAddress memory baseIsI32 effective
                    let storeCall =
                        HL.semanticBuiltin Js.IR.SemanticDomains.WasmSemantics
                            (WasmEngine.WasmPack.atomicStoreBuiltinName widthBytes) [physAddr; boundVal]
                    HL.Seq(storeCall, body)))

let private translateAtomicRmw (ctx: Context) op widthBytes memArg addr value =
    match ctx.CheckedMemory with
    | None -> id, push ctx (HL.Const 0L)
    | Some memory ->
        let result = Ident.genStated (fresh ctx "atomic_rmw") ValueKind.Int
        let guard = needsBoundsGuard memory memArg widthBytes addr
        let wrap body =
            withBoundOperand ctx "atomic_val" value (fun boundVal ->
                checkedAddressWithAlign ctx memory memArg widthBytes addr guard true (fun baseIsI32 effective ->
                    let physAddr = backingAddress memory baseIsI32 effective
                    let rmwCall =
                        HL.semanticBuiltin Js.IR.SemanticDomains.WasmSemantics
                            (WasmEngine.WasmPack.atomicRmwBuiltinName op widthBytes) [physAddr; boundVal]
                    HL.Let([result], rmwCall, body)))
        wrap, push ctx (HL.Var result)

let private translateAtomicCmpXchg (ctx: Context) widthBytes memArg addr expected replacement =
    match ctx.CheckedMemory with
    | None -> id, push ctx (HL.Const 0L)
    | Some memory ->
        let result = Ident.genStated (fresh ctx "atomic_cmpxchg") ValueKind.Int
        let guard = needsBoundsGuard memory memArg widthBytes addr
        let wrap body =
            withBoundOperand ctx "atomic_exp" expected (fun boundExp ->
                withBoundOperand ctx "atomic_repl" replacement (fun boundRepl ->
                    checkedAddressWithAlign ctx memory memArg widthBytes addr guard true (fun baseIsI32 effective ->
                        let physAddr = backingAddress memory baseIsI32 effective
                        let casCall =
                            HL.semanticBuiltin Js.IR.SemanticDomains.WasmSemantics
                                (WasmEngine.WasmPack.atomicCmpXchgBuiltinName widthBytes)
                                [physAddr; boundExp; boundRepl]
                        HL.Let([result], casCall, body))))
        wrap, push ctx (HL.Var result)

let private translateAtomicNotify (ctx: Context) memArg addr count =
    match ctx.CheckedMemory with
    | None -> id, push ctx (HL.Const 0L)
    | Some memory ->
        let result = Ident.genStated (fresh ctx "atomic_notify") ValueKind.Int
        let guard = needsBoundsGuard memory memArg 4 addr
        let wrap body =
            withBoundOperand ctx "atomic_count" count (fun boundCount ->
                checkedAddressWithAlign ctx memory memArg 4 addr guard true (fun baseIsI32 effective ->
                    if memory.IsShared then
                        let physAddr = backingAddress memory baseIsI32 effective
                        let call =
                            HL.semanticBuiltin Js.IR.SemanticDomains.WasmSemantics
                                WasmEngine.WasmPack.atomicBridgeBuiltinName
                                [memory.Instance; HL.Const 0L; physAddr; unsignedI32 boundCount; HL.Const 0L;
                                 HL.Const (int64 InstanceLayout.AtomicBridgeOffset)]
                        HL.Let([result], unsignedI32 call, body)
                    else
                        HL.Let([result], HL.Const 0L, body)))
        wrap, push ctx (HL.Var result)

let private translateAtomicWait (ctx: Context) isWait64 memArg addr expected timeout =
    match ctx.CheckedMemory with
    | None -> id, push ctx (HL.Const 0L)
    | Some memory ->
        let widthBytes = if isWait64 then 8 else 4
        let result = Ident.genStated (fresh ctx "atomic_wait") ValueKind.Int
        let guard = needsBoundsGuard memory memArg widthBytes addr
        let wrap body =
            withBoundOperand ctx "atomic_exp" expected (fun boundExp ->
                withBoundOperand ctx "atomic_timeout" timeout (fun boundTimeout ->
                    checkedAddressWithAlign ctx memory memArg widthBytes addr guard true (fun baseIsI32 effective ->
                        if not memory.IsShared then
                            trap memory TrapReason.ExpectedSharedMemory
                        else
                            let physAddr = backingAddress memory baseIsI32 effective
                            let op = if isWait64 then 2L else 1L
                            let expArg = if isWait64 then boundExp else unsignedI32 boundExp
                            let call =
                                HL.semanticBuiltin Js.IR.SemanticDomains.WasmSemantics
                                    WasmEngine.WasmPack.atomicBridgeBuiltinName
                                    [memory.Instance; HL.Const op; physAddr; expArg; boundTimeout;
                                     HL.Const (int64 InstanceLayout.AtomicBridgeOffset)]
                            HL.Let([result], unsignedI32 call, body))))
        wrap, push ctx (HL.Var result)

let private translateBulkMemory (ctx: Context) (op: int64) (dataIdx: int) d s n =
    match ctx.CheckedMemory with
    | None -> id, ctx
    | Some memory ->
        let opAndIdx = op ||| (int64 (uint32 dataIdx) <<< 32)
        let trapCode = Ident.genStated (fresh ctx "bulk_trap") ValueKind.Int
        let wrap body =
            withBoundOperand ctx "bulk_d" d (fun boundD ->
                withBoundOperand ctx "bulk_s" s (fun boundS ->
                    withBoundOperand ctx "bulk_n" n (fun boundN ->
                        let dstAndSrc =
                            HL.Op(IOr W64, [unsignedI32 boundD; HL.Op(IShl W64, [unsignedI32 boundS; HL.Const 32L])])
                        let call =
                            HL.semanticBuiltin Js.IR.SemanticDomains.WasmSemantics WasmEngine.WasmPack.bulkBridgeBuiltinName
                                [memory.Instance; HL.Const opAndIdx; dstAndSrc; unsignedI32 boundN;
                                 HL.Const (int64 InstanceLayout.BulkBridgeOffset)]
                        HL.Let([trapCode], call, HL.IfRawBool(HL.Var trapCode, trap memory TrapReason.OutOfBounds, body)))))
        wrap, ctx

let private translateDataDrop (ctx: Context) (dataIdx: int) =
    match ctx.CheckedMemory with
    | None -> id, ctx
    | Some memory ->
        let opAndIdx = 3L ||| (int64 (uint32 dataIdx) <<< 32)
        let dummy = Ident.genStated (fresh ctx "data_drop") ValueKind.Int
        let call =
            HL.semanticBuiltin Js.IR.SemanticDomains.WasmSemantics WasmEngine.WasmPack.bulkBridgeBuiltinName
                [memory.Instance; HL.Const opAndIdx; HL.Const 0L; HL.Const 0L;
                 HL.Const (int64 InstanceLayout.BulkBridgeOffset)]
        (fun body -> HL.Let([dummy], call, body)), ctx

let private descriptor memory offset =
    HL.PtrAdd(instancePointer memory.Instance InstanceLayout.LinkTableOffset, offset)

let private linkedCall memory desc args =
    let address = HL.Load(W64, LoadKind.stated ValueKind.Int, desc)
    let depth = HL.Op(ISub W64, [HL.Var memory.RemainingDepth; HL.Const 1L])
    HL.semanticBuiltin Js.IR.SemanticDomains.WasmSemantics InstanceLayout.LinkBuiltin
        (address :: memory.Instance :: depth :: args)

let private importFunctionTypes (m: Wasm.Module) =
    m.Imports |> List.choose (fun imp ->
        match imp.Desc with Wasm.ImportFunc ti -> Some ti | _ -> None)

let private functionName importCount index =
    if index < importCount then Ident.genStated (sprintf "__wasm_import_%d" index) ValueKind.Int
    else Ident.genStated (sprintf "__wasm_func_%d" (index - importCount)) ValueKind.Int

/// A callee's guard returns from that callee only. Every direct caller must
/// inspect the shared flag before any continuation (including another store).
let private translateCall (ctx: Context) (funcType: Wasm.FuncType)
                          callExpr =
    match ctx.CheckedMemory with
    | None ->
        if not funcType.Results.IsEmpty then pushEvaluated ctx callExpr
        else (fun body -> HL.Seq(callExpr, body)), ctx
    | Some memory ->
        memory.CheckedEnds <- ValueNone
        let value = Ident.genStated (fresh ctx "call_result") ValueKind.Int
        let wrap body =
            HL.Let([value], callExpr,
                   HL.IfRawBool(trapPending memory, HL.Return [HL.Const 0L], body))
        wrap, (if funcType.Results.IsEmpty then ctx else push ctx (HL.Var value))

/// Translate a single instruction
/// Returns: continuation function that wraps the rest of the code
/// The continuation pattern handles local.set which needs to wrap subsequent code
let private translateLeaf (ctx: Context) (instr: Wasm.Instr) : (HL.Expr -> HL.Expr) * Context =
    match instr with
    // ========== Constants ==========
    // Push constant expressions directly onto the stack
    | Wasm.I32Const n ->
        id, push ctx (HL.Const (int64 n))

    | Wasm.I64Const n ->
        id, push ctx (HL.Const n)

    | Wasm.F32Const n ->
        let bits = System.BitConverter.SingleToInt32Bits(n)
        id, push ctx (HL.Const (int64 (uint32 bits)))

    | Wasm.F64Const n ->
        let bits = System.BitConverter.DoubleToInt64Bits(n)
        id, push ctx (HL.Const bits)

    // ========== Local Variables ==========
    // local.get snapshots the local at this instruction, even if later code writes it.
    | Wasm.LocalGet idx ->
        match ctx.LocalSnapshots.TryGetValue idx with
        | true, snapshot -> id, push ctx (HL.Var snapshot)
        | false, _ ->
            let snapshot = Ident.genStated (fresh ctx "operand") ValueKind.Int
            ctx.LocalSnapshots.[idx] <- snapshot
            (fun body -> HL.Let([snapshot], HL.Var ctx.Locals.[idx], body)),
            push ctx (HL.Var snapshot)

    // local.set pops value and wraps rest in Set expression
    | Wasm.LocalSet idx ->
        let local = ctx.Locals.[idx]
        let value, ctx1 = pop ctx
        ctx.LocalSnapshots.Remove idx |> ignore
        let wrap body = HL.Seq(HL.Set(local, value), body)
        wrap, ctx1

    // Evaluate the value exactly once: a later local.set must not change the
    // value left on the operand stack by tee.
    | Wasm.LocalTee idx ->
        let local = ctx.Locals.[idx]
        let value, ctx1 = pop ctx
        let captured = Ident.genStated (fresh ctx "tee") ValueKind.Int
        ctx.LocalSnapshots.[idx] <- captured
        let wrap body = HL.Let([captured], value, HL.Seq(HL.Set(local, HL.Var captured), body))
        wrap, push ctx1 (HL.Var captured)

    // ========== Global Variables ==========
    | Wasm.GlobalGet idx ->
        let value =
            match ctx.CheckedMemory with
            | Some state -> HL.Load(W32, LoadKind.stated ValueKind.Int, globalSlot state.Instance idx)
            | None -> HL.Var ctx.Globals.[idx]
        pushEvaluated ctx value

    | Wasm.GlobalSet idx ->
        let value, ctx1 = pop ctx
        let write =
            match ctx.CheckedMemory with
            | Some state -> HL.Store(W32, globalSlot state.Instance idx, value)
            | None -> HL.Set(ctx.Globals.[idx], value)
        let wrap body = HL.Seq(write, body)
        wrap, ctx1

    // ========== i32 Arithmetic ==========
    // These are pure operations - just build nested expressions
    | Wasm.I32Add ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IAdd W32, [a; b]))

    | Wasm.I32Sub ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ISub W32, [a; b]))

    | Wasm.I32Mul ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IMul W32, [a; b]))

    | Wasm.I32DivS ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IDiv W32, [a; b]))

    | Wasm.I32DivU ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IDivU W32, [a; b]))

    | Wasm.I32RemS ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IRem W32, [a; b]))

    | Wasm.I32RemU ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IRemU W32, [a; b]))

    | Wasm.I32And ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IAnd W32, [a; b]))

    | Wasm.I32Or ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IOr W32, [a; b]))

    | Wasm.I32Xor ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IXor W32, [a; b]))

    | Wasm.I32Shl ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IShl W32, [a; b]))

    | Wasm.I32ShrS ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IShr W32, [a; b]))

    | Wasm.I32ShrU ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IShrU W32, [a; b]))

    // ========== i32 Comparison ==========
    | Wasm.I32Eqz ->
        let a, ctx1 = pop ctx
        id, push ctx1 (HL.Op(ICmp(W32, Eq), [a; HL.Const 0L]))

    | Wasm.I32Eq ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmp(W32, Eq), [a; b]))

    | Wasm.I32Ne ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmp(W32, Ne), [a; b]))

    | Wasm.I32LtS ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmp(W32, Lt), [a; b]))

    | Wasm.I32LtU ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmpU(W32, Lt), [a; b]))

    | Wasm.I32GtS ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmp(W32, Gt), [a; b]))

    | Wasm.I32GtU ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmpU(W32, Gt), [a; b]))

    | Wasm.I32LeS ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmp(W32, Le), [a; b]))

    | Wasm.I32LeU ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmpU(W32, Le), [a; b]))

    | Wasm.I32GeS ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmp(W32, Ge), [a; b]))

    | Wasm.I32GeU ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmpU(W32, Ge), [a; b]))

    // ========== i64 Arithmetic ==========
    | Wasm.I64Add ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IAdd W64, [a; b]))

    | Wasm.I64Sub ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ISub W64, [a; b]))

    | Wasm.I64Mul ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IMul W64, [a; b]))

    | Wasm.I64DivS ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IDiv W64, [a; b]))

    | Wasm.I64DivU ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IDivU W64, [a; b]))

    | Wasm.I64RemS ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IRem W64, [a; b]))

    | Wasm.I64RemU ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IRemU W64, [a; b]))

    | Wasm.I64And ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IAnd W64, [a; b]))

    | Wasm.I64Or ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IOr W64, [a; b]))

    | Wasm.I64Xor ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IXor W64, [a; b]))

    | Wasm.I64Shl ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IShl W64, [a; b]))

    | Wasm.I64ShrS ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IShr W64, [a; b]))

    | Wasm.I64ShrU ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IShrU W64, [a; b]))

    // ========== i64 Comparison ==========
    | Wasm.I64Eqz ->
        let a, ctx1 = pop ctx
        id, push ctx1 (HL.Op(ICmp(W64, Eq), [a; HL.Const 0L]))

    | Wasm.I64Eq ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmp(W64, Eq), [a; b]))

    | Wasm.I64Ne ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmp(W64, Ne), [a; b]))

    | Wasm.I64LtS ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmp(W64, Lt), [a; b]))

    | Wasm.I64LtU ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmpU(W64, Lt), [a; b]))

    | Wasm.I64GtS ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmp(W64, Gt), [a; b]))

    | Wasm.I64GtU ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmpU(W64, Gt), [a; b]))

    | Wasm.I64LeS ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmp(W64, Le), [a; b]))

    | Wasm.I64LeU ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmpU(W64, Le), [a; b]))

    | Wasm.I64GeS ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmp(W64, Ge), [a; b]))

    | Wasm.I64GeU ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmpU(W64, Ge), [a; b]))

    // ========== Memory Operations ==========
    | Wasm.I32Load memArg | Wasm.F32Load memArg ->
        let addr, ctx1 = pop ctx
        translateLoad ctx1 memArg W32 4 id addr

    | Wasm.I64Load memArg | Wasm.F64Load memArg ->
        let addr, ctx1 = pop ctx
        translateLoad ctx1 memArg W64 8 id addr

    | Wasm.I32Load8S memArg ->
        let addr, ctx1 = pop ctx
        translateLoad ctx1 memArg W8 1 (extendToI32 8L) addr

    | Wasm.I32Load8U memArg ->
        let addr, ctx1 = pop ctx
        translateLoad ctx1 memArg W8 1 id addr

    | Wasm.I32Load16S memArg ->
        let addr, ctx1 = pop ctx
        translateLoad ctx1 memArg W16 2 (extendToI32 16L) addr

    | Wasm.I32Load16U memArg ->
        let addr, ctx1 = pop ctx
        translateLoad ctx1 memArg W16 2 id addr

    | Wasm.I64Load8S memArg ->
        let addr, ctx1 = pop ctx
        translateLoad ctx1 memArg W8 1 (extendToI64 8L) addr

    | Wasm.I64Load8U memArg ->
        let addr, ctx1 = pop ctx
        translateLoad ctx1 memArg W8 1 (zeroExtendToI64 8L) addr

    | Wasm.I64Load16S memArg ->
        let addr, ctx1 = pop ctx
        translateLoad ctx1 memArg W16 2 (extendToI64 16L) addr

    | Wasm.I64Load16U memArg ->
        let addr, ctx1 = pop ctx
        translateLoad ctx1 memArg W16 2 (zeroExtendToI64 16L) addr

    | Wasm.I64Load32S memArg ->
        let addr, ctx1 = pop ctx
        translateLoad ctx1 memArg W32 4 (extendToI64 32L) addr

    | Wasm.I64Load32U memArg ->
        let addr, ctx1 = pop ctx
        translateLoad ctx1 memArg W32 4 (zeroExtendToI64 32L) addr

    | Wasm.I32Store memArg | Wasm.F32Store memArg ->
        let value, ctx1 = pop ctx
        let addr, ctx2 = pop ctx1
        translateStore ctx2 memArg W32 4 addr value, ctx2

    | Wasm.I64Store memArg | Wasm.F64Store memArg ->
        let value, ctx1 = pop ctx
        let addr, ctx2 = pop ctx1
        translateStore ctx2 memArg W64 8 addr value, ctx2

    | Wasm.I32Store8 memArg ->
        let value, ctx1 = pop ctx
        let addr, ctx2 = pop ctx1
        translateStore ctx2 memArg W8 1 addr value, ctx2

    | Wasm.I32Store16 memArg ->
        let value, ctx1 = pop ctx
        let addr, ctx2 = pop ctx1
        translateStore ctx2 memArg W16 2 addr value, ctx2

    | Wasm.I64Store8 memArg ->
        let value, ctx1 = pop ctx
        let addr, ctx2 = pop ctx1
        translateStore ctx2 memArg W8 1 addr value, ctx2

    | Wasm.I64Store16 memArg ->
        let value, ctx1 = pop ctx
        let addr, ctx2 = pop ctx1
        translateStore ctx2 memArg W16 2 addr value, ctx2

    | Wasm.I64Store32 memArg ->
        let value, ctx1 = pop ctx
        let addr, ctx2 = pop ctx1
        translateStore ctx2 memArg W32 4 addr value, ctx2

    | Wasm.MemorySize ->
        match ctx.CheckedMemory with
        | Some memory -> pushEvaluated ctx (memoryPages memory)
        | None -> id, push ctx (HL.Const 1L)

    | Wasm.MemoryGrow ->
        let delta, rest = pop ctx
        match ctx.CheckedMemory with
        | None -> id, push rest (HL.Const -1L)
        | Some memory when memory.IsShared ->
            memory.CheckedEnds <- ValueNone
            let call =
                HL.semanticBuiltin Js.IR.SemanticDomains.WasmSemantics WasmEngine.WasmPack.sharedMemoryGrowBuiltinName
                    [memory.Instance; delta; HL.Const (int64 memory.MaxPages); HL.Const (int64 InstanceLayout.SharedLengthPtrOffset)]
            pushEvaluated rest (unsignedI32 call)
        | Some memory when memory.HostMemory ->
            memory.CheckedEnds <- ValueNone
            let args = Ident.genStated (fresh ctx "grow_args") ValueKind.RawAddr
            let result = Ident.genStated (fresh ctx "grow_result") ValueKind.Int
            let deltaSlot = Ident.genStated (fresh ctx "grow_delta") ValueKind.Int
            let store i value =
                HL.Store(W64, HL.PtrAdd(HL.Var args, HL.Const (8L * int64 i)), value)
            let publishDepth =
                HL.Store(W64, HL.PtrAdd(memory.Instance, HL.Const (int64 InstanceLayout.DepthOffset)),
                         HL.Op(ISub W64, [HL.Var memory.RemainingDepth; HL.Const 1L]))
            let call =
                HL.semanticBuiltin Js.IR.SemanticDomains.WasmSemantics InstanceLayout.ImportBuiltin [memory.Instance]
            let wrap body =
                HL.Let([deltaSlot], unsignedI32 delta,
                       HL.Let([args], instancePointer memory.Instance InstanceLayout.ArgsOffset,
                              HL.Seq(store 0 (HL.Const -1L),
                                     HL.Seq(store 1 (HL.Var deltaSlot),
                                            HL.Seq(publishDepth,
                                                   HL.Let([result], call,
                                                          HL.IfRawBool(trapPending memory,
                                                                       HL.Return [HL.Const 0L],
                                                                       body)))))))
            wrap, push rest (unsignedI32 (HL.Var result))
        | Some memory ->
            memory.CheckedEnds <- ValueNone
            let old = Ident.genStated (fresh ctx "old_pages") ValueKind.Int
            let requested = Ident.genStated (fresh ctx "requested_pages") ValueKind.Int
            // A bounded page count plus a zero-extended u32 cannot overflow u64.
            let sum = HL.Op(IAdd W64, [HL.Var old; unsignedI32 delta])
            let fits = HL.Op(ICmpU(W64, Le), [HL.Var requested; HL.Const (int64 memory.MaxPages)])
            let bytes = HL.Op(IShl W64, [HL.Var requested; HL.Const 16L])
            let publish = HL.Store(W64, memoryLengthSlot memory, bytes)
            let result =
                HL.Let([old], memoryPages memory,
                       HL.Let([requested], sum,
                              HL.IfRawBool(fits, HL.Seq(publish, HL.Var old), HL.Const -1L)))
            pushEvaluated rest result

    // ========== Parametric ==========
    | Wasm.Drop ->
        let _, ctx1 = pop ctx
        id, ctx1

    | Wasm.Select ->
        let cond, ctx1 = pop ctx
        let falseVal, ctx2 = pop ctx1
        let trueVal, ctx3 = pop ctx2
        let test = HL.Op(ICmp(W32, Ne), [cond; HL.Const 0L])
        pushEvaluated ctx3 (HL.IfRawBool(test, trueVal, falseVal))

    // ========== Control Flow ==========
    | Wasm.Nop ->
        id, ctx

    | Wasm.Unreachable ->
        // Trap - return 0
        id, { ctx with Stack = [HL.Return [HL.Const 0L]] }

    | Wasm.Block _ | Wasm.Loop _ | Wasm.If _ -> invalidOp "Structured instruction in leaf translation"

    | Wasm.Br labelIdx ->
        // Branch to label at depth labelIdx
        // In WASM, br to a block exits it, br to a loop continues it
        let targetKind = ctx.Blocks.[labelIdx]
        match targetKind with
        | BlockLoop ->
            // br to loop = continue (restart loop)
            id, { ctx with Stack = [HL.Continue labelIdx] }
        | BlockBlock | BlockIf ->
            // br to block = break (exit block with value if any)
            let value =
                match ctx.Stack with
                | v :: _ -> v
                | [] -> HL.Const 0L
            id, { ctx with Stack = [HL.Break(labelIdx, [value])] }

    | Wasm.BrIf labelIdx ->
        // br_if: if condition is true, branch; otherwise continue with next instruction
        // This returns a wrap function that wraps the continuation in an If
        let cond, ctx1 = pop ctx
        let targetKind = ctx.Blocks.[labelIdx]
        match targetKind with
        | BlockLoop ->
            // Conditional continue: if cond then continue else <rest>
            let wrap rest = HL.IfRawBool(cond, HL.Continue labelIdx, rest)
            wrap, ctx1
        | BlockBlock | BlockIf ->
            // Conditional break: if cond then break else <rest>
            let value =
                match ctx1.Stack with
                | v :: _ -> v
                | [] -> HL.Const 0L
            let wrap rest = HL.IfRawBool(cond, HL.Break(labelIdx, [value]), rest)
            wrap, ctx1

    | Wasm.Return ->
        let value =
            match ctx.Stack with
            | v :: _ -> v
            | [] -> HL.Const 0L
        id, { ctx with Stack = [HL.Return [value]] }

    | Wasm.Call funcIdx ->
        let funcType = ctx.FuncTypes.[ctx.FuncTypeIndices.[funcIdx]]
        let args, rest = popN funcType.Params.Length ctx
        let call =
            match ctx.CheckedMemory with
            | Some memory -> linkedCall memory (descriptor memory (HL.Const (int64 funcIdx * 16L))) args
            | None -> HL.WasmCall(HL.Var (functionName ctx.NumImportedFuncs funcIdx), ctx.MemBase :: args)
        translateCall rest funcType call

    | Wasm.CallIndirect(typeIdx, _tableIdx) ->
        let funcType = ctx.FuncTypes.[typeIdx]
        let tableIdx, ctx1 = pop ctx
        let args, ctx2 = popN funcType.Params.Length ctx1
        match ctx.CheckedMemory with
        | Some memory ->
            let bounded = Ident.genStated (fresh ctx "table_index") ValueKind.Int
            let target = Ident.genStated (fresh ctx "table_target") ValueKind.Int
            let desc = Ident.genStated (fresh ctx "descriptor") ValueKind.RawAddr
            let slot = HL.PtrAdd(instancePointer memory.Instance InstanceLayout.TableOffset,
                                 HL.Op(IMul W64, [HL.Var bounded; HL.Const 4L]))
            let tableLen = HL.Load(W64, LoadKind.stated ValueKind.Int,
                                   HL.PtrAdd(memory.Instance, HL.Const (int64 InstanceLayout.TableLengthOffset)))
            let inBounds = HL.Op(ICmpU(W64, Lt), [HL.Var bounded; tableLen])
            let isNull = HL.Op(ICmp(W32, Eq), [HL.Var target; HL.Const -1L])
            let typeId = HL.Load(W32, LoadKind.stated ValueKind.Int, HL.PtrAdd(HL.Var desc, HL.Const 8L))
            let matches = HL.Op(ICmp(W32, Eq), [typeId; HL.Const (int64 ctx.CanonicalTypes.[typeIdx])])
            let invoke, after = translateCall ctx2 funcType (linkedCall memory (HL.Var desc) args)
            let wrap body =
                let checkedType =
                    HL.Let([desc], descriptor memory (HL.Op(IMul W64, [HL.Var target; HL.Const 16L])),
                           HL.IfRawBool(matches, invoke body, trap memory TrapReason.SignatureMismatch))
                let checkedSlot =
                    HL.Let([target], HL.Load(W32, LoadKind.stated ValueKind.Int, slot),
                           HL.IfRawBool(isNull, trap memory TrapReason.NullElement, checkedType))
                HL.Let([bounded], unsignedI32 tableIdx,
                       HL.IfRawBool(inBounds, checkedSlot, trap memory TrapReason.TableBounds))
            wrap, after
        | None ->
            // Preserve the legacy trusted compiler's pointer-based table.
            let offset = HL.Op(IMul W64, [tableIdx; HL.Const 8L])
            let addr = HL.Load(W64, LoadKind.stated ValueKind.Int, HL.PtrAdd(ctx.FuncTable, offset))
            let callExpr = HL.WasmCall(addr, ctx.MemBase :: args)
            if funcType.Results.Length > 0 then pushEvaluated ctx2 callExpr
            else
                let wrap rest = HL.Seq(callExpr, rest)
                wrap, ctx2

    // ========== i32 Bit Operations ==========
    | Wasm.I32Clz ->
        let a, ctx1 = pop ctx
        // The intrinsic tests the entire machine word for zero before BSR.
        id, push ctx1 (HL.Intrinsic(IClz W32, [unsignedI32 a]))

    | Wasm.I32Ctz ->
        let a, ctx1 = pop ctx
        id, push ctx1 (HL.Intrinsic(ICtz W32, [unsignedI32 a]))

    | Wasm.I32Popcnt ->
        let a, ctx1 = pop ctx
        id, push ctx1 (popcountI32 ctx1 a)

    | Wasm.I32Rotl ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Intrinsic(IRotl W32, [a; b]))

    | Wasm.I32Rotr ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Intrinsic(IRotr W32, [a; b]))

    // ========== i64 Bit Operations ==========
    | Wasm.I64Clz ->
        let a, ctx1 = pop ctx
        id, push ctx1 (HL.Intrinsic(IClz W64, [a]))

    | Wasm.I64Ctz ->
        let a, ctx1 = pop ctx
        id, push ctx1 (HL.Intrinsic(ICtz W64, [a]))

    | Wasm.I64Popcnt ->
        let a, ctx1 = pop ctx
        id, push ctx1 (popcountI64 ctx1 a)

    | Wasm.I64Rotl ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Intrinsic(IRotl W64, [a; b]))

    | Wasm.I64Rotr ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Intrinsic(IRotr W64, [a; b]))

    // ========== f32 Arithmetic ==========
    | Wasm.F32Add ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Intrinsic(Float32Add, [a; b]))

    | Wasm.F32Sub ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Intrinsic(Float32Sub, [a; b]))

    | Wasm.F32Mul ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Intrinsic(Float32Mul, [a; b]))

    | Wasm.F32Div ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Intrinsic(Float32Div, [a; b]))

    | Wasm.F32Sqrt ->
        let a, ctx1 = pop ctx
        id, push ctx1 (HL.Intrinsic(Float32Sqrt, [a]))

    | Wasm.F32Min ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Intrinsic(Float32Min, [a; b]))

    | Wasm.F32Max ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Intrinsic(Float32Max, [a; b]))

    | Wasm.F32Abs ->
        let a, ctx1 = pop ctx
        // Clear sign bit: AND with 0x7FFFFFFF
        id, push ctx1 (HL.Op(IAnd W64, [a; HL.Const 0x7FFFFFFFL]))

    | Wasm.F32Neg ->
        let a, ctx1 = pop ctx
        // Flip sign bit: XOR with 0x80000000
        id, push ctx1 (HL.Op(IXor W64, [a; HL.Const 0x80000000L]))

    | Wasm.F32Ceil ->
        let a, ctx1 = pop ctx
        id, push ctx1 (HL.Intrinsic(Float32Ceil, [a]))

    | Wasm.F32Floor ->
        let a, ctx1 = pop ctx
        id, push ctx1 (floorF32 ctx a)

    | Wasm.F32Trunc ->
        let a, ctx1 = pop ctx
        id, push ctx1 (HL.Intrinsic(Float32Trunc, [a]))

    | Wasm.F32Nearest ->
        let a, ctx1 = pop ctx
        id, push ctx1 (HL.Intrinsic(Float32Nearest, [a]))

    | Wasm.F32Copysign ->
        let a, b, ctx1 = pop2 ctx
        // (a AND 0x7FFFFFFF) OR (b AND 0x80000000)
        let mag = HL.Op(IAnd W64, [a; HL.Const 0x7FFFFFFFL])
        let sign = HL.Op(IAnd W64, [b; HL.Const 0x80000000L])
        id, push ctx1 (HL.Op(IOr W64, [mag; sign]))

    // ========== f64 Arithmetic ==========
    | Wasm.F64Add ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Intrinsic(FloatAdd, [a; b]))

    | Wasm.F64Sub ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Intrinsic(FloatSub, [a; b]))

    | Wasm.F64Mul ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Intrinsic(FloatMul, [a; b]))

    | Wasm.F64Div ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Intrinsic(FloatDiv, [a; b]))

    | Wasm.F64Sqrt ->
        let a, ctx1 = pop ctx
        id, push ctx1 (HL.Intrinsic(FloatSqrt, [a]))

    | Wasm.F64Min ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Intrinsic(FloatMin, [a; b]))

    | Wasm.F64Max ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Intrinsic(FloatMax, [a; b]))

    | Wasm.F64Abs ->
        let a, ctx1 = pop ctx
        // Clear sign bit: AND with 0x7FFFFFFFFFFFFFFF
        id, push ctx1 (HL.Op(IAnd W64, [a; HL.Const 0x7FFFFFFFFFFFFFFFL]))

    | Wasm.F64Neg ->
        let a, ctx1 = pop ctx
        // Flip sign bit: XOR with 0x8000000000000000
        id, push ctx1 (HL.Op(IXor W64, [a; HL.Const System.Int64.MinValue]))

    | Wasm.F64Ceil ->
        let a, ctx1 = pop ctx
        id, push ctx1 (HL.Intrinsic(FloatCeil, [a]))

    | Wasm.F64Floor ->
        let a, ctx1 = pop ctx
        id, push ctx1 (HL.Intrinsic(FloatFloor, [a]))

    | Wasm.F64Trunc ->
        let a, ctx1 = pop ctx
        id, push ctx1 (HL.Intrinsic(FloatTrunc, [a]))

    | Wasm.F64Nearest ->
        let a, ctx1 = pop ctx
        id, push ctx1 (HL.Intrinsic(FloatNearest, [a]))

    | Wasm.F64Copysign ->
        let a, b, ctx1 = pop2 ctx
        // (a AND 0x7FFFFFFFFFFFFFFF) OR (b AND 0x8000000000000000)
        let mag = HL.Op(IAnd W64, [a; HL.Const 0x7FFFFFFFFFFFFFFFL])
        let sign = HL.Op(IAnd W64, [b; HL.Const System.Int64.MinValue])
        id, push ctx1 (HL.Op(IOr W64, [mag; sign]))

    // ========== Floating comparisons ==========
    | Wasm.F32Eq -> floatComparison ctx W32 Eq
    | Wasm.F32Ne -> floatComparison ctx W32 Ne
    | Wasm.F32Lt -> floatComparison ctx W32 Lt
    | Wasm.F32Gt -> floatComparison ctx W32 Gt
    | Wasm.F32Le -> floatComparison ctx W32 Le
    | Wasm.F32Ge -> floatComparison ctx W32 Ge
    | Wasm.F64Eq -> floatComparison ctx W64 Eq
    | Wasm.F64Ne -> floatComparison ctx W64 Ne
    | Wasm.F64Lt -> floatComparison ctx W64 Lt
    | Wasm.F64Gt -> floatComparison ctx W64 Gt
    | Wasm.F64Le -> floatComparison ctx W64 Le
    | Wasm.F64Ge -> floatComparison ctx W64 Ge

    // ========== Conversions ==========
    | Wasm.I32WrapI64 ->
        let a, ctx1 = pop ctx
        id, push ctx1 (HL.Op(IAnd W64, [a; HL.Const 0xFFFFFFFFL]))

    | Wasm.I64ExtendI32S ->
        let a, ctx1 = pop ctx
        // Sign-extend 32→64: shift left 32, then arithmetic shift right 32
        let shifted = HL.Op(IShl W64, [a; HL.Const 32L])
        id, push ctx1 (HL.Op(IShr W64, [shifted; HL.Const 32L]))

    | Wasm.I64ExtendI32U ->
        let a, ctx1 = pop ctx
        id, push ctx1 (HL.Op(IAnd W64, [a; HL.Const 0xFFFFFFFFL]))

    // i32 truncate from float
    | Wasm.I32TruncF32S | Wasm.I32TruncF32U ->
        let a, ctx1 = pop ctx
        // f32 bits → int (truncate)
        let asInt = HL.Intrinsic(Float32ToInt, [a])
        id, push ctx1 (HL.Op(IAnd W64, [asInt; HL.Const 0xFFFFFFFFL]))

    | Wasm.I32TruncF64S | Wasm.I32TruncF64U ->
        let a, ctx1 = pop ctx
        let asInt = HL.Intrinsic(FloatToInt, [a])
        id, push ctx1 (HL.Op(IAnd W64, [asInt; HL.Const 0xFFFFFFFFL]))

    // i64 truncate from float
    | Wasm.I64TruncF32S | Wasm.I64TruncF32U ->
        let a, ctx1 = pop ctx
        id, push ctx1 (HL.Intrinsic(Float32ToInt, [a]))

    | Wasm.I64TruncF64S | Wasm.I64TruncF64U ->
        let a, ctx1 = pop ctx
        id, push ctx1 (HL.Intrinsic(FloatToInt, [a]))

    // f32 convert from int
    | Wasm.F32ConvertI32S ->
        let a, rest = pop ctx
        id, push rest (HL.Intrinsic(Float32FromInt, [extendToI64 32L a]))
    | Wasm.F32ConvertI32U ->
        let a, rest = pop ctx
        id, push rest (HL.Intrinsic(Float32FromInt, [unsignedI32 a]))

    | Wasm.F32ConvertI64S ->
        let a, ctx1 = pop ctx
        id, push ctx1 (HL.Intrinsic(Float32FromInt, [a]))
    | Wasm.F32ConvertI64U ->
        let a, ctx1 = pop ctx
        id, push ctx1 (unsignedI64ToF32 ctx a)

    // f64 convert from int
    | Wasm.F64ConvertI32S ->
        let a, rest = pop ctx
        id, push rest (HL.Intrinsic(FloatFromInt, [extendToI64 32L a]))
    | Wasm.F64ConvertI32U ->
        let a, rest = pop ctx
        id, push rest (HL.Intrinsic(FloatFromInt, [unsignedI32 a]))

    | Wasm.F64ConvertI64U ->
        let a, rest = pop ctx
        id, push rest (unsignedI64ToF64 ctx a)
    | Wasm.F64ConvertI64S ->
        let a, ctx1 = pop ctx
        id, push ctx1 (HL.Intrinsic(FloatFromInt, [a]))

    // Promote/demote
    | Wasm.F64PromoteF32 ->
        let a, ctx1 = pop ctx
        id, push ctx1 (HL.Intrinsic(Float32ToFloat64, [a]))

    | Wasm.F32DemoteF64 ->
        let a, ctx1 = pop ctx
        id, push ctx1 (HL.Intrinsic(Float64ToFloat32, [a]))

    // Reinterpretations — bit patterns are already the right representation
    | Wasm.I32ReinterpretF32 ->
        let a, ctx1 = pop ctx
        id, push ctx1 a  // f32 bits are already i32

    | Wasm.I64ReinterpretF64 ->
        let a, ctx1 = pop ctx
        id, push ctx1 a  // f64 bits are already i64

    | Wasm.F32ReinterpretI32 ->
        let a, ctx1 = pop ctx
        id, push ctx1 a  // i32 bits are already f32 bits

    | Wasm.F64ReinterpretI64 ->
        let a, ctx1 = pop ctx
        id, push ctx1 a  // i64 bits are already f64 bits

    // ========== Sign Extension ==========
    | Wasm.I32Extend8S ->
        let a, ctx1 = pop ctx
        id, push ctx1 (extendToI32 8L a)

    | Wasm.I32Extend16S ->
        let a, ctx1 = pop ctx
        id, push ctx1 (extendToI32 16L a)

    | Wasm.I64Extend8S ->
        let a, ctx1 = pop ctx
        id, push ctx1 (HL.Op(IShr W64, [HL.Op(IShl W64, [a; HL.Const 56L]); HL.Const 56L]))

    | Wasm.I64Extend16S ->
        let a, ctx1 = pop ctx
        id, push ctx1 (HL.Op(IShr W64, [HL.Op(IShl W64, [a; HL.Const 48L]); HL.Const 48L]))

    | Wasm.I64Extend32S ->
        let a, ctx1 = pop ctx
        id, push ctx1 (HL.Op(IShr W64, [HL.Op(IShl W64, [a; HL.Const 32L]); HL.Const 32L]))

    // ========== Saturating Truncations (0xFC 0x00..0x07) ==========
    | Wasm.I32TruncSatF32S ->
        let a, ctx1 = pop ctx
        id, push ctx1 (truncSatI32 ctx1 W32 true a)
    | Wasm.I32TruncSatF32U ->
        let a, ctx1 = pop ctx
        id, push ctx1 (truncSatI32 ctx1 W32 false a)
    | Wasm.I32TruncSatF64S ->
        let a, ctx1 = pop ctx
        id, push ctx1 (truncSatI32 ctx1 W64 true a)
    | Wasm.I32TruncSatF64U ->
        let a, ctx1 = pop ctx
        id, push ctx1 (truncSatI32 ctx1 W64 false a)
    | Wasm.I64TruncSatF32S ->
        let a, ctx1 = pop ctx
        id, push ctx1 (truncSatI64 ctx1 W32 true a)
    | Wasm.I64TruncSatF32U ->
        let a, ctx1 = pop ctx
        id, push ctx1 (truncSatI64 ctx1 W32 false a)
    | Wasm.I64TruncSatF64S ->
        let a, ctx1 = pop ctx
        id, push ctx1 (truncSatI64 ctx1 W64 true a)
    | Wasm.I64TruncSatF64U ->
        let a, ctx1 = pop ctx
        id, push ctx1 (truncSatI64 ctx1 W64 false a)

    // ========== Bulk Memory (0xFC 0x08..0x0B) ==========
    | Wasm.MemoryCopy ->
        let n, ctx1 = pop ctx
        let s, ctx2 = pop ctx1
        let d, ctx3 = pop ctx2
        translateBulkMemory ctx3 0L 0 d s n
    | Wasm.MemoryFill ->
        let n, ctx1 = pop ctx
        let v, ctx2 = pop ctx1
        let d, ctx3 = pop ctx2
        translateBulkMemory ctx3 1L 0 d v n
    | Wasm.MemoryInit dataIdx ->
        let n, ctx1 = pop ctx
        let s, ctx2 = pop ctx1
        let d, ctx3 = pop ctx2
        translateBulkMemory ctx3 2L dataIdx d s n
    | Wasm.DataDrop dataIdx ->
        translateDataDrop ctx dataIdx

    // ========== Atomics (0xFE) ==========
    | Wasm.AtomicFence ->
        match ctx.CheckedMemory with
        | Some _ ->
            let call = HL.semanticBuiltin Js.IR.SemanticDomains.WasmSemantics WasmEngine.WasmPack.atomicFenceBuiltinName []
            (fun body -> HL.Seq(call, body)), ctx
        | None -> id, ctx

    | Wasm.I32AtomicLoad memArg ->
        let addr, ctx1 = pop ctx
        translateAtomicLoad ctx1 memArg 4 addr

    | Wasm.I64AtomicLoad memArg ->
        let addr, ctx1 = pop ctx
        translateAtomicLoad ctx1 memArg 8 addr

    | Wasm.I32AtomicLoad8U memArg | Wasm.I64AtomicLoad8U memArg ->
        let addr, ctx1 = pop ctx
        translateAtomicLoad ctx1 memArg 1 addr

    | Wasm.I32AtomicLoad16U memArg | Wasm.I64AtomicLoad16U memArg ->
        let addr, ctx1 = pop ctx
        translateAtomicLoad ctx1 memArg 2 addr

    | Wasm.I64AtomicLoad32U memArg ->
        let addr, ctx1 = pop ctx
        translateAtomicLoad ctx1 memArg 4 addr

    | Wasm.I32AtomicStore memArg ->
        let value, ctx1 = pop ctx
        let addr, ctx2 = pop ctx1
        translateAtomicStore ctx2 memArg 4 addr value, ctx2

    | Wasm.I64AtomicStore memArg ->
        let value, ctx1 = pop ctx
        let addr, ctx2 = pop ctx1
        translateAtomicStore ctx2 memArg 8 addr value, ctx2

    | Wasm.I32AtomicStore8 memArg | Wasm.I64AtomicStore8 memArg ->
        let value, ctx1 = pop ctx
        let addr, ctx2 = pop ctx1
        translateAtomicStore ctx2 memArg 1 addr value, ctx2

    | Wasm.I32AtomicStore16 memArg | Wasm.I64AtomicStore16 memArg ->
        let value, ctx1 = pop ctx
        let addr, ctx2 = pop ctx1
        translateAtomicStore ctx2 memArg 2 addr value, ctx2

    | Wasm.I64AtomicStore32 memArg ->
        let value, ctx1 = pop ctx
        let addr, ctx2 = pop ctx1
        translateAtomicStore ctx2 memArg 4 addr value, ctx2

    | Wasm.AtomicRmw(op, _, widthBytes, memArg) ->
        let value, ctx1 = pop ctx
        let addr, ctx2 = pop ctx1
        translateAtomicRmw ctx2 op widthBytes memArg addr value

    | Wasm.AtomicCmpXchg(_, widthBytes, memArg) ->
        let replacement, ctx1 = pop ctx
        let expected, ctx2 = pop ctx1
        let addr, ctx3 = pop ctx2
        translateAtomicCmpXchg ctx3 widthBytes memArg addr expected replacement

    | Wasm.MemoryAtomicNotify memArg ->
        let count, ctx1 = pop ctx
        let addr, ctx2 = pop ctx1
        translateAtomicNotify ctx2 memArg addr count

    | Wasm.MemoryAtomicWait32 memArg ->
        let timeout, ctx1 = pop ctx
        let expected, ctx2 = pop ctx1
        let addr, ctx3 = pop ctx2
        translateAtomicWait ctx3 false memArg addr expected timeout

    | Wasm.MemoryAtomicWait64 memArg ->
        let timeout, ctx1 = pop ctx
        let expected, ctx2 = pop ctx1
        let addr, ctx3 = pop ctx2
        translateAtomicWait ctx3 true memArg addr expected timeout

    // ========== br_table ==========
    | Wasm.BrTable(labels, defaultLabel) ->
        let idx, ctx1 = pop ctx
        // Build chain of if-else from right to left
        let defaultTarget =
            let targetKind = ctx1.Blocks.[defaultLabel]
            match targetKind with
            | BlockLoop -> HL.Continue defaultLabel
            | BlockBlock | BlockIf ->
                let value = match ctx1.Stack with v :: _ -> v | [] -> HL.Const 0L
                HL.Break(defaultLabel, [value])
        let indexed = labels |> List.mapi (fun i label -> (i, label))
        let chain =
            List.foldBack (fun (i, label) (elseExpr: HL.Expr) ->
                let targetKind = ctx1.Blocks.[label]
                let branchExpr =
                    match targetKind with
                    | BlockLoop -> HL.Continue label
                    | BlockBlock | BlockIf ->
                        let value = match ctx1.Stack with v :: _ -> v | [] -> HL.Const 0L
                        HL.Break(label, [value])
                HL.IfRawBool(HL.Op(ICmp(W64, Eq), [idx; HL.Const (int64 i)]), branchExpr, elseExpr)
            ) indexed defaultTarget
        id, { ctx1 with Stack = [chain] }

let private applyWraps (wraps: Stack<HL.Expr -> HL.Expr>) floor tail =
    let mutable body = tail
    while wraps.Count > floor do body <- wraps.Pop() body
    body

let private topOrZero ctx =
    match ctx.Stack with value :: _ -> value | [] -> HL.Const 0L

type private UncheckedScope =
    | UBlock
    | ULoop
    | UThen of HL.Expr * Wasm.Instr list
    | UElse of HL.Expr * HL.Expr

/// One cursor for the active body; suspended scopes retain the operand
/// snapshot and the boundary of their child's wrappers.
let private uncheckedSequence initial instrs =
    let scopes = Stack<struct (UncheckedScope * Wasm.BlockType * Context * Wasm.Instr list * int)>()
    let wraps = Stack<HL.Expr -> HL.Expr>()
    let mutable ctx = initial
    let mutable code = instrs
    let enter kind bt outer rest blockKind body =
        scopes.Push(struct (kind, bt, outer, rest, wraps.Count))
        ctx <- { (resetLocalSnapshots outer) with Blocks = blockKind :: outer.Blocks }
        code <- body
    let resume bt outer rest value =
        let next = resetLocalSnapshots outer
        match bt with
        | Wasm.BlockEmpty ->
            wraps.Push(fun tail -> HL.Seq(value, tail))
            ctx <- next
        | _ ->
            wraps.Push id
            ctx <- push next value
        code <- rest
    while not (List.isEmpty code) || scopes.Count <> 0 do
        match code with
        | Wasm.Block(bt, body) :: rest -> enter UBlock bt ctx rest BlockBlock body
        | Wasm.Loop(bt, body) :: rest -> enter ULoop bt ctx rest BlockLoop body
        | Wasm.If(bt, yes, no) :: rest ->
            let cond, outer = pop ctx
            enter (UThen(cond, no)) bt outer rest BlockIf yes
        | instr :: rest ->
            let wrap, next = translateLeaf ctx instr
            wraps.Push wrap
            ctx <- next
            code <- rest
        | [] ->
            let struct (kind, bt, outer, rest, floor) = scopes.Pop()
            let value = applyWraps wraps floor (topOrZero ctx)
            match kind with
            | UBlock -> resume bt outer rest (HL.Block value)
            | ULoop -> resume bt outer rest (HL.Loop(HL.Seq(value, HL.Continue 0)))
            | UThen(cond, no) -> enter (UElse(cond, value)) bt outer rest BlockIf no
            | UElse(cond, yes) -> resume bt outer rest (HL.IfRawBool(cond, yes, value))
    struct (wraps, ctx)

/// Translate a single instruction, retaining the public wrapper/context API.
let translateInstr (ctx: Context) (instr: Wasm.Instr) : (HL.Expr -> HL.Expr) * Context =
    match instr with
    | Wasm.Block _ | Wasm.Loop _ | Wasm.If _ ->
        let struct (wraps, next) = uncheckedSequence ctx [instr]
        wraps.Pop(), next
    | _ -> translateLeaf ctx instr

let translateInstrsToExpr (ctx: Context) (instrs: Wasm.Instr list) : HL.Expr =
    let struct (wraps, next) = uncheckedSequence ctx instrs
    applyWraps wraps 0 (topOrZero next)

// ============================================================================
// Checked control flow
// ============================================================================

/// A Wasm loop label names its header, not its result. Block/if labels
/// name their exit and the outermost label returns from the current function.
type private CheckedLabel =
    | Restart
    | Exit of Ident.Ident option
    | Function of hasResult: bool

let private returnFromFunction hasResult ctx =
    HL.Return [if hasResult then peek ctx else HL.Const 0L]

/// Result locals carry numeric bits across structured control transfers.
/// The HL scopes themselves are used only for control, not as expressions.
let private leaveFrame result depth ctx =
    let leave = HL.Break(depth, [])
    match result with
    | Some slot -> HL.Seq(HL.Set(slot, peek ctx), leave)
    | None -> leave

let private branchTo (labels: CheckedLabel list) depth ctx =
    match labels.[depth] with
    | Restart -> HL.Continue depth
    | Exit result -> leaveFrame result depth ctx
    | Function hasResult -> returnFromFunction hasResult ctx

let private i32Condition value = HL.Op(ICmp(W32, Ne), [value; HL.Const 0L])

let private checkedTable labels ctx depths fallback =
    let index, operands = pop ctx
    let selector = Ident.genStated (fresh ctx "selector") ValueKind.Int
    let table operands =
        let targets = Array.ofList depths
        let mutable chain = branchTo labels fallback operands
        for i = targets.Length - 1 downto 0 do
            let test = HL.Op(ICmp(W32, Eq), [HL.Var selector; HL.Const (int64 i)])
            chain <- HL.IfRawBool(test, branchTo labels targets.[i] operands, chain)
        chain
    // Bind a carried operand once, rather than copying it into every arm.
    let dispatch =
        match labels.[fallback] with
        | Function true | Exit (Some _) ->
            let value, lower = pop operands
            let wrap, captured = pushEvaluated lower value
            wrap (table captured)
        | _ -> table operands
    HL.Let([selector], index, dispatch)

type private CheckedScope =
    | CBlock
    | CLoop of Ident.Ident
    | CThen of HL.Expr * Wasm.Instr list
    | CElse of HL.Expr * HL.Expr

/// A scope retains the enclosing operands while its body starts with an
/// empty stack. Siblings only accumulate pending HL wrappers. A transfer
/// completes the current body without interpreting its polymorphic suffix.
let private translateCheckedSeq memory hasResult initialLabels initial instrs finish =
    let scopes = Stack<struct (CheckedScope * Context * Wasm.Instr list * Ident.Ident option * int)>()
    let wraps = Stack<HL.Expr -> HL.Expr>()
    let mutable labels = initialLabels
    let mutable ctx = resetLocalSnapshots initial
    let mutable code = instrs
    let mutable transfer = ValueNone
    let mutable answer = ValueNone
    memory.CheckedEnds <- ValueNone
    let segment operands instructions =
        memory.CheckedEnds <- ValueNone
        ctx <- resetLocalSnapshots operands
        code <- instructions
    let enter kind outer rest slot body label =
        scopes.Push(struct (kind, outer, rest, slot, wraps.Count))
        labels <- label :: labels
        segment { outer with Stack = []; ColdExitDepth = outer.ColdExitDepth + 1 } body
    let resultSlot bt =
        match bt with
        | Wasm.BlockEmpty -> None
        | Wasm.BlockVal _ -> Some (Ident.genStated (fresh ctx "frame_result") ValueKind.Int)
        | _ -> invalidOp "Unexpected validated Wasm block type"
    let resume scope outer rest slot =
        match slot with
        | None ->
            wraps.Push(fun tail -> HL.Seq(scope, tail))
            segment outer rest
        | Some id ->
            wraps.Push(fun tail -> HL.Let([id], HL.Const 0L, HL.Seq(scope, tail)))
            segment (push outer (HL.Var id)) rest
    let stop value =
        transfer <- ValueSome value
        code <- []
    let guarded rest (wrap, operands) =
        wraps.Push wrap
        segment operands rest
    let fallthrough finishBody =
        match transfer with
        | ValueSome expr -> transfer <- ValueNone; expr
        | ValueNone -> finishBody ctx
    while answer.IsNone do
        match code with
        | [] ->
            if scopes.Count = 0 then
                answer <- ValueSome(applyWraps wraps 0 (fallthrough finish))
            else
                let struct (kind, outer, rest, slot, floor) = scopes.Pop()
                let body = applyWraps wraps floor (fallthrough (leaveFrame slot 0))
                labels <- List.tail labels
                match kind with
                | CBlock -> resume (HL.Block body) outer rest slot
                | CLoop fuel -> resume (HL.Loop(chargeFuel fuel memory body)) outer rest slot
                | CThen(cond, no) -> enter (CElse(cond, body)) outer rest slot no (Exit slot)
                | CElse(cond, yes) -> resume (HL.Block(HL.IfRawBool(cond, yes, body))) outer rest slot
        | instr :: rest ->
            match instr with
            | Wasm.Block(bt, body) ->
                let slot = resultSlot bt
                enter CBlock ctx rest slot body (Exit slot)
            | Wasm.Loop(bt, body) ->
                let fuel = Ident.genStated (fresh ctx "remaining_fuel") ValueKind.Int
                enter (CLoop fuel) ctx rest (resultSlot bt) body Restart
            | Wasm.If(bt, yes, no) ->
                let cond, outer = pop ctx
                let slot = resultSlot bt
                enter (CThen(i32Condition cond, no)) outer rest slot yes (Exit slot)
            | Wasm.Br depth -> stop (branchTo labels depth ctx)
            | Wasm.BrIf depth ->
                let cond, operands = pop ctx
                let test, taken = i32Condition cond, branchTo labels depth operands
                wraps.Push(fun tail -> HL.IfRawBool(test, taken, tail))
                segment operands rest
            | Wasm.BrTable(depths, fallback) -> stop (checkedTable labels ctx depths fallback)
            | Wasm.Return -> stop (returnFromFunction hasResult ctx)
            | Wasm.Unreachable -> stop (trap memory TrapReason.Unreachable)
            | Wasm.I32DivS -> guarded rest (checkedDivision ctx memory W32 true false)
            | Wasm.I32DivU -> guarded rest (checkedDivision ctx memory W32 false false)
            | Wasm.I32RemS -> guarded rest (checkedDivision ctx memory W32 true true)
            | Wasm.I32RemU -> guarded rest (checkedDivision ctx memory W32 false true)
            | Wasm.I64DivS -> guarded rest (checkedDivision ctx memory W64 true false)
            | Wasm.I64DivU -> guarded rest (checkedDivision ctx memory W64 false false)
            | Wasm.I64RemS -> guarded rest (checkedDivision ctx memory W64 true true)
            | Wasm.I64RemU -> guarded rest (checkedDivision ctx memory W64 false true)
            | Wasm.I32TruncF32S -> guarded rest (checkedTruncI32 ctx memory W32 true)
            | Wasm.I32TruncF32U -> guarded rest (checkedTruncI32 ctx memory W32 false)
            | Wasm.I32TruncF64S -> guarded rest (checkedTruncI32 ctx memory W64 true)
            | Wasm.I32TruncF64U -> guarded rest (checkedTruncI32 ctx memory W64 false)
            | Wasm.I64TruncF32S -> guarded rest (checkedTruncI64 ctx memory W32 true)
            | Wasm.I64TruncF32U -> guarded rest (checkedTruncI64 ctx memory W32 false)
            | Wasm.I64TruncF64S -> guarded rest (checkedTruncI64 ctx memory W64 true)
            | Wasm.I64TruncF64U -> guarded rest (checkedTruncI64 ctx memory W64 false)
            | _ ->
                let wrap, operands = translateLeaf ctx instr
                wraps.Push wrap
                ctx <- operands
                code <- rest
    answer.Value

// ============================================================================
// Function Translation
// ============================================================================

type private CheckedModule = { MaxPages: int; HostMemory: bool; IsShared: bool; TaggedBytes: bool; Charges: int[] }

let internal canonicalTypeIds (types: Wasm.FuncType[]) =
    let first = System.Collections.Generic.Dictionary<Wasm.FuncType,int>()
    types |> Array.mapi (fun index signature ->
        match first.TryGetValue signature with
        | true, id -> id
        | _ -> first.Add(signature, index); index)

type private ModuleTypes = {
    Types: Wasm.FuncType[]
    Indices: int[]
    Canonical: int[]
    Imports: int
    TableLength: int
}

let private moduleTypes checkedPath (m: Wasm.Module) =
    let imports = importFunctionTypes m
    let types = Array.ofList m.Types
    { Types = types; Indices = Array.ofList (imports @ m.Functions); Imports = imports.Length
      Canonical = if checkedPath then canonicalTypeIds types else [||]
      TableLength = match m.Tables with t :: _ -> t.Limits.Min | [] -> 0 }

let private checkedParams instance depth parameters =
    HL.Params.plain (Ident.genStated "unused_entry_address" ValueKind.Int :: instance :: depth :: parameters)

/// Translate a WASM function to a LetRec-compatible tuple (name, params, rest, body)
let private bodyCanCacheMemory (isShared: bool) (instrs: Wasm.Instr list) =
    if isShared then false
    else
        let mutable usesMem = false
        let mutable hasCallOrGrow = false
        let rec walk list =
            for instr in list do
                match instr with
                | Wasm.I32Load _ | Wasm.I64Load _ | Wasm.F32Load _ | Wasm.F64Load _
                | Wasm.I32Load8S _ | Wasm.I32Load8U _ | Wasm.I32Load16S _ | Wasm.I32Load16U _
                | Wasm.I64Load8S _ | Wasm.I64Load8U _ | Wasm.I64Load16S _ | Wasm.I64Load16U _
                | Wasm.I64Load32S _ | Wasm.I64Load32U _
                | Wasm.I32Store _ | Wasm.I64Store _ | Wasm.F32Store _ | Wasm.F64Store _
                | Wasm.I32Store8 _ | Wasm.I32Store16 _
                | Wasm.I64Store8 _ | Wasm.I64Store16 _ | Wasm.I64Store32 _
                | Wasm.MemoryAtomicNotify _ | Wasm.MemoryAtomicWait32 _ | Wasm.MemoryAtomicWait64 _
                | Wasm.I32AtomicLoad _ | Wasm.I64AtomicLoad _
                | Wasm.I32AtomicLoad8U _ | Wasm.I32AtomicLoad16U _
                | Wasm.I64AtomicLoad8U _ | Wasm.I64AtomicLoad16U _ | Wasm.I64AtomicLoad32U _
                | Wasm.I32AtomicStore _ | Wasm.I64AtomicStore _
                | Wasm.I32AtomicStore8 _ | Wasm.I32AtomicStore16 _
                | Wasm.I64AtomicStore8 _ | Wasm.I64AtomicStore16 _ | Wasm.I64AtomicStore32 _
                | Wasm.AtomicRmw _ | Wasm.AtomicCmpXchg _ -> usesMem <- true
                | Wasm.Call _ | Wasm.CallIndirect _ | Wasm.MemoryGrow -> hasCallOrGrow <- true
                | Wasm.Block(_, body) | Wasm.Loop(_, body) -> walk body
                | Wasm.If(_, yes, no) -> walk yes; walk no
                | _ -> ()
        walk instrs
        usesMem && not hasCallOrGrow

let private translateFuncWithMemory (checkedModule: CheckedModule option) (types: ModuleTypes) (m: Wasm.Module) (funcIdx: int) (func: Wasm.Func) =
    let funcType = types.Types.[func.TypeIdx]

    // Wasm numeric values (including floating-point bit patterns) are untagged integers
    // in this IR. The implicit first argument is always an untraced native address.
    let contextParam =
        Ident.genStated (if Option.isSome checkedModule then "instance" else "mem_base") ValueKind.RawAddr
    let memBase, checkedMemory =
        match checkedModule with
        | Some layout ->
            let instance = HL.Var contextParam
            let cached =
                if bodyCanCacheMemory layout.IsShared func.Body then
                    ValueSome(struct (Ident.genStated "cached_mem_base" ValueKind.RawAddr,
                                      Ident.genStated "cached_mem_len" ValueKind.Int))
                else ValueNone
            instancePointer instance InstanceLayout.MemoryOffset,
            Some { MaxPages = layout.MaxPages; HostMemory = layout.HostMemory; IsShared = layout.IsShared; TaggedBytes = layout.TaggedBytes
                   Instance = instance; RemainingDepth = Ident.genStated "depth" ValueKind.Int
                   CachedMemory = cached; HasBoundsGuard = false; CheckedEnds = ValueNone }
        | None -> HL.Var contextParam, None
    let paramLocals = funcType.Params |> List.mapi (fun i _ -> Ident.genStated (sprintf "param_%d" i) ValueKind.Int)
    let bodyLocalCount = func.Locals |> List.sumBy (fun local -> local.Count)
    let bodyLocals = [0..bodyLocalCount-1] |> List.map (fun i -> Ident.genStated (sprintf "local_%d" i) ValueKind.Int)
    let allLocals = [| yield! paramLocals; yield! bodyLocals |]

    // Count imported globals
    let numImportedGlobals =
        if checkedModule.IsSome then 0
        else m.Imports |> List.sumBy (fun imp -> match imp.Desc with Wasm.ImportGlobal _ -> 1 | _ -> 0)

    // Create global variable names (imported + defined)
    let globals =
        if Option.isSome checkedMemory then []
        else
            let imported = [0..numImportedGlobals-1] |> List.map (fun i -> Ident.genStated (sprintf "global_import_%d" i) ValueKind.Int)
            let defined = m.Globals |> List.mapi (fun i _ -> Ident.genStated (sprintf "global_%d" i) ValueKind.Int)
            imported @ defined

    let numImportedFuncs = types.Imports

    let ctx = {
        Stack = []
        Locals = allLocals
        LocalSnapshots = System.Collections.Generic.Dictionary<int, Ident.Ident>()
        Globals = globals
        MemBase = memBase
        CheckedMemory = checkedMemory
        ColdExitDepth = 0
        CanonicalTypes = types.Canonical
        TableLength = types.TableLength
        FuncTable = HL.Var (Ident.genStated "func_table" ValueKind.RawAddr)
        FuncTypes = types.Types
        FuncTypeIndices = types.Indices
        NumImportedFuncs = numImportedFuncs
        Blocks = []
        FreshCounter = ref 0
    }

    // Translate body
    let hasResult = not funcType.Results.IsEmpty
    let bodyExpr =
        match checkedMemory with
        | Some memory ->
            translateCheckedSeq memory hasResult [Function hasResult] ctx func.Body (returnFromFunction hasResult)
        | None -> translateInstrsToExpr ctx func.Body

    // Initialize imported globals to 0 (stubs)
    let importedGlobalNames =
        [0..numImportedGlobals-1] |> List.map (fun i -> Ident.genStated (sprintf "global_import_%d" i) ValueKind.Int)

    // Initialize locals and imported globals to 0 and wrap body
    let withLocals =
        (bodyLocals @ importedGlobalNames)
        |> List.fold (fun body localName ->
            HL.Let([localName], HL.Const 0L, body)) bodyExpr

    let finalBody =
        match checkedMemory with
        | Some memory ->
            let inner =
                match memory.CachedMemory with
                | ValueSome(struct (cachedBase, cachedLen)) ->
                    HL.Let([cachedBase], instancePointer memory.Instance InstanceLayout.MemoryOffset,
                           HL.Let([cachedLen], memoryLength memory, withLocals))
                | ValueNone -> withLocals
            withColdExit memory (guardEntry memory checkedModule.Value.Charges.[numImportedFuncs + funcIdx] inner)
        | None when hasResult -> HL.Return [withLocals]
        | None -> HL.Seq(withLocals, HL.Return [HL.Const 0L])

    (Ident.genStated (sprintf "__wasm_func_%d" funcIdx) ValueKind.Int,
     (match checkedMemory with
      | Some memory -> checkedParams contextParam memory.RemainingDepth paramLocals
      | None -> HL.Params.plain (contextParam :: paramLocals)),
     None,
     finalBody)

let translateFunc (m: Wasm.Module) (funcIdx: int) (func: Wasm.Func) =
    translateFuncWithMemory None (moduleTypes false m) m funcIdx func

let private requireNoUnlinkedImports (m: Wasm.Module) =
    if not m.Imports.IsEmpty then invalidArg (nameof m) "Wasm imports require a linked instance"

/// The checked boundary passes only untraced integer bits and a native context.
/// Slot zero selects the import; the managed callback copies its arguments before
/// entering user code (which may reenter Wasm and reuse these slots).
let private checkedImport (layout: CheckedModule) index (signature: Wasm.FuncType) =
        let instance = Ident.genStated "instance" ValueKind.RawAddr
        let depth = Ident.genStated "depth" ValueKind.Int
        let args = Ident.genStated "import_args" ValueKind.RawAddr
        let result = Ident.genStated "import_result" ValueKind.Int
        let parameters = signature.Params |> List.mapi (fun i _ -> Ident.genStated (sprintf "arg_%d" i) ValueKind.Int)
        let memory = { MaxPages = layout.MaxPages; HostMemory = layout.HostMemory; IsShared = layout.IsShared; TaggedBytes = layout.TaggedBytes
                       Instance = HL.Var instance; RemainingDepth = depth; CachedMemory = ValueNone
                       HasBoundsGuard = false; CheckedEnds = ValueNone }
        let store i value =
            HL.Store(W64, HL.PtrAdd(HL.Var args, HL.Const (8L * int64 i)), value)
        let call = HL.semanticBuiltin Js.IR.SemanticDomains.WasmSemantics InstanceLayout.ImportBuiltin [memory.Instance]
        let returnValue =
            match signature.Results with
            | [] -> HL.Const 0L
            | [Wasm.I32] | [Wasm.F32] -> unsignedI32 (HL.Var result)
            | [Wasm.I64] | [Wasm.F64] -> HL.Var result
            | _ -> invalidOp "Unsupported Wasm import result"
        let invoke =
            HL.Let([result], call,
                   HL.IfRawBool(trapPending memory, HL.Return [HL.Const 0L], HL.Return [returnValue]))
        let mutable marshalled = invoke
        let mutable slot = parameters.Length
        for p in List.rev parameters do
            marshalled <- HL.Seq(store slot (HL.Var p), marshalled)
            slot <- slot - 1
        let publishDepth =
            HL.Store(W64, HL.PtrAdd(memory.Instance, HL.Const (int64 InstanceLayout.DepthOffset)),
                     HL.Op(ISub W64, [HL.Var depth; HL.Const 1L]))
        let body =
            HL.Let([args], instancePointer memory.Instance InstanceLayout.ArgsOffset,
                   HL.Seq(store 0 (HL.Const (int64 index)), HL.Seq(publishDepth, marshalled)))
        Ident.genStated (sprintf "__wasm_import_%d" index) ValueKind.Int,
        checkedParams instance depth parameters, None, guardEntry memory layout.Charges.[index] body

/// Translate with test arguments for the main function
let translateModuleWithArgs (m: Wasm.Module) (testArgs: int64 list) (memPtr: int64) : HL.Module =
    requireNoUnlinkedImports m

    // Translate defined functions
    let funcs = m.Code |> List.mapi (translateFunc m)

    let memBase = HL.Const memPtr

    // Find start function or use first export
    let mainBody =
        match m.Start with
        | Some startIdx ->
            let args = memBase :: (testArgs |> List.map HL.Const)
            HL.Return [HL.WasmCall(HL.Var(Ident.gen (sprintf "__wasm_func_%d" startIdx)), args)]
        | None ->
            // Find first exported function
            match m.Exports |> List.tryPick (fun e ->
                match e.Desc with Wasm.ExportFunc i -> Some i | _ -> None) with
            | Some exportedIdx ->
                let funcName = Ident.gen (sprintf "__wasm_func_%d" exportedIdx)
                let args = memBase :: (testArgs |> List.map HL.Const)
                HL.Return [HL.WasmCall(HL.Var funcName, args)]
            | None -> HL.Return [HL.Const 0L]

    let allFuncs = funcs
    let module' =
        if List.isEmpty allFuncs then
            { HL.Module.Main = mainBody }
        else
            { HL.Module.Main = HL.LetRec(allFuncs, mainBody) }
    requireWasmHighLangModule "WASM frontend" module'

/// Translate entire WASM module to HighLang module (no test args, memPtr = 0)
let translateModule (m: Wasm.Module) : HL.Module =
    translateModuleWithArgs m [] 0L

let private validatedLayout (validated: WasmEngine.WasmIR.Module) =
    { MaxPages = WasmEngine.Validation.memoryMaxPages validated
      HostMemory = validated.HostMemory
      IsShared = validated.IsSharedMemory
      TaggedBytes = false
      Charges = WasmEngine.Validation.functionCharges validated }

/// One closed native unit. Only its host entry reads CtxPtr; the unit's
/// function is reachable by its own label and through the module descriptors.
let private makeValidatedUnit (validated: WasmEngine.WasmIR.Module)
                              (types: ModuleTypes) ((name, _, _, _) as binding) (index: int) =
    let instance = Ident.genStated "entry_context" ValueKind.RawAddr
    let args = Ident.genStated "invocation_args" ValueKind.RawAddr
    let depth = HL.Load(W64, LoadKind.stated ValueKind.Int,
                        HL.PtrAdd(HL.Var instance, HL.Const (int64 InstanceLayout.DepthOffset)))
    let arity = validated.CallableSignatures.[index].Arity
    let parameters =
        [ for i in 1 .. types.Types.[types.Indices.[index]].Params.Length ->
            if arity < 0 then HL.Const 0L // Not a host entry: never read beyond the packet.
            else HL.Load(W64, LoadKind.stated ValueKind.Int, HL.PtrAdd(HL.Var args, HL.Const (8L * int64 i))) ]
    let call = HL.Return [HL.WasmCall(HL.Var name, HL.Const 0L :: HL.Var instance :: depth :: parameters)]
    let body = HL.LetRec([binding], call) |> HL.requireWasmSemantics "WASM linked frontend"
    { HL.Module.Main =
        HL.Let([instance], HL.CtxPtr,
               HL.Let([args], instancePointer (HL.Var instance) InstanceLayout.ArgsOffset, body)) }

/// The closed units of a checked module, one per module function index
/// (imports and definitions share the index space). Each unit owns one closed
/// function; only its native host entry reads CtxPtr. Translating a unit reads
/// the validated module and the tables built here and nothing else: its fresh
/// names come from a counter of its own, so the units can be translated in any
/// order, any number of times and on any thread, and each comes out the same.
/// Direct Pipeline.compile consumers must call WasmEngine.WasmPack.install()
/// first (Compile.fs does this on every CPS entry, including cold and tier-up);
/// translation itself never mutates backend packs.
[<Sealed>]
type internal ValidatedUnits(validated: WasmEngine.WasmIR.Module) =
    let m = WasmEngine.Validation.moduleAst validated
    let types = moduleTypes true m
    let layout = validatedLayout validated
    let code = Array.ofList m.Code
    member _.Count = types.Imports + code.Length
    /// The unit at a module function index.
    member _.Translate(functionIndex: int) : HL.Module =
        if functionIndex < 0 || functionIndex >= types.Imports + code.Length then
            invalidArg (nameof functionIndex) "Invalid Wasm module function index"
        if functionIndex < types.Imports then
            makeValidatedUnit validated types
                (checkedImport layout functionIndex types.Types.[types.Indices.[functionIndex]]) functionIndex
        else
            let i = functionIndex - types.Imports
            makeValidatedUnit validated types
                (translateFuncWithMemory (Some layout) types m i code.[i]) functionIndex
    /// A cost estimate known before translation: the number of instructions
    /// of the function's body, nested ones included (0 for an import).
    member _.SizeEstimate(functionIndex: int) : int =
        if functionIndex < types.Imports then 0
        else
            let n = ref 0
            Wasm.iterInstrsWithDepth (fun _ _ -> n.Value <- n.Value + 1) code.[functionIndex - types.Imports].Body
            n.Value

/// One module function translated as its own closed unit, exactly as
/// ValidatedUnits translates it, so a single hot function can be recompiled
/// without rebuilding every unit of the module.
let internal translateValidatedUnit (validated: WasmEngine.WasmIR.Module)
                                    (functionIndex: int) : HL.Module =
    ValidatedUnits(validated).Translate functionIndex

// ============================================================================
// Loop side entry (tier-up transfer)
// ============================================================================
// A baseline body that reaches a validated loop header can transfer into this
// synthetic CPS body instead of executing that iteration. The transfer passes
// the instance, the same logical call depth and a packet the baseline already
// wrote to [instance+ArgsOffset]:
//
//   p[0] = function index        p[1] = global loop ordinal
//   p[2 .. 2+L-1] = locals, params first then declared, one raw 64-bit word each
//   then the absolute operand stack at the loop header, bottom to top
//   (validated StackHeight words; the loop label carries no branch value)
//
// The body resumes at the loop header and runs the real continuation of the
// function. It never replays code before the transfer. The baseline paid the
// resumed iteration's header charge, so this body credits one fuel unit and
// then executes the same per-iteration charge: the net charge for the resumed
// iteration is zero and every later iteration charges normally. No entry work
// or call depth is charged, and the result is returned to the baseline's
// caller through the ordinary body epilogue.

/// A transient, outermost-first view for building one optimized side entry.
/// Only an enclosing loop may need its body replayed on a later backedge.
[<Struct>]
type private ResumeAncestor =
    { IsLoop: bool
      Floor: int
      Result: Wasm.ValType voption
      Body: Wasm.Instr list
      Rest: Wasm.Instr list }

let private resumeResult = function
    | Wasm.BlockEmpty -> ValueNone
    | Wasm.BlockVal t -> ValueSome t
    | Wasm.BlockTypeIdx _ -> invalidOp "Unexpected validated Wasm block type"

let private resumeAncestors (m: WasmEngine.WasmIR.Module) (site: WasmEngine.WasmIR.LoopSite) =
    let spine = m.ControlFloors.[site.FunctionIndex]
    let frames = Array.zeroCreate<ResumeAncestor> site.ControlDepth
    let mutable index = site.Enclosing
    for i = frames.Length - 1 downto 0 do
        let node = spine.[index - 1]
        frames.[i] <-
            match node.Code with
            | Wasm.Loop(bt, body) :: rest ->
                { Floor = node.Floor; Result = resumeResult bt; IsLoop = true; Body = body; Rest = rest }
            | (Wasm.Block(bt, _) | Wasm.If(bt, _, _)) :: rest ->
                { Floor = node.Floor; Result = resumeResult bt; IsLoop = false; Body = []; Rest = rest }
            | _ -> invalidOp "Invalid WasmIR enclosing control location"
        index <- node.Parent
    frames

/// Every label index a direct branch in this instruction list can target,
/// counted relative to the list's own labels. One linear walk per list: the
/// restart analysis asks about several enclosing loops without rescanning.
let private branchTargets (instrs: Wasm.Instr list) : System.Collections.Generic.HashSet<int> =
    let targets = System.Collections.Generic.HashSet<int>()
    // Each nested construct consumes one level of branch depth. A target
    // inside the scanned list cannot restart an enclosing loop.
    let note opens depth =
        if depth >= opens then targets.Add(depth - opens) |> ignore
    instrs |> Wasm.iterInstrsWithDepth (fun opens instr ->
        match instr with
        | Wasm.Br depth | Wasm.BrIf depth -> note opens depth
        | Wasm.BrTable(depths, fallback) ->
            note opens fallback
            for depth in depths do note opens depth
        | _ -> ())
    targets

type OsrEntry =
    { FunctionIndex: int
      SiteId: int
      /// Index into Validation.loopSites (per-function sites, function order).
      LoopOrdinal: int
      /// HL function label to locate in the compiled unit's label map.
      EntryLabel: string
      LocalCount: int
      StackHeight: int
      /// Words the baseline writes after the two packet header words.
      SnapshotWords: int
      /// Validated types of the packet's locals (params first) and of its
      /// operand-stack words (bottom to top). All are raw 64-bit slots.
      LocalTypes: Wasm.ValType[]
      StackTypes: Wasm.ValType[]
      Module: HL.Module }

/// Translate the side entry for one validated loop site, or decline it when
/// the site is unreachable, not in this function, or its metadata is
/// inconsistent. Never raises for an ordinary unsupported site.
let internal translateOsrEntry (validated: WasmEngine.WasmIR.Module)
                               (site: WasmEngine.WasmIR.LoopSite) (loopOrdinal: int) : OsrEntry voption =
    let m = WasmEngine.Validation.moduleAst validated
    let types = moduleTypes true m
    let functionIndex = site.FunctionIndex
    if functionIndex < types.Imports || not site.Reachable then ValueNone
    else
        let definition = functionIndex - types.Imports
        if definition >= m.Code.Length then ValueNone
        else
            let func = m.Code.[definition]
            let funcType = types.Types.[func.TypeIdx]
            let localTypes = WasmEngine.Validation.functionLocalTypes validated functionIndex
            let stackTypes = WasmEngine.Validation.loopStackTypes validated site
            if stackTypes.Length <> site.StackHeight || localTypes.Length <> funcType.Params.Length + List.sumBy (fun (l: Wasm.Locals) -> l.Count) func.Locals then ValueNone
            else
                match site.Code with
                | Wasm.Loop(_, targetBody) :: targetRest ->
                    let ancestors = resumeAncestors validated site
                    let hasResult = not funcType.Results.IsEmpty
                    let layout = validatedLayout validated
                    let instance = Ident.genStated "instance" ValueKind.RawAddr
                    let depth = Ident.genStated "depth" ValueKind.Int
                    let cached =
                        if bodyCanCacheMemory layout.IsShared func.Body then
                            ValueSome(struct (Ident.genStated "cached_mem_base" ValueKind.RawAddr,
                                              Ident.genStated "cached_mem_len" ValueKind.Int))
                        else ValueNone
                    let memory =
                        { MaxPages = layout.MaxPages; HostMemory = layout.HostMemory; IsShared = layout.IsShared; TaggedBytes = layout.TaggedBytes
                          Instance = HL.Var instance; RemainingDepth = depth; CachedMemory = cached
                          HasBoundsGuard = false; CheckedEnds = ValueNone }
                    let paramLocals =
                        funcType.Params |> List.mapi (fun i _ -> Ident.genStated (sprintf "param_%d" i) ValueKind.Int)
                    let bodyLocals =
                        [ 0 .. List.sumBy (fun (l: Wasm.Locals) -> l.Count) func.Locals - 1 ]
                        |> List.map (fun i -> Ident.genStated (sprintf "local_%d" i) ValueKind.Int)
                    let baseCtx =
                        { Stack = []; Locals = [| yield! paramLocals; yield! bodyLocals |]
                          LocalSnapshots = System.Collections.Generic.Dictionary<int, Ident.Ident>(); Globals = []
                          MemBase = instancePointer (HL.Var instance) InstanceLayout.MemoryOffset
                          CheckedMemory = Some memory; ColdExitDepth = 0
                          CanonicalTypes = types.Canonical; TableLength = types.TableLength
                          FuncTable = HL.Var (Ident.genStated "func_table" ValueKind.RawAddr)
                          FuncTypes = types.Types; FuncTypeIndices = types.Indices
                          NumImportedFuncs = types.Imports; Blocks = []; FreshCounter = ref 0 }
                    let localCount = baseCtx.Locals.Length
                    // The packet pointer is fixed for this invocation; every
                    // local and header operand is read from it exactly once.
                    let packet = Ident.genStated "osr_packet" ValueKind.RawAddr
                    let word offset =
                        HL.Load(W64, LoadKind.stated ValueKind.Int,
                                HL.PtrAdd(HL.Var packet, HL.Const (int64 offset)))
                    let stackVars =
                        [ 0 .. site.StackHeight - 1 ]
                        |> List.map (fun j -> Ident.genStated (sprintf "osr_stack_%d" j) ValueKind.Int)
                    let resultSlots =
                        ancestors
                        |> Array.mapi (fun i ancestor ->
                            match ancestor.Result with
                            | ValueSome _ -> Some (Ident.genStated (sprintf "resume_result_%d" i) ValueKind.Int)
                            | ValueNone -> None)
                    let labelAt i =
                        if ancestors.[i].IsLoop then Restart else Exit resultSlots.[i]
                    // Labels for code in the function body or in the body of
                    // ancestor i, innermost first: the function label is last.
                    let labelsBelow count =
                        [ for i in count - 1 .. -1 .. 0 -> labelAt i ] @ [ Function hasResult ]
                    let finishBelow count =
                        if count = 0 then returnFromFunction hasResult
                        else leaveFrame resultSlots.[count - 1] 0
                    let stackRange lo hi =
                        [ for j in hi - 1 .. -1 .. lo -> HL.Var stackVars.[j] ]
                    let fullStack (lo: int) (hi: int) =
                        // Bottom-to-top words become a top-first expression list.
                        stackRange lo hi
                    let length = ancestors.Length
                    let innerLo = if length = 0 then 0 else ancestors.[length - 1].Floor
                    // The resumed target executes inside one scope per
                    // reconstructed ancestor, before the shared exit block.
                    let ctxInner =
                        { baseCtx with Stack = fullStack innerLo site.StackHeight
                                       ColdExitDepth = length }
                    let mutable resumed =
                        translateCheckedSeq memory hasResult (labelsBelow length) ctxInner
                            site.Code (finishBelow length)
                    // Which enclosing loops need a restart path (a branch back
                    // to their header): only a loop that is actually targeted
                    // gets a full-body restart copy. When an inner loop needs
                    // one, its full body sits inside every outer loop wrapper
                    // and may continue an outer loop, so propagate outward.
                    let needsRestart = Array.zeroCreate<bool> length
                    let targetBodyTargets = branchTargets targetBody
                    let targetRestTargets = branchTargets targetRest
                    let innerRestTargets =
                        ancestors |> Array.map (fun inner -> branchTargets inner.Rest)
                    for j = 0 to length - 1 do
                        if ancestors.[j].IsLoop then
                            let here = length - 1 - j
                            let inBody = targetBodyTargets.Contains(1 + here)
                            let mutable restTarget = targetRestTargets.Contains(here)
                            for offset in 0 .. length - j - 2 do
                                if not restTarget && innerRestTargets.[j + 1 + offset].Contains(offset) then
                                    restTarget <- true
                            needsRestart.[j] <- inBody || restTarget
                    let mutable innerRestart = false
                    for j = length - 1 downto 0 do
                        if ancestors.[j].IsLoop then
                            if innerRestart then needsRestart.[j] <- true
                            innerRestart <- innerRestart || needsRestart.[j]
                    for j = length - 1 downto 0 do
                        let ancestor = ancestors.[j]
                        let parentFloor = if j = 0 then 0 else ancestors.[j - 1].Floor
                        let ctxAfter =
                            let restStack = fullStack parentFloor ancestor.Floor
                            match resultSlots.[j] with
                            | Some slot -> HL.Var slot :: restStack
                            | None -> restStack
                        // This suffix runs after ancestor j's scope, inside
                        // only its j enclosing ancestors.
                        let restCtx = { baseCtx with Stack = ctxAfter; ColdExitDepth = j }
                        let rest =
                            translateCheckedSeq memory hasResult (labelsBelow j) restCtx
                                ancestor.Rest (finishBelow j)
                        let scope =
                            if not ancestor.IsLoop then HL.Block(resumed)
                            else
                                if needsRestart.[j] then
                                    let flag = Ident.genStated (fresh baseCtx "osr_restart") ValueKind.Int
                                    let loopCtx = { baseCtx with Stack = []; ColdExitDepth = j + 1 }
                                    let full =
                                        translateCheckedSeq memory hasResult
                                            (Restart :: labelsBelow j) loopCtx ancestor.Body
                                            (leaveFrame resultSlots.[j] 0)
                                    let fuel = Ident.genStated (fresh baseCtx "osr_fuel") ValueKind.Int
                                    HL.Let([flag], HL.Const 1L,
                                           HL.Loop(HL.IfRawBool(HL.Var flag,
                                                               HL.Seq(HL.Set(flag, HL.Const 0L), resumed),
                                                               chargeFuel fuel memory full)))
                                else HL.Block(resumed)
                        resumed <-
                            match resultSlots.[j] with
                            | Some slot -> HL.Let([slot], HL.Const 0L, HL.Seq(scope, rest))
                            | None -> HL.Seq(scope, rest)
                    // Baseline paid this iteration's header charge; credit it
                    // back so the normal header charge inside the loop is the
                    // only one charged, then let later iterations charge.
                    let fuelSlot =
                        HL.PtrAdd(HL.Var instance, HL.Const (int64 InstanceLayout.FuelOffset))
                    let credit =
                        HL.Store(W64, fuelSlot,
                                 HL.Op(IAdd W64,
                                       [ HL.Load(W64, LoadKind.stated ValueKind.Int, fuelSlot)
                                         HL.Const 1L ]))
                    let body = HL.Seq(credit, resumed)
                    let withStack =
                        (stackVars |> List.mapi (fun j var -> j, var))
                        |> List.rev
                        |> List.fold (fun body (j, var) ->
                            HL.Let([var], word (16 + 8 * (localCount + j)), body)) body
                    let withLocals =
                        let mutable body = withStack
                        for i = localCount - 1 downto 0 do
                            body <- HL.Let([baseCtx.Locals.[i]], word (16 + 8 * i), body)
                        body
                    let withPacket =
                        let inner =
                            match memory.CachedMemory with
                            | ValueSome(struct (cachedBase, cachedLen)) ->
                                HL.Let([cachedBase], instancePointer memory.Instance InstanceLayout.MemoryOffset,
                                       HL.Let([cachedLen], memoryLength memory, withLocals))
                            | ValueNone -> withLocals
                        HL.Let([packet], instancePointer (HL.Var instance) InstanceLayout.ArgsOffset, inner)
                    let name = sprintf "__wasm_osr_%d_%d" functionIndex site.SiteId
                    let label = Ident.genStated name ValueKind.Int
                    let binding = (label, checkedParams instance depth [], None, withColdExit memory withPacket)
                    // The synthetic unit's host entry mirrors the checked unit
                    // shape and keeps the body reachable; publishing selects
                    // the body label, never this entry.
                    let entryContext = Ident.genStated "entry_context" ValueKind.RawAddr
                    let entryDepth =
                        HL.Load(W64, LoadKind.stated ValueKind.Int,
                                HL.PtrAdd(HL.Var entryContext, HL.Const (int64 InstanceLayout.DepthOffset)))
                    let call =
                        HL.Return [HL.WasmCall(HL.Var label, [ HL.Const 0L; HL.Var entryContext; entryDepth ])]
                    // Semantic validation covers the Wasm function itself,
                    // exactly like makeValidatedUnit: CtxPtr belongs to the
                    // host entry wrapper outside it.
                    let body = HL.LetRec([binding], call) |> HL.requireWasmSemantics "WASM OSR frontend"
                    let module' =
                        { HL.Module.Main = HL.Let([entryContext], HL.CtxPtr, body) }
                    ValueSome
                        { FunctionIndex = functionIndex
                          SiteId = site.SiteId
                          LoopOrdinal = loopOrdinal
                          EntryLabel = Ident.toLabel label
                          LocalCount = localCount
                          StackHeight = site.StackHeight
                          SnapshotWords = localCount + site.StackHeight
                          LocalTypes = localTypes
                          StackTypes = stackTypes
                          Module = module' }
                | _ -> invalidOp "Invalid WasmIR loop location"

let translateModuleCallable (m: Wasm.Module) (memPtr: int64) (argsPtr: int64) : HL.Module =
    let readSlot i =
        HL.Load(W64, LoadKind.stated ValueKind.Int, HL.Const(argsPtr + int64 i * 8L))
    let entries =
        m.Exports |> List.choose (fun e -> match e.Desc with Wasm.ExportFunc i -> Some i | _ -> None)
        |> List.distinct
    requireNoUnlinkedImports m
    let types = moduleTypes false m
    let funcs = m.Code |> List.mapi (translateFuncWithMemory None types m)
    let dispatch =
        entries |> List.fold (fun otherwise index ->
            let args = [ for i in 1 .. types.Types.[types.Indices.[index]].Params.Length -> readSlot i ]
            let call = HL.WasmCall(HL.Var (functionName 0 index), HL.Const memPtr :: args)
            HL.IfRawBool(HL.Op(ICmp(W64, Eq), [readSlot 0; HL.Const (int64 index)]), HL.Return [call], otherwise)
        ) (HL.Return [HL.Const 0L])
    { HL.Module.Main = if funcs.IsEmpty then dispatch else HL.LetRec(funcs, dispatch) }
    |> requireWasmHighLangModule "WASM callable frontend"
