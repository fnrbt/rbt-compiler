/// WASM to HighLang Translation
/// Uses compile-time partial evaluation to recover expression trees from WASM stack bytecode
module WasmEngine.ToIR

open Js.IR.Types  // Width types: W8, W32, W64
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
    let PrefixSize = 80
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

let private instancePointer instance (offset: int) =
    HL.Load(W64, LoadKind.stated ValueKind.RawAddr, HL.PtrAdd(instance, HL.Const (int64 offset)))

let private globalSlot instance index =
    HL.PtrAdd(instancePointer instance InstanceLayout.GlobalsOffset, HL.Const (int64 index * 8L))

/// Only validated native instances use checked memory. Legacy translation keeps
/// its existing pointer-based behavior for the trusted compiler tests.
type CheckedMemory = {
    MaxPages: int
    TaggedBytes: bool
    Instance: HL.Expr
    RemainingDepth: Ident.Ident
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
    /// Local variable names
    Locals: Js.IR.Ident.Ident list
    /// Global variable names
    Globals: Js.IR.Ident.Ident list
    /// Memory base pointer expression
    MemBase: HL.Expr
    /// Bounds and per-instance trap flag for validated native execution.
    CheckedMemory: CheckedMemory option
    /// One checked dispatcher per used structural function signature.
    IndirectDispatchers: Map<Wasm.FuncType, Ident.Ident>

    /// Function table base pointer expression (for call_indirect)
    FuncTable: HL.Expr
    /// Module function types
    FuncTypes: Wasm.FuncType list
    /// Type index for each function
    FuncTypeIndices: int list
    /// Type index for each imported function
    ImportFuncTypes: int list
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

let private trapPending (memory: CheckedMemory) =
    HL.Load(W32, LoadKind.stated ValueKind.Int, instancePointer memory.Instance InstanceLayout.TrapOffset)

/// The same slot is used by every callee. Putting this guard inside HL.Loop
/// charges the first iteration and every Continue, whatever its label depth.
let private chargeFuel fuel (memory: CheckedMemory) body =
    let slot = HL.PtrAdd(memory.Instance, HL.Const (int64 InstanceLayout.FuelOffset))
    let decrement = HL.Op(ISub W64, [HL.Var fuel; HL.Const 1L])
    HL.Let([fuel], HL.Load(W64, LoadKind.stated ValueKind.Int, slot),
           HL.IfRawBool(HL.Var fuel, HL.Seq(HL.Store(W64, slot, decrement), body),
                        trap memory TrapReason.FuelExhausted))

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

let private checkedTruncI32 ctx memory width signed next =
    let operand, rest = pop ctx
    let bits (n: double) =
        if width = W32 then int64 (System.BitConverter.SingleToInt32Bits(float32 n))
        else System.BitConverter.DoubleToInt64Bits(n)
    let convert = if width = W32 then Float32ToInt else FloatToInt
    withBits ctx operand (fun x ->
        // Positive IEEE encodings increase with magnitude. Negative ones do
        // too, but start at signed INT_MIN (-0.0). These two tests therefore
        // exclude infinities and NaNs of either sign, before conversion.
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
        HL.IfRawBool(HL.Op(IOr W32, [positive; negative]), wrap (next operands), invalid))


/// Guard machine division before evaluating it, including when Wasm drops its result.
let private checkedDivision ctx memory width signed remainder next =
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
    let success = wrap (next operands)
    let nonzero =
        if signed && not remainder then
            let minValue = if width = W32 then -2147483648L else System.Int64.MinValue
            let overflow = HL.Op(IAnd W32, [eq x minValue; eq y -1L])
            HL.IfRawBool(overflow, trap memory TrapReason.IntegerOverflow, success)
        else success
    let operand = if signed || width = W64 then id else unsignedI32
    HL.Let([lhs], operand a,
           HL.Let([rhs], operand b,
                  HL.IfRawBool(eq y 0L, trap memory TrapReason.DivideByZero, nonzero)))

let private memoryLengthSlot memory =
    HL.PtrAdd(memory.Instance, HL.Const (int64 InstanceLayout.MemoryLengthOffset))

let private memoryLength memory =
    HL.Load(W64, LoadKind.stated ValueKind.Int, memoryLengthSlot memory)

let private memoryPages memory = HL.Op(IShrU W64, [memoryLength memory; HL.Const 16L])

/// Mask the dynamic address before adding the full unsigned u32 offset. The
/// resulting u64 is compared before pointer arithmetic (including on a fault).
let private checkedAddress (ctx: Context) (memory: CheckedMemory)
                           (memArg: Wasm.MemArg) widthBytes addr success =
    let effective = Ident.genStated (fresh ctx "effective") ValueKind.Int
    let dynamicBits = unsignedI32 addr
    let offset = HL.Const (int64 (uint32 memArg.Offset))
    let sum = HL.Op(IAdd W64, [dynamicBits; offset])
    let lastByteExclusive =
        HL.Op(IAdd W64, [HL.Var effective; HL.Const (int64 widthBytes)])
    let inBounds =
        HL.Op(ICmpU(W64, Le), [lastByteExclusive; memoryLength memory])
    let displacement =
        if memory.TaggedBytes then HL.Op(IShl W64, [HL.Var effective; HL.Const 2L])
        else HL.Var effective
    HL.Let([effective], sum,
           HL.IfRawBool(inBounds,
                        success (HL.PtrAdd(ctx.MemBase, displacement)),
                        trap memory TrapReason.OutOfBounds))

// An exported ArrayBuffer stores each logical byte in a 32-bit Smi slot.
// Bind the backing address only inside the checked operation, after its guard.
let private withByteSlots ctx ptr emit =
    let baseId = Ident.genStated (fresh ctx "byte_slots") ValueKind.RawAddr
    let slot i =
        if i = 0 then HL.Var baseId
        else HL.PtrAdd(HL.Var baseId, HL.Const (int64 i * 4L))
    HL.Let([baseId], ptr, emit slot)

let private loadTaggedBytes ctx ptr count =
    withByteSlots ctx ptr (fun slot ->
        let byte i =
            let word = HL.Load(W32, LoadKind.stated ValueKind.Int, slot i)
            HL.Op(IShrU W32, [word; HL.Const 3L]) // a zero-filled slot also decodes to zero
        let mutable bits = byte 0
        for i = 1 to count - 1 do
            let shifted = HL.Op(IShl W64, [byte i; HL.Const (int64 i * 8L)])
            bits <- HL.Op(IOr W64, [bits; shifted])
        bits)

let private storeTaggedBytes ctx ptr count value body =
    let bits = Ident.genStated (fresh ctx "store_bits") ValueKind.Int
    withByteSlots ctx ptr (fun slot ->
        let mutable stores = body
        for i = count - 1 downto 0 do
            let shifted =
                if i = 0 then HL.Var bits
                else HL.Op(IShrU W64, [HL.Var bits; HL.Const (int64 i * 8L)])
            let b = HL.Op(IAnd W32, [shifted; HL.Const 255L])
            let smi = HL.Op(IOr W32, [HL.Op(IShl W32, [b; HL.Const 3L]); HL.Const 1L])
            stores <- HL.Seq(HL.Store(W32, slot i, smi), stores)
        HL.Let([bits], value, stores))

let private translateLoad (ctx: Context) memArg width widthBytes extend addr =
    let kind = LoadKind.stated ValueKind.Int
    match ctx.CheckedMemory with
    | None -> pushEvaluated ctx (extend (HL.Load(width, kind, memAddr ctx memArg addr)))
    | Some memory ->
        let value = Ident.genStated (fresh ctx "operand") ValueKind.Int
        let wrap body =
            checkedAddress ctx memory memArg widthBytes addr (fun ptr ->
                let bits =
                    if memory.TaggedBytes then loadTaggedBytes ctx ptr widthBytes
                    else HL.Load(width, kind, ptr)
                HL.Let([value], extend bits, body))
        wrap, push ctx (HL.Var value)

let private translateStore (ctx: Context) memArg width widthBytes addr value =
    let wrap body =
        match ctx.CheckedMemory with
        | None -> HL.Seq(HL.Store(width, memAddr ctx memArg addr, value), body)
        | Some memory ->
            checkedAddress ctx memory memArg widthBytes addr (fun ptr ->
                if memory.TaggedBytes then storeTaggedBytes ctx ptr widthBytes value body
                else HL.Seq(HL.Store(width, ptr, value), body))
    wrap

let private callArgs (ctx: Context) args =
    match ctx.CheckedMemory with
    | Some memory ->
        memory.Instance :: HL.Op(ISub W64, [HL.Var memory.RemainingDepth; HL.Const 1L]) :: args
    | None -> ctx.MemBase :: args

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
        if not funcType.Results.IsEmpty then
            let value = Ident.genStated (fresh ctx "call_result") ValueKind.Int
            let wrap body =
                HL.Let([value], callExpr,
                       HL.IfRawBool(trapPending memory,
                                    HL.Return [HL.Const 0L], body))
            wrap, push ctx (HL.Var value)
        else
            let wrap body =
                HL.Seq(callExpr,
                       HL.IfRawBool(trapPending memory,
                                    HL.Return [HL.Const 0L], body))
            wrap, ctx

/// Translate a single instruction
/// Returns: continuation function that wraps the rest of the code
/// The continuation pattern handles local.set which needs to wrap subsequent code
let rec translateInstr (ctx: Context) (instr: Wasm.Instr) : (HL.Expr -> HL.Expr) * Context =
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
        let local = ctx.Locals.[idx]
        pushEvaluated ctx (HL.Var local)

    // local.set pops value and wraps rest in Set expression
    | Wasm.LocalSet idx ->
        let local = ctx.Locals.[idx]
        let value, ctx1 = pop ctx
        let wrap body = HL.Seq(HL.Set(local, value), body)
        wrap, ctx1

    // Evaluate the value exactly once: a later local.set must not change the
    // value left on the operand stack by tee.
    | Wasm.LocalTee idx ->
        let local = ctx.Locals.[idx]
        let value, ctx1 = pop ctx
        let captured = Ident.genStated (fresh ctx "tee") ValueKind.Int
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
        | Some memory ->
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

    | Wasm.Block(bt, body) ->
        // Block creates a target for Break(0) - use HL.Block
        let ctx1 = { ctx with Blocks = BlockBlock :: ctx.Blocks }
        let bodyExpr = translateInstrsToExpr ctx1 body
        let ctx2 = { ctx with Blocks = ctx.Blocks }  // Restore block stack

        // Check if block has a result type
        match bt with
        | Wasm.BlockVal _ | Wasm.BlockTypeIdx _ ->
            // Block with result - body expression is the result
            id, push ctx2 (HL.Block bodyExpr)
        | Wasm.BlockEmpty ->
            // Block without result - wrap in Seq to discard result
            let wrap rest = HL.Seq(HL.Block bodyExpr, rest)
            wrap, ctx2

    | Wasm.Loop(bt, body) ->
        // Loop creates a target for Continue(0) (restart) and Break(0) (exit)
        let ctx1 = { ctx with Blocks = BlockLoop :: ctx.Blocks }
        let bodyExpr = translateInstrsToExpr ctx1 body
        let ctx2 = { ctx with Blocks = ctx.Blocks }

        // WASM loop: body executed repeatedly via Continue, Break exits
        // Add implicit Continue at end so fall-through loops
        let loopBody = HL.Seq(bodyExpr, HL.Continue 0)

        match bt with
        | Wasm.BlockVal _ | Wasm.BlockTypeIdx _ ->
            id, push ctx2 (HL.Loop loopBody)
        | Wasm.BlockEmpty ->
            let wrap rest = HL.Seq(HL.Loop loopBody, rest)
            wrap, ctx2

    | Wasm.If(bt, thenBody, elseBody) ->
        let cond, ctx1 = pop ctx

        let ctx2 = { ctx1 with Blocks = BlockIf :: ctx1.Blocks }
        let thenExpr = translateInstrsToExpr ctx2 thenBody
        let elseExpr = translateInstrsToExpr ctx2 elseBody
        let ctx3 = { ctx1 with Blocks = ctx.Blocks }

        match bt with
        | Wasm.BlockVal _ | Wasm.BlockTypeIdx _ ->
            // If with result - both branches return value
            id, push ctx3 (HL.IfRawBool(cond, thenExpr, elseExpr))
        | Wasm.BlockEmpty ->
            // If without result
            let wrap rest = HL.Seq(HL.IfRawBool(cond, thenExpr, elseExpr), rest)
            wrap, ctx3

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
        let typeIdx =
            if funcIdx < ctx.NumImportedFuncs then ctx.ImportFuncTypes.[funcIdx]
            else ctx.FuncTypeIndices.[funcIdx - ctx.NumImportedFuncs]
        let funcType = ctx.FuncTypes.[typeIdx]
        let args, rest = popN funcType.Params.Length ctx
        let callee = HL.Var (functionName ctx.NumImportedFuncs funcIdx)
        translateCall rest funcType (HL.WasmCall(callee, callArgs ctx args))

    | Wasm.CallIndirect(typeIdx, _tableIdx) ->
        let funcType = ctx.FuncTypes.[typeIdx]
        let tableIdx, ctx1 = pop ctx
        let args, ctx2 = popN funcType.Params.Length ctx1
        match ctx.CheckedMemory with
        | Some _ ->
            // The helper checks the unsigned index before dereferencing the
            // table, then calls only a statically named, matching Wasm function.
            let dispatcher = ctx.IndirectDispatchers.[funcType]
            let callExpr = HL.WasmCall(HL.Var dispatcher, callArgs ctx (tableIdx :: args))
            translateCall ctx2 funcType callExpr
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

    | Wasm.F32ConvertI64S | Wasm.F32ConvertI64U ->
        let a, ctx1 = pop ctx
        id, push ctx1 (HL.Intrinsic(Float32FromInt, [a]))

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

/// Translate a sequence of instructions to a single expression
and translateInstrsToExpr (ctx: Context) (instrs: Wasm.Instr list) : HL.Expr =
    match instrs with
    | [] ->
        // Empty instruction sequence - return top of stack or unit
        match ctx.Stack with
        | v :: _ -> v
        | [] -> HL.Const 0L

    | [instr] ->
        // Single instruction
        let wrap, ctx1 = translateInstr ctx instr
        let result =
            match ctx1.Stack with
            | v :: _ -> v
            | [] -> HL.Const 0L
        wrap result

    | instr :: rest ->
        // Multiple instructions - translate first, wrap rest
        let wrap, ctx1 = translateInstr ctx instr
        let restExpr = translateInstrsToExpr ctx1 rest
        wrap restExpr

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

/// The validator checks even a stack-polymorphic suffix after a transfer;
/// it has no execution path and must not be translated as operand accesses.
let rec private translateCheckedSeq memory hasResult labels ctx instrs finish =
    match instrs with
    | [] -> finish ctx
    | instr :: rest ->
        let next ctx' = translateCheckedSeq memory hasResult labels ctx' rest finish
        // Nested frames have no stack parameters. They can only return their
        // declared result, never read or disturb the suspended outer operands.
        let frame outer blockType makeBody =
            let result =
                match blockType with
                | Wasm.BlockEmpty -> None
                | Wasm.BlockVal (Wasm.I32 | Wasm.I64 | Wasm.F32 | Wasm.F64) ->
                    Some (Ident.genStated (fresh ctx "frame_result") ValueKind.Int)
                | _ -> invalidOp "Unexpected validated Wasm block type"
            let body label instructions =
                translateCheckedSeq memory hasResult (label :: labels) { outer with Stack = [] }
                                    instructions (leaveFrame result 0)
            let scope = makeBody (Exit result) body
            match result with
            | None -> HL.Seq(scope, next outer)
            | Some slot -> HL.Let([slot], HL.Const 0L, HL.Seq(scope, next (push outer (HL.Var slot))))
        match instr with
        | Wasm.Block(bt, instructions) ->
            frame ctx bt (fun exit body -> HL.Block(body exit instructions))
        | Wasm.Loop(bt, instructions) ->
            // Wasm fallthrough exits; only a branch to the loop label repeats.
            let fuel = Ident.genStated (fresh ctx "remaining_fuel") ValueKind.Int
            frame ctx bt (fun _ body -> HL.Loop(chargeFuel fuel memory (body Restart instructions)))
        | Wasm.If(bt, yes, no) ->
            let cond, outer = pop ctx
            frame outer bt (fun exit body ->
                HL.Block(HL.IfRawBool(i32Condition cond, body exit yes, body exit no)))
        | Wasm.Br depth -> branchTo labels depth ctx
        | Wasm.BrIf depth ->
            let cond, operands = pop ctx
            HL.IfRawBool(i32Condition cond, branchTo labels depth operands, next operands)
        | Wasm.BrTable(depths, fallback) ->
            let index, operands = pop ctx
            let selector = Ident.genStated (fresh ctx "selector") ValueKind.Int
            let table operands =
                let rec select i = function
                    | [] -> branchTo labels fallback operands
                    | depth :: tail ->
                        let test = HL.Op(ICmp(W32, Eq), [HL.Var selector; HL.Const i])
                        HL.IfRawBool(test, branchTo labels depth operands, select (i + 1L) tail)
                select 0L depths
            // All targets have the same arity. Bind a carried operand once,
            // rather than copying its expression tree into every table arm.
            let dispatch =
                match labels.[fallback] with
                | Function true | Exit (Some _) ->
                    let value, lower = pop operands
                    let wrap, captured = pushEvaluated lower value
                    wrap (table captured)
                | _ -> table operands
            HL.Let([selector], index, dispatch)
        | Wasm.Return -> returnFromFunction hasResult ctx
        | Wasm.Unreachable -> trap memory TrapReason.Unreachable
        | Wasm.I32DivS -> checkedDivision ctx memory W32 true false next
        | Wasm.I32DivU -> checkedDivision ctx memory W32 false false next
        | Wasm.I32RemS -> checkedDivision ctx memory W32 true true next
        | Wasm.I32RemU -> checkedDivision ctx memory W32 false true next
        | Wasm.I64DivS -> checkedDivision ctx memory W64 true false next
        | Wasm.I64DivU -> checkedDivision ctx memory W64 false false next
        | Wasm.I64RemS -> checkedDivision ctx memory W64 true true next
        | Wasm.I64RemU -> checkedDivision ctx memory W64 false true next
        | Wasm.I32TruncF32S -> checkedTruncI32 ctx memory W32 true next
        | Wasm.I32TruncF32U -> checkedTruncI32 ctx memory W32 false next
        | Wasm.I32TruncF64S -> checkedTruncI32 ctx memory W64 true next
        | Wasm.I32TruncF64U -> checkedTruncI32 ctx memory W64 false next
        | ordinary ->
            let wrap, operands = translateInstr ctx ordinary
            wrap (next operands)

// ============================================================================
// Function Translation
// ============================================================================

type private CheckedModule = { MaxPages: int; TaggedBytes: bool; Charges: int[] }

/// Translate a WASM function to a LetRec-compatible tuple (name, params, rest, body)
let private translateFuncWithMemory (checkedModule: CheckedModule option) (dispatchers: Map<Wasm.FuncType, Ident.Ident>) (m: Wasm.Module) (funcIdx: int) (func: Wasm.Func) : Js.IR.Ident.Ident * HL.Params * Js.IR.Ident.Ident option * HL.Expr =
    let funcType = m.Types.[func.TypeIdx]

    // Wasm numeric values (including floating-point bit patterns) are untagged integers
    // in this IR. The implicit first argument is always an untraced native address.
    let contextParam =
        Ident.genStated (if Option.isSome checkedModule then "instance" else "mem_base") ValueKind.RawAddr
    let memBase, checkedMemory =
        match checkedModule with
        | Some layout ->
            let instance = HL.Var contextParam
            instancePointer instance InstanceLayout.MemoryOffset,
            Some { MaxPages = layout.MaxPages; TaggedBytes = layout.TaggedBytes
                   Instance = instance; RemainingDepth = Ident.genStated "depth" ValueKind.Int }
        | None -> HL.Var contextParam, None
    let paramLocals = funcType.Params |> List.mapi (fun i _ -> Ident.genStated (sprintf "param_%d" i) ValueKind.Int)
    let bodyLocalCount = func.Locals |> List.sumBy (fun local -> local.Count)
    let bodyLocals = [0..bodyLocalCount-1] |> List.map (fun i -> Ident.genStated (sprintf "local_%d" i) ValueKind.Int)
    let allLocals = paramLocals @ bodyLocals

    // Count imported globals
    let numImportedGlobals =
        m.Imports |> List.filter (fun imp ->
            match imp.Desc with Wasm.ImportGlobal _ -> true | _ -> false) |> List.length

    // Create global variable names (imported + defined)
    let globals =
        if Option.isSome checkedMemory then []
        else
            let imported = [0..numImportedGlobals-1] |> List.map (fun i -> Ident.genStated (sprintf "global_import_%d" i) ValueKind.Int)
            let defined = m.Globals |> List.mapi (fun i _ -> Ident.genStated (sprintf "global_%d" i) ValueKind.Int)
            imported @ defined

    // Get imported function type indices
    let importFuncTypes = importFunctionTypes m

    let numImportedFuncs = importFuncTypes.Length

    let ctx = {
        Stack = []
        Locals = allLocals
        Globals = globals
        MemBase = memBase
        CheckedMemory = checkedMemory
        IndirectDispatchers = dispatchers
        FuncTable = HL.Var (Ident.genStated "func_table" ValueKind.RawAddr)
        FuncTypes = m.Types
        FuncTypeIndices = m.Functions
        ImportFuncTypes = importFuncTypes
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
        | Some memory -> guardEntry memory checkedModule.Value.Charges.[numImportedFuncs + funcIdx] withLocals
        | None when hasResult -> HL.Return [withLocals]
        | None -> HL.Seq(withLocals, HL.Return [HL.Const 0L])

    (Ident.genStated (sprintf "__wasm_func_%d" funcIdx) ValueKind.Int,
     HL.Params.plain (contextParam :: (match checkedMemory with Some memory -> memory.RemainingDepth :: paramLocals | None -> paramLocals)),
     None,
     finalBody)

let translateFunc (m: Wasm.Module) (funcIdx: int) (func: Wasm.Func) =
    translateFuncWithMemory None Map.empty m funcIdx func

let private requireNoUnlinkedImports (m: Wasm.Module) =
    if not m.Imports.IsEmpty then invalidArg (nameof m) "Wasm imports require a linked instance"

/// The checked boundary passes only untraced integer bits and a native context.
/// Slot zero selects the import; the managed callback copies its arguments before
/// entering user code (which may reenter Wasm and reuse these slots).
let private generateCheckedImports (layout: CheckedModule) (m: Wasm.Module) importTypes =
    importTypes |> List.mapi (fun index typeIdx ->
        let signature = m.Types.[typeIdx]
        let instance = Ident.genStated "instance" ValueKind.RawAddr
        let depth = Ident.genStated "depth" ValueKind.Int
        let args = Ident.genStated "import_args" ValueKind.RawAddr
        let result = Ident.genStated "import_result" ValueKind.Int
        let parameters = signature.Params |> List.mapi (fun i _ -> Ident.genStated (sprintf "arg_%d" i) ValueKind.Int)
        let memory = { MaxPages = layout.MaxPages; TaggedBytes = layout.TaggedBytes
                       Instance = HL.Var instance; RemainingDepth = depth }
        let store i value =
            HL.Store(W64, HL.PtrAdd(HL.Var args, HL.Const (8L * int64 i)), value)
        let call = HL.semanticBuiltin Js.IR.SemanticDomains.WasmSemantics InstanceLayout.ImportBuiltin [memory.Instance]
        let returnValue =
            match signature.Results with
            | [] -> HL.Const 0L
            | [Wasm.I32] -> unsignedI32 (HL.Var result)
            | [Wasm.F64] -> HL.Var result
            | _ -> invalidOp "Unsupported validated Wasm import result"
        let invoke =
            HL.Let([result], call,
                   HL.IfRawBool(trapPending memory, HL.Return [HL.Const 0L], HL.Return [returnValue]))
        let rec marshalArgs slot = function
            | [] -> invoke
            | p :: rest -> HL.Seq(store slot (HL.Var p), marshalArgs (slot + 1) rest)
        let publishDepth =
            HL.Store(W64, HL.PtrAdd(memory.Instance, HL.Const (int64 InstanceLayout.DepthOffset)),
                     HL.Op(ISub W64, [HL.Var depth; HL.Const 1L]))
        let body =
            HL.Let([args], instancePointer memory.Instance InstanceLayout.ArgsOffset,
                   HL.Seq(store 0 (HL.Const (int64 index)), HL.Seq(publishDepth, marshalArgs 1 parameters)))
        Ident.genStated (sprintf "__wasm_import_%d" index) ValueKind.Int,
        HL.Params.plain (instance :: depth :: parameters), None, guardEntry memory layout.Charges.[index] body)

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

/// A checked site calls one helper for its structural signature, rather than
/// embedding a potentially large dispatch tree into every Wasm function.
let private indirectSignatures (m: Wasm.Module) =
    let rec used instructions =
        instructions |> List.collect (function
            | Wasm.CallIndirect(typeIdx, _) -> [m.Types.[typeIdx]]
            | Wasm.Block(_, body) | Wasm.Loop(_, body) -> used body
            | Wasm.If(_, yes, no) -> used yes @ used no
            | _ -> [])
    m.Code |> List.collect (fun func -> used func.Body) |> List.distinct

let private generateIndirectDispatchers (m: Wasm.Module) (table: int[]) importCount (functionTypes: int list) =
    let tableLength =
        match m.Tables with
        | tableType :: _ -> tableType.Limits.Min
        | [] -> 0
    let initialized =
        table |> Array.filter (fun funcIdx -> funcIdx >= 0) |> Array.distinct |> Array.sort
    let dispatchers =
        indirectSignatures m
        |> List.mapi (fun ordinal signature ->
            signature, Ident.genStated (sprintf "__wasm_indirect_%d" ordinal) ValueKind.Int)
    let helpers =
        dispatchers |> List.map (fun (signature, name) ->
            let instance = Ident.genStated "instance" ValueKind.RawAddr
            let depth = Ident.genStated "depth" ValueKind.Int
            let index = Ident.genStated "table_index" ValueKind.Int
            let bounded = Ident.genStated "bounded_index" ValueKind.Int
            let target = Ident.genStated "table_target" ValueKind.Int
            let args =
                signature.Params
                |> List.mapi (fun i _ -> Ident.genStated (sprintf "arg_%d" i) ValueKind.Int)
            let memory = { MaxPages = 0; TaggedBytes = false; Instance = HL.Var instance; RemainingDepth = depth }
            let mismatch = trap memory TrapReason.SignatureMismatch
            let candidates =
                initialized
                |> Array.filter (fun funcIdx -> m.Types.[functionTypes.[funcIdx]] = signature)
            let rec dispatch first last =
                if first = last then mismatch
                elif last = first + 1 then
                    let funcIdx = candidates.[first]
                    let matches =
                        HL.Op(ICmp(W32, Eq), [HL.Var target; HL.Const (int64 funcIdx)])
                    let direct =
                        HL.WasmCall(HL.Var(functionName importCount funcIdx),
                                    HL.Var instance :: HL.Var depth :: List.map HL.Var args)
                    HL.IfRawBool(matches, HL.Return [direct], mismatch)
                else
                    let middle = first + (last - first) / 2
                    let less =
                        HL.Op(ICmpU(W32, Lt),
                              [HL.Var target; HL.Const (int64 candidates.[middle])])
                    HL.IfRawBool(less, dispatch first middle, dispatch middle last)
            let offset = HL.Op(IMul W64, [HL.Var bounded; HL.Const 4L])
            let slot =
                HL.PtrAdd(instancePointer (HL.Var instance) InstanceLayout.TableOffset, offset)
            let body =
                HL.Let([bounded], unsignedI32 (HL.Var index),
                       HL.IfRawBool(
                           HL.Op(ICmpU(W64, Lt), [HL.Var bounded; HL.Const (int64 tableLength)]),
                           HL.Let([target], HL.Load(W32, LoadKind.stated ValueKind.Int, slot),
                                  HL.IfRawBool(
                                      HL.Op(ICmp(W32, Eq), [HL.Var target; HL.Const -1L]),
                                      trap memory TrapReason.NullElement,
                                      dispatch 0 candidates.Length)),
                           trap memory TrapReason.TableBounds))
            name, HL.Params.plain (instance :: depth :: index :: args), None, body)
    Map.ofList dispatchers, helpers

/// Slot 0 selects a host-callable function; slots 1..N hold its arguments.
/// readSlot loads from the trusted fixed buffer or from the invocation.
let private translateCallableWithMemory checkedModule table entries (m: Wasm.Module) contextArg readSlot : HL.Module =
    let importTypes = importFunctionTypes m
    let importCount = importTypes.Length
    let functionTypes = importTypes @ m.Functions
    let imports =
        match checkedModule with
        | Some layout -> generateCheckedImports layout m importTypes
        | None -> requireNoUnlinkedImports m; []
    let dispatchers, indirectHelpers =
        match checkedModule with
        | Some _ -> generateIndirectDispatchers m table importCount functionTypes
        | None -> Map.empty, []
    let funcs = m.Code |> List.mapi (translateFuncWithMemory checkedModule dispatchers m)

    let funcIdxExpr = readSlot 0

    let dispatch =
        entries
        |> List.fold (fun elseExpr exportedIdx ->
            let funcName = functionName importCount exportedIdx
            let funcType = m.Types.[functionTypes.[exportedIdx]]
            // Load args from buffer: slot i+1 for param i
            let params' = [for i in 1..funcType.Params.Length -> readSlot i]
            let args =
                match checkedModule with
                | Some _ ->
                    let depth = HL.Load(W64, LoadKind.stated ValueKind.Int,
                                        HL.PtrAdd(contextArg, HL.Const (int64 InstanceLayout.DepthOffset)))
                    contextArg :: depth :: params'
                | None -> contextArg :: params'
            // No Wasm continuation here: Invoke checks the trap flag on return.
            let call = HL.Return [HL.WasmCall(HL.Var funcName, args)]
            HL.IfRawBool(HL.Op(ICmp(W64, Eq), [funcIdxExpr; HL.Const (int64 exportedIdx)]),
                  call, elseExpr)
        ) (HL.Return [HL.Const 0L])

    let allFuncs = imports @ funcs @ indirectHelpers
    let module' =
        if List.isEmpty allFuncs then { HL.Module.Main = dispatch }
        else { HL.Module.Main = HL.LetRec(allFuncs, dispatch) }
    requireWasmHighLangModule "WASM callable frontend" module'

/// Only the native entry adapter reads the ambient JIT context. The Wasm
/// dispatcher and every direct callee receive it as an ordinary raw address.
let internal translateModuleValidatedCallable (validated: WasmEngine.Validation.ValidatedModule) : HL.Module =
    let m = WasmEngine.Validation.moduleAst validated
    let instance = Ident.genStated "entry_context" ValueKind.RawAddr
    let args = Ident.genStated "invocation_args" ValueKind.RawAddr
    let index = Ident.genStated "export_index" ValueKind.Int
    let loadSlot i =
        HL.Load(W64, LoadKind.stated ValueKind.Int,
                HL.PtrAdd(HL.Var args, HL.Const (int64 i * 8L)))
    let readSlot i = if i = 0 then HL.Var index else loadSlot i

    // CtxPtr is a runtime operation, not a Wasm operation. Validate the whole
    // source translation first, then bind its inputs at the native boundary.
    let table = WasmEngine.Validation.initialTable validated |> Option.defaultValue [||]
    let checkedModule =
        Some { MaxPages = WasmEngine.Validation.memoryMaxPages validated
               TaggedBytes = m.Exports |> List.exists (fun e -> e.Desc = Wasm.ExportMem 0)
               Charges = WasmEngine.Validation.functionCharges validated }
    let entries =
        [ for i = 0 to validated.CallableSignatures.Length - 1 do
              let struct (arity, _) = validated.CallableSignatures.[i]
              if arity >= 0 then yield i ]
    let wasm = translateCallableWithMemory checkedModule table entries m (HL.Var instance) readSlot
    { HL.Module.Main =
        HL.Let([instance], HL.CtxPtr,
               HL.Let([args], instancePointer (HL.Var instance) InstanceLayout.ArgsOffset,
                      HL.Let([index], loadSlot 0, wasm.Main))) }

let translateModuleCallable (m: Wasm.Module) (memPtr: int64) (argsPtr: int64) : HL.Module =
    let readSlot i =
        HL.Load(W64, LoadKind.stated ValueKind.Int, HL.Const(argsPtr + int64 i * 8L))
    let entries =
        m.Exports |> List.choose (fun e -> match e.Desc with Wasm.ExportFunc i -> Some i | _ -> None)
        |> List.distinct
    translateCallableWithMemory None [||] entries m (HL.Const memPtr) readSlot
