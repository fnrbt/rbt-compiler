/// Baseline JIT: single-pass HighLang → x86-64 compiler
/// No intermediate IRs, no SSA, no register allocation.
/// Variables live on the stack frame. Compiles fast, runs slower.
module Js.Compile.BaselineJIT

open System.Collections.Generic
open Js.Compile.JsIR
open Js.IR.Types
open Js.IR.Ident
open Js.Asm.Encoding
open Js.Asm.StructuredAsm
open Js.Asm.BackendInterface
open Js.Asm.X64Codec
module HL = Js.IR.HighLang
module X64 = Js.Asm.Encoding.X64

// X64Codec helpers (available via open but aliased for clarity)
let private x64Sub = subRegReg
let private x64And = andRegReg
let private x64Or = orRegReg
let private x64Test = testRegReg

// BL_TRACE flag — checked once at module init
let private blTrace = System.Environment.GetEnvironmentVariable("BL_TRACE") <> null
let private blDebugArrayFns = System.Environment.GetEnvironmentVariable("BL_DEBUG_ARRAY_FNS") <> null
let private blDebugCallSkip = System.Environment.GetEnvironmentVariable("BL_DEBUG_CALL_SKIP") <> null
let private blDebugICAlign = System.Environment.GetEnvironmentVariable("BL_DEBUG_IC_ALIGN") <> null
let private blDebugNullish = System.Environment.GetEnvironmentVariable("BL_DEBUG_NULLISH") <> null
let private blProfileMainOnly = System.Environment.GetEnvironmentVariable("BL_PROFILE_MAIN_ONLY") <> null
let private blProfileDeferred = System.Environment.GetEnvironmentVariable("BL_PROFILE_DEFERRED") <> null
let private blNoHlFallback = System.Environment.GetEnvironmentVariable("JS_BASELINE_NO_HL_FALLBACK") = "1"
let private blTraceFtIdx =
    match System.Environment.GetEnvironmentVariable("JS_BASELINE_DEBUG_TRACE_FTIDX") with
    | null
    | "" -> None
    | s ->
        match System.Int32.TryParse(s) with
        | true, v when v >= 0 -> Some v
        | _ -> None
let private blTraceStmtStart =
    match System.Environment.GetEnvironmentVariable("JS_BASELINE_DEBUG_TRACE_STMT_START") with
    | null
    | "" -> None
    | s ->
        match System.Int32.TryParse(s) with
        | true, v when v >= 0 -> Some v
        | _ -> None
let private blTraceStmtEnd =
    match System.Environment.GetEnvironmentVariable("JS_BASELINE_DEBUG_TRACE_STMT_END") with
    | null
    | "" -> None
    | s ->
        match System.Int32.TryParse(s) with
        | true, v when v >= 0 -> Some v
        | _ -> None
// ============================================================================
// Native debug callback (SysV: arg in RDI, second arg in RSI)
// ============================================================================
type private DebugPrintDelegate = delegate of int64 * int64 -> int64
let private debugPrintImpl (tag: int64) (v: int64) : int64 =
    let vtag = v &&& 7L
    let tagStr = match tag with | 1L -> "globalThis" | 2L -> "obj_create" | 3L -> "obj_set_prop" | 4L -> "ICGet" | _ -> sprintf "tag%d" tag
    if vtag = 1L then eprintfn "[bl-rt:%s] Smi(%d)" tagStr (v >>> 3)
    elif vtag = 3L then eprintfn "[bl-rt:%s] undefined" tagStr
    elif vtag = 2L then eprintfn "[bl-rt:%s] null" tagStr
    elif vtag = 0L then
        eprintfn "[bl-rt:%s] heap(0x%X)" tagStr v
        if Js.Value.Tagged.isString (int32 v) then
            try
                let s = Js.Runtime.Heap.readString(nativeint (Js.Value.Tagged.heapAbsolute (int32 v)))
                eprintfn "[bl-rt:%s] string=%A" tagStr s
            with ex ->
                eprintfn "[bl-rt:%s] string-read-failed: %s" tagStr ex.Message
        if tag = 1202L || tag = 1568702L || tag = 1568722L || tag = 1572062L || tag = 1572063L then
            try
                let absPtr = nativeint (Js.Value.Tagged.heapAbsolute (int32 v))
                let header = System.Runtime.InteropServices.Marshal.ReadInt32(absPtr)
                let shapeId = Js.Object.JsObject.readShapeId absPtr
                let props =
                    Js.Runtime.StructuredClone.enumerateNativeProperties(int64 shapeId)
                    |> List.truncate 12
                    |> List.map fst
                    |> String.concat ","
                eprintfn "[bl-rt:%s] hdr=0x%08X shape=0x%X props=%s" tagStr header shapeId props
            with ex ->
                eprintfn "[bl-rt:%s] heap-summary-failed: %s" tagStr ex.Message
    else eprintfn "[bl-rt:%s] 0x%X (tag=%d)" tagStr v vtag
    v  // return value unchanged

let mutable private debugPrintDelegateHandle : DebugPrintDelegate = null
let mutable private debugPrintAddr : int64 = 0L

let private getDebugPrintAddr () =
    if debugPrintAddr = 0L then
        debugPrintDelegateHandle <- DebugPrintDelegate(debugPrintImpl)
        debugPrintAddr <- int64 (System.Runtime.InteropServices.Marshal.GetFunctionPointerForDelegate(debugPrintDelegateHandle))
    debugPrintAddr

let private compileExprProfile =
    System.Collections.Generic.Dictionary<string, struct(int64 * int)>(System.StringComparer.Ordinal)

let private compileExprKind (expr: HL.Expr) =
    match expr with
    | HL.Lit _ -> "Lit"
    | HL.Var _ -> "Var"
    | HL.Set _ -> "Set"
    | HL.Let _ -> "Let"
    | HL.Seq _ -> "Seq"
    | HL.If _ -> "If"
    | HL.Block _ -> "Block"
    | HL.Loop _ -> "Loop"
    | HL.Return _ -> "Return"
    | HL.Op _ -> "Op"
    | HL.JsOp _ -> "JsOp"
    | HL.Load _ -> "Load"
    | HL.Store _ -> "Store"
    | HL.JsPropGet _ -> "JsPropGet"
    | HL.JsPropSet _ -> "JsPropSet"
    | HL.JsPropGetDyn _ -> "JsPropGetDyn"
    | HL.JsPropSetDyn _ -> "JsPropSetDyn"
    | HL.JsArrayGet _ -> "JsArrayGet"
    | HL.JsArraySet _ -> "JsArraySet"
    | HL.JsNewArray _ -> "JsNewArray"
    | HL.JsNewObject _ -> "JsNewObject"
    | HL.Call _ -> "Call"
    | HL.Builtin _ -> "Builtin"
    | HL.Intrinsic _ -> "Intrinsic"
    | HL.Throw _ -> "Throw"
    | HL.Try _ -> "Try"
    | HL.Rethrow _ -> "Rethrow"
    | HL.Await _ -> "Await"
    | HL.Yield _ -> "Yield"
    | HL.LetRec _ -> "LetRec"
    | HL.Lambda _ -> "Lambda"
    | HL.Break _ -> "Break"
    | HL.Continue _ -> "Continue"
    | HL.ICGet _ -> "ICGet"

let private clearCompileExprProfile () =
    compileExprProfile.Clear()

let private addCompileExprProfile (kind: string) (elapsedTicks: int64) =
    match compileExprProfile.TryGetValue(kind) with
    | true, struct(ticks, count) ->
        compileExprProfile.[kind] <- struct(ticks + elapsedTicks, count + 1)
    | false, _ ->
        compileExprProfile.[kind] <- struct(elapsedTicks, 1)

let private dumpCompileExprProfile () =
    if compileExprProfile.Count > 0 then
        let tickMs = 1000.0 / float System.Diagnostics.Stopwatch.Frequency
        compileExprProfile
        |> Seq.map (fun kv ->
            let struct(ticks, count) = kv.Value
            kv.Key, ticks, count, float ticks * tickMs)
        |> Seq.sortByDescending (fun (_, ticks, _, _) -> ticks)
        |> Seq.truncate 12
        |> Seq.map (fun (kind, _ticks, count, ms) -> sprintf "%s=%.0fms/%d" kind ms count)
        |> String.concat ", "
        |> eprintfn "[baseline-main-only-expr-profile] %s"

let private compileHelperProfile =
    System.Collections.Generic.Dictionary<string, struct(int64 * int)>(System.StringComparer.Ordinal)

let private clearCompileHelperProfile () =
    compileHelperProfile.Clear()

let private addCompileHelperProfile (kind: string) (elapsedTicks: int64) =
    match compileHelperProfile.TryGetValue(kind) with
    | true, struct(ticks, count) ->
        compileHelperProfile.[kind] <- struct(ticks + elapsedTicks, count + 1)
    | false, _ ->
        compileHelperProfile.[kind] <- struct(elapsedTicks, 1)

let private dumpCompileHelperProfile () =
    if compileHelperProfile.Count > 0 then
        let tickMs = 1000.0 / float System.Diagnostics.Stopwatch.Frequency
        compileHelperProfile
        |> Seq.map (fun kv ->
            let struct(ticks, count) = kv.Value
            kv.Key, ticks, count, float ticks * tickMs)
        |> Seq.sortByDescending (fun (_, ticks, _, _) -> ticks)
        |> Seq.truncate 12
        |> Seq.map (fun (kind, _ticks, count, ms) -> sprintf "%s=%.0fms/%d" kind ms count)
        |> String.concat ", "
        |> eprintfn "[baseline-main-only-helper-profile] %s"

// ============================================================================
// JitCfg (baseline's own CFG type — separate from LowCodeGen's)
// ============================================================================

type BLJitCfg = {
    Blocks: ResizeArray<CBlock>
    Labels: Dictionary<string, int>
}

let jitNewBlock (cfg: BLJitCfg) =
    let idx = cfg.Blocks.Count
    cfg.Blocks.Add({ Insns = ResizeArray(); Term = None })
    idx

let jitEmit (cfg: BLJitCfg) (block: int) (instr: CInstr) =
    cfg.Blocks.[block].Insns.Add(instr)

let jitTerm (cfg: BLJitCfg) (block: int) (term: CTerm) =
    if cfg.Blocks.[block].Term.IsNone then
        cfg.Blocks.[block].Term <- Some term

let jitLabel (cfg: BLJitCfg) (name: string) =
    match cfg.Labels.TryGetValue(name) with
    | true, idx -> idx
    | false, _ ->
        let idx = jitNewBlock cfg
        cfg.Labels.[name] <- idx
        idx

// ============================================================================
// Context
// ============================================================================

type BaselineCtx = {
    Cfg: BLJitCfg
    Locals: Dictionary<string, int>       // var name → stack slot offset from RBP (negative)
    mutable NextSlot: int                  // next stack offset to allocate (grows negative)
    InitialStackOffset: int               // first slot offset (-8 for funcs, -40 for main)
    IsMainEntry: bool
    LoopStack: Stack<int * int>           // (continueBlock, breakBlock)
    BlockStack: Stack<int>                // break targets for Block nodes
    LabelTargets: Stack<string * (int option * int)> // (label, (continueTarget, breakTarget))
    TryStack: Stack<int * int>            // (handlerBlock, savedExnSlot)
    FuncName: string
    /// Captured variable indices for current closure (name → capture index)
    CaptureIndices: Dictionary<string, int>
    /// Parameters for the current function
    Params: string list
    /// Whether this function has a 'this' param
    HasThis: bool
    /// Rest parameter name (if any)
    RestParam: string option
    /// Builtin registry for resolving builtin addresses
    Builtins: BuiltinRegistry
    /// Outer scope info for closures
    mutable IsInsideClosure: bool
    /// Variables that have been boxed (heap-allocated cell) for capture by closures
    BoxedVars: HashSet<string>
    /// Variables that will need boxing (from upfront closure capture analysis)
    NeedsBoxing: HashSet<string>
    /// Locals known to be implicitly undefined until first write.
    ImplicitUndefinedLocals: HashSet<string>
    /// FuncTable index for the current function (-1 for main)
    FtIdx: int
    /// Monotonic call-site debug sequence within the current function
    mutable DebugCallSeq: int
    /// Monotonic throw-site debug sequence within the current function
    mutable DebugThrowSeq: int
    /// Pending outer label to attach to the next direct loop/switch body
    mutable PendingLabel: string option
    /// Optional precomputed outer-scope bindings available for closure capture.
    VisibleCaptureCandidates: Set<string> option
    /// Cached available-captures set keyed by (localsCount, captureCount).
    AvailableCapturesCache: (int * int * Set<string>) option ref
}

type private PreparedCtorBatch = {
    FuncSlot: int
    ProtoSlot: int
    CodePtrSlot: int
    BodyBlock: int
    DoneBlock: int
}

type private PreparedCallBatch = {
    FuncSlot: int
    CodePtrSlot: int
    BodyBlock: int
    DoneBlock: int
}

type private CtorStmtBatchTarget =
    | StoreCtorResultInLocal of name: string
    | StoreCtorResultInNamedProp of baseExpr: Js.Compile.JsIR.Expr * prop: string

type private StmtBatchMatch =
    /// Consecutive construct statements with the same safe constructor target.
    /// Invariant: constructor target expression is side-effect free enough to prepare once for the run.
    | CtorStmtBatch of targetExpr: Js.Compile.JsIR.Expr * items: (Js.Compile.JsIR.Expr list * CtorStmtBatchTarget) list
    /// Consecutive `var x = f(...)` declarations with the same safe plain-call target and no `this`.
    /// Invariant: target expression may be prepared once; only arguments vary per stmt.
    | PlainCallVarInitBatch of targetExpr: Js.Compile.JsIR.Expr * decls: Js.Compile.JsIR.VarInit list
    /// Consecutive `var x = new C(...)` declarations with the same safe constructor target.
    /// Invariant: constructor preparation may be shared; each argument list is still compiled independently.
    | CtorVarInitBatch of targetExpr: Js.Compile.JsIR.Expr * decls: Js.Compile.JsIR.VarInit list
    /// Consecutive `obj.prop = function ...` installs on the same safe receiver expression.
    /// Invariant: receiver chain may be loaded once; each function body is still compiled independently.
    | FunctionInstallBatch of baseExpr: Js.Compile.JsIR.Expr * items: (string * Js.Compile.JsIR.FuncDef) list
    /// Consecutive `obj.prop = value` writes on the same safe receiver expression.
    /// Invariant: receiver chain may be loaded once; only RHS expressions vary per stmt.
    | NamedPropWriteBatch of baseExpr: Js.Compile.JsIR.Expr * items: (string * Js.Compile.JsIR.Expr) list
    /// Consecutive `x = function ...` assignments in the same surrounding scope.
    /// Invariant: available outer captures are shared for the run; each function body is still distinct.
    | AssignedFunctionBatch of items: (string * Js.Compile.JsIR.FuncDef) list

// ============================================================================
// Constants
// ============================================================================

let private contextSize = Js.Runtime.Context.ContextSize
let private exnChainOffset = 112
let private entryRBPOffset = 168
let private allocPtrOffset = 0
let private allocEndOffset = 8
let private heapBaseOffset = 48
let private exnValueOffset = 192
let private currentBaselineFtIdxOffset = 424
let private globalThisOffset = 136
let private accessorGetterFnCtxOffset = 256
let private accessorThisObjCtxOffset = 264
let private proxyTargetCtxOffset = 304
let private proxyPropKeyCtxOffset = 312
let private proxyReceiverCtxOffset = 320

// NaN-boxing tags
let private tagUndefined = 0x3UL
let private tagNull = 0x2UL
let private tagTrue = 0x5UL
let private tagFalse = 0x4UL
let private tagSmiShift = 3
let private tagSmiBit = 0x1UL

// ============================================================================
// Emit helpers
// ============================================================================

/// Normalize a 32-bit tagged result in EAX into the 64-bit tagged format used by
/// baseline slots.
/// - Smis (tag == 1) must be sign-extended so negative ints preserve their upper bits.
/// - Heap pointers and other tagged immediates must be zero-extended; sign-extending
///   them corrupts compressed heap refs when bit 31 is set.
let private emitSignExtendResult (ctx: BaselineCtx) (block: int) =
    jitEmit ctx.Cfg block (CRaw [|
        0x89uy; 0xC1uy              // mov ecx, eax
        0x83uy; 0xE1uy; 0x07uy      // and ecx, 7
        0x89uy; 0xC2uy              // mov edx, eax        ; zero-extended copy in RDX
        0x48uy; 0x63uy; 0xC0uy      // movsxd rax, eax     ; sign-extended candidate
        0x83uy; 0xF9uy; 0x01uy      // cmp ecx, 1
        0x48uy; 0x0Fuy; 0x45uy; 0xC2uy // cmovne rax, rdx   ; non-Smis use zero-extended copy
    |])

/// Emit raw bytes to a block
let private emit (ctx: BaselineCtx) (block: int) (bytes: byte[]) =
    jitEmit ctx.Cfg block (CRaw bytes)

/// Load context field into register: mov dst, [r14 + (offset - contextSize)]
let private emitLoadCtx (ctx: BaselineCtx) (block: int) (dst: Reg) (offset: int) =
    let disp = offset - contextSize
    if disp >= -128 && disp <= 127 then
        emit ctx block (movRegMemDisp8 dst Reg.R14 (int8 disp))
    else
        emit ctx block (movRegMemDisp32 dst Reg.R14 disp)

/// Store register to context field: mov [r14 + (offset - contextSize)], src
let private emitStoreCtx (ctx: BaselineCtx) (block: int) (offset: int) (src: Reg) =
    let disp = offset - contextSize
    if disp >= -128 && disp <= 127 then
        emit ctx block (movMemDisp8Reg Reg.R14 (int8 disp) src)
    else
        emit ctx block (movMemDisp32Reg Reg.R14 disp src)

let private emitStoreCurrentBaselineFtIdx (ctx: BaselineCtx) (block: int) (ftIdx: int) =
    emit ctx block (X64.movImm64 Reg.RAX (uint64 (int64 ftIdx)))
    emitStoreCtx ctx block currentBaselineFtIdxOffset Reg.RAX

/// Load from stack slot [RBP + offset] into reg
let private emitLoadSlot (ctx: BaselineCtx) (block: int) (dst: Reg) (offset: int) =
    if offset >= -128 && offset <= 127 then
        emit ctx block (movRegMemDisp8 dst Reg.RBP (int8 offset))
    else
        emit ctx block (movRegMemDisp32 dst Reg.RBP offset)

/// Store reg to stack slot [RBP + offset]
let private emitStoreSlot (ctx: BaselineCtx) (block: int) (offset: int) (src: Reg) =
    if offset >= -128 && offset <= 127 then
        emit ctx block (movMemDisp8Reg Reg.RBP (int8 offset) src)
    else
        emit ctx block (movMemDisp32Reg Reg.RBP offset src)

/// Allocate a stack slot, return its RBP offset (negative)
let private allocSlot (ctx: BaselineCtx) =
    let off = ctx.NextSlot
    ctx.NextSlot <- ctx.NextSlot - 8
    off

/// Get or create slot for a local variable
let private getOrAllocLocal (ctx: BaselineCtx) (name: string) =
    match ctx.Locals.TryGetValue(name) with
    | true, off -> off
    | false, _ ->
        let off = allocSlot ctx
        ctx.Locals.[name] <- off
        off

/// Compute frame size from context
let private computeFrameSize (ctx: BaselineCtx) =
    let usedBytes = -(ctx.NextSlot) - (-ctx.InitialStackOffset)
    if usedBytes <= 0 then 0
    else (usedBytes + 15) &&& ~~~15

/// Emit stack allocation with page probing
let private emitStackAlloc (ctx: BaselineCtx) (block: int) (frameSize: int) =
    if frameSize > 0 then
        if frameSize <= 4096 then
            emit ctx block (X64.subImm32 Reg.RSP frameSize)
        else
            let pages = frameSize / 4096
            let remainder = frameSize % 4096
            for _ in 1..pages do
                emit ctx block (X64.subImm32 Reg.RSP 4096)
                emit ctx block [| 0x48uy; 0x85uy; 0x24uy; 0x24uy |] // test [rsp], rsp
            if remainder > 0 then
                emit ctx block (X64.subImm32 Reg.RSP remainder)
                emit ctx block [| 0x48uy; 0x85uy; 0x24uy; 0x24uy |]

/// Push RAX
let private emitPush (ctx: BaselineCtx) (block: int) (reg: Reg) =
    emit ctx block (X64.push reg)

/// Pop to reg
let private emitPop (ctx: BaselineCtx) (block: int) (reg: Reg) =
    emit ctx block (X64.pop reg)

/// mov RAX, imm64
let private emitMovImm64 (ctx: BaselineCtx) (block: int) (dst: Reg) (imm: uint64) =
    emit ctx block (X64.movImm64 dst imm)

/// mov dst, src (reg to reg)
let private emitMovRR (ctx: BaselineCtx) (block: int) (dst: Reg) (src: Reg) =
    if dst <> src then
        emit ctx block (X64.movRegReg dst src)

/// Call absolute address: mov rax, addr; call rax
let private emitCallAddr (ctx: BaselineCtx) (block: int) (addr: int64) =
    jitEmit ctx.Cfg block (CCallAddr addr)

let private emitDebugValue (ctx: BaselineCtx) (block: int) (tag: int64) (reg: Reg) =
    let dbg = getDebugPrintAddr()
    emitPush ctx block Reg.RAX
    emitPush ctx block Reg.RDI
    emitPush ctx block Reg.RSI
    emitMovImm64 ctx block Reg.RDI (uint64 tag)
    emitMovRR ctx block Reg.RSI reg
    emitMovImm64 ctx block Reg.RAX (uint64 dbg)
    emit ctx block (X64.subImm32 Reg.RSP 8)
    emit ctx block (X64.callReg Reg.RAX)
    emit ctx block (X64.addImm32 Reg.RSP 8)
    emitPop ctx block Reg.RSI
    emitPop ctx block Reg.RDI
    emitPop ctx block Reg.RAX

/// NaN-box a small integer: (n << 3) | 1
let private smiTag (n: int64) : uint64 =
    uint64 ((n <<< 3) ||| 1L)

// ============================================================================
// Builtin calling helpers
// ============================================================================

/// Call a builtin by name with args already on the native stack (cdecl).
/// Saves/restores caller-saved registers around the call.
/// Result in RAX.
let private emitBuiltinCall (ctx: BaselineCtx) (block: int) (name: string) (pushArgs: int -> int) : int =
    // Save caller-saved regs we care about (R8-R11 not used in baseline, but be safe)
    // In baseline JIT everything is on the stack, so we only need to preserve R12/R14 which are callee-saved
    // Just push args and call
    let mutable curBlock = block
    let argCount = pushArgs curBlock
    let addr =
        match ctx.Builtins.TryGetAddress name with
        | Some a -> a
        | None -> failwithf "BaselineJIT: unknown builtin '%s'" name

    // Align stack: we have argCount pushes. Need (argCount + return_addr) to be 16-byte aligned.
    // After call instruction pushes return addr, RSP must be 16-byte aligned.
    // Current RSP after our pushes: if argCount is even, we need a pad.
    let needPad = (argCount % 2) = 0
    if needPad then
        emit ctx curBlock (X64.subImm32 Reg.RSP 8)

    emitMovImm64 ctx curBlock Reg.RAX (uint64 addr)
    emit ctx curBlock (X64.callReg Reg.RAX)

    // Clean up stack
    let totalCleanup = argCount * 8 + (if needPad then 8 else 0)
    if totalCleanup > 0 then
        emit ctx curBlock (X64.addImm32 Reg.RSP totalCleanup)

    curBlock

/// Call a cdecl-style helper/builtin whose arguments are passed on the native stack.
/// Baseline functions keep RSP 16-byte aligned inside the body, so we need one
/// pad slot below the args only when the pushed arg count is odd.
let private emitStackCallAddrWithArgs (ctx: BaselineCtx) (block: int) (addr: int64) (argCount: int) (pushArgs: unit -> unit) =
    let needPad = (argCount % 2) <> 0
    if needPad then
        emit ctx block (X64.subImm32 Reg.RSP 8)
    pushArgs()
    emitMovImm64 ctx block Reg.RAX (uint64 addr)
    emit ctx block (X64.callReg Reg.RAX)
    let cleanup = argCount * 8 + (if needPad then 8 else 0)
    if cleanup > 0 then
        emit ctx block (X64.addImm32 Reg.RSP cleanup)

/// Collect Seq chain iteratively to avoid stack overflow
let private collectSeqChain (expr: HL.Expr) =
    let items = ResizeArray<HL.Expr>()
    let mutable cur = expr
    let mutable go = true
    while go do
        match cur with
        | HL.Seq(a, b) ->
            items.Add(a)
            cur <- b
        | _ ->
            items.Add(cur)
            go <- false
    items

let private isDiscardableSeqHead (expr: HL.Expr) =
    let rec go e =
        match e with
        | HL.Var _
        | HL.Lit _ -> true
        | HL.Seq(a, b) -> go a && go b
        | HL.Block body -> go body
        | HL.Let(_, value, body) -> go value && go body
        | HL.If(cond, thn, els) -> go cond && go thn && go els
        | _ -> false
    go expr

/// Resolve an Ident to its string name
let private identName (id: Ident) = toLabel id

let mutable private jsIrTempCounter = 0
let mutable private jsIrTempAllocCounter = 0

let private freshJsIrTempName () =
    jsIrTempCounter <- jsIrTempCounter + 1
    jsIrTempAllocCounter <- jsIrTempAllocCounter + 1
    sprintf "__jsir_tmp_%d" jsIrTempCounter

// ============================================================================
// Deferred function compilation tracking
// (must be defined before the rec/and chain that references them)
// ============================================================================

let mutable private lambdaCounter = 0

// ============================================================================
// Profiling: call counters + tier-up
// ============================================================================

/// Tier-up threshold: number of calls before recompiling with optimizing JIT
let mutable tierUpThreshold = 1000

/// Counter table: native memory, one int64 per function.
/// Initialized to tierUpThreshold; decremented each call. Fires tier-up at 0.
let mutable private counterTablePtr: nativeint = 0n
let mutable private counterTableCapacity = 0

let private ensureCounterTable (needed: int) =
    if counterTablePtr = 0n || needed > counterTableCapacity then
        let cap = max 4096 (needed * 2)
        if counterTablePtr <> 0n then
            System.Runtime.InteropServices.Marshal.FreeHGlobal(counterTablePtr)
        counterTablePtr <- System.Runtime.InteropServices.Marshal.AllocHGlobal(cap * 8)
        // Initialize all counters to threshold
        for i in 0..cap-1 do
            System.Runtime.InteropServices.Marshal.WriteInt64(counterTablePtr + nativeint (i * 8), int64 tierUpThreshold)
        counterTableCapacity <- cap

/// Get the native address of counter for a given ftIdx
let counterAddress (ftIdx: int) : nativeint =
    ensureCounterTable (ftIdx + 1)
    counterTablePtr + nativeint (ftIdx * 8)

/// HL function bodies indexed by FuncTable slot, for tier-up recompilation
let private baselineBodies = Dictionary<int, string * Ident list * Ident option * HL.Expr * string list>()
let private baselineJsIrBodies = Dictionary<int, string * Ident list * Ident option * Js.Compile.JsIR.Stmt list * Set<string> option * string list>()
let mutable private jsIrBodyToHlForTierUp: ((Js.Compile.JsIR.Stmt list * Set<string> option) -> HL.Expr) option = None

/// Store function body for potential tier-up
let private storeBodyForTierUp (ftIdx: int) (name: string) (parms: Ident list) (rest: Ident option) (body: HL.Expr) (captures: string list) =
    baselineBodies.[ftIdx] <- (name, parms, rest, body, captures)

let private storeJsIrBodyForTierUp (ftIdx: int) (name: string) (parms: Ident list) (rest: Ident option) (stmts: Js.Compile.JsIR.Stmt list) (mutableLocals: Set<string> option) (captures: string list) =
    baselineJsIrBodies.[ftIdx] <- (name, parms, rest, stmts, mutableLocals, captures)

/// Look up stored HL body for tier-up
let getBodyForTierUp (ftIdx: int) =
    match baselineBodies.TryGetValue(ftIdx) with
    | true, body -> Some body
    | _ ->
        match baselineJsIrBodies.TryGetValue(ftIdx), jsIrBodyToHlForTierUp with
        | (true, (name, parms, rest, stmts, mutableLocals, captures)), Some lower ->
            let body = lower (stmts, mutableLocals)
            baselineJsIrBodies.Remove(ftIdx) |> ignore
            baselineBodies.[ftIdx] <- (name, parms, rest, body, captures)
            Some (name, parms, rest, body, captures)
        | _ -> None

/// Track which functions have been tiered up (prevent double compilation)
let private tieredUpFunctions = HashSet<int>()

/// Check if function has already been tiered up
let isAlreadyTieredUp (ftIdx: int) = tieredUpFunctions.Contains(ftIdx)

/// Mark function as tiered up
let markTieredUp (ftIdx: int) = tieredUpFunctions.Add(ftIdx) |> ignore

/// Tier-up callback address (set by Compile.fs)
let mutable tierUpCallbackAddr: nativeint = 0n

/// Get tier-up stats
let getTierUpStats () =
    let total = baselineBodies.Count
    let tieredUp = tieredUpFunctions.Count
    (total, tieredUp)

// ============================================================================
// Deferred function compilation tracking
// ============================================================================

type PendingFunctionBody =
    | PendingHL of HL.Expr
    | PendingJsIR of Js.Compile.JsIR.Stmt list * Set<string> option

/// Pending function bodies to compile
let private pendingFunctions = ResizeArray<string * int * Ident list * Ident option * PendingFunctionBody * string list>()
type PendingFunctionInfo = string * int * Ident list * Ident option * PendingFunctionBody * string list

exception UnsupportedJsIrBaseline of string

let private unsupportedJsIr fmt =
    Printf.ksprintf (UnsupportedJsIrBaseline >> raise) fmt

let private jsIrDirectFallbackMessage (ctx: BaselineCtx) (kind: string) (reason: string) (shape: string) =
    sprintf "baseline direct JsIR fallback disallowed: ft=%d kind=%s reason=%s shape=%s" ctx.FtIdx kind reason shape

let private jsIrDirectFallbackTrace (ctx: BaselineCtx) (kind: string) (reason: string) (shape: string) =
    match blTraceFtIdx with
    | Some traceFtIdx when traceFtIdx = ctx.FtIdx ->
        eprintfn "[baseline-jsir-fallback] ft=%d kind=%s reason=%s shape=%s" ctx.FtIdx kind reason shape
    | _ -> ()

let private guardJsIrDirectFallback (ctx: BaselineCtx) (kind: string) (reason: string) (shape: string) =
    jsIrDirectFallbackTrace ctx kind reason shape
    if blNoHlFallback then
        raise (UnsupportedJsIrBaseline(jsIrDirectFallbackMessage ctx kind reason shape))

let private registerBaselineFunction (_ctx: BaselineCtx) (name: string) (ftIdx: int) (parms: Ident list) (rest: Ident option) (body: HL.Expr) (captureNames: string list) =
    pendingFunctions.Add((name, ftIdx, parms, rest, PendingHL body, captureNames))
    storeBodyForTierUp ftIdx name parms rest body captureNames

let private jsIrMutableLocalsCache =
    Dictionary<Js.Compile.JsIR.Stmt list, Set<string>>(HashIdentity.Reference)

let private registerBaselineJsIrFunction (_ctx: BaselineCtx) (name: string) (ftIdx: int) (parms: Ident list) (rest: Ident option) (stmts: Js.Compile.JsIR.Stmt list) (captureNames: string list) =
    let mutableLocals =
        match jsIrMutableLocalsCache.TryGetValue(stmts) with
        | true, cached -> cached
        | _ ->
            let rec expr acc = function
                | EAssign(EVar varName, rhs) -> expr (Set.add varName acc) rhs
                | EAssign(lhs, rhs) -> expr (expr acc lhs) rhs
                | EWrite(baseExpr, Computed key, value, _) -> expr (expr (expr acc baseExpr) key) value
                | EWrite(baseExpr, _, value, _) -> expr (expr acc baseExpr) value
                | ERead(baseExpr, Computed key, _) -> expr (expr acc baseExpr) key
                | ERead(baseExpr, _, _) -> expr acc baseExpr
                | EDelete(baseExpr, Computed key) -> expr (expr acc baseExpr) key
                | EDelete(baseExpr, _) -> expr acc baseExpr
                | ECall(target, thisArg, args, _, _) ->
                    let acc = expr acc target
                    let acc =
                        match thisArg with
                        | Some t -> expr acc t
                        | None -> acc
                    args |> List.fold expr acc
                | EBuiltinCall(_, args) ->
                    args |> List.fold expr acc
                | EObject props ->
                    props |> List.fold (fun acc (_, v) -> expr acc v) acc
                | EArray items
                | ESequence items ->
                    items |> List.fold expr acc
                | EFunction _ ->
                    acc
                | EAwait inner
                | ETypeOf inner
                | EUnary(_, inner) -> expr acc inner
                | EYield inner ->
                    match inner with
                    | Some e -> expr acc e
                    | None -> acc
                | EBinary(_, a, b)
                | EInstanceOf(a, b)
                | EIn(a, b) -> expr (expr acc a) b
                | EConditional(c, t, e) -> expr (expr (expr acc c) t) e
                | _ -> acc
            and stmt acc = function
                | SExpr e -> expr acc e
                | SBlock body
                | SLabel(_, body) -> stmtList acc body
                | SVarDecl decls ->
                    decls |> List.fold (fun acc d -> d.Value |> Option.map (expr acc) |> Option.defaultValue acc) acc
                | SFunctionDecl _ -> acc
                | SReturn value -> value |> Option.map (expr acc) |> Option.defaultValue acc
                | SThrow e -> expr acc e
                | SIf(cond, thn, els) ->
                    let acc = expr acc cond
                    let acc = stmtList acc thn
                    els |> Option.map (stmtList acc) |> Option.defaultValue acc
                | STry(body, catchClause, finallyBody) ->
                    let acc = stmtList acc body
                    let acc = catchClause |> Option.map (fun c -> stmtList acc c.Body) |> Option.defaultValue acc
                    finallyBody |> Option.map (stmtList acc) |> Option.defaultValue acc
                | _ -> acc
            and stmtList acc body = body |> List.fold stmt acc
            let computed = stmtList Set.empty stmts
            jsIrMutableLocalsCache.[stmts] <- computed
            computed
    pendingFunctions.Add((name, ftIdx, parms, rest, PendingJsIR(stmts, Some mutableLocals), captureNames))
    storeJsIrBodyForTierUp ftIdx name parms rest stmts (Some mutableLocals) captureNames

let clearPendingFunctions () =
    pendingFunctions.Clear()
    lambdaCounter <- 0

let getPendingFunctionsSnapshot () : PendingFunctionInfo list =
    pendingFunctions |> Seq.toList

// ============================================================================
// Transitional direct JsIR compilation
// ============================================================================

let private jsIrDeclaredNamesCache =
    Dictionary<Js.Compile.JsIR.Stmt list, Set<string>>(HashIdentity.Reference)

let private jsIrFuncFreeVarsCache =
    Dictionary<Js.Compile.JsIR.FuncDef, Set<string>>(HashIdentity.Reference)

let private jsIrCollectMutableLocals (stmts: Js.Compile.JsIR.Stmt list) =
    match jsIrMutableLocalsCache.TryGetValue(stmts) with
    | true, cached -> cached
    | _ ->
        let rec expr acc = function
            | EAssign(EVar name, rhs) -> expr (Set.add name acc) rhs
            | EAssign(lhs, rhs) -> expr (expr acc lhs) rhs
            | EWrite(baseExpr, Computed key, value, _) -> expr (expr (expr acc baseExpr) key) value
            | EWrite(baseExpr, _, value, _) -> expr (expr acc baseExpr) value
            | ERead(baseExpr, Computed key, _) -> expr (expr acc baseExpr) key
            | ERead(baseExpr, _, _) -> expr acc baseExpr
            | EDelete(baseExpr, Computed key) -> expr (expr acc baseExpr) key
            | EDelete(baseExpr, _) -> expr acc baseExpr
            | ECall(target, thisArg, args, _, _) ->
                let acc = expr acc target
                let acc =
                    match thisArg with
                    | Some t -> expr acc t
                    | None -> acc
                args |> List.fold expr acc
            | EBuiltinCall(_, args) ->
                args |> List.fold expr acc
            | EObject props ->
                props |> List.fold (fun acc (_, v) -> expr acc v) acc
            | EArray items
            | ESequence items ->
                items |> List.fold expr acc
            | EFunction _ ->
                acc
            | EAwait inner
            | ETypeOf inner
            | EUnary(_, inner) -> expr acc inner
            | EYield inner ->
                match inner with
                | Some e -> expr acc e
                | None -> acc
            | EBinary(_, a, b)
            | EInstanceOf(a, b)
            | EIn(a, b) -> expr (expr acc a) b
            | EConditional(c, t, e) -> expr (expr (expr acc c) t) e
            | _ -> acc
        and stmt acc = function
            | SExpr e -> expr acc e
            | SBlock body
            | SLabel(_, body) -> stmtList acc body
            | SVarDecl decls ->
                decls |> List.fold (fun acc d -> d.Value |> Option.map (expr acc) |> Option.defaultValue acc) acc
            | SFunctionDecl _ -> acc
            | SReturn value -> value |> Option.map (expr acc) |> Option.defaultValue acc
            | SThrow e -> expr acc e
            | SIf(cond, thn, els) ->
                let acc = expr acc cond
                let acc = stmtList acc thn
                els |> Option.map (stmtList acc) |> Option.defaultValue acc
            | STry(body, catchClause, finallyBody) ->
                let acc = stmtList acc body
                let acc = catchClause |> Option.map (fun c -> stmtList acc c.Body) |> Option.defaultValue acc
                finallyBody |> Option.map (stmtList acc) |> Option.defaultValue acc
            | _ -> acc
        and stmtList acc body = body |> List.fold stmt acc
        let mutableLocals = stmtList Set.empty stmts
        jsIrMutableLocalsCache.[stmts] <- mutableLocals
        mutableLocals

let private jsIrCollectDeclaredNames (stmts: Js.Compile.JsIR.Stmt list) =
    match jsIrDeclaredNamesCache.TryGetValue(stmts) with
    | true, cached -> cached
    | _ ->
        let rec stmt acc = function
            | SVarDecl decls ->
                decls |> List.fold (fun s d -> Set.add d.Name s) acc
            | SFunctionDecl(name, _) ->
                Set.add name acc
            | SBlock body
            | SLabel(_, body) ->
                stmtList acc body
            | SIf(_, thn, els) ->
                let acc = stmtList acc thn
                els |> Option.map (stmtList acc) |> Option.defaultValue acc
            | STry(body, catchClause, finallyBody) ->
                let acc = stmtList acc body
                let acc =
                    match catchClause with
                    | Some c ->
                        let acc =
                            match c.Binding with
                            | Some name -> Set.add name acc
                            | None -> acc
                        stmtList acc c.Body
                    | None -> acc
                finallyBody |> Option.map (stmtList acc) |> Option.defaultValue acc
            | SSwitch(_, cases) ->
                cases |> List.fold (fun s c -> stmtList s c.Body) acc
            | SLoop(_, init, _, _, body) ->
                let acc = init |> Option.map (stmt acc) |> Option.defaultValue acc
                stmtList acc body
            | SWith(_, body) ->
                stmtList acc body
            | _ -> acc
        and stmtList acc body = body |> List.fold stmt acc
        let declared = stmtList Set.empty stmts
        jsIrDeclaredNamesCache.[stmts] <- declared
        declared

let rec private jsIrCollectFreeVarsOfFunc (fn: Js.Compile.JsIR.FuncDef) =
    match jsIrFuncFreeVarsCache.TryGetValue(fn) with
    | true, cached -> cached
    | _ ->
        let fnDecls = jsIrCollectDeclaredNames fn.Body
        let paramSet = fn.Parameters |> Set.ofList
        let restSet = fn.RestParameter |> Option.map Set.singleton |> Option.defaultValue Set.empty
        let nameSet = fn.Name |> Option.map Set.singleton |> Option.defaultValue Set.empty
        let fnBound = Set.unionMany [fnDecls; paramSet; restSet; nameSet]
        let rec expr (bound: Set<string>) (acc: Set<string>) = function
            | ELiteral _
            | EThis
            | EGlobalThis -> acc
            | EVar name ->
                if Set.contains name bound then acc else Set.add name acc
            | EObject props ->
                props |> List.fold (fun s (_, v) -> expr bound s v) acc
            | EArray items
            | ESequence items ->
                items |> List.fold (expr bound) acc
            | EFunction nestedFn ->
                let nestedFree = jsIrCollectFreeVarsOfFunc nestedFn
                Set.union acc (Set.difference nestedFree bound)
            | ERead(baseExpr, PropertyKey.Computed key, _)
            | EDelete(baseExpr, PropertyKey.Computed key) ->
                expr bound (expr bound acc baseExpr) key
            | ERead(baseExpr, _, _)
            | EDelete(baseExpr, _) ->
                expr bound acc baseExpr
            | EWrite(baseExpr, PropertyKey.Computed key, value, _) ->
                expr bound (expr bound (expr bound acc baseExpr) key) value
            | EWrite(baseExpr, _, value, _) ->
                expr bound (expr bound acc baseExpr) value
            | ECall(target, thisArg, args, _, _) ->
                let acc = expr bound acc target
                let acc = thisArg |> Option.map (expr bound acc) |> Option.defaultValue acc
                args |> List.fold (expr bound) acc
            | EBuiltinCall(_, args) ->
                args |> List.fold (expr bound) acc
            | EAwait inner
            | ETypeOf inner
            | EUnary(_, inner) ->
                expr bound acc inner
            | EYield inner ->
                inner |> Option.map (expr bound acc) |> Option.defaultValue acc
            | EBinary(_, a, b)
            | EAssign(a, b)
            | EInstanceOf(a, b)
            | EIn(a, b) ->
                expr bound (expr bound acc a) b
            | EConditional(c, t, e) ->
                expr bound (expr bound (expr bound acc c) t) e
        and stmt (bound: Set<string>) (acc: Set<string>) = function
            | SExpr e
            | SThrow e
            | SExportDefault e ->
                expr bound acc e
            | SBlock body
            | SLabel(_, body) ->
                stmtList bound acc body
            | SVarDecl decls ->
                decls |> List.fold (fun s d -> d.Value |> Option.map (expr bound s) |> Option.defaultValue s) acc
            | SFunctionDecl(_, nestedFn) ->
                let nestedFree = jsIrCollectFreeVarsOfFunc nestedFn
                Set.union acc (Set.difference nestedFree bound)
            | SReturn value ->
                value |> Option.map (expr bound acc) |> Option.defaultValue acc
            | SIf(cond, thn, els) ->
                let acc = expr bound acc cond
                let acc = stmtList bound acc thn
                els |> Option.map (stmtList bound acc) |> Option.defaultValue acc
            | SBreak _
            | SContinue _
            | SExportNamed _ -> acc
            | STry(body, catchClause, finallyBody) ->
                let acc = stmtList bound acc body
                let acc =
                    match catchClause with
                    | Some c ->
                        let catchBound =
                            match c.Binding with
                            | Some name -> Set.add name bound
                            | None -> bound
                        stmtList catchBound acc c.Body
                    | None -> acc
                finallyBody |> Option.map (stmtList bound acc) |> Option.defaultValue acc
            | SSwitch(test, cases) ->
                let acc = expr bound acc test
                cases
                |> List.fold (fun s c ->
                    let s = c.Test |> Option.map (expr bound s) |> Option.defaultValue s
                    stmtList bound s c.Body) acc
            | SLoop(_, init, cond, step, body) ->
                let acc = init |> Option.map (stmt bound acc) |> Option.defaultValue acc
                let acc = cond |> Option.map (expr bound acc) |> Option.defaultValue acc
                let acc = step |> Option.map (expr bound acc) |> Option.defaultValue acc
                stmtList bound acc body
            | SWith(objExpr, body) ->
                stmtList bound (expr bound acc objExpr) body
        and stmtList bound acc body =
            body |> List.fold (stmt bound) acc
        let freeVars = stmtList fnBound Set.empty fn.Body
        jsIrFuncFreeVarsCache.[fn] <- freeVars
        freeVars

let private collectJsIrClosureCapturesWithInterest (interesting: Set<string>) (initialBound: Set<string>) (stmts: Js.Compile.JsIR.Stmt list) =
    let rec expr (bound: Set<string>) (acc: Set<string>) = function
        | ELiteral _
        | EThis
        | EGlobalThis -> acc
        | EVar name ->
            if Set.contains name interesting && not (Set.contains name bound) then Set.add name acc else acc
        | EObject props ->
            props |> List.fold (fun s (_, v) -> expr bound s v) acc
        | EArray items
        | ESequence items ->
            items |> List.fold (expr bound) acc
        | EFunction fn ->
            let nestedFree = jsIrCollectFreeVarsOfFunc fn
            Set.union acc (Set.intersect interesting (Set.difference nestedFree bound))
        | ERead(baseExpr, PropertyKey.Computed key, _)
        | EDelete(baseExpr, PropertyKey.Computed key) ->
            expr bound (expr bound acc baseExpr) key
        | ERead(baseExpr, _, _)
        | EDelete(baseExpr, _) ->
            expr bound acc baseExpr
        | EWrite(baseExpr, PropertyKey.Computed key, value, _) ->
            expr bound (expr bound (expr bound acc baseExpr) key) value
        | EWrite(baseExpr, _, value, _) ->
            expr bound (expr bound acc baseExpr) value
        | ECall(target, thisArg, args, _, _) ->
            let acc = expr bound acc target
            let acc = thisArg |> Option.map (expr bound acc) |> Option.defaultValue acc
            args |> List.fold (expr bound) acc
        | EBuiltinCall(_, args) ->
            args |> List.fold (expr bound) acc
        | EAwait inner
        | ETypeOf inner
        | EUnary(_, inner) ->
            expr bound acc inner
        | EYield inner ->
            inner |> Option.map (expr bound acc) |> Option.defaultValue acc
        | EBinary(_, a, b)
        | EAssign(a, b)
        | EInstanceOf(a, b)
        | EIn(a, b) ->
            expr bound (expr bound acc a) b
        | EConditional(c, t, e) ->
            expr bound (expr bound (expr bound acc c) t) e
    and stmt (bound: Set<string>) (acc: Set<string>) = function
        | SExpr e
        | SThrow e
        | SExportDefault e ->
            expr bound acc e
        | SBlock body
        | SLabel(_, body) ->
            stmtList bound acc body
        | SVarDecl decls ->
            decls |> List.fold (fun s d -> d.Value |> Option.map (expr bound s) |> Option.defaultValue s) acc
        | SFunctionDecl(_, fn) ->
            let nestedFree = jsIrCollectFreeVarsOfFunc fn
            Set.union acc (Set.intersect interesting (Set.difference nestedFree bound))
        | SReturn value ->
            value |> Option.map (expr bound acc) |> Option.defaultValue acc
        | SIf(cond, thn, els) ->
            let acc = expr bound acc cond
            let acc = stmtList bound acc thn
            els |> Option.map (stmtList bound acc) |> Option.defaultValue acc
        | SBreak _
        | SContinue _
        | SExportNamed _ -> acc
        | STry(body, catchClause, finallyBody) ->
            let acc = stmtList bound acc body
            let acc =
                match catchClause with
                | Some c ->
                    let catchBound =
                        match c.Binding with
                        | Some name -> Set.add name bound
                        | None -> bound
                    stmtList catchBound acc c.Body
                | None -> acc
            finallyBody |> Option.map (stmtList bound acc) |> Option.defaultValue acc
        | SSwitch(test, cases) ->
            let acc = expr bound acc test
            cases
            |> List.fold (fun s c ->
                let s = c.Test |> Option.map (expr bound s) |> Option.defaultValue s
                stmtList bound s c.Body) acc
        | SLoop(_, init, cond, step, body) ->
            let acc = init |> Option.map (stmt bound acc) |> Option.defaultValue acc
            let acc = cond |> Option.map (expr bound acc) |> Option.defaultValue acc
            let acc = step |> Option.map (expr bound acc) |> Option.defaultValue acc
            stmtList bound acc body
        | SWith(obj, body) ->
            stmtList bound (expr bound acc obj) body
    and stmtList bound acc body = body |> List.fold (stmt bound) acc
    stmtList initialBound Set.empty stmts

let private getAvailableCapturesSet (ctx: BaselineCtx) =
    let localsCount = ctx.Locals.Count
    let captureCount = ctx.CaptureIndices.Count
    match !(ctx.AvailableCapturesCache) with
    | Some(cachedLocals, cachedCaptures, cached)
        when cachedLocals = localsCount && cachedCaptures = captureCount ->
        cached
    | _ ->
        let computed =
            match ctx.VisibleCaptureCandidates with
            | Some names when captureCount = 0 ->
                names
            | _ ->
                let s = HashSet<string>()
                for kv in ctx.Locals do
                    s.Add(kv.Key) |> ignore
                for kv in ctx.CaptureIndices do
                    s.Add(kv.Key) |> ignore
                s |> Set.ofSeq
        ctx.AvailableCapturesCache := Some(localsCount, captureCount, computed)
        computed

let private jsIrCallThisArg = HL.Builtin("load_global_this", [])

let rec private jsIrExprToHL (mutableLocals: Set<string>) (expr: Js.Compile.JsIR.Expr) : HL.Expr =
    match expr with
    | ELiteral LUndefined -> HL.Lit HL.LUndefined
    | ELiteral LNull -> HL.Lit HL.LNull
    | ELiteral(LBool b) -> HL.Lit(HL.LBool b)
    | ELiteral(LNumber n) -> HL.Lit(HL.LFloat n)
    | ELiteral(LString s) -> HL.Lit(HL.LString s)
    | ELiteral(LBigInt s) -> HL.Builtin("js_bigint_from_string", [HL.Lit(HL.LString s)])
    | EVar name -> HL.Var(src name)
    | EThis -> HL.Var(src "this")
    | EGlobalThis -> HL.Builtin("load_global_this", [])
    | EObject props ->
        let objId = gen "obj"
        let writes =
            props
            |> List.map (fun (k, v) ->
                match k with
                | Named name -> HL.JsPropSet(HL.Var objId, name, jsIrExprToHL mutableLocals v)
                | Computed key -> HL.JsPropSetDyn(HL.Var objId, jsIrExprToHL mutableLocals key, jsIrExprToHL mutableLocals v)
                | Private pid -> HL.JsPropSetDyn(HL.Var objId, HL.Lit(HL.LFloat(float pid)), jsIrExprToHL mutableLocals v))
        HL.Let([objId], HL.Builtin("obj_create", [HL.Lit HL.LNull]), HL.seqList (writes @ [HL.Var objId]))
    | EArray items ->
        HL.JsNewArray(items |> List.map (jsIrExprToHL mutableLocals))
    | EFunction fn ->
        jsIrFuncToHL mutableLocals fn
    | ERead(baseExpr, Named name, _) ->
        HL.JsPropGet(jsIrExprToHL mutableLocals baseExpr, name)
    | ERead(baseExpr, Computed key, _) ->
        HL.JsPropGetDyn(jsIrExprToHL mutableLocals baseExpr, jsIrExprToHL mutableLocals key)
    | ERead(baseExpr, Private pid, _) ->
        HL.JsPropGetDyn(jsIrExprToHL mutableLocals baseExpr, HL.Lit(HL.LFloat(float pid)))
    | EWrite(baseExpr, Named name, value, _) ->
        HL.JsPropSet(jsIrExprToHL mutableLocals baseExpr, name, jsIrExprToHL mutableLocals value)
    | EWrite(baseExpr, Computed key, value, _) ->
        HL.JsPropSetDyn(jsIrExprToHL mutableLocals baseExpr, jsIrExprToHL mutableLocals key, jsIrExprToHL mutableLocals value)
    | EWrite(baseExpr, Private pid, value, _) ->
        HL.JsPropSetDyn(jsIrExprToHL mutableLocals baseExpr, HL.Lit(HL.LFloat(float pid)), jsIrExprToHL mutableLocals value)
    | EDelete(baseExpr, Named name) ->
        HL.Builtin("obj_delete_by_name", [jsIrExprToHL mutableLocals baseExpr; HL.Lit(HL.LString name)])
    | EDelete(baseExpr, Computed key) ->
        HL.Builtin("obj_delete_by_key", [jsIrExprToHL mutableLocals baseExpr; jsIrExprToHL mutableLocals key])
    | EDelete(baseExpr, Private pid) ->
        HL.Builtin("obj_delete_by_key", [jsIrExprToHL mutableLocals baseExpr; HL.Lit(HL.LFloat(float pid))])
    | EBuiltinCall(name, args) ->
        HL.Builtin(name, args |> List.map (jsIrExprToHL mutableLocals))
    | ECall(target, thisArg, args, kind, _) ->
        let argExprs = args |> List.map (jsIrExprToHL mutableLocals)
        match kind, thisArg with
        | CallKind.Construct, _ ->
            let ctorTmp = gen "ctor"
            let newObjTmp = gen "newobj"
            let protoTmp = gen "proto"
            let ctorResultTmp = gen "ctorResult"
            HL.Let(
                [ctorTmp],
                jsIrExprToHL mutableLocals target,
                HL.Let(
                    [protoTmp],
                    HL.JsPropGet(HL.Var ctorTmp, "prototype"),
                    HL.Let(
                        [newObjTmp],
                        HL.Builtin("obj_create", [HL.Var protoTmp]),
                        HL.Let(
                            [ctorResultTmp],
                            HL.Call(HL.Var ctorTmp, HL.Var newObjTmp :: argExprs),
                            HL.If(
                                HL.Op(ICmp(W64, Eq), [HL.Builtin("is_ctor_result", [HL.Var ctorResultTmp]); HL.Const 5L]),
                                HL.Var ctorResultTmp,
                                HL.Var newObjTmp)))))
        | CallKind.Method, Some thisExpr ->
            match target with
            | ERead(baseExpr, Named name, _) when baseExpr = thisExpr ->
                let objTmp = gen "methodObj"
                HL.Let(
                    [objTmp],
                    jsIrExprToHL mutableLocals thisExpr,
                    HL.Call(HL.JsPropGet(HL.Var objTmp, name), HL.Var objTmp :: argExprs))
            | ERead(baseExpr, Computed key, _) when baseExpr = thisExpr ->
                let objTmp = gen "methodObj"
                HL.Let(
                    [objTmp],
                    jsIrExprToHL mutableLocals thisExpr,
                    HL.Call(HL.JsPropGetDyn(HL.Var objTmp, jsIrExprToHL mutableLocals key), HL.Var objTmp :: argExprs))
            | ERead(baseExpr, Private pid, _) when baseExpr = thisExpr ->
                let objTmp = gen "methodObj"
                HL.Let(
                    [objTmp],
                    jsIrExprToHL mutableLocals thisExpr,
                    HL.Call(HL.JsPropGetDyn(HL.Var objTmp, HL.Lit(HL.LFloat(float pid))), HL.Var objTmp :: argExprs))
            | _ ->
                HL.Call(jsIrExprToHL mutableLocals target, jsIrExprToHL mutableLocals thisExpr :: argExprs)
        | _, Some thisExpr ->
            HL.Call(jsIrExprToHL mutableLocals target, jsIrExprToHL mutableLocals thisExpr :: argExprs)
        | _ ->
            HL.Call(jsIrExprToHL mutableLocals target, jsIrCallThisArg :: argExprs)
    | EAwait inner ->
        HL.Await(jsIrExprToHL mutableLocals inner, src "__asyncPromise")
    | EYield inner ->
        HL.Yield(inner |> Option.map (jsIrExprToHL mutableLocals) |> Option.defaultValue (HL.Lit HL.LUndefined), src "__generatorState")
    | EUnary(op, inner) ->
        let e = jsIrExprToHL mutableLocals inner
        let one = HL.Const((1L <<< 3) ||| 1L)
        let emitPrePostIncDec (isPre: bool) (isInc: bool) =
            let jsOp = if isInc then JsAdd else JsSub
            let oldVal = gen "old"
            let numVal = gen "num"
            let newVal = gen "new"
            let computeNew =
                [ HL.Set(numVal, HL.Builtin("to_number", [HL.Var oldVal]))
                  HL.Set(newVal, HL.JsOp(jsOp, [HL.Var numVal; one])) ]
            match inner with
            | EVar name ->
                HL.Let(
                    [oldVal],
                    HL.Var(src name),
                    HL.seqList (
                        computeNew @
                        [ HL.Set(src name, HL.Var newVal)
                          if isPre then HL.Var newVal else HL.Var oldVal ]))
            | ERead(baseExpr, Named name, _) ->
                let objTmp = gen "obj"
                HL.Let(
                    [objTmp],
                    jsIrExprToHL mutableLocals baseExpr,
                    HL.Let(
                        [oldVal],
                        HL.JsPropGet(HL.Var objTmp, name),
                        HL.seqList (
                            computeNew @
                            [ HL.JsPropSet(HL.Var objTmp, name, HL.Var newVal)
                              if isPre then HL.Var newVal else HL.Var oldVal ])))
            | ERead(baseExpr, Computed keyExpr, _) ->
                let objTmp = gen "obj"
                let keyTmp = gen "key"
                HL.Let(
                    [objTmp],
                    jsIrExprToHL mutableLocals baseExpr,
                    HL.Let(
                        [keyTmp],
                        jsIrExprToHL mutableLocals keyExpr,
                        HL.Let(
                            [oldVal],
                            HL.JsPropGetDyn(HL.Var objTmp, HL.Var keyTmp),
                            HL.seqList (
                                computeNew @
                                [ HL.JsPropSetDyn(HL.Var objTmp, HL.Var keyTmp, HL.Var newVal)
                                  if isPre then HL.Var newVal else HL.Var oldVal ]))))
            | ERead(baseExpr, Private pid, _) ->
                let objTmp = gen "obj"
                let keyExpr = HL.Lit(HL.LFloat(float pid))
                HL.Let(
                    [objTmp],
                    jsIrExprToHL mutableLocals baseExpr,
                    HL.Let(
                        [oldVal],
                        HL.JsPropGetDyn(HL.Var objTmp, keyExpr),
                        HL.seqList (
                            computeNew @
                            [ HL.JsPropSetDyn(HL.Var objTmp, keyExpr, HL.Var newVal)
                              if isPre then HL.Var newVal else HL.Var oldVal ])))
            | _ ->
                HL.Let(
                    [oldVal],
                    e,
                    HL.seqList (computeNew @ [if isPre then HL.Var newVal else HL.Var oldVal]))
        match op with
        | Js.Lang.Ast.UnaryOp.TypeOf -> HL.JsOp(JsTypeOf, [e])
        | Js.Lang.Ast.UnaryOp.Not -> HL.JsOp(JsNot, [e])
        | Js.Lang.Ast.UnaryOp.Neg -> HL.JsOp(JsNeg, [e])
        | Js.Lang.Ast.UnaryOp.Pos -> HL.Builtin("to_number", [e])
        | Js.Lang.Ast.UnaryOp.BitNot -> HL.Builtin("js_bitnot", [e])
        | Js.Lang.Ast.UnaryOp.Void -> HL.seqList [e; HL.Lit HL.LUndefined]
        | Js.Lang.Ast.UnaryOp.Delete ->
            match inner with
            | ERead(baseExpr, key, _) -> jsIrExprToHL mutableLocals (EDelete(baseExpr, key))
            | _ -> HL.Lit(HL.LBool true)
        | Js.Lang.Ast.UnaryOp.PreInc -> emitPrePostIncDec true true
        | Js.Lang.Ast.UnaryOp.PreDec -> emitPrePostIncDec true false
        | Js.Lang.Ast.UnaryOp.PostInc -> emitPrePostIncDec false true
        | Js.Lang.Ast.UnaryOp.PostDec -> emitPrePostIncDec false false
        | _ -> unsupportedJsIr "unsupported JsIR unary op in baseline direct path: %A" op
    | EBinary(op, a, b) ->
        let l = jsIrExprToHL mutableLocals a
        let r = jsIrExprToHL mutableLocals b
        match op with
        | Js.Lang.Ast.BinOp.Add -> HL.JsOp(JsAdd, [l; r])
        | Js.Lang.Ast.BinOp.Sub -> HL.JsOp(JsSub, [l; r])
        | Js.Lang.Ast.BinOp.Mul -> HL.JsOp(JsMul, [l; r])
        | Js.Lang.Ast.BinOp.Div -> HL.JsOp(JsDiv, [l; r])
        | Js.Lang.Ast.BinOp.Mod -> HL.JsOp(JsMod, [l; r])
        | Js.Lang.Ast.BinOp.Exp -> HL.Builtin("math_pow", [l; r])
        | Js.Lang.Ast.BinOp.Eq -> HL.JsOp(JsEq, [l; r])
        | Js.Lang.Ast.BinOp.Ne -> HL.JsOp(JsNe, [l; r])
        | Js.Lang.Ast.BinOp.StrictEq -> HL.JsOp(JsStrictEq, [l; r])
        | Js.Lang.Ast.BinOp.StrictNe -> HL.JsOp(JsStrictNe, [l; r])
        | Js.Lang.Ast.BinOp.Lt -> HL.JsOp(JsLt, [l; r])
        | Js.Lang.Ast.BinOp.Le -> HL.JsOp(JsLe, [l; r])
        | Js.Lang.Ast.BinOp.Gt -> HL.JsOp(JsGt, [l; r])
        | Js.Lang.Ast.BinOp.Ge -> HL.JsOp(JsGe, [l; r])
        | Js.Lang.Ast.BinOp.And -> HL.JsOp(JsAnd, [l; r])
        | Js.Lang.Ast.BinOp.Or -> HL.JsOp(JsOr, [l; r])
        | Js.Lang.Ast.BinOp.NullCoalesce -> HL.JsOp(JsNullCoalesce, [l; r])
        | Js.Lang.Ast.BinOp.BitAnd -> HL.Builtin("js_bitand", [l; r])
        | Js.Lang.Ast.BinOp.BitOr -> HL.Builtin("js_bitor", [l; r])
        | Js.Lang.Ast.BinOp.BitXor -> HL.Builtin("js_bitxor", [l; r])
        | Js.Lang.Ast.BinOp.Shl -> HL.Builtin("js_shl", [l; r])
        | Js.Lang.Ast.BinOp.Shr -> HL.Builtin("js_shr", [l; r])
        | Js.Lang.Ast.BinOp.UShr -> HL.Builtin("js_ushr", [l; r])
        | Js.Lang.Ast.BinOp.In -> HL.Builtin("js_in", [l; r])
        | Js.Lang.Ast.BinOp.InstanceOf -> HL.Builtin("js_instanceof", [l; r])
        | _ -> unsupportedJsIr "unsupported JsIR binary op in baseline direct path: %A" op
    | EConditional(c, t, e) ->
        HL.If(jsIrExprToHL mutableLocals c, jsIrExprToHL mutableLocals t, jsIrExprToHL mutableLocals e)
    | EAssign(EVar name, rhs) when Set.contains name mutableLocals ->
        HL.Set(src name, jsIrExprToHL mutableLocals rhs)
    | EAssign(EVar name, rhs) ->
        HL.Set(src name, jsIrExprToHL mutableLocals rhs)
    | EAssign(lhs, rhs) ->
        match lhs with
        | ERead(baseExpr, key, _) -> jsIrExprToHL mutableLocals (EWrite(baseExpr, key, rhs, true))
        | _ -> unsupportedJsIr "unsupported JsIR assignment target in baseline direct path: %A" lhs
    | ESequence items ->
        items |> List.map (jsIrExprToHL mutableLocals) |> HL.seqList
    | ETypeOf inner ->
        HL.JsOp(JsTypeOf, [jsIrExprToHL mutableLocals inner])
    | EInstanceOf(a, b) ->
        HL.Builtin("js_instanceof", [jsIrExprToHL mutableLocals a; jsIrExprToHL mutableLocals b])
    | EIn(a, b) ->
        HL.Builtin("js_in", [jsIrExprToHL mutableLocals a; jsIrExprToHL mutableLocals b])

and private jsIrFuncToHL (mutableLocals: Set<string>) (fn: Js.Compile.JsIR.FuncDef) : HL.Expr =
    let bodyMutable = jsIrCollectMutableLocals fn.Body
    let bodyExpr = jsIrStmtListToHLWithLabels bodyMutable Map.empty fn.Body
    let paramIds = fn.Parameters |> List.map src
    let restId = fn.RestParameter |> Option.map src
    match fn.Name with
    | Some name ->
        HL.LetRec([src name, paramIds, restId, bodyExpr], HL.Var(src name))
    | None ->
        HL.Lambda(paramIds, restId, bodyExpr)

and private jsIrShiftLabelDepths (labels: Map<string, int option * int>) =
    labels
    |> Map.map (fun _ (continueDepth, breakDepth) ->
        (continueDepth |> Option.map ((+) 1), breakDepth + 1))

and private jsIrSwitchToHL
    (mutableLocals: Set<string>)
    (labels: Map<string, int option * int>)
    (labelOpt: string option)
    (expr: Js.Compile.JsIR.Expr)
    (cases: Js.Compile.JsIR.SwitchCase list)
    : HL.Expr =
    let enteredLabels =
        jsIrShiftLabelDepths labels
        |> (fun m ->
            match labelOpt with
            | Some label -> Map.add label (None, 0) m
            | None -> m)
    let switchTmp = gen "switch"
    let matchIdx = gen "midx"
    let defaultIdx = cases |> List.tryFindIndex (fun c -> c.Test.IsNone)
    let numCases = List.length cases
    let idxChecks =
        cases
        |> List.mapi (fun i case ->
            match case.Test with
            | Some test ->
                [ HL.If(
                    HL.Op(ICmp(W64, Eq), [HL.Var matchIdx; HL.Const(int64 numCases <<< 1 ||| 1L)]),
                    HL.If(
                        HL.JsOp(JsStrictEq, [HL.Var switchTmp; jsIrExprToHL mutableLocals test]),
                        HL.Set(matchIdx, HL.Const(int64 i <<< 1 ||| 1L)),
                        HL.seqList []),
                    HL.seqList []) ]
            | None -> [])
        |> List.collect id
    let defaultFallback =
        match defaultIdx with
        | Some di ->
            [ HL.If(
                HL.Op(ICmp(W64, Eq), [HL.Var matchIdx; HL.Const(int64 numCases <<< 1 ||| 1L)]),
                HL.Set(matchIdx, HL.Const(int64 di <<< 1 ||| 1L)),
                HL.seqList []) ]
        | None -> []
    let bodyExec =
        cases
        |> List.mapi (fun i case ->
            let caseBody = jsIrStmtListToHLWithLabels mutableLocals enteredLabels case.Body
            let iVal = int64 i <<< 1 ||| 1L
            [ HL.If(HL.Op(ICmp(W64, Le), [HL.Var matchIdx; HL.Const(iVal)]), caseBody, HL.seqList []) ])
        |> List.collect id
    let initIdx = int64 numCases <<< 1 ||| 1L
    HL.Let(
        [switchTmp],
        jsIrExprToHL mutableLocals expr,
        HL.Let(
            [matchIdx],
            HL.Const initIdx,
            HL.Block(HL.seqList (idxChecks @ defaultFallback @ bodyExec))))

and private jsIrLoopToHL
    (mutableLocals: Set<string>)
    (labels: Map<string, int option * int>)
    (labelOpt: string option)
    (kind: Js.Compile.JsIR.IterationKind)
    (init: Js.Compile.JsIR.Stmt option)
    (cond: Js.Compile.JsIR.Expr option)
    (step: Js.Compile.JsIR.Expr option)
    (body: Js.Compile.JsIR.Stmt list)
    : HL.Expr =
    let one = HL.Const((1L <<< 3) ||| 1L)
    let enteredLabels =
        jsIrShiftLabelDepths labels
        |> (fun m ->
            match labelOpt with
            | Some label -> Map.add label (Some 0, 0) m
            | None -> m)
    let bodyExpr = jsIrStmtListToHLWithLabels mutableLocals enteredLabels body
    let condExpr = cond |> Option.map (jsIrExprToHL mutableLocals) |> Option.defaultValue (HL.Lit(HL.LBool true))
    let initExpr = init |> Option.map (jsIrStmtToHLWithLabels mutableLocals labels) |> Option.defaultValue (HL.Lit HL.LUndefined)
    let stepExpr = step |> Option.map (jsIrExprToHL mutableLocals) |> Option.defaultValue (HL.Lit HL.LUndefined)
    match kind with
    | IterationKind.While ->
        HL.seqList [
            initExpr
            HL.Loop(
                HL.If(
                    condExpr,
                    HL.seqList [bodyExpr; stepExpr; HL.Continue 0],
                    HL.Break(0, [])))
        ]
    | IterationKind.DoWhile ->
        HL.seqList [
            initExpr
            HL.Loop(
                HL.seqList [
                    bodyExpr
                    HL.If(condExpr, HL.seqList [stepExpr; HL.Continue 0], HL.Break(0, []))
                ])
        ]
    | IterationKind.For ->
        HL.seqList [
            initExpr
            HL.Loop(
                HL.If(
                    condExpr,
                    HL.seqList [bodyExpr; stepExpr; HL.Continue 0],
                    HL.Break(0, [])))
        ]
    | IterationKind.ForIn
    | IterationKind.ForOf ->
        let loopVarNameOpt =
            match init with
            | Some (SVarDecl [{ Name = name; Value = None }]) -> Some name
            | Some (SExpr(EVar name)) -> Some name
            | _ -> None
        match loopVarNameOpt, cond with
        | Some loopVarName, Some sourceExpr ->
            let itemsTmp = gen "iterItems"
            let lenTmp = gen "iterLen"
            let idxTmp = gen "iterIdx"
            let helperName =
                match kind with
                | IterationKind.ForIn -> "__forin_keys"
                | IterationKind.ForOf -> "__forOf"
                | _ -> failwith "unreachable"
            let helperCall = HL.Call(HL.Var(src helperName), [jsIrExprToHL mutableLocals sourceExpr])
            let loopValueExpr = HL.JsPropGetDyn(HL.Var itemsTmp, HL.Var idxTmp)
            HL.Let(
                [itemsTmp],
                helperCall,
                HL.Let(
                    [lenTmp],
                    HL.JsPropGet(HL.Var itemsTmp, "length"),
                    HL.Let(
                        [idxTmp],
                        HL.Const((0L <<< 3) ||| 1L),
                        HL.Loop(
                            HL.If(
                                HL.JsOp(JsLt, [HL.Var idxTmp; HL.Var lenTmp]),
                                HL.seqList [
                                    HL.Set(src loopVarName, loopValueExpr)
                                    bodyExpr
                                    HL.Set(idxTmp, HL.JsOp(JsAdd, [HL.Var idxTmp; one]))
                                    HL.Continue 0
                                ],
                                HL.Break(0, []))))))
        | _ ->
            unsupportedJsIr "loops are not yet supported in baseline direct JsIR path: kind=%A init=%A cond=%A step=%A bodyLen=%d" kind init cond step body.Length

and private jsIrStmtToHLWithLabels
    (mutableLocals: Set<string>)
    (labels: Map<string, int option * int>)
    (stmt: Js.Compile.JsIR.Stmt)
    : HL.Expr =
    match stmt with
    | SExpr expr -> jsIrExprToHL mutableLocals expr
    | SBlock body -> jsIrStmtListToHLWithLabels mutableLocals labels body
    | SVarDecl decls ->
        decls
        |> List.rev
        |> List.fold (fun body decl ->
            HL.Let([src decl.Name], decl.Value |> Option.map (jsIrExprToHL mutableLocals) |> Option.defaultValue (HL.Lit HL.LUndefined), body)) (HL.Lit HL.LUndefined)
    | SFunctionDecl(name, fn) ->
        HL.Let([src name], jsIrFuncToHL mutableLocals fn, HL.Lit HL.LUndefined)
    | SReturn value ->
        HL.Return([value |> Option.map (jsIrExprToHL mutableLocals) |> Option.defaultValue (HL.Lit HL.LUndefined)])
    | SThrow expr ->
        HL.Throw(0, [jsIrExprToHL mutableLocals expr])
    | SIf(cond, thn, els) ->
        HL.If(
            jsIrExprToHL mutableLocals cond,
            jsIrStmtListToHLWithLabels mutableLocals labels thn,
            els
            |> Option.map (jsIrStmtListToHLWithLabels mutableLocals labels)
            |> Option.defaultValue (HL.Lit HL.LUndefined))
    | SBreak None ->
        HL.Break(0, [])
    | SBreak(Some label) ->
        match Map.tryFind label labels with
        | Some (_, breakDepth) -> HL.Break(breakDepth, [])
        | None -> unsupportedJsIr "unknown labeled break in baseline direct JsIR path: %s" label
    | SContinue None ->
        HL.Continue 0
    | SContinue(Some label) ->
        match Map.tryFind label labels with
        | Some (Some continueDepth, _) -> HL.Continue continueDepth
        | Some (None, _) -> unsupportedJsIr "continue to non-loop label in baseline direct JsIR path: %s" label
        | None -> unsupportedJsIr "unknown labeled continue in baseline direct JsIR path: %s" label
    | SLabel(label, [SLoop(kind, init, cond, step, body)]) ->
        jsIrLoopToHL mutableLocals labels (Some label) kind init cond step body
    | SLabel(label, [SSwitch(expr, cases)]) ->
        jsIrSwitchToHL mutableLocals labels (Some label) expr cases
    | SLabel(label, body) ->
        let enteredLabels = jsIrShiftLabelDepths labels |> Map.add label (None, 0)
        HL.Block(jsIrStmtListToHLWithLabels mutableLocals enteredLabels body)
    | STry(body, catchClause, finallyBody) ->
        let catches =
            catchClause
            |> Option.map (fun c ->
                let ids = c.Binding |> Option.map (fun b -> [src b]) |> Option.defaultValue []
                [0, ids, jsIrStmtListToHLWithLabels mutableLocals labels c.Body])
            |> Option.defaultValue []
        HL.Try(
            jsIrStmtListToHLWithLabels mutableLocals labels body,
            catches,
            finallyBody |> Option.map (jsIrStmtListToHLWithLabels mutableLocals labels))
    | SSwitch(expr, cases) ->
        jsIrSwitchToHL mutableLocals labels None expr cases
    | SLoop(kind, init, cond, step, body) ->
        jsIrLoopToHL mutableLocals labels None kind init cond step body
    | SWith _ ->
        unsupportedJsIr "with is not yet supported in baseline direct JsIR path"
    | SExportDefault expr ->
        jsIrExprToHL mutableLocals expr
    | SExportNamed _ ->
        HL.Lit HL.LUndefined

and private jsIrStmtToHL (mutableLocals: Set<string>) (stmt: Js.Compile.JsIR.Stmt) : HL.Expr =
    jsIrStmtToHLWithLabels mutableLocals Map.empty stmt

and private jsIrStmtListToHLWithLabels
    (mutableLocals: Set<string>)
    (labels: Map<string, int option * int>)
    (stmts: Js.Compile.JsIR.Stmt list)
    : HL.Expr =
    stmts
    |> List.rev
    |> List.fold (fun acc stmt -> HL.Seq(jsIrStmtToHLWithLabels mutableLocals labels stmt, acc)) (HL.Lit HL.LUndefined)

and private jsIrStmtListToHL (mutableLocals: Set<string>) (stmts: Js.Compile.JsIR.Stmt list) : HL.Expr =
    jsIrStmtListToHLWithLabels mutableLocals Map.empty stmts

do jsIrBodyToHlForTierUp <- Some (fun (stmts, mutableLocalsOpt) ->
    let mutableLocals = mutableLocalsOpt |> Option.defaultWith (fun () -> jsIrCollectMutableLocals stmts)
    jsIrStmtListToHLWithLabels mutableLocals Map.empty stmts)

// ============================================================================
// Native debug print emit helper
// ============================================================================

/// Emit a debug print call: moves RAX to RDI, tag to RSI (SysV), calls debugPrint
/// Tags: 1=globalThis, 2=obj_create, 3=obj_set_prop, 4=ICGet, 0=generic
let private emitDebugPrint (ctx: BaselineCtx) (block: int) (label: string) =
    if blTrace then
        let addr = getDebugPrintAddr()
        let tag = if label.Contains("global_this") then 1L
                  elif label.Contains("obj_create") then 2L
                  elif label.Contains("obj_set_prop") then 3L
                  elif label.Contains("ICGet") then 4L
                  else 0L
        // SysV: first int arg in RDI, second in RSI. Debug func returns the value.
        emitStoreCtx ctx block allocPtrOffset Reg.R12
        emit ctx block [| 0x48uy; 0x89uy; 0xC6uy |]  // mov rsi, rax (value = second arg)
        emitMovImm64 ctx block Reg.RDI (uint64 tag)    // tag = first arg
        emitMovImm64 ctx block Reg.RAX (uint64 addr)
        emit ctx block (X64.callReg Reg.RAX)
        // RAX has the return value (same as input)
        emitLoadCtx ctx block Reg.R12 allocPtrOffset

let private emitDebugPrintTag (ctx: BaselineCtx) (block: int) (tag: int64) =
    let addr = getDebugPrintAddr()
    emitStoreCtx ctx block allocPtrOffset Reg.R12
    emit ctx block [| 0x48uy; 0x89uy; 0xC6uy |]  // mov rsi, rax (value = second arg)
    emitMovImm64 ctx block Reg.RDI (uint64 tag)   // tag = first arg
    emitMovImm64 ctx block Reg.RAX (uint64 addr)
    emit ctx block (X64.callReg Reg.RAX)
    emitLoadCtx ctx block Reg.R12 allocPtrOffset

// ============================================================================
// Closure capture analysis — collect variables that closures in an expression
// would need to capture, so they can be boxed before a loop starts.
// ============================================================================

/// Scan an HL expression tree and collect all variable names that would be
/// captured by any LetRec or Lambda binding within it. This needs to be
/// iterative because large library bundles build very deep Seq/Let chains.
let private collectCurrentScopeBindings (initialBound: Set<string>) (expr: HL.Expr) : Set<string> =
    let work = Stack<HL.Expr>()
    let mutable bound = initialBound
    work.Push expr
    while work.Count > 0 do
        match work.Pop() with
        | HL.Lit _ | HL.Var _ | HL.Break _ | HL.Continue _ | HL.Rethrow _ -> ()
        | HL.Let(names, value, body) ->
            for name in names do
                bound <- Set.add (identName name) bound
            work.Push body
            work.Push value
        | HL.Seq(value, body) ->
            work.Push body
            work.Push value
        | HL.Set(_, value)
        | HL.Block value
        | HL.Loop value
        | HL.Load(_, value)
        | HL.Await(value, _)
        | HL.Yield(value, _) ->
            work.Push value
        | HL.LetRec(bindings, body) ->
            for (name, _, _, _) in bindings do
                bound <- Set.add (identName name) bound
            work.Push body
        | HL.Lambda(_, _, _) -> ()
        | HL.If(cond, thenE, elseE) ->
            work.Push elseE
            work.Push thenE
            work.Push cond
        | HL.Return values
        | HL.Op(_, values)
        | HL.JsOp(_, values)
        | HL.JsNewArray values
        | HL.Throw(_, values) ->
            for value in values do work.Push value
        | HL.Store(_, ptr, value)
        | HL.JsPropGetDyn(ptr, value)
        | HL.JsArrayGet(ptr, value) ->
            work.Push value
            work.Push ptr
        | HL.JsPropSet(obj, _, value) ->
            work.Push value
            work.Push obj
        | HL.JsPropGet(obj, _) ->
            work.Push obj
        | HL.JsPropSetDyn(obj, key, value)
        | HL.JsArraySet(obj, key, value) ->
            work.Push value
            work.Push key
            work.Push obj
        | HL.JsNewObject props ->
            for (_, value) in props do work.Push value
        | HL.Call(func, args)
        | HL.Builtin(_, func :: args)
        | HL.Intrinsic(_, func :: args) ->
            for arg in args do work.Push arg
            work.Push func
        | HL.Builtin(_, [])
        | HL.Intrinsic(_, []) -> ()
        | HL.Try(body, catches, catchAll) ->
            match catchAll with
            | Some e -> work.Push e
            | None -> ()
            for (_, bindings, catchBody) in catches do
                for binding in bindings do
                    bound <- Set.add (identName binding) bound
                work.Push catchBody
            work.Push body
        | HL.ICGet(obj, _, _) ->
            work.Push obj
    bound

let private collectDirectCapturesWithInterest (interesting: Set<string>) (initialBound: Set<string>) (expr: HL.Expr) : Set<string> =
    let work = Stack<HL.Expr * Set<string>>()
    let mutable caps = Set.empty
    work.Push(expr, initialBound)
    while work.Count > 0 do
        let cur, bound = work.Pop()
        match cur with
        | HL.Lit _ | HL.Break _ | HL.Continue _ | HL.Rethrow _ -> ()
        | HL.Var v ->
            let name = identName v
            if interesting.Contains(name) && not (bound.Contains(name)) then
                caps <- caps.Add(name)
        | HL.Let(names, value, body) ->
            let nameSet = names |> Set.ofList |> Set.map identName
            work.Push(body, Set.union bound nameSet)
            work.Push(value, bound)
        | HL.Set(name, value) ->
            let name' = identName name
            if interesting.Contains(name') && not (bound.Contains(name')) then
                caps <- caps.Add(name')
            work.Push(value, bound)
        | HL.Seq(value, body) ->
            work.Push(body, bound)
            work.Push(value, bound)
        | HL.Block value
        | HL.Loop value
        | HL.Load(_, value)
        | HL.Await(value, _)
        | HL.Yield(value, _) ->
            work.Push(value, bound)
        | HL.LetRec(bindings, body) ->
            let funcNames = bindings |> Seq.map (fun (name, _, _, _) -> identName name) |> Set.ofSeq
            let boundWithFuncs = Set.union bound funcNames
            work.Push(body, boundWithFuncs)
            for (_name, parms, rest, funcBody) in bindings do
                let paramSet = parms |> Set.ofList |> Set.map identName
                let restSet =
                    match rest with
                    | Some r -> Set.singleton (identName r)
                    | None -> Set.empty
                work.Push(funcBody, Set.unionMany [boundWithFuncs; paramSet; restSet])
        | HL.Lambda(parms, rest, lambdaBody) ->
            let paramSet = parms |> Set.ofList |> Set.map identName
            let restSet =
                match rest with
                | Some r -> Set.singleton (identName r)
                | None -> Set.empty
            work.Push(lambdaBody, Set.unionMany [bound; paramSet; restSet])
        | HL.If(cond, thenE, elseE) ->
            work.Push(elseE, bound)
            work.Push(thenE, bound)
            work.Push(cond, bound)
        | HL.Return values
        | HL.Op(_, values)
        | HL.JsOp(_, values)
        | HL.JsNewArray values
        | HL.Throw(_, values) ->
            for value in values do
                work.Push(value, bound)
        | HL.Store(_, ptr, value)
        | HL.JsPropGetDyn(ptr, value)
        | HL.JsArrayGet(ptr, value) ->
            work.Push(value, bound)
            work.Push(ptr, bound)
        | HL.JsPropSet(obj, _, value) ->
            work.Push(value, bound)
            work.Push(obj, bound)
        | HL.JsPropGet(obj, _)
        | HL.ICGet(obj, _, _) ->
            work.Push(obj, bound)
        | HL.JsPropSetDyn(obj, key, value)
        | HL.JsArraySet(obj, key, value) ->
            work.Push(value, bound)
            work.Push(key, bound)
            work.Push(obj, bound)
        | HL.JsNewObject props ->
            for (_, value) in props do
                work.Push(value, bound)
        | HL.Call(func, args)
        | HL.Builtin(_, func :: args)
        | HL.Intrinsic(_, func :: args) ->
            for arg in args do
                work.Push(arg, bound)
            work.Push(func, bound)
        | HL.Builtin(_, [])
        | HL.Intrinsic(_, []) -> ()
        | HL.Try(body, catches, catchAll) ->
            match catchAll with
            | Some handler -> work.Push(handler, bound)
            | None -> ()
            for (_, bindings, catchBody) in catches do
                let bindingSet = bindings |> Set.ofList |> Set.map identName
                work.Push(catchBody, Set.union bound bindingSet)
            work.Push(body, bound)
    caps

let private collectDirectCaptures (initialBound: Set<string>) (expr: HL.Expr) : Set<string> =
    collectDirectCapturesWithInterest Set.empty initialBound expr

let private collectClosureCapturesWithInterest (interesting: Set<string>) (expr: HL.Expr) : Set<string> =
    let work = Stack<HL.Expr * bool * Set<string>>()
    let mutable caps = Set.empty
    let push isNested shadowed subExpr =
        work.Push(subExpr, isNested, shadowed)
    push false Set.empty expr
    while work.Count > 0 do
        let cur, isNested, shadowed = work.Pop()
        match cur with
        | HL.Lit _ | HL.Break _ | HL.Continue _ | HL.Rethrow _ -> ()
        | HL.Var v ->
            let name = identName v
            if isNested && interesting.Contains(name) && not (shadowed.Contains(name)) then
                caps <- caps.Add(name)
        | HL.Let(names, value, body) ->
            let nameSet = names |> Set.ofList |> Set.map identName
            push isNested (if isNested then Set.union shadowed nameSet else shadowed) body
            push isNested shadowed value
        | HL.Set(name, value) ->
            let name' = identName name
            if isNested && interesting.Contains(name') && not (shadowed.Contains(name')) then
                caps <- caps.Add(name')
            push isNested shadowed value
        | HL.Seq(value, body) ->
            push isNested shadowed body
            push isNested shadowed value
        | HL.Block value
        | HL.Loop value
        | HL.Load(_, value)
        | HL.Await(value, _)
        | HL.Yield(value, _) ->
            push isNested shadowed value
        | HL.LetRec(bindings, body) ->
            let funcNames = bindings |> Seq.map (fun (name, _, _, _) -> identName name) |> Set.ofSeq
            let bodyShadow = if isNested then Set.union shadowed funcNames else shadowed
            push isNested bodyShadow body
            for (_name, parms, rest, funcBody) in bindings do
                let paramSet = parms |> Set.ofList |> Set.map identName
                let restSet =
                    match rest with
                    | Some r -> Set.singleton (identName r)
                    | None -> Set.empty
                let fnShadow =
                    if isNested then
                        Set.unionMany [shadowed; funcNames; paramSet; restSet]
                    else
                        Set.unionMany [shadowed; paramSet; restSet]
                push true fnShadow funcBody
        | HL.Lambda(parms, rest, lambdaBody) ->
            let paramSet = parms |> Set.ofList |> Set.map identName
            let restSet =
                match rest with
                | Some r -> Set.singleton (identName r)
                | None -> Set.empty
            push true (Set.unionMany [shadowed; paramSet; restSet]) lambdaBody
        | HL.If(cond, thenE, elseE) ->
            push isNested shadowed elseE
            push isNested shadowed thenE
            push isNested shadowed cond
        | HL.Return values
        | HL.Op(_, values)
        | HL.JsOp(_, values)
        | HL.JsNewArray values
        | HL.Throw(_, values) ->
            for value in values do
                push isNested shadowed value
        | HL.Store(_, ptr, value)
        | HL.JsPropGetDyn(ptr, value)
        | HL.JsArrayGet(ptr, value) ->
            push isNested shadowed value
            push isNested shadowed ptr
        | HL.JsPropSet(obj, _, value) ->
            push isNested shadowed value
            push isNested shadowed obj
        | HL.JsPropGet(obj, _) ->
            push isNested shadowed obj
        | HL.JsPropSetDyn(obj, key, value)
        | HL.JsArraySet(obj, key, value) ->
            push isNested shadowed value
            push isNested shadowed key
            push isNested shadowed obj
        | HL.JsNewObject props ->
            for (_, value) in props do
                push isNested shadowed value
        | HL.Call(func, args)
        | HL.Builtin(_, func :: args)
        | HL.Intrinsic(_, func :: args) ->
            for arg in args do
                push isNested shadowed arg
            push isNested shadowed func
        | HL.Builtin(_, [])
        | HL.Intrinsic(_, []) -> ()
        | HL.Try(body, catches, catchAll) ->
            match catchAll with
            | Some handler -> push isNested shadowed handler
            | None -> ()
            for (_, bindings, catchBody) in catches do
                let bindingSet = bindings |> Set.ofList |> Set.map identName
                let handlerShadow = if isNested then Set.union shadowed bindingSet else shadowed
                push isNested handlerShadow catchBody
            push isNested shadowed body
        | HL.ICGet(obj, _, _) ->
            push isNested shadowed obj
    caps

let private collectClosureCapturesLegacy (expr: HL.Expr) : Set<string> =
    collectClosureCapturesWithInterest (collectCurrentScopeBindings Set.empty expr) expr

let private collectClosureCapturesFromCurrentScope (initialBound: Set<string>) (expr: HL.Expr) : Set<string> =
    let interesting = collectCurrentScopeBindings initialBound expr
    collectClosureCapturesWithInterest interesting expr

let private collectClosureCaptures (expr: HL.Expr) : Set<string> =
    let interesting = collectCurrentScopeBindings Set.empty expr
    collectClosureCapturesWithInterest interesting expr

// ============================================================================
// Variable boxing helpers — for captured variables shared between scopes
// ============================================================================

/// Allocate a box as a tiny heap object:
/// [header:4][shape/pad:4][value:8].
/// Raw 8-byte cells are not visible to normal heap semantics and can be
/// corrupted once captured closures participate in richer object graphs.
let private emitBoxVar (ctx: BaselineCtx) (block: int) (localOff: int) =
    // Save current alloc ptr as box address
    emitMovRR ctx block Reg.RCX Reg.R12
    // Header: heapTag=2 (Object), magic=0x42, slotCount=1
    let boxHeader = 0x02L ||| (0x42L <<< 8) ||| (1L <<< 16)
    emit ctx block (X64.movImm32 Reg.RAX (uint32 boxHeader))
    emit ctx block (movMemReg32 Reg.R12 Reg.RAX)
    // Shape/pad field is intentionally zero; boxes are engine-private.
    emit ctx block (X64.xorRegReg Reg.RAX Reg.RAX)
    emit ctx block (movMemDisp8Reg32 Reg.R12 4y Reg.RAX)
    // Load current value from local slot
    emitLoadSlot ctx block Reg.RAX localOff
    // Store value into box payload at [R12+8]
    emit ctx block (movMemDisp8Reg Reg.R12 8y Reg.RAX)
    // Bump alloc ptr by 16
    emit ctx block (X64.addImm32 Reg.R12 16)
    // Compute compressed box ptr: RCX - R14
    emit ctx block (X64.movRegReg Reg.RAX Reg.RCX)
    emit ctx block (x64Sub Reg.RAX Reg.R14)
    // Store box ptr back to the local slot
    emitStoreSlot ctx block localOff Reg.RAX

/// Read a value through a box pointer. Box ptr in RAX, value returned in RAX.
let private emitBoxDeref (ctx: BaselineCtx) (block: int) =
    // Deref: absolute addr = (RAX & ~7) + R14
    emit ctx block (X64.movImm64 Reg.RCX (uint64 -8L))
    emit ctx block (x64And Reg.RAX Reg.RCX)
    emit ctx block (X64.addRegReg Reg.RAX Reg.R14)
    // Load value from box payload
    emit ctx block (movRegMemDisp32 Reg.RAX Reg.RAX 8)

/// Write a value through a box pointer. Box ptr on stack (pushed), value in RAX.
/// After: box ptr consumed, RAX = the stored value.
let private emitBoxWrite (ctx: BaselineCtx) (block: int) (boxSlotOff: int) =
    // Save value
    emitPush ctx block Reg.RAX
    // Load box ptr from slot
    emitLoadSlot ctx block Reg.RCX boxSlotOff
    // Deref: absolute addr = (RCX & ~7) + R14
    emit ctx block (X64.movImm64 Reg.RDX (uint64 -8L))
    emit ctx block (x64And Reg.RCX Reg.RDX)
    emit ctx block (X64.addRegReg Reg.RCX Reg.R14)
    // Pop value and store into box payload
    emitPop ctx block Reg.RAX
    emit ctx block (movMemDisp32Reg Reg.RCX 8 Reg.RAX)

// ============================================================================
// Expression compilation — result always in RAX
// ============================================================================

let rec compileExpr (ctx: BaselineCtx) (block: int) (expr: HL.Expr) : int =
    if blTrace then
        let tag = match expr with
                  | HL.Lit _ -> "Lit" | HL.Var id -> sprintf "Var(%s)" (identName id) | HL.Set(id,_) -> sprintf "Set(%s)" (identName id)
                  | HL.Let(names,_,_) -> sprintf "Let(%s)" (if names.IsEmpty then "?" else identName names.[0])
                  | HL.Seq _ -> "Seq" | HL.Builtin(n,a) -> sprintf "Builtin(%s,%d)" n a.Length
                  | HL.ICGet _ -> "ICGet" | HL.JsPropSet _ -> "JsPropSet" | HL.JsNewObject _ -> "JsNewObject"
                  | HL.Call _ -> "Call" | HL.LetRec _ -> "LetRec" | HL.If _ -> "If" | HL.Return _ -> "Return"
                  | HL.Op _ -> "Op" | HL.JsOp _ -> "JsOp" | HL.Block _ -> "Block" | HL.Loop _ -> "Loop"
                  | _ -> sprintf "Other(%A)" (expr.GetType().Name)
        eprintfn "[bl-trace] %s" tag
    match expr with
    // ----------------------------------------------------------------
    // Literals
    // ----------------------------------------------------------------
    | HL.Lit(HL.LInt n) ->
        // LInt stores already-tagged values (smi, null, undefined, etc.)
        emitMovImm64 ctx block Reg.RAX (uint64 n)
        block

    | HL.Lit(HL.LFloat f) ->
        // Allocate heap number: [tag=0 | 8-byte float]
        // For now, use the js_box_float builtin or inline allocation
        // Inline: bump R12, write HeapTag.Number + float, return tagged ptr
        let bits = System.BitConverter.DoubleToInt64Bits(f)
        // We'll box via the heap: alloc 16 bytes (header + f64)
        // header: packed [tag:8=0 | magic:8=0x42 | pad:16=0]
        let header = 0x00004200L  // tag=0(Number), magic=0x42, payload=0
        // Result = (R12 - R14) with tag 0 (heap ptr)
        // mov rcx, R12
        emitMovRR ctx block Reg.RCX Reg.R12
        // Write header: mov [r12], header32
        emit ctx block (X64.movImm32 Reg.RAX (uint32 header))
        emit ctx block (movMemReg32 Reg.R12 Reg.RAX)  // [R12] = header (32-bit store)
        // Write float64 at R12+4 (must be 64-bit store)
        emitMovImm64 ctx block Reg.RAX (uint64 bits)
        emit ctx block (movMemDisp8Reg Reg.R12 4y Reg.RAX)
        // Bump R12 by 16 (aligned)
        emit ctx block (X64.addImm32 Reg.R12 16)
        // Result = RCX - R14 (compressed heap ptr with tag 0)
        emit ctx block (X64.movRegReg Reg.RAX Reg.RCX)
        emit ctx block (x64Sub Reg.RAX Reg.R14)
        block

    | HL.Lit(HL.LBool true) ->
        emitMovImm64 ctx block Reg.RAX tagTrue
        block

    | HL.Lit(HL.LBool false) ->
        emitMovImm64 ctx block Reg.RAX tagFalse
        block

    | HL.Lit(HL.LNull) ->
        emitMovImm64 ctx block Reg.RAX tagNull
        block

    | HL.Lit(HL.LUndefined) ->
        emitMovImm64 ctx block Reg.RAX tagUndefined
        block

    | HL.Lit(HL.LString s) ->
        // Allocate string on heap: [packed:4][UTF-16 chars...]
        // packed = [tag=1:8 | magic=0x42:8 | length:16]
        let chars = s.ToCharArray()
        let len = chars.Length
        let packed = 0x01L ||| (0x42L <<< 8) ||| (int64 len <<< 16)
        let dataBytes = len * 2  // UTF-16
        let totalSize = (4 + dataBytes + 7) &&& ~~~7  // align to 8
        // Save alloc ptr
        emitMovRR ctx block Reg.RCX Reg.R12
        // Write packed header (32-bit store)
        emit ctx block (X64.movImm32 Reg.RAX (uint32 packed))
        emit ctx block (movMemReg32 Reg.R12 Reg.RAX)
        // Write chars at the saved base pointer in RCX.
        // Using R12 as a memory base requires SIB encoding; this inline emitter
        // only writes plain ModRM encodings, so use RCX here to avoid corrupt
        // instruction bytes on string literals.
        for i in 0..len-1 do
            let c = uint16 chars.[i]
            // mov word [R12 + 4 + i*2], c
            // Use movImm32 to RAX then store 16-bit
            let off = 4 + i * 2
            emitMovImm64 ctx block Reg.RAX (uint64 c)
            // mov [rcx + off], ax (16-bit store)
            let offB = off
            if offB <= 127 then
                // 66 prefix + REX + MOV [reg+disp8], r16
                let rexB = if Reg.rexBit Reg.RCX = 1 then 0x41uy else 0x40uy
                emit ctx block [| 0x66uy; rexB; 0x89uy; modrm 0b01 (Reg.low3 Reg.RAX) (Reg.low3 Reg.RCX); byte offB |]
            else
                let rexB = if Reg.rexBit Reg.RCX = 1 then 0x41uy else 0x40uy
                emit ctx block (Array.append [| 0x66uy; rexB; 0x89uy; modrm 0b10 (Reg.low3 Reg.RAX) (Reg.low3 Reg.RCX) |] (System.BitConverter.GetBytes(int32 offB)))
        // Bump R12
        emit ctx block (X64.addImm32 Reg.R12 totalSize)
        // Result = RCX - R14
        emit ctx block (X64.movRegReg Reg.RAX Reg.RCX)
        emit ctx block (x64Sub Reg.RAX Reg.R14)
        block

    // ----------------------------------------------------------------
    // Variables
    // ----------------------------------------------------------------
    | HL.Var id ->
        let name = identName id
        // Check captures first
        match ctx.CaptureIndices.TryGetValue(name) with
        | true, captIdx ->
            // Load from closure env at [RBP+32]
            emitLoadSlot ctx block Reg.RCX 32
            // Deref heap ptr: RCX = (RCX & ~7) + R14
            emit ctx block (X64.movImm64 Reg.RDX (uint64 -8L))
            emit ctx block (x64And Reg.RCX Reg.RDX)
            emit ctx block (X64.addRegReg Reg.RCX Reg.R14)
            // Load capture (box ptr) at offset 16 + captIdx * 4 (32-bit compressed pointer)
            let captOff = 16 + captIdx * 4
            emit ctx block (mov32RegMemDisp32 Reg.RAX Reg.RCX captOff)
            // Captures are always box pointers — deref to get the value
            emitBoxDeref ctx block
            block
        | false, _ ->
            match ctx.Locals.TryGetValue(name) with
            | true, off ->
                emitLoadSlot ctx block Reg.RAX off
                // If this local is boxed, deref the box to get the value
                if ctx.BoxedVars.Contains(name) then
                    emitBoxDeref ctx block
                block
            | false, _ when ctx.ImplicitUndefinedLocals.Contains(name) ->
                emitMovImm64 ctx block Reg.RAX tagUndefined
                block
            | false, _ ->
                if name = "document" then
                    let disp = globalThisOffset - contextSize
                    let gtTmp = freshJsIrTempName()
                    let gtOff = getOrAllocLocal ctx gtTmp
                    emit ctx block (mov32RegMemDisp32 Reg.RAX Reg.R14 disp)
                    emitStoreSlot ctx block gtOff Reg.RAX
                    let b1 =
                        compileExpr ctx block (HL.Builtin("__fallback_obj_get_by_name", [HL.Var(src gtTmp); HL.Lit(HL.LString "window")]))
                    let winTmp = freshJsIrTempName()
                    let winOff = getOrAllocLocal ctx winTmp
                    emitStoreSlot ctx b1 winOff Reg.RAX
                    compileExpr ctx b1 (HL.Builtin("__fallback_obj_get_by_name", [HL.Var(src winTmp); HL.Lit(HL.LString "document")]))
                else
                    // Unknown variable — look up on globalThis via IC
                    // Load globalThis from context (32-bit compressed pointer, zero-extended)
                    let disp = globalThisOffset - contextSize
                    emit ctx block (mov32RegMemDisp32 Reg.RAX Reg.R14 disp)
                    // Use ICGet with globalThis as the object
                    let propHash = Js.Runtime.Builtins.hashPropertyName name
                    let icAddr = int64 (Js.Compile.JsToHL.allocICSlot())
                    let propNameVal = Js.Runtime.Heap.get().AllocPermanentStringValue(name).Bits
                    System.Runtime.InteropServices.Marshal.WriteInt32(nativeint icAddr + 72n, propNameVal)
                    let objSlot = allocSlot ctx
                    emitStoreSlot ctx block objSlot Reg.RAX
                    // Push args right-to-left: icDataAddr, propHash, obj
                    emitMovImm64 ctx block Reg.RAX (uint64 icAddr)
                    emitPush ctx block Reg.RAX
                    emitMovImm64 ctx block Reg.RAX (uint64 propHash)
                    emitPush ctx block Reg.RAX
                    emitLoadSlot ctx block Reg.RAX objSlot
                    emitPush ctx block Reg.RAX
                    emitStoreCtx ctx block allocPtrOffset Reg.R12
                    match Js.IR.LowCodeGen.getICSlowPath() with
                    | 0L ->
                        emitMovImm64 ctx block Reg.RAX tagUndefined
                        emit ctx block (X64.addImm32 Reg.RSP 24)
                    | addr ->
                        emitMovImm64 ctx block Reg.RAX (uint64 addr)
                        emit ctx block (X64.callReg Reg.RAX)
                        emit ctx block (X64.addImm32 Reg.RSP 24) // 3 args
                        emitSignExtendResult ctx block
                    emitLoadCtx ctx block Reg.R12 allocPtrOffset
                    block

    // ----------------------------------------------------------------
    // Set (mutation)
    // ----------------------------------------------------------------
    | HL.Set(id, value) ->
        let name = identName id
        let b1 = compileExpr ctx block value
        match ctx.CaptureIndices.TryGetValue(name) with
        | true, captIdx ->
            // Store through capture's box ptr
            emitPush ctx b1 Reg.RAX  // save value
            // Load capture (box ptr) from closure env (32-bit compressed pointer)
            emitLoadSlot ctx b1 Reg.RCX 32
            emit ctx b1 (X64.movImm64 Reg.RDX (uint64 -8L))
            emit ctx b1 (x64And Reg.RCX Reg.RDX)
            emit ctx b1 (X64.addRegReg Reg.RCX Reg.R14)
            let captOff = 16 + captIdx * 4
            emit ctx b1 (mov32RegMemDisp32 Reg.RCX Reg.RCX captOff)
            // RCX = box ptr; deref to get absolute box address
            emit ctx b1 (X64.movImm64 Reg.RDX (uint64 -8L))
            emit ctx b1 (x64And Reg.RCX Reg.RDX)
            emit ctx b1 (X64.addRegReg Reg.RCX Reg.R14)
            // Store value into box payload
            emitPop ctx b1 Reg.RAX
            emit ctx b1 (movMemDisp32Reg Reg.RCX 8 Reg.RAX)
            b1
        | false, _ ->
            ctx.ImplicitUndefinedLocals.Remove(name) |> ignore
            let off = getOrAllocLocal ctx name
            if ctx.BoxedVars.Contains(name) then
                // Write through box
                emitBoxWrite ctx b1 off
            else
                emitStoreSlot ctx b1 off Reg.RAX
            b1

    // ----------------------------------------------------------------
    // Let binding
    // ----------------------------------------------------------------
    | HL.Let(names, value, body) ->
        if names.Length = 1 then
            let name = identName names.[0]
            match value with
            | HL.Lit(HL.LInt bits)
                when bits = int64 tagUndefined &&
                     not (ctx.BoxedVars.Contains(name)) &&
                     not (ctx.NeedsBoxing.Contains(name)) ->
                ctx.ImplicitUndefinedLocals.Add(name) |> ignore
                compileExpr ctx block body
            | _ ->
                let b1 = compileExpr ctx block value
                if ctx.FtIdx = 1567 &&
                   (name = "method_863506" || name = "obj_863505" || name = "method_863532" || name = "obj_863531") then
                    eprintfn "[bl-let-map] ft=%d name=%s value=%A" ctx.FtIdx name value
                ctx.ImplicitUndefinedLocals.Remove(name) |> ignore
                let off = getOrAllocLocal ctx name
                if ctx.BoxedVars.Contains(name) then
                    emitBoxWrite ctx b1 off
                else
                    emitStoreSlot ctx b1 off Reg.RAX
                    // Eagerly box if this variable will be captured by any closure
                    if ctx.NeedsBoxing.Contains(name) && not (ctx.BoxedVars.Contains(name)) then
                        emitBoxVar ctx b1 off
                        ctx.BoxedVars.Add(name) |> ignore
                compileExpr ctx b1 body
        else
            let b1 = compileExpr ctx block value
            if not names.IsEmpty then
                let name = identName names.[0]
                ctx.ImplicitUndefinedLocals.Remove(name) |> ignore
                let off = getOrAllocLocal ctx name
                if ctx.BoxedVars.Contains(name) then
                    emitBoxWrite ctx b1 off
                else
                    emitStoreSlot ctx b1 off Reg.RAX
                    if ctx.NeedsBoxing.Contains(name) && not (ctx.BoxedVars.Contains(name)) then
                        emitBoxVar ctx b1 off
                        ctx.BoxedVars.Add(name) |> ignore
            compileExpr ctx b1 body

    // ----------------------------------------------------------------
    // Sequence (iterative)
    // ----------------------------------------------------------------
    | HL.Seq _ ->
        let stmts = collectSeqChain expr
        let mutable curBlock = block
        for i = 0 to stmts.Count - 1 do
            if not (i < stmts.Count - 1 && isDiscardableSeqHead stmts.[i]) then
                curBlock <- compileExpr ctx curBlock stmts.[i]
            match blTraceFtIdx with
            | Some traceFtIdx when traceFtIdx = ctx.FtIdx && i < stmts.Count - 1 && i < 32 ->
                emitMovImm64 ctx curBlock Reg.RAX (smiTag (int64 i))
                emitDebugPrintTag ctx curBlock (9000L + int64 i)
            | _ -> ()
        curBlock

    // ----------------------------------------------------------------
    // If/else
    // ----------------------------------------------------------------
    | HL.If(cond, thn, els) ->
        let b1 = compileExpr ctx block cond

        let trueBlock = jitNewBlock ctx.Cfg
        let falseBlock = jitNewBlock ctx.Cfg
        let joinBlock = jitNewBlock ctx.Cfg

        // Detect if condition is a machine-level comparison (returns raw 0/1)
        let isMachineCompare =
            match cond with
            | HL.Op(ICmp _, _) | HL.Op(ISub _, _) -> true
            | _ -> false

        if isMachineCompare then
            // Machine comparison: RAX = 0 (false) or non-zero (true)
            // Simple zero test: cmp rax, 0; je falseBlock
            emit ctx b1 (X64.cmpImm32 Reg.RAX 0)
            jitTerm ctx.Cfg b1 (CJcc(Cond.CZero(Reg.RAX), falseBlock, trueBlock))
        else
            // JS truthiness: check known falsy values
            // false (4), null (2), undefined (3), smi 0 (1), raw 0 are falsy
            emitMovRR ctx b1 Reg.RCX Reg.RAX

            // Check raw 0 (machine false / null heap ptr)
            let checkFalse = jitNewBlock ctx.Cfg
            emitMovImm64 ctx b1 Reg.RDX 0UL
            jitTerm ctx.Cfg b1 (CJcc(Cond.CEqual(Reg.RCX, Reg.RDX), falseBlock, checkFalse))

            // Check false (tag 4)
            emitMovImm64 ctx checkFalse Reg.RDX (uint64 tagFalse)
            let checkNull = jitNewBlock ctx.Cfg
            jitTerm ctx.Cfg checkFalse (CJcc(Cond.CEqual(Reg.RCX, Reg.RDX), falseBlock, checkNull))

            // Check null (tag 2)
            emitMovImm64 ctx checkNull Reg.RDX (uint64 tagNull)
            let checkUndef = jitNewBlock ctx.Cfg
            jitTerm ctx.Cfg checkNull (CJcc(Cond.CEqual(Reg.RCX, Reg.RDX), falseBlock, checkUndef))

            // Check undefined (tag 3)
            emitMovImm64 ctx checkUndef Reg.RDX (uint64 tagUndefined)
            let checkSmiZero = jitNewBlock ctx.Cfg
            jitTerm ctx.Cfg checkUndef (CJcc(Cond.CEqual(Reg.RCX, Reg.RDX), falseBlock, checkSmiZero))

            // Check smi 0 (value 1)
            emitMovImm64 ctx checkSmiZero Reg.RDX (smiTag 0L)
            jitTerm ctx.Cfg checkSmiZero (CJcc(Cond.CEqual(Reg.RCX, Reg.RDX), falseBlock, trueBlock))

        // True branch
        let trueEnd = compileExpr ctx trueBlock thn
        let trueResultSlot = allocSlot ctx
        emitStoreSlot ctx trueEnd trueResultSlot Reg.RAX
        jitTerm ctx.Cfg trueEnd (CJmp joinBlock)

        // False branch
        let falseEnd = compileExpr ctx falseBlock els
        emitStoreSlot ctx falseEnd trueResultSlot Reg.RAX
        jitTerm ctx.Cfg falseEnd (CJmp joinBlock)

        // Join: load result
        emitLoadSlot ctx joinBlock Reg.RAX trueResultSlot
        joinBlock

    // ----------------------------------------------------------------
    // Block (for break targets)
    // ----------------------------------------------------------------
    | HL.Block(body) ->
        let breakBlock = jitNewBlock ctx.Cfg
        ctx.BlockStack.Push(breakBlock)
        ctx.LoopStack.Push((-1, breakBlock))  // sentinel: -1 continueTarget means "block, not loop"
        let resultSlot = allocSlot ctx
        // Initialize result slot to undefined
        emitMovImm64 ctx block Reg.RAX tagUndefined
        emitStoreSlot ctx block resultSlot Reg.RAX
        let bodyEnd = compileExpr ctx block body
        emitStoreSlot ctx bodyEnd resultSlot Reg.RAX
        jitTerm ctx.Cfg bodyEnd (CJmp breakBlock)
        ctx.LoopStack.Pop() |> ignore
        ctx.BlockStack.Pop() |> ignore
        emitLoadSlot ctx breakBlock Reg.RAX resultSlot
        breakBlock

    // ----------------------------------------------------------------
    // Loop
    // ----------------------------------------------------------------
    | HL.Loop(body) ->
        // Pre-box any locals that closures inside the loop body will capture.
        // This prevents the bug where a variable is read unboxed in the loop
        // condition (compiled first) but boxed later by a LetRec/Lambda.
        let closureCaps =
            collectClosureCapturesLegacy body
        let mutable preBoxBlock = block
        for capName in closureCaps do
            match ctx.Locals.TryGetValue(capName) with
            | true, localOff ->
                if not (ctx.BoxedVars.Contains(capName)) then
                    emitBoxVar ctx preBoxBlock localOff
                    ctx.BoxedVars.Add(capName) |> ignore
            | false, _ -> ()

        let loopHead = jitNewBlock ctx.Cfg
        let breakBlock = jitNewBlock ctx.Cfg
        let resultSlot = allocSlot ctx

        // Back-edge counter block: Continue targets this instead of loopHead
        // so we decrement the counter on every back-edge (Continue or fall-through)
        let continueTarget =
            if ctx.FtIdx >= 0 && tierUpCallbackAddr <> 0n then
                let counterBlock = jitNewBlock ctx.Cfg
                let counterAddr = counterAddress ctx.FtIdx
                emitMovImm64 ctx counterBlock Reg.RCX (uint64 counterAddr)
                emit ctx counterBlock (movRegMem Reg.RAX Reg.RCX)           // rax = counter
                emit ctx counterBlock [| 0x48uy; 0xFFuy; 0xC8uy |]          // dec rax
                emit ctx counterBlock (movMemReg Reg.RCX Reg.RAX)           // store back
                let skipBlock = jitNewBlock ctx.Cfg
                let tierUpBlock = jitNewBlock ctx.Cfg
                jitTerm ctx.Cfg counterBlock (CJcc(Cond.CNotZero(Reg.RAX), skipBlock, tierUpBlock))
                // Tier-up block: call callback, then OSR tail-jump to optimized code
                emitStoreCtx ctx tierUpBlock allocPtrOffset Reg.R12
                emit ctx tierUpBlock (X64.push Reg.RBX)
                emit ctx tierUpBlock (X64.push Reg.R12)
                emit ctx tierUpBlock (X64.push Reg.R14)
                emitMovRR ctx tierUpBlock Reg.RBX Reg.RSP
                emit ctx tierUpBlock (andImm32 Reg.RSP -16)
                emit ctx tierUpBlock (X64.movImm32 Reg.RDI (uint32 ctx.FtIdx))
                emitMovImm64 ctx tierUpBlock Reg.RAX (uint64 tierUpCallbackAddr)
                emit ctx tierUpBlock (X64.callReg Reg.RAX)
                // RAX = optimized code address (0 on failure)
                emitMovRR ctx tierUpBlock Reg.RSP Reg.RBX
                emit ctx tierUpBlock (X64.pop Reg.R14)
                emit ctx tierUpBlock (X64.pop Reg.R12)
                emit ctx tierUpBlock (X64.pop Reg.RBX)
                emitLoadCtx ctx tierUpBlock Reg.R12 allocPtrOffset
                // Check if OSR address is valid
                let osrBlock = jitNewBlock ctx.Cfg
                let noOsrBlock = jitNewBlock ctx.Cfg
                jitTerm ctx.Cfg tierUpBlock (CJcc(Cond.CNotZero(Reg.RAX), osrBlock, noOsrBlock))
                // OSR: tail-jump to optimized code
                // Restore exception chain, save alloc ptr, tear down frame
                let exnSlot = ctx.InitialStackOffset
                emitLoadSlot ctx osrBlock Reg.RDX exnSlot
                emitStoreCtx ctx osrBlock exnChainOffset Reg.RDX
                emitStoreCtx ctx osrBlock allocPtrOffset Reg.R12
                // Save optimized addr, tear down baseline frame, tail-jump
                emitMovRR ctx osrBlock Reg.RCX Reg.RAX       // save addr in RCX
                emitMovRR ctx osrBlock Reg.RSP Reg.RBP       // restore RSP
                emitPop ctx osrBlock Reg.RBP                 // restore caller's RBP
                emit ctx osrBlock (jmpReg Reg.RCX)            // tail-jump to optimized
                jitTerm ctx.Cfg osrBlock CRet                // unreachable, satisfy CFG
                // No OSR: continue loop normally
                jitTerm ctx.Cfg noOsrBlock (CJmp loopHead)
                // Skip block continues the loop normally
                jitTerm ctx.Cfg skipBlock (CJmp loopHead)
                counterBlock
            else
                loopHead

        emitMovImm64 ctx preBoxBlock Reg.RAX tagUndefined
        emitStoreSlot ctx preBoxBlock resultSlot Reg.RAX
        jitTerm ctx.Cfg preBoxBlock (CJmp loopHead)
        ctx.LoopStack.Push((continueTarget, breakBlock))
        ctx.BlockStack.Push(breakBlock)  // Break from loop also targets breakBlock
        let bodyEnd = compileExpr ctx loopHead body
        // Fall-through back-edge (if body doesn't end with Continue/Break)
        jitTerm ctx.Cfg bodyEnd (CJmp continueTarget)
        ctx.BlockStack.Pop() |> ignore
        ctx.LoopStack.Pop() |> ignore
        emitLoadSlot ctx breakBlock Reg.RAX resultSlot
        breakBlock

    // ----------------------------------------------------------------
    // Break
    // ----------------------------------------------------------------
    | HL.Break(depth, values) ->
        // Break N levels: skip N entries in the block stack
        let target =
            let items = ctx.BlockStack.ToArray()  // top first
            if depth < items.Length then items.[depth]
            else failwithf "Break depth %d exceeds block stack size %d" depth items.Length
        // Evaluate value if any
        let mutable curBlock = block
        if not values.IsEmpty then
            curBlock <- compileExpr ctx curBlock values.[0]
        else
            emitMovImm64 ctx curBlock Reg.RAX tagUndefined
        jitTerm ctx.Cfg curBlock (CJmp target)
        // Return dead block for continuation
        jitNewBlock ctx.Cfg

    // ----------------------------------------------------------------
    // Continue
    // ----------------------------------------------------------------
    | HL.Continue(depth) ->
        let items = ctx.LoopStack.ToArray()
        // Find the loop at the given depth, skipping block entries if needed
        let mutable found = false
        let mutable d = depth
        if d < items.Length then
            let (continueTarget, _) = items.[d]
            if continueTarget >= 0 then
                jitTerm ctx.Cfg block (CJmp continueTarget)
                found <- true
        if not found then
            // Search for nearest loop past depth
            let mutable i = depth
            while i < items.Length && not found do
                let (ct, _) = items.[i]
                if ct >= 0 then
                    jitTerm ctx.Cfg block (CJmp ct)
                    found <- true
                i <- i + 1
            if not found then
                // Fallback: unreachable dead code
                ()
        jitNewBlock ctx.Cfg

    // ----------------------------------------------------------------
    // Return
    // ----------------------------------------------------------------
    | HL.Return(values) ->
        let mutable curBlock = block
        if not values.IsEmpty then
            curBlock <- compileExpr ctx curBlock values.[0]
        else
            emitMovImm64 ctx curBlock Reg.RAX tagUndefined

        if ctx.IsMainEntry then
            // Restore callee-saved, exception chain, return
            emitMovRR ctx curBlock Reg.RCX Reg.RAX  // save result
            // Restore exception chain
            let exnSlot = ctx.InitialStackOffset
            emitLoadSlot ctx curBlock Reg.RDX exnSlot
            emitStoreCtx ctx curBlock exnChainOffset Reg.RDX
            // Write R12 back to context
            emitStoreCtx ctx curBlock allocPtrOffset Reg.R12
            emitMovRR ctx curBlock Reg.RAX Reg.RCX
            // Restore callee-saved regs
            emitLoadSlot ctx curBlock Reg.R15 -32
            emitLoadSlot ctx curBlock Reg.R14 -24
            emitLoadSlot ctx curBlock Reg.R13 -16
            emitLoadSlot ctx curBlock Reg.R12 -8
            emitMovRR ctx curBlock Reg.RSP Reg.RBP
            emitPop ctx curBlock Reg.RBP
            jitTerm ctx.Cfg curBlock CRet
        else
            // Regular function return
            let exnSlot = ctx.InitialStackOffset
            emitLoadSlot ctx curBlock Reg.RDX exnSlot
            emitStoreCtx ctx curBlock exnChainOffset Reg.RDX
            // Save R12 (alloc ptr) to context so caller sees our allocations
            emitStoreCtx ctx curBlock allocPtrOffset Reg.R12
            emitMovRR ctx curBlock Reg.RSP Reg.RBP
            emitPop ctx curBlock Reg.RBP
            jitTerm ctx.Cfg curBlock CRet

        jitNewBlock ctx.Cfg  // dead continuation

    // ----------------------------------------------------------------
    // JS binary operations via builtins
    // ----------------------------------------------------------------
    | HL.JsOp(op, args) ->
        compileJsOp ctx block op args

    // ----------------------------------------------------------------
    // Low-level ops
    // ----------------------------------------------------------------
    | HL.Op(op, args) ->
        compileOp ctx block op args

    // ----------------------------------------------------------------
    // Property access (ICGet)
    // ----------------------------------------------------------------
    | HL.ICGet(obj, propHash, icDataAddr) ->
        compileICGet ctx block obj propHash icDataAddr

    // ----------------------------------------------------------------
    // Property set
    // ----------------------------------------------------------------
    | HL.JsPropSet(obj, prop, value) ->
        compilePropSet ctx block obj prop value

    // ----------------------------------------------------------------
    // Dynamic property access
    // ----------------------------------------------------------------
    | HL.JsPropGet(obj, prop) ->
        // Convert to ICGet
        let propHash = Js.Runtime.Builtins.hashPropertyName prop
        let icAddr = int64 (Js.Compile.JsToHL.allocICSlot())
        let propNameVal = Js.Runtime.Heap.get().AllocPermanentStringValue(prop).Bits
        System.Runtime.InteropServices.Marshal.WriteInt32(nativeint icAddr + 72n, propNameVal)
        compileICGet ctx block obj propHash icAddr

    | HL.JsPropGetDyn(obj, key) ->
        compileDynPropGet ctx block obj key

    | HL.JsPropSetDyn(obj, key, value) ->
        compileDynPropSet ctx block obj key value

    // ----------------------------------------------------------------
    // Array operations
    // ----------------------------------------------------------------
    | HL.JsArrayGet(arr, idx) ->
        compileDynPropGet ctx block arr idx

    | HL.JsArraySet(arr, idx, value) ->
        compileDynPropSet ctx block arr idx value

    | HL.JsNewArray(elems) ->
        compileNewArray ctx block elems

    | HL.JsNewObject(props) ->
        compileNewObject ctx block props

    // ----------------------------------------------------------------
    // Function calls
    // ----------------------------------------------------------------
    | HL.Call(func, args) ->
        compileCall ctx block func args

    // ----------------------------------------------------------------
    // Builtins
    // ----------------------------------------------------------------
    | HL.Builtin(name, args) ->
        compileBuiltin ctx block name args

    // ----------------------------------------------------------------
    // Intrinsics
    // ----------------------------------------------------------------
    | HL.Intrinsic(intr, args) ->
        compileIntrinsic ctx block intr args

    // ----------------------------------------------------------------
    // LetRec (function definitions)
    // ----------------------------------------------------------------
    | HL.LetRec(bindings, body) ->
        compileLetRec ctx block bindings body

    // ----------------------------------------------------------------
    // Lambda
    // ----------------------------------------------------------------
    | HL.Lambda(parms, rest, body) ->
        compileLambda ctx block parms rest body

    // ----------------------------------------------------------------
    // Load/Store (low-level memory ops)
    // ----------------------------------------------------------------
    | HL.Load(width, ptr) ->
        let b1 = compileExpr ctx block ptr
        match width with
        | W64 -> emit ctx b1 (movRegMem Reg.RAX Reg.RAX)
        | W32 ->
            // mov eax, [rax] (32-bit load, zero-extends)
            emit ctx b1 [| 0x8Buy; modrm 0b00 (Reg.low3 Reg.RAX) (Reg.low3 Reg.RAX) |]
        | W16 ->
            emit ctx b1 [| 0x66uy; 0x0Fuy; 0xB7uy; modrm 0b00 (Reg.low3 Reg.RAX) (Reg.low3 Reg.RAX) |] // movzx ax, [rax]
        | W8 ->
            emit ctx b1 [| 0x0Fuy; 0xB6uy; modrm 0b00 (Reg.low3 Reg.RAX) (Reg.low3 Reg.RAX) |] // movzx eax, byte [rax]
        b1

    | HL.Store(width, ptr, value) ->
        let b1 = compileExpr ctx block ptr
        emitPush ctx b1 Reg.RAX
        let b2 = compileExpr ctx b1 value
        emitMovRR ctx b2 Reg.RCX Reg.RAX  // value in RCX
        emitPop ctx b2 Reg.RAX            // ptr in RAX
        match width with
        | W64 -> emit ctx b2 (movMemReg Reg.RAX Reg.RCX)
        | W32 ->
            // mov [rax], ecx (32-bit store)
            emit ctx b2 [| 0x89uy; modrm 0b00 (Reg.low3 Reg.RCX) (Reg.low3 Reg.RAX) |]
        | W16 ->
            emit ctx b2 [| 0x66uy; 0x89uy; modrm 0b00 (Reg.low3 Reg.RCX) (Reg.low3 Reg.RAX) |]
        | W8 ->
            emit ctx b2 [| 0x88uy; modrm 0b00 (Reg.low3 Reg.RCX) (Reg.low3 Reg.RAX) |]
        emitMovRR ctx b2 Reg.RAX Reg.RCX  // return value
        b2

    // ----------------------------------------------------------------
    // Exception handling
    // ----------------------------------------------------------------
    | HL.Try(body, catches, catchAll) ->
        compileTryCatch ctx block body catches catchAll

    | HL.Throw(tag, payload) ->
        compileThrow ctx block tag payload

    | HL.Rethrow _ ->
        // Re-throw current exception
        emitLoadCtx ctx block Reg.RAX exnValueOffset
        compileThrowValue ctx block
        jitNewBlock ctx.Cfg

    // ----------------------------------------------------------------
    // Await / Yield (not fully supported in baseline, emit undefined)
    // ----------------------------------------------------------------
    | HL.Await _ | HL.Yield _ ->
        emitMovImm64 ctx block Reg.RAX tagUndefined
        block

// ============================================================================
// JS relational comparison (inline Smi fast path + heap number slow path)
// ============================================================================

/// Compile a relational comparison: a op b → tagTrue(5) or tagFalse(4)
/// setccByte: 0x9C=setl, 0x9E=setle, 0x9F=setg, 0x9D=setge
/// Compile strict equality (===). Inline fast path for same-bits and both-Smi cases,
/// falls back to strict_eq_slow for heap type comparisons.
and compileJsStrictEq (ctx: BaselineCtx) (block: int) (a: HL.Expr) (b: HL.Expr) : int =
    let b1 = compileExpr ctx block a
    let aSlot = allocSlot ctx
    emitStoreSlot ctx b1 aSlot Reg.RAX
    let b2 = compileExpr ctx b1 b
    let bSlot = allocSlot ctx
    emitStoreSlot ctx b2 bSlot Reg.RAX
    let checkBHeapBlock = jitNewBlock ctx.Cfg
    let checkStringABlock = jitNewBlock ctx.Cfg
    let checkStringBBlock = jitNewBlock ctx.Cfg
    let stringCallBlock = jitNewBlock ctx.Cfg
    let genericCallBlock = jitNewBlock ctx.Cfg
    let doneBlock = jitNewBlock ctx.Cfg
    emitLoadSlot ctx b2 Reg.RCX aSlot
    emitMovRR ctx b2 Reg.RDX Reg.RCX
    emit ctx b2 (andImm32 Reg.RDX 7)
    jitTerm ctx.Cfg b2 (CJcc(Cond.CZero(Reg.RDX), checkBHeapBlock, genericCallBlock))

    emitMovRR ctx checkBHeapBlock Reg.RDX Reg.RAX
    emit ctx checkBHeapBlock (andImm32 Reg.RDX 7)
    jitTerm ctx.Cfg checkBHeapBlock (CJcc(Cond.CZero(Reg.RDX), checkStringABlock, genericCallBlock))

    emitLoadSlot ctx checkStringABlock Reg.RDX aSlot
    emit ctx checkStringABlock (X64.movImm64 Reg.RCX (uint64 -8L))
    emit ctx checkStringABlock (x64And Reg.RDX Reg.RCX)
    emit ctx checkStringABlock (X64.addRegReg Reg.RDX Reg.R14)
    emit ctx checkStringABlock (movzxRegMemByte Reg.RDX Reg.RDX)
    emit ctx checkStringABlock (X64.subImm32 Reg.RDX 1)
    jitTerm ctx.Cfg checkStringABlock (CJcc(Cond.CZero(Reg.RDX), checkStringBBlock, genericCallBlock))

    emitLoadSlot ctx checkStringBBlock Reg.RDX bSlot
    emit ctx checkStringBBlock (X64.movImm64 Reg.RCX (uint64 -8L))
    emit ctx checkStringBBlock (x64And Reg.RDX Reg.RCX)
    emit ctx checkStringBBlock (X64.addRegReg Reg.RDX Reg.R14)
    emit ctx checkStringBBlock (movzxRegMemByte Reg.RDX Reg.RDX)
    emit ctx checkStringBBlock (X64.subImm32 Reg.RDX 1)
    jitTerm ctx.Cfg checkStringBBlock (CJcc(Cond.CZero(Reg.RDX), stringCallBlock, genericCallBlock))

    let emitBuiltinCall block builtinName =
        emitStoreCtx ctx block allocPtrOffset Reg.R12
        match ctx.Builtins.TryGetAddress builtinName with
        | Some addr ->
            emitStackCallAddrWithArgs ctx block addr 2 (fun () ->
                emitLoadSlot ctx block Reg.RAX bSlot
                emitPush ctx block Reg.RAX
                emitLoadSlot ctx block Reg.RAX aSlot
                emitPush ctx block Reg.RAX)
        | None ->
            emitMovImm64 ctx block Reg.RAX tagFalse
        emitSignExtendResult ctx block
        emitLoadCtx ctx block Reg.R12 allocPtrOffset
        jitTerm ctx.Cfg block (CJmp doneBlock)

    emitBuiltinCall stringCallBlock "str_eq"
    emitBuiltinCall genericCallBlock "strictEqual"
    doneBlock

and compileJsRelational (ctx: BaselineCtx) (block: int) (a: HL.Expr) (b: HL.Expr) (setccByte: byte) : int =
    let b1 = compileExpr ctx block a
    let aSlot = allocSlot ctx
    emitStoreSlot ctx b1 aSlot Reg.RAX
    let b2 = compileExpr ctx b1 b
    let bSlot = allocSlot ctx
    emitStoreSlot ctx b2 bSlot Reg.RAX

    // Check both Smi: verify each operand individually has tag == 1
    let slowBlock = jitNewBlock ctx.Cfg
    let checkBBlock = jitNewBlock ctx.Cfg
    let smiBlock = jitNewBlock ctx.Cfg
    let joinBlock = jitNewBlock ctx.Cfg

    // Check a is Smi: (a & 7) == 1
    emitLoadSlot ctx b2 Reg.RAX aSlot
    emitMovRR ctx b2 Reg.RDX Reg.RAX
    emit ctx b2 (andImm32 Reg.RDX 7)
    emit ctx b2 (X64.subImm32 Reg.RDX 1)
    jitTerm ctx.Cfg b2 (CJcc(Cond.CZero(Reg.RDX), checkBBlock, slowBlock))

    // Check b is Smi: (b & 7) == 1
    emitLoadSlot ctx checkBBlock Reg.RCX bSlot
    emitMovRR ctx checkBBlock Reg.RDX Reg.RCX
    emit ctx checkBBlock (andImm32 Reg.RDX 7)
    emit ctx checkBBlock (X64.subImm32 Reg.RDX 1)
    jitTerm ctx.Cfg checkBBlock (CJcc(Cond.CZero(Reg.RDX), smiBlock, slowBlock))

    // Smi fast path: 32-bit compare, setcc, convert to JS bool
    emitLoadSlot ctx smiBlock Reg.RAX aSlot
    emitLoadSlot ctx smiBlock Reg.RCX bSlot
    emit ctx smiBlock (X64.cmpRegReg32 Reg.RAX Reg.RCX)
    emit ctx smiBlock [| 0x0Fuy; setccByte; modrm 0b11 0 0 |]  // setcc al
    emit ctx smiBlock [| 0x48uy; 0x0Fuy; 0xB6uy; 0xC0uy |]     // movzx rax, al
    emit ctx smiBlock (X64.addImm32 Reg.RAX 4)  // 0→4(false), 1→5(true)
    jitTerm ctx.Cfg smiBlock (CJmp joinBlock)

    // Slow path: check for both-strings first, then fall back to numeric
    let numericBlock = jitNewBlock ctx.Cfg

    // Check if A is a heap string: tag == 0, heapTag == 1
    emitLoadSlot ctx slowBlock Reg.RAX aSlot
    emitMovRR ctx slowBlock Reg.RDX Reg.RAX
    emit ctx slowBlock (andImm32 Reg.RDX 7)
    let aIsHeapForStr = jitNewBlock ctx.Cfg
    jitTerm ctx.Cfg slowBlock (CJcc(Cond.CZero(Reg.RDX), aIsHeapForStr, numericBlock))

    let aIsString = jitNewBlock ctx.Cfg
    emitLoadSlot ctx aIsHeapForStr Reg.RAX aSlot
    emit ctx aIsHeapForStr (X64.addRegReg Reg.RAX Reg.R14)
    emit ctx aIsHeapForStr (movzxRegMemByte Reg.RDX Reg.RAX)
    emit ctx aIsHeapForStr (X64.subImm32 Reg.RDX 1)  // HeapTag.String = 1
    jitTerm ctx.Cfg aIsHeapForStr (CJcc(Cond.CZero(Reg.RDX), aIsString, numericBlock))

    // Check if B is a heap string
    let bIsHeapForStr = jitNewBlock ctx.Cfg
    emitLoadSlot ctx aIsString Reg.RCX bSlot
    emitMovRR ctx aIsString Reg.RDX Reg.RCX
    emit ctx aIsString (andImm32 Reg.RDX 7)
    jitTerm ctx.Cfg aIsString (CJcc(Cond.CZero(Reg.RDX), bIsHeapForStr, numericBlock))

    let bothStrings = jitNewBlock ctx.Cfg
    emitLoadSlot ctx bIsHeapForStr Reg.RCX bSlot
    emit ctx bIsHeapForStr (X64.addRegReg Reg.RCX Reg.R14)
    emit ctx bIsHeapForStr (movzxRegMemByte Reg.RDX Reg.RCX)
    emit ctx bIsHeapForStr (X64.subImm32 Reg.RDX 1)
    jitTerm ctx.Cfg bIsHeapForStr (CJcc(Cond.CZero(Reg.RDX), bothStrings, numericBlock))

    // Both strings: lexicographic comparison
    let lenASlot = allocSlot ctx
    let lenBSlot = allocSlot ctx
    let minLenSlot = allocSlot ctx
    let charPtrASlot = allocSlot ctx
    let charPtrBSlot = allocSlot ctx

    // Compute abs(a)+4 → charPtrA, abs(b)+4 → charPtrB, lengths
    emitLoadSlot ctx bothStrings Reg.RAX aSlot
    emit ctx bothStrings (X64.addRegReg Reg.RAX Reg.R14)   // abs(a)
    emit ctx bothStrings (movRegMem Reg.RDX Reg.RAX)       // header(a)
    emit ctx bothStrings (X64.shrImm Reg.RDX 16)
    emit ctx bothStrings (andImm32 Reg.RDX 0xFFFF)
    emitStoreSlot ctx bothStrings lenASlot Reg.RDX
    emit ctx bothStrings (X64.addImm32 Reg.RAX 4)          // point to chars
    emitStoreSlot ctx bothStrings charPtrASlot Reg.RAX

    emitLoadSlot ctx bothStrings Reg.RCX bSlot
    emit ctx bothStrings (X64.addRegReg Reg.RCX Reg.R14)   // abs(b)
    emit ctx bothStrings (movRegMem Reg.RDX Reg.RCX)       // header(b)
    emit ctx bothStrings (X64.shrImm Reg.RDX 16)
    emit ctx bothStrings (andImm32 Reg.RDX 0xFFFF)
    emitStoreSlot ctx bothStrings lenBSlot Reg.RDX
    emit ctx bothStrings (X64.addImm32 Reg.RCX 4)
    emitStoreSlot ctx bothStrings charPtrBSlot Reg.RCX

    // min_len = min(lenA, lenB)
    emitLoadSlot ctx bothStrings Reg.RAX lenASlot
    emitStoreSlot ctx bothStrings minLenSlot Reg.RAX        // assume min = lenA
    let strMinChk = jitNewBlock ctx.Cfg
    let strLoopTest = jitNewBlock ctx.Cfg
    emitLoadSlot ctx bothStrings Reg.RDX lenBSlot
    // CBelow(RAX, RDX) → jb if lenA < lenB → lenA is min, go to loop
    jitTerm ctx.Cfg bothStrings (CJcc(Cond.CBelow(Reg.RAX, Reg.RDX), strLoopTest, strMinChk))
    // lenA >= lenB → min = lenB
    emitLoadSlot ctx strMinChk Reg.RDX lenBSlot
    emitStoreSlot ctx strMinChk minLenSlot Reg.RDX
    jitTerm ctx.Cfg strMinChk (CJmp strLoopTest)

    // Loop test: while min_len > 0
    let strLoopBody = jitNewBlock ctx.Cfg
    let strLenCmp = jitNewBlock ctx.Cfg
    emitLoadSlot ctx strLoopTest Reg.RDX minLenSlot
    jitTerm ctx.Cfg strLoopTest (CJcc(Cond.CZero(Reg.RDX), strLenCmp, strLoopBody))

    // Loop body: load chars, compare
    let strCharDiff = jitNewBlock ctx.Cfg
    let strNext = jitNewBlock ctx.Cfg
    emitLoadSlot ctx strLoopBody Reg.RAX charPtrASlot
    emit ctx strLoopBody [| 0x0Fuy; 0xB7uy; 0x00uy |]    // movzx eax, word [rax]
    emitLoadSlot ctx strLoopBody Reg.RCX charPtrBSlot
    emit ctx strLoopBody [| 0x0Fuy; 0xB7uy; 0x09uy |]    // movzx ecx, word [rcx]
    jitTerm ctx.Cfg strLoopBody (CJcc(Cond.CEqual(Reg.RAX, Reg.RCX), strNext, strCharDiff))

    // Chars differ: compare (RAX=char_a, RCX=char_b still valid)
    let charSetcc = match setccByte with
                    | 0x9Cuy | 0x9Euy -> 0x92uy  // setl/setle → setb (unsigned less)
                    | 0x9Fuy | 0x9Duy -> 0x97uy  // setg/setge → seta (unsigned greater)
                    | _ -> setccByte
    emit ctx strCharDiff (X64.cmpRegReg Reg.RAX Reg.RCX)
    emit ctx strCharDiff [| 0x0Fuy; charSetcc; modrm 0b11 0 0 |]  // setcc al
    emit ctx strCharDiff [| 0x48uy; 0x0Fuy; 0xB6uy; 0xC0uy |]     // movzx rax, al
    emit ctx strCharDiff (X64.addImm32 Reg.RAX 4)  // 0→4(false), 1→5(true)
    jitTerm ctx.Cfg strCharDiff (CJmp joinBlock)

    // Advance pointers, decrement counter
    emitLoadSlot ctx strNext Reg.RAX charPtrASlot
    emit ctx strNext (X64.addImm32 Reg.RAX 2)
    emitStoreSlot ctx strNext charPtrASlot Reg.RAX
    emitLoadSlot ctx strNext Reg.RCX charPtrBSlot
    emit ctx strNext (X64.addImm32 Reg.RCX 2)
    emitStoreSlot ctx strNext charPtrBSlot Reg.RCX
    emitLoadSlot ctx strNext Reg.RDX minLenSlot
    emit ctx strNext (X64.subImm32 Reg.RDX 1)
    emitStoreSlot ctx strNext minLenSlot Reg.RDX
    jitTerm ctx.Cfg strNext (CJmp strLoopTest)

    // All shared chars equal: compare lengths
    let lenSetcc = match setccByte with
                   | 0x9Cuy -> 0x92uy  // setl → setb
                   | 0x9Euy -> 0x96uy  // setle → setbe
                   | 0x9Fuy -> 0x97uy  // setg → seta
                   | 0x9Duy -> 0x93uy  // setge → setae
                   | _ -> setccByte
    emitLoadSlot ctx strLenCmp Reg.RAX lenASlot
    emitLoadSlot ctx strLenCmp Reg.RCX lenBSlot
    emit ctx strLenCmp (X64.cmpRegReg Reg.RAX Reg.RCX)
    emit ctx strLenCmp [| 0x0Fuy; lenSetcc; modrm 0b11 0 0 |]  // setcc al
    emit ctx strLenCmp [| 0x48uy; 0x0Fuy; 0xB6uy; 0xC0uy |]     // movzx rax, al
    emit ctx strLenCmp (X64.addImm32 Reg.RAX 4)
    jitTerm ctx.Cfg strLenCmp (CJmp joinBlock)

    // Mixed type / numeric path: call js_relcmp which handles string-to-number conversion
    emitStoreCtx ctx numericBlock allocPtrOffset Reg.R12
    emitLoadSlot ctx numericBlock Reg.RCX bSlot
    emitPush ctx numericBlock Reg.RCX  // arg2 = b
    emitLoadSlot ctx numericBlock Reg.RAX aSlot
    emitPush ctx numericBlock Reg.RAX  // arg1 = a
    match ctx.Builtins.TryGetAddress "js_relcmp" with
    | Some relcmpAddr ->
        emitMovImm64 ctx numericBlock Reg.RAX (uint64 relcmpAddr)
        emit ctx numericBlock (X64.callReg Reg.RAX)
        emit ctx numericBlock (X64.addImm32 Reg.RSP 16)  // pop 2 args
        emitSignExtendResult ctx numericBlock
        emitLoadCtx ctx numericBlock Reg.R12 allocPtrOffset
        // Result is Num.create(fa-fb) → HeapNumber with the difference
        // Convert to float, compare against 0.0
        emitMovRR ctx numericBlock Reg.RDX Reg.RAX
        emit ctx numericBlock (andImm32 Reg.RDX 7)
        let relSmiBlock = jitNewBlock ctx.Cfg
        let relHeapBlock = jitNewBlock ctx.Cfg
        let relCmpBlock = jitNewBlock ctx.Cfg
        jitTerm ctx.Cfg numericBlock (CJcc(Cond.CNotZero(Reg.RDX), relSmiBlock, relHeapBlock))
        // Result is Smi: untag and convert to float
        emit ctx relSmiBlock [| 0x48uy; 0xC1uy; 0xF8uy; 0x03uy |]  // sar rax, 3
        emit ctx relSmiBlock [| 0xF2uy; 0x48uy; 0x0Fuy; 0x2Auy; 0xC0uy |]  // cvtsi2sd xmm0, rax
        jitTerm ctx.Cfg relSmiBlock (CJmp relCmpBlock)
        // Result is HeapNumber: load float
        emit ctx relHeapBlock (X64.addRegReg Reg.RAX Reg.R14)
        emit ctx relHeapBlock [| 0xF2uy; 0x0Fuy; 0x10uy; 0x40uy; 0x04uy |]  // movsd xmm0, [rax+4]
        jitTerm ctx.Cfg relHeapBlock (CJmp relCmpBlock)
        // Compare difference against 0.0
        emit ctx relCmpBlock (X64.xorRegReg Reg.RCX Reg.RCX)
        emit ctx relCmpBlock [| 0xF2uy; 0x48uy; 0x0Fuy; 0x2Auy; 0xC9uy |]  // cvtsi2sd xmm1, rcx (=0.0)
        emit ctx relCmpBlock [| 0x66uy; 0x0Fuy; 0x2Euy; 0xC1uy |]  // ucomisd xmm0, xmm1
        let floatSetcc = match setccByte with
                         | 0x9Cuy -> 0x92uy  // setl → setb (below)
                         | 0x9Euy -> 0x96uy  // setle → setbe (below-or-equal)
                         | 0x9Fuy -> 0x97uy  // setg → seta (above)
                         | 0x9Duy -> 0x93uy  // setge → setae (above-or-equal)
                         | _ -> setccByte
        emit ctx relCmpBlock [| 0x0Fuy; floatSetcc; modrm 0b11 0 0 |]  // setcc al
        // Handle NaN: if either operand was NaN, diff is NaN, PF=1 → result should be false
        emit ctx relCmpBlock [| 0x0Fuy; 0x9Buy; modrm 0b11 0 2 |]  // setnp dl
        emit ctx relCmpBlock [| 0x20uy; 0xD0uy |]  // and al, dl
        emit ctx relCmpBlock [| 0x48uy; 0x0Fuy; 0xB6uy; 0xC0uy |]     // movzx rax, al
        emit ctx relCmpBlock (X64.addImm32 Reg.RAX 4)  // 0→4(false), 1→5(true)
        jitTerm ctx.Cfg relCmpBlock (CJmp joinBlock)
    | None ->
        emit ctx numericBlock (X64.addImm32 Reg.RSP 16)
        emitLoadCtx ctx numericBlock Reg.R12 allocPtrOffset
        emitMovImm64 ctx numericBlock Reg.RAX tagFalse
        jitTerm ctx.Cfg numericBlock (CJmp joinBlock)

    joinBlock

// ============================================================================
// JsAdd with ToPrimitive conversion for objects
// ============================================================================

/// Emit ToPrimitive conversion for one operand stored in slot.
/// Follows the spec: try valueOf first, if it returns a primitive use it;
/// otherwise fall back to toString. Stores the converted value back to the slot.
/// Returns the continuation block.
and emitToPrimitiveForSlot (ctx: BaselineCtx) (block: int) (slot: int) (toPrimStrAddr: int64) (fnApplyAddr: int64) : int =
    let toPrimNumAddr = Js.IR.LowCodeGen.getToPrimNum()

    // Load operand and check tag
    emitLoadSlot ctx block Reg.RAX slot
    emitMovRR ctx block Reg.RDX Reg.RAX
    emit ctx block (andImm32 Reg.RDX 7)
    let isHeapBlock = jitNewBlock ctx.Cfg
    let convDone = jitNewBlock ctx.Cfg
    // tag != 0 means not heap → skip conversion
    jitTerm ctx.Cfg block (CJcc(Cond.CNotZero(Reg.RDX), convDone, isHeapBlock))

    // tag == 0: check non-null
    let callToPrimBlock = jitNewBlock ctx.Cfg
    emitLoadSlot ctx isHeapBlock Reg.RAX slot
    jitTerm ctx.Cfg isHeapBlock (CJcc(Cond.CNotZero(Reg.RAX), callToPrimBlock, convDone))

    // Try valueOf first (to_primitive_number)
    if toPrimNumAddr <> 0L then
        // Call to_primitive_number(obj) → returns valueOf closure or 0
        emitStoreCtx ctx callToPrimBlock allocPtrOffset Reg.R12
        emitStackCallAddrWithArgs ctx callToPrimBlock toPrimNumAddr 1 (fun () ->
            emitLoadSlot ctx callToPrimBlock Reg.RAX slot
            emitPush ctx callToPrimBlock Reg.RAX)
        emitLoadCtx ctx callToPrimBlock Reg.R12 allocPtrOffset
        let hasValueOfBlock = jitNewBlock ctx.Cfg
        let noValueOfBlock = jitNewBlock ctx.Cfg
        jitTerm ctx.Cfg callToPrimBlock (CJcc(Cond.CNotZero(Reg.RAX), hasValueOfBlock, noValueOfBlock))

        // Call fnApply(valueOfClosure, originalObj, undefined)
        emitStoreCtx ctx hasValueOfBlock allocPtrOffset Reg.R12
        emitStackCallAddrWithArgs ctx hasValueOfBlock fnApplyAddr 3 (fun () ->
            emitMovImm64 ctx hasValueOfBlock Reg.RDX tagUndefined
            emitPush ctx hasValueOfBlock Reg.RDX          // argsArray = undefined
            emitLoadSlot ctx hasValueOfBlock Reg.RDX slot
            emitPush ctx hasValueOfBlock Reg.RDX          // thisArg = original object
            emitPush ctx hasValueOfBlock Reg.RAX)         // fn = valueOf closure
        emitSignExtendResult ctx hasValueOfBlock
        emitLoadCtx ctx hasValueOfBlock Reg.R12 allocPtrOffset
        // Check if valueOf returned a primitive (tag != 0, or null/0)
        emitMovRR ctx hasValueOfBlock Reg.RDX Reg.RAX
        emit ctx hasValueOfBlock (andImm32 Reg.RDX 7)
        let valofIsPrimBlock = jitNewBlock ctx.Cfg
        let valofCheckObjBlock = jitNewBlock ctx.Cfg
        jitTerm ctx.Cfg hasValueOfBlock (CJcc(Cond.CNotZero(Reg.RDX), valofIsPrimBlock, valofCheckObjBlock))

        // valueOf returned tag!=0 → primitive, use it
        emitStoreSlot ctx valofIsPrimBlock slot Reg.RAX
        jitTerm ctx.Cfg valofIsPrimBlock (CJmp convDone)

        // valueOf returned tag==0 → could be heap obj (non-primitive) or null (primitive)
        jitTerm ctx.Cfg valofCheckObjBlock (CJcc(Cond.CNotZero(Reg.RAX), noValueOfBlock, valofIsPrimBlock))

        // No valueOf (or valueOf returned object): try toString
        // Call to_primitive_string(obj) → returns toString closure or 0
        emitStoreCtx ctx noValueOfBlock allocPtrOffset Reg.R12
        emitStackCallAddrWithArgs ctx noValueOfBlock toPrimStrAddr 1 (fun () ->
            emitLoadSlot ctx noValueOfBlock Reg.RAX slot
            emitPush ctx noValueOfBlock Reg.RAX)
        emitLoadCtx ctx noValueOfBlock Reg.R12 allocPtrOffset
        let hasToStrBlock = jitNewBlock ctx.Cfg
        jitTerm ctx.Cfg noValueOfBlock (CJcc(Cond.CNotZero(Reg.RAX), hasToStrBlock, convDone))

        // Call fnApply(toStringClosure, originalObj, undefined)
        emitStoreCtx ctx hasToStrBlock allocPtrOffset Reg.R12
        emitStackCallAddrWithArgs ctx hasToStrBlock fnApplyAddr 3 (fun () ->
            emitMovImm64 ctx hasToStrBlock Reg.RDX tagUndefined
            emitPush ctx hasToStrBlock Reg.RDX          // argsArray = undefined
            emitLoadSlot ctx hasToStrBlock Reg.RDX slot
            emitPush ctx hasToStrBlock Reg.RDX          // thisArg = original object
            emitPush ctx hasToStrBlock Reg.RAX)         // fn = toString closure
        emitSignExtendResult ctx hasToStrBlock
        emitLoadCtx ctx hasToStrBlock Reg.R12 allocPtrOffset
        emitStoreSlot ctx hasToStrBlock slot Reg.RAX
        jitTerm ctx.Cfg hasToStrBlock (CJmp convDone)
    else
        // No valueOf builtin available, try toString only
        emitStoreCtx ctx callToPrimBlock allocPtrOffset Reg.R12
        emitStackCallAddrWithArgs ctx callToPrimBlock toPrimStrAddr 1 (fun () ->
            emitLoadSlot ctx callToPrimBlock Reg.RAX slot
            emitPush ctx callToPrimBlock Reg.RAX)
        emitLoadCtx ctx callToPrimBlock Reg.R12 allocPtrOffset
        let hasToStrBlock = jitNewBlock ctx.Cfg
        jitTerm ctx.Cfg callToPrimBlock (CJcc(Cond.CNotZero(Reg.RAX), hasToStrBlock, convDone))

        emitStoreCtx ctx hasToStrBlock allocPtrOffset Reg.R12
        emitStackCallAddrWithArgs ctx hasToStrBlock fnApplyAddr 3 (fun () ->
            emitMovImm64 ctx hasToStrBlock Reg.RDX tagUndefined
            emitPush ctx hasToStrBlock Reg.RDX
            emitLoadSlot ctx hasToStrBlock Reg.RDX slot
            emitPush ctx hasToStrBlock Reg.RDX
            emitPush ctx hasToStrBlock Reg.RAX)
        emitSignExtendResult ctx hasToStrBlock
        emitLoadCtx ctx hasToStrBlock Reg.R12 allocPtrOffset
        emitStoreSlot ctx hasToStrBlock slot Reg.RAX
        jitTerm ctx.Cfg hasToStrBlock (CJmp convDone)

    convDone

/// JsAdd with inline Smi fast path and ToPrimitive conversion in slow path.
and compileJsAdd (ctx: BaselineCtx) (block: int) (a: HL.Expr) (b: HL.Expr) : int =
    let b1 = compileExpr ctx block a
    let aSlot = allocSlot ctx
    emitStoreSlot ctx b1 aSlot Reg.RAX
    let b2 = compileExpr ctx b1 b
    let bSlot = allocSlot ctx
    emitStoreSlot ctx b2 bSlot Reg.RAX

    let slowBlock = jitNewBlock ctx.Cfg
    let checkBBlock = jitNewBlock ctx.Cfg
    let smiBlock = jitNewBlock ctx.Cfg
    let joinBlock = jitNewBlock ctx.Cfg

    // Check a is Smi: (a & 7) == 1
    emitLoadSlot ctx b2 Reg.RAX aSlot
    emitMovRR ctx b2 Reg.RDX Reg.RAX
    emit ctx b2 (andImm32 Reg.RDX 7)
    emit ctx b2 (X64.subImm32 Reg.RDX 1)
    jitTerm ctx.Cfg b2 (CJcc(Cond.CZero(Reg.RDX), checkBBlock, slowBlock))

    // Check b is Smi: (b & 7) == 1
    emitLoadSlot ctx checkBBlock Reg.RCX bSlot
    emitMovRR ctx checkBBlock Reg.RDX Reg.RCX
    emit ctx checkBBlock (andImm32 Reg.RDX 7)
    emit ctx checkBBlock (X64.subImm32 Reg.RDX 1)
    jitTerm ctx.Cfg checkBBlock (CJcc(Cond.CZero(Reg.RDX), smiBlock, slowBlock))

    // Smi fast path: RAX=a, RCX=b, result = a + b - 1
    emitLoadSlot ctx smiBlock Reg.RAX aSlot
    emitLoadSlot ctx smiBlock Reg.RCX bSlot
    emit ctx smiBlock (X64.addRegReg Reg.RAX Reg.RCX)
    emit ctx smiBlock (X64.subImm32 Reg.RAX 1)
    jitTerm ctx.Cfg smiBlock (CJmp joinBlock)

    // Slow path: ToPrimitive conversion then js_add_slow
    let toPrimStrAddr = Js.IR.LowCodeGen.getToPrimStr()
    let fnApplyAddr = Js.IR.LowCodeGen.getFnApply()
    let mutable curBlock = slowBlock
    if toPrimStrAddr <> 0L && fnApplyAddr <> 0L then
        curBlock <- emitToPrimitiveForSlot ctx curBlock aSlot toPrimStrAddr fnApplyAddr
        curBlock <- emitToPrimitiveForSlot ctx curBlock bSlot toPrimStrAddr fnApplyAddr

    // Call js_add_slow with (possibly converted) operands
    emitStoreCtx ctx curBlock allocPtrOffset Reg.R12
    emitLoadSlot ctx curBlock Reg.RCX bSlot
    emitPush ctx curBlock Reg.RCX  // arg2
    emitLoadSlot ctx curBlock Reg.RAX aSlot
    emitPush ctx curBlock Reg.RAX  // arg1
    match ctx.Builtins.TryGetAddress "js_add_slow" with
    | Some addr ->
        emitMovImm64 ctx curBlock Reg.RAX (uint64 addr)
        emit ctx curBlock (X64.callReg Reg.RAX)
        emit ctx curBlock (X64.addImm32 Reg.RSP 16)
        emitSignExtendResult ctx curBlock
    | None ->
        emit ctx curBlock (X64.addImm32 Reg.RSP 16)
        emitMovImm64 ctx curBlock Reg.RAX tagUndefined
    emitLoadCtx ctx curBlock Reg.R12 allocPtrOffset
    jitTerm ctx.Cfg curBlock (CJmp joinBlock)

    joinBlock

// ============================================================================
// JS operation compilation
// ============================================================================

and compileJsOp (ctx: BaselineCtx) (block: int) (op: JsOp) (args: HL.Expr list) : int =
    match op, args with
    | JsAdd, [a; b] ->
        compileJsAdd ctx block a b

    | JsSub, [a; b] ->
        compileBinarySmiOp ctx block a b "js_sub_slow" (fun ctx blk ->
            // smi sub: result = a - b + 1 (preserves tag: 001-001+001=001)
            emit ctx blk (subRegReg Reg.RAX Reg.RCX)
            emit ctx blk (X64.addImm32 Reg.RAX 1)
        )

    | JsMul, [a; b] ->
        compileBinarySmiOp ctx block a b "js_mul_slow" (fun ctx blk ->
            // smi mul: untag a, multiply by b, re-add tag
            // a' = a >> 3, result = a' * b_raw + (b_raw mod is wrong) ...
            // Actually: a = n*8+1, b = m*8+1
            // n*m in smi = (n*m)*8+1
            // = ((a>>3) * ((b-1)>>3)) * 8 + 1... complex
            // Simpler: n = (a-1)>>3, m = (b-1)>>3, result = (n*m)<<3 | 1
            emit ctx blk (X64.subImm32 Reg.RAX 1)  // a-1
            // sar rax, 3
            emit ctx blk [| 0x48uy; 0xC1uy; 0xF8uy; 0x03uy |]
            emit ctx blk (X64.subImm32 Reg.RCX 1)  // b-1
            // sar rcx, 3
            emit ctx blk [| 0x48uy; 0xC1uy; 0xF9uy; 0x03uy |]
            // imul rax, rcx
            emit ctx blk [| 0x48uy; 0x0Fuy; 0xAFuy; 0xC1uy |]
            // shl rax, 3
            emit ctx blk [| 0x48uy; 0xC1uy; 0xE0uy; 0x03uy |]
            emit ctx blk (X64.addImm32 Reg.RAX 1)  // re-add smi tag
        )

    | JsDiv, [a; b] ->
        compileBinaryBuiltin ctx block a b "js_div_slow"

    | JsMod, [a; b] ->
        compileBinaryBuiltin ctx block a b "js_mod_slow"

    | JsNeg, [a] ->
        // Negate: Smi fast path (2 - x), slow path via js_sub_slow(0, x)
        let b1 = compileExpr ctx block a
        let aSlot = allocSlot ctx
        emitStoreSlot ctx b1 aSlot Reg.RAX

        let slowBlock = jitNewBlock ctx.Cfg
        let smiBlock = jitNewBlock ctx.Cfg
        let zeroChkBlock = jitNewBlock ctx.Cfg
        let negZeroBlock = jitNewBlock ctx.Cfg
        let joinBlock = jitNewBlock ctx.Cfg

        // Check Smi: (a & 1) == 1
        emitMovRR ctx b1 Reg.RDX Reg.RAX
        emit ctx b1 (andImm32 Reg.RDX 1)
        jitTerm ctx.Cfg b1 (CJcc(Cond.CNotZero(Reg.RDX), smiBlock, slowBlock))

        // Smi path: check for zero first (-0 must be HeapNumber)
        emitLoadSlot ctx smiBlock Reg.RCX aSlot
        emitMovRR ctx smiBlock Reg.RAX Reg.RCX
        emit ctx smiBlock (X64.subImm32 Reg.RAX 1) // if Smi(0)=1, result=0
        jitTerm ctx.Cfg smiBlock (CJcc(Cond.CZero(Reg.RAX), negZeroBlock, zeroChkBlock))

        // Non-zero Smi: result = 2 - x
        emitMovImm64 ctx zeroChkBlock Reg.RAX 2UL
        emitLoadSlot ctx zeroChkBlock Reg.RCX aSlot
        emit ctx zeroChkBlock (subRegReg Reg.RAX Reg.RCX)
        jitTerm ctx.Cfg zeroChkBlock (CJmp joinBlock)

        // -0: allocate HeapNumber with -0.0
        let negZeroBits = 0x8000000000000000UL
        emit ctx negZeroBlock (X64.xorRegReg Reg.RDX Reg.RDX)
        emit ctx negZeroBlock (movMemReg32 Reg.R12 Reg.RDX) // header: tag=0 (Number), magic=0
        // Actually, use proper packed header
        emit ctx negZeroBlock (X64.movImm32 Reg.RDX (uint32 (0x00L ||| (0x42L <<< 8))))
        emit ctx negZeroBlock (movMemReg32 Reg.R12 Reg.RDX)
        emitMovImm64 ctx negZeroBlock Reg.RDX negZeroBits
        emit ctx negZeroBlock (movMemDisp8Reg Reg.R12 4y Reg.RDX) // float at +4
        emitMovRR ctx negZeroBlock Reg.RAX Reg.R12
        emit ctx negZeroBlock (x64Sub Reg.RAX Reg.R14) // heap offset
        emit ctx negZeroBlock (X64.addImm32 Reg.R12 16) // bump alloc ptr (16 bytes: 4 header + 8 float + 4 pad)
        jitTerm ctx.Cfg negZeroBlock (CJmp joinBlock)

        // Slow path: call js_sub_slow(Smi(0), x) = js_sub_slow(1, x)
        emitStoreCtx ctx slowBlock allocPtrOffset Reg.R12
        emitLoadSlot ctx slowBlock Reg.RAX aSlot
        emitPush ctx slowBlock Reg.RAX  // arg2 = x
        emitMovImm64 ctx slowBlock Reg.RAX 1UL // Smi(0) = 1
        emitPush ctx slowBlock Reg.RAX  // arg1 = 0
        match ctx.Builtins.TryGetAddress "js_sub_slow" with
        | Some addr ->
            emitMovImm64 ctx slowBlock Reg.RAX (uint64 addr)
            emit ctx slowBlock (X64.callReg Reg.RAX)
        | None ->
            emitMovImm64 ctx slowBlock Reg.RAX tagUndefined
        emit ctx slowBlock (X64.addImm32 Reg.RSP 16)
        emitSignExtendResult ctx slowBlock
        emitLoadCtx ctx slowBlock Reg.R12 allocPtrOffset
        jitTerm ctx.Cfg slowBlock (CJmp joinBlock)

        joinBlock

    | JsEq, [a; b] ->
        compileBinaryBuiltin ctx block a b "loose_eq"

    | JsNe, [a; b] ->
        let b1 = compileBinaryBuiltin ctx block a b "loose_eq"
        // Negate: if true->false, false->true
        // XOR rax, 1 to flip true/false tag
        emit ctx b1 [| 0x48uy; 0x83uy; 0xF0uy; 0x01uy |]
        b1

    | JsStrictEq, [a; b] ->
        compileJsStrictEq ctx block a b

    | JsStrictNe, [a; b] ->
        let b1 = compileJsStrictEq ctx block a b
        // Flip true↔false: XOR rax, 1
        emit ctx b1 [| 0x48uy; 0x83uy; 0xF0uy; 0x01uy |]
        b1

    | JsLt, [a; b] ->
        compileJsRelational ctx block a b 0x9Cuy  // setl (signed less)

    | JsLe, [a; b] ->
        compileJsRelational ctx block a b 0x9Euy  // setle (signed less-equal)

    | JsGt, [a; b] ->
        compileJsRelational ctx block a b 0x9Fuy  // setg (signed greater)

    | JsGe, [a; b] ->
        compileJsRelational ctx block a b 0x9Duy  // setge (signed greater-equal)

    | JsNot, [a] ->
        // Logical not: !toBool(a)
        let b1 = compileExpr ctx block a
        let trueBlock = jitNewBlock ctx.Cfg
        let falseBlock = jitNewBlock ctx.Cfg
        let joinBlock = jitNewBlock ctx.Cfg

        emitMovRR ctx b1 Reg.RCX Reg.RAX
        emitMovImm64 ctx b1 Reg.RDX (uint64 tagFalse)
        let c1 = jitNewBlock ctx.Cfg
        jitTerm ctx.Cfg b1 (CJcc(Cond.CEqual(Reg.RCX, Reg.RDX), trueBlock, c1))
        emitMovImm64 ctx c1 Reg.RDX (uint64 tagNull)
        let c2 = jitNewBlock ctx.Cfg
        jitTerm ctx.Cfg c1 (CJcc(Cond.CEqual(Reg.RCX, Reg.RDX), trueBlock, c2))
        emitMovImm64 ctx c2 Reg.RDX (uint64 tagUndefined)
        let c3 = jitNewBlock ctx.Cfg
        jitTerm ctx.Cfg c2 (CJcc(Cond.CEqual(Reg.RCX, Reg.RDX), trueBlock, c3))
        emitMovImm64 ctx c3 Reg.RDX (smiTag 0L)
        jitTerm ctx.Cfg c3 (CJcc(Cond.CEqual(Reg.RCX, Reg.RDX), trueBlock, falseBlock))

        emitMovImm64 ctx trueBlock Reg.RAX tagTrue
        jitTerm ctx.Cfg trueBlock (CJmp joinBlock)
        emitMovImm64 ctx falseBlock Reg.RAX tagFalse
        jitTerm ctx.Cfg falseBlock (CJmp joinBlock)
        joinBlock

    | JsTypeOf, [a] ->
        compileUnaryBuiltin ctx block a "typeof_to_str"

    | JsAnd, [a; b] ->
        let b1 = compileExpr ctx block a
        let resultSlot = allocSlot ctx
        emitStoreSlot ctx b1 resultSlot Reg.RAX
        let trueBlock = jitNewBlock ctx.Cfg
        let joinBlock = jitNewBlock ctx.Cfg
        emitMovRR ctx b1 Reg.RCX Reg.RAX
        emitMovImm64 ctx b1 Reg.RDX (uint64 tagFalse)
        let c1 = jitNewBlock ctx.Cfg
        jitTerm ctx.Cfg b1 (CJcc(CEqual(Reg.RCX, Reg.RDX), joinBlock, c1))
        emitMovImm64 ctx c1 Reg.RDX (uint64 tagNull)
        let c2 = jitNewBlock ctx.Cfg
        jitTerm ctx.Cfg c1 (CJcc(CEqual(Reg.RCX, Reg.RDX), joinBlock, c2))
        emitMovImm64 ctx c2 Reg.RDX (uint64 tagUndefined)
        let c3 = jitNewBlock ctx.Cfg
        jitTerm ctx.Cfg c2 (CJcc(CEqual(Reg.RCX, Reg.RDX), joinBlock, c3))
        emitMovImm64 ctx c3 Reg.RDX (smiTag 0L)
        jitTerm ctx.Cfg c3 (CJcc(CEqual(Reg.RCX, Reg.RDX), joinBlock, trueBlock))
        let b2 = compileExpr ctx trueBlock b
        emitStoreSlot ctx b2 resultSlot Reg.RAX
        jitTerm ctx.Cfg b2 (CJmp joinBlock)
        emitLoadSlot ctx joinBlock Reg.RAX resultSlot
        joinBlock

    | JsOr, [a; b] ->
        let b1 = compileExpr ctx block a
        let resultSlot = allocSlot ctx
        emitStoreSlot ctx b1 resultSlot Reg.RAX
        let falseBlock = jitNewBlock ctx.Cfg
        let joinBlock = jitNewBlock ctx.Cfg
        emitMovRR ctx b1 Reg.RCX Reg.RAX
        emitMovImm64 ctx b1 Reg.RDX (uint64 tagFalse)
        let c1 = jitNewBlock ctx.Cfg
        jitTerm ctx.Cfg b1 (CJcc(CEqual(Reg.RCX, Reg.RDX), falseBlock, c1))
        emitMovImm64 ctx c1 Reg.RDX (uint64 tagNull)
        let c2 = jitNewBlock ctx.Cfg
        jitTerm ctx.Cfg c1 (CJcc(CEqual(Reg.RCX, Reg.RDX), falseBlock, c2))
        emitMovImm64 ctx c2 Reg.RDX (uint64 tagUndefined)
        let c3 = jitNewBlock ctx.Cfg
        jitTerm ctx.Cfg c2 (CJcc(CEqual(Reg.RCX, Reg.RDX), falseBlock, c3))
        emitMovImm64 ctx c3 Reg.RDX (smiTag 0L)
        jitTerm ctx.Cfg c3 (CJcc(CEqual(Reg.RCX, Reg.RDX), falseBlock, joinBlock))
        let b2 = compileExpr ctx falseBlock b
        emitStoreSlot ctx b2 resultSlot Reg.RAX
        jitTerm ctx.Cfg b2 (CJmp joinBlock)
        emitLoadSlot ctx joinBlock Reg.RAX resultSlot
        joinBlock

    | JsNullCoalesce, [a; b] ->
        let b1 = compileExpr ctx block a
        let resultSlot = allocSlot ctx
        emitStoreSlot ctx b1 resultSlot Reg.RAX
        let nullishBlock = jitNewBlock ctx.Cfg
        let joinBlock = jitNewBlock ctx.Cfg
        emitMovRR ctx b1 Reg.RCX Reg.RAX
        emitMovImm64 ctx b1 Reg.RDX (uint64 tagNull)
        let c1 = jitNewBlock ctx.Cfg
        jitTerm ctx.Cfg b1 (CJcc(CEqual(Reg.RCX, Reg.RDX), nullishBlock, c1))
        emitMovImm64 ctx c1 Reg.RDX (uint64 tagUndefined)
        jitTerm ctx.Cfg c1 (CJcc(CEqual(Reg.RCX, Reg.RDX), nullishBlock, joinBlock))
        let b2 = compileExpr ctx nullishBlock b
        emitStoreSlot ctx b2 resultSlot Reg.RAX
        jitTerm ctx.Cfg b2 (CJmp joinBlock)
        emitLoadSlot ctx joinBlock Reg.RAX resultSlot
        joinBlock

    | _ ->
        // Unhandled JsOp
        emitMovImm64 ctx block Reg.RAX tagUndefined
        block

and compileBinaryBuiltin (ctx: BaselineCtx) (block: int) (a: HL.Expr) (b: HL.Expr) (builtinName: string) : int =
    let b1 = compileExpr ctx block a
    let argSlot = allocSlot ctx
    emitStoreSlot ctx b1 argSlot Reg.RAX
    let b2 = compileExpr ctx b1 b
    // Save R12 to context before calling (builtin uses R12 for allocations)
    emitStoreCtx ctx b2 allocPtrOffset Reg.R12
    match ctx.Builtins.TryGetAddress builtinName with
    | Some addr ->
        emitStackCallAddrWithArgs ctx b2 addr 2 (fun () ->
            // Push args right-to-left for cdecl: b then a
            emitPush ctx b2 Reg.RAX              // arg2 (b)
            emitLoadSlot ctx b2 Reg.RAX argSlot
            emitPush ctx b2 Reg.RAX)             // arg1 (a)
        emitSignExtendResult ctx b2
    | None ->
        // Unknown builtin, pop args, return undefined
        if blTrace then eprintfn "[bl-binary] MISSING builtin '%s'" builtinName
        emitMovImm64 ctx b2 Reg.RAX tagUndefined
    // Reload R12 from context (builtin may have allocated memory)
    emitLoadCtx ctx b2 Reg.R12 allocPtrOffset
    b2

/// Compile a binary operation with inline smi fast path, falling back to builtin slow path.
/// smiOp emits code assuming RAX=a, RCX=b (both smi-tagged), result in RAX.
and compileBinarySmiOp (ctx: BaselineCtx) (block: int) (a: HL.Expr) (b: HL.Expr) (slowBuiltin: string) (smiOp: BaselineCtx -> int -> unit) : int =
    let b1 = compileExpr ctx block a
    let aSlot = allocSlot ctx
    emitStoreSlot ctx b1 aSlot Reg.RAX
    let b2 = compileExpr ctx b1 b
    let bSlot = allocSlot ctx
    emitStoreSlot ctx b2 bSlot Reg.RAX

    // Check both Smi: verify each operand individually has tag == 1
    // (a | b) & 7 == 1 is WRONG: HeapPtr(tag=0) | Smi(tag=1) = 1, false positive
    let slowBlock = jitNewBlock ctx.Cfg
    let checkBBlock = jitNewBlock ctx.Cfg
    let smiBlock = jitNewBlock ctx.Cfg
    let joinBlock = jitNewBlock ctx.Cfg

    // Check a is Smi: (a & 7) == 1
    emitLoadSlot ctx b2 Reg.RAX aSlot
    emitMovRR ctx b2 Reg.RDX Reg.RAX
    emit ctx b2 (andImm32 Reg.RDX 7)
    emit ctx b2 (X64.subImm32 Reg.RDX 1)
    jitTerm ctx.Cfg b2 (CJcc(Cond.CZero(Reg.RDX), checkBBlock, slowBlock))

    // Check b is Smi: (b & 7) == 1
    emitLoadSlot ctx checkBBlock Reg.RCX bSlot
    emitMovRR ctx checkBBlock Reg.RDX Reg.RCX
    emit ctx checkBBlock (andImm32 Reg.RDX 7)
    emit ctx checkBBlock (X64.subImm32 Reg.RDX 1)
    jitTerm ctx.Cfg checkBBlock (CJcc(Cond.CZero(Reg.RDX), smiBlock, slowBlock))

    // Smi fast path: RAX=a, RCX=b
    // No truncation needed — 64-bit arithmetic on tagged Smis produces correct 64-bit results
    emitLoadSlot ctx smiBlock Reg.RAX aSlot
    emitLoadSlot ctx smiBlock Reg.RCX bSlot
    smiOp ctx smiBlock
    jitTerm ctx.Cfg smiBlock (CJmp joinBlock)

    // Slow path: call builtin
    emitStoreCtx ctx slowBlock allocPtrOffset Reg.R12
    match ctx.Builtins.TryGetAddress slowBuiltin with
    | Some addr ->
        emitStackCallAddrWithArgs ctx slowBlock addr 2 (fun () ->
            emitLoadSlot ctx slowBlock Reg.RCX bSlot
            emitPush ctx slowBlock Reg.RCX  // arg2
            emitLoadSlot ctx slowBlock Reg.RAX aSlot
            emitPush ctx slowBlock Reg.RAX) // arg1
        emitSignExtendResult ctx slowBlock
    | None ->
        emitMovImm64 ctx slowBlock Reg.RAX tagUndefined
    // Reload R12 from context (builtin may have allocated)
    emitLoadCtx ctx slowBlock Reg.R12 allocPtrOffset
    jitTerm ctx.Cfg slowBlock (CJmp joinBlock)

    joinBlock

and compileUnaryBuiltin (ctx: BaselineCtx) (block: int) (a: HL.Expr) (builtinName: string) : int =
    let b1 = compileExpr ctx block a
    emitStoreCtx ctx b1 allocPtrOffset Reg.R12
    match ctx.Builtins.TryGetAddress builtinName with
    | Some addr ->
        emitStackCallAddrWithArgs ctx b1 addr 1 (fun () ->
            emitPush ctx b1 Reg.RAX)
        emitSignExtendResult ctx b1
    | None ->
        emitMovImm64 ctx b1 Reg.RAX tagUndefined
    emitLoadCtx ctx b1 Reg.R12 allocPtrOffset
    b1

// ============================================================================
// Low-level Op compilation
// ============================================================================

and compileOp (ctx: BaselineCtx) (block: int) (op: Op) (args: HL.Expr list) : int =
    match op, args with
    | IAdd W64, [a; b] ->
        let b1 = compileExpr ctx block a
        emitPush ctx b1 Reg.RAX
        let b2 = compileExpr ctx b1 b
        emitMovRR ctx b2 Reg.RCX Reg.RAX
        emitPop ctx b2 Reg.RAX
        emit ctx b2 (X64.addRegReg Reg.RAX Reg.RCX)
        b2
    | ISub W64, [a; b] ->
        let b1 = compileExpr ctx block a
        emitPush ctx b1 Reg.RAX
        let b2 = compileExpr ctx b1 b
        emitMovRR ctx b2 Reg.RCX Reg.RAX
        emitPop ctx b2 Reg.RAX
        emit ctx b2 (x64Sub Reg.RAX Reg.RCX)
        b2
    | IAnd W64, [a; b] ->
        let b1 = compileExpr ctx block a
        emitPush ctx b1 Reg.RAX
        let b2 = compileExpr ctx b1 b
        emitMovRR ctx b2 Reg.RCX Reg.RAX
        emitPop ctx b2 Reg.RAX
        emit ctx b2 (x64And Reg.RAX Reg.RCX)
        b2
    | IOr W64, [a; b] ->
        let b1 = compileExpr ctx block a
        emitPush ctx b1 Reg.RAX
        let b2 = compileExpr ctx b1 b
        emitMovRR ctx b2 Reg.RCX Reg.RAX
        emitPop ctx b2 Reg.RAX
        // or rax, rcx
        emit ctx b2 [| 0x48uy; 0x09uy; modrm 0b11 (Reg.low3 Reg.RCX) (Reg.low3 Reg.RAX) |]
        b2
    | IXor W64, [a; b] ->
        let b1 = compileExpr ctx block a
        emitPush ctx b1 Reg.RAX
        let b2 = compileExpr ctx b1 b
        emitMovRR ctx b2 Reg.RCX Reg.RAX
        emitPop ctx b2 Reg.RAX
        emit ctx b2 (X64.xorRegReg Reg.RAX Reg.RCX)
        b2
    | IShl W64, [a; b] ->
        let b1 = compileExpr ctx block a
        emitPush ctx b1 Reg.RAX
        let b2 = compileExpr ctx b1 b
        emitMovRR ctx b2 Reg.RCX Reg.RAX  // shift amount in CL
        emitPop ctx b2 Reg.RAX
        // shl rax, cl
        emit ctx b2 [| 0x48uy; 0xD3uy; modrm 0b11 4 (Reg.low3 Reg.RAX) |]
        b2
    | IShr W64, [a; b] ->
        let b1 = compileExpr ctx block a
        emitPush ctx b1 Reg.RAX
        let b2 = compileExpr ctx b1 b
        emitMovRR ctx b2 Reg.RCX Reg.RAX
        emitPop ctx b2 Reg.RAX
        // sar rax, cl
        emit ctx b2 [| 0x48uy; 0xD3uy; modrm 0b11 7 (Reg.low3 Reg.RAX) |]
        b2
    | IShrU W64, [a; b] ->
        let b1 = compileExpr ctx block a
        emitPush ctx b1 Reg.RAX
        let b2 = compileExpr ctx b1 b
        emitMovRR ctx b2 Reg.RCX Reg.RAX
        emitPop ctx b2 Reg.RAX
        // shr rax, cl
        emit ctx b2 [| 0x48uy; 0xD3uy; modrm 0b11 5 (Reg.low3 Reg.RAX) |]
        b2
    | ICmp(W64, cmpOp), [a; b] ->
        let b1 = compileExpr ctx block a
        emitPush ctx b1 Reg.RAX
        let b2 = compileExpr ctx b1 b
        emitMovRR ctx b2 Reg.RCX Reg.RAX
        emitPop ctx b2 Reg.RAX
        emit ctx b2 (X64.cmpRegReg Reg.RAX Reg.RCX)
        // Set result based on condition
        let setcc = match cmpOp with
                    | Eq -> 0x94uy  // sete
                    | Ne -> 0x95uy  // setne
                    | Lt -> 0x9Cuy  // setl
                    | Le -> 0x9Euy  // setle
                    | Gt -> 0x9Fuy  // setg
                    | Ge -> 0x9Duy  // setge
        // setcc al
        emit ctx b2 [| 0x0Fuy; setcc; modrm 0b11 0 (Reg.low3 Reg.RAX) |]
        // movzx rax, al
        emit ctx b2 [| 0x48uy; 0x0Fuy; 0xB6uy; modrm 0b11 (Reg.low3 Reg.RAX) (Reg.low3 Reg.RAX) |]
        b2
    | ICmpU(W64, cmpOp), [a; b] ->
        let b1 = compileExpr ctx block a
        emitPush ctx b1 Reg.RAX
        let b2 = compileExpr ctx b1 b
        emitMovRR ctx b2 Reg.RCX Reg.RAX
        emitPop ctx b2 Reg.RAX
        emit ctx b2 (X64.cmpRegReg Reg.RAX Reg.RCX)
        let setcc = match cmpOp with
                    | Eq -> 0x94uy | Ne -> 0x95uy
                    | Lt -> 0x92uy  // setb (unsigned)
                    | Le -> 0x96uy  // setbe
                    | Gt -> 0x97uy  // seta
                    | Ge -> 0x93uy  // setae
        emit ctx b2 [| 0x0Fuy; setcc; modrm 0b11 0 (Reg.low3 Reg.RAX) |]
        emit ctx b2 [| 0x48uy; 0x0Fuy; 0xB6uy; modrm 0b11 (Reg.low3 Reg.RAX) (Reg.low3 Reg.RAX) |]
        b2
    | IMul W64, [a; b] ->
        let b1 = compileExpr ctx block a
        emitPush ctx b1 Reg.RAX
        let b2 = compileExpr ctx b1 b
        emitMovRR ctx b2 Reg.RCX Reg.RAX
        emitPop ctx b2 Reg.RAX
        emit ctx b2 (X64.imulRegReg Reg.RAX Reg.RCX)
        b2
    | _ ->
        // Other ops: just evaluate args and return last, or undefined
        let mutable curBlock = block
        for a in args do
            curBlock <- compileExpr ctx curBlock a
        curBlock

// ============================================================================
// IC Get (property access)
// ============================================================================

/// Emit null/undefined check on RAX. If null/undefined, throws TypeError.
/// When available, record the property hash in the shared TypeError diag buffer.
/// Returns the continuation block (may be new if check was emitted).
and emitNullUndefinedCheck (ctx: BaselineCtx) (block: int) (propHashOpt: int64 option) : int =
    let teAddr = Js.IR.LowCodeGen.getTypeErrorThrow()
    if teAddr <> 0L then
        let okBlock = jitNewBlock ctx.Cfg
        let throwBlock = jitNewBlock ctx.Cfg
        let debugNullishId =
            if blDebugNullish && ctx.FtIdx = 1567 then
                ctx.DebugThrowSeq <- ctx.DebugThrowSeq + 1
                ctx.DebugThrowSeq
            else
                0
        // (val & ~1) == 2 → null(2) or undefined(3)
        emit ctx block (X64.movRegReg Reg.RCX Reg.RAX)
        emit ctx block (andImm32 Reg.RCX -2)   // clear bit 0
        emit ctx block (X64.subImm32 Reg.RCX 2) // == 2 → zero
        jitTerm ctx.Cfg block (CJcc(Cond.CZero Reg.RCX, throwBlock, okBlock))
        // Throw block: push original value, call typeErrorThrow (never returns)
        emitStoreCtx ctx throwBlock allocPtrOffset Reg.R12
        if debugNullishId <> 0 then
            emitMovImm64 ctx throwBlock Reg.RDX (smiTag (int64 debugNullishId))
            emitDebugValue ctx throwBlock 1567600L Reg.RDX
            emitDebugValue ctx throwBlock (int64 (1567601 + debugNullishId * 10)) Reg.RAX
            match propHashOpt with
            | Some propHash ->
                emitMovImm64 ctx throwBlock Reg.RDX (uint64 propHash)
                emitDebugValue ctx throwBlock (int64 (1567602 + debugNullishId * 10)) Reg.RDX
            | None ->
                emitMovImm64 ctx throwBlock Reg.RDX 0UL
                emitDebugValue ctx throwBlock (int64 (1567602 + debugNullishId * 10)) Reg.RDX
        match propHashOpt with
        | Some propHash ->
            let diagBufAddr8 = uint64 (int64 Js.IR.LowCodeGen.typeErrorDiagBuf + 8L)
            emitMovImm64 ctx throwBlock Reg.RCX (uint64 propHash)
            emitMovImm64 ctx throwBlock Reg.RDX diagBufAddr8
            emit ctx throwBlock (movMemReg Reg.RDX Reg.RCX)
        | None -> ()
        let diagReasonAddr = uint64 (int64 Js.IR.LowCodeGen.typeErrorDiagBuf + 16L)
        let diagAuxAddr = uint64 (int64 Js.IR.LowCodeGen.typeErrorDiagBuf + 24L)
        emitMovImm64 ctx throwBlock Reg.RDX diagReasonAddr
        emitMovImm64 ctx throwBlock Reg.RCX 101UL
        emit ctx throwBlock (movMemReg Reg.RDX Reg.RCX)
        emitMovImm64 ctx throwBlock Reg.RDX diagAuxAddr
        match propHashOpt with
        | Some propHash -> emitMovImm64 ctx throwBlock Reg.RCX (uint64 propHash)
        | None -> emitMovImm64 ctx throwBlock Reg.RCX 0UL
        emit ctx throwBlock (movMemReg Reg.RDX Reg.RCX)
        emitStackCallAddrWithArgs ctx throwBlock teAddr 1 (fun () ->
            emitPush ctx throwBlock Reg.RAX)
        emitLoadCtx ctx throwBlock Reg.R12 allocPtrOffset
        emitMovImm64 ctx throwBlock Reg.RAX tagUndefined
        jitTerm ctx.Cfg throwBlock (CJmp okBlock) // unreachable but satisfy CFG
        okBlock
    else block

and compileICGet (ctx: BaselineCtx) (block: int) (obj: HL.Expr) (propHash: int64) (icDataAddr: int64) : int =
    let b1 = compileExpr ctx block obj
    let b1 = emitNullUndefinedCheck ctx b1 (Some propHash)
    let objSlot = allocSlot ctx
    emitStoreSlot ctx b1 objSlot Reg.RAX
    // Save R12 to context before IC call
    emitStoreCtx ctx b1 allocPtrOffset Reg.R12

    match Js.IR.LowCodeGen.getICSlowPath() with
    | 0L ->
        emitMovImm64 ctx b1 Reg.RAX tagUndefined
    | addr ->
        emitStackCallAddrWithArgs ctx b1 addr 3 (fun () ->
            // Push args right-to-left: icDataAddr, propHash, obj.
            emitMovImm64 ctx b1 Reg.RAX (uint64 icDataAddr)
            emitPush ctx b1 Reg.RAX
            emitMovImm64 ctx b1 Reg.RAX (uint64 propHash)
            emitPush ctx b1 Reg.RAX
            emitLoadSlot ctx b1 Reg.RAX objSlot
            emitPush ctx b1 Reg.RAX)
        emitSignExtendResult ctx b1

    // Reload R12 from context (IC slow path may allocate)
    emitLoadCtx ctx b1 Reg.R12 allocPtrOffset

    // Check for accessor sentinel (value & 7 == 7)
    let doneBlock = jitNewBlock ctx.Cfg
    let accessorBlock = jitNewBlock ctx.Cfg
    emit ctx b1 (X64.movRegReg Reg.RDX Reg.RAX)
    emit ctx b1 (andImm32 Reg.RDX 7)
    emit ctx b1 (X64.subImm32 Reg.RDX 7)
    jitTerm ctx.Cfg b1 (CJcc(Cond.CZero Reg.RDX, accessorBlock, doneBlock))

    // Accessor block: check if this is a Proxy get or normal accessor
    let fnApplyAddr = Js.IR.LowCodeGen.getFnApply()
    let proxyGetBlock = jitNewBlock ctx.Cfg
    let normalAccessorBlock = jitNewBlock ctx.Cfg
    // Check ProxyTarget — if non-zero, this is a proxy get dispatch
    emitLoadCtx ctx accessorBlock Reg.RDX proxyTargetCtxOffset
    emit ctx accessorBlock (X64.testRegReg Reg.RDX Reg.RDX)
    jitTerm ctx.Cfg accessorBlock (CJcc(Cond.CNotZero Reg.RDX, proxyGetBlock, normalAccessorBlock))

    // Proxy get block: call getTrap(target, propKey, receiver) via fn_apply
    if fnApplyAddr <> 0L then
        // Build args array [target, propKey, receiver] at current alloc ptr
        emitMovRR ctx proxyGetBlock Reg.RAX Reg.R12  // RAX = allocPtr
        // Array header: heapTag=4(Array), magic=0x42, length=3
        let arrHeader = 4L ||| (0x42L <<< 8) ||| (3L <<< 16)
        emit ctx proxyGetBlock (X64.movImm32 Reg.RCX (uint32 arrHeader))
        emit ctx proxyGetBlock (movMemReg32 Reg.RAX Reg.RCX)              // [RAX+0] = header
        emit ctx proxyGetBlock (X64.movImm32 Reg.RCX 0u)
        emit ctx proxyGetBlock (movMemDisp8Reg32 Reg.RAX 4y Reg.RCX)     // [RAX+4] = companion(0)
        // Elements: target at +8, propKey at +12, receiver at +16
        emitLoadCtx ctx proxyGetBlock Reg.RCX proxyTargetCtxOffset
        emit ctx proxyGetBlock (movMemDisp8Reg32 Reg.RAX 8y Reg.RCX)     // target
        emitLoadCtx ctx proxyGetBlock Reg.RCX proxyPropKeyCtxOffset
        emit ctx proxyGetBlock (movMemDisp8Reg32 Reg.RAX 12y Reg.RCX)    // propKey
        emitLoadCtx ctx proxyGetBlock Reg.RCX proxyReceiverCtxOffset
        emit ctx proxyGetBlock (movMemDisp8Reg32 Reg.RAX 16y Reg.RCX)    // receiver
        // Convert allocPtr to heap offset for args array value
        emit ctx proxyGetBlock (subRegReg Reg.RAX Reg.R14)               // RAX = heap offset
        emitMovRR ctx proxyGetBlock Reg.RDX Reg.RAX                      // RDX = argsArray
        // Bump R12 past the array (24 bytes, aligned)
        emit ctx proxyGetBlock (X64.addImm32 Reg.R12 24)
        emitStoreCtx ctx proxyGetBlock allocPtrOffset Reg.R12
        // Clear ProxyTarget to prevent re-triggering
        emitMovImm64 ctx proxyGetBlock Reg.RCX 0UL
        emitStoreCtx ctx proxyGetBlock proxyTargetCtxOffset Reg.RCX
        // Call fn_apply(fn=getTrap, thisArg=handler, argsArray)
        emitStackCallAddrWithArgs ctx proxyGetBlock fnApplyAddr 3 (fun () ->
            emitPush ctx proxyGetBlock Reg.RDX                               // argsArray
            emitLoadCtx ctx proxyGetBlock Reg.RAX accessorThisObjCtxOffset
            emitPush ctx proxyGetBlock Reg.RAX                               // thisArg (handler)
            emitLoadCtx ctx proxyGetBlock Reg.RAX accessorGetterFnCtxOffset
            emitPush ctx proxyGetBlock Reg.RAX)                              // fn (getTrap)
        emitSignExtendResult ctx proxyGetBlock
        emitLoadCtx ctx proxyGetBlock Reg.R12 allocPtrOffset
    else
        emitMovImm64 ctx proxyGetBlock Reg.RAX tagUndefined
    jitTerm ctx.Cfg proxyGetBlock (CJmp doneBlock)

    // Normal accessor block: call fn_apply(getterFn, thisObj, undefined)
    if fnApplyAddr <> 0L then
        emitStoreCtx ctx normalAccessorBlock allocPtrOffset Reg.R12
        emitStackCallAddrWithArgs ctx normalAccessorBlock fnApplyAddr 3 (fun () ->
            emitMovImm64 ctx normalAccessorBlock Reg.RAX tagUndefined
            emitPush ctx normalAccessorBlock Reg.RAX  // argsArray = undefined
            emitLoadCtx ctx normalAccessorBlock Reg.RAX accessorThisObjCtxOffset
            emitPush ctx normalAccessorBlock Reg.RAX  // thisArg
            emitLoadCtx ctx normalAccessorBlock Reg.RAX accessorGetterFnCtxOffset
            emitPush ctx normalAccessorBlock Reg.RAX) // fn
        emitSignExtendResult ctx normalAccessorBlock
        emitLoadCtx ctx normalAccessorBlock Reg.R12 allocPtrOffset
    else
        emitMovImm64 ctx normalAccessorBlock Reg.RAX tagUndefined
    jitTerm ctx.Cfg normalAccessorBlock (CJmp doneBlock)

    doneBlock

// ============================================================================
// Property set
// ============================================================================

and compilePropSet (ctx: BaselineCtx) (block: int) (obj: HL.Expr) (prop: string) (value: HL.Expr) : int =
    let b1 = compileExpr ctx block obj
    let objSlot = allocSlot ctx
    emitStoreSlot ctx b1 objSlot Reg.RAX
    let b2 = compileExpr ctx b1 value
    let valSlot = allocSlot ctx
    emitStoreSlot ctx b2 valSlot Reg.RAX

    // obj_set_prop takes (obj, nameStr, value) where nameStr is a NaN-boxed string pointer
    let nameStr = int64 (Js.Runtime.Heap.get().AllocPermanentStringValue(prop).Bits)

    // Save R12 to context before call
    emitStoreCtx ctx b2 allocPtrOffset Reg.R12

    // Call obj_set_prop(obj, nameStr, value) — 3 args
    // Push right-to-left: value, nameStr, obj
    match ctx.Builtins.TryGetAddress "obj_set_prop" with
    | Some addr ->
        emitStackCallAddrWithArgs ctx b2 addr 3 (fun () ->
            emitLoadSlot ctx b2 Reg.RAX valSlot
            emitPush ctx b2 Reg.RAX
            emitMovImm64 ctx b2 Reg.RAX (uint64 nameStr)
            emitPush ctx b2 Reg.RAX
            emitLoadSlot ctx b2 Reg.RAX objSlot
            emitPush ctx b2 Reg.RAX)
    | None ->
        emitMovImm64 ctx b2 Reg.RAX tagUndefined

    // Reload R12 from context
    emitLoadCtx ctx b2 Reg.R12 allocPtrOffset
    // Return the value that was set
    emitLoadSlot ctx b2 Reg.RAX valSlot
    b2

and private compileNamedPropSetFromValueInRax (ctx: BaselineCtx) (block: int) (objSlot: int) (prop: string) : int =
    let valSlot = allocSlot ctx
    emitStoreSlot ctx block valSlot Reg.RAX

    let nameStr = int64 (Js.Runtime.Heap.get().AllocPermanentStringValue(prop).Bits)

    emitStoreCtx ctx block allocPtrOffset Reg.R12
    match ctx.Builtins.TryGetAddress "obj_set_prop" with
    | Some addr ->
        emitStackCallAddrWithArgs ctx block addr 3 (fun () ->
            emitLoadSlot ctx block Reg.RAX valSlot
            emitPush ctx block Reg.RAX
            emitMovImm64 ctx block Reg.RAX (uint64 nameStr)
            emitPush ctx block Reg.RAX
            emitLoadSlot ctx block Reg.RAX objSlot
            emitPush ctx block Reg.RAX)
    | None ->
        emitMovImm64 ctx block Reg.RAX tagUndefined

    emitLoadCtx ctx block Reg.R12 allocPtrOffset
    emitLoadSlot ctx block Reg.RAX valSlot
    block

and private compileNamedPropGetViaFallbackFromSlot (ctx: BaselineCtx) (block: int) (objSlot: int) (prop: string) : int =
    let nameStr = uint64 (int64 (Js.Runtime.Heap.get().AllocPermanentStringValue(prop).Bits))
    emitStoreCtx ctx block allocPtrOffset Reg.R12
    match ctx.Builtins.TryGetAddress "__fallback_obj_get_by_name" with
    | Some addr ->
        emitStackCallAddrWithArgs ctx block addr 2 (fun () ->
            emitMovImm64 ctx block Reg.RAX nameStr
            emitPush ctx block Reg.RAX
            emitLoadSlot ctx block Reg.RAX objSlot
            emitPush ctx block Reg.RAX)
        emitLoadCtx ctx block Reg.R12 allocPtrOffset
        block
    | None ->
        emitMovImm64 ctx block Reg.RAX tagUndefined
        block

and private tryCompileJsIrNamedReadChainViaFallback
    (ctx: BaselineCtx)
    (block: int)
    (expr: Js.Compile.JsIR.Expr)
    : int option =
    let rec loop (curBlock: int) (e: Js.Compile.JsIR.Expr) : int option =
        match e with
        | EVar name ->
            Some (compileExpr ctx curBlock (HL.Var(src name)))
        | EThis ->
            Some (compileExpr ctx curBlock (HL.Var(src "this")))
        | EGlobalThis ->
            Some (compileExpr ctx curBlock (HL.Builtin("load_global_this", [])))
        | ERead(baseExpr, Named name, _) ->
            match loop curBlock baseExpr with
            | Some b1 ->
                let tmpName = freshJsIrTempName()
                let tmpOff = getOrAllocLocal ctx tmpName
                emitStoreSlot ctx b1 tmpOff Reg.RAX
                Some (compileExpr ctx b1 (HL.Builtin("__fallback_obj_get_by_name", [HL.Var(src tmpName); HL.Lit(HL.LString name)])))
            | None -> None
        | _ -> None
    loop block expr

// ============================================================================
// Dynamic property get/set
// ============================================================================

and compileDynPropGet (ctx: BaselineCtx) (block: int) (obj: HL.Expr) (key: HL.Expr) : int =
    let numericKey =
        match key with
        | HL.Lit(HL.LInt n) when n >= 0L -> Some n
        | HL.Lit(HL.LFloat f) when System.Double.IsFinite(f) && f >= 0.0 && f = System.Math.Truncate(f) -> Some(int64 f)
        | _ -> None
    let staticKey =
        match key with
        | HL.Lit(HL.LString s) -> Some s
        | _ -> None
    match numericKey, staticKey with
    | Some n, _ ->
        let b1 = compileExpr ctx block obj
        let propHash = Js.Runtime.Builtins.hashPropertyName (string n)
        let b1 = emitNullUndefinedCheck ctx b1 (Some propHash)
        let objSlot = allocSlot ctx
        emitStoreSlot ctx b1 objSlot Reg.RAX
        let arrayFastBlock = jitNewBlock ctx.Cfg
        let genericBlock = jitNewBlock ctx.Cfg
        let doneBlock = jitNewBlock ctx.Cfg
        let heapObjBlock = jitNewBlock ctx.Cfg
        let icAddr = int64 (Js.Compile.JsToHL.allocICSlot())
        let propNameVal = Js.Runtime.Heap.get().AllocPermanentStringValue(string n).Bits
        System.Runtime.InteropServices.Marshal.WriteInt32(nativeint icAddr + 72n, propNameVal)

        emitLoadSlot ctx b1 Reg.RDX objSlot
        emitMovRR ctx b1 Reg.RCX Reg.RDX
        emit ctx b1 (andImm32 Reg.RCX 7)
        jitTerm ctx.Cfg b1 (CJcc(Cond.CZero(Reg.RCX), heapObjBlock, genericBlock))

        emitMovRR ctx heapObjBlock Reg.RCX Reg.RDX
        emit ctx heapObjBlock (X64.movImm64 Reg.RAX (uint64 -8L))
        emit ctx heapObjBlock (x64And Reg.RCX Reg.RAX)
        emit ctx heapObjBlock (X64.addRegReg Reg.RCX Reg.R14)
        emit ctx heapObjBlock (movzxRegMemByte Reg.RCX Reg.RCX)
        emit ctx heapObjBlock (X64.subImm32 Reg.RCX 4)
        jitTerm ctx.Cfg heapObjBlock (CJcc(Cond.CZero(Reg.RCX), arrayFastBlock, genericBlock))

        match ctx.Builtins.TryGetAddress "arr_get" with
        | Some addr ->
            emitStoreCtx ctx arrayFastBlock allocPtrOffset Reg.R12
            if blDebugArrayFns then
                emitLoadSlot ctx arrayFastBlock Reg.RAX objSlot
                emitDebugValue ctx arrayFastBlock 101L Reg.RAX
                emitMovImm64 ctx arrayFastBlock Reg.RAX (uint64 ((n <<< 3) ||| 1L))
                emitDebugValue ctx arrayFastBlock 102L Reg.RAX
            emitStackCallAddrWithArgs ctx arrayFastBlock addr 2 (fun () ->
                emitMovImm64 ctx arrayFastBlock Reg.RAX (uint64 ((n <<< 3) ||| 1L))
                emitPush ctx arrayFastBlock Reg.RAX
                emitLoadSlot ctx arrayFastBlock Reg.RAX objSlot
                emitPush ctx arrayFastBlock Reg.RAX)
            emitSignExtendResult ctx arrayFastBlock
            emitLoadCtx ctx arrayFastBlock Reg.R12 allocPtrOffset
            jitTerm ctx.Cfg arrayFastBlock (CJmp doneBlock)
        | None ->
            jitTerm ctx.Cfg arrayFastBlock (CJmp genericBlock)

        let callBlock = jitNewBlock ctx.Cfg
        jitTerm ctx.Cfg genericBlock (CJmp callBlock)
        emitStoreSlot ctx callBlock objSlot Reg.RAX
        emitStoreCtx ctx callBlock allocPtrOffset Reg.R12
        match Js.IR.LowCodeGen.getICSlowPath() with
        | 0L ->
            emitMovImm64 ctx callBlock Reg.RAX tagUndefined
        | addr ->
            emitStackCallAddrWithArgs ctx callBlock addr 3 (fun () ->
                emitMovImm64 ctx callBlock Reg.RAX (uint64 icAddr)
                emitPush ctx callBlock Reg.RAX
                emitMovImm64 ctx callBlock Reg.RAX (uint64 propHash)
                emitPush ctx callBlock Reg.RAX
                emitLoadSlot ctx callBlock Reg.RAX objSlot
                emitPush ctx callBlock Reg.RAX)
            emitSignExtendResult ctx callBlock
        emitLoadCtx ctx callBlock Reg.R12 allocPtrOffset

        let accessorBlock = jitNewBlock ctx.Cfg
        emit ctx callBlock (X64.movRegReg Reg.RDX Reg.RAX)
        emit ctx callBlock (andImm32 Reg.RDX 7)
        emit ctx callBlock (X64.subImm32 Reg.RDX 7)
        jitTerm ctx.Cfg callBlock (CJcc(Cond.CZero Reg.RDX, accessorBlock, doneBlock))

        let fnApplyAddr = Js.IR.LowCodeGen.getFnApply()
        let proxyGetBlock = jitNewBlock ctx.Cfg
        let normalAccessorBlock = jitNewBlock ctx.Cfg
        emitLoadCtx ctx accessorBlock Reg.RDX proxyTargetCtxOffset
        emit ctx accessorBlock (X64.testRegReg Reg.RDX Reg.RDX)
        jitTerm ctx.Cfg accessorBlock (CJcc(Cond.CNotZero Reg.RDX, proxyGetBlock, normalAccessorBlock))

        if fnApplyAddr <> 0L then
            emitMovRR ctx proxyGetBlock Reg.RAX Reg.R12
            let arrHeader = 4L ||| (0x42L <<< 8) ||| (3L <<< 16)
            emit ctx proxyGetBlock (X64.movImm32 Reg.RCX (uint32 arrHeader))
            emit ctx proxyGetBlock (movMemReg32 Reg.RAX Reg.RCX)
            emit ctx proxyGetBlock (X64.movImm32 Reg.RCX 0u)
            emit ctx proxyGetBlock (movMemDisp8Reg32 Reg.RAX 4y Reg.RCX)
            emitLoadCtx ctx proxyGetBlock Reg.RCX proxyTargetCtxOffset
            emit ctx proxyGetBlock (movMemDisp8Reg32 Reg.RAX 8y Reg.RCX)
            emitLoadCtx ctx proxyGetBlock Reg.RCX proxyPropKeyCtxOffset
            emit ctx proxyGetBlock (movMemDisp8Reg32 Reg.RAX 12y Reg.RCX)
            emitLoadCtx ctx proxyGetBlock Reg.RCX proxyReceiverCtxOffset
            emit ctx proxyGetBlock (movMemDisp8Reg32 Reg.RAX 16y Reg.RCX)
            emit ctx proxyGetBlock (subRegReg Reg.RAX Reg.R14)
            emitMovRR ctx proxyGetBlock Reg.RDX Reg.RAX
            emit ctx proxyGetBlock (X64.addImm32 Reg.R12 24)
            emitStoreCtx ctx proxyGetBlock allocPtrOffset Reg.R12
            emitMovImm64 ctx proxyGetBlock Reg.RCX 0UL
            emitStoreCtx ctx proxyGetBlock proxyTargetCtxOffset Reg.RCX
            emitStackCallAddrWithArgs ctx proxyGetBlock fnApplyAddr 3 (fun () ->
                emitPush ctx proxyGetBlock Reg.RDX
                emitLoadCtx ctx proxyGetBlock Reg.RAX accessorThisObjCtxOffset
                emitPush ctx proxyGetBlock Reg.RAX
                emitLoadCtx ctx proxyGetBlock Reg.RAX accessorGetterFnCtxOffset
                emitPush ctx proxyGetBlock Reg.RAX)
            emitSignExtendResult ctx proxyGetBlock
            emitLoadCtx ctx proxyGetBlock Reg.R12 allocPtrOffset
        else
            emitMovImm64 ctx proxyGetBlock Reg.RAX tagUndefined
        jitTerm ctx.Cfg proxyGetBlock (CJmp doneBlock)

        if fnApplyAddr <> 0L then
            emitStoreCtx ctx normalAccessorBlock allocPtrOffset Reg.R12
            emitStackCallAddrWithArgs ctx normalAccessorBlock fnApplyAddr 3 (fun () ->
                emitMovImm64 ctx normalAccessorBlock Reg.RAX tagUndefined
                emitPush ctx normalAccessorBlock Reg.RAX
                emitLoadCtx ctx normalAccessorBlock Reg.RAX accessorThisObjCtxOffset
                emitPush ctx normalAccessorBlock Reg.RAX
                emitLoadCtx ctx normalAccessorBlock Reg.RAX accessorGetterFnCtxOffset
                emitPush ctx normalAccessorBlock Reg.RAX)
            emitSignExtendResult ctx normalAccessorBlock
            emitLoadCtx ctx normalAccessorBlock Reg.R12 allocPtrOffset
        else
            emitMovImm64 ctx normalAccessorBlock Reg.RAX tagUndefined
        jitTerm ctx.Cfg normalAccessorBlock (CJmp doneBlock)
        doneBlock
    | None, Some prop ->
        let useGlobalDynGet =
            match obj with
            | HL.Builtin("load_global_this", []) -> true
            | HL.Var id ->
                let name = identName id
                name = "globalThis" || name = "window" || name = "document"
            | _ -> false
        if useGlobalDynGet then
            let b1 = compileExpr ctx block obj
            let propHash = Js.Runtime.Builtins.hashPropertyName prop
            let b1 = emitNullUndefinedCheck ctx b1 (Some propHash)
            let objSlot = allocSlot ctx
            emitStoreSlot ctx b1 objSlot Reg.RAX
            let keyVal =
                Js.Runtime.Heap.get().AllocPermanentStringValue(prop).Bits
                |> uint32
                |> uint64
                |> int64
            emitStoreCtx ctx b1 allocPtrOffset Reg.R12
            match ctx.Builtins.TryGetAddress "obj_get_by_val" with
            | Some addr ->
                emitStackCallAddrWithArgs ctx b1 addr 2 (fun () ->
                    emitMovImm64 ctx b1 Reg.RAX (uint64 keyVal)
                    emitPush ctx b1 Reg.RAX
                    emitLoadSlot ctx b1 Reg.RAX objSlot
                    emitPush ctx b1 Reg.RAX)
                emitSignExtendResult ctx b1
            | None ->
                emitMovImm64 ctx b1 Reg.RAX tagUndefined
            emitLoadCtx ctx b1 Reg.R12 allocPtrOffset

            let doneBlock = jitNewBlock ctx.Cfg
            let accessorBlock = jitNewBlock ctx.Cfg
            emit ctx b1 (X64.movRegReg Reg.RDX Reg.RAX)
            emit ctx b1 (andImm32 Reg.RDX 7)
            emit ctx b1 (X64.subImm32 Reg.RDX 7)
            jitTerm ctx.Cfg b1 (CJcc(Cond.CZero Reg.RDX, accessorBlock, doneBlock))

            let fnApplyAddr = Js.IR.LowCodeGen.getFnApply()
            let proxyGetBlock = jitNewBlock ctx.Cfg
            let normalAccessorBlock = jitNewBlock ctx.Cfg
            emitLoadCtx ctx accessorBlock Reg.RDX proxyTargetCtxOffset
            emit ctx accessorBlock (X64.testRegReg Reg.RDX Reg.RDX)
            jitTerm ctx.Cfg accessorBlock (CJcc(Cond.CNotZero Reg.RDX, proxyGetBlock, normalAccessorBlock))

            if fnApplyAddr <> 0L then
                emitMovRR ctx proxyGetBlock Reg.RAX Reg.R12
                let arrHeader = 4L ||| (0x42L <<< 8) ||| (3L <<< 16)
                emit ctx proxyGetBlock (X64.movImm32 Reg.RCX (uint32 arrHeader))
                emit ctx proxyGetBlock (movMemReg32 Reg.RAX Reg.RCX)
                emit ctx proxyGetBlock (X64.movImm32 Reg.RCX 0u)
                emit ctx proxyGetBlock (movMemDisp8Reg32 Reg.RAX 4y Reg.RCX)
                emitLoadCtx ctx proxyGetBlock Reg.RCX proxyTargetCtxOffset
                emit ctx proxyGetBlock (movMemDisp8Reg32 Reg.RAX 8y Reg.RCX)
                emitLoadCtx ctx proxyGetBlock Reg.RCX proxyPropKeyCtxOffset
                emit ctx proxyGetBlock (movMemDisp8Reg32 Reg.RAX 12y Reg.RCX)
                emitLoadCtx ctx proxyGetBlock Reg.RCX proxyReceiverCtxOffset
                emit ctx proxyGetBlock (movMemDisp8Reg32 Reg.RAX 16y Reg.RCX)
                emit ctx proxyGetBlock (subRegReg Reg.RAX Reg.R14)
                emitMovRR ctx proxyGetBlock Reg.RDX Reg.RAX
                emit ctx proxyGetBlock (X64.addImm32 Reg.R12 24)
                emitStoreCtx ctx proxyGetBlock allocPtrOffset Reg.R12
                emitMovImm64 ctx proxyGetBlock Reg.RCX 0UL
                emitStoreCtx ctx proxyGetBlock proxyTargetCtxOffset Reg.RCX
                emitStackCallAddrWithArgs ctx proxyGetBlock fnApplyAddr 3 (fun () ->
                    emitPush ctx proxyGetBlock Reg.RDX
                    emitLoadCtx ctx proxyGetBlock Reg.RAX accessorThisObjCtxOffset
                    emitPush ctx proxyGetBlock Reg.RAX
                    emitLoadCtx ctx proxyGetBlock Reg.RAX accessorGetterFnCtxOffset
                    emitPush ctx proxyGetBlock Reg.RAX)
                emitSignExtendResult ctx proxyGetBlock
                emitLoadCtx ctx proxyGetBlock Reg.R12 allocPtrOffset
            else
                emitMovImm64 ctx proxyGetBlock Reg.RAX tagUndefined
            jitTerm ctx.Cfg proxyGetBlock (CJmp doneBlock)

            if fnApplyAddr <> 0L then
                emitStoreCtx ctx normalAccessorBlock allocPtrOffset Reg.R12
                emitStackCallAddrWithArgs ctx normalAccessorBlock fnApplyAddr 3 (fun () ->
                    emitMovImm64 ctx normalAccessorBlock Reg.RAX tagUndefined
                    emitPush ctx normalAccessorBlock Reg.RAX
                    emitLoadCtx ctx normalAccessorBlock Reg.RAX accessorThisObjCtxOffset
                    emitPush ctx normalAccessorBlock Reg.RAX
                    emitLoadCtx ctx normalAccessorBlock Reg.RAX accessorGetterFnCtxOffset
                    emitPush ctx normalAccessorBlock Reg.RAX)
                emitSignExtendResult ctx normalAccessorBlock
                emitLoadCtx ctx normalAccessorBlock Reg.R12 allocPtrOffset
            else
                emitMovImm64 ctx normalAccessorBlock Reg.RAX tagUndefined
            jitTerm ctx.Cfg normalAccessorBlock (CJmp doneBlock)
            doneBlock
        else
            let propHash = Js.Runtime.Builtins.hashPropertyName prop
            let icAddr = int64 (Js.Compile.JsToHL.allocICSlot())
            let propNameVal = Js.Runtime.Heap.get().AllocPermanentStringValue(prop).Bits
            System.Runtime.InteropServices.Marshal.WriteInt32(nativeint icAddr + 72n, propNameVal)
            compileICGet ctx block obj propHash icAddr
    | None, None ->
        let b1 = compileExpr ctx block obj
        let b1 = emitNullUndefinedCheck ctx b1 None
        let objSlot = allocSlot ctx
        emitStoreSlot ctx b1 objSlot Reg.RAX
        let b2 = compileExpr ctx b1 key
        let keySlot = allocSlot ctx
        emitStoreSlot ctx b2 keySlot Reg.RAX
        emitStoreCtx ctx b2 allocPtrOffset Reg.R12
        match ctx.Builtins.TryGetAddress "obj_get_by_val" with
        | Some addr ->
            emitStackCallAddrWithArgs ctx b2 addr 2 (fun () ->
                emitLoadSlot ctx b2 Reg.RAX keySlot
                emitPush ctx b2 Reg.RAX
                emitLoadSlot ctx b2 Reg.RAX objSlot
                emitPush ctx b2 Reg.RAX)
            emitSignExtendResult ctx b2
        | None ->
            emitMovImm64 ctx b2 Reg.RAX tagUndefined
        emitLoadCtx ctx b2 Reg.R12 allocPtrOffset
        b2

and compileDynPropSet (ctx: BaselineCtx) (block: int) (obj: HL.Expr) (key: HL.Expr) (value: HL.Expr) : int =
    let numericKey =
        match key with
        | HL.Lit(HL.LInt n) when n >= 0L -> Some n
        | HL.Lit(HL.LFloat f) when System.Double.IsFinite(f) && f >= 0.0 && f = System.Math.Truncate(f) -> Some(int64 f)
        | _ -> None
    let staticKey =
        match key with
        | HL.Lit(HL.LString s) -> Some s
        | _ -> None
    match numericKey, staticKey with
    | Some n, _ ->
        let b1 = compileExpr ctx block obj
        let objSlot = allocSlot ctx
        emitStoreSlot ctx b1 objSlot Reg.RAX
        let b2 = compileExpr ctx b1 value
        let valSlot = allocSlot ctx
        emitStoreSlot ctx b2 valSlot Reg.RAX
        let arrayFastBlock = jitNewBlock ctx.Cfg
        let genericBlock = jitNewBlock ctx.Cfg
        let doneBlock = jitNewBlock ctx.Cfg
        let heapObjBlock = jitNewBlock ctx.Cfg

        emitLoadSlot ctx b2 Reg.RDX objSlot
        emitMovRR ctx b2 Reg.RCX Reg.RDX
        emit ctx b2 (andImm32 Reg.RCX 7)
        jitTerm ctx.Cfg b2 (CJcc(Cond.CZero(Reg.RCX), heapObjBlock, genericBlock))

        emitMovRR ctx heapObjBlock Reg.RCX Reg.RDX
        emit ctx heapObjBlock (X64.movImm64 Reg.RAX (uint64 -8L))
        emit ctx heapObjBlock (x64And Reg.RCX Reg.RAX)
        emit ctx heapObjBlock (X64.addRegReg Reg.RCX Reg.R14)
        emit ctx heapObjBlock (movzxRegMemByte Reg.RCX Reg.RCX)
        emit ctx heapObjBlock (X64.subImm32 Reg.RCX 4)
        jitTerm ctx.Cfg heapObjBlock (CJcc(Cond.CZero(Reg.RCX), arrayFastBlock, genericBlock))

        match ctx.Builtins.TryGetAddress "arr_set" with
        | Some addr ->
            emitStoreCtx ctx arrayFastBlock allocPtrOffset Reg.R12
            emitStackCallAddrWithArgs ctx arrayFastBlock addr 3 (fun () ->
                emitLoadSlot ctx arrayFastBlock Reg.RAX valSlot
                emitPush ctx arrayFastBlock Reg.RAX
                emitMovImm64 ctx arrayFastBlock Reg.RAX (uint64 ((n <<< 3) ||| 1L))
                emitPush ctx arrayFastBlock Reg.RAX
                emitLoadSlot ctx arrayFastBlock Reg.RAX objSlot
                emitPush ctx arrayFastBlock Reg.RAX)
            emitLoadCtx ctx arrayFastBlock Reg.R12 allocPtrOffset
            emitLoadSlot ctx arrayFastBlock Reg.RAX valSlot
            jitTerm ctx.Cfg arrayFastBlock (CJmp doneBlock)
        | None ->
            jitTerm ctx.Cfg arrayFastBlock (CJmp genericBlock)

        let nameStr = int64 (Js.Runtime.Heap.get().AllocPermanentStringValue(string n).Bits)
        emitStoreCtx ctx genericBlock allocPtrOffset Reg.R12
        match ctx.Builtins.TryGetAddress "obj_set_prop" with
        | Some addr ->
            emitStackCallAddrWithArgs ctx genericBlock addr 3 (fun () ->
                emitLoadSlot ctx genericBlock Reg.RAX valSlot
                emitPush ctx genericBlock Reg.RAX
                emitMovImm64 ctx genericBlock Reg.RAX (uint64 nameStr)
                emitPush ctx genericBlock Reg.RAX
                emitLoadSlot ctx genericBlock Reg.RAX objSlot
                emitPush ctx genericBlock Reg.RAX)
        | None -> ()
        emitLoadCtx ctx genericBlock Reg.R12 allocPtrOffset
        emitLoadSlot ctx genericBlock Reg.RAX valSlot
        jitTerm ctx.Cfg genericBlock (CJmp doneBlock)
        doneBlock
    | None, Some prop ->
        compilePropSet ctx block obj prop value
    | None, None ->
        let b1 = compileExpr ctx block obj
        let objSlot = allocSlot ctx
        emitStoreSlot ctx b1 objSlot Reg.RAX
        let b2 = compileExpr ctx b1 key
        let keySlot = allocSlot ctx
        emitStoreSlot ctx b2 keySlot Reg.RAX
        let b3 = compileExpr ctx b2 value
        let valSlot = allocSlot ctx
        emitStoreSlot ctx b3 valSlot Reg.RAX

        emitStoreCtx ctx b3 allocPtrOffset Reg.R12
        match ctx.Builtins.TryGetAddress "obj_set_by_val" with
        | Some addr ->
            emitStackCallAddrWithArgs ctx b3 addr 3 (fun () ->
                emitLoadSlot ctx b3 Reg.RAX valSlot
                emitPush ctx b3 Reg.RAX
                emitLoadSlot ctx b3 Reg.RAX keySlot
                emitPush ctx b3 Reg.RAX
                emitLoadSlot ctx b3 Reg.RAX objSlot
                emitPush ctx b3 Reg.RAX)
        | None ->
            ()
        emitLoadCtx ctx b3 Reg.R12 allocPtrOffset
        emitLoadSlot ctx b3 Reg.RAX valSlot
        b3

// ============================================================================
// Array/Object creation
// ============================================================================

and compileNewArray (ctx: BaselineCtx) (block: int) (elems: HL.Expr list) : int =
    // Call arr_alloc builtin, then set elements
    let mutable curBlock = block
    match ctx.Builtins.TryGetAddress "arr_alloc" with
    | Some createAddr ->
        // arr_alloc(length) -> array heap ptr
        let len = elems.Length
        emitStoreCtx ctx curBlock allocPtrOffset Reg.R12
        emitStackCallAddrWithArgs ctx curBlock createAddr 1 (fun () ->
            emitMovImm64 ctx curBlock Reg.RAX (smiTag (int64 len))
            emitPush ctx curBlock Reg.RAX)
        emitLoadCtx ctx curBlock Reg.R12 allocPtrOffset
        let arrSlot = allocSlot ctx
        emitStoreSlot ctx curBlock arrSlot Reg.RAX
        for i in 0..elems.Length-1 do
            curBlock <- compileExpr ctx curBlock elems.[i]
            let valSlot = allocSlot ctx
            emitStoreSlot ctx curBlock valSlot Reg.RAX
            emitStoreCtx ctx curBlock allocPtrOffset Reg.R12
            if blDebugArrayFns then
                emitLoadSlot ctx curBlock Reg.RAX arrSlot
                emitDebugValue ctx curBlock 105L Reg.RAX
                emitMovImm64 ctx curBlock Reg.RAX (smiTag (int64 i))
                emitDebugValue ctx curBlock 106L Reg.RAX
                emitLoadSlot ctx curBlock Reg.RAX valSlot
                emitDebugValue ctx curBlock 107L Reg.RAX
            // arr_set(arr, smiTag(i), val)
            match ctx.Builtins.TryGetAddress "arr_set" with
            | Some addr ->
                emitStackCallAddrWithArgs ctx curBlock addr 3 (fun () ->
                    emitLoadSlot ctx curBlock Reg.RAX valSlot
                    emitPush ctx curBlock Reg.RAX
                    emitMovImm64 ctx curBlock Reg.RAX (smiTag (int64 i))
                    emitPush ctx curBlock Reg.RAX
                    emitLoadSlot ctx curBlock Reg.RAX arrSlot
                    emitPush ctx curBlock Reg.RAX)
            | None -> ()
            emitLoadCtx ctx curBlock Reg.R12 allocPtrOffset

        emitLoadSlot ctx curBlock Reg.RAX arrSlot
        curBlock
    | None ->
        emitMovImm64 ctx curBlock Reg.RAX tagUndefined
        curBlock

and compileNewObject (ctx: BaselineCtx) (block: int) (props: (string * HL.Expr) list) : int =
    let mutable curBlock = block
    // Allocate empty object via obj_create_default builtin (1 arg: proto, pass 0 for Object.prototype)
    match ctx.Builtins.TryGetAddress "obj_create_default" with
    | Some createAddr ->
        emitStoreCtx ctx curBlock allocPtrOffset Reg.R12
        // Push 1 arg: proto = 0 (obj_create_default reads Object.prototype from context)
        emitStackCallAddrWithArgs ctx curBlock createAddr 1 (fun () ->
            emitMovImm64 ctx curBlock Reg.RAX 0UL
            emitPush ctx curBlock Reg.RAX)
        emitLoadCtx ctx curBlock Reg.R12 allocPtrOffset
        let objSlot = allocSlot ctx
        emitStoreSlot ctx curBlock objSlot Reg.RAX

        // Set each property
        for (name, value) in props do
            curBlock <- compileExpr ctx curBlock value
            let valSlot = allocSlot ctx
            emitStoreSlot ctx curBlock valSlot Reg.RAX

            emitStoreCtx ctx curBlock allocPtrOffset Reg.R12
            let nameStr = int64 (Js.Runtime.Heap.get().AllocPermanentStringValue(name).Bits)
            // obj_set_prop(obj, nameStr, value) — 3 args
            match ctx.Builtins.TryGetAddress "obj_set_prop" with
            | Some addr ->
                emitStackCallAddrWithArgs ctx curBlock addr 3 (fun () ->
                    emitLoadSlot ctx curBlock Reg.RAX valSlot
                    emitPush ctx curBlock Reg.RAX
                    emitMovImm64 ctx curBlock Reg.RAX (uint64 nameStr)
                    emitPush ctx curBlock Reg.RAX
                    emitLoadSlot ctx curBlock Reg.RAX objSlot
                    emitPush ctx curBlock Reg.RAX)
            | None -> ()
            emitLoadCtx ctx curBlock Reg.R12 allocPtrOffset

        emitLoadSlot ctx curBlock Reg.RAX objSlot
        curBlock
    | None ->
        emitMovImm64 ctx curBlock Reg.RAX tagUndefined
        curBlock

and private compileJsIrNewArrayDirect (ctx: BaselineCtx) (block: int) (mutableLocals: Set<string>) (elems: Js.Compile.JsIR.Expr list) : int =
    let mutable curBlock = block
    let compileElem (b: int) (elem: Js.Compile.JsIR.Expr) =
        match elem with
        | ((ERead(_, Named _, _)) as rhsRead) ->
            match tryCompileJsIrNamedReadChainViaFallback ctx b rhsRead with
            | Some fastBlock -> fastBlock
            | None -> compileJsIrExprDirect ctx b mutableLocals elem
        | _ ->
            compileJsIrExprDirect ctx b mutableLocals elem
    match ctx.Builtins.TryGetAddress "arr_alloc" with
    | Some createAddr ->
        let len = elems.Length
        emitStoreCtx ctx curBlock allocPtrOffset Reg.R12
        emitStackCallAddrWithArgs ctx curBlock createAddr 1 (fun () ->
            emitMovImm64 ctx curBlock Reg.RAX (smiTag (int64 len))
            emitPush ctx curBlock Reg.RAX)
        emitLoadCtx ctx curBlock Reg.R12 allocPtrOffset
        let arrSlot = allocSlot ctx
        emitStoreSlot ctx curBlock arrSlot Reg.RAX

        match ctx.Builtins.TryGetAddress "arr_set" with
        | Some setAddr ->
            for i = 0 to elems.Length - 1 do
                curBlock <- compileElem curBlock elems.[i]
                let valSlot = allocSlot ctx
                emitStoreSlot ctx curBlock valSlot Reg.RAX
                emitStoreCtx ctx curBlock allocPtrOffset Reg.R12
                if blDebugArrayFns then
                    emitLoadSlot ctx curBlock Reg.RAX arrSlot
                    emitDebugValue ctx curBlock 105L Reg.RAX
                    emitMovImm64 ctx curBlock Reg.RAX (smiTag (int64 i))
                    emitDebugValue ctx curBlock 106L Reg.RAX
                    emitLoadSlot ctx curBlock Reg.RAX valSlot
                    emitDebugValue ctx curBlock 107L Reg.RAX
                emitStackCallAddrWithArgs ctx curBlock setAddr 3 (fun () ->
                    emitLoadSlot ctx curBlock Reg.RAX valSlot
                    emitPush ctx curBlock Reg.RAX
                    emitMovImm64 ctx curBlock Reg.RAX (smiTag (int64 i))
                    emitPush ctx curBlock Reg.RAX
                    emitLoadSlot ctx curBlock Reg.RAX arrSlot
                    emitPush ctx curBlock Reg.RAX)
                emitLoadCtx ctx curBlock Reg.R12 allocPtrOffset
        | None -> ()

        emitLoadSlot ctx curBlock Reg.RAX arrSlot
        curBlock
    | None ->
        emitMovImm64 ctx curBlock Reg.RAX tagUndefined
        curBlock

and private compileJsIrNewObjectDirect
    (ctx: BaselineCtx)
    (block: int)
    (mutableLocals: Set<string>)
    (props: (Js.Compile.JsIR.PropertyKey * Js.Compile.JsIR.Expr) list)
    : int =
    let mutable curBlock = block
    let traceObjectProps =
        match blTraceFtIdx with
        | Some traceFtIdx when traceFtIdx = ctx.FtIdx && props.Length >= 10 -> true
        | _ -> false
    match ctx.Builtins.TryGetAddress "obj_create_default" with
    | Some createAddr ->
        emitStoreCtx ctx curBlock allocPtrOffset Reg.R12
        emitStackCallAddrWithArgs ctx curBlock createAddr 1 (fun () ->
            emitMovImm64 ctx curBlock Reg.RAX 0UL
            emitPush ctx curBlock Reg.RAX)
        emitLoadCtx ctx curBlock Reg.R12 allocPtrOffset
        let objSlot = allocSlot ctx
        emitStoreSlot ctx curBlock objSlot Reg.RAX

        for (key, value) in props do
            let blocksBefore = if traceObjectProps then ctx.Cfg.Blocks.Count else 0
            let localsBefore = if traceObjectProps then ctx.Locals.Count else 0
            let pendingBefore = if traceObjectProps then pendingFunctions.Count else 0
            let tempsBefore = if traceObjectProps then jsIrTempAllocCounter else 0
            let valueBlock =
                match value with
                | ((ERead(_, Named _, _)) as rhsRead) ->
                    match tryCompileJsIrNamedReadChainViaFallback ctx curBlock rhsRead with
                    | Some fastBlock -> fastBlock
                    | None -> compileJsIrExprDirect ctx curBlock mutableLocals value
                | _ ->
                    compileJsIrExprDirect ctx curBlock mutableLocals value
            let valTmp = freshJsIrTempName()
            let valTmpOff = getOrAllocLocal ctx valTmp
            emitStoreSlot ctx valueBlock valTmpOff Reg.RAX
            curBlock <-
                match key with
                | Named name ->
                    emitLoadSlot ctx valueBlock Reg.RAX valTmpOff
                    compileNamedPropSetFromValueInRax ctx valueBlock objSlot name
                | Computed keyExpr ->
                    let objTmp = freshJsIrTempName()
                    let objTmpOff = getOrAllocLocal ctx objTmp
                    emitLoadSlot ctx valueBlock Reg.RAX objSlot
                    emitStoreSlot ctx valueBlock objTmpOff Reg.RAX
                    let (bKey, keyHl) = compileJsIrExprToTempLocal ctx valueBlock mutableLocals keyExpr
                    compileDynPropSet ctx bKey (HL.Var(src objTmp)) keyHl (HL.Var(src valTmp))
                | Private pid ->
                    let objTmp = freshJsIrTempName()
                    let objTmpOff = getOrAllocLocal ctx objTmp
                    emitLoadSlot ctx valueBlock Reg.RAX objSlot
                    emitStoreSlot ctx valueBlock objTmpOff Reg.RAX
                    compileDynPropSet
                        ctx
                        valueBlock
                        (HL.Var(src objTmp))
                        (HL.Lit(HL.LFloat(float pid)))
                        (HL.Var(src valTmp))
            if traceObjectProps then
                eprintfn "[baseline-jsir-object-prop] ft=%d name=%s shape=%s dBlocks=%d dLocals=%d dPending=%d dTemps=%d"
                    ctx.FtIdx
                    (match key with | Named name -> name | Computed _ -> "[computed]" | Private pid -> sprintf "[#%d]" pid)
                    (Js.Compile.JsIR.Pretty.exprShape 10 value)
                    (ctx.Cfg.Blocks.Count - blocksBefore)
                    (ctx.Locals.Count - localsBefore)
                    (pendingFunctions.Count - pendingBefore)
                    (jsIrTempAllocCounter - tempsBefore)

        emitLoadSlot ctx curBlock Reg.RAX objSlot
        curBlock
    | None ->
        emitMovImm64 ctx curBlock Reg.RAX tagUndefined
        curBlock

// ============================================================================
// Function calls (JsCall convention)
// ============================================================================

and compileCall (ctx: BaselineCtx) (block: int) (func: HL.Expr) (args: HL.Expr list) : int =
    let profileStart =
        if blProfileMainOnly && ctx.IsMainEntry then
            System.Diagnostics.Stopwatch.GetTimestamp()
        else 0L
    let mutable curBlock = block
    let debugTagBase =
        match ctx.FtIdx with
        | 1567 -> 1567000
        | 1568 -> 1568000
        | 1572 -> 1572000
        | 13077 -> 1307700
        | 1576 -> 1576000
        | 1904 -> 1904000
        | _ -> 0
    let debugCallId =
        if debugTagBase <> 0 then
            ctx.DebugCallSeq <- ctx.DebugCallSeq + 1
            ctx.DebugCallSeq
        else
            0
    // In HL.Call, args[0] is always 'this', args[1..] are actual arguments.
    // JS-callable values always receive the function object as the first logical arg
    // slot in the JsCall frame, even when they don't capture user variables.
    let argSlots = ResizeArray<int>()
    for arg in args do
        curBlock <- compileExpr ctx curBlock arg
        let s = allocSlot ctx
        emitStoreSlot ctx curBlock s Reg.RAX
        argSlots.Add(s)

    // Evaluate function expression
    curBlock <- compileExpr ctx curBlock func
    let funcSlot = allocSlot ctx
    emitStoreSlot ctx curBlock funcSlot Reg.RAX

    let actualArgCount = max 0 (args.Length - 1)

    // Load function and classify it before building the call frame.
    emitLoadSlot ctx curBlock Reg.RAX funcSlot
    let callBlock = jitNewBlock ctx.Cfg
    let skipNotHeapBlock = jitNewBlock ctx.Cfg
    let skipNotFunctionBlock = jitNewBlock ctx.Cfg
    let skipNoCodeBlock = jitNewBlock ctx.Cfg
    let joinBlock = jitNewBlock ctx.Cfg
    let codePtrSlot = allocSlot ctx
    let funcIdxSlot = allocSlot ctx
    let emitSkipBlock (blockId: int) (reasonCode: uint64) (emitAux: unit -> unit) =
        let teAddr = Js.IR.LowCodeGen.getTypeErrorThrow()
        if teAddr <> 0L then
            emitStoreCtx ctx blockId allocPtrOffset Reg.R12
            let diagReasonAddr = uint64 (int64 Js.IR.LowCodeGen.typeErrorDiagBuf + 16L)
            let diagAuxAddr = uint64 (int64 Js.IR.LowCodeGen.typeErrorDiagBuf + 24L)
            emitMovImm64 ctx blockId Reg.RDX diagReasonAddr
            emitMovImm64 ctx blockId Reg.RCX reasonCode
            emit ctx blockId (movMemReg Reg.RDX Reg.RCX)
            emitMovImm64 ctx blockId Reg.RDX diagAuxAddr
            emitAux()
            emit ctx blockId (movMemReg Reg.RDX Reg.RCX)
            if blDebugCallSkip then
                emitLoadSlot ctx blockId Reg.RAX funcSlot
                emitDebugValue ctx blockId 1201L Reg.RAX
                if argSlots.Count > 0 then
                    emitLoadSlot ctx blockId Reg.RAX argSlots.[0]
                    emitDebugValue ctx blockId 1202L Reg.RAX
                if argSlots.Count > 1 then
                    emitLoadSlot ctx blockId Reg.RAX argSlots.[1]
                    emitDebugValue ctx blockId 1203L Reg.RAX
            if debugCallId <> 0 then
                emitMovImm64 ctx blockId Reg.RAX (smiTag (int64 debugCallId))
                emitDebugValue ctx blockId (int64 debugTagBase) Reg.RAX
                emitLoadSlot ctx blockId Reg.RAX funcSlot
                emitDebugValue ctx blockId (int64 (debugTagBase + 1 + debugCallId * 10)) Reg.RAX
                if argSlots.Count > 0 then
                    emitLoadSlot ctx blockId Reg.RAX argSlots.[0]
                    emitDebugValue ctx blockId (int64 (debugTagBase + 2 + debugCallId * 10)) Reg.RAX
                if argSlots.Count > 1 then
                    emitLoadSlot ctx blockId Reg.RAX argSlots.[1]
                    emitDebugValue ctx blockId (int64 (debugTagBase + 3 + debugCallId * 10)) Reg.RAX
            emitStackCallAddrWithArgs ctx blockId teAddr 1 (fun () ->
                emitLoadSlot ctx blockId Reg.RAX funcSlot
                emitPush ctx blockId Reg.RAX)
            emitLoadCtx ctx blockId Reg.R12 allocPtrOffset
        emitMovImm64 ctx blockId Reg.RAX tagUndefined
        jitTerm ctx.Cfg blockId (CJmp joinBlock)
    emitMovRR ctx curBlock Reg.RCX Reg.RAX
    emit ctx curBlock (andImm32 Reg.RCX 7)
    jitTerm ctx.Cfg curBlock (CJcc(Cond.CNotZero(Reg.RCX), skipNotHeapBlock, callBlock))
    emitSkipBlock skipNotHeapBlock 102UL (fun () ->
        emitLoadSlot ctx skipNotHeapBlock Reg.RCX funcSlot)

    // Call block: function IS a heap pointer, resolve forwarding pointers before
    // checking the closure heap tag or reading funcIdx/code.
    let fwdCheckBlock = jitNewBlock ctx.Cfg
    let fwdFollowBlock = jitNewBlock ctx.Cfg
    let funcOkBlock = jitNewBlock ctx.Cfg
    emitLoadSlot ctx callBlock Reg.RAX funcSlot
    emitMovRR ctx callBlock Reg.RCX Reg.RAX
    emit ctx callBlock (X64.movImm64 Reg.RDX (uint64 -8L))
    emit ctx callBlock (x64And Reg.RCX Reg.RDX)
    emit ctx callBlock (X64.addRegReg Reg.RCX Reg.R14)
    jitTerm ctx.Cfg callBlock (CJmp fwdCheckBlock)
    emit ctx fwdCheckBlock (movzxRegMemByte Reg.RDX Reg.RCX)  // RDX = HeapTag byte
    emit ctx fwdCheckBlock (X64.subImm32 Reg.RDX 7)
    jitTerm ctx.Cfg fwdCheckBlock (CJcc(Cond.CZero(Reg.RDX), fwdFollowBlock, funcOkBlock))
    emit ctx fwdFollowBlock (mov32RegMemDisp32 Reg.RAX Reg.RCX 4)
    emitStoreSlot ctx fwdFollowBlock funcSlot Reg.RAX
    emitMovRR ctx fwdFollowBlock Reg.RCX Reg.RAX
    emit ctx fwdFollowBlock (X64.movImm64 Reg.RDX (uint64 -8L))
    emit ctx fwdFollowBlock (x64And Reg.RCX Reg.RDX)
    emit ctx fwdFollowBlock (X64.addRegReg Reg.RCX Reg.R14)
    jitTerm ctx.Cfg fwdFollowBlock (CJmp fwdCheckBlock)
    emit ctx funcOkBlock (movzxRegMemByte Reg.RDX Reg.RCX)  // RDX = HeapTag byte
    emit ctx funcOkBlock (X64.subImm32 Reg.RDX 3)     // HeapTag.Function = 3
    let callClassBlock = jitNewBlock ctx.Cfg
    jitTerm ctx.Cfg funcOkBlock (CJcc(Cond.CNotZero(Reg.RDX), skipNotFunctionBlock, callClassBlock))
    emitSkipBlock skipNotFunctionBlock 103UL (fun () ->
        emitLoadSlot ctx skipNotFunctionBlock Reg.RCX funcSlot)
    let needsEnvBlock = jitNewBlock ctx.Cfg
    // Re-derive heap address and compute code pointer.
    emitLoadSlot ctx callClassBlock Reg.RAX funcSlot
    emitMovRR ctx callClassBlock Reg.RCX Reg.RAX
    emit ctx callClassBlock (X64.movImm64 Reg.RDX (uint64 -8L))
    emit ctx callClassBlock (x64And Reg.RCX Reg.RDX)
    emit ctx callClassBlock (X64.addRegReg Reg.RCX Reg.R14)
    emit ctx callClassBlock (mov32RegMemDisp32 Reg.RAX Reg.RCX 4)
    emitStoreSlot ctx callClassBlock funcIdxSlot Reg.RAX
    emit ctx callClassBlock (X64.movImm64 Reg.RDX (uint64 -8L))
    emit ctx callClassBlock (x64And Reg.RAX Reg.RDX)
    emitMovImm64 ctx callClassBlock Reg.RDX (uint64 (int64 (Js.Runtime.FuncTable.baseAddress())))
    emit ctx callClassBlock (X64.addRegReg Reg.RAX Reg.RDX)
    emit ctx callClassBlock (movRegMem Reg.RAX Reg.RAX)
    emitStoreSlot ctx callClassBlock codePtrSlot Reg.RAX
    emit ctx callClassBlock (X64.testRegReg Reg.RAX Reg.RAX)
    jitTerm ctx.Cfg callClassBlock (CJcc(Cond.CZero(Reg.RAX), skipNoCodeBlock, needsEnvBlock))
    emitSkipBlock skipNoCodeBlock 104UL (fun () ->
        emitLoadSlot ctx skipNoCodeBlock Reg.RCX funcIdxSlot)
    let emitCallFrame (blockId: int) =
        let pushedSlots = actualArgCount + 3
        let needPad = (pushedSlots % 2) <> 0
        // Pad before materializing the JsCall frame so callee slot offsets remain stable.
        if needPad then
            emit ctx blockId (X64.subImm32 Reg.RSP 8)
        // Push actual args in reverse (skip args[0] which is thisArg)
        for i = argSlots.Count - 1 downto 1 do
            emitLoadSlot ctx blockId Reg.RAX argSlots.[i]
            emitPush ctx blockId Reg.RAX
        emitLoadSlot ctx blockId Reg.RAX funcSlot
        emitPush ctx blockId Reg.RAX
        let argCount = actualArgCount + 1
        emitMovImm64 ctx blockId Reg.RAX (uint64 argCount)
        emitPush ctx blockId Reg.RAX
        if argSlots.Count > 0 then
            emitLoadSlot ctx blockId Reg.RAX argSlots.[0]
            emitPush ctx blockId Reg.RAX
        else
            emitMovImm64 ctx blockId Reg.RAX tagUndefined
            emitPush ctx blockId Reg.RAX
        emitStoreCtx ctx blockId allocPtrOffset Reg.R12
        emitLoadSlot ctx blockId Reg.RAX codePtrSlot
        emit ctx blockId (X64.callReg Reg.RAX)
        let cleanup = pushedSlots * 8 + (if needPad then 8 else 0)
        if cleanup > 0 then
            emit ctx blockId (X64.addImm32 Reg.RSP cleanup)
        emitStoreCtx ctx blockId allocPtrOffset Reg.R12
        jitTerm ctx.Cfg blockId (CJmp joinBlock)

    emitCallFrame needsEnvBlock

    // Join: result in RAX
    let curBlock = joinBlock

    // Result in RAX
    if profileStart <> 0L then
        addCompileHelperProfile "Call" (System.Diagnostics.Stopwatch.GetTimestamp() - profileStart)
    curBlock

// ============================================================================
// Builtin calls
// ============================================================================

and compileBuiltin (ctx: BaselineCtx) (block: int) (name: string) (args: HL.Expr list) : int =
    let compileGenericBuiltinCall (targetName: string) (targetArgs: HL.Expr list) : int =
        let mutable curBlock = block
        let argSlots = ResizeArray<int>()
        for arg in targetArgs do
            curBlock <- compileExpr ctx curBlock arg
            let s = allocSlot ctx
            emitStoreSlot ctx curBlock s Reg.RAX
            argSlots.Add(s)

        emitStoreCtx ctx curBlock allocPtrOffset Reg.R12

        if blDebugArrayFns && targetName = "arr_set" && argSlots.Count = 3 then
            emitLoadSlot ctx curBlock Reg.RAX argSlots.[0]
            emitDebugValue ctx curBlock 108L Reg.RAX
            emitLoadSlot ctx curBlock Reg.RAX argSlots.[1]
            emitDebugValue ctx curBlock 109L Reg.RAX
            emitLoadSlot ctx curBlock Reg.RAX argSlots.[2]
            emitDebugValue ctx curBlock 110L Reg.RAX
        match ctx.Builtins.TryGetAddress targetName with
        | Some addr ->
            emitStoreCtx ctx curBlock allocPtrOffset Reg.R12
            if blTrace then
                eprintfn "[bl-builtin] CALL %s addr=0x%X args=%d" targetName addr argSlots.Count
            emitStackCallAddrWithArgs ctx curBlock addr argSlots.Count (fun () ->
                for i = argSlots.Count - 1 downto 0 do
                    emitLoadSlot ctx curBlock Reg.RAX argSlots.[i]
                    emitPush ctx curBlock Reg.RAX)
        | None ->
            eprintfn "[baseline] WARNING: unknown builtin '%s'" targetName
            emitMovImm64 ctx curBlock Reg.RAX tagUndefined

        emitSignExtendResult ctx curBlock
        emitLoadCtx ctx curBlock Reg.R12 allocPtrOffset
        curBlock

    match name with
    | "js_instanceof" when args.Length = 2 ->
        let globalThisExpr = HL.Builtin("load_global_this", [])
        let helperExpr = HL.Builtin("obj_get_by_name", [globalThisExpr; HL.Lit(HL.LString "__js_instanceof")])
        compileCall ctx block helperExpr [globalThisExpr; args.[0]; args.[1]]
    | "js_in" when args.Length = 2 ->
        let keyTmp = gen "jsInKey"
        let missing = int64 (Js.Value.Tagged.mkSmi -1)
        compileExpr ctx block (
            HL.Let(
                [keyTmp],
                HL.Builtin("to_string", [args.[0]]),
                HL.JsOp(
                    JsStrictNe,
                    [
                        HL.Builtin("obj_get_prop_flags", [args.[1]; HL.Var keyTmp])
                        HL.Const missing
                    ])))
    | "obj_delete_by_name" when args.Length = 2 ->
        let globalThisExpr = HL.Builtin("load_global_this", [])
        let helperExpr = HL.Builtin("obj_get_by_name", [globalThisExpr; HL.Lit(HL.LString "__obj_delete_by_name")])
        compileCall ctx block helperExpr [globalThisExpr; args.[0]; args.[1]]
    | "obj_delete_by_key" when args.Length = 2 ->
        let globalThisExpr = HL.Builtin("load_global_this", [])
        let helperExpr = HL.Builtin("obj_get_by_name", [globalThisExpr; HL.Lit(HL.LString "__obj_delete_by_key")])
        compileCall ctx block helperExpr [globalThisExpr; args.[0]; args.[1]]
    | "obj_get_by_name" when args.Length = 2 ->
        match args.[1] with
        | HL.Lit(HL.LInt keyBits) ->
            let keyVal = Js.Value.Tagged.JsValue.FromBits(int32 keyBits)
            if keyVal.IsString then
                let prop = Js.Runtime.LegacyManagedRuntime.valueToString keyVal
                let propHash = Js.Runtime.Builtins.hashPropertyName prop
                let icAddr = int64 (Js.Compile.JsToHL.allocICSlot())
                System.Runtime.InteropServices.Marshal.WriteInt32(nativeint icAddr + 72n, int32 keyBits)
                compileICGet ctx block args.[0] propHash icAddr
            else
                compileGenericBuiltinCall "obj_get_by_name" args
        | _ ->
            compileGenericBuiltinCall "obj_get_by_name" args
    | "load_global_this" ->
        // Load globalThis from context field 136 (32-bit load, zero-extends)
        let disp = globalThisOffset - contextSize
        emit ctx block (mov32RegMemDisp32 Reg.RAX Reg.R14 disp)
        block
    | "js_arg_count" ->
        // Load argCount from JsCall frame: [RBP+24]
        emitLoadSlot ctx block Reg.RAX 24
        // If in closure, subtract 1 for env param
        if ctx.IsInsideClosure then
            emit ctx block (X64.subImm32 Reg.RAX 1)
        block
    | "js_args_base" ->
        // Args base pointer: RBP+32 (or RBP+40 if closure)
        emitMovRR ctx block Reg.RAX Reg.RBP
        if ctx.IsInsideClosure then
            emit ctx block (X64.addImm32 Reg.RAX 40)  // skip env slot
        else
            emit ctx block (X64.addImm32 Reg.RAX 32)
        block
    | "AllocPtr" ->
        emitMovRR ctx block Reg.RAX Reg.R12
        block
    | "AllocPtrSet" when args.Length = 1 ->
        let b1 = compileExpr ctx block args.[0]
        emitMovRR ctx b1 Reg.R12 Reg.RAX
        // Also write R12 to context so callers that reload from context
        // (e.g. after builtin calls) see the updated allocPtr.
        emitStoreCtx ctx b1 allocPtrOffset Reg.R12
        b1
    | "HeapBase" ->
        emitMovRR ctx block Reg.RAX Reg.R14
        block
    | "CtxPtr" ->
        // Context is at R14 - contextSize
        emitMovRR ctx block Reg.RAX Reg.R14
        emit ctx block (X64.subImm32 Reg.RAX contextSize)
        block
    | "invoke_accessor_getter" ->
        // Check ProxyTarget — if non-zero, this is a proxy dispatch (get/has trap)
        let fnApplyAddr2 = Js.IR.LowCodeGen.getFnApply()
        if fnApplyAddr2 <> 0L then
            let proxyBlock2 = jitNewBlock ctx.Cfg
            let normalBlock2 = jitNewBlock ctx.Cfg
            let doneBlock2 = jitNewBlock ctx.Cfg
            emitLoadCtx ctx block Reg.RDX proxyTargetCtxOffset
            emit ctx block (X64.testRegReg Reg.RDX Reg.RDX)
            jitTerm ctx.Cfg block (CJcc(Cond.CNotZero Reg.RDX, proxyBlock2, normalBlock2))

            // Proxy path: build args array [target, propKey, receiver] and call trap
            emitMovRR ctx proxyBlock2 Reg.RAX Reg.R12
            let arrHeader2 = 4L ||| (0x42L <<< 8) ||| (3L <<< 16)
            emit ctx proxyBlock2 (X64.movImm32 Reg.RCX (uint32 arrHeader2))
            emit ctx proxyBlock2 (movMemReg32 Reg.RAX Reg.RCX)
            emit ctx proxyBlock2 (X64.movImm32 Reg.RCX 0u)
            emit ctx proxyBlock2 (movMemDisp8Reg32 Reg.RAX 4y Reg.RCX)
            emitLoadCtx ctx proxyBlock2 Reg.RCX proxyTargetCtxOffset
            emit ctx proxyBlock2 (movMemDisp8Reg32 Reg.RAX 8y Reg.RCX)
            emitLoadCtx ctx proxyBlock2 Reg.RCX proxyPropKeyCtxOffset
            emit ctx proxyBlock2 (movMemDisp8Reg32 Reg.RAX 12y Reg.RCX)
            emitLoadCtx ctx proxyBlock2 Reg.RCX proxyReceiverCtxOffset
            emit ctx proxyBlock2 (movMemDisp8Reg32 Reg.RAX 16y Reg.RCX)
            emit ctx proxyBlock2 (subRegReg Reg.RAX Reg.R14)
            emitMovRR ctx proxyBlock2 Reg.RDX Reg.RAX
            emit ctx proxyBlock2 (X64.addImm32 Reg.R12 24)
            emitStoreCtx ctx proxyBlock2 allocPtrOffset Reg.R12
            emitMovImm64 ctx proxyBlock2 Reg.RCX 0UL
            emitStoreCtx ctx proxyBlock2 proxyTargetCtxOffset Reg.RCX
            emitStackCallAddrWithArgs ctx proxyBlock2 fnApplyAddr2 3 (fun () ->
                emitPush ctx proxyBlock2 Reg.RDX
                emitLoadCtx ctx proxyBlock2 Reg.RAX accessorThisObjCtxOffset
                emitPush ctx proxyBlock2 Reg.RAX
                emitLoadCtx ctx proxyBlock2 Reg.RAX accessorGetterFnCtxOffset
                emitPush ctx proxyBlock2 Reg.RAX)
            emitSignExtendResult ctx proxyBlock2
            emitLoadCtx ctx proxyBlock2 Reg.R12 allocPtrOffset
            jitTerm ctx.Cfg proxyBlock2 (CJmp doneBlock2)

            // Normal accessor path: call fn_apply(getterFn, thisObj, undefined)
            emitStoreCtx ctx normalBlock2 allocPtrOffset Reg.R12
            emitStackCallAddrWithArgs ctx normalBlock2 fnApplyAddr2 3 (fun () ->
                emitMovImm64 ctx normalBlock2 Reg.RAX tagUndefined
                emitPush ctx normalBlock2 Reg.RAX
                emitLoadCtx ctx normalBlock2 Reg.RAX accessorThisObjCtxOffset
                emitPush ctx normalBlock2 Reg.RAX
                emitLoadCtx ctx normalBlock2 Reg.RAX accessorGetterFnCtxOffset
                emitPush ctx normalBlock2 Reg.RAX)
            emitLoadCtx ctx normalBlock2 Reg.R12 allocPtrOffset
            jitTerm ctx.Cfg normalBlock2 (CJmp doneBlock2)

            doneBlock2
        else
            emitMovImm64 ctx block Reg.RAX tagUndefined
            block
    | "__fallback_obj_get_by_name" ->
        compileGenericBuiltinCall "obj_get_by_name" args
    | _ ->
        compileGenericBuiltinCall name args

// ============================================================================
// Intrinsics
// ============================================================================

and compileIntrinsic (ctx: BaselineCtx) (block: int) (intr: Intrinsic) (args: HL.Expr list) : int =
    // For baseline, most intrinsics can be compiled as builtin calls
    // or simple inline code
    match intr with
    | FloatFromInt when args.Length = 1 ->
        let b1 = compileExpr ctx block args.[0]
        // cvtsi2sd xmm0, rax; movq rax, xmm0
        emit ctx b1 [| 0xF2uy; 0x48uy; 0x0Fuy; 0x2Auy; 0xC0uy |]  // cvtsi2sd xmm0, rax
        emit ctx b1 [| 0x66uy; 0x48uy; 0x0Fuy; 0x7Euy; 0xC0uy |]  // movq rax, xmm0
        b1
    | FloatAdd | FloatSub | FloatMul | FloatDiv when args.Length = 2 ->
        let b1 = compileExpr ctx block args.[0]
        emitPush ctx b1 Reg.RAX
        let b2 = compileExpr ctx b1 args.[1]
        // xmm1 = b, xmm0 = a
        emit ctx b2 [| 0x66uy; 0x48uy; 0x0Fuy; 0x6Euy; 0xC8uy |]  // movq xmm1, rax
        emitPop ctx b2 Reg.RAX
        emit ctx b2 [| 0x66uy; 0x48uy; 0x0Fuy; 0x6Euy; 0xC0uy |]  // movq xmm0, rax
        let opByte = match intr with
                     | FloatAdd -> 0x58uy | FloatSub -> 0x5Cuy
                     | FloatMul -> 0x59uy | FloatDiv -> 0x5Euy
                     | _ -> 0x58uy
        emit ctx b2 [| 0xF2uy; 0x0Fuy; opByte; 0xC1uy |]  // xxxsd xmm0, xmm1
        emit ctx b2 [| 0x66uy; 0x48uy; 0x0Fuy; 0x7Euy; 0xC0uy |]  // movq rax, xmm0
        b2
    | FloatToInt when args.Length = 1 ->
        let b1 = compileExpr ctx block args.[0]
        emit ctx b1 [| 0x66uy; 0x48uy; 0x0Fuy; 0x6Euy; 0xC0uy |]  // movq xmm0, rax
        emit ctx b1 [| 0xF2uy; 0x48uy; 0x0Fuy; 0x2Cuy; 0xC0uy |]  // cvttsd2si rax, xmm0
        b1
    | _ ->
        // For other intrinsics, just evaluate args and return undefined
        let mutable curBlock = block
        for a in args do
            curBlock <- compileExpr ctx curBlock a
        emitMovImm64 ctx curBlock Reg.RAX tagUndefined
        curBlock

// ============================================================================
// LetRec (function definitions)
// ============================================================================

and compileLetRec (ctx: BaselineCtx) (block: int) (bindings: (Ident * Ident list * Ident option * HL.Expr) list) (body: HL.Expr) : int =
    let profileStart =
        if blProfileMainOnly && ctx.IsMainEntry then
            System.Diagnostics.Stopwatch.GetTimestamp()
        else 0L
    let mutable curBlock = block
    let funcNames = bindings |> Seq.map (fun (bindingName, _, _, _) -> identName bindingName) |> Set.ofSeq
    let availableCaptures = getAvailableCapturesSet ctx

    // Pre-allocate locals for ALL binding names before analyzing any captures.
    // This ensures mutually recursive functions in the same LetRec group can
    // capture each other (e.g., isFunction referencing baseGetTag).
    for (name, _, _, _) in bindings do
        let funcName = identName name
        let off = getOrAllocLocal ctx funcName
        // Box LetRec names at definition site if they'll be captured.
        // LetRec bypasses the Let handler which does this for Let-bound vars.
        // Without this, a closure in a dead branch marks BoxedVars at compile
        // time but the boxing code never runs → live-path reads through a
        // non-existent box pointer → undefined.
        if ctx.NeedsBoxing.Contains(funcName) && not (ctx.BoxedVars.Contains(funcName)) then
            emitBoxVar ctx curBlock off
            ctx.BoxedVars.Add(funcName) |> ignore

    // For each function binding, create a closure and bind it
    for (name, parms, rest, funcBody) in bindings do
        let funcName = identName name
        // Analyze free variables
        let paramSet = parms |> List.map identName |> Set.ofList
        let restSet = match rest with Some r -> Set.singleton (identName r) | None -> Set.empty
        let boundInBody = Set.unionMany [funcNames; paramSet; restSet]
        let captures = collectDirectCapturesWithInterest availableCaptures boundInBody funcBody |> Set.toList
        let captureNames = captures
        // Register a FuncTable slot for this function
        let ftIdx = Js.Runtime.FuncTable.allocSlot()

        // Box any locals that are captured (if not already boxed)
        // Must do this BEFORE allocating the closure since boxing advances R12
        let captCount = captureNames.Length
        for capName in captureNames do
            match ctx.CaptureIndices.TryGetValue(capName) with
            | true, _ -> ()  // already a box ptr from our own closure
            | false, _ ->
                match ctx.Locals.TryGetValue(capName) with
                | true, localOff ->
                    if not (ctx.BoxedVars.Contains(capName)) then
                        emitBoxVar ctx curBlock localOff
                        ctx.BoxedVars.Add(capName) |> ignore
                | false, _ -> ()

        // Allocate closure on heap matching ClosureLayout:
        // [header:4 | funcIdx:4 | companion:4 | name:4 | captures:4*N]
        // HeapTag.Function = 3, magic = 0x42
        let slotCount = 3 + captCount  // funcIdx + companion + name + captures
        let closureSize = (16 + captCount * 4 + 7) &&& ~~~7
        let closureSize = max closureSize 16

        // Compute companion value: Smi-encoded parameter count
        // parms includes 'this' as first element; user-visible length excludes it
        let paramCount = max 0 (List.length parms - 1)
        let companionSmi = int32 ((paramCount <<< 3) ||| 1)
        // Compute name value: allocate permanent string
        let rawFuncName = identName name
        let nameVal =
            if rawFuncName.StartsWith("baseline_lambda_") || rawFuncName = "" then 3  // undefined for anonymous
            else int32 (Js.Runtime.Heap.get().AllocPermanentStringValue(rawFuncName).Bits)

        // Save alloc ptr as closure base
        emitMovRR ctx curBlock Reg.RCX Reg.R12
        // Write header: [tag=3:8 | magic=0x42:8 | slotCount:16]
        let header = 0x03L ||| (0x42L <<< 8) ||| (int64 slotCount <<< 16)
        emit ctx curBlock (X64.movImm32 Reg.RAX (uint32 header))
        emit ctx curBlock (movMemReg32 Reg.R12 Reg.RAX)
        // Write funcIdx at offset 4 (as Smi: (ftIdx << 3) | 1)
        let funcIdxSmi = int32 ((ftIdx <<< 3) ||| 1)
        emit ctx curBlock (X64.movImm32 Reg.RAX (uint32 funcIdxSmi))
        emit ctx curBlock (movMemDisp8Reg32 Reg.R12 4y Reg.RAX)
        // Write companion at offset 8 (Smi-encoded param count)
        emit ctx curBlock (X64.movImm32 Reg.RAX (uint32 companionSmi))
        emit ctx curBlock (movMemDisp8Reg32 Reg.R12 8y Reg.RAX)
        // Write name at offset 12
        emit ctx curBlock (X64.movImm32 Reg.RAX (uint32 nameVal))
        emit ctx curBlock (movMemDisp8Reg32 Reg.R12 12y Reg.RAX)

        // Write captures at offset 16+ (4 bytes each, all are box pointers)
        for i in 0..captCount-1 do
            let capName = captureNames.[i]
            let off = 16 + i * 4
            // Load box pointer for this captured variable
            match ctx.CaptureIndices.TryGetValue(capName) with
            | true, captIdx ->
                // Load box ptr from our own closure env (already a box ptr)
                emitPush ctx curBlock Reg.RCX  // save closure base
                emitLoadSlot ctx curBlock Reg.RDX 32  // our closure
                emit ctx curBlock (X64.movImm64 Reg.RAX (uint64 -8L))
                emit ctx curBlock (x64And Reg.RDX Reg.RAX)
                emit ctx curBlock (X64.addRegReg Reg.RDX Reg.R14)
                let coff = 16 + captIdx * 4
                emit ctx curBlock (mov32RegMemDisp32 Reg.RAX Reg.RDX coff)
                emitPop ctx curBlock Reg.RCX
            | false, _ ->
                match ctx.Locals.TryGetValue(capName) with
                | true, localOff ->
                    // Local is boxed — load the box ptr (not the value)
                    emitLoadSlot ctx curBlock Reg.RAX localOff
                | false, _ ->
                    emitMovImm64 ctx curBlock Reg.RAX tagUndefined
            // Store box ptr to closure capture slot (32-bit compressed pointer)
            if off <= 127 then
                emit ctx curBlock (movMemDisp8Reg32 Reg.R12 (int8 off) Reg.RAX)
            else
                emit ctx curBlock (movMemDisp32Reg32 Reg.R12 off Reg.RAX)

        // Bump alloc ptr
        emit ctx curBlock (X64.addImm32 Reg.R12 closureSize)

        // Result = RCX - R14 (compressed heap ptr)
        emit ctx curBlock (X64.movRegReg Reg.RAX Reg.RCX)
        emit ctx curBlock (x64Sub Reg.RAX Reg.R14)

        // Store closure to local variable
        let localOff = getOrAllocLocal ctx funcName
        if ctx.BoxedVars.Contains(funcName) then
            // Function name was boxed (self-referencing LetRec) — write through box
            emitBoxWrite ctx curBlock localOff
        else
            emitStoreSlot ctx curBlock localOff Reg.RAX

        // Register this function for compilation (store its body info)
        // The actual code will be compiled separately and FuncTable patched
        registerBaselineFunction ctx funcName ftIdx parms rest funcBody captureNames

    let result = compileExpr ctx curBlock body
    if profileStart <> 0L then
        addCompileHelperProfile "LetRec" (System.Diagnostics.Stopwatch.GetTimestamp() - profileStart)
    result

and compileLambda (ctx: BaselineCtx) (block: int) (parms: Ident list) (rest: Ident option) (body: HL.Expr) : int =
    let profileStart =
        if blProfileMainOnly && ctx.IsMainEntry then
            System.Diagnostics.Stopwatch.GetTimestamp()
        else 0L
    // Same as LetRec but without binding to a name
    lambdaCounter <- lambdaCounter + 1
    let funcName = sprintf "baseline_lambda_%d" lambdaCounter
    let availableCaptures = getAvailableCapturesSet ctx
    let paramSet = parms |> List.map identName |> Set.ofList
    let restSet = match rest with Some r -> Set.singleton (identName r) | None -> Set.empty
    let boundInBody = Set.union paramSet restSet
    let captures = collectDirectCapturesWithInterest availableCaptures boundInBody body |> Set.toList
    let captureNames = captures

    let ftIdx = Js.Runtime.FuncTable.allocSlot()
    let captCount = captureNames.Length
    let slotCount = 3 + captCount  // funcIdx + companion + name + captures
    let closureSize = max ((16 + captCount * 4 + 7) &&& ~~~7) 16

    // Compute companion: Smi-encoded parameter count
    // parms includes 'this' as first element; user-visible length excludes it
    let paramCount = max 0 (List.length parms - 1)
    let companionSmi = int32 ((paramCount <<< 3) ||| 1)

    let mutable curBlock = block

    // Box any locals that are captured (before closure allocation)
    for capName in captureNames do
        match ctx.CaptureIndices.TryGetValue(capName) with
        | true, _ -> ()
        | false, _ ->
            match ctx.Locals.TryGetValue(capName) with
            | true, localOff ->
                if not (ctx.BoxedVars.Contains(capName)) then
                    emitBoxVar ctx curBlock localOff
                    ctx.BoxedVars.Add(capName) |> ignore
            | false, _ -> ()

    // Now allocate closure matching ClosureLayout
    emitMovRR ctx curBlock Reg.RCX Reg.R12
    let header = 0x03L ||| (0x42L <<< 8) ||| (int64 slotCount <<< 16)
    emit ctx curBlock (X64.movImm32 Reg.RAX (uint32 header))
    emit ctx curBlock (movMemReg32 Reg.R12 Reg.RAX)
    let funcIdxSmi = int32 ((ftIdx <<< 3) ||| 1)
    emit ctx curBlock (X64.movImm32 Reg.RAX (uint32 funcIdxSmi))
    emit ctx curBlock (movMemDisp8Reg32 Reg.R12 4y Reg.RAX)
    // Companion at offset 8
    emit ctx curBlock (X64.movImm32 Reg.RAX (uint32 companionSmi))
    emit ctx curBlock (movMemDisp8Reg32 Reg.R12 8y Reg.RAX)
    // Name at offset 12 (undefined for lambdas)
    emit ctx curBlock (X64.movImm32 Reg.RAX 3u)  // tagUndefined
    emit ctx curBlock (movMemDisp8Reg32 Reg.R12 12y Reg.RAX)

    // Write captures at offset 16+ (4 bytes each, all are box pointers)
    for i in 0..captCount-1 do
        let capName = captureNames.[i]
        let off = 16 + i * 4
        match ctx.CaptureIndices.TryGetValue(capName) with
        | true, captIdx ->
            emitPush ctx curBlock Reg.RCX
            emitLoadSlot ctx curBlock Reg.RDX 32
            emit ctx curBlock (X64.movImm64 Reg.RAX (uint64 -8L))
            emit ctx curBlock (x64And Reg.RDX Reg.RAX)
            emit ctx curBlock (X64.addRegReg Reg.RDX Reg.R14)
            let coff = 16 + captIdx * 4
            emit ctx curBlock (mov32RegMemDisp32 Reg.RAX Reg.RDX coff)
            emitPop ctx curBlock Reg.RCX
        | false, _ ->
            match ctx.Locals.TryGetValue(capName) with
            | true, localOff -> emitLoadSlot ctx curBlock Reg.RAX localOff  // box ptr
            | false, _ -> emitMovImm64 ctx curBlock Reg.RAX tagUndefined
        if off <= 127 then
            emit ctx curBlock (movMemDisp8Reg32 Reg.R12 (int8 off) Reg.RAX)
        else
            emit ctx curBlock (movMemDisp32Reg32 Reg.R12 off Reg.RAX)

    emit ctx curBlock (X64.addImm32 Reg.R12 closureSize)
    emit ctx curBlock (X64.movRegReg Reg.RAX Reg.RCX)
    emit ctx curBlock (x64Sub Reg.RAX Reg.R14)

    registerBaselineFunction ctx funcName ftIdx parms rest body captureNames
    if profileStart <> 0L then
        addCompileHelperProfile "Lambda" (System.Diagnostics.Stopwatch.GetTimestamp() - profileStart)
    curBlock

// ============================================================================
// Exception handling
// ============================================================================

and compileTryCatch (ctx: BaselineCtx) (block: int) (body: HL.Expr) (catches: (int * Ident list * HL.Expr) list) (catchAll: HL.Expr option) : int =
    let resultSlot = allocSlot ctx
    let joinBlock = jitNewBlock ctx.Cfg
    let handlerBlock = jitNewBlock ctx.Cfg

    // Push catch frame: [prev_handler | handler_addr | saved_rbp]
    // Save current exception chain
    emitLoadCtx ctx block Reg.RDX exnChainOffset
    // Allocate 24 bytes on stack for catch frame
    emit ctx block (X64.subImm32 Reg.RSP 24)
    // [RSP+0] = prev handler
    emit ctx block (movMemReg Reg.RSP Reg.RDX)
    // [RSP+8] = handler address (will be patched via CLeaLabel)
    jitEmit ctx.Cfg block (CLeaLabel(Reg.RCX, handlerBlock))
    emit ctx block (movMemDisp8Reg Reg.RSP 8y Reg.RCX)
    // [RSP+16] = saved RBP
    emit ctx block (movMemDisp8Reg Reg.RSP 16y Reg.RBP)
    // Update exception chain to point to our frame
    emitStoreCtx ctx block exnChainOffset Reg.RSP

    // Compile try body
    let bodyEnd = compileExpr ctx block body
    emitStoreSlot ctx bodyEnd resultSlot Reg.RAX

    // Pop catch frame: restore prev handler
    emit ctx bodyEnd (movRegMem Reg.RDX Reg.RSP)
    emitStoreCtx ctx bodyEnd exnChainOffset Reg.RDX
    emit ctx bodyEnd (X64.addImm32 Reg.RSP 24)
    jitTerm ctx.Cfg bodyEnd (CJmp joinBlock)

    // Handler block: entered when exception is thrown
    // Exception value is in context ExceptionValue
    // RSP points to our catch frame
    // Restore prev handler
    emit ctx handlerBlock (movRegMem Reg.RDX Reg.RSP)
    emitStoreCtx ctx handlerBlock exnChainOffset Reg.RDX
    emit ctx handlerBlock (X64.addImm32 Reg.RSP 24)

    // Load exception value
    emitLoadCtx ctx handlerBlock Reg.RAX exnValueOffset

    // Bind exception to catch variable and run handler
    let mutable handlerEnd = handlerBlock
    match catchAll with
    | Some handler ->
        handlerEnd <- compileExpr ctx handlerBlock handler
        emitStoreSlot ctx handlerEnd resultSlot Reg.RAX
        jitTerm ctx.Cfg handlerEnd (CJmp joinBlock)
    | None ->
        match catches with
        | (_, bindings, handler) :: _ ->
            // Bind exception value to first binding
            if not bindings.IsEmpty then
                let bindName = identName bindings.[0]
                let bindSlot = getOrAllocLocal ctx bindName
                emitStoreSlot ctx handlerBlock bindSlot Reg.RAX
            handlerEnd <- compileExpr ctx handlerBlock handler
            emitStoreSlot ctx handlerEnd resultSlot Reg.RAX
            jitTerm ctx.Cfg handlerEnd (CJmp joinBlock)
        | [] ->
            // No catch — just store undefined
            emitMovImm64 ctx handlerBlock Reg.RAX tagUndefined
            emitStoreSlot ctx handlerBlock resultSlot Reg.RAX
            jitTerm ctx.Cfg handlerBlock (CJmp joinBlock)

    emitLoadSlot ctx joinBlock Reg.RAX resultSlot
    joinBlock

and compileThrow (ctx: BaselineCtx) (block: int) (tag: int) (payload: HL.Expr list) : int =
    let mutable curBlock = block
    let debugThrowId =
        if ctx.FtIdx = 1576 || ctx.FtIdx = 1572 then
            ctx.DebugThrowSeq <- ctx.DebugThrowSeq + 1
            ctx.DebugThrowSeq
        else
            0
    // Evaluate payload (first value is the exception value)
    if not payload.IsEmpty then
        curBlock <- compileExpr ctx curBlock payload.[0]
    else
        emitMovImm64 ctx curBlock Reg.RAX tagUndefined
    if debugThrowId <> 0 then
        emitMovImm64 ctx curBlock Reg.RDX (smiTag (int64 debugThrowId))
        emitDebugValue ctx curBlock 1576000L Reg.RDX
        emitDebugValue ctx curBlock (int64 (1576001 + debugThrowId * 10)) Reg.RAX

    compileThrowValue ctx curBlock
    jitNewBlock ctx.Cfg  // dead continuation

and compileThrowValue (ctx: BaselineCtx) (block: int) : int =
    // Store exception value in context
    emitStoreCtx ctx block exnValueOffset Reg.RAX

    // Load exception handler chain
    emitLoadCtx ctx block Reg.RDX exnChainOffset

    // If no handler (RDX == 0), abort to entry point
    let unwindBlock = jitNewBlock ctx.Cfg
    let abortBlock = jitNewBlock ctx.Cfg
    emit ctx block (x64Test Reg.RDX Reg.RDX)
    jitTerm ctx.Cfg block (CJcc(CZero Reg.RDX, abortBlock, unwindBlock))

    // Unwind: load handler address and jump
    // [RDX+8] = handler address, [RDX+16] = saved RBP
    emit ctx unwindBlock (movRegMemDisp8 Reg.R8 Reg.RDX 8y)   // handler addr
    emit ctx unwindBlock (movRegMemDisp8 Reg.RBP Reg.RDX 16y) // restore RBP
    // Update exception chain to previous
    emit ctx unwindBlock (movRegMem Reg.R9 Reg.RDX)
    emitStoreCtx ctx unwindBlock exnChainOffset Reg.R9
    // Set RSP to catch frame location
    emitMovRR ctx unwindBlock Reg.RSP Reg.RDX
    // Jump to handler (via register)
    emit ctx unwindBlock [| 0x41uy; 0xFFuy; 0xE0uy |]  // jmp r8

    // Abort: return to entry point with error
    emitLoadCtx ctx abortBlock Reg.RAX exnValueOffset
    if ctx.IsMainEntry then
        emitLoadCtx ctx abortBlock Reg.RDI entryRBPOffset
        emitStoreCtx ctx abortBlock allocPtrOffset Reg.R12
        emit ctx abortBlock (movRegMemDisp8 Reg.R15 Reg.RDI -32y)
        emit ctx abortBlock (movRegMemDisp8 Reg.R14 Reg.RDI -24y)
        emit ctx abortBlock (movRegMemDisp8 Reg.R13 Reg.RDI -16y)
        emit ctx abortBlock (movRegMemDisp8 Reg.R12 Reg.RDI -8y)
        emitMovRR ctx abortBlock Reg.RSP Reg.RDI
        emitPop ctx abortBlock Reg.RBP
        jitTerm ctx.Cfg abortBlock CRet
    else
        // In a non-main function, we need to unwind to entry
        // Load EntryRBP from context and restore from there
        emitLoadCtx ctx abortBlock Reg.RDI entryRBPOffset
        emit ctx abortBlock (x64Test Reg.RDI Reg.RDI)
        let hasEntry = jitNewBlock ctx.Cfg
        let noEntry = jitNewBlock ctx.Cfg
        jitTerm ctx.Cfg abortBlock (CJcc(CZero Reg.RDI, noEntry, hasEntry))

        emitStoreCtx ctx hasEntry allocPtrOffset Reg.R12
        emit ctx hasEntry (movRegMemDisp8 Reg.R15 Reg.RDI -32y)
        emit ctx hasEntry (movRegMemDisp8 Reg.R14 Reg.RDI -24y)
        emit ctx hasEntry (movRegMemDisp8 Reg.R13 Reg.RDI -16y)
        emit ctx hasEntry (movRegMemDisp8 Reg.R12 Reg.RDI -8y)
        emitMovRR ctx hasEntry Reg.RSP Reg.RDI
        emitPop ctx hasEntry Reg.RBP
        jitTerm ctx.Cfg hasEntry CRet

        // No entry point: just return undefined
        emitMovRR ctx noEntry Reg.RSP Reg.RBP
        emitPop ctx noEntry Reg.RBP
        jitTerm ctx.Cfg noEntry CRet

    block  // unreachable, but needed for type

and private compileJsIrFunctionValueWithCapturesDirect (ctx: BaselineCtx) (availableCaptures: Set<string>) (block: int) (bindName: string option) (displayName: string option) (fn: Js.Compile.JsIR.FuncDef) : int =
    let parms = fn.Parameters |> List.map src
    let rest = fn.RestParameter |> Option.map src

    let funcName =
        match displayName with
        | Some name -> name
        | None ->
            lambdaCounter <- lambdaCounter + 1
            sprintf "baseline_lambda_%d" lambdaCounter

    let paramSet = parms |> List.map identName |> Set.ofList
    let restSet = match rest with Some r -> Set.singleton (identName r) | None -> Set.empty
    let captures =
        if Set.isEmpty availableCaptures then
            []
        else
            jsIrCollectFreeVarsOfFunc fn
            |> Set.intersect availableCaptures
            |> Set.toList
    let captureNames = captures

    let ftIdx = Js.Runtime.FuncTable.allocSlot()
    let captCount = captureNames.Length
    let slotCount = 3 + captCount
    let closureSize = max ((16 + captCount * 4 + 7) &&& ~~~7) 16
    let paramCount = List.length parms
    let companionSmi = int32 ((paramCount <<< 3) ||| 1)
    let nameVal =
        match displayName with
        | Some name when name <> "" -> int32 (Js.Runtime.Heap.get().AllocPermanentStringValue(name).Bits)
        | _ -> 3

    let mutable curBlock = block

    for capName in captureNames do
        match ctx.CaptureIndices.TryGetValue(capName) with
        | true, _ -> ()
        | false, _ ->
            match ctx.Locals.TryGetValue(capName) with
            | true, localOff ->
                if not (ctx.BoxedVars.Contains(capName)) then
                    emitBoxVar ctx curBlock localOff
                    ctx.BoxedVars.Add(capName) |> ignore
            | false, _ -> ()

    let funcIdxSmi = int32 ((ftIdx <<< 3) ||| 1)
    if captCount = 0 then
        emitStoreCtx ctx curBlock allocPtrOffset Reg.R12
        curBlock <-
            emitBuiltinCall ctx curBlock "closure_create_nocaptures" (fun b ->
                emitMovImm64 ctx b Reg.RAX (uint64 nameVal)
                emitPush ctx b Reg.RAX
                emitMovImm64 ctx b Reg.RAX (uint64 companionSmi)
                emitPush ctx b Reg.RAX
                emitMovImm64 ctx b Reg.RAX (uint64 funcIdxSmi)
                emitPush ctx b Reg.RAX
                3)
        emitLoadCtx ctx curBlock Reg.R12 allocPtrOffset
    else
        emitMovRR ctx curBlock Reg.RCX Reg.R12
        let header = 0x03L ||| (0x42L <<< 8) ||| (int64 slotCount <<< 16)
        emit ctx curBlock (X64.movImm32 Reg.RAX (uint32 header))
        emit ctx curBlock (movMemReg32 Reg.R12 Reg.RAX)
        emit ctx curBlock (X64.movImm32 Reg.RAX (uint32 funcIdxSmi))
        emit ctx curBlock (movMemDisp8Reg32 Reg.R12 4y Reg.RAX)
        emit ctx curBlock (X64.movImm32 Reg.RAX (uint32 companionSmi))
        emit ctx curBlock (movMemDisp8Reg32 Reg.R12 8y Reg.RAX)
        emit ctx curBlock (X64.movImm32 Reg.RAX (uint32 nameVal))
        emit ctx curBlock (movMemDisp8Reg32 Reg.R12 12y Reg.RAX)

        for i in 0..captCount-1 do
            let capName = captureNames.[i]
            let off = 16 + i * 4
            match ctx.CaptureIndices.TryGetValue(capName) with
            | true, captIdx ->
                emitPush ctx curBlock Reg.RCX
                emitLoadSlot ctx curBlock Reg.RDX 32
                emit ctx curBlock (X64.movImm64 Reg.RAX (uint64 -8L))
                emit ctx curBlock (x64And Reg.RDX Reg.RAX)
                emit ctx curBlock (X64.addRegReg Reg.RDX Reg.R14)
                let coff = 16 + captIdx * 4
                emit ctx curBlock (mov32RegMemDisp32 Reg.RAX Reg.RDX coff)
                emitPop ctx curBlock Reg.RCX
            | false, _ ->
                match ctx.Locals.TryGetValue(capName) with
                | true, localOff ->
                    emitLoadSlot ctx curBlock Reg.RAX localOff
                | false, _ ->
                    emitMovImm64 ctx curBlock Reg.RAX tagUndefined
            if off <= 127 then
                emit ctx curBlock (movMemDisp8Reg32 Reg.R12 (int8 off) Reg.RAX)
            else
                emit ctx curBlock (movMemDisp32Reg32 Reg.R12 off Reg.RAX)

        emit ctx curBlock (X64.addImm32 Reg.R12 closureSize)
        emit ctx curBlock (X64.movRegReg Reg.RAX Reg.RCX)
        emit ctx curBlock (x64Sub Reg.RAX Reg.R14)

    registerBaselineJsIrFunction ctx funcName ftIdx parms rest fn.Body captureNames

    match bindName with
    | Some name ->
        ctx.ImplicitUndefinedLocals.Remove(name) |> ignore
        let off = getOrAllocLocal ctx name
        if ctx.BoxedVars.Contains(name) then
            emitBoxWrite ctx curBlock off
        else
            emitStoreSlot ctx curBlock off Reg.RAX
            if ctx.NeedsBoxing.Contains(name) && not (ctx.BoxedVars.Contains(name)) then
                emitBoxVar ctx curBlock off
                ctx.BoxedVars.Add(name) |> ignore
        curBlock
    | None -> curBlock

and private compileJsIrFunctionValueDirect (ctx: BaselineCtx) (block: int) (bindName: string option) (displayName: string option) (fn: Js.Compile.JsIR.FuncDef) : int =
    compileJsIrFunctionValueWithCapturesDirect ctx (getAvailableCapturesSet ctx) block bindName displayName fn

and private compileJsIrFunctionDeclRunDirect
    (ctx: BaselineCtx)
    (availableCaptures: Set<string>)
    (block: int)
    (decls: (string * Js.Compile.JsIR.FuncDef) list)
    : int =
    let mutable curBlock = block
    for (name, fn) in decls do
        curBlock <- compileJsIrFunctionValueWithCapturesDirect ctx availableCaptures curBlock (Some name) (Some name) fn
    curBlock

and private emitJsIrCallFromPreparedSlots (ctx: BaselineCtx) (curBlock: int) (funcSlot: int) (argSlots: ResizeArray<int>) : int =
    let actualArgCount = max 0 (argSlots.Count - 1)

    emitLoadSlot ctx curBlock Reg.RAX funcSlot
    let callBlock = jitNewBlock ctx.Cfg
    let skipNotHeapBlock = jitNewBlock ctx.Cfg
    let skipNotFunctionBlock = jitNewBlock ctx.Cfg
    let skipNoCodeBlock = jitNewBlock ctx.Cfg
    let joinBlock = jitNewBlock ctx.Cfg
    emitMovRR ctx curBlock Reg.RCX Reg.RAX
    emit ctx curBlock (andImm32 Reg.RCX 7)
    jitTerm ctx.Cfg curBlock (CJcc(Cond.CNotZero(Reg.RCX), skipNotHeapBlock, callBlock))

    let teAddr = Js.IR.LowCodeGen.getTypeErrorThrow()
    let emitSkipBlock (blockId: int) (reasonCode: uint64) (emitAux: unit -> unit) =
        if teAddr <> 0L then
            emitStoreCtx ctx blockId allocPtrOffset Reg.R12
            let diagReasonAddr = uint64 (int64 Js.IR.LowCodeGen.typeErrorDiagBuf + 16L)
            let diagAuxAddr = uint64 (int64 Js.IR.LowCodeGen.typeErrorDiagBuf + 24L)
            emitMovImm64 ctx blockId Reg.RDX diagReasonAddr
            emitMovImm64 ctx blockId Reg.RCX reasonCode
            emit ctx blockId (movMemReg Reg.RDX Reg.RCX)
            emitMovImm64 ctx blockId Reg.RDX diagAuxAddr
            emitAux()
            emit ctx blockId (movMemReg Reg.RDX Reg.RCX)
            emitStackCallAddrWithArgs ctx blockId teAddr 1 (fun () ->
                emitLoadSlot ctx blockId Reg.RAX funcSlot
                emitPush ctx blockId Reg.RAX)
            emitLoadCtx ctx blockId Reg.R12 allocPtrOffset
        emitMovImm64 ctx blockId Reg.RAX tagUndefined
        jitTerm ctx.Cfg blockId (CJmp joinBlock)

    emitSkipBlock skipNotHeapBlock 102UL (fun () ->
        emitLoadSlot ctx skipNotHeapBlock Reg.RCX funcSlot)

    emitLoadSlot ctx callBlock Reg.RAX funcSlot
    emitMovRR ctx callBlock Reg.RCX Reg.RAX
    emit ctx callBlock (X64.movImm64 Reg.RDX (uint64 -8L))
    emit ctx callBlock (x64And Reg.RCX Reg.RDX)
    emit ctx callBlock (X64.addRegReg Reg.RCX Reg.R14)
    let fwdCheckBlock = jitNewBlock ctx.Cfg
    let fwdFollowBlock = jitNewBlock ctx.Cfg
    let funcOkBlock = jitNewBlock ctx.Cfg
    jitTerm ctx.Cfg callBlock (CJmp fwdCheckBlock)

    emit ctx fwdCheckBlock (movzxRegMemByte Reg.RDX Reg.RCX)
    emit ctx fwdCheckBlock (X64.subImm32 Reg.RDX 7)
    jitTerm ctx.Cfg fwdCheckBlock (CJcc(Cond.CZero(Reg.RDX), fwdFollowBlock, funcOkBlock))

    emit ctx fwdFollowBlock (mov32RegMemDisp32 Reg.RAX Reg.RCX 4)
    emitStoreSlot ctx fwdFollowBlock funcSlot Reg.RAX
    emitMovRR ctx fwdFollowBlock Reg.RCX Reg.RAX
    emit ctx fwdFollowBlock (X64.movImm64 Reg.RDX (uint64 -8L))
    emit ctx fwdFollowBlock (x64And Reg.RCX Reg.RDX)
    emit ctx fwdFollowBlock (X64.addRegReg Reg.RCX Reg.R14)
    jitTerm ctx.Cfg fwdFollowBlock (CJmp fwdCheckBlock)

    let callClassBlock = jitNewBlock ctx.Cfg
    emit ctx funcOkBlock (movzxRegMemByte Reg.RDX Reg.RCX)
    emit ctx funcOkBlock (X64.subImm32 Reg.RDX 3)
    jitTerm ctx.Cfg funcOkBlock (CJcc(Cond.CNotZero(Reg.RDX), skipNotFunctionBlock, callClassBlock))

    emitSkipBlock skipNotFunctionBlock 103UL (fun () ->
        emitLoadSlot ctx skipNotFunctionBlock Reg.RCX funcSlot)

    let needsEnvBlock = jitNewBlock ctx.Cfg
    let codePtrSlot = allocSlot ctx
    let funcIdxSlot = allocSlot ctx
    emitLoadSlot ctx callClassBlock Reg.RAX funcSlot
    emitMovRR ctx callClassBlock Reg.RCX Reg.RAX
    emit ctx callClassBlock (X64.movImm64 Reg.RDX (uint64 -8L))
    emit ctx callClassBlock (x64And Reg.RCX Reg.RDX)
    emit ctx callClassBlock (X64.addRegReg Reg.RCX Reg.R14)
    emit ctx callClassBlock (mov32RegMemDisp32 Reg.RAX Reg.RCX 4)
    emitStoreSlot ctx callClassBlock funcIdxSlot Reg.RAX
    emit ctx callClassBlock (X64.movImm64 Reg.RDX (uint64 -8L))
    emit ctx callClassBlock (x64And Reg.RAX Reg.RDX)
    emitMovImm64 ctx callClassBlock Reg.RDX (uint64 (int64 (Js.Runtime.FuncTable.baseAddress())))
    emit ctx callClassBlock (X64.addRegReg Reg.RAX Reg.RDX)
    emit ctx callClassBlock (movRegMem Reg.RAX Reg.RAX)
    emitStoreSlot ctx callClassBlock codePtrSlot Reg.RAX
    emit ctx callClassBlock (X64.testRegReg Reg.RAX Reg.RAX)
    jitTerm ctx.Cfg callClassBlock (CJcc(Cond.CZero(Reg.RAX), skipNoCodeBlock, needsEnvBlock))

    emitSkipBlock skipNoCodeBlock 104UL (fun () ->
        emitLoadSlot ctx skipNoCodeBlock Reg.RCX funcIdxSlot)

    let pushedSlots = actualArgCount + 3
    let needPad = (pushedSlots % 2) <> 0
    if needPad then
        emit ctx needsEnvBlock (X64.subImm32 Reg.RSP 8)
    for i = argSlots.Count - 1 downto 1 do
        emitLoadSlot ctx needsEnvBlock Reg.RAX argSlots.[i]
        emitPush ctx needsEnvBlock Reg.RAX
    emitLoadSlot ctx needsEnvBlock Reg.RAX funcSlot
    emitPush ctx needsEnvBlock Reg.RAX
    let argCount = actualArgCount + 1
    emitMovImm64 ctx needsEnvBlock Reg.RAX (uint64 argCount)
    emitPush ctx needsEnvBlock Reg.RAX
    emitLoadSlot ctx needsEnvBlock Reg.RAX argSlots.[0]
    emitPush ctx needsEnvBlock Reg.RAX
    emitStoreCtx ctx needsEnvBlock allocPtrOffset Reg.R12
    emitLoadSlot ctx needsEnvBlock Reg.RAX codePtrSlot
    emit ctx needsEnvBlock (X64.callReg Reg.RAX)
    let cleanup = pushedSlots * 8 + (if needPad then 8 else 0)
    if cleanup > 0 then
        emit ctx needsEnvBlock (X64.addImm32 Reg.RSP cleanup)
    emitStoreCtx ctx needsEnvBlock allocPtrOffset Reg.R12
    jitTerm ctx.Cfg needsEnvBlock (CJmp joinBlock)

    joinBlock

and private compileJsIrCallDirect (ctx: BaselineCtx) (block: int) (mutableLocals: Set<string>) (target: Js.Compile.JsIR.Expr) (thisArgOpt: Js.Compile.JsIR.Expr option) (args: Js.Compile.JsIR.Expr list) : int =
    let mutable curBlock = block
    let argSlots = ResizeArray<int>()

    let thisBlock =
        match thisArgOpt with
        | Some thisExpr -> compileJsIrExprDirect ctx curBlock mutableLocals thisExpr
        | None ->
            emitMovImm64 ctx curBlock Reg.RAX tagUndefined
            curBlock
    let thisSlot = allocSlot ctx
    emitStoreSlot ctx thisBlock thisSlot Reg.RAX
    argSlots.Add(thisSlot)
    curBlock <- thisBlock

    for arg in args do
        curBlock <- compileJsIrExprDirect ctx curBlock mutableLocals arg
        let s = allocSlot ctx
        emitStoreSlot ctx curBlock s Reg.RAX
        argSlots.Add(s)
    curBlock <- compileJsIrExprDirect ctx curBlock mutableLocals target
    let funcSlot = allocSlot ctx
    emitStoreSlot ctx curBlock funcSlot Reg.RAX
    emitJsIrCallFromPreparedSlots ctx curBlock funcSlot argSlots

and private compileJsIrMethodCallDirect (ctx: BaselineCtx) (block: int) (mutableLocals: Set<string>) (target: Js.Compile.JsIR.Expr) (thisExpr: Js.Compile.JsIR.Expr) (args: Js.Compile.JsIR.Expr list) : int =
    let isDocumentReceiverExpr expr =
        match expr with
        | EVar "document" -> true
        | ERead(EGlobalThis, Named "document", _)
        | ERead(EVar "window", Named "document", _)
        | ERead(EVar "globalThis", Named "document", _) -> true
        | _ -> false
    let traceMethodDelta =
        match blTraceFtIdx with
        | Some traceFtIdx when traceFtIdx = ctx.FtIdx -> true
        | _ -> false
    let traceName =
        match target with
        | ERead(_, Named name, _) -> Some name
        | _ -> None
    let traceBlocksBefore = if traceMethodDelta then ctx.Cfg.Blocks.Count else 0
    let traceLocalsBefore = if traceMethodDelta then ctx.Locals.Count else 0
    let callEnd =
        let mutable curBlock = block
        let argSlots = ResizeArray<int>()

        curBlock <- compileJsIrExprDirect ctx curBlock mutableLocals thisExpr
        let thisSlot = allocSlot ctx
        emitStoreSlot ctx curBlock thisSlot Reg.RAX
        argSlots.Add(thisSlot)

        for arg in args do
            curBlock <- compileJsIrExprDirect ctx curBlock mutableLocals arg
            let s = allocSlot ctx
            emitStoreSlot ctx curBlock s Reg.RAX
            argSlots.Add(s)

        let funcSlot = allocSlot ctx
        let afterGet =
            match target with
            | ERead(_, Named name, _) ->
                let receiverName = freshJsIrTempName()
                let receiverOff = getOrAllocLocal ctx receiverName
                emitLoadSlot ctx curBlock Reg.RAX thisSlot
                emitStoreSlot ctx curBlock receiverOff Reg.RAX
                let receiverVar = HL.Var(src receiverName)
                let b1 =
                    if name = "call" then
                        compileExpr ctx curBlock (HL.Builtin("obj_get_by_name", [receiverVar; HL.Lit(HL.LString name)]))
                    elif isDocumentReceiverExpr thisExpr && (name = "querySelector" || name = "querySelectorAll" || name = "getElementById") then
                        compileNamedPropGetViaFallbackFromSlot ctx curBlock thisSlot name
                    else
                        let propHash = Js.Runtime.Builtins.hashPropertyName name
                        let icAddr = int64 (Js.Compile.JsToHL.allocICSlot())
                        let propNameVal = Js.Runtime.Heap.get().AllocPermanentStringValue(name).Bits
                        System.Runtime.InteropServices.Marshal.WriteInt32(nativeint icAddr + 72n, propNameVal)
                        compileICGet ctx curBlock receiverVar propHash icAddr
                emitStoreSlot ctx b1 funcSlot Reg.RAX
                b1
            | ERead(_, Computed key, _) ->
                let receiverName = freshJsIrTempName()
                let receiverOff = getOrAllocLocal ctx receiverName
                emitLoadSlot ctx curBlock Reg.RAX thisSlot
                emitStoreSlot ctx curBlock receiverOff Reg.RAX
                let receiverVar = HL.Var(src receiverName)
                let (b1, keyHl) = compileJsIrExprToTempLocal ctx curBlock mutableLocals key
                let b2 = compileDynPropGet ctx b1 receiverVar keyHl
                emitStoreSlot ctx b2 funcSlot Reg.RAX
                b2
            | ERead(_, Private pid, _) ->
                let receiverName = freshJsIrTempName()
                let receiverOff = getOrAllocLocal ctx receiverName
                emitLoadSlot ctx curBlock Reg.RAX thisSlot
                emitStoreSlot ctx curBlock receiverOff Reg.RAX
                let receiverVar = HL.Var(src receiverName)
                let b1 = compileDynPropGet ctx curBlock receiverVar (HL.Lit(HL.LFloat(float pid)))
                emitStoreSlot ctx b1 funcSlot Reg.RAX
                b1
            | _ ->
                let b1 = compileJsIrExprDirect ctx curBlock mutableLocals target
                emitStoreSlot ctx b1 funcSlot Reg.RAX
                b1

        emitJsIrCallFromPreparedSlots ctx afterGet funcSlot argSlots
    match traceName with
    | Some name when traceMethodDelta ->
        eprintfn "[baseline-jsir-method-delta] ft=%d name=%s argc=%d dBlocks=%d dLocals=%d"
            ctx.FtIdx name args.Length (ctx.Cfg.Blocks.Count - traceBlocksBefore) (ctx.Locals.Count - traceLocalsBefore)
    | _ -> ()
    callEnd

and private tryCompileObjectKeysJoinDirect
    (ctx: BaselineCtx)
    (block: int)
    (mutableLocals: Set<string>)
    (target: Js.Compile.JsIR.Expr)
    (thisExpr: Js.Compile.JsIR.Expr)
    (args: Js.Compile.JsIR.Expr list)
    : int option =
    let isGlobalObjectExpr expr =
        match expr with
        | ERead(EGlobalThis, Named "Object", _)
        | EVar "Object" -> true
        | _ -> false
    let tryMatchObjectKeysCall expr =
        match expr with
        | ECall(ERead(objBaseExpr, Named "keys", _), objThisOpt, [objArgExpr], kind, false)
            when isGlobalObjectExpr objBaseExpr ->
            match kind, objThisOpt with
            | CallKind.Plain, None ->
                Some objArgExpr
            | CallKind.Method, Some objThisExpr when objBaseExpr = objThisExpr ->
                Some objArgExpr
            | _ ->
                None
        | _ ->
            None
    match target, thisExpr, args with
    | ERead(keysCallExpr, Named "join", _), keysThisExpr, [sepExpr] when keysCallExpr = keysThisExpr ->
        match tryMatchObjectKeysCall keysCallExpr with
        | Some objArgExpr ->
            let mutable curBlock = compileJsIrExprDirect ctx block mutableLocals objArgExpr
            let objTmp = freshJsIrTempName()
            let objOff = getOrAllocLocal ctx objTmp
            emitStoreSlot ctx curBlock objOff Reg.RAX

            curBlock <- compileExpr ctx curBlock (HL.Builtin("obj_keys_enum", [HL.Var(src objTmp)]))
            let keysTmp = freshJsIrTempName()
            let keysOff = getOrAllocLocal ctx keysTmp
            emitStoreSlot ctx curBlock keysOff Reg.RAX

            curBlock <- compileJsIrExprDirect ctx curBlock mutableLocals sepExpr
            let sepTmp = freshJsIrTempName()
            let sepOff = getOrAllocLocal ctx sepTmp
            emitStoreSlot ctx curBlock sepOff Reg.RAX

            curBlock <- compileExpr ctx curBlock (HL.Builtin("method_arr_join", [HL.Var(src keysTmp); HL.Var(src sepTmp)]))
            Some curBlock
        | None -> None
    | _ -> None

and private compileJsIrConstructDirect (ctx: BaselineCtx) (block: int) (mutableLocals: Set<string>) (target: Js.Compile.JsIR.Expr) (args: Js.Compile.JsIR.Expr list) : int =
    let traceConstructDelta =
        match blTraceFtIdx with
        | Some traceFtIdx when traceFtIdx = ctx.FtIdx -> true
        | _ -> false
    let constructShape =
        match target with
        | EVar name -> Some(sprintf "var:%s" name)
        | ERead(_, Named name, _) -> Some(sprintf "named:%s" name)
        | _ -> None
    let emitConstructPhase phase blocksBefore localsBefore =
        if traceConstructDelta then
            match constructShape with
            | Some shape ->
                eprintfn "[baseline-jsir-construct-delta] ft=%d target=%s phase=%s dBlocks=%d dLocals=%d argc=%d"
                    ctx.FtIdx shape phase (ctx.Cfg.Blocks.Count - blocksBefore) (ctx.Locals.Count - localsBefore) args.Length
            | None -> ()
    let mutable curBlock = block
    let argSlots = ResizeArray<int>()

    let argsBlocksBefore = if traceConstructDelta then ctx.Cfg.Blocks.Count else 0
    let argsLocalsBefore = if traceConstructDelta then ctx.Locals.Count else 0
    for arg in args do
        curBlock <- compileJsIrExprDirect ctx curBlock mutableLocals arg
        let s = allocSlot ctx
        emitStoreSlot ctx curBlock s Reg.RAX
        argSlots.Add(s)
    emitConstructPhase "args" argsBlocksBefore argsLocalsBefore
    let finishKnownCalleeConstruct curBlock funcSlot =
        let protoBlocksBefore = if traceConstructDelta then ctx.Cfg.Blocks.Count else 0
        let protoLocalsBefore = if traceConstructDelta then ctx.Locals.Count else 0
        let protoBlock =
            let nameVal = uint64 (int64 (Js.Runtime.Heap.get().AllocPermanentStringValue("prototype").Bits))
            emitStoreCtx ctx curBlock allocPtrOffset Reg.R12
            match ctx.Builtins.TryGetAddress "__fallback_obj_get_by_name" with
            | Some addr ->
                emitStackCallAddrWithArgs ctx curBlock addr 2 (fun () ->
                    emitMovImm64 ctx curBlock Reg.RAX nameVal
                    emitPush ctx curBlock Reg.RAX
                    emitLoadSlot ctx curBlock Reg.RAX funcSlot
                    emitPush ctx curBlock Reg.RAX)
                emitLoadCtx ctx curBlock Reg.R12 allocPtrOffset
                curBlock
            | None ->
                emitMovImm64 ctx curBlock Reg.RAX tagUndefined
                curBlock
        let protoSlot = allocSlot ctx
        emitStoreSlot ctx protoBlock protoSlot Reg.RAX
        emitConstructPhase "prototype" protoBlocksBefore protoLocalsBefore

        let createBlocksBefore = if traceConstructDelta then ctx.Cfg.Blocks.Count else 0
        let createLocalsBefore = if traceConstructDelta then ctx.Locals.Count else 0
        let createBlock =
            emitStoreCtx ctx protoBlock allocPtrOffset Reg.R12
            match ctx.Builtins.TryGetAddress "obj_create" with
            | Some addr ->
                emitStackCallAddrWithArgs ctx protoBlock addr 1 (fun () ->
                    emitLoadSlot ctx protoBlock Reg.RAX protoSlot
                    emitPush ctx protoBlock Reg.RAX)
                emitLoadCtx ctx protoBlock Reg.R12 allocPtrOffset
                protoBlock
            | None ->
                emitMovImm64 ctx protoBlock Reg.RAX tagUndefined
                protoBlock
        let newObjSlot = allocSlot ctx
        emitStoreSlot ctx createBlock newObjSlot Reg.RAX
        emitConstructPhase "obj-create" createBlocksBefore createLocalsBefore

        let actualArgCount = argSlots.Count

        let codePtrSlot = allocSlot ctx
        let validateBlocksBefore = if traceConstructDelta then ctx.Cfg.Blocks.Count else 0
        let validateLocalsBefore = if traceConstructDelta then ctx.Locals.Count else 0
        emitLoadSlot ctx createBlock Reg.RAX funcSlot
        emitMovRR ctx createBlock Reg.RCX Reg.RAX
        emit ctx createBlock (X64.movImm64 Reg.RDX (uint64 -8L))
        emit ctx createBlock (x64And Reg.RCX Reg.RDX)
        emit ctx createBlock (X64.addRegReg Reg.RCX Reg.R14)
        emit ctx createBlock (mov32RegMemDisp32 Reg.RAX Reg.RCX 4)
        emit ctx createBlock (X64.movImm64 Reg.RDX (uint64 -8L))
        emit ctx createBlock (x64And Reg.RAX Reg.RDX)
        emitMovImm64 ctx createBlock Reg.RDX (uint64 (int64 (Js.Runtime.FuncTable.baseAddress())))
        emit ctx createBlock (X64.addRegReg Reg.RAX Reg.RDX)
        emit ctx createBlock (movRegMem Reg.RAX Reg.RAX)
        emitStoreSlot ctx createBlock codePtrSlot Reg.RAX
        emitConstructPhase "validate-codeptr" validateBlocksBefore validateLocalsBefore

        let callBlocksBefore = if traceConstructDelta then ctx.Cfg.Blocks.Count else 0
        let callLocalsBefore = if traceConstructDelta then ctx.Locals.Count else 0
        let pushedSlots = actualArgCount + 3
        let needPad = (pushedSlots % 2) <> 0
        let callBlock = createBlock
        if needPad then
            emit ctx callBlock (X64.subImm32 Reg.RSP 8)
        for i = argSlots.Count - 1 downto 0 do
            emitLoadSlot ctx callBlock Reg.RAX argSlots.[i]
            emitPush ctx callBlock Reg.RAX
        emitLoadSlot ctx callBlock Reg.RAX funcSlot
        emitPush ctx callBlock Reg.RAX
        let argCount = actualArgCount + 1
        emitMovImm64 ctx callBlock Reg.RAX (uint64 argCount)
        emitPush ctx callBlock Reg.RAX
        emitLoadSlot ctx callBlock Reg.RAX newObjSlot
        emitPush ctx callBlock Reg.RAX
        emitStoreCtx ctx callBlock allocPtrOffset Reg.R12
        emitLoadSlot ctx callBlock Reg.RAX codePtrSlot
        emit ctx callBlock (X64.callReg Reg.RAX)
        let ctorResultSlot = allocSlot ctx
        emitStoreSlot ctx callBlock ctorResultSlot Reg.RAX
        let cleanup = pushedSlots * 8 + (if needPad then 8 else 0)
        if cleanup > 0 then
            emit ctx callBlock (X64.addImm32 Reg.RSP cleanup)
        emitStoreCtx ctx callBlock allocPtrOffset Reg.R12
        emitConstructPhase "call" callBlocksBefore callLocalsBefore

        let resultBlocksBefore = if traceConstructDelta then ctx.Cfg.Blocks.Count else 0
        let resultLocalsBefore = if traceConstructDelta then ctx.Locals.Count else 0
        let doneBlock = jitNewBlock ctx.Cfg
        let useCtorBlock = jitNewBlock ctx.Cfg
        let useNewObjBlock = jitNewBlock ctx.Cfg
        let checkBlock =
            emitLoadSlot ctx callBlock Reg.RAX ctorResultSlot
            emitStoreCtx ctx callBlock allocPtrOffset Reg.R12
            match ctx.Builtins.TryGetAddress "is_ctor_result" with
            | Some addr ->
                emitStackCallAddrWithArgs ctx callBlock addr 1 (fun () ->
                    emitLoadSlot ctx callBlock Reg.RAX ctorResultSlot
                    emitPush ctx callBlock Reg.RAX)
                emitLoadCtx ctx callBlock Reg.R12 allocPtrOffset
            | None ->
                emitMovImm64 ctx callBlock Reg.RAX 4UL
            callBlock
        emitMovRR ctx checkBlock Reg.RCX Reg.RAX
        emit ctx checkBlock (X64.subImm32 Reg.RCX 5)
        jitTerm ctx.Cfg checkBlock (CJcc(Cond.CZero Reg.RCX, useCtorBlock, useNewObjBlock))

        emitLoadSlot ctx useCtorBlock Reg.RAX ctorResultSlot
        jitTerm ctx.Cfg useCtorBlock (CJmp doneBlock)
        emitLoadSlot ctx useNewObjBlock Reg.RAX newObjSlot
        jitTerm ctx.Cfg useNewObjBlock (CJmp doneBlock)
        emitConstructPhase "result-select" resultBlocksBefore resultLocalsBefore
        doneBlock

    match target with
    | EFunction fn ->
        let targetBlocksBefore = if traceConstructDelta then ctx.Cfg.Blocks.Count else 0
        let targetLocalsBefore = if traceConstructDelta then ctx.Locals.Count else 0
        curBlock <- compileJsIrFunctionValueDirect ctx curBlock None fn.Name fn
        let funcSlot = allocSlot ctx
        emitStoreSlot ctx curBlock funcSlot Reg.RAX
        emitConstructPhase "target" targetBlocksBefore targetLocalsBefore
        finishKnownCalleeConstruct curBlock funcSlot
    | _ ->
        let targetBlocksBefore = if traceConstructDelta then ctx.Cfg.Blocks.Count else 0
        let targetLocalsBefore = if traceConstructDelta then ctx.Locals.Count else 0
        curBlock <- compileJsIrExprDirect ctx curBlock mutableLocals target
        let funcSlot = allocSlot ctx
        emitStoreSlot ctx curBlock funcSlot Reg.RAX
        emitConstructPhase "target" targetBlocksBefore targetLocalsBefore

        let protoBlocksBefore = if traceConstructDelta then ctx.Cfg.Blocks.Count else 0
        let protoLocalsBefore = if traceConstructDelta then ctx.Locals.Count else 0
        let protoBlock =
            let nameVal = uint64 (int64 (Js.Runtime.Heap.get().AllocPermanentStringValue("prototype").Bits))
            emitStoreCtx ctx curBlock allocPtrOffset Reg.R12
            match ctx.Builtins.TryGetAddress "__fallback_obj_get_by_name" with
            | Some addr ->
                emitStackCallAddrWithArgs ctx curBlock addr 2 (fun () ->
                    emitMovImm64 ctx curBlock Reg.RAX nameVal
                    emitPush ctx curBlock Reg.RAX
                    emitLoadSlot ctx curBlock Reg.RAX funcSlot
                    emitPush ctx curBlock Reg.RAX)
                emitLoadCtx ctx curBlock Reg.R12 allocPtrOffset
                curBlock
            | None ->
                emitMovImm64 ctx curBlock Reg.RAX tagUndefined
                curBlock
        let protoSlot = allocSlot ctx
        emitStoreSlot ctx protoBlock protoSlot Reg.RAX
        emitConstructPhase "prototype" protoBlocksBefore protoLocalsBefore

        let createBlocksBefore = if traceConstructDelta then ctx.Cfg.Blocks.Count else 0
        let createLocalsBefore = if traceConstructDelta then ctx.Locals.Count else 0
        let createBlock =
            emitStoreCtx ctx protoBlock allocPtrOffset Reg.R12
            match ctx.Builtins.TryGetAddress "obj_create" with
            | Some addr ->
                emitStackCallAddrWithArgs ctx protoBlock addr 1 (fun () ->
                    emitLoadSlot ctx protoBlock Reg.RAX protoSlot
                    emitPush ctx protoBlock Reg.RAX)
                emitLoadCtx ctx protoBlock Reg.R12 allocPtrOffset
                protoBlock
            | None ->
                emitMovImm64 ctx protoBlock Reg.RAX tagUndefined
                protoBlock
        let newObjSlot = allocSlot ctx
        emitStoreSlot ctx createBlock newObjSlot Reg.RAX
        emitConstructPhase "obj-create" createBlocksBefore createLocalsBefore

        let actualArgCount = argSlots.Count

        let validateBlocksBefore = if traceConstructDelta then ctx.Cfg.Blocks.Count else 0
        let validateLocalsBefore = if traceConstructDelta then ctx.Locals.Count else 0
        emitLoadSlot ctx createBlock Reg.RAX funcSlot
        let doneBlock = jitNewBlock ctx.Cfg
        let callBlock = jitNewBlock ctx.Cfg
        let skipBlock = jitNewBlock ctx.Cfg
        emitMovRR ctx createBlock Reg.RCX Reg.RAX
        emit ctx createBlock (andImm32 Reg.RCX 7)
        jitTerm ctx.Cfg createBlock (CJcc(Cond.CNotZero(Reg.RCX), skipBlock, callBlock))

        let teAddr = Js.IR.LowCodeGen.getTypeErrorThrow()
        if teAddr <> 0L then
            emitStoreCtx ctx skipBlock allocPtrOffset Reg.R12
            let diagReasonAddr = uint64 (int64 Js.IR.LowCodeGen.typeErrorDiagBuf + 16L)
            let diagAuxAddr = uint64 (int64 Js.IR.LowCodeGen.typeErrorDiagBuf + 24L)
            emitMovImm64 ctx skipBlock Reg.RDX diagReasonAddr
            emitMovImm64 ctx skipBlock Reg.RCX 102UL
            emit ctx skipBlock (movMemReg Reg.RDX Reg.RCX)
            emitMovImm64 ctx skipBlock Reg.RDX diagAuxAddr
            emitLoadSlot ctx skipBlock Reg.RCX funcSlot
            emit ctx skipBlock (movMemReg Reg.RDX Reg.RCX)
            emitStackCallAddrWithArgs ctx skipBlock teAddr 1 (fun () ->
                emitLoadSlot ctx skipBlock Reg.RAX funcSlot
                emitPush ctx skipBlock Reg.RAX)
            emitLoadCtx ctx skipBlock Reg.R12 allocPtrOffset
        emitMovImm64 ctx skipBlock Reg.RAX tagUndefined
        jitTerm ctx.Cfg skipBlock (CJmp doneBlock)

        emitLoadSlot ctx callBlock Reg.RAX funcSlot
        emitMovRR ctx callBlock Reg.RCX Reg.RAX
        emit ctx callBlock (X64.movImm64 Reg.RDX (uint64 -8L))
        emit ctx callBlock (x64And Reg.RCX Reg.RDX)
        emit ctx callBlock (X64.addRegReg Reg.RCX Reg.R14)
        let funcOkBlock = jitNewBlock ctx.Cfg
        emit ctx callBlock (movzxRegMemByte Reg.RDX Reg.RCX)
        emit ctx callBlock (X64.subImm32 Reg.RDX 3)
        jitTerm ctx.Cfg callBlock (CJcc(Cond.CNotZero(Reg.RDX), skipBlock, funcOkBlock))

        let needsEnvBlock = jitNewBlock ctx.Cfg
        let codePtrSlot = allocSlot ctx
        emitLoadSlot ctx funcOkBlock Reg.RAX funcSlot
        emitMovRR ctx funcOkBlock Reg.RCX Reg.RAX
        emit ctx funcOkBlock (X64.movImm64 Reg.RDX (uint64 -8L))
        emit ctx funcOkBlock (x64And Reg.RCX Reg.RDX)
        emit ctx funcOkBlock (X64.addRegReg Reg.RCX Reg.R14)
        emit ctx funcOkBlock (mov32RegMemDisp32 Reg.RAX Reg.RCX 4)
        emit ctx funcOkBlock (X64.movImm64 Reg.RDX (uint64 -8L))
        emit ctx funcOkBlock (x64And Reg.RAX Reg.RDX)
        emitMovImm64 ctx funcOkBlock Reg.RDX (uint64 (int64 (Js.Runtime.FuncTable.baseAddress())))
        emit ctx funcOkBlock (X64.addRegReg Reg.RAX Reg.RDX)
        emit ctx funcOkBlock (movRegMem Reg.RAX Reg.RAX)
        emitStoreSlot ctx funcOkBlock codePtrSlot Reg.RAX
        emit ctx funcOkBlock (X64.testRegReg Reg.RAX Reg.RAX)
        jitTerm ctx.Cfg funcOkBlock (CJcc(Cond.CZero(Reg.RAX), skipBlock, needsEnvBlock))
        emitConstructPhase "validate-codeptr" validateBlocksBefore validateLocalsBefore

        let callBlocksBefore = if traceConstructDelta then ctx.Cfg.Blocks.Count else 0
        let callLocalsBefore = if traceConstructDelta then ctx.Locals.Count else 0
        let pushedSlots = actualArgCount + 3
        let needPad = (pushedSlots % 2) <> 0
        if needPad then
            emit ctx needsEnvBlock (X64.subImm32 Reg.RSP 8)
        for i = argSlots.Count - 1 downto 0 do
            emitLoadSlot ctx needsEnvBlock Reg.RAX argSlots.[i]
            emitPush ctx needsEnvBlock Reg.RAX
        emitLoadSlot ctx needsEnvBlock Reg.RAX funcSlot
        emitPush ctx needsEnvBlock Reg.RAX
        let argCount = actualArgCount + 1
        emitMovImm64 ctx needsEnvBlock Reg.RAX (uint64 argCount)
        emitPush ctx needsEnvBlock Reg.RAX
        emitLoadSlot ctx needsEnvBlock Reg.RAX newObjSlot
        emitPush ctx needsEnvBlock Reg.RAX
        emitStoreCtx ctx needsEnvBlock allocPtrOffset Reg.R12
        emitLoadSlot ctx needsEnvBlock Reg.RAX codePtrSlot
        emit ctx needsEnvBlock (X64.callReg Reg.RAX)
        let ctorResultSlot = allocSlot ctx
        emitStoreSlot ctx needsEnvBlock ctorResultSlot Reg.RAX
        let cleanup = pushedSlots * 8 + (if needPad then 8 else 0)
        if cleanup > 0 then
            emit ctx needsEnvBlock (X64.addImm32 Reg.RSP cleanup)
        emitStoreCtx ctx needsEnvBlock allocPtrOffset Reg.R12
        emitConstructPhase "call" callBlocksBefore callLocalsBefore

        let resultBlocksBefore = if traceConstructDelta then ctx.Cfg.Blocks.Count else 0
        let resultLocalsBefore = if traceConstructDelta then ctx.Locals.Count else 0
        let useCtorBlock = jitNewBlock ctx.Cfg
        let useNewObjBlock = jitNewBlock ctx.Cfg
        let checkBlock =
            emitLoadSlot ctx needsEnvBlock Reg.RAX ctorResultSlot
            emitStoreCtx ctx needsEnvBlock allocPtrOffset Reg.R12
            match ctx.Builtins.TryGetAddress "is_ctor_result" with
            | Some addr ->
                emitStackCallAddrWithArgs ctx needsEnvBlock addr 1 (fun () ->
                    emitLoadSlot ctx needsEnvBlock Reg.RAX ctorResultSlot
                    emitPush ctx needsEnvBlock Reg.RAX)
                emitLoadCtx ctx needsEnvBlock Reg.R12 allocPtrOffset
            | None ->
                emitMovImm64 ctx needsEnvBlock Reg.RAX 4UL
            needsEnvBlock
        emitMovRR ctx checkBlock Reg.RCX Reg.RAX
        emit ctx checkBlock (X64.subImm32 Reg.RCX 5)
        jitTerm ctx.Cfg checkBlock (CJcc(Cond.CZero Reg.RCX, useCtorBlock, useNewObjBlock))

        emitLoadSlot ctx useCtorBlock Reg.RAX ctorResultSlot
        jitTerm ctx.Cfg useCtorBlock (CJmp doneBlock)
        emitLoadSlot ctx useNewObjBlock Reg.RAX newObjSlot
        jitTerm ctx.Cfg useNewObjBlock (CJmp doneBlock)
        emitConstructPhase "result-select" resultBlocksBefore resultLocalsBefore

        doneBlock

and private compileJsIrConstructWithPreparedCalleeDirect
    (ctx: BaselineCtx)
    (block: int)
    (mutableLocals: Set<string>)
    (funcSlot: int)
    (protoSlot: int)
    (codePtrSlot: int)
    (args: Js.Compile.JsIR.Expr list)
    : int =
    let mutable curBlock = block
    let argSlots = ResizeArray<int>()

    for arg in args do
        curBlock <- compileJsIrExprDirect ctx curBlock mutableLocals arg
        let s = allocSlot ctx
        emitStoreSlot ctx curBlock s Reg.RAX
        argSlots.Add(s)

    let createBlock =
        emitStoreCtx ctx curBlock allocPtrOffset Reg.R12
        match ctx.Builtins.TryGetAddress "obj_create" with
        | Some addr ->
            emitStackCallAddrWithArgs ctx curBlock addr 1 (fun () ->
                emitLoadSlot ctx curBlock Reg.RAX protoSlot
                emitPush ctx curBlock Reg.RAX)
            emitLoadCtx ctx curBlock Reg.R12 allocPtrOffset
            curBlock
        | None ->
            emitMovImm64 ctx curBlock Reg.RAX tagUndefined
            curBlock
    let newObjSlot = allocSlot ctx
    emitStoreSlot ctx createBlock newObjSlot Reg.RAX

    let actualArgCount = argSlots.Count
    let pushedSlots = actualArgCount + 3
    let needPad = (pushedSlots % 2) <> 0
    let needsEnvBlock = createBlock
    if needPad then
        emit ctx needsEnvBlock (X64.subImm32 Reg.RSP 8)
    for i = argSlots.Count - 1 downto 0 do
        emitLoadSlot ctx needsEnvBlock Reg.RAX argSlots.[i]
        emitPush ctx needsEnvBlock Reg.RAX
    emitLoadSlot ctx needsEnvBlock Reg.RAX funcSlot
    emitPush ctx needsEnvBlock Reg.RAX
    let argCount = actualArgCount + 1
    emitMovImm64 ctx needsEnvBlock Reg.RAX (uint64 argCount)
    emitPush ctx needsEnvBlock Reg.RAX
    emitLoadSlot ctx needsEnvBlock Reg.RAX newObjSlot
    emitPush ctx needsEnvBlock Reg.RAX
    emitStoreCtx ctx needsEnvBlock allocPtrOffset Reg.R12
    emitLoadSlot ctx needsEnvBlock Reg.RAX codePtrSlot
    emit ctx needsEnvBlock (X64.callReg Reg.RAX)
    let ctorResultSlot = allocSlot ctx
    emitStoreSlot ctx needsEnvBlock ctorResultSlot Reg.RAX
    let cleanup = pushedSlots * 8 + (if needPad then 8 else 0)
    if cleanup > 0 then
        emit ctx needsEnvBlock (X64.addImm32 Reg.RSP cleanup)
    emitStoreCtx ctx needsEnvBlock allocPtrOffset Reg.R12

    let useCtorBlock = jitNewBlock ctx.Cfg
    let useNewObjBlock = jitNewBlock ctx.Cfg
    let doneBlock = jitNewBlock ctx.Cfg
    let checkBlock =
        emitLoadSlot ctx needsEnvBlock Reg.RAX ctorResultSlot
        emitStoreCtx ctx needsEnvBlock allocPtrOffset Reg.R12
        match ctx.Builtins.TryGetAddress "is_ctor_result" with
        | Some addr ->
            emitStackCallAddrWithArgs ctx needsEnvBlock addr 1 (fun () ->
                emitLoadSlot ctx needsEnvBlock Reg.RAX ctorResultSlot
                emitPush ctx needsEnvBlock Reg.RAX)
            emitLoadCtx ctx needsEnvBlock Reg.R12 allocPtrOffset
        | None ->
            emitMovImm64 ctx needsEnvBlock Reg.RAX 4UL
        needsEnvBlock
    emitMovRR ctx checkBlock Reg.RCX Reg.RAX
    emit ctx checkBlock (X64.subImm32 Reg.RCX 5)
    jitTerm ctx.Cfg checkBlock (CJcc(Cond.CZero Reg.RCX, useCtorBlock, useNewObjBlock))

    emitLoadSlot ctx useCtorBlock Reg.RAX ctorResultSlot
    jitTerm ctx.Cfg useCtorBlock (CJmp doneBlock)
    emitLoadSlot ctx useNewObjBlock Reg.RAX newObjSlot
    jitTerm ctx.Cfg useNewObjBlock (CJmp doneBlock)

    doneBlock

and private prepareCtorBatchDirect
    (ctx: BaselineCtx)
    (block: int)
    (mutableLocals: Set<string>)
    (targetExpr: Js.Compile.JsIR.Expr)
    : PreparedCtorBatch =
    let prepBlock = compileJsIrExprDirect ctx block mutableLocals targetExpr
    let funcSlot = allocSlot ctx
    emitStoreSlot ctx prepBlock funcSlot Reg.RAX

    let protoBlock =
        let nameVal = uint64 (int64 (Js.Runtime.Heap.get().AllocPermanentStringValue("prototype").Bits))
        emitStoreCtx ctx prepBlock allocPtrOffset Reg.R12
        match ctx.Builtins.TryGetAddress "__fallback_obj_get_by_name" with
        | Some addr ->
            emitStackCallAddrWithArgs ctx prepBlock addr 2 (fun () ->
                emitMovImm64 ctx prepBlock Reg.RAX nameVal
                emitPush ctx prepBlock Reg.RAX
                emitLoadSlot ctx prepBlock Reg.RAX funcSlot
                emitPush ctx prepBlock Reg.RAX)
            emitLoadCtx ctx prepBlock Reg.R12 allocPtrOffset
            prepBlock
        | None ->
            emitMovImm64 ctx prepBlock Reg.RAX tagUndefined
            prepBlock
    let protoSlot = allocSlot ctx
    emitStoreSlot ctx protoBlock protoSlot Reg.RAX

    let doneBlock = jitNewBlock ctx.Cfg
    let callBlock = jitNewBlock ctx.Cfg
    let skipBlock = jitNewBlock ctx.Cfg
    emitLoadSlot ctx protoBlock Reg.RAX funcSlot
    emitMovRR ctx protoBlock Reg.RCX Reg.RAX
    emit ctx protoBlock (andImm32 Reg.RCX 7)
    jitTerm ctx.Cfg protoBlock (CJcc(Cond.CNotZero(Reg.RCX), skipBlock, callBlock))

    let teAddr = Js.IR.LowCodeGen.getTypeErrorThrow()
    if teAddr <> 0L then
        emitStoreCtx ctx skipBlock allocPtrOffset Reg.R12
        let diagReasonAddr = uint64 (int64 Js.IR.LowCodeGen.typeErrorDiagBuf + 16L)
        let diagAuxAddr = uint64 (int64 Js.IR.LowCodeGen.typeErrorDiagBuf + 24L)
        emitMovImm64 ctx skipBlock Reg.RDX diagReasonAddr
        emitMovImm64 ctx skipBlock Reg.RCX 102UL
        emit ctx skipBlock (movMemReg Reg.RDX Reg.RCX)
        emitMovImm64 ctx skipBlock Reg.RDX diagAuxAddr
        emitLoadSlot ctx skipBlock Reg.RCX funcSlot
        emit ctx skipBlock (movMemReg Reg.RDX Reg.RCX)
        emitStackCallAddrWithArgs ctx skipBlock teAddr 1 (fun () ->
            emitLoadSlot ctx skipBlock Reg.RAX funcSlot
            emitPush ctx skipBlock Reg.RAX)
        emitLoadCtx ctx skipBlock Reg.R12 allocPtrOffset
    emitMovImm64 ctx skipBlock Reg.RAX tagUndefined
    jitTerm ctx.Cfg skipBlock (CJmp doneBlock)

    emitLoadSlot ctx callBlock Reg.RAX funcSlot
    emitMovRR ctx callBlock Reg.RCX Reg.RAX
    emit ctx callBlock (X64.movImm64 Reg.RDX (uint64 -8L))
    emit ctx callBlock (x64And Reg.RCX Reg.RDX)
    emit ctx callBlock (X64.addRegReg Reg.RCX Reg.R14)
    let funcOkBlock = jitNewBlock ctx.Cfg
    emit ctx callBlock (movzxRegMemByte Reg.RDX Reg.RCX)
    emit ctx callBlock (X64.subImm32 Reg.RDX 3)
    jitTerm ctx.Cfg callBlock (CJcc(Cond.CNotZero(Reg.RDX), skipBlock, funcOkBlock))

    let needsEnvBlock = jitNewBlock ctx.Cfg
    let codePtrSlot = allocSlot ctx
    emitLoadSlot ctx funcOkBlock Reg.RAX funcSlot
    emitMovRR ctx funcOkBlock Reg.RCX Reg.RAX
    emit ctx funcOkBlock (X64.movImm64 Reg.RDX (uint64 -8L))
    emit ctx funcOkBlock (x64And Reg.RCX Reg.RDX)
    emit ctx funcOkBlock (X64.addRegReg Reg.RCX Reg.R14)
    emit ctx funcOkBlock (mov32RegMemDisp32 Reg.RAX Reg.RCX 4)
    emit ctx funcOkBlock (X64.movImm64 Reg.RDX (uint64 -8L))
    emit ctx funcOkBlock (x64And Reg.RAX Reg.RDX)
    emitMovImm64 ctx funcOkBlock Reg.RDX (uint64 (int64 (Js.Runtime.FuncTable.baseAddress())))
    emit ctx funcOkBlock (X64.addRegReg Reg.RAX Reg.RDX)
    emit ctx funcOkBlock (movRegMem Reg.RAX Reg.RAX)
    emitStoreSlot ctx funcOkBlock codePtrSlot Reg.RAX
    emit ctx funcOkBlock (X64.testRegReg Reg.RAX Reg.RAX)
    jitTerm ctx.Cfg funcOkBlock (CJcc(Cond.CZero(Reg.RAX), skipBlock, needsEnvBlock))

    {
        FuncSlot = funcSlot
        ProtoSlot = protoSlot
        CodePtrSlot = codePtrSlot
        BodyBlock = needsEnvBlock
        DoneBlock = doneBlock
    }

and private compileJsIrCallWithPreparedCalleeDirect
    (ctx: BaselineCtx)
    (block: int)
    (mutableLocals: Set<string>)
    (funcSlot: int)
    (codePtrSlot: int)
    (thisArgOpt: Js.Compile.JsIR.Expr option)
    (args: Js.Compile.JsIR.Expr list)
    : int =
    let mutable curBlock = block
    let argSlots = ResizeArray<int>()

    let thisBlock =
        match thisArgOpt with
        | Some thisExpr -> compileJsIrExprDirect ctx curBlock mutableLocals thisExpr
        | None ->
            emitMovImm64 ctx curBlock Reg.RAX tagUndefined
            curBlock
    let thisSlot = allocSlot ctx
    emitStoreSlot ctx thisBlock thisSlot Reg.RAX
    argSlots.Add(thisSlot)
    curBlock <- thisBlock

    for arg in args do
        curBlock <- compileJsIrExprDirect ctx curBlock mutableLocals arg
        let s = allocSlot ctx
        emitStoreSlot ctx curBlock s Reg.RAX
        argSlots.Add(s)

    let actualArgCount = max 0 (argSlots.Count - 1)
    let pushedSlots = actualArgCount + 3
    let needPad = (pushedSlots % 2) <> 0
    if needPad then
        emit ctx curBlock (X64.subImm32 Reg.RSP 8)
    for i = argSlots.Count - 1 downto 1 do
        emitLoadSlot ctx curBlock Reg.RAX argSlots.[i]
        emitPush ctx curBlock Reg.RAX
    emitLoadSlot ctx curBlock Reg.RAX funcSlot
    emitPush ctx curBlock Reg.RAX
    let argCount = actualArgCount + 1
    emitMovImm64 ctx curBlock Reg.RAX (uint64 argCount)
    emitPush ctx curBlock Reg.RAX
    emitLoadSlot ctx curBlock Reg.RAX thisSlot
    emitPush ctx curBlock Reg.RAX
    emitStoreCtx ctx curBlock allocPtrOffset Reg.R12
    emitLoadSlot ctx curBlock Reg.RAX codePtrSlot
    emit ctx curBlock (X64.callReg Reg.RAX)
    let cleanup = pushedSlots * 8 + (if needPad then 8 else 0)
    if cleanup > 0 then
        emit ctx curBlock (X64.addImm32 Reg.RSP cleanup)
    emitStoreCtx ctx curBlock allocPtrOffset Reg.R12
    curBlock

// ============================================================================
// JsIR Structural Batching
// Recognizers first, then shared preparation helpers, then batch executors.
// ============================================================================

and private storeBatchResultToLocal
    (ctx: BaselineCtx)
    (block: int)
    (name: string)
    : unit =
    ctx.ImplicitUndefinedLocals.Remove(name) |> ignore
    let off = getOrAllocLocal ctx name
    if ctx.BoxedVars.Contains(name) then
        emitBoxWrite ctx block off
    else
        emitStoreSlot ctx block off Reg.RAX
        if ctx.NeedsBoxing.Contains(name) && not (ctx.BoxedVars.Contains(name)) then
            emitBoxVar ctx block off
            ctx.BoxedVars.Add(name) |> ignore

and private isSafePlainCallBatchTarget expr =
    let rec loop expr =
        match expr with
        | EVar _
        | EThis
        | EGlobalThis -> true
        | ERead(baseExpr, Named _, _) -> loop baseExpr
        | _ -> false
    loop expr

and private tryGetPlainCallStmtBatchItem (stmt: Js.Compile.JsIR.Stmt) =
    match stmt with
    | SVarDecl [{ Name = _; Value = Some(ECall(targetExpr, None, _, CallKind.Plain, false)) } as decl] when isSafePlainCallBatchTarget targetExpr ->
        Some(targetExpr, decl)
    | _ -> None

and private tryGetCtorVarDeclStmtBatchItem (stmt: Js.Compile.JsIR.Stmt) =
    let rec isSafeCtorTarget expr =
        match expr with
        | EVar _
        | EThis
        | EGlobalThis -> true
        | ERead(baseExpr, Named _, _) -> isSafeCtorTarget baseExpr
        | _ -> false
    match stmt with
    | SVarDecl [{ Name = _; Value = Some(ECall(targetExpr, None, _, CallKind.Construct, false)) } as decl] when isSafeCtorTarget targetExpr ->
        Some(targetExpr, decl)
    | _ -> None

and private tryGetCtorStmtBatchItem (stmt: Js.Compile.JsIR.Stmt) =
    let rec isSafeNamedChain expr =
        match expr with
        | EVar _
        | EThis
        | EGlobalThis -> true
        | ERead(baseExpr, Named _, _) -> isSafeNamedChain baseExpr
        | _ -> false
    match stmt with
    | SExpr(EAssign(EVar name, ECall(targetExpr, _, args, CallKind.Construct, _)))
        when isSafeNamedChain targetExpr ->
        Some(targetExpr, args, StoreCtorResultInLocal name)
    | SExpr(EWrite(baseExpr, Named prop, ECall(targetExpr, _, args, CallKind.Construct, _), _))
        when isSafeNamedChain baseExpr && isSafeNamedChain targetExpr ->
        Some(targetExpr, args, StoreCtorResultInNamedProp(baseExpr, prop))
    | _ -> None

and private tryGetFunctionInstallStmtBatchItem (stmt: Js.Compile.JsIR.Stmt) =
    match stmt with
    | SExpr(EWrite(baseExpr, Named prop, EFunction fn, _)) ->
        Some(baseExpr, prop, fn)
    | _ -> None

and private tryGetNamedPropWriteStmtBatchItem (stmt: Js.Compile.JsIR.Stmt) =
    match stmt with
    | SExpr(EWrite(baseExpr, Named prop, value, _)) ->
        Some(baseExpr, prop, value)
    | _ -> None

and private tryGetAssignedFunctionStmtBatchItem (stmt: Js.Compile.JsIR.Stmt) =
    match stmt with
    | SExpr(EAssign(EVar name, EFunction fn)) ->
        Some(name, fn)
    | _ -> None

/// Scan a consecutive stmt run where every item matches the same invariant key.
/// The caller decides what "same shape" means; this helper just centralizes the forward scan.
and private tryScanStmtBatchRun
    (stmtsArr: Js.Compile.JsIR.Stmt array)
    (stmtIdx: int)
    (tryGetItem: Js.Compile.JsIR.Stmt -> 'T option)
    (sameRun: 'T -> 'T -> bool)
    : 'T list option =
    match tryGetItem stmtsArr.[stmtIdx] with
    | None -> None
    | Some firstItem ->
        let items = ResizeArray<'T>()
        items.Add(firstItem)
        let mutable scanIdx = stmtIdx + 1
        let mutable scanning = true
        while scanning && scanIdx < stmtsArr.Length do
            match tryGetItem stmtsArr.[scanIdx] with
            | Some item when sameRun firstItem item ->
                items.Add(item)
                scanIdx <- scanIdx + 1
            | _ ->
                scanning <- false
        Some(List.ofSeq items)

and private tryMatchStmtBatchAt
    (stmtsArr: Js.Compile.JsIR.Stmt array)
    (stmtIdx: int)
    : StmtBatchMatch option =
    match
        tryScanStmtBatchRun stmtsArr stmtIdx tryGetCtorStmtBatchItem (fun (firstExpr, _, _) (targetExpr, _, _) -> targetExpr = firstExpr)
    with
    | Some((firstTargetExpr, _, _) :: _ as items) when items.Length >= 2 ->
        let ctorItems = items |> List.map (fun (_, args, target) -> args, target)
        Some(CtorStmtBatch(firstTargetExpr, ctorItems))
    | _ ->
        match
            tryScanStmtBatchRun stmtsArr stmtIdx tryGetPlainCallStmtBatchItem (fun (firstTarget, _) (targetExpr, _) -> targetExpr = firstTarget)
        with
        | Some((firstTargetExpr, _) :: _ as items) when items.Length >= 2 ->
            let decls = items |> List.map snd
            Some(PlainCallVarInitBatch(firstTargetExpr, decls))
        | _ ->
            match
                tryScanStmtBatchRun stmtsArr stmtIdx tryGetCtorVarDeclStmtBatchItem (fun (firstTarget, _) (targetExpr, _) -> targetExpr = firstTarget)
            with
            | Some((firstTargetExpr, _) :: _ as items) when items.Length >= 2 ->
                let decls = items |> List.map snd
                Some(CtorVarInitBatch(firstTargetExpr, decls))
            | _ ->
                match
                    tryScanStmtBatchRun stmtsArr stmtIdx tryGetFunctionInstallStmtBatchItem (fun (firstBaseExpr, _, _) (baseExpr, _, _) -> baseExpr = firstBaseExpr)
                with
                | Some((firstBaseExpr, _, _) :: _ as items) when items.Length >= 2 ->
                    let installItems = items |> List.map (fun (_, prop, fn) -> prop, fn)
                    Some(FunctionInstallBatch(firstBaseExpr, installItems))
                | _ ->
                    match
                        tryScanStmtBatchRun stmtsArr stmtIdx tryGetNamedPropWriteStmtBatchItem (fun (firstBaseExpr, _, _) (baseExpr, _, _) -> baseExpr = firstBaseExpr)
                    with
                    | Some((firstBaseExpr, _, _) :: _ as items) when items.Length >= 2 ->
                        let writeItems = items |> List.map (fun (_, prop, value) -> prop, value)
                        Some(NamedPropWriteBatch(firstBaseExpr, writeItems))
                    | _ -> None
                    |> function
                        | Some batch -> Some batch
                        | None ->
                            match tryScanStmtBatchRun stmtsArr stmtIdx tryGetAssignedFunctionStmtBatchItem (fun _ _ -> true) with
                            | Some(_ :: _ as items) when items.Length >= 2 ->
                                Some(AssignedFunctionBatch(items))
                            | _ -> None

and private tryCompileStmtBatchAt
    (ctx: BaselineCtx)
    (curBlock: int)
    (mutableLocals: Set<string>)
    (stmtsArr: Js.Compile.JsIR.Stmt array)
    (stmtIdx: int)
    : (int * int) option =
    match tryMatchStmtBatchAt stmtsArr stmtIdx with
    | Some(CtorStmtBatch(targetExpr, items)) ->
        tryCompileCtorStmtBatchDirect ctx curBlock mutableLocals items targetExpr
        |> Option.map (fun batchEnd -> batchEnd, items.Length)
    | Some(PlainCallVarInitBatch(_, decls)) ->
        tryCompilePlainCallVarInitBatchDirect ctx curBlock mutableLocals decls
        |> Option.map (fun batchEnd -> batchEnd, decls.Length)
    | Some(CtorVarInitBatch(_, decls)) ->
        tryCompileCtorVarInitBatchDirect ctx curBlock mutableLocals decls
        |> Option.map (fun batchEnd -> batchEnd, decls.Length)
    | Some(FunctionInstallBatch(baseExpr, items)) ->
        tryCompileFunctionInstallStmtBatchDirect ctx curBlock baseExpr items
        |> Option.map (fun batchEnd -> batchEnd, items.Length)
    | Some(NamedPropWriteBatch(baseExpr, items)) ->
        tryCompileNamedPropWriteStmtBatchDirect ctx curBlock mutableLocals baseExpr items
        |> Option.map (fun batchEnd -> batchEnd, items.Length)
    | Some(AssignedFunctionBatch(items)) ->
        tryCompileAssignedFunctionStmtBatchDirect ctx curBlock items
        |> Option.map (fun batchEnd -> batchEnd, items.Length)
    | None -> None

and private preparePlainCallBatchDirect
    (ctx: BaselineCtx)
    (block: int)
    (mutableLocals: Set<string>)
    (targetExpr: Js.Compile.JsIR.Expr)
    : PreparedCallBatch =
    let prepBlock = compileJsIrExprDirect ctx block mutableLocals targetExpr
    let funcSlot = allocSlot ctx
    emitStoreSlot ctx prepBlock funcSlot Reg.RAX

    emitLoadSlot ctx prepBlock Reg.RAX funcSlot
    let callBlock = jitNewBlock ctx.Cfg
    let skipNotHeapBlock = jitNewBlock ctx.Cfg
    let skipNotFunctionBlock = jitNewBlock ctx.Cfg
    let skipNoCodeBlock = jitNewBlock ctx.Cfg
    let doneBlock = jitNewBlock ctx.Cfg
    emitMovRR ctx prepBlock Reg.RCX Reg.RAX
    emit ctx prepBlock (andImm32 Reg.RCX 7)
    jitTerm ctx.Cfg prepBlock (CJcc(Cond.CNotZero(Reg.RCX), skipNotHeapBlock, callBlock))

    let teAddr = Js.IR.LowCodeGen.getTypeErrorThrow()
    let emitSkipBlock (blockId: int) (reasonCode: uint64) (emitAux: unit -> unit) =
        if teAddr <> 0L then
            emitStoreCtx ctx blockId allocPtrOffset Reg.R12
            let diagReasonAddr = uint64 (int64 Js.IR.LowCodeGen.typeErrorDiagBuf + 16L)
            let diagAuxAddr = uint64 (int64 Js.IR.LowCodeGen.typeErrorDiagBuf + 24L)
            emitMovImm64 ctx blockId Reg.RDX diagReasonAddr
            emitMovImm64 ctx blockId Reg.RCX reasonCode
            emit ctx blockId (movMemReg Reg.RDX Reg.RCX)
            emitMovImm64 ctx blockId Reg.RDX diagAuxAddr
            emitAux()
            emit ctx blockId (movMemReg Reg.RDX Reg.RCX)
            emitStackCallAddrWithArgs ctx blockId teAddr 1 (fun () ->
                emitLoadSlot ctx blockId Reg.RAX funcSlot
                emitPush ctx blockId Reg.RAX)
            emitLoadCtx ctx blockId Reg.R12 allocPtrOffset
        emitMovImm64 ctx blockId Reg.RAX tagUndefined
        jitTerm ctx.Cfg blockId (CJmp doneBlock)

    emitSkipBlock skipNotHeapBlock 102UL (fun () -> emitLoadSlot ctx skipNotHeapBlock Reg.RCX funcSlot)

    emitLoadSlot ctx callBlock Reg.RAX funcSlot
    emitMovRR ctx callBlock Reg.RCX Reg.RAX
    emit ctx callBlock (X64.movImm64 Reg.RDX (uint64 -8L))
    emit ctx callBlock (x64And Reg.RCX Reg.RDX)
    emit ctx callBlock (X64.addRegReg Reg.RCX Reg.R14)
    let fwdCheckBlock = jitNewBlock ctx.Cfg
    let fwdFollowBlock = jitNewBlock ctx.Cfg
    let funcOkBlock = jitNewBlock ctx.Cfg
    jitTerm ctx.Cfg callBlock (CJmp fwdCheckBlock)

    emit ctx fwdCheckBlock (movzxRegMemByte Reg.RDX Reg.RCX)
    emit ctx fwdCheckBlock (X64.subImm32 Reg.RDX 7)
    jitTerm ctx.Cfg fwdCheckBlock (CJcc(Cond.CZero(Reg.RDX), fwdFollowBlock, funcOkBlock))

    emit ctx fwdFollowBlock (mov32RegMemDisp32 Reg.RAX Reg.RCX 4)
    emitStoreSlot ctx fwdFollowBlock funcSlot Reg.RAX
    emitMovRR ctx fwdFollowBlock Reg.RCX Reg.RAX
    emit ctx fwdFollowBlock (X64.movImm64 Reg.RDX (uint64 -8L))
    emit ctx fwdFollowBlock (x64And Reg.RCX Reg.RDX)
    emit ctx fwdFollowBlock (X64.addRegReg Reg.RCX Reg.R14)
    jitTerm ctx.Cfg fwdFollowBlock (CJmp fwdCheckBlock)

    let callClassBlock = jitNewBlock ctx.Cfg
    emit ctx funcOkBlock (movzxRegMemByte Reg.RDX Reg.RCX)
    emit ctx funcOkBlock (X64.subImm32 Reg.RDX 3)
    jitTerm ctx.Cfg funcOkBlock (CJcc(Cond.CNotZero(Reg.RDX), skipNotFunctionBlock, callClassBlock))

    emitSkipBlock skipNotFunctionBlock 103UL (fun () -> emitLoadSlot ctx skipNotFunctionBlock Reg.RCX funcSlot)

    let needsEnvBlock = jitNewBlock ctx.Cfg
    let codePtrSlot = allocSlot ctx
    let funcIdxSlot = allocSlot ctx
    emitLoadSlot ctx callClassBlock Reg.RAX funcSlot
    emitMovRR ctx callClassBlock Reg.RCX Reg.RAX
    emit ctx callClassBlock (X64.movImm64 Reg.RDX (uint64 -8L))
    emit ctx callClassBlock (x64And Reg.RCX Reg.RDX)
    emit ctx callClassBlock (X64.addRegReg Reg.RCX Reg.R14)
    emit ctx callClassBlock (mov32RegMemDisp32 Reg.RAX Reg.RCX 4)
    emitStoreSlot ctx callClassBlock funcIdxSlot Reg.RAX
    emit ctx callClassBlock (X64.movImm64 Reg.RDX (uint64 -8L))
    emit ctx callClassBlock (x64And Reg.RAX Reg.RDX)
    emitMovImm64 ctx callClassBlock Reg.RDX (uint64 (int64 (Js.Runtime.FuncTable.baseAddress())))
    emit ctx callClassBlock (X64.addRegReg Reg.RAX Reg.RDX)
    emit ctx callClassBlock (movRegMem Reg.RAX Reg.RAX)
    emitStoreSlot ctx callClassBlock codePtrSlot Reg.RAX
    emit ctx callClassBlock (X64.testRegReg Reg.RAX Reg.RAX)
    jitTerm ctx.Cfg callClassBlock (CJcc(Cond.CZero(Reg.RAX), skipNoCodeBlock, needsEnvBlock))

    emitSkipBlock skipNoCodeBlock 104UL (fun () -> emitLoadSlot ctx skipNoCodeBlock Reg.RCX funcIdxSlot)

    {
        FuncSlot = funcSlot
        CodePtrSlot = codePtrSlot
        BodyBlock = needsEnvBlock
        DoneBlock = doneBlock
    }

and private tryCompilePlainCallVarInitBatchDirect
    (ctx: BaselineCtx)
    (block: int)
    (mutableLocals: Set<string>)
    (decls: Js.Compile.JsIR.VarInit list)
    : int option =
    let sameCallBatch =
        if decls.Length >= 2 then
            let tryGetCallParts (decl: Js.Compile.JsIR.VarInit) =
                match decl.Value with
                | Some(ECall(targetExpr, None, args, CallKind.Plain, false)) when isSafePlainCallBatchTarget targetExpr -> Some(targetExpr, args)
                | _ -> None
            match decls |> List.map tryGetCallParts with
            | (Some(firstTarget, _)) :: rest when rest |> List.forall (function Some(targetExpr, _) when targetExpr = firstTarget -> true | _ -> false) ->
                Some(firstTarget, decls |> List.choose tryGetCallParts |> List.map snd)
            | _ -> None
        else None

    match sameCallBatch with
    | None -> None
    | Some(targetExpr, argLists) ->
        let prepared = preparePlainCallBatchDirect ctx block mutableLocals targetExpr
        let mutable batchBlock = prepared.BodyBlock
        for decl, args in List.zip decls argLists do
            let b1 = compileJsIrCallWithPreparedCalleeDirect ctx batchBlock mutableLocals prepared.FuncSlot prepared.CodePtrSlot None args
            storeBatchResultToLocal ctx b1 decl.Name
            batchBlock <- b1
        if ctx.Cfg.Blocks.[batchBlock].Term.IsNone then
            jitTerm ctx.Cfg batchBlock (CJmp prepared.DoneBlock)
        emitMovImm64 ctx prepared.DoneBlock Reg.RAX tagUndefined
        Some prepared.DoneBlock

and private tryCompileFunctionInstallStmtBatchDirect
    (ctx: BaselineCtx)
    (block: int)
    (baseExpr: Js.Compile.JsIR.Expr)
    (items: (string * Js.Compile.JsIR.FuncDef) list)
    : int option =
    if items.Length < 2 then
        None
    else
        match tryCompileJsIrNamedReadChainViaFallback ctx block baseExpr with
        | None -> None
        | Some baseBlock ->
            let objSlot = allocSlot ctx
            emitStoreSlot ctx baseBlock objSlot Reg.RAX
            let mutable curBlock = baseBlock
            for (prop, fn) in items do
                curBlock <- compileJsIrFunctionValueDirect ctx curBlock None fn.Name fn
                curBlock <- compileNamedPropSetFromValueInRax ctx curBlock objSlot prop
            Some curBlock

and private tryCompileNamedPropWriteStmtBatchDirect
    (ctx: BaselineCtx)
    (block: int)
    (mutableLocals: Set<string>)
    (baseExpr: Js.Compile.JsIR.Expr)
    (items: (string * Js.Compile.JsIR.Expr) list)
    : int option =
    if items.Length < 2 then
        None
    else
        match tryCompileJsIrNamedReadChainViaFallback ctx block baseExpr with
        | None -> None
        | Some baseBlock ->
            let objSlot = allocSlot ctx
            emitStoreSlot ctx baseBlock objSlot Reg.RAX
            let mutable curBlock = baseBlock
            for (prop, valueExpr) in items do
                curBlock <-
                    match valueExpr with
                    | ((ERead(_, Named _, _)) as rhsRead) ->
                        match tryCompileJsIrNamedReadChainViaFallback ctx curBlock rhsRead with
                        | Some fastBlock -> fastBlock
                        | None -> compileJsIrExprDirect ctx curBlock mutableLocals valueExpr
                    | _ ->
                        compileJsIrExprDirect ctx curBlock mutableLocals valueExpr
                curBlock <- compileNamedPropSetFromValueInRax ctx curBlock objSlot prop
            Some curBlock

and private tryCompileAssignedFunctionStmtBatchDirect
    (ctx: BaselineCtx)
    (block: int)
    (items: (string * Js.Compile.JsIR.FuncDef) list)
    : int option =
    if items.Length < 2 then
        None
    else
        let availableCaptures = getAvailableCapturesSet ctx
        let mutable curBlock = block
        for (name, fn) in items do
            curBlock <-
                compileJsIrFunctionValueWithCapturesDirect
                    ctx
                    availableCaptures
                    curBlock
                    (Some name)
                    (Some name)
                    fn
        Some curBlock

and private tryCompileCtorStmtBatchDirect
    (ctx: BaselineCtx)
    (block: int)
    (mutableLocals: Set<string>)
    (items: (Js.Compile.JsIR.Expr list * CtorStmtBatchTarget) list)
    (targetExpr: Js.Compile.JsIR.Expr)
    : int option =
    if items.Length < 2 then
        None
    else
        let prepared = prepareCtorBatchDirect ctx block mutableLocals targetExpr
        let mutable batchBlock = prepared.BodyBlock
        for ctorArgs, target in items do
            let b1 =
                match target with
                | StoreCtorResultInLocal _ ->
                    compileJsIrConstructWithPreparedCalleeDirect ctx batchBlock mutableLocals prepared.FuncSlot prepared.ProtoSlot prepared.CodePtrSlot ctorArgs
                | StoreCtorResultInNamedProp(baseExpr, prop) ->
                    let baseBlock =
                        match tryCompileJsIrNamedReadChainViaFallback ctx batchBlock baseExpr with
                        | Some b -> b
                        | None -> compileJsIrExprDirect ctx batchBlock mutableLocals baseExpr
                    let objSlot = allocSlot ctx
                    emitStoreSlot ctx baseBlock objSlot Reg.RAX
                    let valueBlock = compileJsIrConstructWithPreparedCalleeDirect ctx baseBlock mutableLocals prepared.FuncSlot prepared.ProtoSlot prepared.CodePtrSlot ctorArgs
                    compileNamedPropSetFromValueInRax ctx valueBlock objSlot prop
            match target with
            | StoreCtorResultInLocal name ->
                storeBatchResultToLocal ctx b1 name
            | StoreCtorResultInNamedProp _ -> ()
            batchBlock <- b1
        if ctx.Cfg.Blocks.[batchBlock].Term.IsNone then
            jitTerm ctx.Cfg batchBlock (CJmp prepared.DoneBlock)
        emitMovImm64 ctx prepared.DoneBlock Reg.RAX tagUndefined
        Some prepared.DoneBlock

and private tryCompileCtorVarInitBatchDirect
    (ctx: BaselineCtx)
    (block: int)
    (mutableLocals: Set<string>)
    (decls: Js.Compile.JsIR.VarInit list)
    : int option =
    let rec isSafeCtorTarget expr =
        match expr with
        | EVar _
        | EThis
        | EGlobalThis -> true
        | ERead(baseExpr, Named _, _) -> isSafeCtorTarget baseExpr
        | _ -> false
    let sameCtorBatch =
        if decls.Length >= 2 then
            let tryGetCtorParts (decl: Js.Compile.JsIR.VarInit) =
                match decl.Value with
                | Some(ECall(targetExpr, _, args, CallKind.Construct, _)) when isSafeCtorTarget targetExpr -> Some(targetExpr, args)
                | _ -> None
            match decls |> List.map tryGetCtorParts with
            | (Some(firstTarget, _)) :: rest when rest |> List.forall (function Some(targetExpr, _) when targetExpr = firstTarget -> true | _ -> false) ->
                Some(firstTarget, decls |> List.choose tryGetCtorParts |> List.map snd)
            | _ -> None
        else None

    match sameCtorBatch with
    | None -> None
    | Some(targetExpr, ctorArgsList) ->
        let prepared = prepareCtorBatchDirect ctx block mutableLocals targetExpr
        let mutable batchBlock = prepared.BodyBlock
        for decl, ctorArgs in List.zip decls ctorArgsList do
            let b1 = compileJsIrConstructWithPreparedCalleeDirect ctx batchBlock mutableLocals prepared.FuncSlot prepared.ProtoSlot prepared.CodePtrSlot ctorArgs
            storeBatchResultToLocal ctx b1 decl.Name
            batchBlock <- b1
        if ctx.Cfg.Blocks.[batchBlock].Term.IsNone then
            jitTerm ctx.Cfg batchBlock (CJmp prepared.DoneBlock)
        emitMovImm64 ctx prepared.DoneBlock Reg.RAX tagUndefined
        Some prepared.DoneBlock

and private tryMatchObjectAliasSequence (expr: Js.Compile.JsIR.Expr) =
    match expr with
    | ESequence items ->
        match List.rev items with
        | EVar objName :: restRev ->
            let writes = List.rev restRev
            if writes |> List.forall (function | EWrite(EVar name, _, _, _) when name = objName -> true | _ -> false) then
                Some(objName, writes)
            else
                None
        | _ -> None
    | _ -> None

and private compileJsIrWriteToLocalObjectDirect
    (ctx: BaselineCtx)
    (block: int)
    (mutableLocals: Set<string>)
    (objName: string)
    (key: Js.Compile.JsIR.PropertyKey)
    (value: Js.Compile.JsIR.Expr)
    : int =
    let objLocalSlot = getOrAllocLocal ctx objName
    let objHl = HL.Var(src objName)
    let materializeObjSlot (curBlock: int) =
        if ctx.BoxedVars.Contains(objName) then
            let objValueSlot = allocSlot ctx
            emitLoadSlot ctx curBlock Reg.RAX objLocalSlot
            emitBoxDeref ctx curBlock
            emitStoreSlot ctx curBlock objValueSlot Reg.RAX
            curBlock, objValueSlot
        else
            curBlock, objLocalSlot
    match key with
    | Named name ->
        match value with
        | EFunction fn ->
            let b1 = compileJsIrFunctionValueDirect ctx block None fn.Name fn
            let (b2, objSlot) = materializeObjSlot b1
            compileNamedPropSetFromValueInRax ctx b2 objSlot name
        | ((ERead(_, Named _, _)) as rhsRead) ->
            let b1 =
                match tryCompileJsIrNamedReadChainViaFallback ctx block rhsRead with
                | Some fastBlock -> fastBlock
                | None -> compileJsIrExprDirect ctx block mutableLocals rhsRead
            let (b2, objSlot) = materializeObjSlot b1
            compileNamedPropSetFromValueInRax ctx b2 objSlot name
        | _ ->
            let b1 = compileJsIrExprDirect ctx block mutableLocals value
            let (b2, objSlot) = materializeObjSlot b1
            compileNamedPropSetFromValueInRax ctx b2 objSlot name
    | Computed(ELiteral(LString name)) ->
        match value with
        | EFunction fn ->
            let b1 = compileJsIrFunctionValueDirect ctx block None fn.Name fn
            let (b2, objSlot) = materializeObjSlot b1
            compileNamedPropSetFromValueInRax ctx b2 objSlot name
        | ((ERead(_, Named _, _)) as rhsRead) ->
            let b1 =
                match tryCompileJsIrNamedReadChainViaFallback ctx block rhsRead with
                | Some fastBlock -> fastBlock
                | None -> compileJsIrExprDirect ctx block mutableLocals rhsRead
            let (b2, objSlot) = materializeObjSlot b1
            compileNamedPropSetFromValueInRax ctx b2 objSlot name
        | _ ->
            let b1 = compileJsIrExprDirect ctx block mutableLocals value
            let (b2, objSlot) = materializeObjSlot b1
            compileNamedPropSetFromValueInRax ctx b2 objSlot name
    | Computed keyExpr ->
        let (b1, keyHl) = compileJsIrExprToTempLocal ctx block mutableLocals keyExpr
        let (b2, valueHl) = compileJsIrExprToTempLocal ctx b1 mutableLocals value
        compileDynPropSet ctx b2 objHl keyHl valueHl
    | Private pid ->
        let (b1, valueHl) = compileJsIrExprToTempLocal ctx block mutableLocals value
        compileDynPropSet ctx b1 objHl (HL.Lit(HL.LFloat(float pid))) valueHl

and private tryCompileObjectAliasSequenceVarInitDirect
    (ctx: BaselineCtx)
    (block: int)
    (mutableLocals: Set<string>)
    (decl: Js.Compile.JsIR.VarInit)
    : int option =
    match decl.Value with
    | Some initExpr ->
        match tryMatchObjectAliasSequence initExpr with
        | Some(objName, writes) ->
            let mutable curBlock = block
            for writeExpr in writes do
                match writeExpr with
                | EWrite(EVar _, key, value, _) ->
                    curBlock <- compileJsIrWriteToLocalObjectDirect ctx curBlock mutableLocals objName key value
                | _ -> ()
            Some (compileExpr ctx curBlock (HL.Var(src objName)))
        | None -> None
    | None -> None

and private compileJsIrExprToTempLocal (ctx: BaselineCtx) (block: int) (mutableLocals: Set<string>) (expr: Js.Compile.JsIR.Expr) : int * HL.Expr =
    let b1 = compileJsIrExprDirect ctx block mutableLocals expr
    let tmpName = freshJsIrTempName()
    let off = getOrAllocLocal ctx tmpName
    emitStoreSlot ctx b1 off Reg.RAX
    (b1, HL.Var(src tmpName))

and private emitJsTruthyBranchFromRax (ctx: BaselineCtx) (block: int) (trueBlock: int) (falseBlock: int) =
    emitMovRR ctx block Reg.RCX Reg.RAX

    let checkFalse = jitNewBlock ctx.Cfg
    emitMovImm64 ctx block Reg.RDX 0UL
    jitTerm ctx.Cfg block (CJcc(Cond.CEqual(Reg.RCX, Reg.RDX), falseBlock, checkFalse))

    emitMovImm64 ctx checkFalse Reg.RDX (uint64 tagFalse)
    let checkNull = jitNewBlock ctx.Cfg
    jitTerm ctx.Cfg checkFalse (CJcc(Cond.CEqual(Reg.RCX, Reg.RDX), falseBlock, checkNull))

    emitMovImm64 ctx checkNull Reg.RDX (uint64 tagNull)
    let checkUndef = jitNewBlock ctx.Cfg
    jitTerm ctx.Cfg checkNull (CJcc(Cond.CEqual(Reg.RCX, Reg.RDX), falseBlock, checkUndef))

    emitMovImm64 ctx checkUndef Reg.RDX (uint64 tagUndefined)
    let checkSmiZero = jitNewBlock ctx.Cfg
    jitTerm ctx.Cfg checkUndef (CJcc(Cond.CEqual(Reg.RCX, Reg.RDX), falseBlock, checkSmiZero))

    emitMovImm64 ctx checkSmiZero Reg.RDX (smiTag 0L)
    jitTerm ctx.Cfg checkSmiZero (CJcc(Cond.CEqual(Reg.RCX, Reg.RDX), falseBlock, trueBlock))

and private emitJsTruthyToBoolInRax (ctx: BaselineCtx) (block: int) (truthyTag: uint64) (falseyTag: uint64) =
    let truthyBlock = jitNewBlock ctx.Cfg
    let falseyBlock = jitNewBlock ctx.Cfg
    let doneBlock = jitNewBlock ctx.Cfg
    emitJsTruthyBranchFromRax ctx block truthyBlock falseyBlock
    emitMovImm64 ctx truthyBlock Reg.RAX truthyTag
    jitTerm ctx.Cfg truthyBlock (CJmp doneBlock)
    emitMovImm64 ctx falseyBlock Reg.RAX falseyTag
    jitTerm ctx.Cfg falseyBlock (CJmp doneBlock)
    doneBlock

and private emitJsIrCondBranchDirect
    (ctx: BaselineCtx)
    (block: int)
    (mutableLocals: Set<string>)
    (cond: Js.Compile.JsIR.Expr)
    (trueBlock: int)
    (falseBlock: int)
    : unit =
    match cond with
    | EUnary(Js.Lang.Ast.UnaryOp.Not, inner) ->
        emitJsIrCondBranchDirect ctx block mutableLocals inner falseBlock trueBlock
    | _ ->
        let b1 = compileJsIrExprDirect ctx block mutableLocals cond
        emitJsTruthyBranchFromRax ctx b1 trueBlock falseBlock

and private initJsIrMainScriptBindings (ctx: BaselineCtx) (block: int) =
    let thisOff = getOrAllocLocal ctx "this"
    let b1 = compileExpr ctx block (HL.Builtin("load_global_this", []))
    emitStoreSlot ctx b1 thisOff Reg.RAX
    b1

and private tryFindLabelTarget (ctx: BaselineCtx) (label: string) =
    ctx.LabelTargets.ToArray()
    |> Array.tryPick (fun (name, targets) -> if name = label then Some targets else None)

and private jsIrExprContainsTypeOf (expr: Js.Compile.JsIR.Expr) =
    let rec loop expr =
        match expr with
        | ETypeOf _
        | EUnary(Js.Lang.Ast.UnaryOp.TypeOf, _) -> true
        | ERead(baseExpr, Computed key, _)
        | EDelete(baseExpr, Computed key) ->
            loop baseExpr || loop key
        | EWrite(baseExpr, Computed key, value, _) ->
            loop baseExpr || loop key || loop value
        | ERead(baseExpr, _, _)
        | EDelete(baseExpr, _) ->
            loop baseExpr
        | EWrite(baseExpr, _, value, _) ->
            loop baseExpr || loop value
        | ECall(target, thisArg, args, _, _) ->
            loop target
            || (thisArg |> Option.exists loop)
            || (args |> List.exists loop)
        | EAwait inner
        | EUnary(_, inner) -> loop inner
        | EYield inner -> inner |> Option.exists loop
        | EBinary(_, a, b)
        | EAssign(a, b)
        | EInstanceOf(a, b)
        | EIn(a, b) -> loop a || loop b
        | EConditional(c, t, e) -> loop c || loop t || loop e
        | ESequence items
        | EArray items -> items |> List.exists loop
        | EObject props -> props |> List.exists (fun (_, v) -> loop v)
        | EFunction fn -> fn.Body |> List.exists jsIrStmtContainsTypeOf
        | ELiteral _
        | EVar _
        | EThis
        | EGlobalThis -> false
    loop expr

and private jsIrStmtContainsTypeOf (stmt: Js.Compile.JsIR.Stmt) =
    match stmt with
    | SExpr expr
    | SExportDefault expr
    | SThrow expr -> jsIrExprContainsTypeOf expr
    | SBlock body
    | SLabel(_, body)
    | SWith(_, body) -> body |> List.exists jsIrStmtContainsTypeOf
    | SVarDecl decls ->
        decls |> List.exists (fun d -> d.Value |> Option.exists jsIrExprContainsTypeOf)
    | SFunctionDecl(_, fn) -> fn.Body |> List.exists jsIrStmtContainsTypeOf
    | SReturn value -> value |> Option.exists jsIrExprContainsTypeOf
    | SIf(cond, thn, els) ->
        jsIrExprContainsTypeOf cond
        || (thn |> List.exists jsIrStmtContainsTypeOf)
        || (els |> Option.exists (List.exists jsIrStmtContainsTypeOf))
    | STry(body, catchClause, finallyBody) ->
        (body |> List.exists jsIrStmtContainsTypeOf)
        || (catchClause |> Option.exists (fun c -> c.Body |> List.exists jsIrStmtContainsTypeOf))
        || (finallyBody |> Option.exists (List.exists jsIrStmtContainsTypeOf))
    | SSwitch(expr, cases) ->
        jsIrExprContainsTypeOf expr
        || (cases |> List.exists (fun c ->
            (c.Test |> Option.exists jsIrExprContainsTypeOf)
            || (c.Body |> List.exists jsIrStmtContainsTypeOf)))
    | SLoop(_, init, cond, step, body) ->
        (init |> Option.exists jsIrStmtContainsTypeOf)
        || (cond |> Option.exists jsIrExprContainsTypeOf)
        || (step |> Option.exists jsIrExprContainsTypeOf)
        || (body |> List.exists jsIrStmtContainsTypeOf)
    | SExportNamed _
    | SBreak _
    | SContinue _ -> false

and private compileJsIrStmtListDirect (ctx: BaselineCtx) (block: int) (mutableLocals: Set<string>) (stmts: Js.Compile.JsIR.Stmt list) : int =
    let mutable curBlock = block
    let mutable cachedFunctionDeclCaptures : Set<string> option = None
    let stmtsArr = List.toArray stmts
    let traceStmtDeltaEnabled =
        match blTraceFtIdx with
        | Some traceFtIdx when traceFtIdx = ctx.FtIdx -> true
        | _ -> false
    let emitStmtDelta label blocksBefore localsBefore pendingBefore =
        if traceStmtDeltaEnabled then
            eprintfn "[baseline-jsir-stmt-delta] ft=%d kind=%s dBlocks=%d dLocals=%d dPending=%d"
                ctx.FtIdx label
                (ctx.Cfg.Blocks.Count - blocksBefore)
                (ctx.Locals.Count - localsBefore)
                (pendingFunctions.Count - pendingBefore)
    let traceStmtShape stmt =
        match stmt with
        | SVarDecl [{ Name = name; Value = Some initExpr }] ->
            sprintf "VarDecl1(%s=%s)" name (Js.Compile.JsIR.Pretty.exprShape 4 initExpr)
        | SVarDecl [{ Name = name; Value = None }] ->
            sprintf "VarDecl1(%s=none)" name
        | SExpr expr ->
            sprintf "Expr(%s)" (Js.Compile.JsIR.Pretty.exprShape 4 expr)
        | _ ->
            Js.Compile.JsIR.Pretty.stmtShape 3 stmt
    let traceLargeStmtProgress =
        match blTraceFtIdx with
        | Some traceFtIdx when traceFtIdx = ctx.FtIdx && stmts.Length >= 2000 -> true
        | _ -> false
    let traceFineStmtWindow =
        match blTraceFtIdx with
        | Some traceFtIdx when traceFtIdx = ctx.FtIdx ->
            match blTraceStmtStart, blTraceStmtEnd with
            | Some startIdx, Some endIdx when startIdx <= endIdx -> Some(startIdx, endIdx)
            | _ when stmts.Length >= 10000 -> Some(6500, 7250)
            | _ -> None
        | _ -> None
    let isFineStmtIndex idx =
        match traceFineStmtWindow with
        | Some(startIdx, endIdx) -> idx >= startIdx && idx <= endIdx
        | None -> false
    let traceSmallBody idx (body: Js.Compile.JsIR.Stmt list) =
        isFineStmtIndex idx && body.Length <= 8
    let emitFineInnerTrace path stmt blocksBefore localsBefore pendingBefore tempsBefore =
        eprintfn "[baseline-jsir-fine-inner] ft=%d stmt=%s shape=%s dBlocks=%d dLocals=%d dPending=%d dTemps=%d"
            ctx.FtIdx path (traceStmtShape stmt)
            (ctx.Cfg.Blocks.Count - blocksBefore)
            (ctx.Locals.Count - localsBefore)
            (pendingFunctions.Count - pendingBefore)
            (jsIrTempAllocCounter - tempsBefore)
    let emitFineNestedTrace path stmt blocksBefore localsBefore pendingBefore tempsBefore =
        eprintfn "[baseline-jsir-fine-inner2] ft=%d stmt=%s shape=%s dBlocks=%d dLocals=%d dPending=%d dTemps=%d"
            ctx.FtIdx path (traceStmtShape stmt)
            (ctx.Cfg.Blocks.Count - blocksBefore)
            (ctx.Locals.Count - localsBefore)
            (pendingFunctions.Count - pendingBefore)
            (jsIrTempAllocCounter - tempsBefore)
    let emitFineStmtPre stmtIdx stmt fineBeforeBlocks fineBeforeLocals fineBeforePending =
        let rec stmtFineDetail stmt =
            match stmt with
            | SBlock body ->
                body
                |> List.truncate 8
                |> List.map stmtFineDetail
                |> String.concat " ; "
            | SLabel(label, body) ->
                let inner =
                    body
                    |> List.truncate 6
                    |> List.map stmtFineDetail
                    |> String.concat " ; "
                sprintf "%s => %s" label inner
            | SExpr(EWrite(baseExpr, key, value, _)) ->
                let keyShape =
                    match key with
                    | Named name -> "." + name
                    | Computed keyExpr -> sprintf "[%s]" (Js.Compile.JsIR.Pretty.exprShape 6 keyExpr)
                    | Private pid -> sprintf "[#%d]" pid
                sprintf "write %s%s := %s"
                    (Js.Compile.JsIR.Pretty.exprShape 6 baseExpr)
                    keyShape
                    (Js.Compile.JsIR.Pretty.exprShape 12 value)
            | SExpr(EAssign(lhs, rhs)) ->
                sprintf "assign %s := %s"
                    (Js.Compile.JsIR.Pretty.exprShape 6 lhs)
                    (Js.Compile.JsIR.Pretty.exprShape 12 rhs)
            | SExpr(ECall(targetExpr, thisArg, args, callKind, optional)) ->
                let argSummary =
                    args
                    |> List.truncate 6
                    |> List.map (Js.Compile.JsIR.Pretty.exprShape 12)
                    |> String.concat "; "
                sprintf "call target=%s this=%s kind=%A opt=%b argc=%d args=[%s]"
                    (Js.Compile.JsIR.Pretty.exprShape 12 targetExpr)
                    (thisArg |> Option.map (Js.Compile.JsIR.Pretty.exprShape 12) |> Option.defaultValue "none")
                    callKind optional args.Length argSummary
            | SExpr(ESequence items) ->
                items
                |> List.truncate 12
                |> List.map (Js.Compile.JsIR.Pretty.exprShape 12)
                |> String.concat " ; "
            | SVarDecl [{ Name = name; Value = Some(ECall(targetExpr, thisArg, args, callKind, optional)) }] ->
                let argSummary =
                    args
                    |> List.truncate 6
                    |> List.map (Js.Compile.JsIR.Pretty.exprShape 12)
                    |> String.concat "; "
                sprintf "%s=call target=%s this=%s kind=%A opt=%b argc=%d args=[%s]"
                    name
                    (Js.Compile.JsIR.Pretty.exprShape 12 targetExpr)
                    (thisArg |> Option.map (Js.Compile.JsIR.Pretty.exprShape 12) |> Option.defaultValue "none")
                    callKind optional args.Length argSummary
            | SVarDecl [{ Name = name; Value = Some(ESequence items) }] ->
                let itemSummary =
                    items
                    |> List.truncate 12
                    |> List.map (Js.Compile.JsIR.Pretty.exprShape 12)
                    |> String.concat " ; "
                sprintf "%s=Sequence[%s]" name itemSummary
            | SExpr expr -> Js.Compile.JsIR.Pretty.exprShape 12 expr
            | SVarDecl [{ Name = name; Value = Some initExpr }] ->
                sprintf "%s=%s" name (Js.Compile.JsIR.Pretty.exprShape 12 initExpr)
            | _ -> traceStmtShape stmt
        let detail = stmtFineDetail stmt
        eprintfn "[baseline-jsir-fine-pre] ft=%d stmt=%d/%d shape=%s detail=%s blocks=%d locals=%d pending=%d"
            ctx.FtIdx stmtIdx stmts.Length (traceStmtShape stmt) detail fineBeforeBlocks fineBeforeLocals fineBeforePending
    let emitFineStmtPost stmtIdx fineBeforeBlocks fineBeforeLocals fineBeforePending fineBeforeTemps =
        eprintfn "[baseline-jsir-fine-post] ft=%d stmt=%d/%d dBlocks=%d dLocals=%d dPending=%d dTemps=%d"
            ctx.FtIdx stmtIdx stmts.Length
            (ctx.Cfg.Blocks.Count - fineBeforeBlocks)
            (ctx.Locals.Count - fineBeforeLocals)
            (pendingFunctions.Count - fineBeforePending)
            (jsIrTempAllocCounter - fineBeforeTemps)
    let mutable tracePrevBlocks = ctx.Cfg.Blocks.Count
    let mutable tracePrevPending = pendingFunctions.Count
    let mutable tracePrevLocals = ctx.Locals.Count
    let emitLargeStmtProgress stmtIdx stmt =
        let curBlocks = ctx.Cfg.Blocks.Count
        let curPending = pendingFunctions.Count
        let curLocals = ctx.Locals.Count
        eprintfn "[baseline-jsir-large-progress] ft=%d stmt=%d/%d shape=%s blocks=%d locals=%d pending=%d"
            ctx.FtIdx stmtIdx stmts.Length (traceStmtShape stmt) curBlocks curLocals curPending
        if stmtIdx > 0 then
            eprintfn "[baseline-jsir-large-delta] ft=%d stmt=%d/%d dBlocks=%d dLocals=%d dPending=%d"
                ctx.FtIdx stmtIdx stmts.Length
                (curBlocks - tracePrevBlocks)
                (curLocals - tracePrevLocals)
                (curPending - tracePrevPending)
        tracePrevBlocks <- curBlocks
        tracePrevPending <- curPending
        tracePrevLocals <- curLocals
    let compileIfStmtDirect stmtIdx fromBlock cond thn els =
        let traceIfPhases = isFineStmtIndex stmtIdx
        let ifBlocksBefore = if traceIfPhases then ctx.Cfg.Blocks.Count else 0
        let ifLocalsBefore = if traceIfPhases then ctx.Locals.Count else 0
        let trueBlock = jitNewBlock ctx.Cfg
        let falseBlock = jitNewBlock ctx.Cfg
        let joinBlock = jitNewBlock ctx.Cfg
        emitJsIrCondBranchDirect ctx fromBlock mutableLocals cond trueBlock falseBlock
        if traceIfPhases then
            eprintfn "[baseline-jsir-fine-if] ft=%d stmt=%d phase=cond dBlocks=%d dLocals=%d"
                ctx.FtIdx stmtIdx
                (ctx.Cfg.Blocks.Count - ifBlocksBefore)
                (ctx.Locals.Count - ifLocalsBefore)

        let thenBlocksBefore = if traceIfPhases then ctx.Cfg.Blocks.Count else 0
        let thenLocalsBefore = if traceIfPhases then ctx.Locals.Count else 0
        let trueEnd = compileJsIrStmtListDirect ctx trueBlock mutableLocals thn
        jitTerm ctx.Cfg trueEnd (CJmp joinBlock)
        if traceIfPhases then
            eprintfn "[baseline-jsir-fine-if] ft=%d stmt=%d phase=then dBlocks=%d dLocals=%d"
                ctx.FtIdx stmtIdx
                (ctx.Cfg.Blocks.Count - thenBlocksBefore)
                (ctx.Locals.Count - thenLocalsBefore)

        let elseBlocksBefore = if traceIfPhases then ctx.Cfg.Blocks.Count else 0
        let elseLocalsBefore = if traceIfPhases then ctx.Locals.Count else 0
        let falseEnd =
            match els with
            | Some body -> compileJsIrStmtListDirect ctx falseBlock mutableLocals body
            | None ->
                emitMovImm64 ctx falseBlock Reg.RAX tagUndefined
                falseBlock
        jitTerm ctx.Cfg falseEnd (CJmp joinBlock)
        if traceIfPhases then
            eprintfn "[baseline-jsir-fine-if] ft=%d stmt=%d phase=else dBlocks=%d dLocals=%d"
                ctx.FtIdx stmtIdx
                (ctx.Cfg.Blocks.Count - elseBlocksBefore)
                (ctx.Locals.Count - elseLocalsBefore)
        joinBlock
    let compileTryCatchStmtDirect fromBlock body catchClause =
        let traceBlocksBefore = ctx.Cfg.Blocks.Count
        let traceLocalsBefore = ctx.Locals.Count
        let tracePendingBefore = pendingFunctions.Count
        let resultSlot = allocSlot ctx
        let joinBlock = jitNewBlock ctx.Cfg
        let handlerBlock = jitNewBlock ctx.Cfg

        emitLoadCtx ctx fromBlock Reg.RDX exnChainOffset
        emit ctx fromBlock (X64.subImm32 Reg.RSP 24)
        emit ctx fromBlock (movMemReg Reg.RSP Reg.RDX)
        jitEmit ctx.Cfg fromBlock (CLeaLabel(Reg.RCX, handlerBlock))
        emit ctx fromBlock (movMemDisp8Reg Reg.RSP 8y Reg.RCX)
        emit ctx fromBlock (movMemDisp8Reg Reg.RSP 16y Reg.RBP)
        emitStoreCtx ctx fromBlock exnChainOffset Reg.RSP

        let bodyEnd = compileJsIrStmtListDirect ctx fromBlock mutableLocals body
        if ctx.Cfg.Blocks.[bodyEnd].Term.IsNone then
            emitStoreSlot ctx bodyEnd resultSlot Reg.RAX
            emit ctx bodyEnd (movRegMem Reg.RDX Reg.RSP)
            emitStoreCtx ctx bodyEnd exnChainOffset Reg.RDX
            emit ctx bodyEnd (X64.addImm32 Reg.RSP 24)
            jitTerm ctx.Cfg bodyEnd (CJmp joinBlock)

        emit ctx handlerBlock (movRegMem Reg.RDX Reg.RSP)
        emitStoreCtx ctx handlerBlock exnChainOffset Reg.RDX
        emit ctx handlerBlock (X64.addImm32 Reg.RSP 24)
        emitLoadCtx ctx handlerBlock Reg.RAX exnValueOffset

        let handlerEnd =
            match catchClause with
            | Some c ->
                match c.Binding with
                | Some bindName ->
                    let bindSlot = getOrAllocLocal ctx bindName
                    emitStoreSlot ctx handlerBlock bindSlot Reg.RAX
                | None -> ()
                compileJsIrStmtListDirect ctx handlerBlock mutableLocals c.Body
            | None ->
                emitMovImm64 ctx handlerBlock Reg.RAX tagUndefined
                handlerBlock

        if ctx.Cfg.Blocks.[handlerEnd].Term.IsNone then
            emitStoreSlot ctx handlerEnd resultSlot Reg.RAX
            jitTerm ctx.Cfg handlerEnd (CJmp joinBlock)

        emitLoadSlot ctx joinBlock Reg.RAX resultSlot
        emitStmtDelta "try-catch" traceBlocksBefore traceLocalsBefore tracePendingBefore
        joinBlock
    let compileSwitchStmtDirect fromBlock expr (cases: Js.Compile.JsIR.SwitchCase list) =
        let (b1, switchHl) = compileJsIrExprToTempLocal ctx fromBlock mutableLocals expr
        let matchName = freshJsIrTempName()
        let matchOff = getOrAllocLocal ctx matchName
        let matchHl = HL.Var(src matchName)
        let defaultIdx = cases |> List.tryFindIndex (fun (c: Js.Compile.JsIR.SwitchCase) -> c.Test.IsNone)
        let numCases = List.length cases
        let noMatchVal = int64 numCases <<< 1 ||| 1L
        emitMovImm64 ctx b1 Reg.RAX (uint64 noMatchVal)
        emitStoreSlot ctx b1 matchOff Reg.RAX

        let mutable checkBlock = b1
        for i, case in cases |> List.indexed do
            match case.Test with
            | Some testExpr ->
                let skipSetBlock = jitNewBlock ctx.Cfg
                let evalTestBlock = jitNewBlock ctx.Cfg

                let matchUnset =
                    compileExpr ctx checkBlock (HL.Op(ICmp(W64, Eq), [matchHl; HL.Const noMatchVal]))
                emitJsTruthyBranchFromRax ctx matchUnset evalTestBlock skipSetBlock

                let (testBlock, testHl) = compileJsIrExprToTempLocal ctx evalTestBlock mutableLocals testExpr
                let eqBlock = compileExpr ctx testBlock (HL.JsOp(JsStrictEq, [switchHl; testHl]))
                let setMatchBlock = jitNewBlock ctx.Cfg
                let nextCheckBlock = jitNewBlock ctx.Cfg
                emitJsTruthyBranchFromRax ctx eqBlock setMatchBlock nextCheckBlock

                emitMovImm64 ctx setMatchBlock Reg.RAX (uint64 (int64 i <<< 1 ||| 1L))
                emitStoreSlot ctx setMatchBlock matchOff Reg.RAX
                jitTerm ctx.Cfg setMatchBlock (CJmp nextCheckBlock)

                jitTerm ctx.Cfg skipSetBlock (CJmp nextCheckBlock)
                checkBlock <- nextCheckBlock
            | None -> ()

        let afterDefaultBlock =
            match defaultIdx with
            | Some di ->
                let setDefaultBlock = jitNewBlock ctx.Cfg
                let nextBlock = jitNewBlock ctx.Cfg
                let matchUnset = compileExpr ctx checkBlock (HL.Op(ICmp(W64, Eq), [matchHl; HL.Const noMatchVal]))
                emitJsTruthyBranchFromRax ctx matchUnset setDefaultBlock nextBlock
                emitMovImm64 ctx setDefaultBlock Reg.RAX (uint64 (int64 di <<< 1 ||| 1L))
                emitStoreSlot ctx setDefaultBlock matchOff Reg.RAX
                jitTerm ctx.Cfg setDefaultBlock (CJmp nextBlock)
                nextBlock
            | None -> checkBlock

        let breakBlock = jitNewBlock ctx.Cfg
        let pushedPendingLabel = ctx.PendingLabel
        match pushedPendingLabel with
        | Some label ->
            ctx.LabelTargets.Push((label, (None, breakBlock)))
            ctx.PendingLabel <- None
        | None -> ()
        ctx.BlockStack.Push(breakBlock)

        let mutable phaseBlock = afterDefaultBlock
        for i, case in cases |> List.indexed do
            let execBlock = jitNewBlock ctx.Cfg
            let nextBlock = if i = numCases - 1 then breakBlock else jitNewBlock ctx.Cfg
            let leBlock = compileExpr ctx phaseBlock (HL.Op(ICmp(W64, Le), [matchHl; HL.Const(int64 i <<< 1 ||| 1L)]))
            emitJsTruthyBranchFromRax ctx leBlock execBlock nextBlock
            let execEnd = compileJsIrStmtListDirect ctx execBlock mutableLocals case.Body
            if ctx.Cfg.Blocks.[execEnd].Term.IsNone then
                jitTerm ctx.Cfg execEnd (CJmp nextBlock)
            phaseBlock <- nextBlock

        ctx.BlockStack.Pop() |> ignore
        match pushedPendingLabel with
        | Some _ -> ctx.LabelTargets.Pop() |> ignore
        | None -> ()
        emitMovImm64 ctx breakBlock Reg.RAX tagUndefined
        breakBlock
    let compileForInOrOfLoopStmtDirect fromBlock loopKind init cond body =
        let tryGetLoopVarName =
            match init with
            | Some (SVarDecl [{ Name = name; Value = None }]) -> Some name
            | Some (SExpr(EVar name)) -> Some name
            | _ -> None

        match tryGetLoopVarName, cond with
        | Some loopVarName, Some sourceExpr ->
            let itemsTmp = freshJsIrTempName()
            let lenTmp = freshJsIrTempName()
            let idxTmp = freshJsIrTempName()
            let callExpr =
                match loopKind with
                | IterationKind.ForIn -> ECall(EVar "__forin_keys", None, [sourceExpr], CallKind.Plain, false)
                | IterationKind.ForOf -> ECall(EVar "__forOf", None, [sourceExpr], CallKind.Plain, false)
                | _ -> failwith "unreachable"

            let mutable loopBlock = fromBlock

            loopBlock <- compileJsIrExprDirect ctx loopBlock mutableLocals callExpr
            let itemsOff = getOrAllocLocal ctx itemsTmp
            emitStoreSlot ctx loopBlock itemsOff Reg.RAX

            loopBlock <- compileJsIrExprDirect ctx loopBlock mutableLocals (ERead(EVar itemsTmp, Named "length", false))
            let lenOff = getOrAllocLocal ctx lenTmp
            emitStoreSlot ctx loopBlock lenOff Reg.RAX

            emitMovImm64 ctx loopBlock Reg.RAX (smiTag 0L)
            let idxOff = getOrAllocLocal ctx idxTmp
            emitStoreSlot ctx loopBlock idxOff Reg.RAX

            let condBlock = jitNewBlock ctx.Cfg
            let bodyBlock = jitNewBlock ctx.Cfg
            let breakBlock = jitNewBlock ctx.Cfg
            let stepBlock = jitNewBlock ctx.Cfg

            let continueTarget = stepBlock
            let pushedPendingLabel = ctx.PendingLabel
            match pushedPendingLabel with
            | Some label ->
                ctx.LabelTargets.Push((label, (Some continueTarget, breakBlock)))
                ctx.PendingLabel <- None
            | None -> ()

            ctx.LoopStack.Push((continueTarget, breakBlock))
            ctx.BlockStack.Push(breakBlock)
            jitTerm ctx.Cfg loopBlock (CJmp condBlock)

            let condEnd =
                compileJsIrExprDirect ctx condBlock mutableLocals (EBinary(Js.Lang.Ast.BinOp.Lt, EVar idxTmp, EVar lenTmp))
            emitJsTruthyBranchFromRax ctx condEnd bodyBlock breakBlock

            let bodyStart =
                compileJsIrExprDirect ctx bodyBlock mutableLocals (EAssign(EVar loopVarName, ERead(EVar itemsTmp, Computed(EVar idxTmp), false)))
            let bodyEnd = compileJsIrStmtListDirect ctx bodyStart mutableLocals body
            if ctx.Cfg.Blocks.[bodyEnd].Term.IsNone then
                jitTerm ctx.Cfg bodyEnd (CJmp stepBlock)

            let stepEnd =
                compileJsIrExprDirect ctx stepBlock mutableLocals (EUnary(Js.Lang.Ast.UnaryOp.PostInc, EVar idxTmp))
            jitTerm ctx.Cfg stepEnd (CJmp condBlock)

            ctx.BlockStack.Pop() |> ignore
            ctx.LoopStack.Pop() |> ignore
            match pushedPendingLabel with
            | Some _ -> ctx.LabelTargets.Pop() |> ignore
            | None -> ()
            emitMovImm64 ctx breakBlock Reg.RAX tagUndefined
            breakBlock
        | _ ->
            unsupportedJsIr "loops are not yet supported in baseline direct JsIR path: kind=%A init=%A cond=%A step=%A bodyLen=%d" loopKind init cond None body.Length
    let compileGeneralLoopStmtDirect fromBlock loopKind init cond step body =
        let mutable loopBlock = fromBlock
        match init with
        | Some initStmt -> loopBlock <- compileJsIrStmtListDirect ctx loopBlock mutableLocals [initStmt]
        | None -> ()

        let condBlock = jitNewBlock ctx.Cfg
        let bodyBlock = jitNewBlock ctx.Cfg
        let breakBlock = jitNewBlock ctx.Cfg
        let stepBlock = jitNewBlock ctx.Cfg

        let continueTarget =
            match loopKind with
            | IterationKind.DoWhile -> stepBlock
            | IterationKind.While
            | IterationKind.For -> stepBlock
            | _ -> stepBlock

        let pushedPendingLabel = ctx.PendingLabel
        match pushedPendingLabel with
        | Some label ->
            ctx.LabelTargets.Push((label, (Some continueTarget, breakBlock)))
            ctx.PendingLabel <- None
        | None -> ()

        ctx.LoopStack.Push((continueTarget, breakBlock))
        ctx.BlockStack.Push(breakBlock)

        match loopKind with
        | IterationKind.DoWhile ->
            jitTerm ctx.Cfg loopBlock (CJmp bodyBlock)
        | _ ->
            jitTerm ctx.Cfg loopBlock (CJmp condBlock)

        let emitCondJump fromBlock trueTarget falseTarget =
            match cond with
            | None ->
                jitTerm ctx.Cfg fromBlock (CJmp trueTarget)
            | Some condExpr ->
                let b1 = compileJsIrExprDirect ctx fromBlock mutableLocals condExpr
                emitMovRR ctx b1 Reg.RCX Reg.RAX

                let checkFalse = jitNewBlock ctx.Cfg
                emitMovImm64 ctx b1 Reg.RDX 0UL
                jitTerm ctx.Cfg b1 (CJcc(Cond.CEqual(Reg.RCX, Reg.RDX), falseTarget, checkFalse))

                emitMovImm64 ctx checkFalse Reg.RDX (uint64 tagFalse)
                let checkNull = jitNewBlock ctx.Cfg
                jitTerm ctx.Cfg checkFalse (CJcc(Cond.CEqual(Reg.RCX, Reg.RDX), falseTarget, checkNull))

                emitMovImm64 ctx checkNull Reg.RDX (uint64 tagNull)
                let checkUndef = jitNewBlock ctx.Cfg
                jitTerm ctx.Cfg checkNull (CJcc(Cond.CEqual(Reg.RCX, Reg.RDX), falseTarget, checkUndef))

                emitMovImm64 ctx checkUndef Reg.RDX (uint64 tagUndefined)
                let checkSmiZero = jitNewBlock ctx.Cfg
                jitTerm ctx.Cfg checkUndef (CJcc(Cond.CEqual(Reg.RCX, Reg.RDX), falseTarget, checkSmiZero))

                emitMovImm64 ctx checkSmiZero Reg.RDX (smiTag 0L)
                jitTerm ctx.Cfg checkSmiZero (CJcc(Cond.CEqual(Reg.RCX, Reg.RDX), falseTarget, trueTarget))

        if loopKind <> IterationKind.DoWhile then
            emitCondJump condBlock bodyBlock breakBlock

        let bodyEnd = compileJsIrStmtListDirect ctx bodyBlock mutableLocals body
        if ctx.Cfg.Blocks.[bodyEnd].Term.IsNone then
            jitTerm ctx.Cfg bodyEnd (CJmp stepBlock)

        let stepEnd =
            match step with
            | Some stepExpr -> compileJsIrExprDirect ctx stepBlock mutableLocals stepExpr
            | None ->
                emitMovImm64 ctx stepBlock Reg.RAX tagUndefined
                stepBlock

        match loopKind with
        | IterationKind.DoWhile -> emitCondJump stepEnd bodyBlock breakBlock
        | _ -> jitTerm ctx.Cfg stepEnd (CJmp condBlock)

        ctx.BlockStack.Pop() |> ignore
        ctx.LoopStack.Pop() |> ignore
        match pushedPendingLabel with
        | Some _ -> ctx.LabelTargets.Pop() |> ignore
        | None -> ()
        emitMovImm64 ctx breakBlock Reg.RAX tagUndefined
        breakBlock
    let compileTryFinallyStmtDirect fromBlock body finallyBody =
        let traceBlocksBefore = ctx.Cfg.Blocks.Count
        let traceLocalsBefore = ctx.Locals.Count
        let tracePendingBefore = pendingFunctions.Count
        let resultSlot = allocSlot ctx
        let exnSlot = allocSlot ctx
        let joinBlock = jitNewBlock ctx.Cfg
        let handlerBlock = jitNewBlock ctx.Cfg
        let finallyNormalBlock = jitNewBlock ctx.Cfg
        let finallyThrowBlock = jitNewBlock ctx.Cfg

        emitLoadCtx ctx fromBlock Reg.RDX exnChainOffset
        emit ctx fromBlock (X64.subImm32 Reg.RSP 24)
        emit ctx fromBlock (movMemReg Reg.RSP Reg.RDX)
        jitEmit ctx.Cfg fromBlock (CLeaLabel(Reg.RCX, handlerBlock))
        emit ctx fromBlock (movMemDisp8Reg Reg.RSP 8y Reg.RCX)
        emit ctx fromBlock (movMemDisp8Reg Reg.RSP 16y Reg.RBP)
        emitStoreCtx ctx fromBlock exnChainOffset Reg.RSP

        let bodyEnd = compileJsIrStmtListDirect ctx fromBlock mutableLocals body
        if ctx.Cfg.Blocks.[bodyEnd].Term.IsNone then
            emitStoreSlot ctx bodyEnd resultSlot Reg.RAX
            emit ctx bodyEnd (movRegMem Reg.RDX Reg.RSP)
            emitStoreCtx ctx bodyEnd exnChainOffset Reg.RDX
            emit ctx bodyEnd (X64.addImm32 Reg.RSP 24)
            jitTerm ctx.Cfg bodyEnd (CJmp finallyNormalBlock)

        emit ctx handlerBlock (movRegMem Reg.RDX Reg.RSP)
        emitStoreCtx ctx handlerBlock exnChainOffset Reg.RDX
        emit ctx handlerBlock (X64.addImm32 Reg.RSP 24)
        emitLoadCtx ctx handlerBlock Reg.RAX exnValueOffset
        emitStoreSlot ctx handlerBlock exnSlot Reg.RAX
        jitTerm ctx.Cfg handlerBlock (CJmp finallyThrowBlock)

        let finallyNormalEnd = compileJsIrStmtListDirect ctx finallyNormalBlock mutableLocals finallyBody
        if ctx.Cfg.Blocks.[finallyNormalEnd].Term.IsNone then
            emitLoadSlot ctx finallyNormalEnd Reg.RAX resultSlot
            jitTerm ctx.Cfg finallyNormalEnd (CJmp joinBlock)

        let finallyThrowEnd = compileJsIrStmtListDirect ctx finallyThrowBlock mutableLocals finallyBody
        if ctx.Cfg.Blocks.[finallyThrowEnd].Term.IsNone then
            emitLoadSlot ctx finallyThrowEnd Reg.RAX exnSlot
            let deadBlock = compileThrowValue ctx finallyThrowEnd
            ignore deadBlock

        emitLoadSlot ctx joinBlock Reg.RAX resultSlot
        emitStmtDelta "try-finally" traceBlocksBefore traceLocalsBefore tracePendingBefore
        joinBlock
    let compileTryCatchFinallyStmtDirect fromBlock body catchClause finallyBody =
        let traceBlocksBefore = ctx.Cfg.Blocks.Count
        let traceLocalsBefore = ctx.Locals.Count
        let tracePendingBefore = pendingFunctions.Count
        let resultSlot = allocSlot ctx
        let exnSlot = allocSlot ctx
        let joinBlock = jitNewBlock ctx.Cfg
        let bodyHandlerBlock = jitNewBlock ctx.Cfg
        let catchThrowBlock = jitNewBlock ctx.Cfg
        let finallyNormalBlock = jitNewBlock ctx.Cfg
        let finallyThrowBlock = jitNewBlock ctx.Cfg

        emitLoadCtx ctx fromBlock Reg.RDX exnChainOffset
        emit ctx fromBlock (X64.subImm32 Reg.RSP 24)
        emit ctx fromBlock (movMemReg Reg.RSP Reg.RDX)
        jitEmit ctx.Cfg fromBlock (CLeaLabel(Reg.RCX, bodyHandlerBlock))
        emit ctx fromBlock (movMemDisp8Reg Reg.RSP 8y Reg.RCX)
        emit ctx fromBlock (movMemDisp8Reg Reg.RSP 16y Reg.RBP)
        emitStoreCtx ctx fromBlock exnChainOffset Reg.RSP

        let bodyEnd = compileJsIrStmtListDirect ctx fromBlock mutableLocals body
        if ctx.Cfg.Blocks.[bodyEnd].Term.IsNone then
            emitStoreSlot ctx bodyEnd resultSlot Reg.RAX
            emit ctx bodyEnd (movRegMem Reg.RDX Reg.RSP)
            emitStoreCtx ctx bodyEnd exnChainOffset Reg.RDX
            emit ctx bodyEnd (X64.addImm32 Reg.RSP 24)
            jitTerm ctx.Cfg bodyEnd (CJmp finallyNormalBlock)

        emit ctx bodyHandlerBlock (movRegMem Reg.RDX Reg.RSP)
        emitStoreCtx ctx bodyHandlerBlock exnChainOffset Reg.RDX
        emit ctx bodyHandlerBlock (X64.addImm32 Reg.RSP 24)
        emitLoadCtx ctx bodyHandlerBlock Reg.RAX exnValueOffset

        match catchClause.Binding with
        | Some bindName ->
            let bindSlot = getOrAllocLocal ctx bindName
            emitStoreSlot ctx bodyHandlerBlock bindSlot Reg.RAX
        | None -> ()

        emitLoadCtx ctx bodyHandlerBlock Reg.RDX exnChainOffset
        emit ctx bodyHandlerBlock (X64.subImm32 Reg.RSP 24)
        emit ctx bodyHandlerBlock (movMemReg Reg.RSP Reg.RDX)
        jitEmit ctx.Cfg bodyHandlerBlock (CLeaLabel(Reg.RCX, catchThrowBlock))
        emit ctx bodyHandlerBlock (movMemDisp8Reg Reg.RSP 8y Reg.RCX)
        emit ctx bodyHandlerBlock (movMemDisp8Reg Reg.RSP 16y Reg.RBP)
        emitStoreCtx ctx bodyHandlerBlock exnChainOffset Reg.RSP

        let catchEnd = compileJsIrStmtListDirect ctx bodyHandlerBlock mutableLocals catchClause.Body
        if ctx.Cfg.Blocks.[catchEnd].Term.IsNone then
            emitStoreSlot ctx catchEnd resultSlot Reg.RAX
            emit ctx catchEnd (movRegMem Reg.RDX Reg.RSP)
            emitStoreCtx ctx catchEnd exnChainOffset Reg.RDX
            emit ctx catchEnd (X64.addImm32 Reg.RSP 24)
            jitTerm ctx.Cfg catchEnd (CJmp finallyNormalBlock)

        emit ctx catchThrowBlock (movRegMem Reg.RDX Reg.RSP)
        emitStoreCtx ctx catchThrowBlock exnChainOffset Reg.RDX
        emit ctx catchThrowBlock (X64.addImm32 Reg.RSP 24)
        emitLoadCtx ctx catchThrowBlock Reg.RAX exnValueOffset
        emitStoreSlot ctx catchThrowBlock exnSlot Reg.RAX
        jitTerm ctx.Cfg catchThrowBlock (CJmp finallyThrowBlock)

        let finallyNormalEnd = compileJsIrStmtListDirect ctx finallyNormalBlock mutableLocals finallyBody
        if ctx.Cfg.Blocks.[finallyNormalEnd].Term.IsNone then
            emitLoadSlot ctx finallyNormalEnd Reg.RAX resultSlot
            jitTerm ctx.Cfg finallyNormalEnd (CJmp joinBlock)

        let finallyThrowEnd = compileJsIrStmtListDirect ctx finallyThrowBlock mutableLocals finallyBody
        if ctx.Cfg.Blocks.[finallyThrowEnd].Term.IsNone then
            emitLoadSlot ctx finallyThrowEnd Reg.RAX exnSlot
            let deadBlock = compileThrowValue ctx finallyThrowEnd
            ignore deadBlock

        emitLoadSlot ctx joinBlock Reg.RAX resultSlot
        emitStmtDelta "try-catch-finally" traceBlocksBefore traceLocalsBefore tracePendingBefore
        joinBlock
    let compileJsIrLabelDirectFrom block label body =
        match body with
        | [SLoop _]
        | [SSwitch _] ->
            let prevPending = ctx.PendingLabel
            ctx.PendingLabel <- Some label
            let blockEnd = compileJsIrStmtListDirect ctx block mutableLocals body
            if ctx.PendingLabel = Some label then
                ctx.PendingLabel <- prevPending
            blockEnd
        | _ ->
            let breakBlock = jitNewBlock ctx.Cfg
            ctx.LabelTargets.Push((label, (None, breakBlock)))
            let bodyEnd = compileJsIrStmtListDirect ctx block mutableLocals body
            if ctx.Cfg.Blocks.[bodyEnd].Term.IsNone then
                jitTerm ctx.Cfg bodyEnd (CJmp breakBlock)
            ctx.LabelTargets.Pop() |> ignore
            emitMovImm64 ctx breakBlock Reg.RAX tagUndefined
            breakBlock
    let reserveUninitializedVar name =
        let off = getOrAllocLocal ctx name
        if ctx.BoxedVars.Contains(name) || ctx.NeedsBoxing.Contains(name) then
            emitMovImm64 ctx curBlock Reg.RAX tagUndefined
            ctx.ImplicitUndefinedLocals.Remove(name) |> ignore
            if ctx.BoxedVars.Contains(name) then
                emitBoxWrite ctx curBlock off
            else
                emitStoreSlot ctx curBlock off Reg.RAX
                if ctx.NeedsBoxing.Contains(name) && not (ctx.BoxedVars.Contains(name)) then
                    emitBoxVar ctx curBlock off
                    ctx.BoxedVars.Add(name) |> ignore
        else
            ctx.ImplicitUndefinedLocals.Add(name) |> ignore
    let mutable stmtIdx = 0
    while stmtIdx < stmtsArr.Length do
        let stmt = stmtsArr.[stmtIdx]
        let fineBeforeBlocks = ctx.Cfg.Blocks.Count
        let fineBeforePending = pendingFunctions.Count
        let fineBeforeLocals = ctx.Locals.Count
        let fineBeforeTemps = jsIrTempAllocCounter
        let traceFineThisStmt = isFineStmtIndex stmtIdx
        if traceFineThisStmt then
            emitFineStmtPre stmtIdx stmt fineBeforeBlocks fineBeforeLocals fineBeforePending
        if traceLargeStmtProgress && (stmtIdx = 0 || stmtIdx % 250 = 0) then
            emitLargeStmtProgress stmtIdx stmt
        let mutable advance = 1
        let mutable handled = false
        match tryCompileStmtBatchAt ctx curBlock mutableLocals stmtsArr stmtIdx with
        | Some(batchEnd, consumed) ->
            cachedFunctionDeclCaptures <- None
            curBlock <- batchEnd
            advance <- consumed
            handled <- true
        | None -> ()
        match handled, stmt with
        | true, _ -> ()
        | false, SExpr expr ->
            cachedFunctionDeclCaptures <- None
            curBlock <- compileJsIrExprDirect ctx curBlock mutableLocals expr
        | false, SBlock body ->
            cachedFunctionDeclCaptures <- None
            let traceFineInnerBlock = traceSmallBody stmtIdx body
            if traceFineInnerBlock then
                let mutable innerIdx = 0
                for innerStmt in body do
                    let innerBlocksBefore = ctx.Cfg.Blocks.Count
                    let innerLocalsBefore = ctx.Locals.Count
                    let innerPendingBefore = pendingFunctions.Count
                    let innerTempsBefore = jsIrTempAllocCounter
                    curBlock <- compileJsIrStmtListDirect ctx curBlock mutableLocals [innerStmt]
                    emitFineInnerTrace (sprintf "%d.%d" stmtIdx innerIdx) innerStmt innerBlocksBefore innerLocalsBefore innerPendingBefore innerTempsBefore
                    innerIdx <- innerIdx + 1
            else
                let singletonDecls =
                    body
                    |> List.choose (function
                        | SVarDecl [decl] -> Some decl
                        | _ -> None)
                if singletonDecls.Length = body.Length && body.Length >= 2 then
                    if singletonDecls |> List.forall (fun decl -> decl.Value.IsNone) then
                        for decl in singletonDecls do
                            reserveUninitializedVar decl.Name
                    else
                        match tryCompileCtorVarInitBatchDirect ctx curBlock mutableLocals singletonDecls with
                        | Some batchEnd -> curBlock <- batchEnd
                        | None ->
                            match tryCompilePlainCallVarInitBatchDirect ctx curBlock mutableLocals singletonDecls with
                            | Some batchEnd -> curBlock <- batchEnd
                            | None -> curBlock <- compileJsIrStmtListDirect ctx curBlock mutableLocals body
                else
                    curBlock <- compileJsIrStmtListDirect ctx curBlock mutableLocals body
        | false, SLabel(label, body) ->
            cachedFunctionDeclCaptures <- None
            let traceFineInnerLabel = traceSmallBody stmtIdx body
            if traceFineInnerLabel then
                let mutable innerIdx = 0
                for innerStmt in body do
                    let innerBlocksBefore = ctx.Cfg.Blocks.Count
                    let innerLocalsBefore = ctx.Locals.Count
                    let innerPendingBefore = pendingFunctions.Count
                    let innerTempsBefore = jsIrTempAllocCounter
                    match innerStmt with
                    | SBlock nested when nested.Length <= 8 ->
                        let mutable nestedIdx = 0
                        for nestedStmt in nested do
                            let nestedBlocksBefore = ctx.Cfg.Blocks.Count
                            let nestedLocalsBefore = ctx.Locals.Count
                            let nestedPendingBefore = pendingFunctions.Count
                            let nestedTempsBefore = jsIrTempAllocCounter
                            curBlock <- compileJsIrLabelDirectFrom curBlock label [nestedStmt]
                            emitFineNestedTrace (sprintf "%d.%d.%d" stmtIdx innerIdx nestedIdx) nestedStmt nestedBlocksBefore nestedLocalsBefore nestedPendingBefore nestedTempsBefore
                            nestedIdx <- nestedIdx + 1
                        emitFineInnerTrace (sprintf "%d.%d" stmtIdx innerIdx) innerStmt innerBlocksBefore innerLocalsBefore innerPendingBefore innerTempsBefore
                    | _ ->
                        curBlock <- compileJsIrLabelDirectFrom curBlock label [innerStmt]
                        emitFineInnerTrace (sprintf "%d.%d" stmtIdx innerIdx) innerStmt innerBlocksBefore innerLocalsBefore innerPendingBefore innerTempsBefore
                    innerIdx <- innerIdx + 1
            else
                curBlock <- compileJsIrLabelDirectFrom curBlock label body
        | false, SVarDecl decls ->
            cachedFunctionDeclCaptures <- None
            match tryCompileCtorVarInitBatchDirect ctx curBlock mutableLocals decls with
            | Some batchEnd ->
                curBlock <- batchEnd
            | None ->
                match tryCompilePlainCallVarInitBatchDirect ctx curBlock mutableLocals decls with
                | Some batchEnd ->
                    curBlock <- batchEnd
                | None ->
                    for decl in decls do
                        let name = decl.Name
                        let off = getOrAllocLocal ctx name
                        match tryCompileObjectAliasSequenceVarInitDirect ctx curBlock mutableLocals decl with
                        | Some aliasEnd ->
                            ctx.ImplicitUndefinedLocals.Remove(name) |> ignore
                            if ctx.BoxedVars.Contains(name) then
                                emitBoxWrite ctx aliasEnd off
                            else
                                emitStoreSlot ctx aliasEnd off Reg.RAX
                                if ctx.NeedsBoxing.Contains(name) && not (ctx.BoxedVars.Contains(name)) then
                                    emitBoxVar ctx aliasEnd off
                                    ctx.BoxedVars.Add(name) |> ignore
                            curBlock <- aliasEnd
                        | None ->
                            match decl.Value with
                            | Some initExpr ->
                                let b1 = compileJsIrExprDirect ctx curBlock mutableLocals initExpr
                                ctx.ImplicitUndefinedLocals.Remove(name) |> ignore
                                if ctx.BoxedVars.Contains(name) then
                                    emitBoxWrite ctx b1 off
                                else
                                    emitStoreSlot ctx b1 off Reg.RAX
                                    if ctx.NeedsBoxing.Contains(name) && not (ctx.BoxedVars.Contains(name)) then
                                        emitBoxVar ctx b1 off
                                        ctx.BoxedVars.Add(name) |> ignore
                                curBlock <- b1
                            | None ->
                                reserveUninitializedVar name
        | false, SFunctionDecl(name, fn) when fn.Name.IsNone || fn.Name = Some name ->
            let availableCaptures =
                match cachedFunctionDeclCaptures with
                | Some captures -> captures
                | None ->
                    let captures = getAvailableCapturesSet ctx
                    cachedFunctionDeclCaptures <- Some captures
                    captures
            curBlock <- compileJsIrFunctionValueWithCapturesDirect ctx availableCaptures curBlock (Some name) (Some name) fn
        | false, SFunctionDecl(name, fn) ->
            let availableCaptures =
                match cachedFunctionDeclCaptures with
                | Some captures -> captures
                | None ->
                    let captures = getAvailableCapturesSet ctx
                    cachedFunctionDeclCaptures <- Some captures
                    captures
            curBlock <- compileJsIrFunctionValueWithCapturesDirect ctx availableCaptures curBlock (Some name) fn.Name fn
        | false, SReturn value ->
            cachedFunctionDeclCaptures <- None
            curBlock <-
                match value with
                | Some expr -> compileJsIrExprDirect ctx curBlock mutableLocals expr
                | None ->
                    emitMovImm64 ctx curBlock Reg.RAX tagUndefined
                    curBlock

            if ctx.IsMainEntry then
                emitMovRR ctx curBlock Reg.RCX Reg.RAX
                let exnSlot = ctx.InitialStackOffset
                emitLoadSlot ctx curBlock Reg.RDX exnSlot
                emitStoreCtx ctx curBlock exnChainOffset Reg.RDX
                emitStoreCtx ctx curBlock allocPtrOffset Reg.R12
                emitMovRR ctx curBlock Reg.RAX Reg.RCX
                emitLoadSlot ctx curBlock Reg.R15 -32
                emitLoadSlot ctx curBlock Reg.R14 -24
                emitLoadSlot ctx curBlock Reg.R13 -16
                emitLoadSlot ctx curBlock Reg.R12 -8
                emitMovRR ctx curBlock Reg.RSP Reg.RBP
                emitPop ctx curBlock Reg.RBP
                jitTerm ctx.Cfg curBlock CRet
            else
                let exnSlot = ctx.InitialStackOffset
                emitLoadSlot ctx curBlock Reg.RDX exnSlot
                emitStoreCtx ctx curBlock exnChainOffset Reg.RDX
                emitStoreCtx ctx curBlock allocPtrOffset Reg.R12
                emitMovRR ctx curBlock Reg.RSP Reg.RBP
                emitPop ctx curBlock Reg.RBP
                jitTerm ctx.Cfg curBlock CRet
            curBlock <- jitNewBlock ctx.Cfg
        | false, SIf(cond, thn, els) ->
            cachedFunctionDeclCaptures <- None
            curBlock <- compileIfStmtDirect stmtIdx curBlock cond thn els
        | false, STry(body, catchClause, None) ->
            cachedFunctionDeclCaptures <- None
            curBlock <- compileTryCatchStmtDirect curBlock body catchClause
        | false, STry(body, None, Some finallyBody) ->
            cachedFunctionDeclCaptures <- None
            curBlock <- compileTryFinallyStmtDirect curBlock body finallyBody
        | false, STry(body, Some catchClause, Some finallyBody) ->
            cachedFunctionDeclCaptures <- None
            curBlock <- compileTryCatchFinallyStmtDirect curBlock body catchClause finallyBody
        | false, SThrow expr ->
            cachedFunctionDeclCaptures <- None
            curBlock <- compileJsIrExprDirect ctx curBlock mutableLocals expr
            curBlock <- compileThrowValue ctx curBlock
        | false, SBreak None ->
            cachedFunctionDeclCaptures <- None
            let items = ctx.BlockStack.ToArray()
            if items.Length > 0 then
                emitMovImm64 ctx curBlock Reg.RAX tagUndefined
                jitTerm ctx.Cfg curBlock (CJmp items.[0])
                curBlock <- jitNewBlock ctx.Cfg
        | false, SBreak(Some _) ->
            cachedFunctionDeclCaptures <- None
            match stmt with
            | SBreak(Some label) ->
                match tryFindLabelTarget ctx label with
                | Some (_, breakTarget) ->
                    emitMovImm64 ctx curBlock Reg.RAX tagUndefined
                    jitTerm ctx.Cfg curBlock (CJmp breakTarget)
                    curBlock <- jitNewBlock ctx.Cfg
                | None ->
                    unsupportedJsIr "unknown labeled break in baseline direct JsIR path: %s" label
            | _ -> ()
        | false, SContinue None ->
            cachedFunctionDeclCaptures <- None
            let items = ctx.LoopStack.ToArray()
            if items.Length > 0 then
                let (continueTarget, _) = items.[0]
                if continueTarget >= 0 then
                    jitTerm ctx.Cfg curBlock (CJmp continueTarget)
                    curBlock <- jitNewBlock ctx.Cfg
        | false, SContinue(Some _) ->
            cachedFunctionDeclCaptures <- None
            match stmt with
            | SContinue(Some label) ->
                match tryFindLabelTarget ctx label with
                | Some (Some continueTarget, _) when continueTarget >= 0 ->
                    jitTerm ctx.Cfg curBlock (CJmp continueTarget)
                    curBlock <- jitNewBlock ctx.Cfg
                | _ ->
                    unsupportedJsIr "unknown labeled continue in baseline direct JsIR path: %s" label
            | _ -> ()
        | false, SBlock body ->
            cachedFunctionDeclCaptures <- None
            curBlock <- compileJsIrStmtListDirect ctx curBlock mutableLocals body
        | false, SLabel(label, body) ->
            cachedFunctionDeclCaptures <- None
            curBlock <- compileJsIrLabelDirectFrom curBlock label body
        | false, SSwitch(expr, cases) ->
            cachedFunctionDeclCaptures <- None
            curBlock <- compileSwitchStmtDirect curBlock expr cases
        | false, SLoop((IterationKind.ForIn | IterationKind.ForOf) as loopKind, init, cond, None, body) ->
            cachedFunctionDeclCaptures <- None
            curBlock <- compileForInOrOfLoopStmtDirect curBlock loopKind init cond body
        | false, SLoop((IterationKind.While | IterationKind.DoWhile | IterationKind.For) as loopKind, init, cond, step, body) ->
            cachedFunctionDeclCaptures <- None
            curBlock <- compileGeneralLoopStmtDirect curBlock loopKind init cond step body
        | false, SLoop _
        | false, SWith _ ->
            cachedFunctionDeclCaptures <- None
            match stmt with
            | SWith _ ->
                unsupportedJsIr "with is not yet supported in baseline direct JsIR path"
            | SLoop(kind, init, cond, step, body) ->
                unsupportedJsIr "loops are not yet supported in baseline direct JsIR path: kind=%A init=%A cond=%A step=%A bodyLen=%d" kind init cond step body.Length
            | _ -> failwith "unreachable"
        | false, SExportDefault _ ->
            cachedFunctionDeclCaptures <- None
            match stmt with
            | SExportDefault expr -> curBlock <- compileJsIrExprDirect ctx curBlock mutableLocals expr
            | _ -> ()
        | false, SExportNamed _ ->
            cachedFunctionDeclCaptures <- None
            emitMovImm64 ctx curBlock Reg.RAX tagUndefined
        if traceFineThisStmt then
            emitFineStmtPost stmtIdx fineBeforeBlocks fineBeforeLocals fineBeforePending fineBeforeTemps
        stmtIdx <- stmtIdx + advance
    curBlock

and private compileJsIrExprDirect (ctx: BaselineCtx) (block: int) (mutableLocals: Set<string>) (expr: Js.Compile.JsIR.Expr) : int =
    let compileFallback reason =
        guardJsIrDirectFallback ctx "expr" reason (Js.Compile.JsIR.Pretty.exprShape 4 expr)
        compileExpr ctx block (jsIrExprToHL mutableLocals expr)
    let tryLiteralTruthy lit =
        match lit with
        | LUndefined
        | LNull -> Some false
        | LBool b -> Some b
        | LNumber n -> Some (n <> 0.0 && not (System.Double.IsNaN n))
        | LString s -> Some (s <> "")
        | LBigInt s -> Some (s <> "0" && s <> "0n")
    let compileDirectEquality jsOp left right =
        let (b1, leftHl) = compileJsIrExprToTempLocal ctx block mutableLocals left
        let (b2, rightHl) = compileJsIrExprToTempLocal ctx b1 mutableLocals right
        compileExpr ctx b2 (HL.JsOp(jsOp, [leftHl; rightHl]))
    let compileDirectIncDec (isPre: bool) (isInc: bool) inner =
        let jsOp = if isInc then JsAdd else JsSub
        let one = HL.Const((1L <<< 3) ||| 1L)
        let compileOldToNew curBlock oldExpr =
            compileExpr ctx curBlock (HL.JsOp(jsOp, [oldExpr; one]))
        let storeNamedLocal b name =
            ctx.ImplicitUndefinedLocals.Remove(name) |> ignore
            let off = getOrAllocLocal ctx name
            if ctx.BoxedVars.Contains(name) then
                emitBoxWrite ctx b off
            else
                emitStoreSlot ctx b off Reg.RAX
            b
        match inner with
        | EVar name ->
            let (b1, oldHl) = compileJsIrExprToTempLocal ctx block mutableLocals inner
            let oldSlot = getOrAllocLocal ctx name
            let b2 = compileOldToNew b1 oldHl
            let b3 = storeNamedLocal b2 name
            if isPre then
                b3
            else
                emitLoadSlot ctx b3 Reg.RAX oldSlot
                b3
        | ERead(baseExpr, Named name, _) ->
            let (b1, objHl) = compileJsIrExprToTempLocal ctx block mutableLocals baseExpr
            let b2 = compileExpr ctx b1 (HL.JsPropGet(objHl, name))
            let oldName = freshJsIrTempName()
            let oldSlot = getOrAllocLocal ctx oldName
            emitStoreSlot ctx b2 oldSlot Reg.RAX
            let b3 = compileOldToNew b2 (HL.Var(src oldName))
            let newName = freshJsIrTempName()
            let newSlot = getOrAllocLocal ctx newName
            emitStoreSlot ctx b3 newSlot Reg.RAX
            let b4 = compilePropSet ctx b3 objHl name (HL.Var(src newName))
            if isPre then
                emitLoadSlot ctx b4 Reg.RAX newSlot
            else
                emitLoadSlot ctx b4 Reg.RAX oldSlot
            b4
        | ERead(baseExpr, Computed keyExpr, _) ->
            let (b1, objHl) = compileJsIrExprToTempLocal ctx block mutableLocals baseExpr
            let (b2, keyHl) = compileJsIrExprToTempLocal ctx b1 mutableLocals keyExpr
            let b3 = compileDynPropGet ctx b2 objHl keyHl
            let oldName = freshJsIrTempName()
            let oldSlot = getOrAllocLocal ctx oldName
            emitStoreSlot ctx b3 oldSlot Reg.RAX
            let b4 = compileOldToNew b3 (HL.Var(src oldName))
            let newName = freshJsIrTempName()
            let newSlot = getOrAllocLocal ctx newName
            emitStoreSlot ctx b4 newSlot Reg.RAX
            let b5 = compileDynPropSet ctx b4 objHl keyHl (HL.Var(src newName))
            if isPre then
                emitLoadSlot ctx b5 Reg.RAX newSlot
            else
                emitLoadSlot ctx b5 Reg.RAX oldSlot
            b5
        | ERead(baseExpr, Private pid, _) ->
            let (b1, objHl) = compileJsIrExprToTempLocal ctx block mutableLocals baseExpr
            let keyHl = HL.Lit(HL.LFloat(float pid))
            let b2 = compileDynPropGet ctx b1 objHl keyHl
            let oldName = freshJsIrTempName()
            let oldSlot = getOrAllocLocal ctx oldName
            emitStoreSlot ctx b2 oldSlot Reg.RAX
            let b3 = compileOldToNew b2 (HL.Var(src oldName))
            let newName = freshJsIrTempName()
            let newSlot = getOrAllocLocal ctx newName
            emitStoreSlot ctx b3 newSlot Reg.RAX
            let b4 = compileDynPropSet ctx b3 objHl keyHl (HL.Var(src newName))
            if isPre then
                emitLoadSlot ctx b4 Reg.RAX newSlot
            else
                emitLoadSlot ctx b4 Reg.RAX oldSlot
            b4
        | _ ->
            compileFallback (sprintf "unary-%A" (if isInc then (if isPre then Js.Lang.Ast.UnaryOp.PreInc else Js.Lang.Ast.UnaryOp.PostInc) else (if isPre then Js.Lang.Ast.UnaryOp.PreDec else Js.Lang.Ast.UnaryOp.PostDec)))
    let tryCompileTypeofStringCompare op left right =
        let compileWithInner inner strLit =
            let (b1, innerHl) = compileJsIrExprToTempLocal ctx block mutableLocals inner
            let jsOp =
                match op with
                | Js.Lang.Ast.BinOp.Eq
                | Js.Lang.Ast.BinOp.StrictEq -> JsStrictEq
                | Js.Lang.Ast.BinOp.Ne
                | Js.Lang.Ast.BinOp.StrictNe -> JsStrictNe
                | _ -> failwith "unreachable"
            Some (compileExpr ctx b1 (HL.JsOp(jsOp, [HL.JsOp(JsTypeOf, [innerHl]); HL.Lit(HL.LString strLit)])))
        match left, right with
        | EUnary(Js.Lang.Ast.UnaryOp.TypeOf, inner), ELiteral(LString s)
        | ELiteral(LString s), EUnary(Js.Lang.Ast.UnaryOp.TypeOf, inner) ->
            compileWithInner inner s
        | _ -> None
    match expr with
    | ELiteral lit ->
        match lit with
        | LUndefined ->
            emitMovImm64 ctx block Reg.RAX tagUndefined
            block
        | LNull ->
            emitMovImm64 ctx block Reg.RAX tagNull
            block
        | LBool true ->
            emitMovImm64 ctx block Reg.RAX tagTrue
            block
        | LBool false ->
            emitMovImm64 ctx block Reg.RAX tagFalse
            block
        | LNumber n ->
            compileExpr ctx block (HL.Lit(HL.LFloat n))
        | LString s ->
            compileExpr ctx block (HL.Lit(HL.LString s))
        | LBigInt s ->
            compileExpr ctx block (HL.Builtin("js_bigint_from_string", [HL.Lit(HL.LString s)]))
    | EArray items ->
        compileJsIrNewArrayDirect ctx block mutableLocals items
    | EObject props ->
        compileJsIrNewObjectDirect ctx block mutableLocals props
    | EFunction fn ->
        compileJsIrFunctionValueDirect ctx block None fn.Name fn
    | EVar name ->
        compileExpr ctx block (HL.Var(src name))
    | EThis ->
        compileExpr ctx block (HL.Var(src "this"))
    | EGlobalThis ->
        compileExpr ctx block (HL.Builtin("load_global_this", []))
    | ERead(baseExpr, Named name, _) ->
        let specialDocumentGlobalRead =
            match baseExpr, name with
            | EGlobalThis, "document"
            | EVar "window", "document"
            | EVar "globalThis", "document" -> true
            | _ -> false
        let isGlobalBase =
            match baseExpr with
            | EGlobalThis -> true
            | EVar baseName -> baseName = "window" || baseName = "globalThis" || baseName = "document"
            | _ -> false
        if specialDocumentGlobalRead then
            compileDynPropGet ctx block (HL.Var(src "window")) (HL.Lit(HL.LString "document"))
        elif isGlobalBase then
            let globalExpr =
                match baseExpr with
                | EVar "document" -> EVar "document"
                | _ -> baseExpr
            match tryCompileJsIrNamedReadChainViaFallback ctx block (ERead(globalExpr, Named name, false)) with
            | Some fastBlock -> fastBlock
            | None ->
                let objExpr =
                    match baseExpr with
                    | EVar "document" -> HL.Var(src "document")
                    | _ -> HL.Builtin("load_global_this", [])
                compileDynPropGet ctx block objExpr (HL.Lit(HL.LString name))
        else
            let propHash = Js.Runtime.Builtins.hashPropertyName name
            let icAddr = int64 (Js.Compile.JsToHL.allocICSlot())
            let propNameVal = Js.Runtime.Heap.get().AllocPermanentStringValue(name).Bits
            System.Runtime.InteropServices.Marshal.WriteInt32(nativeint icAddr + 72n, propNameVal)
            let (b1, objHl) = compileJsIrExprToTempLocal ctx block mutableLocals baseExpr
            compileICGet ctx b1 objHl propHash icAddr
    | ERead(baseExpr, Computed key, _) ->
        let (b1, objHl) = compileJsIrExprToTempLocal ctx block mutableLocals baseExpr
        let (b2, keyHl) = compileJsIrExprToTempLocal ctx b1 mutableLocals key
        compileDynPropGet ctx b2 objHl keyHl
    | ERead(baseExpr, Private pid, _) ->
        let (b1, objHl) = compileJsIrExprToTempLocal ctx block mutableLocals baseExpr
        compileDynPropGet ctx b1 objHl (HL.Lit(HL.LFloat(float pid)))
    | EWrite(baseExpr, Named name, EFunction fn, _) ->
        let (b1, objHl) = compileJsIrExprToTempLocal ctx block mutableLocals baseExpr
        let b2 = compileJsIrFunctionValueDirect ctx b1 None fn.Name fn
        let fnTmp = freshJsIrTempName()
        let fnOff = getOrAllocLocal ctx fnTmp
        emitStoreSlot ctx b2 fnOff Reg.RAX
        compilePropSet ctx b2 objHl name (HL.Var(src fnTmp))
    | EWrite(baseExpr, Named name, ((ERead(_, Named _, _)) as rhsRead), _) ->
        let (b1, objHl) = compileJsIrExprToTempLocal ctx block mutableLocals baseExpr
        let b2 =
            match tryCompileJsIrNamedReadChainViaFallback ctx b1 rhsRead with
            | Some fastBlock -> fastBlock
            | None -> compileJsIrExprDirect ctx b1 mutableLocals rhsRead
        let valueTmp = freshJsIrTempName()
        let valueOff = getOrAllocLocal ctx valueTmp
        emitStoreSlot ctx b2 valueOff Reg.RAX
        compilePropSet ctx b2 objHl name (HL.Var(src valueTmp))
    | EWrite(baseExpr, Named name, value, _) ->
        let (b1, objHl) = compileJsIrExprToTempLocal ctx block mutableLocals baseExpr
        let (b2, valueHl) = compileJsIrExprToTempLocal ctx b1 mutableLocals value
        compilePropSet ctx b2 objHl name valueHl
    | EWrite(baseExpr, Computed key, value, _) ->
        let (b1, objHl) = compileJsIrExprToTempLocal ctx block mutableLocals baseExpr
        let (b2, keyHl) = compileJsIrExprToTempLocal ctx b1 mutableLocals key
        let (b3, valueHl) = compileJsIrExprToTempLocal ctx b2 mutableLocals value
        compileDynPropSet ctx b3 objHl keyHl valueHl
    | EWrite(baseExpr, Private pid, value, _) ->
        let (b1, objHl) = compileJsIrExprToTempLocal ctx block mutableLocals baseExpr
        let (b2, valueHl) = compileJsIrExprToTempLocal ctx b1 mutableLocals value
        compileDynPropSet ctx b2 objHl (HL.Lit(HL.LFloat(float pid))) valueHl
    | EAssign(EVar name, rhs) ->
        let b1 =
            compileJsIrExprDirect ctx block mutableLocals rhs
        match ctx.CaptureIndices.TryGetValue(name) with
        | true, captIdx ->
            emitPush ctx b1 Reg.RAX
            emitLoadSlot ctx b1 Reg.RCX 32
            emit ctx b1 (X64.movImm64 Reg.RDX (uint64 -8L))
            emit ctx b1 (x64And Reg.RCX Reg.RDX)
            emit ctx b1 (X64.addRegReg Reg.RCX Reg.R14)
            let captOff = 16 + captIdx * 4
            emit ctx b1 (mov32RegMemDisp32 Reg.RCX Reg.RCX captOff)
            emit ctx b1 (X64.movImm64 Reg.RDX (uint64 -8L))
            emit ctx b1 (x64And Reg.RCX Reg.RDX)
            emit ctx b1 (X64.addRegReg Reg.RCX Reg.R14)
            emitPop ctx b1 Reg.RAX
            emit ctx b1 (movMemDisp32Reg Reg.RCX 8 Reg.RAX)
            b1
        | false, _ ->
            ctx.ImplicitUndefinedLocals.Remove(name) |> ignore
            let off = getOrAllocLocal ctx name
            if ctx.BoxedVars.Contains(name) then
                emitBoxWrite ctx b1 off
            else
                emitStoreSlot ctx b1 off Reg.RAX
            b1
    | ECall(target, thisArgOpt, args, kind, _) ->
        match kind with
        | CallKind.Plain ->
            compileJsIrCallDirect ctx block mutableLocals target thisArgOpt args
        | CallKind.Method ->
            match thisArgOpt with
            | Some thisExpr ->
                match tryCompileObjectKeysJoinDirect ctx block mutableLocals target thisExpr args with
                | Some fastEnd -> fastEnd
                | None ->
                    match target with
                    | ERead(baseExpr, Named "call", _) when baseExpr = thisExpr ->
                        match args with
                        | thisArg :: restArgs ->
                            compileJsIrCallDirect ctx block mutableLocals baseExpr (Some thisArg) restArgs
                        | [] ->
                            compileJsIrCallDirect ctx block mutableLocals baseExpr None []
                    | _ ->
                        compileJsIrMethodCallDirect ctx block mutableLocals target thisExpr args
            | None -> compileJsIrCallDirect ctx block mutableLocals target None args
        | CallKind.Construct ->
            compileJsIrConstructDirect ctx block mutableLocals target args
    | EBuiltinCall(name, args) ->
        compileExpr ctx block (HL.Builtin(name, args |> List.map (jsIrExprToHL mutableLocals)))
    | EConditional(cond, thn, els) ->
        let trueBlock = jitNewBlock ctx.Cfg
        let falseBlock = jitNewBlock ctx.Cfg
        let joinBlock = jitNewBlock ctx.Cfg
        let resultSlot = allocSlot ctx
        emitJsIrCondBranchDirect ctx block mutableLocals cond trueBlock falseBlock

        let trueEnd = compileJsIrExprDirect ctx trueBlock mutableLocals thn
        emitStoreSlot ctx trueEnd resultSlot Reg.RAX
        jitTerm ctx.Cfg trueEnd (CJmp joinBlock)

        let falseEnd = compileJsIrExprDirect ctx falseBlock mutableLocals els
        emitStoreSlot ctx falseEnd resultSlot Reg.RAX
        jitTerm ctx.Cfg falseEnd (CJmp joinBlock)

        emitLoadSlot ctx joinBlock Reg.RAX resultSlot
        joinBlock
    | EDelete(baseExpr, Named name) ->
        let (b1, objHl) = compileJsIrExprToTempLocal ctx block mutableLocals baseExpr
        compileExpr ctx b1 (HL.Builtin("obj_delete_by_name", [objHl; HL.Lit(HL.LString name)]))
    | EDelete(baseExpr, Computed key) ->
        let (b1, objHl) = compileJsIrExprToTempLocal ctx block mutableLocals baseExpr
        let (b2, keyHl) = compileJsIrExprToTempLocal ctx b1 mutableLocals key
        compileExpr ctx b2 (HL.Builtin("obj_delete_by_key", [objHl; keyHl]))
    | EDelete(baseExpr, Private pid) ->
        let (b1, objHl) = compileJsIrExprToTempLocal ctx block mutableLocals baseExpr
        compileExpr ctx b1 (HL.Builtin("obj_delete_by_key", [objHl; HL.Lit(HL.LFloat(float pid))]))
    | ETypeOf inner ->
        let (b1, innerHl) = compileJsIrExprToTempLocal ctx block mutableLocals inner
        compileExpr ctx b1 (HL.JsOp(JsTypeOf, [innerHl]))
    | EAwait inner ->
        let (b1, innerHl) = compileJsIrExprToTempLocal ctx block mutableLocals inner
        compileExpr ctx b1 (HL.Await(innerHl, src "__asyncPromise"))
    | EYield inner ->
        let (b1, innerHl) =
            match inner with
            | Some value ->
                let (b1, valueHl) = compileJsIrExprToTempLocal ctx block mutableLocals value
                b1, valueHl
            | None ->
                block, HL.Lit HL.LUndefined
        compileExpr ctx b1 (HL.Yield(innerHl, src "__generatorState"))
    | EInstanceOf(a, b) ->
        let (b1, aHl) = compileJsIrExprToTempLocal ctx block mutableLocals a
        let (b2, bHl) = compileJsIrExprToTempLocal ctx b1 mutableLocals b
        compileExpr ctx b2 (HL.Builtin("js_instanceof", [aHl; bHl]))
    | EIn(a, b) ->
        let (b1, aHl) = compileJsIrExprToTempLocal ctx block mutableLocals a
        let (b2, bHl) = compileJsIrExprToTempLocal ctx b1 mutableLocals b
        compileExpr ctx b2 (HL.Builtin("js_in", [aHl; bHl]))
    | ESequence items ->
        let mutable curBlock = block
        if items.IsEmpty then
            emitMovImm64 ctx curBlock Reg.RAX tagUndefined
            curBlock
        else
            for item in items do
                curBlock <- compileJsIrExprDirect ctx curBlock mutableLocals item
            curBlock
    | EAssign(ERead(baseExpr, key, _), rhs) ->
        compileJsIrExprDirect ctx block mutableLocals (EWrite(baseExpr, key, rhs, true))
    | EUnary(op, inner) ->
        match op with
        | Js.Lang.Ast.UnaryOp.Delete ->
            match inner with
            | ERead(baseExpr, key, _) -> compileJsIrExprDirect ctx block mutableLocals (EDelete(baseExpr, key))
            | _ ->
                emitMovImm64 ctx block Reg.RAX tagTrue
                block
        | Js.Lang.Ast.UnaryOp.TypeOf ->
            let (b1, innerHl) = compileJsIrExprToTempLocal ctx block mutableLocals inner
            compileExpr ctx b1 (HL.JsOp(JsTypeOf, [innerHl]))
        | Js.Lang.Ast.UnaryOp.Not ->
            match inner with
            | ELiteral lit ->
                let truthy = tryLiteralTruthy lit |> Option.defaultValue true
                emitMovImm64 ctx block Reg.RAX (if truthy then tagFalse else tagTrue)
                block
            | EUnary(Js.Lang.Ast.UnaryOp.Not, inner2) ->
                match inner2 with
                | ELiteral lit ->
                    let truthy = tryLiteralTruthy lit |> Option.defaultValue true
                    emitMovImm64 ctx block Reg.RAX (if truthy then tagTrue else tagFalse)
                    block
                | _ ->
                    let b1 = compileJsIrExprDirect ctx block mutableLocals inner2
                    emitJsTruthyToBoolInRax ctx b1 (uint64 tagTrue) (uint64 tagFalse)
            | _ ->
                let b1 = compileJsIrExprDirect ctx block mutableLocals inner
                emitJsTruthyToBoolInRax ctx b1 (uint64 tagFalse) (uint64 tagTrue)
        | Js.Lang.Ast.UnaryOp.Neg ->
            let (b1, innerHl) = compileJsIrExprToTempLocal ctx block mutableLocals inner
            compileExpr ctx b1 (HL.JsOp(JsNeg, [innerHl]))
        | Js.Lang.Ast.UnaryOp.Pos ->
            let (b1, innerHl) = compileJsIrExprToTempLocal ctx block mutableLocals inner
            compileExpr ctx b1 (HL.Builtin("to_number", [innerHl]))
        | Js.Lang.Ast.UnaryOp.BitNot ->
            let (b1, innerHl) = compileJsIrExprToTempLocal ctx block mutableLocals inner
            compileExpr ctx b1 (HL.Builtin("js_bitnot", [innerHl]))
        | Js.Lang.Ast.UnaryOp.Void ->
            let b1 = compileJsIrExprDirect ctx block mutableLocals inner
            emitMovImm64 ctx b1 Reg.RAX tagUndefined
            b1
        | Js.Lang.Ast.UnaryOp.PreInc ->
            compileDirectIncDec true true inner
        | Js.Lang.Ast.UnaryOp.PreDec ->
            compileDirectIncDec true false inner
        | Js.Lang.Ast.UnaryOp.PostInc ->
            compileDirectIncDec false true inner
        | Js.Lang.Ast.UnaryOp.PostDec ->
            compileDirectIncDec false false inner
        | _ ->
            compileFallback (sprintf "unary-%A" op)
    | EBinary(op, a, b) ->
        match op with
        | Js.Lang.Ast.BinOp.And ->
            let b1 = compileJsIrExprDirect ctx block mutableLocals a
            let resultSlot = allocSlot ctx
            let trueBlock = jitNewBlock ctx.Cfg
            let joinBlock = jitNewBlock ctx.Cfg
            emitStoreSlot ctx b1 resultSlot Reg.RAX
            emitJsTruthyBranchFromRax ctx b1 trueBlock joinBlock
            let b2 = compileJsIrExprDirect ctx trueBlock mutableLocals b
            emitStoreSlot ctx b2 resultSlot Reg.RAX
            jitTerm ctx.Cfg b2 (CJmp joinBlock)
            emitLoadSlot ctx joinBlock Reg.RAX resultSlot
            joinBlock
        | Js.Lang.Ast.BinOp.Or ->
            let b1 = compileJsIrExprDirect ctx block mutableLocals a
            let resultSlot = allocSlot ctx
            let falseBlock = jitNewBlock ctx.Cfg
            let joinBlock = jitNewBlock ctx.Cfg
            emitStoreSlot ctx b1 resultSlot Reg.RAX
            emitJsTruthyBranchFromRax ctx b1 joinBlock falseBlock
            let b2 = compileJsIrExprDirect ctx falseBlock mutableLocals b
            emitStoreSlot ctx b2 resultSlot Reg.RAX
            jitTerm ctx.Cfg b2 (CJmp joinBlock)
            emitLoadSlot ctx joinBlock Reg.RAX resultSlot
            joinBlock
        | Js.Lang.Ast.BinOp.NullCoalesce ->
            let b1 = compileJsIrExprDirect ctx block mutableLocals a
            let resultSlot = allocSlot ctx
            let nullishBlock = jitNewBlock ctx.Cfg
            let joinBlock = jitNewBlock ctx.Cfg
            emitStoreSlot ctx b1 resultSlot Reg.RAX
            emitMovRR ctx b1 Reg.RCX Reg.RAX
            emitMovImm64 ctx b1 Reg.RDX (uint64 tagNull)
            let c1 = jitNewBlock ctx.Cfg
            jitTerm ctx.Cfg b1 (CJcc(CEqual(Reg.RCX, Reg.RDX), nullishBlock, c1))
            emitMovImm64 ctx c1 Reg.RDX (uint64 tagUndefined)
            jitTerm ctx.Cfg c1 (CJcc(CEqual(Reg.RCX, Reg.RDX), nullishBlock, joinBlock))
            let b2 = compileJsIrExprDirect ctx nullishBlock mutableLocals b
            emitStoreSlot ctx b2 resultSlot Reg.RAX
            jitTerm ctx.Cfg b2 (CJmp joinBlock)
            emitLoadSlot ctx joinBlock Reg.RAX resultSlot
            joinBlock
        | Js.Lang.Ast.BinOp.Eq
        | Js.Lang.Ast.BinOp.Ne
        | Js.Lang.Ast.BinOp.StrictEq
        | Js.Lang.Ast.BinOp.StrictNe ->
            match tryCompileTypeofStringCompare op a b with
            | Some compiled -> compiled
            | None ->
                let jsOp =
                    match op with
                    | Js.Lang.Ast.BinOp.Eq -> JsEq
                    | Js.Lang.Ast.BinOp.Ne -> JsNe
                    | Js.Lang.Ast.BinOp.StrictEq -> JsStrictEq
                    | Js.Lang.Ast.BinOp.StrictNe -> JsStrictNe
                    | _ -> failwith "unreachable"
                compileDirectEquality jsOp a b
        | _ ->
            let (b1, aHl) = compileJsIrExprToTempLocal ctx block mutableLocals a
            let (b2, bHl) = compileJsIrExprToTempLocal ctx b1 mutableLocals b
            match op with
            | Js.Lang.Ast.BinOp.Add -> compileExpr ctx b2 (HL.JsOp(JsAdd, [aHl; bHl]))
            | Js.Lang.Ast.BinOp.Sub -> compileExpr ctx b2 (HL.JsOp(JsSub, [aHl; bHl]))
            | Js.Lang.Ast.BinOp.Mul -> compileExpr ctx b2 (HL.JsOp(JsMul, [aHl; bHl]))
            | Js.Lang.Ast.BinOp.Div -> compileExpr ctx b2 (HL.JsOp(JsDiv, [aHl; bHl]))
            | Js.Lang.Ast.BinOp.Mod -> compileExpr ctx b2 (HL.JsOp(JsMod, [aHl; bHl]))
            | Js.Lang.Ast.BinOp.Exp -> compileExpr ctx b2 (HL.Builtin("math_pow", [aHl; bHl]))
            | Js.Lang.Ast.BinOp.Lt -> compileExpr ctx b2 (HL.JsOp(JsLt, [aHl; bHl]))
            | Js.Lang.Ast.BinOp.Le -> compileExpr ctx b2 (HL.JsOp(JsLe, [aHl; bHl]))
            | Js.Lang.Ast.BinOp.Gt -> compileExpr ctx b2 (HL.JsOp(JsGt, [aHl; bHl]))
            | Js.Lang.Ast.BinOp.Ge -> compileExpr ctx b2 (HL.JsOp(JsGe, [aHl; bHl]))
            | Js.Lang.Ast.BinOp.BitAnd -> compileExpr ctx b2 (HL.Builtin("js_bitand", [aHl; bHl]))
            | Js.Lang.Ast.BinOp.BitOr -> compileExpr ctx b2 (HL.Builtin("js_bitor", [aHl; bHl]))
            | Js.Lang.Ast.BinOp.BitXor -> compileExpr ctx b2 (HL.Builtin("js_bitxor", [aHl; bHl]))
            | Js.Lang.Ast.BinOp.Shl -> compileExpr ctx b2 (HL.Builtin("js_shl", [aHl; bHl]))
            | Js.Lang.Ast.BinOp.Shr -> compileExpr ctx b2 (HL.Builtin("js_shr", [aHl; bHl]))
            | Js.Lang.Ast.BinOp.UShr -> compileExpr ctx b2 (HL.Builtin("js_ushr", [aHl; bHl]))
            | Js.Lang.Ast.BinOp.And -> compileExpr ctx b2 (HL.JsOp(JsAnd, [aHl; bHl]))
            | Js.Lang.Ast.BinOp.Or -> compileExpr ctx b2 (HL.JsOp(JsOr, [aHl; bHl]))
            | Js.Lang.Ast.BinOp.NullCoalesce -> compileExpr ctx b2 (HL.JsOp(JsNullCoalesce, [aHl; bHl]))
            | Js.Lang.Ast.BinOp.In -> compileExpr ctx b2 (HL.Builtin("js_in", [aHl; bHl]))
            | Js.Lang.Ast.BinOp.InstanceOf -> compileExpr ctx b2 (HL.Builtin("js_instanceof", [aHl; bHl]))
            | _ ->
                compileFallback (sprintf "binary-%A" op)
    | _ ->
        unsupportedJsIr "unsupported JsIR expression in baseline direct path: %s" (Js.Compile.JsIR.Pretty.exprShape 3 expr)

// ============================================================================
// Top-level compilation
// ============================================================================

/// Create a new baseline context
let private createCtx (cfg: BLJitCfg) (builtins: BuiltinRegistry) (funcName: string) (isMain: bool) (initialOffset: int) (captures: Dictionary<string, int>) (parms: string list) (rest: string option) =
    {
        Cfg = cfg
        Locals = Dictionary()
        NextSlot = initialOffset - 8
        InitialStackOffset = initialOffset
        IsMainEntry = isMain
        LoopStack = Stack()
        BlockStack = Stack()
        LabelTargets = Stack()
        TryStack = Stack()
        FuncName = funcName
        CaptureIndices = captures
        Params = parms
        HasThis = false
        RestParam = rest
        Builtins = builtins
        IsInsideClosure = not isMain  // all JsCall functions get env as arg[0]
        BoxedVars = HashSet()
        NeedsBoxing = HashSet()
        ImplicitUndefinedLocals = HashSet()
        FtIdx = -1
        DebugCallSeq = 0
        DebugThrowSeq = 0
        PendingLabel = None
        VisibleCaptureCandidates = None
        AvailableCapturesCache = ref None
    }

/// Compile a single function body for baseline JIT
let private compileFunction (cfg: BLJitCfg) (builtins: BuiltinRegistry) (funcName: string) (ftIdx: int) (parms: Ident list) (rest: Ident option) (body: PendingFunctionBody) (captureNames: string list) : unit =
    let sw = if blProfileDeferred then Some (System.Diagnostics.Stopwatch.StartNew()) else None
    let mark label =
        match sw with
        | Some sw ->
            eprintfn "[baseline-deferred-func] ft=%d name=%s %s @ %dms" ftIdx funcName label sw.ElapsedMilliseconds
        | None -> ()
    match blTraceFtIdx with
    | Some traceFtIdx when traceFtIdx = ftIdx ->
        eprintfn "[baseline-trace-body] ftIdx=%d name=%s params=%d rest=%b captures=%A"
            ftIdx funcName parms.Length rest.IsSome captureNames
    | _ -> ()
    let initialStackOffset = -8
    let captures = Dictionary()
    for i in 0..captureNames.Length-1 do
        captures.[captureNames.[i]] <- i

    let mutable ctx = createCtx cfg builtins funcName false initialStackOffset captures (parms |> List.map identName) (rest |> Option.map identName)
    ctx <- { ctx with FtIdx = ftIdx }
    let usesJsIrParamConvention =
        match body with
        | PendingJsIR _ -> true
        | PendingHL _ -> false

    // Pre-allocate parameter locals
    let paramNames = parms |> List.map identName
    // In JsCall convention:
    // [RBP+16] = thisArg
    // [RBP+24] = argCount
    // [RBP+32] = args[0] (closure env)
    // [RBP+40] = args[1] (first user arg)
    // ...
    // We copy args from the stack into local slots
    let bodyStartBlock = jitNewBlock cfg
    let uniqueFuncLabel = sprintf "%s@ft%d" funcName ftIdx
    let funcEntryBlock = jitLabel cfg uniqueFuncLabel

    // Build body first so we know locals
    // Pre-allocate param slots
    if usesJsIrParamConvention then
        getOrAllocLocal ctx "this" |> ignore
    for pName in paramNames do
        getOrAllocLocal ctx pName |> ignore
    match rest with
    | Some restName -> getOrAllocLocal ctx (identName restName) |> ignore
    | None -> ()

    let paramSet = paramNames |> Set.ofList
    match body with
    | PendingHL bodyExpr ->
        // Upfront closure capture analysis: find all variables that any closure in the
        // body will capture, so we can box them at definition time instead of lazily.
        // This prevents the bug where a closure in a dead branch marks a variable as
        // boxed but the boxing code never executes.
        let allCaptures = collectClosureCapturesLegacy bodyExpr
        mark (sprintf "collect-captures count=%d" allCaptures.Count)
        for capName in allCaptures do
            ctx.NeedsBoxing.Add(capName) |> ignore
            // Pre-add PARAMETERS to BoxedVars so body reads through boxes.
            // Parameters are boxed in the prologue (built after body, runs before body).
            // Locals are NOT pre-added — they get boxed inline at their Let binding.
            if paramSet.Contains(capName) then
                ctx.BoxedVars.Add(capName) |> ignore
    | PendingJsIR(stmts, bodyMutableOpt) ->
        // JsIR closure creation already boxes captured locals/parameters on demand.
        // Avoid a full-body upfront capture walk here; on giant deferred roots that
        // scan dominates lazy startup and duplicates work done at function creation.
        mark "collect-captures-jsir skipped"

    // Exn chain slot is at InitialStackOffset
    let exnSlot = initialStackOffset

    // Compile body
    let bodyEnd =
        match body with
        | PendingHL bodyExpr ->
            compileExpr ctx bodyStartBlock bodyExpr
        | PendingJsIR(stmts, bodyMutableOpt) ->
            let bodyMutable = bodyMutableOpt |> Option.defaultWith (fun () -> jsIrCollectMutableLocals stmts)
            compileJsIrStmtListDirect ctx bodyStartBlock bodyMutable stmts
    mark (sprintf "compile-expr blocks=%d locals=%d pending=%d" cfg.Blocks.Count ctx.Locals.Count pendingFunctions.Count)
    // If body falls through, emit return
    if cfg.Blocks.[bodyEnd].Term.IsNone then
        // Restore exn chain and return
        emitLoadSlot ctx bodyEnd Reg.RDX exnSlot
        emitStoreCtx ctx bodyEnd exnChainOffset Reg.RDX
        // Save R12 (alloc ptr) to context so caller sees our allocations
        emitStoreCtx ctx bodyEnd allocPtrOffset Reg.R12
        emitMovRR ctx bodyEnd Reg.RSP Reg.RBP
        emitPop ctx bodyEnd Reg.RBP
        jitTerm ctx.Cfg bodyEnd CRet

    let restSlotOpt =
        rest
        |> Option.map identName
        |> Option.bind (fun restName -> ctx.Locals.TryGetValue(restName) |> function | true, slot -> Some slot | _ -> None)
    let restCountSlotOpt =
        restSlotOpt |> Option.map (fun _ -> allocSlot ctx)
    let restIndexSlotOpt =
        restSlotOpt |> Option.map (fun _ -> allocSlot ctx)

    // Now build prologue
    let frameSize = computeFrameSize ctx
    mark (sprintf "compute-frame frameSize=%d" frameSize)
    // Prologue: push rbp; mov rbp, rsp; sub rsp, frameSize
    emit ctx funcEntryBlock (X64.push Reg.RBP)
    emitMovRR ctx funcEntryBlock Reg.RBP Reg.RSP
    emitStackAlloc ctx funcEntryBlock frameSize

    // Zero-init frame
    let slotCount = (frameSize) / 8
    if slotCount > 0 then
        emit ctx funcEntryBlock (X64.xorRegReg Reg.RAX Reg.RAX)
        for off in [initialStackOffset .. -8 .. ctx.NextSlot + 8] do
            emitStoreSlot ctx funcEntryBlock off Reg.RAX

    // Save exception chain
    emitLoadCtx ctx funcEntryBlock Reg.RDX exnChainOffset
    emitStoreSlot ctx funcEntryBlock exnSlot Reg.RDX
    emitStoreCurrentBaselineFtIdx ctx funcEntryBlock ftIdx

    // Load parameters from JsCall frame into local slots.
    // [RBP+16] = thisArg
    // [RBP+24] = argCount including env
    // [RBP+32] = args[0] (closure env)
    // [RBP+40] = args[1] (first user arg)
    // HL bodies still use the older explicit-'this'-in-parms convention.
    // JsIR bodies keep 'this' implicit and list only user parameters.
    let argOffset = 40
    let mutable curPrologueBlock = funcEntryBlock
    if usesJsIrParamConvention then
        let thisSlot = ctx.Locals.["this"]
        emitLoadSlot ctx curPrologueBlock Reg.RAX 16
        emitStoreSlot ctx curPrologueBlock thisSlot Reg.RAX
    for i in 0..paramNames.Length-1 do
        let pName = paramNames.[i]
        let slot = ctx.Locals.[pName]
        if (not usesJsIrParamConvention) && i = 0 then
            // 'this' parameter comes from [RBP+16]
            emitLoadSlot ctx curPrologueBlock Reg.RAX 16
            emitStoreSlot ctx curPrologueBlock slot Reg.RAX
        else
            let userParamIndex =
                if usesJsIrParamConvention then i else i - 1
            let argPassedOrdinal = userParamIndex + 1
            // argCount includes env, so user arg #k exists iff (k + 1) < argCount.
            let hasArgBlock = jitNewBlock cfg
            let noArgBlock = jitNewBlock cfg
            let argJoinBlock = jitNewBlock cfg
            emitLoadSlot ctx curPrologueBlock Reg.RCX 24  // argCount (includes env)
            emitMovImm64 ctx curPrologueBlock Reg.RDX (uint64 argPassedOrdinal)
            // if (userParamIndex + 1) < argCount, arg was passed (unsigned below)
            jitTerm cfg curPrologueBlock (CJcc(Cond.CBelow(Reg.RDX, Reg.RCX), hasArgBlock, noArgBlock))
            // Has arg: load from stack
            let srcOff = argOffset + userParamIndex * 8
            if srcOff <= 127 then
                emitLoadSlot ctx hasArgBlock Reg.RAX srcOff
            else
                emit ctx hasArgBlock (movRegMemDisp32 Reg.RAX Reg.RBP srcOff)
            jitTerm cfg hasArgBlock (CJmp argJoinBlock)
            // No arg: use undefined
            emitMovImm64 ctx noArgBlock Reg.RAX tagUndefined
            jitTerm cfg noArgBlock (CJmp argJoinBlock)
            // Join: store to local
            emitStoreSlot ctx argJoinBlock slot Reg.RAX
            curPrologueBlock <- argJoinBlock

    match restSlotOpt, restCountSlotOpt, restIndexSlotOpt with
    | Some restSlot, Some restCountSlot, Some restIndexSlot ->
        let initRestBlock = jitNewBlock cfg
        let restReadyBlock = jitNewBlock cfg
        let loopCheckBlock = jitNewBlock cfg
        let loopBodyBlock = jitNewBlock cfg
        let loopDoneBlock = jitNewBlock cfg

        jitTerm cfg curPrologueBlock (CJmp initRestBlock)

        // restArgCount = max(userArgCount - namedParamCount, 0)
        let namedUserParamCount =
            if usesJsIrParamConvention then paramNames.Length
            else max 0 (paramNames.Length - 1)
        emitLoadSlot ctx initRestBlock Reg.RCX 24
        emit ctx initRestBlock (X64.subImm32 Reg.RCX 1)
        if namedUserParamCount > 0 then
            emit ctx initRestBlock (X64.subImm32 Reg.RCX namedUserParamCount)
        let countReadyBlock = jitNewBlock cfg
        let noRestArgsBlock = jitNewBlock cfg
        emit ctx initRestBlock (x64Test Reg.RCX Reg.RCX)
        emitMovImm64 ctx initRestBlock Reg.RDX 0UL
        jitTerm cfg initRestBlock (CJcc(Cond.CLess(Reg.RCX, Reg.RDX), noRestArgsBlock, countReadyBlock))

        emitMovImm64 ctx noRestArgsBlock Reg.RCX 0UL
        jitTerm cfg noRestArgsBlock (CJmp countReadyBlock)

        emitStoreSlot ctx countReadyBlock restCountSlot Reg.RCX
        emitMovImm64 ctx countReadyBlock Reg.RDX 0UL
        emitStoreSlot ctx countReadyBlock restIndexSlot Reg.RDX

        match ctx.Builtins.TryGetAddress "arr_alloc" with
        | Some createAddr ->
            emitStoreCtx ctx countReadyBlock allocPtrOffset Reg.R12
            emitStackCallAddrWithArgs ctx countReadyBlock createAddr 1 (fun () ->
                emitMovRR ctx countReadyBlock Reg.RAX Reg.RCX
                emit ctx countReadyBlock [| 0x48uy; 0xC1uy; 0xE0uy; 0x03uy |] // shl rax, 3
                emit ctx countReadyBlock (X64.addImm32 Reg.RAX 1)             // smi-tag
                emitPush ctx countReadyBlock Reg.RAX)
            emitLoadCtx ctx countReadyBlock Reg.R12 allocPtrOffset
            emitStoreSlot ctx countReadyBlock restSlot Reg.RAX
            jitTerm cfg countReadyBlock (CJmp loopCheckBlock)
        | None ->
            emitMovImm64 ctx countReadyBlock Reg.RAX tagUndefined
            emitStoreSlot ctx countReadyBlock restSlot Reg.RAX
            jitTerm cfg countReadyBlock (CJmp restReadyBlock)

        // Populate rest[i] from the JsCall frame's remaining user args.
        emitLoadSlot ctx loopCheckBlock Reg.RDX restIndexSlot
        emitLoadSlot ctx loopCheckBlock Reg.RCX restCountSlot
        jitTerm cfg loopCheckBlock (CJcc(Cond.CBelow(Reg.RDX, Reg.RCX), loopBodyBlock, loopDoneBlock))

        // value = *(RBP + 40 + (namedUserParamCount + i)*8)
        emitLoadSlot ctx loopBodyBlock Reg.RDX restIndexSlot
        emitMovRR ctx loopBodyBlock Reg.RAX Reg.RDX
        emit ctx loopBodyBlock [| 0x48uy; 0xC1uy; 0xE0uy; 0x03uy |] // shl rax, 3
        emit ctx loopBodyBlock (X64.addImm32 Reg.RAX (40 + namedUserParamCount * 8))
        emit ctx loopBodyBlock (X64.addRegReg Reg.RAX Reg.RBP)
        emit ctx loopBodyBlock (movRegMem Reg.RAX Reg.RAX)
        emitStoreCtx ctx loopBodyBlock allocPtrOffset Reg.R12
        match ctx.Builtins.TryGetAddress "arr_set" with
        | Some setAddr ->
            emitStackCallAddrWithArgs ctx loopBodyBlock setAddr 3 (fun () ->
                emitPush ctx loopBodyBlock Reg.RAX
                emitLoadSlot ctx loopBodyBlock Reg.RDX restIndexSlot
                emitMovRR ctx loopBodyBlock Reg.RAX Reg.RDX
                emit ctx loopBodyBlock [| 0x48uy; 0xC1uy; 0xE0uy; 0x03uy |] // shl rax, 3
                emit ctx loopBodyBlock (X64.addImm32 Reg.RAX 1)
                emitPush ctx loopBodyBlock Reg.RAX
                emitLoadSlot ctx loopBodyBlock Reg.RAX restSlot
                emitPush ctx loopBodyBlock Reg.RAX)
        | None ->
            ()
        emitLoadCtx ctx loopBodyBlock Reg.R12 allocPtrOffset

        // i++
        emitLoadSlot ctx loopBodyBlock Reg.RDX restIndexSlot
        emit ctx loopBodyBlock (X64.addImm32 Reg.RDX 1)
        emitStoreSlot ctx loopBodyBlock restIndexSlot Reg.RDX
        jitTerm cfg loopBodyBlock (CJmp loopCheckBlock)

        jitTerm cfg loopDoneBlock (CJmp restReadyBlock)
        curPrologueBlock <- restReadyBlock
    | _ -> ()

    // Eagerly box any parameters that will be captured by closures.
    // BoxedVars was pre-populated for these params so the body reads through boxes,
    // but we must still emit the actual boxing code here in the prologue.
    for i in 0..paramNames.Length-1 do
        let pName = paramNames.[i]
        if ctx.NeedsBoxing.Contains(pName) then
            let slot = ctx.Locals.[pName]
            emitBoxVar ctx curPrologueBlock slot

    // Tier-up counter check (if callback is set up)
    if tierUpCallbackAddr <> 0n then
        let counterAddr = counterAddress ftIdx
        let skipBlock = jitNewBlock cfg
        let tierUpBlock = jitNewBlock cfg

        // Decrement counter: mov rcx, counterAddr; mov rax, [rcx]; dec rax; mov [rcx], rax
        emitMovImm64 ctx curPrologueBlock Reg.RCX (uint64 counterAddr)
        emit ctx curPrologueBlock (movRegMem Reg.RAX Reg.RCX)           // rax = counter value
        emit ctx curPrologueBlock (X64.subImm32 Reg.RAX 1)              // dec rax
        emit ctx curPrologueBlock (movMemReg Reg.RCX Reg.RAX)           // store back
        // If counter != 0, skip tier-up
        jitTerm ctx.Cfg curPrologueBlock (CJcc(Cond.CNotZero(Reg.RAX), skipBlock, tierUpBlock))

        // Tier-up block: call managed callback, then OSR tail-jump
        emitStoreCtx ctx tierUpBlock allocPtrOffset Reg.R12
        emit ctx tierUpBlock (X64.push Reg.RBX)
        emit ctx tierUpBlock (X64.push Reg.R12)
        emit ctx tierUpBlock (X64.push Reg.R14)
        emitMovRR ctx tierUpBlock Reg.RBX Reg.RSP
        emit ctx tierUpBlock (andImm32 Reg.RSP -16)
        emit ctx tierUpBlock (X64.movImm32 Reg.RDI (uint32 ftIdx))
        emitMovImm64 ctx tierUpBlock Reg.RAX (uint64 tierUpCallbackAddr)
        emit ctx tierUpBlock (X64.callReg Reg.RAX)
        // RAX = optimized code address (0 on failure)
        emitMovRR ctx tierUpBlock Reg.RSP Reg.RBX
        emit ctx tierUpBlock (X64.pop Reg.R14)
        emit ctx tierUpBlock (X64.pop Reg.R12)
        emit ctx tierUpBlock (X64.pop Reg.RBX)
        emitLoadCtx ctx tierUpBlock Reg.R12 allocPtrOffset
        // OSR: if callback returned valid address, tail-jump to optimized code
        let prologueOsrBlock = jitNewBlock cfg
        jitTerm ctx.Cfg tierUpBlock (CJcc(Cond.CNotZero(Reg.RAX), prologueOsrBlock, skipBlock))
        // OSR tail-jump: restore exception chain, tear down frame, jump
        let exnSlot = initialStackOffset
        emitLoadSlot ctx prologueOsrBlock Reg.RDX exnSlot
        emitStoreCtx ctx prologueOsrBlock exnChainOffset Reg.RDX
        emitStoreCtx ctx prologueOsrBlock allocPtrOffset Reg.R12
        emitMovRR ctx prologueOsrBlock Reg.RCX Reg.RAX
        emitMovRR ctx prologueOsrBlock Reg.RSP Reg.RBP
        emitPop ctx prologueOsrBlock Reg.RBP
        emit ctx prologueOsrBlock (jmpReg Reg.RCX)
        jitTerm ctx.Cfg prologueOsrBlock CRet  // unreachable

        // Skip block → body
        jitTerm ctx.Cfg skipBlock (CJmp bodyStartBlock)
    else
        // No tier-up callback set up, connect directly to body
        jitTerm ctx.Cfg curPrologueBlock (CJmp bodyStartBlock)

/// Compile a baseline program: main body + all functions
let compileProgram (builtins: BuiltinRegistry) (prog: HL.Module) : byte[] * Map<string, int> =
    let sw = System.Diagnostics.Stopwatch.StartNew()
    clearPendingFunctions()

    let cfg : BLJitCfg = { Blocks = ResizeArray<CBlock>(); Labels = Dictionary<string, int>() }
    let _ = jitLabel cfg "<main>"

    // Compile main body
    let mainInitialStackOffset = -40  // 4 callee-saved pushes
    let mainCtx = createCtx cfg builtins "<main>" true mainInitialStackOffset (Dictionary()) [] None

    // Upfront closure capture analysis for main body
    // Main-only lazy startup only needs safe boxing, not minimal boxing.
    // The legacy collector is a single traversal and is materially cheaper on giant bundles.
    let mainCaptures = collectClosureCapturesLegacy prog.Main
    for capName in mainCaptures do
        mainCtx.NeedsBoxing.Add(capName) |> ignore

    let mainBodyStartBlock = jitNewBlock cfg
    let mainBodyEnd = compileExpr mainCtx mainBodyStartBlock prog.Main

    // Main body return
    if cfg.Blocks.[mainBodyEnd].Term.IsNone then
        emitMovRR mainCtx mainBodyEnd Reg.RCX Reg.RAX
        let exnSlot = mainInitialStackOffset
        emitLoadSlot mainCtx mainBodyEnd Reg.RDX exnSlot
        emitStoreCtx mainCtx mainBodyEnd exnChainOffset Reg.RDX
        emitStoreCtx mainCtx mainBodyEnd allocPtrOffset Reg.R12
        emitMovRR mainCtx mainBodyEnd Reg.RAX Reg.RCX
        emitLoadSlot mainCtx mainBodyEnd Reg.R15 -32
        emitLoadSlot mainCtx mainBodyEnd Reg.R14 -24
        emitLoadSlot mainCtx mainBodyEnd Reg.R13 -16
        emitLoadSlot mainCtx mainBodyEnd Reg.R12 -8
        emitMovRR mainCtx mainBodyEnd Reg.RSP Reg.RBP
        emitPop mainCtx mainBodyEnd Reg.RBP
        jitTerm cfg mainBodyEnd CRet

    // Build main prologue
    let mainFrameSize = computeFrameSize mainCtx
    let mainEntryBlock = cfg.Labels.["<main>"]
    let argReg = Reg.RDI  // context passed in RDI

    emit mainCtx mainEntryBlock (X64.push Reg.RBP)
    emitMovRR mainCtx mainEntryBlock Reg.RBP Reg.RSP
    emitPush mainCtx mainEntryBlock Reg.R12
    emitPush mainCtx mainEntryBlock Reg.R13
    emitPush mainCtx mainEntryBlock Reg.R14
    emitPush mainCtx mainEntryBlock Reg.R15
    emitStackAlloc mainCtx mainEntryBlock mainFrameSize
    // Load R14 = heapBase, R12 = allocPtr from context
    emit mainCtx mainEntryBlock (movRegMemDisp8 Reg.R14 argReg 48y)
    emit mainCtx mainEntryBlock (movRegMemDisp8 Reg.R12 argReg 0y)
    // Conditional set EntryRBP
    emitLoadCtx mainCtx mainEntryBlock Reg.RAX entryRBPOffset
    emit mainCtx mainEntryBlock (X64.cmpImm32 Reg.RAX 0)
    emit mainCtx mainEntryBlock (X64.cmove Reg.RAX Reg.RBP)
    emitStoreCtx mainCtx mainEntryBlock entryRBPOffset Reg.RAX
    // Zero init
    let mainSlotCount = mainFrameSize / 8
    if mainSlotCount > 0 then
        emit mainCtx mainEntryBlock (X64.xorRegReg Reg.RAX Reg.RAX)
        for off in [mainInitialStackOffset .. -8 .. mainCtx.NextSlot + 8] do
            emitStoreSlot mainCtx mainEntryBlock off Reg.RAX
    // Save exception chain
    emitLoadCtx mainCtx mainEntryBlock Reg.RDX exnChainOffset
    emitStoreSlot mainCtx mainEntryBlock mainInitialStackOffset Reg.RDX

    jitTerm cfg mainEntryBlock (CJmp mainBodyStartBlock)

    // Compile pending functions (may add more pending functions)
    let mutable compiled = 0
    while compiled < pendingFunctions.Count do
        let (name, ftIdx, parms, rest, body, captures) = pendingFunctions.[compiled]
        compileFunction cfg builtins name ftIdx parms rest body captures
        compiled <- compiled + 1

    // Fixup: ensure all blocks have terminators
    // Dead blocks get CRet; fall-through blocks jump to next block
    for i = 0 to cfg.Blocks.Count - 1 do
        if cfg.Blocks.[i].Term.IsNone then
            if cfg.Blocks.[i].Insns.Count = 0 then
                // Empty unreachable block — add a return to satisfy emitter
                cfg.Blocks.[i].Insns.Add(CRaw (X64.movImm64 Reg.RAX (uint64 tagUndefined)))
                cfg.Blocks.[i].Term <- Some CRet
            elif i + 1 < cfg.Blocks.Count then
                // Fall through to next block
                cfg.Blocks.[i].Term <- Some (CJmp (i + 1))
            else
                cfg.Blocks.[i].Term <- Some CRet

    // Build CFunc and emit
    let labelMap = cfg.Labels |> Seq.map (fun kv -> kv.Key, kv.Value) |> Map.ofSeq
    let cfunc = { Blocks = cfg.Blocks.ToArray(); Entry = mainEntryBlock; LabelMap = labelMap }
    let backend = Js.Asm.Backend.X64Backend() :> IBackend
    let (code, _, labelOffsets) = Js.Asm.StructuredAsm.emitWithAddrPatches backend cfunc

    let tTotal = sw.ElapsedMilliseconds
    eprintfn "[baseline-jit] compiled in %dms: %d functions, %d blocks, %d bytes" tTotal pendingFunctions.Count cfg.Blocks.Count code.Length

    // Patch FuncTable entries
    // We need to do this after emitting because we need the final code addresses
    // The code will be written to JIT memory by the caller, who will provide codeBase

    (code, labelOffsets)

/// Compile only the main body, leaving discovered functions in pendingFunctions for lazy compilation.
let compileProgramMainOnly (builtins: BuiltinRegistry) (prog: HL.Module) : byte[] * Map<string, int> * PendingFunctionInfo list =
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let timed = System.Collections.Generic.List<string * int64>()
    let mark label =
        let ms = sw.ElapsedMilliseconds
        timed.Add(label, ms)
        if blProfileMainOnly then
            eprintfn "[baseline-main-only] %s @ %dms" label ms
    clearPendingFunctions()
    if blProfileMainOnly then
        clearCompileExprProfile()
        clearCompileHelperProfile()
    mark "clear-pending"

    let cfg : BLJitCfg = { Blocks = ResizeArray<CBlock>(); Labels = Dictionary<string, int>() }
    let _ = jitLabel cfg "<main>"
    mark "init-cfg"

    let mainInitialStackOffset = -40
    let mainCtx = createCtx cfg builtins "<main>" true mainInitialStackOffset (Dictionary()) [] None

    let mainCaptures = collectClosureCaptures prog.Main
    mark (sprintf "collect-captures count=%d" mainCaptures.Count)
    for capName in mainCaptures do
        mainCtx.NeedsBoxing.Add(capName) |> ignore

    let mainBodyStartBlock = jitNewBlock cfg
    let mainBodyEnd = compileExpr mainCtx mainBodyStartBlock prog.Main
    mark (sprintf "compile-expr blocks=%d pending=%d" cfg.Blocks.Count pendingFunctions.Count)

    if cfg.Blocks.[mainBodyEnd].Term.IsNone then
        emitMovRR mainCtx mainBodyEnd Reg.RCX Reg.RAX
        let exnSlot = mainInitialStackOffset
        emitLoadSlot mainCtx mainBodyEnd Reg.RDX exnSlot
        emitStoreCtx mainCtx mainBodyEnd exnChainOffset Reg.RDX
        emitStoreCtx mainCtx mainBodyEnd allocPtrOffset Reg.R12
        emitMovRR mainCtx mainBodyEnd Reg.RAX Reg.RCX
        emitLoadSlot mainCtx mainBodyEnd Reg.R15 -32
        emitLoadSlot mainCtx mainBodyEnd Reg.R14 -24
        emitLoadSlot mainCtx mainBodyEnd Reg.R13 -16
        emitLoadSlot mainCtx mainBodyEnd Reg.R12 -8
        emitMovRR mainCtx mainBodyEnd Reg.RSP Reg.RBP
        emitPop mainCtx mainBodyEnd Reg.RBP
        jitTerm cfg mainBodyEnd CRet

    let mainFrameSize = computeFrameSize mainCtx
    mark (sprintf "compute-frame frameSize=%d" mainFrameSize)
    let mainEntryBlock = cfg.Labels.["<main>"]
    let argReg = Reg.RDI

    emit mainCtx mainEntryBlock (X64.push Reg.RBP)
    emitMovRR mainCtx mainEntryBlock Reg.RBP Reg.RSP
    emitPush mainCtx mainEntryBlock Reg.R12
    emitPush mainCtx mainEntryBlock Reg.R13
    emitPush mainCtx mainEntryBlock Reg.R14
    emitPush mainCtx mainEntryBlock Reg.R15
    emitStackAlloc mainCtx mainEntryBlock mainFrameSize
    emit mainCtx mainEntryBlock (movRegMemDisp8 Reg.R14 argReg 48y)
    emit mainCtx mainEntryBlock (movRegMemDisp8 Reg.R12 argReg 0y)
    emitLoadCtx mainCtx mainEntryBlock Reg.RAX entryRBPOffset
    emit mainCtx mainEntryBlock (X64.cmpImm32 Reg.RAX 0)
    emit mainCtx mainEntryBlock (X64.cmove Reg.RAX Reg.RBP)
    emitStoreCtx mainCtx mainEntryBlock entryRBPOffset Reg.RAX
    let mainSlotCount = mainFrameSize / 8
    if mainSlotCount > 0 then
        emit mainCtx mainEntryBlock (X64.xorRegReg Reg.RAX Reg.RAX)
        for off in [mainInitialStackOffset .. -8 .. mainCtx.NextSlot + 8] do
            emitStoreSlot mainCtx mainEntryBlock off Reg.RAX
    emitLoadCtx mainCtx mainEntryBlock Reg.RDX exnChainOffset
    emitStoreSlot mainCtx mainEntryBlock mainInitialStackOffset Reg.RDX
    emitStoreCurrentBaselineFtIdx mainCtx mainEntryBlock -1
    jitTerm cfg mainEntryBlock (CJmp mainBodyStartBlock)

    for i = 0 to cfg.Blocks.Count - 1 do
        if cfg.Blocks.[i].Term.IsNone then
            if cfg.Blocks.[i].Insns.Count = 0 then
                cfg.Blocks.[i].Insns.Add(CRaw (X64.movImm64 Reg.RAX (uint64 tagUndefined)))
                cfg.Blocks.[i].Term <- Some CRet
            elif i + 1 < cfg.Blocks.Count then
                cfg.Blocks.[i].Term <- Some (CJmp (i + 1))
            else
                cfg.Blocks.[i].Term <- Some CRet
    mark (sprintf "seal-blocks total=%d" cfg.Blocks.Count)

    let labelMap = cfg.Labels |> Seq.map (fun kv -> kv.Key, kv.Value) |> Map.ofSeq
    let cfunc = { Blocks = cfg.Blocks.ToArray(); Entry = mainEntryBlock; LabelMap = labelMap }
    let backend = Js.Asm.Backend.X64Backend() :> IBackend
    let (code, _, labelOffsets) = Js.Asm.StructuredAsm.emitWithAddrPatches backend cfunc
    mark (sprintf "emit codeBytes=%d labels=%d" code.Length labelOffsets.Count)
    let tTotal = sw.ElapsedMilliseconds
    eprintfn "[baseline-jit-main-only] compiled in %dms: pending=%d blocks=%d bytes=%d"
        tTotal pendingFunctions.Count cfg.Blocks.Count code.Length
    if tTotal >= 500L then
        let deltas =
            timed
            |> Seq.pairwise
            |> Seq.map (fun ((prevLabel, prevMs), (label, ms)) -> sprintf "%s=%dms" label (ms - prevMs))
            |> String.concat ", "
        eprintfn "[baseline-main-only-breakdown] total=%dms %s" tTotal deltas
        if blProfileMainOnly then
            dumpCompileExprProfile()
            dumpCompileHelperProfile()
    (code, labelOffsets, getPendingFunctionsSnapshot())

let compileProgramFromJsIR (builtins: BuiltinRegistry) (program: Js.Compile.JsIR.Program) : byte[] * Map<string, int> =
    let sw = System.Diagnostics.Stopwatch.StartNew()
    clearPendingFunctions()

    let cfg : BLJitCfg = { Blocks = ResizeArray<CBlock>(); Labels = Dictionary<string, int>() }
    let _ = jitLabel cfg "<main>"

    let mainInitialStackOffset = -40
    let mainCtx = createCtx cfg builtins "<main>" true mainInitialStackOffset (Dictionary()) [] None
    let mainCtx = { mainCtx with VisibleCaptureCandidates = Some (jsIrCollectDeclaredNames program.Body) }
    let mainBodyStartBlock = jitNewBlock cfg
    let mutableLocals = jsIrCollectMutableLocals program.Body
    let mainInitEnd = initJsIrMainScriptBindings mainCtx mainBodyStartBlock
    let mainBodyEnd = compileJsIrStmtListDirect mainCtx mainInitEnd mutableLocals program.Body

    if cfg.Blocks.[mainBodyEnd].Term.IsNone then
        emitMovRR mainCtx mainBodyEnd Reg.RCX Reg.RAX
        let exnSlot = mainInitialStackOffset
        emitLoadSlot mainCtx mainBodyEnd Reg.RDX exnSlot
        emitStoreCtx mainCtx mainBodyEnd exnChainOffset Reg.RDX
        emitStoreCtx mainCtx mainBodyEnd allocPtrOffset Reg.R12
        emitMovRR mainCtx mainBodyEnd Reg.RAX Reg.RCX
        emitLoadSlot mainCtx mainBodyEnd Reg.R15 -32
        emitLoadSlot mainCtx mainBodyEnd Reg.R14 -24
        emitLoadSlot mainCtx mainBodyEnd Reg.R13 -16
        emitLoadSlot mainCtx mainBodyEnd Reg.R12 -8
        emitMovRR mainCtx mainBodyEnd Reg.RSP Reg.RBP
        emitPop mainCtx mainBodyEnd Reg.RBP
        jitTerm cfg mainBodyEnd CRet

    let mainFrameSize = computeFrameSize mainCtx
    let mainEntryBlock = cfg.Labels.["<main>"]
    let argReg = Reg.RDI

    emit mainCtx mainEntryBlock (X64.push Reg.RBP)
    emitMovRR mainCtx mainEntryBlock Reg.RBP Reg.RSP
    emitPush mainCtx mainEntryBlock Reg.R12
    emitPush mainCtx mainEntryBlock Reg.R13
    emitPush mainCtx mainEntryBlock Reg.R14
    emitPush mainCtx mainEntryBlock Reg.R15
    emitStackAlloc mainCtx mainEntryBlock mainFrameSize
    emit mainCtx mainEntryBlock (movRegMemDisp8 Reg.R14 argReg 48y)
    emit mainCtx mainEntryBlock (movRegMemDisp8 Reg.R12 argReg 0y)
    emitLoadCtx mainCtx mainEntryBlock Reg.RAX entryRBPOffset
    emit mainCtx mainEntryBlock (X64.cmpImm32 Reg.RAX 0)
    emit mainCtx mainEntryBlock (X64.cmove Reg.RAX Reg.RBP)
    emitStoreCtx mainCtx mainEntryBlock entryRBPOffset Reg.RAX
    let mainSlotCount = mainFrameSize / 8
    if mainSlotCount > 0 then
        emit mainCtx mainEntryBlock (X64.xorRegReg Reg.RAX Reg.RAX)
        for off in [mainInitialStackOffset .. -8 .. mainCtx.NextSlot + 8] do
            emitStoreSlot mainCtx mainEntryBlock off Reg.RAX
    emitLoadCtx mainCtx mainEntryBlock Reg.RDX exnChainOffset
    emitStoreSlot mainCtx mainEntryBlock mainInitialStackOffset Reg.RDX
    jitTerm cfg mainEntryBlock (CJmp mainBodyStartBlock)

    let mutable compiled = 0
    while compiled < pendingFunctions.Count do
        let (name, ftIdx, parms, rest, body, captures) = pendingFunctions.[compiled]
        compileFunction cfg builtins name ftIdx parms rest body captures
        compiled <- compiled + 1

    for i = 0 to cfg.Blocks.Count - 1 do
        if cfg.Blocks.[i].Term.IsNone then
            if cfg.Blocks.[i].Insns.Count = 0 then
                cfg.Blocks.[i].Insns.Add(CRaw (X64.movImm64 Reg.RAX (uint64 tagUndefined)))
                cfg.Blocks.[i].Term <- Some CRet
            elif i + 1 < cfg.Blocks.Count then
                cfg.Blocks.[i].Term <- Some (CJmp (i + 1))
            else
                cfg.Blocks.[i].Term <- Some CRet

    let labelMap = cfg.Labels |> Seq.map (fun kv -> kv.Key, kv.Value) |> Map.ofSeq
    let cfunc = { Blocks = cfg.Blocks.ToArray(); Entry = mainEntryBlock; LabelMap = labelMap }
    let backend = Js.Asm.Backend.X64Backend() :> IBackend
    let (code, _, labelOffsets) = Js.Asm.StructuredAsm.emitWithAddrPatches backend cfunc

    let tTotal = sw.ElapsedMilliseconds
    eprintfn "[baseline-jit-jsir] compiled in %dms: %d functions, %d blocks, %d bytes"
        tTotal pendingFunctions.Count cfg.Blocks.Count code.Length
    (code, labelOffsets)

/// Transitional main-only JsIR entrypoint for baseline startup paths.
let compileProgramMainOnlyFromJsIR (builtins: BuiltinRegistry) (program: Js.Compile.JsIR.Program) : byte[] * Map<string, int> * PendingFunctionInfo list =
    try
        let sw = System.Diagnostics.Stopwatch.StartNew()
        let mark stage =
            eprintfn "[baseline-jit-main-only-jsir] %s=%dms pending=%d blocks=%d"
                stage sw.ElapsedMilliseconds pendingFunctions.Count 0
        clearPendingFunctions()
        mark "clear-pending"
        let cfg : BLJitCfg = { Blocks = ResizeArray<CBlock>(); Labels = Dictionary<string, int>() }
        let _ = jitLabel cfg "<main>"
        let mainInitialStackOffset = -40
        let mainCtx = createCtx cfg builtins "<main>" true mainInitialStackOffset (Dictionary()) [] None
        let mainCtx = { mainCtx with VisibleCaptureCandidates = Some (jsIrCollectDeclaredNames program.Body) }
        let mainBodyStartBlock = jitNewBlock cfg
        let mutableLocals = jsIrCollectMutableLocals program.Body
        let mainInitEnd = initJsIrMainScriptBindings mainCtx mainBodyStartBlock
        let mainBodyEnd = compileJsIrStmtListDirect mainCtx mainInitEnd mutableLocals program.Body
        eprintfn "[baseline-jit-main-only-jsir] compile-main=%dms pending=%d blocks=%d"
            sw.ElapsedMilliseconds pendingFunctions.Count cfg.Blocks.Count
        if cfg.Blocks.[mainBodyEnd].Term.IsNone then
            emitMovRR mainCtx mainBodyEnd Reg.RCX Reg.RAX
            let exnSlot = mainInitialStackOffset
            emitLoadSlot mainCtx mainBodyEnd Reg.RDX exnSlot
            emitStoreCtx mainCtx mainBodyEnd exnChainOffset Reg.RDX
            emitStoreCtx mainCtx mainBodyEnd allocPtrOffset Reg.R12
            emitMovRR mainCtx mainBodyEnd Reg.RAX Reg.RCX
            emitLoadSlot mainCtx mainBodyEnd Reg.R15 -32
            emitLoadSlot mainCtx mainBodyEnd Reg.R14 -24
            emitLoadSlot mainCtx mainBodyEnd Reg.R13 -16
            emitLoadSlot mainCtx mainBodyEnd Reg.R12 -8
            emitMovRR mainCtx mainBodyEnd Reg.RSP Reg.RBP
            emitPop mainCtx mainBodyEnd Reg.RBP
            jitTerm cfg mainBodyEnd CRet

        let mainFrameSize = computeFrameSize mainCtx
        let mainEntryBlock = cfg.Labels.["<main>"]
        let argReg = Reg.RDI
        emit mainCtx mainEntryBlock (X64.push Reg.RBP)
        emitMovRR mainCtx mainEntryBlock Reg.RBP Reg.RSP
        emitPush mainCtx mainEntryBlock Reg.R12
        emitPush mainCtx mainEntryBlock Reg.R13
        emitPush mainCtx mainEntryBlock Reg.R14
        emitPush mainCtx mainEntryBlock Reg.R15
        emitStackAlloc mainCtx mainEntryBlock mainFrameSize
        emit mainCtx mainEntryBlock (movRegMemDisp8 Reg.R14 argReg 48y)
        emit mainCtx mainEntryBlock (movRegMemDisp8 Reg.R12 argReg 0y)
        emitLoadCtx mainCtx mainEntryBlock Reg.RAX entryRBPOffset
        emit mainCtx mainEntryBlock (X64.cmpImm32 Reg.RAX 0)
        emit mainCtx mainEntryBlock (X64.cmove Reg.RAX Reg.RBP)
        emitStoreCtx mainCtx mainEntryBlock entryRBPOffset Reg.RAX
        let mainSlotCount = mainFrameSize / 8
        if mainSlotCount > 0 then
            emit mainCtx mainEntryBlock (X64.xorRegReg Reg.RAX Reg.RAX)
            for off in [mainInitialStackOffset .. -8 .. mainCtx.NextSlot + 8] do
                emitStoreSlot mainCtx mainEntryBlock off Reg.RAX
        emitLoadCtx mainCtx mainEntryBlock Reg.RDX exnChainOffset
        emitStoreSlot mainCtx mainEntryBlock mainInitialStackOffset Reg.RDX
        jitTerm cfg mainEntryBlock (CJmp mainBodyStartBlock)

        for i = 0 to cfg.Blocks.Count - 1 do
            if cfg.Blocks.[i].Term.IsNone then
                if cfg.Blocks.[i].Insns.Count = 0 then
                    cfg.Blocks.[i].Insns.Add(CRaw (X64.movImm64 Reg.RAX (uint64 tagUndefined)))
                    cfg.Blocks.[i].Term <- Some CRet
                elif i + 1 < cfg.Blocks.Count then
                    cfg.Blocks.[i].Term <- Some (CJmp (i + 1))
                else
                    cfg.Blocks.[i].Term <- Some CRet
        eprintfn "[baseline-jit-main-only-jsir] finalize-blocks=%dms pending=%d blocks=%d"
            sw.ElapsedMilliseconds pendingFunctions.Count cfg.Blocks.Count

        let labelMap = cfg.Labels |> Seq.map (fun kv -> kv.Key, kv.Value) |> Map.ofSeq
        let cfunc = { Blocks = cfg.Blocks.ToArray(); Entry = mainEntryBlock; LabelMap = labelMap }
        let backend = Js.Asm.Backend.X64Backend() :> IBackend
        let (code, _, labelOffsets) = Js.Asm.StructuredAsm.emitWithAddrPatches backend cfunc
        eprintfn "[baseline-jit-main-only-jsir] emit=%dms pending=%d blocks=%d bytes=%d"
            sw.ElapsedMilliseconds pendingFunctions.Count cfg.Blocks.Count code.Length
        (code, labelOffsets, getPendingFunctionsSnapshot())
    with
    | :? UnsupportedJsIrBaseline ->
        program
        |> Js.Compile.JsIRToHL.compileProgram
        |> compileProgramMainOnly builtins

/// Compile one or more previously discovered baseline functions with exact preassigned ftIdxs.
let compilePendingFunctionsOnly (builtins: BuiltinRegistry) (funcs: PendingFunctionInfo list) : byte[] * Map<string, int> * PendingFunctionInfo list =
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let timed = System.Collections.Generic.List<string * int64>()
    let mark label =
        timed.Add(label, sw.ElapsedMilliseconds)
    clearPendingFunctions()
    mark "clear-pending"
    for f in funcs do
        pendingFunctions.Add(f)
        let (name, ftIdx, parms, rest, body, captures) = f
        match body with
        | PendingHL hlBody ->
            storeBodyForTierUp ftIdx name parms rest hlBody captures
        | PendingJsIR(stmts, mutableLocalsOpt) ->
            storeJsIrBodyForTierUp ftIdx name parms rest stmts mutableLocalsOpt captures
    mark (sprintf "seed-pending roots=%d" pendingFunctions.Count)
    let rootCount = pendingFunctions.Count

    let cfg : BLJitCfg = { Blocks = ResizeArray<CBlock>(); Labels = Dictionary<string, int>() }
    let mainEntry = jitLabel cfg "<main>"
    let undefBlock = jitNewBlock cfg
    let mainCtx = createCtx cfg builtins "<main>" true -40 (Dictionary()) [] None
    emit mainCtx mainEntry (X64.push Reg.RBP)
    emitMovRR mainCtx mainEntry Reg.RBP Reg.RSP
    emit mainCtx mainEntry (X64.movImm64 Reg.RAX (uint64 tagUndefined))
    emit mainCtx mainEntry (X64.movRegReg Reg.RSP Reg.RBP)
    emitPop mainCtx mainEntry Reg.RBP
    jitTerm cfg mainEntry CRet
    jitTerm cfg undefBlock CRet
    mark "init-cfg"

    let mutable compiled = 0
    while compiled < rootCount do
        let (name, ftIdx, parms, rest, body, captures) = pendingFunctions.[compiled]
        let before = sw.ElapsedMilliseconds
        compileFunction cfg builtins name ftIdx parms rest body captures
        let after = sw.ElapsedMilliseconds
        eprintfn "[baseline-jit-deferred-func] root=%s ft=%d ms=%d blocks=%d pending=%d"
            name ftIdx (after - before) cfg.Blocks.Count pendingFunctions.Count
        compiled <- compiled + 1
    mark (sprintf "compile-roots roots=%d blocks=%d pending=%d" rootCount cfg.Blocks.Count pendingFunctions.Count)

    for i = 0 to cfg.Blocks.Count - 1 do
        if cfg.Blocks.[i].Term.IsNone then
            if cfg.Blocks.[i].Insns.Count = 0 then
                cfg.Blocks.[i].Insns.Add(CRaw (X64.movImm64 Reg.RAX (uint64 tagUndefined)))
                cfg.Blocks.[i].Term <- Some CRet
            elif i + 1 < cfg.Blocks.Count then
                cfg.Blocks.[i].Term <- Some (CJmp (i + 1))
            else
                cfg.Blocks.[i].Term <- Some CRet
    mark (sprintf "seal-blocks total=%d" cfg.Blocks.Count)

    let labelMap = cfg.Labels |> Seq.map (fun kv -> kv.Key, kv.Value) |> Map.ofSeq
    let cfunc = { Blocks = cfg.Blocks.ToArray(); Entry = mainEntry; LabelMap = labelMap }
    let backend = Js.Asm.Backend.X64Backend() :> IBackend
    let (code, _, labelOffsets) = Js.Asm.StructuredAsm.emitWithAddrPatches backend cfunc
    mark (sprintf "emit bytes=%d labels=%d" code.Length labelOffsets.Count)
    let tTotal = sw.ElapsedMilliseconds
    let discovered =
        pendingFunctions
        |> Seq.skip rootCount
        |> Seq.toList
    eprintfn "[baseline-jit-deferred] compiled in %dms: roots=%d total=%d blocks=%d bytes=%d"
        tTotal funcs.Length pendingFunctions.Count cfg.Blocks.Count code.Length
    if tTotal >= 500L then
        let deltas =
            timed
            |> Seq.pairwise
            |> Seq.map (fun ((_, prevMs), (label, ms)) -> sprintf "%s=%dms" label (ms - prevMs))
            |> String.concat ", "
        eprintfn "[baseline-jit-deferred-breakdown] total=%dms %s" tTotal deltas
    (code, labelOffsets, discovered)

/// After code is written to JIT memory, patch FuncTable entries
let patchFuncTable (codeBase: int64) (labelOffsets: Map<string, int>) =
    for (name, ftIdx, _, _, _, _) in pendingFunctions do
        let uniqueLabel = sprintf "%s@ft%d" name ftIdx
        match Map.tryFind uniqueLabel labelOffsets with
        | Some offset ->
            Js.Runtime.FuncTable.patch ftIdx (codeBase + int64 offset)
        | None ->
            eprintfn "[baseline-jit] WARNING: function '%s' (label '%s') not found in label offsets" name uniqueLabel
