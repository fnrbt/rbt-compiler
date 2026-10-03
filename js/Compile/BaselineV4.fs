module Js.Compile.BaselineV4

open System
open System.Collections.Generic
open System.Diagnostics
open System.Runtime.InteropServices
open Js.Asm.Encoding
open Js.Asm.Jit
open Js.Asm.X64Codec
open Js.Compile.JsIR

type private EmitNodeStat = {
    mutable Count: int
    mutable InclusiveBytes: int64
    mutable SelfBytes: int64
    mutable MinInclusiveBytes: int
    mutable MaxInclusiveBytes: int
    mutable MinSelfBytes: int
    mutable MaxSelfBytes: int
    mutable MaxInclusiveSite: string
    mutable MaxSelfSite: string
}

type private EmitNodeStats = {
    ByKind: Dictionary<string, EmitNodeStat>
}

type private EmitNodeFrame = {
    Kind: string
    FunctionName: string
    Start: int
    mutable ChildBytes: int
}

type CompileProfile = {
    AnalyzeUs: int64
    StackSlotsUs: int64
    InitUs: int64
    HoistUs: int64
    BodyUs: int64
    FinishUs: int64
    NestedFunctionCount: int
    NestedFunctionBytes: int
    NestedFunctionWriteUs: int64
    NodeProfileLines: string list
}

type CompileResult = {
    Code: byte[]
    AddrPatches: Js.Asm.StructuredAsm.AddrPatch list
    WordCount: int
    UnsupportedCount: int
    Profile: CompileProfile
}

type private CompileProfileAccumulator = {
    mutable NestedFunctionCount: int
    mutable NestedFunctionBytes: int
    mutable NestedFunctionWriteTicks: int64
    EmitStats: EmitNodeStats option
}

let private emptyCompileProfile = {
    AnalyzeUs = 0L
    StackSlotsUs = 0L
    InitUs = 0L
    HoistUs = 0L
    BodyUs = 0L
    FinishUs = 0L
    NestedFunctionCount = 0
    NestedFunctionBytes = 0
    NestedFunctionWriteUs = 0L
    NodeProfileLines = []
}

let private ticksToUs ticks =
    ticks * 1000000L / Stopwatch.Frequency

let private measureTicks enabled (work: unit -> 'T) =
    if enabled then
        let start = Stopwatch.GetTimestamp()
        let result = work()
        result, Stopwatch.GetTimestamp() - start
    else
        work(), 0L

let private measureUnitTicks enabled (work: unit -> unit) =
    if enabled then
        let start = Stopwatch.GetTimestamp()
        work()
        Stopwatch.GetTimestamp() - start
    else
        work()
        0L

type private JumpTarget = {
    Patches: ResizeArray<int>
    HandlerDepth: int
}

type private LoopControl = {
    BreakTarget: JumpTarget
    ContinueTarget: JumpTarget
}

type private LabelTarget = {
    BreakTarget: JumpTarget
    ContinueTarget: JumpTarget option
}

/// One `try ... finally` whose protected region (the try body and, if present, the
/// catch body) is being emitted. Every way of leaving that region records a
/// completion in two rooted frame temps and jumps to the single emitted copy of
/// the finally body; the dispatch after the body continues the completion.
type private FinallyScope = {
    /// ActiveExceptionHandlers outside the try. The finally body runs at this depth,
    /// and every jump target with HandlerDepth <= this lies outside the try.
    HandlerDepth: int
    /// Completion kind (tagged smi): 0 normal, 1 throw, 2 return, 3+i jump to JumpExits.[i].
    KindTemp: string
    /// Completion value: the return value or the exception.
    ValueTemp: string
    /// Jumps into the finally body, patched when it is emitted.
    EntryPatches: ResizeArray<int>
    mutable HasReturn: bool
    /// break/continue targets outside the try that the protected region jumps to.
    JumpExits: ResizeArray<JumpTarget>
}

/// A handler record that is live in the frame while some region is emitted. A resume
/// stub re-pushes one record per live entry, so it needs the two code positions the
/// record points at. Both are known by the time the stubs are emitted.
type private HandlerRecordInfo = {
    mutable RestoreStubPos: int
    mutable TargetPos: int
}

/// One suspension site of a suspendable function (docs/SUSPENSION-DESIGN.md).
type private SuspendSite = {
    /// Handler records live at the site, outermost first.
    Handlers: HandlerRecordInfo list
    /// Where execution continues once the frame is restored.
    mutable ResumePos: int
}

/// Per-function state of the suspend/resume mechanism; present exactly for
/// suspendable functions.
type private SuspendState = {
    /// FuncTable index of the resume entry of this code blob.
    ResumeFuncIdx: int
    /// Site 0 is the start site; every yield adds one.
    Sites: ResizeArray<SuspendSite>
    /// Handler records live at the current emit position, innermost first.
    mutable HandlerStack: HandlerRecordInfo list
    /// An async function on activations (stage S4): the start site hands the
    /// activation to the async driver (`asyncStart`), which settles a promise,
    /// instead of the generator driver. Completion is the same for both: the driver
    /// calls the resume entry protected.
    IsAsync: bool
}

type private ThreadedEmitter = {
    Jit: JitCompiler
    Buffer: CodeBuffer
    Patches: ResizeArray<Js.Asm.StructuredAsm.AddrPatch>
    Locals: System.Collections.Generic.Dictionary<string, int32>
    Layout: FunctionLayout
    FunctionName: string
    FunctionIndex: int option
    Parameters: string list
    /// Canonical frame slot order, in JsIR declaration order (never name-sorted).
    SnapshotLocals: string list
    SnapshotCaptures: string list
    RestFrameReadNames: Set<string>
    IsAsyncFunction: bool
    /// Some for a suspendable function (a generator): its frame can be saved into an
    /// activation and restored through the resume entry.
    Suspend: SuspendState option
    OnFunctionCompiled: (int -> FuncDef -> bool -> unit) option
    ShapeRegistry: Js.Object.Shape.ShapeRegistry option
    SyncShapeTable: (Js.Object.Shape.ShapeRegistry -> unit) option
    DeferFunctionBodies: bool
    LazyStubBatch: ResizeArray<string * int> option
    mutable StackBytes: int
    StackSizePatches: ResizeArray<int>
    LocalRootTablePatches: ResizeArray<int>
    LocalRootCountPatches: ResizeArray<int>
    /// Number of rooted slots the prologue gives a defined value: the frame's own
    /// (negative) displacements. Caller-pushed slots in the table - `this` - arrive
    /// initialised and must not be overwritten.
    LocalRootInitCountPatches: ResizeArray<int>
    LocalRootDisps: ResizeArray<int32>
    /// Rest elements read by constant index without materialising the rest array:
    /// index -> the rooted frame slot the prologue copies the argument into.
    RestFrameReads: System.Collections.Generic.SortedDictionary<int, int32>
    /// Jump from the prologue to the rest-copy stub, patched when the stub is emitted.
    mutable RestFrameCopyJump: int option
    ValueStackSlots: int
    ReturnPatches: ResizeArray<int>
    Labels: System.Collections.Generic.Dictionary<string, LabelTarget>
    mutable WordCount: int
    mutable UnsupportedCount: int
    mutable NextLocalDisp: int32
    mutable ActiveExceptionHandlers: int
    mutable NextChildIndex: int
    mutable NextTraceSite: int
    mutable NextCallSite: int
    mutable CurrentTraceStmtSite: int option
    TraceExec: bool
    TraceSiteMarkers: bool
    Profile: CompileProfileAccumulator option
    EmitStats: EmitNodeStats option
    mutable EmitStack: EmitNodeFrame list
    mutable PendingLabel: string option
    mutable LoopStack: LoopControl list
    mutable BreakStack: JumpTarget list
    /// Enclosing try..finally scopes whose protected region we are inside, innermost first.
    mutable FinallyStack: FinallyScope list
    mutable StackCacheDepth: int
    mutable StackCacheSuppression: int
}

and private BindingRef =
    | StackLocal
    | LocalEnv of slot: int
    | ParentEnv of depth: int * slot: int
    | Global

and private FunctionLayout = {
    Id: int
    Locals: HashSet<string>
    CapturedLocals: HashSet<string>
    EnvSlots: System.Collections.Generic.Dictionary<string, int>
    Bindings: System.Collections.Generic.Dictionary<string, BindingRef>
    Children: FunctionLayout array
    ChildByFunction: System.Collections.Generic.Dictionary<FuncDef, FunctionLayout>
    NeedsEnv: bool
}

type CompileOptions = {
    OnFunctionCompiled: (int -> FuncDef -> bool -> unit) option
    ShapeRegistry: Js.Object.Shape.ShapeRegistry option
    SyncShapeTable: (Js.Object.Shape.ShapeRegistry -> unit) option
    DeferFunctionBodies: bool
}

let defaultCompileOptions = {
    OnFunctionCompiled = None
    ShapeRegistry = None
    SyncShapeTable = None
    DeferFunctionBodies = false
}

type private PendingLazyFunction = {
    LazyJit: JitCompiler
    Fn: FuncDef
    LazyLayout: FunctionLayout
    LazyOnFunctionCompiled: (int -> FuncDef -> bool -> unit) option
    LazyShapeRegistry: Js.Object.Shape.ShapeRegistry option
    LazySyncShapeTable: (Js.Object.Shape.ShapeRegistry -> unit) option
    LazyDeferFunctionBodies: bool
}

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private BaselineV4LazyCompileDelegate = delegate of int32 * nativeint -> unit

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private BaselineV4GcTrampolineFunc = delegate of int64 * int64 -> int64

let private pendingLazyFunctions = Dictionary<int, PendingLazyFunction>()
/// JS_PERFMAP: optional sink to register a B4-compiled function's
/// (codeBase, size, labelOffsets) for the perf symbol map.  Set by the host
/// after compile-layer init to avoid a module-order dependency on
/// Js.Compile.Compile.  None = perfmap disabled (no overhead on the hot path).
let mutable recordCodeBlockForPerfMap : (int64 -> int -> Map<string, int> -> unit) option = None
let mutable private baselineV4LazyCompileDelegate: BaselineV4LazyCompileDelegate = null
let mutable private baselineV4LazyCompileHandle: System.Runtime.InteropServices.GCHandle option = None
let mutable private installLazyStubsImpl: JitCompiler -> ResizeArray<string * int> -> unit = fun _ _ -> ()

let private recordPerfMapBlock addr codeSize labelOffsets =
    match recordCodeBlockForPerfMap with
    | Some sink -> sink addr codeSize labelOffsets
    | None -> ()

let private addrPatchesOfBuffer (buf: CodeBuffer) : Js.Asm.StructuredAsm.AddrPatch list =
    let relPatches =
        buf.AddressPatches
        |> List.map (fun (offset, target) ->
            ({ Offset = offset
               Target = target
               Kind = Js.Asm.StructuredAsm.Rel32Operand } : Js.Asm.StructuredAsm.AddrPatch))
    let movPatches =
        buf.MovAddressPatches
        |> List.map (fun (offset, target, reg) ->
            ({ Offset = offset
               Target = target
               Kind = Js.Asm.StructuredAsm.MovRegSlot reg } : Js.Asm.StructuredAsm.AddrPatch))
    relPatches @ movPatches

let private writePerfMappedBuffer (jit: JitCompiler) label (buf: CodeBuffer) =
    let code = buf.ToArray()
    let patches = addrPatchesOfBuffer buf
    let addr =
        match patches with
        | [] -> int64 (jit.WriteCode code)
        | _ -> int64 (jit.WriteCodeWithPatches(code, patches))
    recordPerfMapBlock addr code.Length (Map.ofList [ label, 0 ])
    addr

let private builtinAddrCache = System.Collections.Generic.Dictionary<string, int64>(StringComparer.Ordinal)
let private binaryWordAddrCache = System.Collections.Generic.Dictionary<string * bool * bool, int64>()
let private unaryWordAddrCache = System.Collections.Generic.Dictionary<string, int64>(StringComparer.Ordinal)
let private nullaryWordAddrCache = System.Collections.Generic.Dictionary<string, int64>(StringComparer.Ordinal)
let private binaryCachedWordAddrCache = System.Collections.Generic.Dictionary<string * bool * bool * int, int64>()
let private unaryCachedWordAddrCache = System.Collections.Generic.Dictionary<string * int, int64>()
let private typeofCompareWordAddrCache = System.Collections.Generic.Dictionary<int * bool * int, int64>()
let private stackCacheWordAddrCache = System.Collections.Generic.Dictionary<string * int, int64>()
let private rootDispTableCache = Dictionary<int64, ResizeArray<int32 list * nativeint>>()

let [<Literal>] private typeofUndefinedCode = 0
let [<Literal>] private typeofObjectCode = 1
let [<Literal>] private typeofBooleanCode = 2
let [<Literal>] private typeofNumberCode = 3
let [<Literal>] private typeofStringCode = 4
let [<Literal>] private typeofFunctionCode = 5
let [<Literal>] private typeofSymbolCode = 6

let private tryTypeofLiteralCode = function
    | "undefined" -> Some typeofUndefinedCode
    | "object" -> Some typeofObjectCode
    | "boolean" -> Some typeofBooleanCode
    | "number" -> Some typeofNumberCode
    | "string" -> Some typeofStringCode
    | "function" -> Some typeofFunctionCode
    | "symbol" -> Some typeofSymbolCode
    | _ -> None

let private baselineV4ActivationStubsEnabled () =
    System.Environment.GetEnvironmentVariable("JS_LAZY_THRESHOLD") = "0"

let private baselineV4ProfileEnabled () =
    System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_PROFILE") = "1"

let private baselineV4StackCacheEnabled () =
    System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_STACK_CACHE") = "1"

/// Per-name monomorphic IC for global var read/write. Global reads share a slot
/// by property name because every emitted site reads from the same globalThis
/// object. Misses populate through the same IC slow path as ordinary named
/// reads, so stable own data globals hit by shape/offset while accessors keep
/// canonical getter semantics.
let private globalICEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_GLOBAL_IC") with
    | "0" -> false
    | "false"
    | "False"
    | "FALSE" -> false
    | _ -> true

/// Ordinary named-property monomorphic IC. Keep an opt-out while validating
/// less common object/prototype mutation paths, but use the IC by default for
/// page code; slow-path misses still preserve canonical lookup semantics.
let private baselineV4MonoICEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_MONOIC") with
    | "0" -> false
    | "false"
    | "False"
    | "FALSE" -> false
    | _ -> true

// NOTE (B6): inlining the entry0 own-data fast path of the named-read IC at the
// access site was implemented and measured (2026-06-08) — no movement on a warm
// YouTube load (totalApply 20.1s vs 19.8s control, within noise).  The receiver is
// already spilled to the value stack by withStackCacheSuppressed and the result must
// be written back there, so inlining saves only the call/ret and keeps the same
// memory traffic; the own-data monomorphic hit is already the cheap path.  The dead
// flag and its emitter were deleted.  Do not repeat read-side IC inlining.

let private baselineV4ProfileNodeStatsEnabled () =
    System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_PROFILE_NODES") = "1"

let private baselineV4ProfileNodeLimit () =
    match Int32.TryParse(System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_PROFILE_NODE_LIMIT")) with
    | true, n when n > 0 -> n
    | _ -> 40

let private baselineV4ProfileNodeInclusiveEnabled () =
    System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_PROFILE_NODE_INCLUSIVE") = "1"

let private baselineV4CallSiteDiagEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_TRACE_CALL_SITE") with
    | "1"
    | "true"
    | "True"
    | "TRUE" -> true
    | _ -> false

let private baselineV4TraceCallSiteMapEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_TRACE_CALL_SITE_MAP") with
    | "1"
    | "true"
    | "True"
    | "TRUE" -> true
    | _ -> false

let private baselineV4CallSiteMetadataEnabled () =
    baselineV4CallSiteDiagEnabled () || baselineV4TraceCallSiteMapEnabled ()

let private baselineV4ProfileNodeSort () =
    match System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_PROFILE_NODE_SORT") with
    | null
    | "" -> "max"
    | value -> value

let private makeEmitNodeStats () =
    { ByKind = Dictionary<string, EmitNodeStat>(StringComparer.Ordinal) }

let private makeEmitNodeStat () =
    {
        Count = 0
        InclusiveBytes = 0L
        SelfBytes = 0L
        MinInclusiveBytes = Int32.MaxValue
        MaxInclusiveBytes = 0
        MinSelfBytes = Int32.MaxValue
        MaxSelfBytes = 0
        MaxInclusiveSite = ""
        MaxSelfSite = ""
    }

let private sanitizeProfileToken (value: string) =
    value.Replace(" ", "_").Replace("\t", "_").Replace("\r", "_").Replace("\n", "_")

let private sanitizePerfMapLabelToken (value: string) =
    if String.IsNullOrEmpty value then
        "anon"
    else
        let maxLen = 120
        let sb = System.Text.StringBuilder(Math.Min(value.Length, maxLen))
        let mutable i = 0
        while i < value.Length && sb.Length < maxLen do
            let ch = value.[i]
            let ok =
                Char.IsLetterOrDigit(ch)
                || ch = '_'
                || ch = '.'
                || ch = '$'
                || ch = ':'
                || ch = '<'
                || ch = '>'
                || ch = '-'
            sb.Append(if ok then ch else '_') |> ignore
            i <- i + 1
        if sb.Length = 0 then "anon" else sb.ToString()

let private perfMapFunctionLabel funcIdx functionName =
    sprintf "b4_ft%d_%s" funcIdx (sanitizePerfMapLabelToken functionName)

let private recordEmitNodeStats (stats: EmitNodeStats) kind functionName start inclusiveBytes selfBytes =
    let stat =
        match stats.ByKind.TryGetValue kind with
        | true, existing -> existing
        | _ ->
            let created = makeEmitNodeStat()
            stats.ByKind.[kind] <- created
            created
    let site = sprintf "%s+%d" (sanitizeProfileToken functionName) start
    stat.Count <- stat.Count + 1
    stat.InclusiveBytes <- stat.InclusiveBytes + int64 inclusiveBytes
    stat.SelfBytes <- stat.SelfBytes + int64 selfBytes
    if inclusiveBytes < stat.MinInclusiveBytes then stat.MinInclusiveBytes <- inclusiveBytes
    if inclusiveBytes > stat.MaxInclusiveBytes then
        stat.MaxInclusiveBytes <- inclusiveBytes
        stat.MaxInclusiveSite <- site
    if selfBytes < stat.MinSelfBytes then stat.MinSelfBytes <- selfBytes
    if selfBytes > stat.MaxSelfBytes then
        stat.MaxSelfBytes <- selfBytes
        stat.MaxSelfSite <- site

let private beginEmitNode (emitter: ThreadedEmitter) kind =
    match emitter.EmitStats with
    | None -> ()
    | Some _ ->
        emitter.EmitStack <-
            {
                Kind = kind
                FunctionName = emitter.FunctionName
                Start = emitter.Buffer.Position
                ChildBytes = 0
            } :: emitter.EmitStack

let private endEmitNode (emitter: ThreadedEmitter) =
    match emitter.EmitStats, emitter.EmitStack with
    | Some stats, frame :: rest ->
        let inclusiveBytes = max 0 (emitter.Buffer.Position - frame.Start)
        let selfBytes = max 0 (inclusiveBytes - frame.ChildBytes)
        emitter.EmitStack <- rest
        match rest with
        | parent :: _ -> parent.ChildBytes <- parent.ChildBytes + inclusiveBytes
        | [] -> ()
        recordEmitNodeStats stats frame.Kind frame.FunctionName frame.Start inclusiveBytes selfBytes
    | _ -> ()

let private withEmitNode (emitter: ThreadedEmitter) kind (work: unit -> unit) =
    match emitter.EmitStats with
    | None -> work()
    | Some _ ->
        beginEmitNode emitter kind
        try
            work()
        finally
            endEmitNode emitter

let private propertyKeyKind key =
    match key with
    | Named _ -> "named"
    | Computed(ELiteral(LString _)) -> "computedLiteralString"
    | Computed _ -> "computed"
    | Private _ -> "private"

let private callKindName kind =
    match kind with
    | Plain -> "plain"
    | Method -> "method"
    | Construct -> "construct"

let private callKindCounterIndex kind =
    match kind with
    | Plain -> 0
    | Method -> 1
    | Construct -> 2

let private callCounterArgCap = 15
let private callCounterArgSlots = callCounterArgCap + 1
let private callCounterKindSlots = 3
let private callCounterSlotCount = callCounterKindSlots * callCounterArgSlots
let private callCounterBuf =
    Js.Asm.Memory.StableAlloc.allocFixed
        0x500106000000L
        (callCounterSlotCount * 8)
let private dynamicCallCounterCapacity = 1 <<< 20
let private dynamicCallCounterBuf =
    Js.Asm.Memory.StableAlloc.allocFixed
        0x500107000000L
        (dynamicCallCounterCapacity * 8)
let private dynamicCallCounterLock = obj()
let private dynamicCallCounterMeta = Dictionary<int, string>()
let mutable private dynamicCallCounterUsed = 0

let private callCounterSlot kindIndex argc =
    let argc = if argc > callCounterArgCap then callCounterArgCap else max 0 argc
    kindIndex * callCounterArgSlots + argc

let private callCounterAddr kind argc =
    int64 (callCounterBuf + nativeint (callCounterSlot kind argc * 8))

let private dynamicCallCounterAddr slot =
    int64 (dynamicCallCounterBuf + nativeint (slot * 8))

let resetCallCounters () =
    for i in 0 .. callCounterSlotCount - 1 do
        Marshal.WriteInt64(callCounterBuf + nativeint (i * 8), 0L)

let resetDynamicCallCounters () =
    lock dynamicCallCounterLock (fun () ->
        for i in 0 .. dynamicCallCounterUsed - 1 do
            Marshal.WriteInt64(dynamicCallCounterBuf + nativeint (i * 8), 0L))

let private allocateDynamicCallCounter detail =
    lock dynamicCallCounterLock (fun () ->
        if dynamicCallCounterUsed >= dynamicCallCounterCapacity then
            None
        else
            let slot = dynamicCallCounterUsed
            dynamicCallCounterUsed <- dynamicCallCounterUsed + 1
            dynamicCallCounterMeta.[slot] <- detail
            Marshal.WriteInt64(dynamicCallCounterBuf + nativeint (slot * 8), 0L)
            Some slot)

let private callCounterKindName index =
    match index with
    | 0 -> "plain"
    | 1 -> "method"
    | 2 -> "construct"
    | _ -> "?"

let formatCallCountersTop limit =
    let entries =
        [|
            for kindIndex in 0 .. callCounterKindSlots - 1 do
                for argc in 0 .. callCounterArgSlots - 1 do
                    let count = Marshal.ReadInt64(callCounterBuf + nativeint ((kindIndex * callCounterArgSlots + argc) * 8))
                    if count <> 0L then
                        let argcText = if argc = callCounterArgCap then sprintf ">=%d" callCounterArgCap else string argc
                        yield count, sprintf "%s/%s" (callCounterKindName kindIndex) argcText
        |]
    if entries.Length = 0 then
        "<none>"
    else
        entries
        |> Array.sortByDescending fst
        |> Array.truncate (max 0 limit)
        |> Array.map (fun (count, label) -> sprintf "%s=%d" label count)
        |> String.concat " "

let private dynamicCallCounterReportLimit fallback =
    match Int32.TryParse(System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_TRACE_CALL_COUNTS_TOP")) with
    | true, value when value >= 0 -> value
    | _ -> fallback

let private dynamicCallCounterReportFilters () =
    match System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_TRACE_CALL_COUNTS_FILTER") with
    | null
    | "" -> [||]
    | raw ->
        raw.Split(
            [| ','; '\n'; '\r' |],
            StringSplitOptions.RemoveEmptyEntries ||| StringSplitOptions.TrimEntries)

let private dynamicCallCounterDetailMatches (filters: string[]) (detail: string) =
    filters.Length = 0
    || filters |> Array.exists (fun filter -> detail.Contains(filter, StringComparison.Ordinal))

let formatDynamicCallCountersTop limit =
    let limit = dynamicCallCounterReportLimit limit
    let filters = dynamicCallCounterReportFilters()
    let entries =
        lock dynamicCallCounterLock (fun () ->
            [|
                for slot in 0 .. dynamicCallCounterUsed - 1 do
                    let count = Marshal.ReadInt64(dynamicCallCounterBuf + nativeint (slot * 8))
                    if count <> 0L then
                        let mutable detail = ""
                        if not (dynamicCallCounterMeta.TryGetValue(slot, &detail)) then
                            detail <- sprintf "slot=%d" slot
                        if dynamicCallCounterDetailMatches filters detail then
                            yield count, detail
            |])
    if entries.Length = 0 then
        "<none>"
    else
        entries
        |> Array.sortByDescending fst
        |> Array.truncate (max 0 limit)
        |> Array.map (fun (count, detail) -> sprintf "%d:%s" count detail)
        |> String.concat " | "

let callCounterTracingEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_TRACE_CALL_COUNTS") with
    | "1"
    | "true"
    | "True"
    | "TRUE" -> true
    | _ -> false

let private loopKindName kind =
    match kind with
    | While -> "while"
    | DoWhile -> "doWhile"
    | For -> "for"
    | ForIn -> "forIn"
    | ForOf -> "forOf"

let private exprEmitNodeKind expr =
    match expr with
    | ELiteral LUndefined -> "expr.literal.undefined"
    | ELiteral LNull -> "expr.literal.null"
    | ELiteral(LBool _) -> "expr.literal.bool"
    | ELiteral(LNumber _) -> "expr.literal.number"
    | ELiteral(LString _) -> "expr.literal.string"
    | ELiteral(LBigInt _) -> "expr.literal.bigint"
    | EVar _ -> "expr.var"
    | EThis -> "expr.this"
    | EGlobalThis -> "expr.globalThis"
    | EObject _ -> "expr.object"
    | EArray _ -> "expr.array"
    | EFunction fn ->
        match fn.Kind with
        | Ordinary -> "expr.function.ordinary"
        | Async -> "expr.function.async"
        | Generator -> "expr.function.generator"
    | ERead(_, key, _) -> sprintf "expr.read.%s" (propertyKeyKind key)
    | EWrite(_, key, _, _) -> sprintf "expr.write.%s" (propertyKeyKind key)
    | EDelete(_, key) -> sprintf "expr.delete.%s" (propertyKeyKind key)
    | ECall(ERead(_, _, false), Some _, _, Method, _) -> "expr.call.methodRead"
    | ECall(_, _, _, kind, _) -> sprintf "expr.call.%s" (callKindName kind)
    | EBuiltinCall(name, _) -> sprintf "expr.builtin.%s" name
    | EAwait _ -> "expr.await"
    | EYield(_, None) -> "expr.yield.none"
    | EYield(_, Some _) -> "expr.yield.value"
    | EYieldStar _ -> "expr.yieldstar"
    | EUnary(op, _) -> sprintf "expr.unary.%A" op
    | EBinary(op, _, _) -> sprintf "expr.binary.%A" op
    | EConditional _ -> "expr.conditional"
    | EAssign(EVar _, _) -> "expr.assign.var"
    | EAssign(ERead(_, key, _), _) -> sprintf "expr.assign.read.%s" (propertyKeyKind key)
    | EAssign _ -> "expr.assign.other"
    | ESequence _ -> "expr.sequence"
    | ETypeOf _ -> "expr.typeof"
    | EInstanceOf _ -> "expr.instanceof"
    | EIn _ -> "expr.in"

let private stmtEmitNodeKind stmt =
    match stmt with
    | SExpr _ -> "stmt.expr"
    | SBlock _ -> "stmt.block"
    | SVarDecl _ -> "stmt.varDecl"
    | SFunctionDecl _ -> "stmt.functionDecl"
    | SReturn _ -> "stmt.return"
    | SThrow _ -> "stmt.throw"
    | SIf _ -> "stmt.if"
    | SBreak None -> "stmt.break"
    | SBreak(Some _) -> "stmt.break.label"
    | SContinue None -> "stmt.continue"
    | SContinue(Some _) -> "stmt.continue.label"
    | SLabel _ -> "stmt.label"
    | STry _ -> "stmt.try"
    | SSwitch _ -> "stmt.switch"
    | SLoop(kind, _, _, _, _) -> sprintf "stmt.loop.%s" (loopKindName kind)
    | SWith _ -> "stmt.with"
    | SExportDefault _ -> "stmt.exportDefault"
    | SExportNamed _ -> "stmt.exportNamed"

let private formatEmitNodeStats (stats: EmitNodeStats) =
    let limit = baselineV4ProfileNodeLimit()
    let includeInclusive = baselineV4ProfileNodeInclusiveEnabled()
    let rows =
        stats.ByKind
        |> Seq.map (fun kv ->
            let stat = kv.Value
            let count = max 1 stat.Count
            {|
                Kind = kv.Key
                Count = stat.Count
                SelfTotal = stat.SelfBytes
                SelfAvg = float stat.SelfBytes / float count
                SelfMin = if stat.MinSelfBytes = Int32.MaxValue then 0 else stat.MinSelfBytes
                SelfMax = stat.MaxSelfBytes
                InclusiveTotal = stat.InclusiveBytes
                InclusiveAvg = float stat.InclusiveBytes / float count
                InclusiveMin = if stat.MinInclusiveBytes = Int32.MaxValue then 0 else stat.MinInclusiveBytes
                InclusiveMax = stat.MaxInclusiveBytes
                MaxSelfSite = stat.MaxSelfSite
                MaxInclusiveSite = stat.MaxInclusiveSite
            |})
    let sorted =
        match baselineV4ProfileNodeSort() with
        | "total" -> rows |> Seq.sortByDescending (fun row -> row.SelfTotal)
        | "range" -> rows |> Seq.sortByDescending (fun row -> row.SelfMax - row.SelfMin)
        | _ -> rows |> Seq.sortByDescending (fun row -> row.SelfMax)
    sorted
    |> Seq.truncate limit
    |> Seq.map (fun row ->
        let ownLine =
            sprintf
                "[compile-baseline-v4-node] kind=%s count=%d bytesTotal=%d bytesAvg=%.2f bytesMin=%d bytesMax=%d bytesRange=%d maxSite=%s"
                row.Kind
                row.Count
                row.SelfTotal
                row.SelfAvg
                row.SelfMin
                row.SelfMax
                (row.SelfMax - row.SelfMin)
                row.MaxSelfSite
        if includeInclusive then
            sprintf
                "%s inclTotal=%d inclAvg=%.2f inclMin=%d inclMax=%d inclMaxSite=%s"
                ownLine
                row.InclusiveTotal
                row.InclusiveAvg
                row.InclusiveMin
                row.InclusiveMax
                row.MaxInclusiveSite
        else
            ownLine)
    |> Seq.toList

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private TracePositionDelegate = delegate of int64 * int64 * int64 -> int64
type private RestTraceDelegate = delegate of int64 * int64 * int64 * int64 * int64 -> int64
type private MethodValueTraceDelegate = delegate of int64 * int64 * int64 * int64 * int64 * int64 -> int64
type private GlobalValueTraceDelegate = delegate of int64 * int64 * int64 * int64 * int64 * int64 -> int64

let mutable private tracePositionDelegate: TracePositionDelegate = null
let mutable private restTraceDelegate: RestTraceDelegate = null
let mutable private methodValueTraceDelegate: MethodValueTraceDelegate = null
let mutable private globalValueTraceDelegate: GlobalValueTraceDelegate = null

let private contextSize = Js.Runtime.Context.ContextSize
let private globalThisDisp = int32 (Js.Runtime.Context.ContextOffsets.GlobalThis - int64 contextSize)
let private allocPtrDisp = int32 (Js.Runtime.Context.ContextOffsets.AllocPtr - int64 contextSize)
let private allocEndDisp = int32 (Js.Runtime.Context.ContextOffsets.AllocEnd - int64 contextSize)
let private exceptionValueDisp = int32 (Js.Runtime.Context.ContextOffsets.ExceptionValue - int64 contextSize)
let private propertyLookupFoundDisp = int32 (Js.Runtime.Context.ContextOffsets.PropertyLookupFound - int64 contextSize)
let private entryRBPDisp = int32 (Js.Runtime.Context.ContextOffsets.EntryRBP - int64 contextSize)
let private exceptionHandlerChainDisp = int32 (Js.Runtime.Context.ContextOffsets.ExceptionHandlerChain - int64 contextSize)
let private gcRootSpillBaseDisp = int32 (Js.Runtime.Context.ContextOffsets.GcRootSpillBase - int64 contextSize)
let private gcRootSpillCountDisp = int32 (Js.Runtime.Context.ContextOffsets.GcRootSpillCount - int64 contextSize)
let private nameTableBaseDisp = int32 (Js.Runtime.Context.ContextOffsets.NameTableBase - int64 contextSize)
let private currentNameSymbolDisp = int32 (Js.Runtime.Context.ContextOffsets.CurrentNameSymbol - int64 contextSize)
let private validityCellBaseDisp = int32 (Js.Runtime.Context.ContextOffsets.ValidityCellBase - int64 contextSize)
let private objectProtoDisp = int32 (Js.Runtime.Context.ContextOffsets.ObjectProtoAddr - int64 contextSize)
let private currentBaselineFtIdxDisp = int32 (Js.Runtime.Context.ContextOffsets.CurrentBaselineFtIdx - int64 contextSize)
let private currentBaselineSiteDisp = int32 (Js.Runtime.Context.ContextOffsets.CurrentBaselineSite - int64 contextSize)
let private runtimeScratchRoot3Disp = int32 (Js.Runtime.Context.ContextOffsets.RuntimeScratchRoot3 - int64 contextSize)
let private runtimeScratchRoot4Disp = int32 (Js.Runtime.Context.ContextOffsets.RuntimeScratchRoot4 - int64 contextSize)
let private nameEntryStringBitsOffset = Js.Runtime.NameSymbols.StringBitsOffset
let private nameEntryHashOffset = Js.Runtime.NameSymbols.HashOffset

// Shape descriptor layout (mirrored from Js.Runtime.Context).
//   ShapeHeader (16 bytes):
//     [0:4]  PropCount
//     [4:4]  ObjectSize
//     [8:4]  Flags
//     [12:4] ValidityCellIdx
//   PropDescriptor (24 bytes), repeated:
//     [0:8]  NameHash
//     [8:4]  SlotIndex (low 16 bits = slot, bits 16-23 = prop flags)
//     [12:4] NameStr (tagged value)
//     [16:4] NameSymbol (interned id; 0 = unknown)
//     [20:4] Padding
//   Last slot in a block is the int64 link to the next overflow block.
let private shapeHeaderSize = 16
let private descSlotIndexOffset = 8
let private descNameSymbolOffset = 16
/// Named IC payload layout. Own data-property reads use the four PolyIC entries:
///   [icSlot+0]  entry count
///   [icSlot+4]  state
///   [icSlot+8]  entry0 shape ID
///   [icSlot+16] entry0 byte offset within obj, or dyn-map pair index
///   [icSlot+20] entry0 proto validity cell index (0 = own property,
///               OwnDynMapEntry = own dyn-map bucket)
///   [icSlot+24] entry1 shape ID
/// Inherited-property caches remain conservative and use only entry0; the
/// receiver prototype guard is stored at +24 while entry count is 1.
let private icSlotEntryCountOffset = 0y
let private icSlotStateOffset = 4y
let private icSlotShapeIdOffset = 8y
let private icSlotByteOffsetOffset = 16y
let private icSlotProtoValidityOffset = 20y
let private icSlotReceiverProtoOffset = 24y
let private icSlotEntrySize = 16
let private stringPrimitiveProtoICGuardId = Js.Runtime.Context.ICGuardSentinel.StringPrimitivePrototype
let private ownDynMapICGuardId = int32 Js.Runtime.Context.ICGuardSentinel.OwnDynMapEntry
let private functionPrototypeICGuardId = int32 Js.Runtime.Context.ICGuardSentinel.FunctionPrototype
let mutable private wordPushI64Addr = 0L
let mutable private wordPushI32Addr = 0L
let mutable private wordPushUndefinedAddr = 0L
let mutable private wordPushGlobalThisAddr = 0L
let mutable private wordPushThisAddr = 0L
let mutable private wordLoadLocalAddr = 0L
let mutable private wordLoadEnvSlotAddr = 0L
let mutable private wordStoreLocalAddr = 0L
let mutable private wordStoreLocalPopAddr = 0L
let mutable private wordInitLocalUndefinedAddr = 0L
let mutable private wordDupAddr = 0L
let mutable private wordDropAddr = 0L
let mutable private wordDropPushUndefinedAddr = 0L
let mutable private wordResultAddr = 0L
let mutable private wordBuiltinCall1RaxAddr = 0L
let mutable private wordBuiltinCall2RdiRsiAddr = 0L
let mutable private wordBuiltinCall3RdiRsiRdxAddr = 0L
let mutable private wordBuiltinCall4RdiRsiRdxRcxAddr = 0L
let mutable private wordUnsupportedAddr = 0L
let mutable private wordJumpAddr = 0L
let mutable private wordJumpIfFalseAddr = 0L
let mutable private wordAndKeepFalseAddr = 0L
let mutable private wordOrKeepTrueAddr = 0L
let mutable private wordNullishKeepAddr = 0L
let mutable private wordSemanticUnaryAddr = 0L
let mutable private wordSemanticBinaryFallbackAddr = 0L
let mutable private wordSemanticReadAddr = 0L
let mutable private wordSemanticWriteAddr = 0L
let mutable private wordSemanticWriteICAddr = 0L
let mutable private wordSemanticNamedReadAddr = 0L
let mutable private wordSemanticNamedReadICAddr = 0L
let mutable private wordSemanticNamedWriteICAddr = 0L
let mutable private wordMethodNamedReadAddr = 0L
let mutable private wordMethodNamedReadICAddr = 0L
let mutable private wordMethodValueReadAddr = 0L
let mutable private wordGlobalBindingReadAddr = 0L
let mutable private wordGlobalBindingReadICAddr = 0L
let mutable private wordGlobalBindingTypeofReadICAddr = 0L
let mutable private wordGlobalVarDeclareAddr = 0L
let mutable private wordSemanticNamedWriteAddr = 0L
let mutable private wordSemanticGlobalNamedWriteAddr = 0L
let mutable private wordSemanticGlobalNamedWriteICAddr = 0L
let mutable private wordSemanticCallAddr = 0L
let mutable private wordRecordCallSiteAddr = 0L
let mutable private wordCallFromStackAddr = 0L
let mutable private wordCallNoThisFromStackAddr = 0L
let mutable private wordConstructNoThisFromStackAddr = 0L
let mutable private wordSemanticObjectAddr = 0L
let mutable private wordSemanticArrayAddr = 0L
let mutable private wordArrayFromStackAddr = 0L
let mutable private wordObjectLiteralStaticAddr = 0L
let mutable private wordSemanticObjectSetAddr = 0L
let mutable private wordSemanticArrayPushAddr = 0L
let mutable private wordFunctionObjectAddr = 0L
let mutable private wordSemanticFunctionAddr = 0L
let mutable private wordSemanticThrowAddr = 0L
let mutable private wordForInKeysAddr = 0L
let mutable private wordPropertyDeleteKeyAddr = 0L
let mutable private wordDeleteByValueKeyAddr = 0L
let mutable private wordAddAddr = 0L
let mutable private wordTypeofAddr = 0L
let mutable private wordPushNumberAddr = 0L
let mutable private wordForceMinorGcAddr = 0L
let mutable private wordRestoreSuspendFrameAddr = 0L
let mutable private wordObjectGetOwnPropertyDescriptorAddr = 0L

let private stackCacheActive (emitter: ThreadedEmitter) =
    baselineV4StackCacheEnabled () && not emitter.TraceExec && emitter.StackCacheSuppression = 0

let private emitFlushStackCache (emitter: ThreadedEmitter) =
    if stackCacheActive emitter then
        match emitter.StackCacheDepth with
        | depth when depth >= 2 ->
            emitter.Buffer.Emit(movMemDisp8Reg Reg.R13 -16y Reg.RDX)
            emitter.Buffer.Emit(movMemDisp8Reg Reg.R13 -8y Reg.RAX)
            emitter.StackCacheDepth <- 0
        | 1 ->
            emitter.Buffer.Emit(movMemDisp8Reg Reg.R13 -8y Reg.RAX)
            emitter.StackCacheDepth <- 0
        | _ ->
            emitter.StackCacheDepth <- 0
    else
        emitter.StackCacheDepth <- 0

let private envFrameDisp = -40
let private valueStackBaseDisp = -48
let private localRootTableDisp = -56
let private localRootCountDisp = -64
// JS_B4_STACK_CHECK=1 diagnostic: shadow copy of the body RSP. Threaded words
// must be RSP-neutral; the check at every threaded call site compares live RSP
// against this slot and ud2s on drift (perf-mapped rip names the call site).
// Re-saved at the legitimate inline RSP transitions (try push/pop, catch entry).
let private rspCheckDisp = -72
// The frame's own live GC root frame (the value ctx.GcRootSpillBase had right after
// emitPushValueStackRootFrame pushed it), or 0. A throw that unwinds to a handler of
// this frame skips the matching pop, so the frame's env and rooted locals would keep
// the values they had before the call-out even though every collection since then
// only rewrote the root frame. The catch restore stub copies them back from here.
let private ownRootFrameDisp = -80
let private effectCheckDisp = -88
let private fixedInternalLocalBytes = 80

let private alignAssertEnabledLazy =
    lazy (System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_ALIGN_ASSERT") = "1")

let private stackCheckEnabledLazy =
    lazy (System.Environment.GetEnvironmentVariable("JS_B4_STACK_CHECK") = "1")

let private effectCheckEnabledLazy =
    lazy (System.Environment.GetEnvironmentVariable("JS_B4_EFFECT_CHECK") = "1")

let private initialInternalLocalBytes () =
    if effectCheckEnabledLazy.Value then 88 else fixedInternalLocalBytes

/// JS_B4_STACK_CHECK=1: re-save the body RSP into the shadow slot at a
/// legitimate inline RSP transition (prologue, try push/pop, catch entry).
let private emitRspCheckSave (buf: CodeBuffer) =
    if stackCheckEnabledLazy.Value then
        buf.Emit(movMemDisp32Reg Reg.RBP rspCheckDisp Reg.RSP)

/// JS_B4_STACK_CHECK=1, invariant I1 of docs/SUSPENSION-DESIGN.md: at a statement
/// boundary the eval stack is empty, i.e. R13 equals the value-stack base. Handler
/// records capture R13 and finally completions are entered by jumps from several
/// eval-stack contexts, so both rely on it. ud2 on violation.
let private emitValueStackAtBaseCheck (buf: CodeBuffer) =
    if stackCheckEnabledLazy.Value then
        buf.Emit(movRegMemDisp8 Reg.R11 Reg.RBP (int8 valueStackBaseDisp))
        buf.Emit(X64.cmpRegReg Reg.R13 Reg.R11)
        buf.Emit([| 0x74uy; 0x02uy |])  // je +2
        buf.Emit([| 0x0Fuy; 0x0Buy |])  // ud2

let private emitValueStackDepthCheckCountedSlots (buf: CodeBuffer) fixedSlots countReg =
    if stackCheckEnabledLazy.Value then
        buf.Emit(movRegMemDisp8 Reg.R11 Reg.RBP (int8 valueStackBaseDisp))
        buf.Emit(X64.movRegReg Reg.R9 countReg)
        if fixedSlots <> 0 then
            buf.Emit(X64.addImm32 Reg.R9 fixedSlots)
        buf.Emit(X64.shlImm Reg.R9 3)
        buf.Emit(X64.addRegReg Reg.R11 Reg.R9)
        buf.Emit(X64.cmpRegReg Reg.R13 Reg.R11)
        buf.Emit([| 0x73uy; 0x02uy |])  // jae +2
        buf.Emit([| 0x0Fuy; 0x0Buy |])  // ud2

let private emitThreadedCallUnchecked (emitter: ThreadedEmitter) (target: int64) =
    // Diagnostic: assert body-RSP at every threaded call site is 0 mod 16
    // (so the called word enters at 8 mod 16, i.e. standard SysV post-CALL).
    if alignAssertEnabledLazy.Value then
        emitter.Buffer.Emit([| 0xF7uy; 0xC4uy; 0x0Fuy; 0x00uy; 0x00uy; 0x00uy |]) // test esp, 0xf
        emitter.Buffer.Emit([| 0x74uy; 0x01uy |])  // jz +1
        emitter.Buffer.Emit([| 0xCCuy |])           // int3
    // Diagnostic: threaded words must be RSP-neutral. Compare live RSP against
    // the shadow slot; drift since the previous checkpoint dies HERE with a
    // perf-mapped ud2 instead of a delayed stack-collision crash.
    if stackCheckEnabledLazy.Value then
        emitter.Buffer.Emit(movRegMemDisp32 Reg.R11 Reg.RBP rspCheckDisp)
        emitter.Buffer.Emit(X64.cmpRegReg Reg.RSP Reg.R11)
        emitter.Buffer.Emit([| 0x74uy; 0x02uy |])  // je +2
        emitter.Buffer.Emit([| 0x0Fuy; 0x0Buy |])  // ud2
        // Value-stack underflow check: R13 must never sink below the value
        // stack base (body RSP). Underflow means a word popped operands that
        // were never pushed on this control path — the next word's result
        // store would land on a return-address slot (the observed ret-to-
        // undefined crash). jae = unsigned R13 >= base.
        emitter.Buffer.Emit(movRegMemDisp8 Reg.R11 Reg.RBP (int8 valueStackBaseDisp))
        emitter.Buffer.Emit(X64.cmpRegReg Reg.R13 Reg.R11)
        emitter.Buffer.Emit([| 0x73uy; 0x02uy |])  // jae +2
        emitter.Buffer.Emit([| 0x0Fuy; 0x0Buy |])  // ud2
    emitter.Buffer.Emit(X64.movImm64 Reg.R11 (uint64 target))
    emitter.Buffer.Emit(X64.callReg Reg.R11)
    emitter.WordCount <- emitter.WordCount + 1

let private emitThreadedCallNoLiveCache (emitter: ThreadedEmitter) (target: int64) =
    if emitter.StackCacheDepth <> 0 then
        failwithf "threaded call with live stack cache depth %d; use emitThreadedCall or emitThreadedCallStackCacheAware" emitter.StackCacheDepth
    emitThreadedCallUnchecked emitter target

let private emitThreadedCallStackCacheAware (emitter: ThreadedEmitter) (target: int64) =
    // The callee is part of the stack-cache convention.  If it calls any raw or
    // allocating target, it must first materialize TOS/NOS into their homes.
    emitThreadedCallUnchecked emitter target

let private emitThreadedCall (emitter: ThreadedEmitter) (target: int64) =
    emitFlushStackCache emitter
    emitThreadedCallNoLiveCache emitter target

let private emitCounterIncrementInline (emitter: ThreadedEmitter) addr =
    emitter.Buffer.Emit(X64.movImm64 Reg.RCX (uint64 addr))
    emitter.Buffer.Emit(movRegMem Reg.RAX Reg.RCX)
    emitter.Buffer.Emit(X64.addImm32 Reg.RAX 1)
    emitter.Buffer.Emit(movMemReg Reg.RCX Reg.RAX)

let private emitCallCounterInline (emitter: ThreadedEmitter) kind argc dynamicSlot =
    if callCounterTracingEnabled () then
        emitFlushStackCache emitter
        emitCounterIncrementInline emitter (callCounterAddr (callKindCounterIndex kind) argc)
        match dynamicSlot with
        | Some slot -> emitCounterIncrementInline emitter (dynamicCallCounterAddr slot)
        | None -> ()

let private emitStoreCurrentBaselineFtIdxInline (emitter: ThreadedEmitter) (ftIdx: int) =
    emitter.Buffer.Emit(X64.movImm64 Reg.RAX (uint64 (int64 ftIdx)))
    emitter.Buffer.Emit(movMemDisp32Reg Reg.R14 currentBaselineFtIdxDisp Reg.RAX)

let private withStackCacheSuppressed (emitter: ThreadedEmitter) (work: unit -> unit) =
    emitFlushStackCache emitter
    emitter.StackCacheSuppression <- emitter.StackCacheSuppression + 1
    try
        work()
        emitFlushStackCache emitter
    finally
        emitter.StackCacheSuppression <- emitter.StackCacheSuppression - 1

let private emitI64 (emitter: ThreadedEmitter) (value: int64) =
    emitter.Buffer.Emit(BitConverter.GetBytes(value))

let private emitI32 (emitter: ThreadedEmitter) (value: int32) =
    emitter.Buffer.Emit(BitConverter.GetBytes(value))

let private emitValueStackEffectSave (emitter: ThreadedEmitter) =
    if effectCheckEnabledLazy.Value then
        emitter.Buffer.Emit(movMemDisp32Reg Reg.RBP effectCheckDisp Reg.R13)

let private emitValueStackEffectCheck (emitter: ThreadedEmitter) deltaBytes =
    if effectCheckEnabledLazy.Value then
        emitter.Buffer.Emit(movRegMemDisp32 Reg.R11 Reg.RBP effectCheckDisp)
        if deltaBytes > 0 then
            emitter.Buffer.Emit(X64.addImm32 Reg.R11 deltaBytes)
        elif deltaBytes < 0 then
            emitter.Buffer.Emit(X64.subImm32 Reg.R11 (-deltaBytes))
        emitter.Buffer.Emit(X64.cmpRegReg Reg.R13 Reg.R11)
        emitter.Buffer.Emit([| 0x74uy; 0x02uy |])  // je +2
        emitter.Buffer.Emit([| 0x0Fuy; 0x0Buy |])  // ud2

let private emitThreadedCallWithValueStackEffect (emitter: ThreadedEmitter) target deltaBytes emitOperands =
    emitFlushStackCache emitter
    emitValueStackEffectSave emitter
    emitThreadedCallNoLiveCache emitter target
    emitOperands()
    emitValueStackEffectCheck emitter deltaBytes

let private emitI32Placeholder (emitter: ThreadedEmitter) =
    let pos = emitter.Buffer.Position
    emitI32 emitter 0
    pos

let private patchRel32FromAfterOperand (emitter: ThreadedEmitter) (operandPos: int) (targetPos: int) =
    emitter.Buffer.PatchInt32(operandPos, targetPos - (operandPos + 4))

let private patchRel32 (buf: CodeBuffer) (operandPos: int) (targetPos: int) =
    buf.PatchInt32(operandPos, targetPos - (operandPos + 4))

let private emitLeaRipRel32Placeholder (buf: CodeBuffer) (dst: Reg) =
    let rex = 0x48uy ||| (if int dst >= 8 then 0x04uy else 0uy)
    let modrm = byte (0x05 ||| (((int dst) &&& 7) <<< 3))
    buf.Emit([| rex; 0x8Duy; modrm; 0uy; 0uy; 0uy; 0uy |])
    buf.Position - 4

let private callerBaselineFtTemp = "$b4$callerFt"

/// Invariant I3 of docs/SUSPENSION-DESIGN.md: in a suspendable function every frame
/// slot except the caller's FuncTable index is rooted, because the saved frame of an
/// activation is exactly the GC root set. That includes the smi-valued loop temps
/// that ordinary functions leave unrooted.
let private localDisp (emitter: ThreadedEmitter) name =
    match emitter.Locals.TryGetValue name with
    | true, disp -> disp
    | false, _ ->
        emitter.NextLocalDisp <- emitter.NextLocalDisp + 8
        let disp = -emitter.NextLocalDisp
        emitter.Locals.[name] <- disp
        if emitter.Suspend.IsSome && name <> callerBaselineFtTemp && not (emitter.LocalRootDisps.Contains disp) then
            emitter.LocalRootDisps.Add disp
        disp

let private rootDispTableFor (rootDisps: int32 list) =
    let mutable hash = 1469598103934665603L
    for disp in rootDisps do
        hash <- (hash ^^^ int64 disp) * 1099511628211L
    match rootDispTableCache.TryGetValue hash with
    | true, bucket ->
        match bucket |> Seq.tryFind (fun (known, _) -> known = rootDisps) with
        | Some(_, ptr) -> ptr
        | None ->
            let ptr = Marshal.AllocHGlobal(rootDisps.Length * 4)
            rootDisps |> List.iteri (fun i disp -> Marshal.WriteInt32(ptr + nativeint (i * 4), disp))
            bucket.Add(rootDisps, ptr)
            ptr
    | false, _ ->
        let ptr = Marshal.AllocHGlobal(rootDisps.Length * 4)
        rootDisps |> List.iteri (fun i disp -> Marshal.WriteInt32(ptr + nativeint (i * 4), disp))
        let bucket = ResizeArray<int32 list * nativeint>()
        bucket.Add(rootDisps, ptr)
        rootDispTableCache.[hash] <- bucket
        ptr

let private markLocalRootDisp (emitter: ThreadedEmitter) disp =
    if not (emitter.LocalRootDisps.Contains disp) then
        emitter.LocalRootDisps.Add disp

let private localRootDisp (emitter: ThreadedEmitter) name =
    let disp = localDisp emitter name
    markLocalRootDisp emitter disp
    disp

let private emitEnterCurrentBaselineFtIdxInline (emitter: ThreadedEmitter) (ftIdx: int) =
    let callerFtDisp = localDisp emitter callerBaselineFtTemp
    emitter.Buffer.Emit(movRegMemDisp32 Reg.RAX Reg.R14 currentBaselineFtIdxDisp)
    emitter.Buffer.Emit(movMemDisp32Reg Reg.RBP callerFtDisp Reg.RAX)
    emitStoreCurrentBaselineFtIdxInline emitter ftIdx

let private emitRestoreCurrentBaselineFtIdxInline (emitter: ThreadedEmitter) =
    match emitter.Locals.TryGetValue callerBaselineFtTemp with
    | true, callerFtDisp ->
        emitter.Buffer.Emit(movRegMemDisp32 Reg.R11 Reg.RBP callerFtDisp)
        emitter.Buffer.Emit(movMemDisp32Reg Reg.R14 currentBaselineFtIdxDisp Reg.R11)
    | false, _ -> ()

let private align8 value = (value + 7) &&& ~~~7

let private objectLiteralStaticDescriptorHeaderBytes = 16

let private tryStaticObjectLiteralPropertyName key =
    match key with
    | Named name when name <> "__proto__" -> Some name
    | Computed(ELiteral(LString name)) when name <> "__proto__" -> Some name
    | _ -> None

let private tryStaticObjectLiteralNames props =
    let names = ResizeArray<string>()
    let mutable ok = true
    for key, _ in props do
        match tryStaticObjectLiteralPropertyName key with
        | Some name -> names.Add name
        | None -> ok <- false
    if ok then Some(List.ofSeq names) else None

let private allocateObjectLiteralStaticDescriptor (shape: Js.Object.Shape.Shape) (slotIndices: int list) =
    let bytes = objectLiteralStaticDescriptorHeaderBytes + slotIndices.Length * 4
    let ptr = Marshal.AllocHGlobal(nativeint bytes)
    Marshal.WriteInt32(ptr, 0, int32 shape.Id)
    Marshal.WriteInt32(ptr, 4, shape.SlotCount)
    Marshal.WriteInt32(ptr, 8, slotIndices.Length)
    Marshal.WriteInt32(ptr, 12, 0)
    slotIndices
    |> List.iteri (fun i slot ->
        Marshal.WriteInt32(ptr, objectLiteralStaticDescriptorHeaderBytes + i * 4, slot))
    int64 ptr

let private tryCreateStaticObjectLiteralDescriptor (shapeRegistry: Js.Object.Shape.ShapeRegistry option) props =
    match shapeRegistry, tryStaticObjectLiteralNames props with
    | Some registry, Some names ->
        let shape, slotIndices = registry.GetOrCreateStaticShapeWithProto(names)
        Some(allocateObjectLiteralStaticDescriptor shape slotIndices)
    | _ -> None


let private emitPushValueStackRootFrame (buf: CodeBuffer) consumedBytes =
    // Root every live B4 eval-stack slot plus activation locals/env across a
    // managed/JIT call. The collector rewrites the root frame; the matching pop
    // copies updated values back before execution resumes.
    buf.Emit(X64.movRegReg Reg.R8 Reg.R13)
    if consumedBytes <> 0 then
        buf.Emit(X64.addImm32 Reg.R8 consumedBytes)
    buf.Emit(movRegMemDisp8 Reg.R11 Reg.RBP (int8 valueStackBaseDisp))
    buf.Emit(subRegReg Reg.R8 Reg.R11)
    buf.Emit(X64.cmpImm32 Reg.R8 0)
    buf.Emit(X64.jleRel32 0)
    let emptyPatch = buf.Position - 4
    buf.Emit(X64.shrImm Reg.R8 3)
    buf.Emit(X64.jmpRel32 0)
    let countDonePatch = buf.Position - 4
    let emptyPos = buf.Position
    patchRel32 buf emptyPatch emptyPos
    buf.Emit(X64.xorRegReg Reg.R8 Reg.R8)
    let countDonePos = buf.Position
    patchRel32 buf countDonePatch countDonePos

    buf.Emit(movRegMemDisp8 Reg.RAX Reg.RBP (int8 localRootCountDisp))
    buf.Emit(X64.movRegReg Reg.R10 Reg.R8)
    buf.Emit(X64.addRegReg Reg.R10 Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R10 1)
    buf.Emit(X64.shlImm Reg.R10 3)
    buf.Emit(X64.addImm32 Reg.R10 47)
    buf.Emit(andImm32 Reg.R10 -16)
    buf.Emit(subRegReg Reg.RSP Reg.R10)

    buf.Emit(movMemReg Reg.RSP Reg.R8)
    buf.Emit(movMemDisp8Reg Reg.RSP 8y Reg.RAX)
    buf.Emit(movRegMemDisp32 Reg.RCX Reg.R14 gcRootSpillBaseDisp)
    buf.Emit(movMemDisp8Reg Reg.RSP 16y Reg.RCX)
    buf.Emit(X64.movRegReg Reg.R10 Reg.R8)
    buf.Emit(X64.addRegReg Reg.R10 Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R10 1)
    buf.Emit(movMemDisp8Reg Reg.RSP 24y Reg.R10)
    buf.Emit(X64.movRegReg Reg.RCX Reg.RSP)
    buf.Emit(X64.addImm32 Reg.RCX 16)
    buf.Emit(movMemDisp32Reg Reg.R14 gcRootSpillBaseDisp Reg.RCX)
    buf.Emit(movMemDisp32Reg Reg.R14 gcRootSpillCountDisp Reg.R10)
    buf.Emit(movMemDisp32Reg Reg.RBP ownRootFrameDisp Reg.RCX)

    buf.Emit(X64.xorRegReg Reg.R9 Reg.R9)
    let valueLoopPos = buf.Position
    buf.Emit(X64.cmpRegReg Reg.R8 Reg.R9)
    buf.Emit(X64.jleRel32 0)
    let valueDonePatch = buf.Position - 4
    buf.Emit(movReg32MemSibDisp8 Reg.RCX Reg.R11 Reg.R9 8 0y)
    buf.Emit(movMemSibDisp8Reg Reg.RSP Reg.R9 8 32y Reg.RCX)
    buf.Emit(X64.addImm32 Reg.R9 1)
    let valueBackPatch = buf.Position
    buf.Emit(X64.jmpRel32 0)
    patchRel32 buf (valueBackPatch + 1) valueLoopPos
    patchRel32 buf valueDonePatch buf.Position

    buf.Emit(movRegMemDisp32 Reg.RCX Reg.RBP envFrameDisp)
    buf.Emit(X64.movRegReg Reg.R9 Reg.R8)
    buf.Emit(movMemSibDisp8Reg Reg.RSP Reg.R9 8 32y Reg.RCX)

    buf.Emit(movRegMemDisp8 Reg.R10 Reg.RBP (int8 localRootCountDisp))
    buf.Emit(movRegMemDisp8 Reg.R11 Reg.RBP (int8 localRootTableDisp))
    buf.Emit(X64.xorRegReg Reg.R9 Reg.R9)
    let localLoopPos = buf.Position
    buf.Emit(X64.cmpRegReg Reg.R10 Reg.R9)
    buf.Emit(X64.jleRel32 0)
    let localDonePatch = buf.Position - 4
    buf.Emit(movsxdRegMemSibDisp8 Reg.RCX Reg.R11 Reg.R9 4 0y)
    buf.Emit(movReg32MemSibDisp8 Reg.RCX Reg.RBP Reg.RCX 1 0y)
    buf.Emit(X64.movRegReg Reg.RAX Reg.R8)
    buf.Emit(X64.addImm32 Reg.RAX 1)
    buf.Emit(X64.addRegReg Reg.RAX Reg.R9)
    buf.Emit(movMemSibDisp8Reg Reg.RSP Reg.RAX 8 32y Reg.RCX)
    buf.Emit(X64.addImm32 Reg.R9 1)
    let localBackPatch = buf.Position
    buf.Emit(X64.jmpRel32 0)
    patchRel32 buf (localBackPatch + 1) localLoopPos
    patchRel32 buf localDonePatch buf.Position

let private emitPopValueStackRootFrame (buf: CodeBuffer) =
    buf.Emit(movRegMem Reg.R8 Reg.RSP)
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.RSP 8y)
    buf.Emit(X64.movRegReg Reg.R10 Reg.R8)
    buf.Emit(X64.addRegReg Reg.R10 Reg.RDX)
    buf.Emit(X64.addImm32 Reg.R10 1)
    buf.Emit(X64.shlImm Reg.R10 3)
    buf.Emit(X64.addImm32 Reg.R10 47)
    buf.Emit(andImm32 Reg.R10 -16)
    buf.Emit(movRegMemDisp8 Reg.R11 Reg.RBP (int8 valueStackBaseDisp))
    buf.Emit(X64.xorRegReg Reg.R9 Reg.R9)
    let valueLoopPos = buf.Position
    buf.Emit(X64.cmpRegReg Reg.R8 Reg.R9)
    buf.Emit(X64.jleRel32 0)
    let valueDonePatch = buf.Position - 4
    buf.Emit(movReg32MemSibDisp8 Reg.RCX Reg.RSP Reg.R9 8 32y)
    buf.Emit(movMemSibDisp8Reg32 Reg.R11 Reg.R9 8 0y Reg.RCX)
    buf.Emit(X64.addImm32 Reg.R9 1)
    let valueBackPatch = buf.Position
    buf.Emit(X64.jmpRel32 0)
    patchRel32 buf (valueBackPatch + 1) valueLoopPos
    patchRel32 buf valueDonePatch buf.Position

    buf.Emit(X64.movRegReg Reg.RDI Reg.R8)
    buf.Emit(movReg32MemSibDisp8 Reg.RCX Reg.RSP Reg.RDI 8 32y)
    buf.Emit(movMemDisp32Reg32 Reg.RBP envFrameDisp Reg.RCX)

    buf.Emit(movRegMemDisp8 Reg.RSI Reg.RBP (int8 localRootTableDisp))
    buf.Emit(X64.xorRegReg Reg.R9 Reg.R9)
    let localLoopPos = buf.Position
    buf.Emit(X64.cmpRegReg Reg.RDX Reg.R9)
    buf.Emit(X64.jleRel32 0)
    let localDonePatch = buf.Position - 4
    buf.Emit(X64.movRegReg Reg.RDI Reg.R8)
    buf.Emit(X64.addImm32 Reg.RDI 1)
    buf.Emit(X64.addRegReg Reg.RDI Reg.R9)
    buf.Emit(movReg32MemSibDisp8 Reg.RCX Reg.RSP Reg.RDI 8 32y)
    buf.Emit(movsxdRegMemSibDisp8 Reg.R11 Reg.RSI Reg.R9 4 0y)
    buf.Emit(movMemSibDisp8Reg32 Reg.RBP Reg.R11 1 0y Reg.RCX)
    buf.Emit(X64.addImm32 Reg.R9 1)
    let localBackPatch = buf.Position
    buf.Emit(X64.jmpRel32 0)
    patchRel32 buf (localBackPatch + 1) localLoopPos
    patchRel32 buf localDonePatch buf.Position

    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RSP 16y)
    buf.Emit(movMemDisp32Reg Reg.R14 gcRootSpillBaseDisp Reg.RCX)
    buf.Emit(X64.testRegReg Reg.RCX Reg.RCX)
    buf.Emit(X64.jeRel32 0)
    let noPrevPatch = buf.Position - 4
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RCX 8y)
    let countDonePatch = buf.Position
    buf.Emit(X64.jmpRel32 0)
    let noPrevPos = buf.Position
    patchRel32 buf noPrevPatch noPrevPos
    buf.Emit(X64.xorRegReg Reg.RCX Reg.RCX)
    let countDonePos = buf.Position
    patchRel32 buf (countDonePatch + 1) countDonePos
    buf.Emit(movMemDisp32Reg Reg.R14 gcRootSpillCountDisp Reg.RCX)
    buf.Emit(X64.xorRegReg Reg.RCX Reg.RCX)
    buf.Emit(movMemDisp32Reg Reg.RBP ownRootFrameDisp Reg.RCX)
    buf.Emit(X64.addRegReg Reg.RSP Reg.R10)

/// Catch-side counterpart of emitPopValueStackRootFrame. Runs with RBP = the frame
/// that owns the handler, right after a throw unwound to it. If the frame was in a
/// call-out when the throw happened its root frame was never popped: copy env and
/// the rooted locals back from it (the collector kept that copy current) and forget
/// it. The eval slots are not copied - the handler resets the eval stack. The root
/// frame lies below RSP by now; it is read before anything is pushed over it.
/// Preserves RAX (the exception).
let private emitResyncFrameFromOwnRootFrame (buf: CodeBuffer) =
    buf.Emit(movRegMemDisp32 Reg.RDX Reg.RBP ownRootFrameDisp)
    buf.Emit(X64.testRegReg Reg.RDX Reg.RDX)
    buf.Emit(X64.jeRel32 0)
    let nonePatch = buf.Position - 4
    buf.Emit(X64.xorRegReg Reg.RCX Reg.RCX)
    buf.Emit(movMemDisp32Reg Reg.RBP ownRootFrameDisp Reg.RCX)
    // RDX = root frame base: [-16] eval count, [-8] local-root count, [+16...] slots.
    buf.Emit(movRegMemDisp8 Reg.R8 Reg.RDX -16y)
    buf.Emit(movRegMemDisp8 Reg.R10 Reg.RDX -8y)
    buf.Emit(movReg32MemSibDisp8 Reg.RCX Reg.RDX Reg.R8 8 16y)
    buf.Emit(movMemDisp32Reg32 Reg.RBP envFrameDisp Reg.RCX)
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.RBP (int8 localRootTableDisp))
    buf.Emit(X64.xorRegReg Reg.R9 Reg.R9)
    let loopPos = buf.Position
    buf.Emit(X64.cmpRegReg Reg.R10 Reg.R9)
    buf.Emit(X64.jleRel32 0)
    let donePatch = buf.Position - 4
    buf.Emit(X64.movRegReg Reg.RDI Reg.R8)
    buf.Emit(X64.addImm32 Reg.RDI 1)
    buf.Emit(X64.addRegReg Reg.RDI Reg.R9)
    buf.Emit(movReg32MemSibDisp8 Reg.RCX Reg.RDX Reg.RDI 8 16y)
    buf.Emit(movsxdRegMemSibDisp8 Reg.R11 Reg.RSI Reg.R9 4 0y)
    buf.Emit(movMemSibDisp8Reg32 Reg.RBP Reg.R11 1 0y Reg.RCX)
    buf.Emit(X64.addImm32 Reg.R9 1)
    let backPatch = buf.Position
    buf.Emit(X64.jmpRel32 0)
    patchRel32 buf (backPatch + 1) loopPos
    patchRel32 buf donePatch buf.Position
    patchRel32 buf nonePatch buf.Position

let rec private exprRefs (expr: Expr) =
    seq {
        match expr with
        | EVar name -> yield name
        | EObject props ->
            for key, value in props do
                match key with
                | Computed keyExpr -> yield! exprRefs keyExpr
                | _ -> ()
                yield! exprRefs value
        | EArray items
        | ESequence items ->
            for item in items do yield! exprRefs item
        | EFunction _ -> ()
        | ERead(baseExpr, Computed key, _)
        | EDelete(baseExpr, Computed key) ->
            yield! exprRefs baseExpr
            yield! exprRefs key
        | ERead(baseExpr, _, _)
        | EDelete(baseExpr, _) -> yield! exprRefs baseExpr
        | EWrite(baseExpr, Computed key, value, _) ->
            yield! exprRefs baseExpr
            yield! exprRefs key
            yield! exprRefs value
        | EWrite(baseExpr, _, value, _) ->
            yield! exprRefs baseExpr
            yield! exprRefs value
        | ECall(target, thisArg, args, _, _) ->
            yield! exprRefs target
            match thisArg with Some thisExpr -> yield! exprRefs thisExpr | None -> ()
            for arg in args do yield! exprRefs arg
        | EBuiltinCall(_, args) ->
            for arg in args do yield! exprRefs arg
        | EAwait(_, inner)
        | EYield(_, Some inner)
        | EYieldStar(_, inner)
        | EUnary(_, inner)
        | ETypeOf inner -> yield! exprRefs inner
        | EBinary(_, a, b)
        | EAssign(a, b)
        | EInstanceOf(a, b)
        | EIn(a, b) ->
            yield! exprRefs a
            yield! exprRefs b
        | EConditional(cond, thn, els) ->
            yield! exprRefs cond
            yield! exprRefs thn
            yield! exprRefs els
        | ELiteral _
        | EThis
        | EGlobalThis
        | EYield(_, None) -> ()
    }

let rec private stmtRefs (stmt: Stmt) =
    seq {
        match stmt with
        | SExpr expr
        | SThrow expr
        | SExportDefault expr -> yield! exprRefs expr
        | SReturn value ->
            match value with
            | Some expr -> yield! exprRefs expr
            | None -> ()
        | SBlock body
        | SLabel(_, body) -> for stmt in body do yield! stmtRefs stmt
        | SWith(expr, body) ->
            yield! exprRefs expr
            for stmt in body do yield! stmtRefs stmt
        | SVarDecl decls ->
            for decl in decls do
                match decl.Value with Some expr -> yield! exprRefs expr | None -> ()
        | SFunctionDecl(_, _) -> ()
        | SIf(cond, thn, els) ->
            yield! exprRefs cond
            for stmt in thn do yield! stmtRefs stmt
            match els with
            | Some body -> for stmt in body do yield! stmtRefs stmt
            | None -> ()
        | STry(body, catchClause, finallyBody) ->
            for stmt in body do yield! stmtRefs stmt
            match catchClause with
            | Some c -> for stmt in c.Body do yield! stmtRefs stmt
            | None -> ()
            match finallyBody with
            | Some body -> for stmt in body do yield! stmtRefs stmt
            | None -> ()
        | SSwitch(expr, cases) ->
            yield! exprRefs expr
            for case in cases do
                match case.Test with
                | Some test -> yield! exprRefs test
                | None -> ()
                for stmt in case.Body do yield! stmtRefs stmt
        | SLoop(_, init, cond, step, body) ->
            match init with
            | Some stmt -> yield! stmtRefs stmt
            | None -> ()
            match cond with
            | Some expr -> yield! exprRefs expr
            | None -> ()
            match step with
            | Some expr -> yield! exprRefs expr
            | None -> ()
            for stmt in body do yield! stmtRefs stmt
        | SBreak _
        | SContinue _
        | SExportNamed _ -> ()
    }

let rec private stmtDecls (stmt: Stmt) =
    seq {
        match stmt with
        | SVarDecl decls ->
            for decl in decls do yield decl.Name
        | SFunctionDecl(name, _) -> yield name
        | SBlock body
        | SLabel(_, body)
        | SWith(_, body) -> for stmt in body do yield! stmtDecls stmt
        | SIf(_, thn, els) ->
            for stmt in thn do yield! stmtDecls stmt
            match els with
            | Some body -> for stmt in body do yield! stmtDecls stmt
            | None -> ()
        | STry(body, catchClause, finallyBody) ->
            for stmt in body do yield! stmtDecls stmt
            match catchClause with
            | Some c ->
                match c.Binding with
                | Some name -> yield name
                | None -> ()
                for stmt in c.Body do yield! stmtDecls stmt
            | None -> ()
            match finallyBody with
            | Some body -> for stmt in body do yield! stmtDecls stmt
            | None -> ()
        | SSwitch(_, cases) ->
            for case in cases do
                for stmt in case.Body do yield! stmtDecls stmt
        | SLoop(_, init, _, _, body) ->
            match init with
            | Some stmt -> yield! stmtDecls stmt
            | None -> ()
            for stmt in body do yield! stmtDecls stmt
        | _ -> ()
    }

let rec private stmtVarDecls (stmt: Stmt) =
    seq {
        match stmt with
        | SVarDecl decls ->
            for decl in decls do
                if decl.Kind = Var then yield decl.Name
        | SBlock body
        | SLabel(_, body)
        | SWith(_, body) -> for stmt in body do yield! stmtVarDecls stmt
        | SIf(_, thn, els) ->
            for stmt in thn do yield! stmtVarDecls stmt
            match els with
            | Some body -> for stmt in body do yield! stmtVarDecls stmt
            | None -> ()
        | STry(body, catchClause, finallyBody) ->
            for stmt in body do yield! stmtVarDecls stmt
            match catchClause with
            | Some c -> for stmt in c.Body do yield! stmtVarDecls stmt
            | None -> ()
            match finallyBody with
            | Some body -> for stmt in body do yield! stmtVarDecls stmt
            | None -> ()
        | SSwitch(_, cases) ->
            for case in cases do
                for stmt in case.Body do yield! stmtVarDecls stmt
        | SLoop(_, init, _, _, body) ->
            match init with
            | Some stmt -> yield! stmtVarDecls stmt
            | None -> ()
            for stmt in body do yield! stmtVarDecls stmt
        | _ -> ()
    }

let private referencedNamesOfFunc (fn: FuncDef) =
    fn.Body |> Seq.collect stmtRefs |> Set.ofSeq

let private tryRestFrameReadIndexExpr expr =
    match expr with
    | ELiteral(LNumber n)
        when not (Double.IsNaN n) &&
             not (Double.IsInfinity n) &&
             n >= 0.0 &&
             n <= 4095.0 &&
             Math.Floor n = n ->
        Some(int n)
    | ELiteral(LString s) ->
        match Int32.TryParse s with
        | true, index when index >= 0 && index <= 4095 -> Some index
        | _ -> None
    | _ -> None

let private computeRestFrameReadNames (fn: FuncDef) =
    match fn.Kind, fn.RestParameter with
    | Ordinary, Some restName ->
        let directAliases =
            fn.Body
            |> Seq.collect (function
                | SVarDecl decls ->
                    decls
                    |> Seq.choose (fun decl ->
                        match decl.Value with
                        | Some(EVar name) when name = restName && decl.Name <> restName -> Some decl.Name
                        | _ -> None)
                | _ -> Seq.empty)
            |> Set.ofSeq

        let candidates = Set.add restName directAliases

        let isAllowedRestRead = function
            | ERead(EVar name, Named "length", false) when Set.contains name candidates -> true
            | ERead(EVar name, Computed keyExpr, false) when Set.contains name candidates ->
                tryRestFrameReadIndexExpr keyExpr |> Option.isSome
            | _ -> false

        let rec mentionsCandidate expr =
            match expr with
            | EVar name -> Set.contains name candidates
            | EFunction _ -> false
            | EObject props ->
                props
                |> List.exists (fun (key, value) ->
                    (match key with Computed keyExpr -> mentionsCandidate keyExpr | _ -> false) ||
                    mentionsCandidate value)
            | EArray items
            | ESequence items -> List.exists mentionsCandidate items
            | ERead(baseExpr, Computed keyExpr, _)
            | EDelete(baseExpr, Computed keyExpr) ->
                mentionsCandidate baseExpr || mentionsCandidate keyExpr
            | ERead(baseExpr, _, _)
            | EDelete(baseExpr, _) -> mentionsCandidate baseExpr
            | EWrite(baseExpr, Computed keyExpr, value, _) ->
                mentionsCandidate baseExpr || mentionsCandidate keyExpr || mentionsCandidate value
            | EWrite(baseExpr, _, value, _) ->
                mentionsCandidate baseExpr || mentionsCandidate value
            | ECall(target, thisArg, args, _, _) ->
                mentionsCandidate target ||
                (thisArg |> Option.exists mentionsCandidate) ||
                List.exists mentionsCandidate args
            | EBuiltinCall(_, args) -> List.exists mentionsCandidate args
            | EAwait(_, inner)
            | EYield(_, Some inner)
            | EYieldStar(_, inner)
            | EUnary(_, inner)
            | ETypeOf inner -> mentionsCandidate inner
            | EBinary(_, a, b)
            | EAssign(a, b)
            | EInstanceOf(a, b)
            | EIn(a, b) -> mentionsCandidate a || mentionsCandidate b
            | EConditional(cond, thn, els) ->
                mentionsCandidate cond || mentionsCandidate thn || mentionsCandidate els
            | ELiteral _
            | EThis
            | EGlobalThis
            | EYield(_, None) -> false

        let rec validateExpr expr =
            if isAllowedRestRead expr then true
            else
                match expr with
                | EVar name -> not (Set.contains name candidates)
                | EFunction _ -> true
                | EObject props ->
                    props
                    |> List.forall (fun (key, value) ->
                        (match key with Computed keyExpr -> validateExpr keyExpr | _ -> true) &&
                        validateExpr value)
                | EArray items
                | ESequence items -> List.forall validateExpr items
                | ERead(baseExpr, Computed keyExpr, _)
                | EDelete(baseExpr, Computed keyExpr) ->
                    validateExpr baseExpr && validateExpr keyExpr
                | ERead(baseExpr, _, _)
                | EDelete(baseExpr, _) -> validateExpr baseExpr
                | EWrite(baseExpr, Computed keyExpr, value, _) ->
                    validateExpr baseExpr && validateExpr keyExpr && validateExpr value
                | EWrite(baseExpr, _, value, _) ->
                    validateExpr baseExpr && validateExpr value
                | ECall(target, thisArg, args, _, _) ->
                    validateExpr target &&
                    (thisArg |> Option.forall validateExpr) &&
                    List.forall validateExpr args
                | EBuiltinCall(_, args) -> List.forall validateExpr args
                | EAwait(_, inner)
                | EYield(_, Some inner)
                | EYieldStar(_, inner)
                | EUnary(_, inner)
                | ETypeOf inner -> validateExpr inner
                | EBinary(_, a, b)
                | EInstanceOf(a, b)
                | EIn(a, b) -> validateExpr a && validateExpr b
                | EAssign(target, value) ->
                    not (mentionsCandidate target) && validateExpr value
                | EConditional(cond, thn, els) ->
                    validateExpr cond && validateExpr thn && validateExpr els
                | ELiteral _
                | EThis
                | EGlobalThis
                | EYield(_, None) -> true

        let validateDecl decl =
            if Set.contains decl.Name candidates then
                match decl.Value with
                | Some(EVar name) when decl.Name <> restName && name = restName -> true
                | _ -> false
            else
                decl.Value |> Option.forall validateExpr

        let rec validateStmt stmt =
            match stmt with
            | SExpr expr
            | SThrow expr
            | SExportDefault expr -> validateExpr expr
            | SReturn value -> value |> Option.forall validateExpr
            | SBlock body
            | SLabel(_, body) -> List.forall validateStmt body
            | SVarDecl decls -> List.forall validateDecl decls
            | SFunctionDecl(name, _) -> not (Set.contains name candidates)
            | SIf(cond, thn, els) ->
                validateExpr cond &&
                List.forall validateStmt thn &&
                (els |> Option.forall (List.forall validateStmt))
            | SBreak _
            | SContinue _
            | SExportNamed _ -> true
            | STry(body, catchClause, finallyBody) ->
                List.forall validateStmt body &&
                (catchClause
                 |> Option.forall (fun catch ->
                     (catch.Binding |> Option.forall (fun name -> not (Set.contains name candidates))) &&
                     List.forall validateStmt catch.Body)) &&
                (finallyBody |> Option.forall (List.forall validateStmt))
            | SSwitch(expr, cases) ->
                validateExpr expr &&
                (cases
                 |> List.forall (fun case ->
                     (case.Test |> Option.forall validateExpr) &&
                     List.forall validateStmt case.Body))
            | SLoop(_, init, cond, step, body) ->
                (init |> Option.forall validateStmt) &&
                (cond |> Option.forall validateExpr) &&
                (step |> Option.forall validateExpr) &&
                List.forall validateStmt body
            | SWith(expr, body) ->
                validateExpr expr && List.forall validateStmt body

        if fn.Body |> List.forall validateStmt then candidates else Set.empty
    | _ -> Set.empty

[<Struct>]
type private FunctionChildRef = {
    DeclName: string option
    Fn: FuncDef
}

let rec private addExprChildRefs (refs: ResizeArray<FunctionChildRef>) (expr: Expr) =
    match expr with
    | EFunction fn ->
        refs.Add { DeclName = None; Fn = fn }
    | EObject props ->
        for key, value in props do
            match key with
            | Computed keyExpr -> addExprChildRefs refs keyExpr
            | _ -> ()
            addExprChildRefs refs value
    | EArray items
    | ESequence items ->
        for item in items do addExprChildRefs refs item
    | ERead(baseExpr, Computed key, _)
    | EDelete(baseExpr, Computed key) ->
        addExprChildRefs refs baseExpr
        addExprChildRefs refs key
    | ERead(baseExpr, _, _)
    | EDelete(baseExpr, _) ->
        addExprChildRefs refs baseExpr
    | EWrite(baseExpr, Computed key, value, _) ->
        addExprChildRefs refs baseExpr
        addExprChildRefs refs key
        addExprChildRefs refs value
    | EWrite(baseExpr, _, value, _) ->
        addExprChildRefs refs baseExpr
        addExprChildRefs refs value
    | ECall(ERead(baseExpr, Computed key, false), Some _, args, Method, _) ->
        addExprChildRefs refs baseExpr
        addExprChildRefs refs key
        for arg in args do addExprChildRefs refs arg
    | ECall(ERead(baseExpr, _, false), Some _, args, Method, _) ->
        addExprChildRefs refs baseExpr
        for arg in args do addExprChildRefs refs arg
    | ECall(target, thisArg, args, _, _) ->
        addExprChildRefs refs target
        match thisArg with
        | Some thisExpr -> addExprChildRefs refs thisExpr
        | None -> ()
        for arg in args do addExprChildRefs refs arg
    | EBuiltinCall(_, args) ->
        for arg in args do addExprChildRefs refs arg
    | EAwait(_, inner)
    | EYield(_, Some inner)
    | EYieldStar(_, inner)
    | EUnary(_, inner)
    | ETypeOf inner ->
        addExprChildRefs refs inner
    | EBinary(_, a, b)
    | EAssign(a, b)
    | EInstanceOf(a, b)
    | EIn(a, b) ->
        addExprChildRefs refs a
        addExprChildRefs refs b
    | EConditional(cond, thn, els) ->
        addExprChildRefs refs cond
        addExprChildRefs refs thn
        addExprChildRefs refs els
    | ELiteral _
    | EVar _
    | EThis
    | EGlobalThis
    | EYield(_, None) -> ()

and private addStmtChildRefs (refs: ResizeArray<FunctionChildRef>) (stmt: Stmt) =
    match stmt with
    | SExpr expr
    | SThrow expr
    | SExportDefault expr ->
        addExprChildRefs refs expr
    | SReturn value ->
        match value with
        | Some expr -> addExprChildRefs refs expr
        | None -> ()
    | SBlock body
    | SLabel(_, body) ->
        for stmt in body do addStmtChildRefs refs stmt
    | SWith(expr, body) ->
        addExprChildRefs refs expr
        for stmt in body do addStmtChildRefs refs stmt
    | SVarDecl decls ->
        for decl in decls do
            match decl.Value with
            | Some expr -> addExprChildRefs refs expr
            | None -> ()
    | SFunctionDecl(name, fn) ->
        refs.Add { DeclName = Some name; Fn = fn }
    | SIf(cond, thn, els) ->
        addExprChildRefs refs cond
        for stmt in thn do addStmtChildRefs refs stmt
        match els with
        | Some body -> for stmt in body do addStmtChildRefs refs stmt
        | None -> ()
    | STry(body, catchClause, finallyBody) ->
        for stmt in body do addStmtChildRefs refs stmt
        match catchClause with
        | Some c -> for stmt in c.Body do addStmtChildRefs refs stmt
        | None -> ()
        match finallyBody with
        | Some body -> for stmt in body do addStmtChildRefs refs stmt
        | None -> ()
    | SSwitch(expr, cases) ->
        addExprChildRefs refs expr
        for case in cases do
            match case.Test with
            | Some test -> addExprChildRefs refs test
            | None -> ()
            for stmt in case.Body do addStmtChildRefs refs stmt
    | SLoop(_, init, cond, step, body) ->
        match init with
        | Some stmt -> addStmtChildRefs refs stmt
        | None -> ()
        match cond with
        | Some expr -> addExprChildRefs refs expr
        | None -> ()
        match step with
        | Some expr -> addExprChildRefs refs expr
        | None -> ()
        for stmt in body do addStmtChildRefs refs stmt
    | SBreak _
    | SContinue _
    | SExportNamed _ -> ()

let private bodyChildRefs (body: Stmt list) =
    let refs = ResizeArray<FunctionChildRef>()
    for stmt in body do
        addStmtChildRefs refs stmt
    refs

let private childFunctionReferencesAny names (body: Stmt list) =
    if Set.isEmpty names then false
    else
        let rec functionReferencesAnyRecursive (fn: FuncDef) =
            let refs = referencedNamesOfFunc fn
            not (Set.isEmpty (Set.intersect names refs)) ||
            (bodyChildRefs fn.Body
             |> Seq.exists (fun child -> functionReferencesAnyRecursive child.Fn))
        body
        |> bodyChildRefs
        |> Seq.exists (fun child -> functionReferencesAnyRecursive child.Fn)

let rec private collectEscapingFunctionRefsExpr (acc: Set<string>) (expr: Expr) =
    match expr with
    | EVar name ->
        Set.add name acc
    | ECall(EVar _, thisArg, args, _, _) ->
        let acc =
            match thisArg with
            | Some expr -> collectEscapingFunctionRefsExpr acc expr
            | None -> acc
        List.fold collectEscapingFunctionRefsExpr acc args
    | EFunction _ ->
        acc
    | EObject props ->
        (acc, props)
        ||> List.fold (fun acc (key, value) ->
            let acc =
                match key with
                | Computed keyExpr -> collectEscapingFunctionRefsExpr acc keyExpr
                | _ -> acc
            collectEscapingFunctionRefsExpr acc value)
    | EArray items
    | ESequence items ->
        List.fold collectEscapingFunctionRefsExpr acc items
    | ERead(baseExpr, Computed key, _)
    | EDelete(baseExpr, Computed key) ->
        collectEscapingFunctionRefsExpr (collectEscapingFunctionRefsExpr acc baseExpr) key
    | ERead(baseExpr, _, _)
    | EDelete(baseExpr, _) ->
        collectEscapingFunctionRefsExpr acc baseExpr
    | EWrite(baseExpr, Computed key, value, _) ->
        collectEscapingFunctionRefsExpr acc baseExpr
        |> fun acc -> collectEscapingFunctionRefsExpr acc key
        |> fun acc -> collectEscapingFunctionRefsExpr acc value
    | EWrite(baseExpr, _, value, _) ->
        collectEscapingFunctionRefsExpr acc baseExpr
        |> fun acc -> collectEscapingFunctionRefsExpr acc value
    | ECall(target, thisArg, args, _, _) ->
        let acc = collectEscapingFunctionRefsExpr acc target
        let acc =
            match thisArg with
            | Some expr -> collectEscapingFunctionRefsExpr acc expr
            | None -> acc
        List.fold collectEscapingFunctionRefsExpr acc args
    | EBuiltinCall(_, args) ->
        List.fold collectEscapingFunctionRefsExpr acc args
    | EAwait(_, inner)
    | EYield(_, Some inner)
    | EYieldStar(_, inner)
    | EUnary(_, inner)
    | ETypeOf inner ->
        collectEscapingFunctionRefsExpr acc inner
    | EBinary(_, a, b)
    | EAssign(a, b)
    | EInstanceOf(a, b)
    | EIn(a, b) ->
        collectEscapingFunctionRefsExpr acc a
        |> fun acc -> collectEscapingFunctionRefsExpr acc b
    | EConditional(cond, thn, els) ->
        collectEscapingFunctionRefsExpr acc cond
        |> fun acc -> collectEscapingFunctionRefsExpr acc thn
        |> fun acc -> collectEscapingFunctionRefsExpr acc els
    | ELiteral _
    | EThis
    | EGlobalThis
    | EYield(_, None) ->
        acc

let rec private collectEscapingFunctionRefsStmt (acc: Set<string>) (stmt: Stmt) =
    match stmt with
    | SExpr expr
    | SThrow expr
    | SExportDefault expr ->
        collectEscapingFunctionRefsExpr acc expr
    | SReturn(Some expr) ->
        collectEscapingFunctionRefsExpr acc expr
    | SVarDecl decls ->
        (acc, decls)
        ||> List.fold (fun acc decl ->
            match decl.Value with
            | Some expr -> collectEscapingFunctionRefsExpr acc expr
            | None -> acc)
    | SBlock body
    | SLabel(_, body) ->
        List.fold collectEscapingFunctionRefsStmt acc body
    | SWith(expr, body) ->
        let acc = collectEscapingFunctionRefsExpr acc expr
        List.fold collectEscapingFunctionRefsStmt acc body
    | SIf(cond, thn, els) ->
        let acc = collectEscapingFunctionRefsExpr acc cond
        let acc = List.fold collectEscapingFunctionRefsStmt acc thn
        els |> Option.map (List.fold collectEscapingFunctionRefsStmt acc) |> Option.defaultValue acc
    | STry(body, catchClause, finallyBody) ->
        let acc = List.fold collectEscapingFunctionRefsStmt acc body
        let acc =
            match catchClause with
            | Some c -> List.fold collectEscapingFunctionRefsStmt acc c.Body
            | None -> acc
        finallyBody |> Option.map (List.fold collectEscapingFunctionRefsStmt acc) |> Option.defaultValue acc
    | SSwitch(expr, cases) ->
        let acc = collectEscapingFunctionRefsExpr acc expr
        (acc, cases)
        ||> List.fold (fun acc case ->
            let acc = case.Test |> Option.map (collectEscapingFunctionRefsExpr acc) |> Option.defaultValue acc
            List.fold collectEscapingFunctionRefsStmt acc case.Body)
    | SLoop(_, init, cond, step, body) ->
        let acc = init |> Option.map (collectEscapingFunctionRefsStmt acc) |> Option.defaultValue acc
        let acc = cond |> Option.map (collectEscapingFunctionRefsExpr acc) |> Option.defaultValue acc
        let acc = step |> Option.map (collectEscapingFunctionRefsExpr acc) |> Option.defaultValue acc
        List.fold collectEscapingFunctionRefsStmt acc body
    | SFunctionDecl _
    | SReturn None
    | SBreak _
    | SContinue _
    | SExportNamed _ ->
        acc

let private collectEscapingFunctionRefs (body: Stmt list) =
    List.fold collectEscapingFunctionRefsStmt Set.empty body

let rec private exprHasChildFunction (expr: Expr) =
    match expr with
    | EFunction _ -> true
    | EObject props ->
        props
        |> List.exists (fun (key, value) ->
            (match key with Computed keyExpr -> exprHasChildFunction keyExpr | _ -> false)
            || exprHasChildFunction value)
    | EArray items
    | ESequence items -> items |> List.exists exprHasChildFunction
    | ERead(baseExpr, Computed key, _)
    | EDelete(baseExpr, Computed key) ->
        exprHasChildFunction baseExpr || exprHasChildFunction key
    | ERead(baseExpr, _, _)
    | EDelete(baseExpr, _) ->
        exprHasChildFunction baseExpr
    | EWrite(baseExpr, Computed key, value, _) ->
        exprHasChildFunction baseExpr || exprHasChildFunction key || exprHasChildFunction value
    | EWrite(baseExpr, _, value, _) ->
        exprHasChildFunction baseExpr || exprHasChildFunction value
    | ECall(ERead(baseExpr, Computed key, false), Some _, args, Method, _) ->
        exprHasChildFunction baseExpr || exprHasChildFunction key || List.exists exprHasChildFunction args
    | ECall(ERead(baseExpr, _, false), Some _, args, Method, _) ->
        exprHasChildFunction baseExpr || List.exists exprHasChildFunction args
    | ECall(target, thisArg, args, _, _) ->
        exprHasChildFunction target
        || (thisArg |> Option.exists exprHasChildFunction)
        || List.exists exprHasChildFunction args
    | EBuiltinCall(_, args) ->
        List.exists exprHasChildFunction args
    | EAwait(_, inner)
    | EYield(_, Some inner)
    | EYieldStar(_, inner)
    | EUnary(_, inner)
    | ETypeOf inner ->
        exprHasChildFunction inner
    | EBinary(_, a, b)
    | EAssign(a, b)
    | EInstanceOf(a, b)
    | EIn(a, b) ->
        exprHasChildFunction a || exprHasChildFunction b
    | EConditional(cond, thn, els) ->
        exprHasChildFunction cond || exprHasChildFunction thn || exprHasChildFunction els
    | ELiteral _
    | EVar _
    | EThis
    | EGlobalThis
    | EYield(_, None) -> false

let rec private stmtHasChildFunction (stmt: Stmt) =
    match stmt with
    | SExpr expr
    | SThrow expr
    | SExportDefault expr ->
        exprHasChildFunction expr
    | SReturn value ->
        value |> Option.exists exprHasChildFunction
    | SBlock body
    | SLabel(_, body) ->
        List.exists stmtHasChildFunction body
    | SWith(expr, body) ->
        exprHasChildFunction expr || List.exists stmtHasChildFunction body
    | SVarDecl decls ->
        decls |> List.exists (fun decl -> decl.Value |> Option.exists exprHasChildFunction)
    | SFunctionDecl _ -> true
    | SIf(cond, thn, els) ->
        exprHasChildFunction cond
        || List.exists stmtHasChildFunction thn
        || (els |> Option.exists (List.exists stmtHasChildFunction))
    | STry(body, catchClause, finallyBody) ->
        List.exists stmtHasChildFunction body
        || (catchClause |> Option.exists (fun c -> List.exists stmtHasChildFunction c.Body))
        || (finallyBody |> Option.exists (List.exists stmtHasChildFunction))
    | SSwitch(expr, cases) ->
        exprHasChildFunction expr
        || (cases |> List.exists (fun case ->
            (case.Test |> Option.exists exprHasChildFunction)
            || List.exists stmtHasChildFunction case.Body))
    | SLoop(_, init, cond, step, body) ->
        (init |> Option.exists stmtHasChildFunction)
        || (cond |> Option.exists exprHasChildFunction)
        || (step |> Option.exists exprHasChildFunction)
        || List.exists stmtHasChildFunction body
    | SBreak _
    | SContinue _
    | SExportNamed _ -> false

let private hoistedFunctionDecls (body: Stmt list) =
    let children = bodyChildRefs body
    let hoisted = ResizeArray()
    for childIndex = 0 to children.Count - 1 do
        let child = children.[childIndex]
        match child.DeclName with
        | Some name -> hoisted.Add(name, child.Fn, childIndex)
        | None -> ()
    List.ofSeq hoisted

let private newNameHashSet () =
    HashSet<string>(StringComparer.Ordinal)

let private emptyNameHashSet () =
    newNameHashSet()

let private differenceNameHashSet (left: HashSet<string>) (right: HashSet<string>) =
    let result = HashSet<string>(left, StringComparer.Ordinal)
    result.ExceptWith(right)
    result

let rec private collectLayoutExprInfo
    (childFns: ResizeArray<FuncDef>)
    (refs: HashSet<string>)
    (expr: Expr)
    =
    match expr with
    | EVar name ->
        refs.Add name |> ignore
    | EObject props ->
        for key, value in props do
            match key with
            | Computed keyExpr -> collectLayoutExprInfo childFns refs keyExpr
            | _ -> ()
            collectLayoutExprInfo childFns refs value
    | EArray items
    | ESequence items ->
        for item in items do collectLayoutExprInfo childFns refs item
    | EFunction fn ->
        childFns.Add fn
    | ERead(baseExpr, Computed key, _)
    | EDelete(baseExpr, Computed key) ->
        collectLayoutExprInfo childFns refs baseExpr
        collectLayoutExprInfo childFns refs key
    | ERead(baseExpr, _, _)
    | EDelete(baseExpr, _) ->
        collectLayoutExprInfo childFns refs baseExpr
    | EWrite(baseExpr, Computed key, value, _) ->
        collectLayoutExprInfo childFns refs baseExpr
        collectLayoutExprInfo childFns refs key
        collectLayoutExprInfo childFns refs value
    | EWrite(baseExpr, _, value, _) ->
        collectLayoutExprInfo childFns refs baseExpr
        collectLayoutExprInfo childFns refs value
    | ECall(ERead(baseExpr, Computed key, false), Some _, args, Method, _) ->
        collectLayoutExprInfo childFns refs baseExpr
        collectLayoutExprInfo childFns refs key
        for arg in args do collectLayoutExprInfo childFns refs arg
    | ECall(ERead(baseExpr, _, false), Some _, args, Method, _) ->
        collectLayoutExprInfo childFns refs baseExpr
        for arg in args do collectLayoutExprInfo childFns refs arg
    | ECall(target, thisArg, args, _, _) ->
        collectLayoutExprInfo childFns refs target
        match thisArg with
        | Some thisExpr -> collectLayoutExprInfo childFns refs thisExpr
        | None -> ()
        for arg in args do collectLayoutExprInfo childFns refs arg
    | EBuiltinCall(_, args) ->
        for arg in args do collectLayoutExprInfo childFns refs arg
    | EAwait(_, inner)
    | EYield(_, Some inner)
    | EYieldStar(_, inner)
    | EUnary(_, inner)
    | ETypeOf inner ->
        collectLayoutExprInfo childFns refs inner
    | EBinary(_, a, b)
    | EAssign(a, b)
    | EInstanceOf(a, b)
    | EIn(a, b) ->
        collectLayoutExprInfo childFns refs a
        collectLayoutExprInfo childFns refs b
    | EConditional(cond, thn, els) ->
        collectLayoutExprInfo childFns refs cond
        collectLayoutExprInfo childFns refs thn
        collectLayoutExprInfo childFns refs els
    | ELiteral _
    | EThis
    | EGlobalThis
    | EYield(_, None) -> ()

and private collectLayoutStmtInfo
    (childFns: ResizeArray<FuncDef>)
    (refs: HashSet<string>)
    (stmt: Stmt)
    =
    match stmt with
    | SExpr expr
    | SThrow expr
    | SExportDefault expr ->
        collectLayoutExprInfo childFns refs expr
    | SReturn value ->
        match value with
        | Some expr -> collectLayoutExprInfo childFns refs expr
        | None -> ()
    | SBlock body
    | SLabel(_, body) ->
        for stmt in body do collectLayoutStmtInfo childFns refs stmt
    | SWith(expr, body) ->
        collectLayoutExprInfo childFns refs expr
        for stmt in body do collectLayoutStmtInfo childFns refs stmt
    | SVarDecl decls ->
        for decl in decls do
            match decl.Value with
            | Some expr -> collectLayoutExprInfo childFns refs expr
            | None -> ()
    | SFunctionDecl(_, fn) ->
        childFns.Add fn
    | SIf(cond, thn, els) ->
        collectLayoutExprInfo childFns refs cond
        for stmt in thn do collectLayoutStmtInfo childFns refs stmt
        match els with
        | Some body -> for stmt in body do collectLayoutStmtInfo childFns refs stmt
        | None -> ()
    | STry(body, catchClause, finallyBody) ->
        for stmt in body do collectLayoutStmtInfo childFns refs stmt
        match catchClause with
        | Some c -> for stmt in c.Body do collectLayoutStmtInfo childFns refs stmt
        | None -> ()
        match finallyBody with
        | Some body -> for stmt in body do collectLayoutStmtInfo childFns refs stmt
        | None -> ()
    | SSwitch(expr, cases) ->
        collectLayoutExprInfo childFns refs expr
        for case in cases do
            match case.Test with
            | Some test -> collectLayoutExprInfo childFns refs test
            | None -> ()
            for stmt in case.Body do collectLayoutStmtInfo childFns refs stmt
    | SLoop(_, init, cond, step, body) ->
        match init with
        | Some stmt -> collectLayoutStmtInfo childFns refs stmt
        | None -> ()
        match cond with
        | Some expr -> collectLayoutExprInfo childFns refs expr
        | None -> ()
        match step with
        | Some expr -> collectLayoutExprInfo childFns refs expr
        | None -> ()
        for stmt in body do collectLayoutStmtInfo childFns refs stmt
    | SBreak _
    | SContinue _
    | SExportNamed _ -> ()

let private collectLayoutBodyInfo (body: Stmt list) =
    let childFns = ResizeArray<FuncDef>()
    let refs = newNameHashSet()
    for stmt in body do
        collectLayoutStmtInfo childFns refs stmt
    childFns.ToArray(), refs

let rec private collectDeclsInto (decls: HashSet<string>) (stmt: Stmt) =
    match stmt with
    | SVarDecl vars ->
        for decl in vars do decls.Add decl.Name |> ignore
    | SFunctionDecl(name, _) ->
        decls.Add name |> ignore
    | SBlock body
    | SLabel(_, body)
    | SWith(_, body) ->
        for stmt in body do collectDeclsInto decls stmt
    | SIf(_, thn, els) ->
        for stmt in thn do collectDeclsInto decls stmt
        match els with
        | Some body -> for stmt in body do collectDeclsInto decls stmt
        | None -> ()
    | STry(body, catchClause, finallyBody) ->
        for stmt in body do collectDeclsInto decls stmt
        match catchClause with
        | Some c ->
            match c.Binding with
            | Some name -> decls.Add name |> ignore
            | None -> ()
            for stmt in c.Body do collectDeclsInto decls stmt
        | None -> ()
        match finallyBody with
        | Some body -> for stmt in body do collectDeclsInto decls stmt
        | None -> ()
    | SSwitch(_, cases) ->
        for case in cases do
            for stmt in case.Body do collectDeclsInto decls stmt
    | SLoop(_, init, _, _, body) ->
        match init with
        | Some stmt -> collectDeclsInto decls stmt
        | None -> ()
        for stmt in body do collectDeclsInto decls stmt
    | _ -> ()

/// The same names `collectDeclsInto` collects, in JsIR declaration order.
/// Frame slot order comes from the IR; nothing sorts or prefix-matches names.
let rec private collectDeclOrderInto (order: ResizeArray<string>) (seen: HashSet<string>) (stmt: Stmt) =
    let add (name: string) =
        if seen.Add name then order.Add name
    match stmt with
    | SVarDecl vars ->
        for decl in vars do add decl.Name
    | SFunctionDecl(name, _) ->
        add name
    | SBlock body
    | SLabel(_, body)
    | SWith(_, body) ->
        for stmt in body do collectDeclOrderInto order seen stmt
    | SIf(_, thn, els) ->
        for stmt in thn do collectDeclOrderInto order seen stmt
        match els with
        | Some body -> for stmt in body do collectDeclOrderInto order seen stmt
        | None -> ()
    | STry(body, catchClause, finallyBody) ->
        for stmt in body do collectDeclOrderInto order seen stmt
        match catchClause with
        | Some c ->
            match c.Binding with
            | Some name -> add name
            | None -> ()
            for stmt in c.Body do collectDeclOrderInto order seen stmt
        | None -> ()
        match finallyBody with
        | Some body -> for stmt in body do collectDeclOrderInto order seen stmt
        | None -> ()
    | SSwitch(_, cases) ->
        for case in cases do
            for stmt in case.Body do collectDeclOrderInto order seen stmt
    | SLoop(_, init, _, _, body) ->
        match init with
        | Some stmt -> collectDeclOrderInto order seen stmt
        | None -> ()
        for stmt in body do collectDeclOrderInto order seen stmt
    | _ -> ()

let rec private collectVarDeclsInto (decls: HashSet<string>) (stmt: Stmt) =
    match stmt with
    | SVarDecl vars ->
        for decl in vars do
            if decl.Kind = Var then decls.Add decl.Name |> ignore
    | SBlock body
    | SLabel(_, body)
    | SWith(_, body) ->
        for stmt in body do collectVarDeclsInto decls stmt
    | SIf(_, thn, els) ->
        for stmt in thn do collectVarDeclsInto decls stmt
        match els with
        | Some body -> for stmt in body do collectVarDeclsInto decls stmt
        | None -> ()
    | STry(body, catchClause, finallyBody) ->
        for stmt in body do collectVarDeclsInto decls stmt
        match catchClause with
        | Some c -> for stmt in c.Body do collectVarDeclsInto decls stmt
        | None -> ()
        match finallyBody with
        | Some body -> for stmt in body do collectVarDeclsInto decls stmt
        | None -> ()
    | SSwitch(_, cases) ->
        for case in cases do
            for stmt in case.Body do collectVarDeclsInto decls stmt
    | SLoop(_, init, _, _, body) ->
        match init with
        | Some stmt -> collectVarDeclsInto decls stmt
        | None -> ()
        for stmt in body do collectVarDeclsInto decls stmt
    | _ -> ()

let private collectBodyDecls (body: Stmt list) =
    let decls = newNameHashSet()
    for stmt in body do collectDeclsInto decls stmt
    decls

let private collectBodyVarDecls (body: Stmt list) =
    let decls = newNameHashSet()
    for stmt in body do collectVarDeclsInto decls stmt
    decls

let private localNamesOfFuncFast (fn: FuncDef) =
    let locals = newNameHashSet()
    match fn.SelfBinding with
    | Some name -> locals.Add name |> ignore
    | None -> ()
    for name in fn.Parameters do locals.Add name |> ignore
    match fn.RestParameter with
    | Some name -> locals.Add name |> ignore
    | None -> ()
    for stmt in fn.Body do collectDeclsInto locals stmt
    locals

type private RawFunctionLayout = {
    Id: int
    Fn: FuncDef option
    Locals: HashSet<string>
    DirectRefs: HashSet<string>
    UpwardRefs: HashSet<string>
    CapturedLocals: HashSet<string>
    Children: RawFunctionLayout array
}

let private analyzeFunctionTree (nextId: int ref) (locals: HashSet<string>) (body: Stmt list) =
    let rec analyze hasParent fnOpt locals body =
        let id = nextId.Value
        nextId.Value <- nextId.Value + 1
        let childFns, directRefs =
            let childFns, directRefs = collectLayoutBodyInfo body
            if not hasParent && childFns.Length = 0 then [||], emptyNameHashSet() else childFns, directRefs
        let children = childFns |> Array.map (fun fn -> analyze true (Some fn) (localNamesOfFuncFast fn) fn.Body)
        let localLookup = locals
        let childUpward = newNameHashSet()
        let capturedLocals = newNameHashSet()
        for child in children do
            for name in child.UpwardRefs do
                childUpward.Add name |> ignore
                if localLookup.Contains name then capturedLocals.Add name |> ignore
        let upwardRefs = newNameHashSet()
        for name in directRefs do
            if not (localLookup.Contains name) then upwardRefs.Add name |> ignore
        for name in childUpward do
            if not (localLookup.Contains name) then upwardRefs.Add name |> ignore
        {
            Id = id
            Fn = fnOpt
            Locals = locals
            DirectRefs = directRefs
            UpwardRefs = upwardRefs
            CapturedLocals = capturedLocals
            Children = children
        }
    analyze false None locals body

let private buildFunctionLayouts rootRaw =
    let rec build (ancestors: System.Collections.Generic.Dictionary<string, int> list) (raw: RawFunctionLayout) =
        let envSlots = System.Collections.Generic.Dictionary<string, int>(StringComparer.Ordinal)
        raw.CapturedLocals |> Seq.iteri (fun i name -> envSlots.[name] <- i)
        let resolve name =
            if raw.Locals.Contains name then
                match envSlots.TryGetValue name with
                | true, slot -> LocalEnv slot
                | false, _ -> StackLocal
            else
                let rec find depth (envs: System.Collections.Generic.Dictionary<string, int> list) =
                    match envs with
                    | [] -> Global
                    | env :: rest ->
                        match env.TryGetValue name with
                        | true, slot -> ParentEnv(depth, slot)
                        | false, _ -> find (depth + 1) rest
                let firstParentDepth = if raw.CapturedLocals.Count > 0 then 1 else 0
                find firstParentDepth ancestors
        let bindings = System.Collections.Generic.Dictionary<string, BindingRef>(StringComparer.Ordinal)
        raw.DirectRefs |> Seq.iter (fun name -> bindings.[name] <- resolve name)
        // Only functions that actually allocate an environment object appear
        // in the runtime parent-env chain. No-env intermediate functions pass
        // their current env pointer straight through to child closures, so
        // counting an empty layout here shifts captured parent bindings by one
        // depth and breaks nested callbacks.
        let childAncestors =
            if envSlots.Count > 0 then envSlots :: ancestors else ancestors
        let children = raw.Children |> Array.map (build childAncestors)
        let childByFunction = System.Collections.Generic.Dictionary<FuncDef, FunctionLayout>(HashIdentity.Reference)
        raw.Children
        |> Array.iteri (fun i rawChild ->
            match rawChild.Fn with
            | Some fn -> childByFunction.[fn] <- children.[i]
            | None -> ())
        {
            Id = raw.Id
            Locals = raw.Locals
            CapturedLocals = raw.CapturedLocals
            EnvSlots = envSlots
            Bindings = bindings
            Children = children
            ChildByFunction = childByFunction
            NeedsEnv = envSlots.Count > 0
        }
    build [] rootRaw

let private analyzeProgram (program: Program) =
    let nextId = ref 0
    let rootDecls = collectBodyDecls program.Body
    let rootGlobalVars =
        match program.Kind with
        | Script -> collectBodyVarDecls program.Body
        | Module -> emptyNameHashSet()
    let rootLocals = differenceNameHashSet rootDecls rootGlobalVars
    let raw = analyzeFunctionTree nextId rootLocals program.Body
    buildFunctionLayouts raw

let rec private exprValueStackSlots (expr: Expr) =
    let cumulativeMax initial items =
        let mutable maxSlots = initial
        let mutable i = 0
        for item in items do
            let slots = initial + i + exprValueStackSlots item
            if slots > maxSlots then maxSlots <- slots
            i <- i + 1
        maxSlots
    match expr with
    | ELiteral _
    | EVar _
    | EThis
    | EGlobalThis
    | EFunction _ -> 1
    | ESequence items ->
        match items with
        | [] -> 1
        | _ ->
            let mutable maxSlots = 1
            for item in items do
                let slots = exprValueStackSlots item
                if slots > maxSlots then maxSlots <- slots
            maxSlots
    | EObject props ->
        match tryStaticObjectLiteralNames props with
        | Some _ ->
            let mutable maxSlots = 1
            let mutable i = 0
            for _, value in props do
                let slots = i + exprValueStackSlots value
                if slots > maxSlots then maxSlots <- slots
                i <- i + 1
            maxSlots
        | None ->
            let mutable maxSlots = 1
            for key, value in props do
                let slots =
                    match key with
                    | Computed keyExpr -> max (2 + exprValueStackSlots keyExpr) (3 + exprValueStackSlots value)
                    | _ -> 2 + exprValueStackSlots value
                if slots > maxSlots then maxSlots <- slots
            maxSlots
    | EArray items ->
        max 1 (cumulativeMax 0 items)
    | ERead(baseExpr, Computed key, _) ->
        max (exprValueStackSlots baseExpr) (1 + exprValueStackSlots key)
    | ERead(baseExpr, _, _) ->
        exprValueStackSlots baseExpr
    | EWrite(baseExpr, Computed key, value, _) ->
        max (exprValueStackSlots baseExpr) (max (1 + exprValueStackSlots key) (2 + exprValueStackSlots value))
    | EWrite(baseExpr, _, value, _) ->
        max (exprValueStackSlots baseExpr) (1 + exprValueStackSlots value)
    | EDelete(baseExpr, Computed key) ->
        max (exprValueStackSlots baseExpr) (1 + exprValueStackSlots key)
    | EDelete(baseExpr, _) ->
        exprValueStackSlots baseExpr
    | ECall(ERead(baseExpr, key, false), Some _, args, Method, _) ->
        let readMax =
            match key with
            | Computed keyExpr -> max (exprValueStackSlots baseExpr) (2 + exprValueStackSlots keyExpr)
            | _ -> max (exprValueStackSlots baseExpr) 2
        max readMax (cumulativeMax 2 args)
    | ECall(target, thisArg, args, _, _) ->
        let targetMax = exprValueStackSlots target
        let thisMax =
            match thisArg with
            | Some thisExpr -> 1 + exprValueStackSlots thisExpr
            | None -> 2
        max (max targetMax thisMax) (cumulativeMax 2 args)
    | EBuiltinCall(_, args) ->
        max 1 (cumulativeMax 0 args)
    | EUnary(_, inner)
    | ETypeOf inner ->
        exprValueStackSlots inner
    | EAwait(_, inner) ->
        // As for a yield: the suspend passes (activation, site, operand) to the save builtin.
        3 + exprValueStackSlots inner
    | EYieldStar(_, inner) ->
        // delegateBegin(iterable) is a call with the operand as its argument;
        // delegateStep(record, activation) and the suspend need 4 slots.
        max 4 (2 + exprValueStackSlots inner)
    | EYield(_, inner) ->
        // The suspend passes (activation, site, operand) to the save builtin on the eval stack.
        3 + (inner |> Option.map exprValueStackSlots |> Option.defaultValue 1)
    | EBinary((Js.Lang.Ast.And | Js.Lang.Ast.Or | Js.Lang.Ast.NullCoalesce), a, b) ->
        max (exprValueStackSlots a) (exprValueStackSlots b)
    | EBinary(_, a, b)
    | EAssign(a, b)
    | EInstanceOf(a, b)
    | EIn(a, b) ->
        max (exprValueStackSlots a) (1 + exprValueStackSlots b)
    | EConditional(cond, thn, els) ->
        max (exprValueStackSlots cond) (max (exprValueStackSlots thn) (exprValueStackSlots els))

and private stmtValueStackSlots (stmt: Stmt) =
    match stmt with
    | SExpr expr
    | SThrow expr
    | SExportDefault expr ->
        exprValueStackSlots expr
    | SReturn value ->
        value |> Option.map exprValueStackSlots |> Option.defaultValue 1
    | SVarDecl decls ->
        let mutable maxSlots = 1
        for decl in decls do
            match decl.Value with
            | Some expr ->
                let slots = exprValueStackSlots expr
                if slots > maxSlots then maxSlots <- slots
            | None -> ()
        maxSlots
    | SBlock body
    | SLabel(_, body) ->
        stmtListValueStackSlots body
    | SWith(expr, body) ->
        max (exprValueStackSlots expr) (stmtListValueStackSlots body)
    | SIf(cond, thn, els) ->
        max (exprValueStackSlots cond)
            (max (stmtListValueStackSlots thn) (els |> Option.map stmtListValueStackSlots |> Option.defaultValue 1))
    | STry(body, catchClause, finallyBody) ->
        max (stmtListValueStackSlots body)
            (max
                (catchClause |> Option.map (fun c -> max 1 (stmtListValueStackSlots c.Body)) |> Option.defaultValue 1)
                (finallyBody |> Option.map stmtListValueStackSlots |> Option.defaultValue 1))
    | SSwitch(expr, cases) ->
        let mutable caseMax = 1
        for c in cases do
            let testSlots = c.Test |> Option.map (fun test -> 1 + exprValueStackSlots test) |> Option.defaultValue 1
            let bodySlots = stmtListValueStackSlots c.Body
            let slots = max testSlots bodySlots
            if slots > caseMax then caseMax <- slots
        max (exprValueStackSlots expr) caseMax
    | SLoop(kind, init, cond, step, body) ->
        let initSlots = init |> Option.map stmtValueStackSlots |> Option.defaultValue 1
        let condSlots = cond |> Option.map exprValueStackSlots |> Option.defaultValue 1
        // for-of: forofOpen(source) is a call with the source as its argument;
        // forofNext(record, index) / forofClose(record, flag) need 4 slots.
        let condSlots = if kind = ForOf then max 4 (2 + condSlots) else condSlots
        let stepSlots = step |> Option.map exprValueStackSlots |> Option.defaultValue 1
        max initSlots (max condSlots (max stepSlots (stmtListValueStackSlots body)))
    | SFunctionDecl _
    | SBreak _
    | SContinue _
    | SExportNamed _ -> 1

and private stmtListValueStackSlots (stmts: Stmt list) =
    let mutable maxSlots = 1
    for stmt in stmts do
        let slots = stmtValueStackSlots stmt
        if slots > maxSlots then maxSlots <- slots
    maxSlots

let private taggedLiteralBits = function
    | LUndefined -> Some(int64 Js.Value.Tagged.jsUndefined)
    | LNull -> Some(int64 Js.Value.Tagged.jsNull)
    | LBool value -> Some(int64 (Js.Value.Tagged.mkBool value))
    | LNumber n when Double.IsFinite n && Math.Truncate n = n && n >= -268435456.0 && n <= 268435455.0 ->
        Some(int64 (Js.Value.Tagged.mkSmi (int32 n)))
    | _ -> None

let private getNameSymbol (value: string) =
    // Keep the diagnostics hash table warm even when this name is used by a
    // non-IC property path.
    Js.Runtime.StructuredClone.registerPropertyName value
    Js.Runtime.NameSymbols.internName value

let private getPropertyNameOffset (value: string) =
    int64 (Js.Runtime.NameSymbols.stringBits (getNameSymbol value))

let private getInternedStringBits (value: string) =
    getPropertyNameOffset value

let private emitTypeErrorDiagFromICSlot (buf: CodeBuffer) (reason: int64) =
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.R9 (sbyte Js.Runtime.Context.ICDataPropHashOffset))
    buf.Emit(X64.movImm64 Reg.RDX Js.IR.LowCodeGen.typeErrorDiagPropHashAddr)
    buf.Emit(movMemReg Reg.RDX Reg.RCX)
    buf.Emit(X64.movImm64 Reg.RDX Js.IR.LowCodeGen.typeErrorDiagReasonAddr)
    buf.Emit(X64.movImm64 Reg.RCX (uint64 reason))
    buf.Emit(movMemReg Reg.RDX Reg.RCX)
    buf.Emit(X64.movImm64 Reg.RDX Js.IR.LowCodeGen.typeErrorDiagAuxAddr)
    buf.Emit(movMemReg Reg.RDX Reg.RDI)
    buf.Emit(X64.movImm64 Reg.RDX Js.IR.LowCodeGen.typeErrorDiagCallSiteAddr)
    buf.Emit(X64.xorRegReg Reg.RCX Reg.RCX)
    buf.Emit(movMemReg Reg.RDX Reg.RCX)

let private emitTypeErrorDiagFromNameEntry (buf: CodeBuffer) (reason: int64) =
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.R11 (sbyte nameEntryHashOffset))
    buf.Emit(X64.movImm64 Reg.RDX Js.IR.LowCodeGen.typeErrorDiagPropHashAddr)
    buf.Emit(movMemReg Reg.RDX Reg.RCX)
    buf.Emit(X64.movImm64 Reg.RDX Js.IR.LowCodeGen.typeErrorDiagReasonAddr)
    buf.Emit(X64.movImm64 Reg.RCX (uint64 reason))
    buf.Emit(movMemReg Reg.RDX Reg.RCX)
    buf.Emit(X64.movImm64 Reg.RDX Js.IR.LowCodeGen.typeErrorDiagAuxAddr)
    buf.Emit(movMemReg Reg.RDX Reg.RDI)
    buf.Emit(X64.movImm64 Reg.RDX Js.IR.LowCodeGen.typeErrorDiagCallSiteAddr)
    buf.Emit(X64.xorRegReg Reg.RCX Reg.RCX)
    buf.Emit(movMemReg Reg.RDX Reg.RCX)

/// Global binding ICs are keyed by name because every site reads from the same
/// global object. Ordinary property ICs are allocated per emitted site below;
/// sharing one slot for all `obj.x` sites makes unrelated receiver shapes evict
/// each other.
let private globalICSlotByName =
    System.Collections.Generic.Dictionary<string, int64>(StringComparer.Ordinal)

let private allNamedICSlots = ResizeArray<int64>()

let private writeNamedICMetadata (name: string) (addr: int64) =
    let propHash = Js.Runtime.Builtins.hashPropertyName name
    let nameStr = getPropertyNameOffset name
    Marshal.WriteInt32(nativeint addr + nativeint Js.Runtime.Context.ICDataNameStrOffset, int32 nameStr)
    Marshal.WriteInt32(nativeint addr + nativeint Js.Runtime.Context.ICDataNameMagicOffset, 0x344E4943)
    Marshal.WriteInt64(nativeint addr + nativeint Js.Runtime.Context.ICDataPropHashOffset, propHash)

let private allocNamedICSlot (name: string) : int64 =
    let addr = int64 (Js.Compile.IcSlots.allocICSlot())
    writeNamedICMetadata name addr
    allNamedICSlots.Add addr
    addr

/// Get or allocate the shared global-binding IC slot. Pre-loads metadata in
/// the arena tail; the 72-byte PolyICData payload stays available for cache
/// entries and can be invalidated without losing the stable property identity.
let private getOrAllocGlobalICSlot (name: string) : int64 =
    let writeMetadata (addr: int64) =
        writeNamedICMetadata name addr
    match globalICSlotByName.TryGetValue name with
    | true, addr ->
        writeMetadata addr
        addr
    | _ ->
        let addr = int64 (Js.Compile.IcSlots.allocICSlot())
        writeMetadata addr
        allNamedICSlots.Add addr
        globalICSlotByName.[name] <- addr
        addr

/// Allocate one named property IC slot for this emitted read/write/method
/// site. The runtime payload remains monomorphic, but the monomorphism is now
/// local to the call site instead of global to the property name.
let private allocNamedReadICSlot (name: string) : int64 =
    allocNamedICSlot name

let private allocNamedWriteICSlot (name: string) : int64 =
    let addr = allocNamedICSlot name
    Marshal.WriteInt32(nativeint addr + 0n, 0)
    Marshal.WriteInt32(nativeint addr + 4n, 0)
    if System.Environment.GetEnvironmentVariable("JS_IC_SLOT_TRACE") = "1" then
        eprintfn "[ic-slot-write] name=%s addr=%x arenaBase=%x ctxICDataBase=%x slotCount=%d"
            name addr (Js.Compile.IcSlots.getICDataBase())
            (Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.ICDataBase))
            (Js.Compile.IcSlots.getICSlotCount())
    addr

let private allocDynamicReadICSlot () : int64 =
    let addr = int64 (Js.Compile.IcSlots.allocICSlot())
    allNamedICSlots.Add addr
    addr

let private allocDynamicWriteICSlot () : int64 =
    let addr = int64 (Js.Compile.IcSlots.allocICSlot())
    allNamedICSlots.Add addr
    addr

/// Invalidate all monomorphic IC slots — called when the world is reset
/// (JS_RUNTEST_RESET_WORLD, navigation) since shape IDs get re-used and a
/// cached shape ID from the previous world can spuriously match a different
/// shape in the new one.  Poisons each slot's ShapeId field with the
/// 0xDEADBEEF sentinel and clears ProtoValidity while preserving the arena-tail
/// metadata used to recover the property key on slow path.
let invalidateAllICSlots () =
    for slotAddr in allNamedICSlots do
        let addr = nativeint slotAddr
        Marshal.WriteInt32(addr + 0n, 0)
        Marshal.WriteInt32(addr + 4n, 0)
        for entryOffset in [ 8n; 24n; 40n; 56n ] do
            Marshal.WriteInt64(addr + entryOffset, 0xDEADBEEFL)
            Marshal.WriteInt32(addr + entryOffset + 8n, 0)
            Marshal.WriteInt32(addr + entryOffset + 12n, 0)
    // The global read stub cache keys on (shapeId, validity-cell idx), both of
    // which are reused after a world reset, so it must be emptied here alongside
    // the per-site IC arena.
    Js.Runtime.Builtins.clearGlobalReadStubCache()

let resetProcessLocalCachesForTesting () =
    pendingLazyFunctions.Clear()
    builtinAddrCache.Clear()
    binaryWordAddrCache.Clear()
    unaryWordAddrCache.Clear()
    nullaryWordAddrCache.Clear()
    binaryCachedWordAddrCache.Clear()
    unaryCachedWordAddrCache.Clear()
    typeofCompareWordAddrCache.Clear()
    stackCacheWordAddrCache.Clear()
    rootDispTableCache.Clear()
    globalICSlotByName.Clear()
    allNamedICSlots.Clear()
    wordPushI64Addr <- 0L
    wordPushI32Addr <- 0L
    wordPushUndefinedAddr <- 0L
    wordPushGlobalThisAddr <- 0L
    wordPushThisAddr <- 0L
    wordLoadLocalAddr <- 0L
    wordLoadEnvSlotAddr <- 0L
    wordStoreLocalAddr <- 0L
    wordStoreLocalPopAddr <- 0L
    wordInitLocalUndefinedAddr <- 0L
    wordDupAddr <- 0L
    wordDropAddr <- 0L
    wordDropPushUndefinedAddr <- 0L
    wordResultAddr <- 0L
    wordBuiltinCall1RaxAddr <- 0L
    wordBuiltinCall2RdiRsiAddr <- 0L
    wordBuiltinCall3RdiRsiRdxAddr <- 0L
    wordBuiltinCall4RdiRsiRdxRcxAddr <- 0L
    wordUnsupportedAddr <- 0L
    wordJumpAddr <- 0L
    wordJumpIfFalseAddr <- 0L
    wordAndKeepFalseAddr <- 0L
    wordOrKeepTrueAddr <- 0L
    wordNullishKeepAddr <- 0L
    wordSemanticUnaryAddr <- 0L
    wordSemanticBinaryFallbackAddr <- 0L
    wordSemanticReadAddr <- 0L
    wordSemanticWriteAddr <- 0L
    wordSemanticWriteICAddr <- 0L
    wordSemanticNamedReadAddr <- 0L
    wordSemanticNamedReadICAddr <- 0L
    wordSemanticNamedWriteICAddr <- 0L
    wordMethodNamedReadAddr <- 0L
    wordMethodNamedReadICAddr <- 0L
    wordMethodValueReadAddr <- 0L
    wordGlobalBindingReadAddr <- 0L
    wordGlobalBindingReadICAddr <- 0L
    wordGlobalBindingTypeofReadICAddr <- 0L
    wordGlobalVarDeclareAddr <- 0L
    wordSemanticNamedWriteAddr <- 0L
    wordSemanticGlobalNamedWriteAddr <- 0L
    wordSemanticGlobalNamedWriteICAddr <- 0L
    wordSemanticCallAddr <- 0L
    wordRecordCallSiteAddr <- 0L
    wordCallFromStackAddr <- 0L
    wordCallNoThisFromStackAddr <- 0L
    wordConstructNoThisFromStackAddr <- 0L
    wordSemanticObjectAddr <- 0L
    wordSemanticArrayAddr <- 0L
    wordArrayFromStackAddr <- 0L
    wordObjectLiteralStaticAddr <- 0L
    wordSemanticObjectSetAddr <- 0L
    wordSemanticArrayPushAddr <- 0L
    wordFunctionObjectAddr <- 0L
    wordSemanticFunctionAddr <- 0L
    wordSemanticThrowAddr <- 0L
    wordForInKeysAddr <- 0L
    wordPropertyDeleteKeyAddr <- 0L
    wordDeleteByValueKeyAddr <- 0L
    wordAddAddr <- 0L
    wordTypeofAddr <- 0L
    wordPushNumberAddr <- 0L
    wordForceMinorGcAddr <- 0L
    wordRestoreSuspendFrameAddr <- 0L
    wordObjectGetOwnPropertyDescriptorAddr <- 0L

let builtinCall4WordAddressForTesting () =
    wordBuiltinCall4RdiRsiRdxRcxAddr

let private getBuiltinAddr (name: string) =
    match builtinAddrCache.TryGetValue name with
    | true, addr -> addr
    | _ ->
        let addr = Js.Runtime.BuiltinRegistry.getAddress name
        builtinAddrCache.[name] <- addr
        addr

let private alignAssertEnabled =
    System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_ALIGN_ASSERT") = "1"

/// Emit a runtime assertion that RSP & 0xF == 0 (SysV-correct pre-CALL).
/// On mismatch: trap with INT3 so lldb stops at the actual misaligned site.
/// 9 bytes total: test esp,0xf (6) + jz +1 (2) + int3 (1).
let private emitAlignAssert (buf: CodeBuffer) =
    if alignAssertEnabled then
        // test esp, 0xf  →  F7 C4 0F 00 00 00
        buf.Emit([| 0xF7uy; 0xC4uy; 0x0Fuy; 0x00uy; 0x00uy; 0x00uy |])
        // jz +1 (skip the int3 if zero)  →  74 01
        buf.Emit([| 0x74uy; 0x01uy |])
        // int3
        buf.Emit([| 0xCCuy |])

/// Common tail: set up the quotelang context pointer in R13 and CALL through R11.
///
/// Alignment is NOT handled here — callers must arrange for `rsp & 0xF == 0`
/// before invoking us, because the args they pushed are read by the callee
/// at fixed offsets from RBP (e.g. `[rbp + 16 + i*8]`) and any RSP fixup we
/// did between the push and the CALL would shift those offsets out from under
/// the callee.  The convention is: a word that pushes N args before calling
/// either pads BEFORE the pushes (so the args stay at the top-of-stack
/// positions the callee expects) or arranges its prologue's push count so the
/// pre-CALL RSP is naturally 0 mod 16.  `emitRootedRawBuiltinCall` handles
/// this automatically; ad-hoc word emitters must do it themselves (see e.g.
/// `compileNamedReadICWord`).
let private emitRawCallCore (buf: CodeBuffer) (addr: int64) (_managed: bool) =
    buf.Emit(X64.movRegReg Reg.R13 Reg.R14)
    buf.Emit(X64.subImm32 Reg.R13 contextSize)
    buf.Emit(X64.movImm64 Reg.R11 (uint64 addr))
    emitAlignAssert buf
    buf.Emit(X64.callReg Reg.R11)

let private emitRawCall (buf: CodeBuffer) (name: string) =
    let addr = getBuiltinAddr name
    let managed = Js.Runtime.BuiltinRegistry.isManaged name
    emitRawCallCore buf addr managed

let private emitRawCallNativeAddr (buf: CodeBuffer) (addr: int64) =
    emitRawCallCore buf addr false

let private emitRawCallReg (buf: CodeBuffer) (addrReg: Reg) =
    buf.Emit(X64.movRegReg Reg.R13 Reg.R14)
    buf.Emit(X64.subImm32 Reg.R13 contextSize)
    emitAlignAssert buf
    buf.Emit(X64.callReg addrReg)

let private emitRootedRawBuiltinCall (buf: CodeBuffer) consumedBytes argCount builtinName =
    if argCount > 4 then
        failwithf "emitRootedRawBuiltinCall supports at most 4 register args, got %d for %s" argCount builtinName

    // Root-frame setup uses RCX as scratch. Preserve a fourth argument across
    // that setup in R15, restoring the caller's R15 after the root frame is
    // popped.
    let preserveFourthArg = argCount >= 4
    if preserveFourthArg then
        buf.Emit(X64.push Reg.R15)
        buf.Emit(X64.movRegReg Reg.R15 Reg.RCX)

    emitPushValueStackRootFrame buf consumedBytes
    // SysV pre-CALL alignment: word entry RSP is 8 mod 16; rootframe is a
    // 16-aligned shift (preserves mod-16); we then do (argCount+1) pushes
    // (the +1 is r13).  For pre-CALL & 0xF == 0 we need (argCount+1) to be
    // odd ⇒ argCount must be even.  Insert an 8-byte pad before the pushes
    // when argCount is odd.  The pad goes BEFORE the args so the args remain
    // at top-of-stack offsets that the callee reads via `[rbp + 16 + i*8]`.
    // For four-arg calls, the R15 save before the root frame flips the starting
    // alignment, so the padding rule flips too.
    let needPad =
        if preserveFourthArg then (argCount &&& 1) = 0
        else (argCount &&& 1) = 1
    if needPad then buf.Emit(X64.subImm32 Reg.RSP 8)
    buf.Emit(X64.push Reg.R13)
    if argCount >= 4 then buf.Emit(X64.push Reg.R15)
    if argCount >= 3 then buf.Emit(X64.push Reg.RDX)
    if argCount >= 2 then buf.Emit(X64.push Reg.RSI)
    if argCount >= 1 then buf.Emit(X64.push Reg.RDI)
    emitRawCall buf builtinName
    buf.Emit(X64.truncate32 Reg.RAX)
    if argCount > 0 then
        buf.Emit(X64.addImm32 Reg.RSP (argCount * 8))
    buf.Emit(X64.pop Reg.R13)
    if needPad then buf.Emit(X64.addImm32 Reg.RSP 8)
    emitPopValueStackRootFrame buf
    if preserveFourthArg then
        buf.Emit(X64.pop Reg.R15)

let private emitInvokeAccessorGetterIfNeeded (buf: CodeBuffer) consumedBytes =
    buf.Emit(X64.cmpImm32 Reg.RAX 0x7)
    buf.Emit(X64.jneRel32 0)
    let jneNotAccessorPatch = buf.Position - 4
    buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitPushValueStackRootFrame buf consumedBytes
    buf.Emit(X64.subImm32 Reg.RSP 8)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.RDI)
    emitRawCall buf "invoke_accessor_getter"
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 8)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.addImm32 Reg.RSP 8)
    emitPopValueStackRootFrame buf
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    let notAccessorPos = buf.Position
    patchRel32 buf jneNotAccessorPatch notAccessorPos

let private baselineV4TraceExecEnabled funcIdx =
    let globalTrace =
        match System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_TRACE_EXEC") with
        | "1"
        | "all" -> true
        | _ -> false
    if globalTrace then true
    else
        let raw = System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_TRACE_EXEC_FTIDX")
        if System.String.IsNullOrWhiteSpace raw then false
        else
            match funcIdx with
            | None -> raw.Split([|','; ' '; '\t'; '\n'; '\r'|], System.StringSplitOptions.RemoveEmptyEntries)
                      |> Array.exists (fun part -> part.Trim() = "-1")
            | Some ftIdx ->
                raw.Split([|','; ' '; '\t'; '\n'; '\r'|], System.StringSplitOptions.RemoveEmptyEntries)
                |> Array.exists (fun part ->
                    match System.Int32.TryParse(part.Trim()) with
                    | true, v -> v = ftIdx
                    | _ -> false)

let private baselineV4TraceSiteMarkersEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_TRACE_SITE_MARKERS") with
    | "1"
    | "true"
    | "True"
    | "TRUE" -> true
    | _ -> false

let private baselineV4TraceLayoutEnabled funcIdx =
    let raw = System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_TRACE_LAYOUT_FTIDX")
    if System.String.IsNullOrWhiteSpace raw then false
    else
        raw.Split([|','; ' '; '\t'; '\n'; '\r'|], System.StringSplitOptions.RemoveEmptyEntries)
        |> Array.exists (fun part ->
            match System.Int32.TryParse(part.Trim()) with
            | true, value -> value = funcIdx
            | _ -> false)

let private baselineV4TraceRestEnabled funcIdx =
    let raw = System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_TRACE_REST_FTIDX")
    if System.String.IsNullOrWhiteSpace raw then false
    else
        raw.Split([|','; ' '; '\t'; '\n'; '\r'|], System.StringSplitOptions.RemoveEmptyEntries)
        |> Array.exists (fun part ->
            match System.Int32.TryParse(part.Trim()) with
            | true, value -> value = funcIdx
            | _ -> false)

let private traceKindName kind =
    match int kind with
    | 1 -> "Expr"
    | 2 -> "Block"
    | 3 -> "VarDecl"
    | 4 -> "FunctionDecl"
    | 5 -> "Return"
    | 6 -> "Throw"
    | 7 -> "If"
    | 8 -> "Loop"
    | 9 -> "LoopHead"
    | 10 -> "LoopContinue"
    | 11 -> "LoopStep"
    | 12 -> "ForEachHead"
    | 13 -> "Try"
    | 14 -> "Switch"
    | 15 -> "With"
    | 16 -> "Label"
    | 17 -> "Break"
    | 18 -> "Continue"
    | 19 -> "Export"
    | 20 -> "ExprNode"
    | 21 -> "ExprDone"
    | 22 -> "Hoist"
    | _ -> "?"

let private baselineV4TraceExecKindMatches kind =
    let raw = System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_TRACE_EXEC_KIND")
    if System.String.IsNullOrWhiteSpace raw then true
    else
        let kindName = traceKindName kind
        raw.Split([|','; ' '; '\t'; '\n'; '\r'|], System.StringSplitOptions.RemoveEmptyEntries)
        |> Array.exists (fun part ->
            let part = part.Trim()
            if System.String.Equals(part, kindName, System.StringComparison.OrdinalIgnoreCase) then true
            else
                match System.Int64.TryParse(part) with
                | true, value -> value = kind
                | _ -> false)

let private tracePositionCallback (ftIdx: int64) (site: int64) (kind: int64) =
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.CurrentBaselineFtIdx) ftIdx
    let kindName = traceKindName kind
    Js.Runtime.ExecutionDiagnostics.setActiveBaselineExecPosition (int ftIdx) (int site) kindName
    match System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_TRACE_EXEC_RUNTIME") with
    | "1"
    | "true"
    | "True"
    | "TRUE" ->
        eprintfn "[b4-trace-run] ft=%d site=%d kind=%s" ftIdx site kindName
    | _ -> ()
    0L

let private getTracePositionCallbackPtr () =
    if isNull tracePositionDelegate then
        tracePositionDelegate <- TracePositionDelegate(tracePositionCallback)
    int64 (Marshal.GetFunctionPointerForDelegate(tracePositionDelegate))

let private restTraceCallback (ftIdx: int64) (fixedArgCount: int64) (restCount: int64) (restOffset: int64) (heapBase: int64) =
    try
        let abs = nativeint (heapBase + restOffset)
        let header = int64 (Marshal.ReadInt32(abs))
        let cap = int64 (Marshal.ReadInt32(abs + nativeint 4))
        eprintfn
            "[b4-rest] ft=%d fixed=%d restCount=%d rest=0x%X header=0x%X tag=%d len=%d capRaw=0x%X"
            ftIdx
            fixedArgCount
            restCount
            (uint64 restOffset)
            (uint64 header)
            (header &&& 0xFFL)
            (if (header &&& 0xFFL) = 1L then header >>> 8 else header >>> 16)
            (uint64 cap)
    with ex ->
        eprintfn
            "[b4-rest] ft=%d fixed=%d restCount=%d rest=0x%X readError=%s"
            ftIdx
            fixedArgCount
            restCount
            (uint64 restOffset)
            ex.Message
    0L

let private getRestTraceCallbackPtr () =
    if isNull restTraceDelegate then
        restTraceDelegate <- RestTraceDelegate(restTraceCallback)
    int64 (Marshal.GetFunctionPointerForDelegate(restTraceDelegate))

let private methodValueTraceCallback (ftIdx: int64) (site: int64) (receiver: int64) (methodValue: int64) (nameSymbol: int64) (heapBase: int64) =
    let describeValue (bits: int64) =
        try
            if bits = int64 Js.Value.Tagged.jsUndefined then
                "undefined"
            elif bits = int64 Js.Value.Tagged.jsNull then
                "null"
            elif (bits &&& 7L) <> 0L || bits = 0L then
                sprintf "imm(0x%X,tag=%d)" (uint64 bits) (bits &&& 7L)
            else
                let abs = nativeint (heapBase + bits)
                let header = int64 (Marshal.ReadInt32 abs)
                let tag = header &&& 0xFFL
                let slot4 = int64 (Marshal.ReadInt32(abs + nativeint 4))
                let slot8 =
                    try int64 (Marshal.ReadInt32(abs + nativeint 8))
                    with _ -> 0L
                let slot12 =
                    try int64 (Marshal.ReadInt32(abs + nativeint 12))
                    with _ -> 0L
                let slot16 =
                    try int64 (Marshal.ReadInt32(abs + nativeint 16))
                    with _ -> 0L
                let slot20 =
                    try int64 (Marshal.ReadInt32(abs + nativeint 20))
                    with _ -> 0L
                sprintf
                    "heap(0x%X,tag=%d,header=0x%X,len=%d,slot4=0x%X,slot8=0x%X,slot12=0x%X,slot16=0x%X,slot20=0x%X)"
                    (uint64 bits)
                    tag
                    (uint64 header)
                    (if tag = 1L then header >>> 8 else header >>> 16)
                    (uint64 slot4)
                    (uint64 slot8)
                    (uint64 slot12)
                    (uint64 slot16)
                    (uint64 slot20)
        with ex ->
            sprintf "read-error(0x%X,%s)" (uint64 bits) ex.Message

    let stage, lookupNameSymbol =
        if nameSymbol < -1000000L then "precall-arg0", -(nameSymbol + 1000000L)
        elif nameSymbol < 0L then "precall", -nameSymbol
        else "lookup", nameSymbol
    let nameBits =
        try int64 (Js.Runtime.NameSymbols.stringBits (int lookupNameSymbol))
        with _ -> 0L
    let nameText =
        try
            if nameBits <> 0L && (nameBits &&& 7L) = 0L then
                let abs = nativeint (heapBase + nameBits)
                let header = Marshal.ReadInt32 abs
                let length = header >>> 8
                let chars = Array.zeroCreate<char> length
                for i = 0 to length - 1 do
                    chars.[i] <- char (uint16 (Marshal.ReadInt16(abs + nativeint (4 + i * 2))))
                System.String(chars)
            else
                "<non-string>"
        with _ ->
            "<read-error>"
    let arrayProto =
        try Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.ArrayProtoAddr)
        with _ -> 0L
    eprintfn
        "[b4-method-value] stage=%s ft=%d site=%d name=%s sym=%d nameBits=0x%X receiver=%s method=%s arrayProto=0x%X"
        stage
        ftIdx
        site
        nameText
        lookupNameSymbol
        (uint64 nameBits)
        (describeValue receiver)
        (describeValue methodValue)
        (uint64 arrayProto)
    0L

let private getMethodValueTraceCallbackPtr () =
    if isNull methodValueTraceDelegate then
        methodValueTraceDelegate <- MethodValueTraceDelegate(methodValueTraceCallback)
    int64 (Marshal.GetFunctionPointerForDelegate(methodValueTraceDelegate))

let private globalValueTraceCallback (nameSymbol: int64) (globalThis: int64) (value: int64) (found: int64) (exceptionValue: int64) (heapBase: int64) =
    let nameBits =
        try int64 (Js.Runtime.NameSymbols.stringBits (int nameSymbol))
        with _ -> 0L
    let nameText =
        try
            if nameBits <> 0L && (nameBits &&& 7L) = 0L then
                let abs = nativeint (heapBase + nameBits)
                let header = Marshal.ReadInt32 abs
                let length = header >>> 8
                let chars = Array.zeroCreate<char> length
                for i = 0 to length - 1 do
                    chars.[i] <- char (uint16 (Marshal.ReadInt16(abs + nativeint (4 + i * 2))))
                System.String(chars)
            else
                "<non-string>"
        with _ ->
            "<read-error>"
    let matches =
        let raw = System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_TRACE_GLOBAL_NAME")
        if System.String.IsNullOrWhiteSpace raw then false
        else
            raw.Split([|','; ' '; '\t'; '\n'; '\r'|], System.StringSplitOptions.RemoveEmptyEntries)
            |> Array.exists (fun part ->
                let part = part.Trim()
                part = "*" || System.String.Equals(part, nameText, System.StringComparison.Ordinal))
    if matches then
        let describeValue (bits: int64) =
            try
                if bits = int64 Js.Value.Tagged.jsUndefined then
                    "undefined"
                elif bits = int64 Js.Value.Tagged.jsNull then
                    "null"
                elif (bits &&& 7L) <> 0L || bits = 0L then
                    sprintf "imm(0x%X,tag=%d)" (uint64 bits) (bits &&& 7L)
                else
                    let abs = nativeint (heapBase + bits)
                    let header = int64 (Marshal.ReadInt32 abs)
                    let tag = header &&& 0xFFL
                    let slot4 = int64 (Marshal.ReadInt32(abs + nativeint 4))
                    let slot8 =
                        try int64 (Marshal.ReadInt32(abs + nativeint 8))
                        with _ -> 0L
                    let slot12 =
                        try int64 (Marshal.ReadInt32(abs + nativeint 12))
                        with _ -> 0L
                    let slot16 =
                        try int64 (Marshal.ReadInt32(abs + nativeint 16))
                        with _ -> 0L
                    sprintf
                        "heap(0x%X,tag=%d,header=0x%X,len=%d,slot4=0x%X,slot8=0x%X,slot12=0x%X,slot16=0x%X)"
                        (uint64 bits)
                        tag
                        (uint64 header)
                        (if tag = 1L then header >>> 8 else header >>> 16)
                        (uint64 slot4)
                        (uint64 slot8)
                        (uint64 slot12)
                        (uint64 slot16)
            with ex ->
                sprintf "read-error(0x%X,%s)" (uint64 bits) ex.Message
        eprintfn
            "[b4-global-value] name=%s sym=%d nameBits=0x%X globalThis=%s value=%s found=%d exception=0x%X"
            nameText
            nameSymbol
            (uint64 nameBits)
            (describeValue globalThis)
            (describeValue value)
            found
            (uint64 exceptionValue)
    0L

let private getGlobalValueTraceCallbackPtr () =
    if isNull globalValueTraceDelegate then
        globalValueTraceDelegate <- GlobalValueTraceDelegate(globalValueTraceCallback)
    int64 (Marshal.GetFunctionPointerForDelegate(globalValueTraceDelegate))

let private rejectRemovedBaselineV4RawCallTraceFlag () =
    match System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_TRACE_RAW_CALL") with
    | "1"
    | "true"
    | "True"
    | "TRUE" ->
        failwith "JS_BASELINE_V4_TRACE_RAW_CALL has been removed; raw tagged JS value callbacks are not a supported managed/JIT boundary."
    | _ -> ()

let private baselineV4TraceExecMapEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_TRACE_EXEC_MAP") with
    | "1"
    | "true"
    | "True"
    | "TRUE" -> true
    | _ -> false

let private baselineV4TraceExecMapSiteMatches site =
    let raw = System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_TRACE_EXEC_MAP_SITE")
    if System.String.IsNullOrWhiteSpace raw then true
    else
        raw.Split([|','; ' '; '\t'; '\n'; '\r'|], System.StringSplitOptions.RemoveEmptyEntries)
        |> Array.exists (fun part ->
            match System.Int32.TryParse(part.Trim()) with
            | true, value -> value = site
            | _ -> false)

let private baselineV4TraceCallSiteFtMatches ftIdx =
    let raw = System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_TRACE_CALL_SITE_FT")
    if System.String.IsNullOrWhiteSpace raw then true
    else
        raw.Split([|','; ' '; '\t'; '\n'; '\r'|], System.StringSplitOptions.RemoveEmptyEntries)
        |> Array.exists (fun part ->
            match System.Int32.TryParse(part.Trim()) with
            | true, value -> value = ftIdx
            | _ -> false)

let private baselineV4TraceCallSiteMatches site =
    let raw = System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_TRACE_CALL_SITE_INDEX")
    if System.String.IsNullOrWhiteSpace raw then true
    else
        raw.Split([|','; ' '; '\t'; '\n'; '\r'|], System.StringSplitOptions.RemoveEmptyEntries)
        |> Array.exists (fun part ->
            match System.Int32.TryParse(part.Trim()) with
            | true, value -> value = site
            | _ -> false)

let private baselineV4TraceExecCodeSiteMatches site =
    let raw = System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_TRACE_EXEC_SITE")
    if System.String.IsNullOrWhiteSpace raw then true
    else
        raw.Split([|','; ' '; '\t'; '\n'; '\r'|], System.StringSplitOptions.RemoveEmptyEntries)
        |> Array.exists (fun part ->
            match System.Int32.TryParse(part.Trim()) with
            | true, value -> value = site
            | _ -> false)

let private baselineV4TraceExprStmtSiteMatches site =
    let raw = System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_TRACE_EXPR_STMT_SITE")
    if System.String.IsNullOrWhiteSpace raw then false
    else
        raw.Split([|','; ' '; '\t'; '\n'; '\r'|], System.StringSplitOptions.RemoveEmptyEntries)
        |> Array.exists (fun part ->
            match System.Int32.TryParse(part.Trim()) with
            | true, value -> value = site
            | _ -> false)

let private baselineV4TraceExprFtMatches ftIdx =
    let raw = System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_TRACE_EXPR_FT")
    if System.String.IsNullOrWhiteSpace raw then true
    else
        raw.Split([|','; ' '; '\t'; '\n'; '\r'|], System.StringSplitOptions.RemoveEmptyEntries)
        |> Array.exists (fun part ->
            match System.Int32.TryParse(part.Trim()) with
            | true, value -> value = ftIdx
            | _ -> false)

let private previewTraceDetail (detail: string) =
    let singleLine = detail.Replace("\r", " ").Replace("\n", " ")
    let maxLength =
        match System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_TRACE_EXEC_MAP_MAX") with
        | null
        | "" -> 360
        | raw ->
            match System.Int32.TryParse(raw.Trim()) with
            | true, value when value > 0 -> value
            | _ -> 360
    if singleLine.Length > maxLength then singleLine.Substring(0, maxLength) + "..." else singleLine

let private baselineV4TraceHoistEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_TRACE_HOIST") with
    | "1"
    | "true"
    | "True"
    | "TRUE" -> true
    | _ -> false

let private allocateCallSite (emitter: ThreadedEmitter) (kind: CallKind) (target: Expr) (argCount: int) =
    let site = emitter.NextCallSite
    emitter.NextCallSite <- site + 1
    let ftIdx = emitter.FunctionIndex |> Option.defaultValue -1
    if baselineV4TraceCallSiteMapEnabled ()
       && baselineV4TraceCallSiteFtMatches ftIdx
       && baselineV4TraceCallSiteMatches site then
        eprintfn
            "[b4-call-site] ft=%d name=%s site=%d offset=%d kind=%s argc=%d target=%s expr=%s"
            ftIdx
            emitter.FunctionName
            site
            emitter.Buffer.Position
            (callKindName kind)
            argCount
            (Pretty.exprShape 4 target)
            (previewTraceDetail (sprintf "%A" target))
    site

let private allocateDynamicCallCounterForSite (emitter: ThreadedEmitter) site kind target argc =
    if callCounterTracingEnabled () then
        let ftIdx = emitter.FunctionIndex |> Option.defaultValue -1
        let targetText = previewTraceDetail (Pretty.exprShape 6 target)
        let detail =
            sprintf
                "ft=%d site=%d kind=%s argc=%d fn=%s target=%s"
                ftIdx
                site
                (callKindName kind)
                argc
                emitter.FunctionName
                targetText
        allocateDynamicCallCounter detail
    else
        None

let private emitTracePositionInlineDetail (emitter: ThreadedEmitter) kind detail =
    if emitter.TraceExec then
        let site = emitter.NextTraceSite
        emitter.NextTraceSite <- site + 1
        let ftIdx = emitter.FunctionIndex |> Option.defaultValue -1
        let kindMatches = baselineV4TraceExecKindMatches kind
        if kindMatches && baselineV4TraceExecMapEnabled () && baselineV4TraceExecMapSiteMatches site then
            let detailText =
                match detail with
                | Some makeDetail -> previewTraceDetail (makeDetail())
                | None -> ""
            eprintfn
                "[b4-trace-site] ft=%d name=%s site=%d kind=%s offset=%d %s"
                ftIdx
                emitter.FunctionName
                site
                (traceKindName kind)
                emitter.Buffer.Position
                detailText
        if kindMatches && baselineV4TraceExecCodeSiteMatches site then
            let callbackPtr = getTracePositionCallbackPtr ()
            emitter.Buffer.Emit(X64.push Reg.RBX)
            emitter.Buffer.Emit(X64.movRegReg Reg.RBX Reg.RSP)
            emitter.Buffer.Emit(andImm32 Reg.RSP -16)
            emitter.Buffer.Emit(X64.movImm64 Reg.RDI (uint64 (int64 ftIdx)))
            emitter.Buffer.Emit(X64.movImm64 Reg.RSI (uint64 (int64 site)))
            emitter.Buffer.Emit(X64.movImm64 Reg.RDX (uint64 kind))
            emitter.Buffer.Emit(X64.movImm64 Reg.RAX (uint64 callbackPtr))
            emitter.Buffer.Emit(X64.callReg Reg.RAX)
            emitter.Buffer.Emit(X64.movRegReg Reg.RSP Reg.RBX)
            emitter.Buffer.Emit(X64.pop Reg.RBX)

let private emitTracePositionInline (emitter: ThreadedEmitter) kind =
    emitTracePositionInlineDetail emitter kind None

let private emitCurrentBaselineSiteMarkerInline (emitter: ThreadedEmitter) site kind =
    if emitter.TraceSiteMarkers then
        let encoded = ((kind &&& 0xFFFFL) <<< 32) ||| (int64 site &&& 0xFFFFFFFFL)
        emitter.Buffer.Emit(X64.movImm64 Reg.RAX (uint64 encoded))
        emitter.Buffer.Emit(movMemDisp32Reg Reg.R14 currentBaselineSiteDisp Reg.RAX)

let private markerStmtDetail stmt =
    let expr depth value = Pretty.exprShape depth value
    let text =
        match stmt with
        | SExpr value -> sprintf "Expr %s" (expr 9 value)
        | SVarDecl decls ->
            let shown =
                decls
                |> List.truncate 4
                |> List.map (fun decl ->
                    match decl.Value with
                    | Some value -> sprintf "%s=%s" decl.Name (expr 6 value)
                    | None -> decl.Name)
                |> String.concat ","
            let suffix = if decls.Length > 4 then sprintf ",+%d" (decls.Length - 4) else ""
            sprintf "VarDecl[%s%s]" shown suffix
        | SFunctionDecl(name, fn) -> sprintf "FunctionDecl %s/%A argc=%d body=%d" name fn.Kind fn.Parameters.Length fn.Body.Length
        | SReturn(Some value) -> sprintf "Return %s" (expr 7 value)
        | SReturn None -> "Return"
        | SThrow value -> sprintf "Throw %s" (expr 7 value)
        | SIf(cond, thn, els) -> sprintf "If %s then=%d else=%d" (expr 6 cond) thn.Length (els |> Option.map List.length |> Option.defaultValue 0)
        | SBlock body -> sprintf "Block body=%d" body.Length
        | STry(body, catchClause, finallyBody) ->
            sprintf
                "Try body=%d catch=%b finally=%d"
                body.Length
                catchClause.IsSome
                (finallyBody |> Option.map List.length |> Option.defaultValue 0)
        | SSwitch(value, cases) -> sprintf "Switch %s cases=%d" (expr 5 value) cases.Length
        | SLoop(kind, _, cond, _, body) -> sprintf "Loop %A cond=%s body=%d" kind (cond |> Option.map (expr 5) |> Option.defaultValue "<none>") body.Length
        | SWith(value, body) -> sprintf "With %s body=%d" (expr 5 value) body.Length
        | SLabel(name, body) -> sprintf "Label %s body=%d" name body.Length
        | SBreak label -> sprintf "Break %A" label
        | SContinue label -> sprintf "Continue %A" label
        | SExportDefault value -> sprintf "ExportDefault %s" (expr 5 value)
        | SExportNamed exports -> sprintf "ExportNamed count=%d" exports.Length
    previewTraceDetail text

let private markerExprDetail expr =
    previewTraceDetail (sprintf "ExprNode %s" (Pretty.exprShape 10 expr))

let private emitSiteMarkerDetail (emitter: ThreadedEmitter) site kind kindName detail =
    let ftIdx = emitter.FunctionIndex |> Option.defaultValue -1
    Js.Runtime.ExecutionDiagnostics.registerBaselineExecSite
        ftIdx
        site
        kindName
        detail
    emitCurrentBaselineSiteMarkerInline emitter site kind

let private emitExprSiteMarkerInline (emitter: ThreadedEmitter) kind detail =
    let site = emitter.NextTraceSite
    emitter.NextTraceSite <- site + 1
    emitSiteMarkerDetail emitter site kind (traceKindName kind) detail

let private emitTraceHoistIfNeeded (emitter: ThreadedEmitter) (phase: string) (name: string) (childIndex: int) =
    if emitter.TraceExec && baselineV4TraceHoistEnabled () then
        emitTracePositionInlineDetail
            emitter
            22L
            (Some(fun () -> sprintf "hoist %s child=%d name=%s" phase childIndex name))

let private baselineV4TraceMethodNameMatches (name: string) =
    let raw = System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_TRACE_METHOD_NAME")
    if System.String.IsNullOrWhiteSpace raw then false
    else
        raw.Split([|','; ' '; '\t'; '\n'; '\r'|], System.StringSplitOptions.RemoveEmptyEntries)
        |> Array.exists (fun part ->
            let part = part.Trim()
            part = "*" || System.String.Equals(part, name, System.StringComparison.Ordinal))

let private baselineV4TraceMethodRuntimeEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_TRACE_METHOD_RUNTIME") with
    | "1"
    | "true"
    | "True"
    | "TRUE" -> true
    | _ -> false

let private baselineV4TraceGlobalRuntimeEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_TRACE_GLOBAL_RUNTIME") with
    | "1"
    | "true"
    | "True"
    | "TRUE" -> true
    | _ -> false

let private tryStaticPropertyName = function
    | Named name
    | Computed(ELiteral(LString name)) -> Some name
    | _ -> None

let private emitTraceMethodCallIfNeeded (emitter: ThreadedEmitter) (key: PropertyKey) (baseExpr: Expr) (argCount: int) =
    match tryStaticPropertyName key with
    | Some methodName when baselineV4TraceMethodNameMatches methodName ->
        let site = emitter.NextTraceSite
        emitter.NextTraceSite <- site + 1
        let ftIdx = emitter.FunctionIndex |> Option.defaultValue -1
        if baselineV4TraceExecMapEnabled () && baselineV4TraceExecMapSiteMatches site then
            eprintfn
                "[b4-trace-method-site] ft=%d name=%s site=%d method=%s offset=%d argc=%d receiver=%s"
                ftIdx
                emitter.FunctionName
                site
                methodName
                emitter.Buffer.Position
                argCount
                (previewTraceDetail (sprintf "%A" baseExpr))
        if baselineV4TraceMethodRuntimeEnabled () && baselineV4TraceExecCodeSiteMatches site then
            let callbackPtr = getTracePositionCallbackPtr ()
            emitter.Buffer.Emit(X64.push Reg.RBX)
            emitter.Buffer.Emit(X64.movRegReg Reg.RBX Reg.RSP)
            emitter.Buffer.Emit(andImm32 Reg.RSP -16)
            emitter.Buffer.Emit(X64.movImm64 Reg.RDI (uint64 (int64 ftIdx)))
            emitter.Buffer.Emit(X64.movImm64 Reg.RSI (uint64 (int64 site)))
            emitter.Buffer.Emit(X64.movImm64 Reg.RDX 20UL)
            emitter.Buffer.Emit(X64.movImm64 Reg.RAX (uint64 callbackPtr))
            emitter.Buffer.Emit(X64.callReg Reg.RAX)
            emitter.Buffer.Emit(X64.movRegReg Reg.RSP Reg.RBX)
            emitter.Buffer.Emit(X64.pop Reg.RBX)
        Some site
    | _ -> None

let private emitTraceMethodValueAfterReadIfNeeded (emitter: ThreadedEmitter) (traceSite: int option) (nameSymbol: int) =
    match traceSite with
    | Some site when baselineV4TraceMethodRuntimeEnabled () && baselineV4TraceExecCodeSiteMatches site ->
        let callbackPtr = getMethodValueTraceCallbackPtr ()
        let ftIdx = emitter.FunctionIndex |> Option.defaultValue -1
        emitter.Buffer.Emit(X64.push Reg.RAX)
        emitter.Buffer.Emit(X64.push Reg.RCX)
        emitter.Buffer.Emit(X64.push Reg.RDX)
        emitter.Buffer.Emit(X64.push Reg.R8)
        emitter.Buffer.Emit(X64.push Reg.R9)
        emitter.Buffer.Emit(X64.push Reg.RBX)
        emitter.Buffer.Emit(X64.movRegReg Reg.RBX Reg.RSP)
        emitter.Buffer.Emit(andImm32 Reg.RSP -16)
        emitter.Buffer.Emit(X64.movImm64 Reg.RDI (uint64 (int64 ftIdx)))
        emitter.Buffer.Emit(X64.movImm64 Reg.RSI (uint64 (int64 site)))
        emitter.Buffer.Emit(movRegMemDisp8 Reg.RDX Reg.R13 -8y)
        emitter.Buffer.Emit(movRegMemDisp8 Reg.RCX Reg.R13 -16y)
        emitter.Buffer.Emit(X64.movImm64 Reg.R8 (uint64 (int64 nameSymbol)))
        emitter.Buffer.Emit(X64.movRegReg Reg.R9 Reg.R14)
        emitter.Buffer.Emit(X64.movImm64 Reg.RAX (uint64 callbackPtr))
        emitter.Buffer.Emit(X64.callReg Reg.RAX)
        emitter.Buffer.Emit(X64.movRegReg Reg.RSP Reg.RBX)
        emitter.Buffer.Emit(X64.pop Reg.RBX)
        emitter.Buffer.Emit(X64.pop Reg.R9)
        emitter.Buffer.Emit(X64.pop Reg.R8)
        emitter.Buffer.Emit(X64.pop Reg.RDX)
        emitter.Buffer.Emit(X64.pop Reg.RCX)
        emitter.Buffer.Emit(X64.pop Reg.RAX)
    | _ -> ()

let private emitTraceMethodValueBeforeCallIfNeeded (emitter: ThreadedEmitter) (traceSite: int option) (nameSymbol: int) (argCount: int) =
    match traceSite with
    | Some site when baselineV4TraceMethodRuntimeEnabled () && baselineV4TraceExecCodeSiteMatches site ->
        let fnOffset = -8 * (argCount + 2)
        let thisOffset = -8 * (argCount + 1)
        if fnOffset >= -128 && thisOffset >= -128 then
            let callbackPtr = getMethodValueTraceCallbackPtr ()
            let ftIdx = emitter.FunctionIndex |> Option.defaultValue -1
            emitter.Buffer.Emit(X64.push Reg.RAX)
            emitter.Buffer.Emit(X64.push Reg.RCX)
            emitter.Buffer.Emit(X64.push Reg.RDX)
            emitter.Buffer.Emit(X64.push Reg.R8)
            emitter.Buffer.Emit(X64.push Reg.R9)
            emitter.Buffer.Emit(X64.push Reg.RBX)
            emitter.Buffer.Emit(X64.movRegReg Reg.RBX Reg.RSP)
            emitter.Buffer.Emit(andImm32 Reg.RSP -16)
            emitter.Buffer.Emit(X64.movImm64 Reg.RDI (uint64 (int64 ftIdx)))
            emitter.Buffer.Emit(X64.movImm64 Reg.RSI (uint64 (int64 site)))
            emitter.Buffer.Emit(movRegMemDisp8 Reg.RDX Reg.R13 (sbyte thisOffset))
            emitter.Buffer.Emit(movRegMemDisp8 Reg.RCX Reg.R13 (sbyte fnOffset))
            emitter.Buffer.Emit(X64.movImm64 Reg.R8 (uint64 (int64 (-nameSymbol))))
            emitter.Buffer.Emit(X64.movRegReg Reg.R9 Reg.R14)
            emitter.Buffer.Emit(X64.movImm64 Reg.RAX (uint64 callbackPtr))
            emitter.Buffer.Emit(X64.callReg Reg.RAX)
            emitter.Buffer.Emit(X64.movRegReg Reg.RSP Reg.RBX)
            emitter.Buffer.Emit(X64.pop Reg.RBX)
            emitter.Buffer.Emit(X64.pop Reg.R9)
            emitter.Buffer.Emit(X64.pop Reg.R8)
            emitter.Buffer.Emit(X64.pop Reg.RDX)
            emitter.Buffer.Emit(X64.pop Reg.RCX)
            emitter.Buffer.Emit(X64.pop Reg.RAX)
            if argCount > 0 then
                let arg0Offset = -8 * argCount
                if arg0Offset >= -128 then
                    emitter.Buffer.Emit(X64.push Reg.RAX)
                    emitter.Buffer.Emit(X64.push Reg.RCX)
                    emitter.Buffer.Emit(X64.push Reg.RDX)
                    emitter.Buffer.Emit(X64.push Reg.R8)
                    emitter.Buffer.Emit(X64.push Reg.R9)
                    emitter.Buffer.Emit(X64.push Reg.RBX)
                    emitter.Buffer.Emit(X64.movRegReg Reg.RBX Reg.RSP)
                    emitter.Buffer.Emit(andImm32 Reg.RSP -16)
                    emitter.Buffer.Emit(X64.movImm64 Reg.RDI (uint64 (int64 ftIdx)))
                    emitter.Buffer.Emit(X64.movImm64 Reg.RSI (uint64 (int64 site)))
                    emitter.Buffer.Emit(movRegMemDisp8 Reg.RDX Reg.R13 (sbyte arg0Offset))
                    emitter.Buffer.Emit(movRegMemDisp8 Reg.RCX Reg.R13 (sbyte fnOffset))
                    emitter.Buffer.Emit(X64.movImm64 Reg.R8 (uint64 (int64 (-(nameSymbol + 1000000)))))
                    emitter.Buffer.Emit(X64.movRegReg Reg.R9 Reg.R14)
                    emitter.Buffer.Emit(X64.movImm64 Reg.RAX (uint64 callbackPtr))
                    emitter.Buffer.Emit(X64.callReg Reg.RAX)
                    emitter.Buffer.Emit(X64.movRegReg Reg.RSP Reg.RBX)
                    emitter.Buffer.Emit(X64.pop Reg.RBX)
                    emitter.Buffer.Emit(X64.pop Reg.R9)
                    emitter.Buffer.Emit(X64.pop Reg.R8)
                    emitter.Buffer.Emit(X64.pop Reg.RDX)
                    emitter.Buffer.Emit(X64.pop Reg.RCX)
                    emitter.Buffer.Emit(X64.pop Reg.RAX)
    | _ -> ()

let private compileBuiltinCall1RaxWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(X64.push Reg.R15)
    buf.Emit(movRegMem Reg.R15 Reg.R10)
    buf.Emit(X64.addImm32 Reg.R10 8)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitPushValueStackRootFrame buf 0
    buf.Emit(X64.subImm32 Reg.R13 8)
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.R13 0y)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.RAX)
    emitRawCallReg buf Reg.R15
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 8)
    buf.Emit(X64.pop Reg.R13)
    emitPopValueStackRootFrame buf
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileBuiltinCall1RaxWord" buf

let private compileBuiltinCall2RdiRsiWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(X64.push Reg.R15)
    buf.Emit(movRegMem Reg.R15 Reg.R10)
    buf.Emit(X64.addImm32 Reg.R10 8)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RDI)
    buf.Emit(movMemDisp8Reg Reg.R13 8y Reg.RSI)
    buf.Emit(X64.addImm32 Reg.R13 16)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitPushValueStackRootFrame buf 0
    buf.Emit(X64.subImm32 Reg.R13 16)
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 0y)
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 8y)
    // SysV alignment pad: prologue does (pop r10; push r15; push r10) = net -8;
    // then 3 pushes (r13, rsi, rdi) = -24, total -32 mod 16 = 0.  For pre-CALL
    // to be 0 mod 16 from word entry at 8 mod 16, we need total shift 8 mod 16
    // (i.e. -40).  Insert -8 pad before the pushes; args remain at the top of
    // stack so the callee still reads them at `[rbp + 16 + i*8]`.
    buf.Emit(X64.subImm32 Reg.RSP 8)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    emitRawCallReg buf Reg.R15
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 16)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.addImm32 Reg.RSP 8)
    emitPopValueStackRootFrame buf
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileBuiltinCall2RdiRsiWord" buf

let private compileBuiltinCall3RdiRsiRdxWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(X64.push Reg.R15)
    buf.Emit(movRegMem Reg.R15 Reg.R10)
    buf.Emit(X64.addImm32 Reg.R10 8)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RDI)
    buf.Emit(movMemDisp8Reg Reg.R13 8y Reg.RSI)
    buf.Emit(movMemDisp8Reg Reg.R13 16y Reg.RDX)
    buf.Emit(X64.addImm32 Reg.R13 24)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitPushValueStackRootFrame buf 0
    buf.Emit(X64.subImm32 Reg.R13 24)
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 0y)
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 8y)
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.R13 16y)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    emitRawCallReg buf Reg.R15
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 24)
    buf.Emit(X64.pop Reg.R13)
    emitPopValueStackRootFrame buf
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileBuiltinCall3RdiRsiRdxWord" buf

let private compileBuiltinCall4RdiRsiRdxRcxWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(X64.push Reg.R15)
    buf.Emit(movRegMem Reg.R15 Reg.R10)
    buf.Emit(X64.addImm32 Reg.R10 8)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RDI)
    buf.Emit(movMemDisp8Reg Reg.R13 8y Reg.RSI)
    buf.Emit(movMemDisp8Reg Reg.R13 16y Reg.RDX)
    buf.Emit(movMemDisp8Reg Reg.R13 24y Reg.RCX)
    buf.Emit(X64.addImm32 Reg.R13 32)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitPushValueStackRootFrame buf 0
    buf.Emit(X64.subImm32 Reg.R13 32)
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 0y)
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 8y)
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.R13 16y)
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.R13 24y)
    buf.Emit(X64.subImm32 Reg.RSP 8)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.RCX)
    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    emitRawCallReg buf Reg.R15
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 32)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.addImm32 Reg.RSP 8)
    emitPopValueStackRootFrame buf
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileBuiltinCall4RdiRsiRdxRcxWord" buf

let private getBuiltinCall1RaxWord jit =
    if wordBuiltinCall1RaxAddr = 0L then wordBuiltinCall1RaxAddr <- compileBuiltinCall1RaxWord jit
    wordBuiltinCall1RaxAddr

let private getBuiltinCall2RdiRsiWord jit =
    if wordBuiltinCall2RdiRsiAddr = 0L then wordBuiltinCall2RdiRsiAddr <- compileBuiltinCall2RdiRsiWord jit
    wordBuiltinCall2RdiRsiAddr

let private getBuiltinCall3RdiRsiRdxWord jit =
    if wordBuiltinCall3RdiRsiRdxAddr = 0L then wordBuiltinCall3RdiRsiRdxAddr <- compileBuiltinCall3RdiRsiRdxWord jit
    wordBuiltinCall3RdiRsiRdxAddr

let private getBuiltinCall4RdiRsiRdxRcxWord jit =
    if wordBuiltinCall4RdiRsiRdxRcxAddr = 0L then wordBuiltinCall4RdiRsiRdxRcxAddr <- compileBuiltinCall4RdiRsiRdxRcxWord jit
    wordBuiltinCall4RdiRsiRdxRcxAddr

/// Run a minor collection from inside a threaded word. Everything the frame owns -
/// the eval stack up to R13 + `consumedBytes`, env and the rooted locals - is in
/// the value-stack root frame for the duration and is copied back afterwards.
/// Clobbers the scratch registers (RAX, RCX, RDX, RSI, RDI, R8-R11); R12 is
/// reloaded from the context by the caller. Entered with RSP = 8 mod 16.
let private emitCollectFromWord (buf: CodeBuffer) (consumedBytes: int) =
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitPushValueStackRootFrame buf consumedBytes
    let gcTrampoline = Js.IR.LowCodeGen.getGcTrampoline()
    if gcTrampoline <> 0L then
        // Use the same native GC entry as CPS/optimizing. The trampoline
        // preserves the baseline callee-saved VM registers and calls the
        // collector with the context register convention it expects.
        buf.Emit(X64.movRegReg Reg.RDI Reg.RBP)
        buf.Emit(movRegMemDisp32 Reg.RSI Reg.R14 gcRootSpillBaseDisp)
        buf.Emit(X64.subImm32 Reg.RSP 8)
        buf.Emit(X64.movImm64 Reg.RAX (uint64 gcTrampoline))
        buf.Emit(X64.callReg Reg.RAX)
        buf.Emit(X64.addImm32 Reg.RSP 8)
    else
        buf.Emit(X64.push Reg.RBX)
        buf.Emit(X64.push Reg.R12)
        buf.Emit(X64.push Reg.R13)
        buf.Emit(X64.push Reg.R14)
        buf.Emit(X64.push Reg.R15)
        buf.Emit(X64.xorRegReg Reg.RDI Reg.RDI)
        buf.Emit(X64.xorRegReg Reg.RSI Reg.RSI)
        buf.Emit(X64.push Reg.RSI)
        buf.Emit(X64.push Reg.RDI)
        emitRawCall buf "gc_collect_minor"
        buf.Emit(X64.addImm32 Reg.RSP 16)
        buf.Emit(X64.pop Reg.R15)
        buf.Emit(X64.pop Reg.R14)
        buf.Emit(X64.pop Reg.R13)
        buf.Emit(X64.pop Reg.R12)
        buf.Emit(X64.pop Reg.RBX)
    emitPopValueStackRootFrame buf

/// Slow path of a word's inline bump allocation: the nursery has no room for it.
/// Collects (see emitCollectFromWord) and comes back with R12 = the new allocation
/// pointer; the word then allocates without a second check, which is the policy of
/// every allocation slow path in the engine (LowCodeGen structuredGcCheckForAllocation).
/// `preserve` are raw (non-heap) registers the word still needs - counts, sizes,
/// eval-stack addresses; heap values must be on the eval stack, where they are roots.
///
/// The words used to have no slow path: a call word that could not fit its
/// argument array passed `undefined` instead (the callee ran with no arguments),
/// and the array-literal word produced `undefined` for the array.
let private emitWordAllocationSlowPath (buf: CodeBuffer) (preserve: Reg list) =
    let saved = if preserve.Length % 2 = 0 then preserve else preserve @ [ Reg.RAX ]
    for reg in saved do buf.Emit(X64.push reg)
    emitCollectFromWord buf 0
    for reg in List.rev saved do buf.Emit(X64.pop reg)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)

let private compileForceMinorGcWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    emitCollectFromWord buf 0
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileForceMinorGcWord" buf

/// Byte offset of slot `slot` of an activation (a small JS array) from its absolute address.
let private coroSlotDisp (slot: int64) =
    int32 (Js.QuoteLang.TypedPtr.Offsets.ArrayData + slot * 4L)

/// b4_restore_frame (docs/SUSPENSION-DESIGN.md): the inverse of `coro_save_frame`.
/// In: RAX = the saved frame array `[evalCount, eval..., env, localRoot...]`
/// (compressed ref), R13 = the value-stack base of a frame whose prologue has run.
/// Out: the eval slots are back on the value stack with R13 past them, env and every
/// rooted local hold the saved values. Nothing here allocates.
/// Invariant I5 is checked unconditionally: the array must be a small array of
/// exactly evalCount + 2 + rootCount elements for this frame's root table, else ud2.
let private compileRestoreSuspendFrameWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    let dataDisp = int8 Js.QuoteLang.TypedPtr.Offsets.ArrayData
    let firstSlotDisp = int8 (Js.QuoteLang.TypedPtr.Offsets.ArrayData + 4L)
    buf.Emit(X64.addRegReg Reg.RAX Reg.R14)
    buf.Emit(movReg32MemDisp8 Reg.RCX Reg.RAX dataDisp)        // frame[0] = smi evalCount
    buf.Emit(X64.shrImm Reg.RCX 3)
    buf.Emit(movRegMemDisp8 Reg.R10 Reg.RBP (int8 localRootCountDisp))
    buf.Emit(movReg32MemDisp8 Reg.RDX Reg.RAX 0y)              // header: length in bits 16-31
    buf.Emit(X64.shrImm Reg.RDX 16)
    buf.Emit(X64.movRegReg Reg.R9 Reg.RCX)
    buf.Emit(X64.addRegReg Reg.R9 Reg.R10)
    buf.Emit(X64.addImm32 Reg.R9 2)
    buf.Emit(X64.cmpRegReg Reg.RDX Reg.R9)
    buf.Emit([| 0x74uy; 0x02uy |])  // je +2
    buf.Emit([| 0x0Fuy; 0x0Buy |])  // ud2

    buf.Emit(movRegMemDisp8 Reg.R11 Reg.RBP (int8 valueStackBaseDisp))
    buf.Emit(X64.xorRegReg Reg.R9 Reg.R9)
    let evalLoopPos = buf.Position
    buf.Emit(X64.cmpRegReg Reg.RCX Reg.R9)
    buf.Emit(X64.jleRel32 0)
    let evalDonePatch = buf.Position - 4
    buf.Emit(movReg32MemSibDisp8 Reg.RDX Reg.RAX Reg.R9 4 firstSlotDisp)
    buf.Emit(movMemSibDisp8Reg Reg.R11 Reg.R9 8 0y Reg.RDX)
    buf.Emit(X64.addImm32 Reg.R9 1)
    let evalBackPatch = buf.Position
    buf.Emit(X64.jmpRel32 0)
    patchRel32 buf (evalBackPatch + 1) evalLoopPos
    patchRel32 buf evalDonePatch buf.Position
    buf.Emit(X64.movRegReg Reg.R13 Reg.RCX)
    buf.Emit(X64.shlImm Reg.R13 3)
    buf.Emit(X64.addRegReg Reg.R13 Reg.R11)

    buf.Emit(movReg32MemSibDisp8 Reg.RDX Reg.RAX Reg.RCX 4 firstSlotDisp)   // env
    buf.Emit(movMemDisp32Reg Reg.RBP envFrameDisp Reg.RDX)

    buf.Emit(movRegMemDisp8 Reg.RSI Reg.RBP (int8 localRootTableDisp))
    buf.Emit(X64.xorRegReg Reg.R9 Reg.R9)
    let localLoopPos = buf.Position
    buf.Emit(X64.cmpRegReg Reg.R10 Reg.R9)
    buf.Emit(X64.jleRel32 0)
    let localDonePatch = buf.Position - 4
    buf.Emit(X64.movRegReg Reg.RDI Reg.RCX)
    buf.Emit(X64.addImm32 Reg.RDI 1)
    buf.Emit(X64.addRegReg Reg.RDI Reg.R9)
    buf.Emit(movReg32MemSibDisp8 Reg.RDX Reg.RAX Reg.RDI 4 firstSlotDisp)
    buf.Emit(movsxdRegMemSibDisp8 Reg.R8 Reg.RSI Reg.R9 4 0y)
    buf.Emit(movMemSibDisp8Reg Reg.RBP Reg.R8 1 0y Reg.RDX)
    buf.Emit(X64.addImm32 Reg.R9 1)
    let localBackPatch = buf.Position
    buf.Emit(X64.jmpRel32 0)
    patchRel32 buf (localBackPatch + 1) localLoopPos
    patchRel32 buf localDonePatch buf.Position
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileRestoreSuspendFrameWord" buf

let private emitBuiltinCall1Rax (emitter: ThreadedEmitter) (addr: int64) =
    emitThreadedCall emitter (getBuiltinCall1RaxWord emitter.Jit)
    emitI64 emitter addr

let private emitBuiltinCall2RdiRsi (emitter: ThreadedEmitter) (addr: int64) =
    emitThreadedCall emitter (getBuiltinCall2RdiRsiWord emitter.Jit)
    emitI64 emitter addr

let private emitBuiltinCall3RdiRsiRdx (emitter: ThreadedEmitter) (addr: int64) =
    emitThreadedCall emitter (getBuiltinCall3RdiRsiRdxWord emitter.Jit)
    emitI64 emitter addr

let private emitBuiltinCall4RdiRsiRdxRcx (emitter: ThreadedEmitter) (addr: int64) =
    emitThreadedCall emitter (getBuiltinCall4RdiRsiRdxRcxWord emitter.Jit)
    emitI64 emitter addr

let private stableNameId (name: string) =
    let mutable h = 2166136261u
    for ch in name do
        h <- h ^^^ uint32 (int ch &&& 0xFFFF)
        h <- h * 16777619u
    int32 h

let private unaryOpcode = function
    | Js.Lang.Ast.Neg -> 0 | Js.Lang.Ast.Pos -> 1 | Js.Lang.Ast.Not -> 2 | Js.Lang.Ast.TypeOf -> 3
    | Js.Lang.Ast.BitNot -> 4 | Js.Lang.Ast.Void -> 5 | Js.Lang.Ast.Delete -> 6
    | Js.Lang.Ast.PreInc -> 7 | Js.Lang.Ast.PreDec -> 8 | Js.Lang.Ast.PostInc -> 9 | Js.Lang.Ast.PostDec -> 10

let private binaryOpcode = function
    | Js.Lang.Ast.Add -> 0 | Js.Lang.Ast.Sub -> 1 | Js.Lang.Ast.Mul -> 2 | Js.Lang.Ast.Div -> 3
    | Js.Lang.Ast.Mod -> 4 | Js.Lang.Ast.Exp -> 5 | Js.Lang.Ast.Lt -> 6 | Js.Lang.Ast.Gt -> 7
    | Js.Lang.Ast.Le -> 8 | Js.Lang.Ast.Ge -> 9 | Js.Lang.Ast.Eq -> 10 | Js.Lang.Ast.Ne -> 11
    | Js.Lang.Ast.StrictEq -> 12 | Js.Lang.Ast.StrictNe -> 13 | Js.Lang.Ast.And -> 14 | Js.Lang.Ast.Or -> 15
    | Js.Lang.Ast.NullCoalesce -> 16 | Js.Lang.Ast.BitAnd -> 17 | Js.Lang.Ast.BitOr -> 18 | Js.Lang.Ast.BitXor -> 19
    | Js.Lang.Ast.Shl -> 20 | Js.Lang.Ast.Shr -> 21 | Js.Lang.Ast.UShr -> 22 | Js.Lang.Ast.In -> 23
    | Js.Lang.Ast.InstanceOf -> 24
let private callKindOpcode = function
    | Plain -> 0
    | Method -> 1
    | Construct -> 2

let private propertyKeyOperand = function
    | Named name -> getNameSymbol name
    | Private id -> int32 id
    | Computed _ -> 0x40000000

let private propertyKeyBits = function
    | Named name -> getPropertyNameOffset name
    | Private id -> int64 (Js.Value.Tagged.mkSmi (int32 id))
    | Computed _ -> int64 (Js.Value.Tagged.mkSmi 0x40000000)

let private movsxdRegMem (dst: Reg) (src: Reg) =
    [| rex 1 (Reg.rexBit dst) 0 (Reg.rexBit src); 0x63uy; modrm 0b00 (Reg.low3 dst) (Reg.low3 src) |]

let private compileActivationStub (jit: JitCompiler) (ftIdx: int) (actualAddr: int64) =
    let buf = CodeBuffer()
    let ftSlotAddr = int64 (Js.Runtime.FuncTable.baseAddress()) + int64 (ftIdx * 8)
    let activationCounterAddr = int64 (Js.Runtime.FuncTable.activationCountAddress())
    buf.Emit(X64.movImm64 Reg.R11 (uint64 ftSlotAddr))
    buf.EmitMovAddrSlot(Reg.RAX, actualAddr)
    buf.Emit(movMemReg Reg.R11 Reg.RAX)
    buf.Emit(X64.movImm64 Reg.R11 (uint64 activationCounterAddr))
    buf.Emit(movRegMem Reg.RAX Reg.R11)
    buf.Emit(X64.addImm32 Reg.RAX 1)
    buf.Emit(movMemReg Reg.R11 Reg.RAX)
    buf.EmitMovAddrSlot(Reg.RAX, actualAddr)
    buf.Emit(jmpReg Reg.RAX)
    writePerfMappedBuffer jit (sprintf "b4_activation_stub_ft%d" ftIdx) buf

let private refreshLazyJsCallFrameHeapPointers (framePtr: nativeint) =
    if framePtr <> nativeint 0 then
        let heapBase =
            nativeint (Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.HeapBase))
        let refreshSlot (slotPtr: nativeint) =
            let mutable v = Marshal.ReadInt64(slotPtr)
            if v <> 0L && (v &&& 7L) = 0L then
                let mutable abs = heapBase + nativeint v
                let mutable keepGoing = true
                while keepGoing do
                    let tag = Marshal.ReadByte(abs)
                    if tag = 7uy then
                        let moved = int64 (Marshal.ReadInt32(abs + 4n))
                        Marshal.WriteInt64(slotPtr, moved)
                        v <- moved
                        abs <- heapBase + nativeint moved
                    else
                        keepGoing <- false

        // JsCall frame at framePtr:
        // [0] retaddr, [8] thisArg, [16] argCount, [24] env/arg0, [32] arg1...
        refreshSlot (framePtr + 8n)
        let argCount = Marshal.ReadInt64(framePtr + 16n)
        for i in 0L .. argCount - 1L do
            refreshSlot (framePtr + 24n + nativeint (i * 8L))

let private forceMinorGcInLazyCallbackForTesting (framePtr: nativeint) =
    if System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_LAZY_FORCE_GC_IN_CALLBACK") = "1" then
        let gcAddr = Js.IR.LowCodeGen.getGcTrampoline()
        if gcAddr <> 0L then
            let frameRootSlots = ResizeArray<nativeint>()
            if framePtr <> nativeint 0 then
                frameRootSlots.Add(framePtr + 8n)
                let argCount = Marshal.ReadInt64(framePtr + 16n)
                if argCount > 0L && argCount < 4096L then
                    for i in 0L .. argCount - 1L do
                        frameRootSlots.Add(framePtr + 24n + nativeint (i * 8L))
            let roots =
                frameRootSlots
                |> Seq.map Marshal.ReadInt64
                |> Seq.toArray
            let rootStart =
                if roots.Length = 0 then -1
                else Js.Runtime.Roots.pushTemporaryRoots roots
            try
                Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.GcRootSpillBase) 0L
                Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.GcRootSpillCount) 0L
                let del = Marshal.GetDelegateForFunctionPointer<BaselineV4GcTrampolineFunc>(nativeint gcAddr)
                del.Invoke(0L, 0L) |> ignore
                Js.Runtime.Heap.get().SyncWithNativeYoungState(
                    Js.Runtime.Context.readCtx (int Js.Runtime.Context.ContextOffsets.YoungFromBase),
                    Js.Runtime.Context.readCtx (int Js.Runtime.Context.ContextOffsets.AllocPtr))
                if rootStart >= 0 then
                    let updated = Js.Runtime.Roots.readTemporaryRoots rootStart roots.Length
                    for i = 0 to updated.Length - 1 do
                        Marshal.WriteInt64(frameRootSlots.[i], updated.[i])
            finally
                if rootStart >= 0 then
                    Js.Runtime.Roots.popTemporaryRoots rootStart

let private compilePushI32Word (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(movsxdRegMem Reg.RAX Reg.R10)
    buf.Emit(X64.addImm32 Reg.R10 4)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compilePushI32Word" buf

let private compilePushUndefinedWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compilePushUndefinedWord" buf

let private emitNormalizeRaxForThreadedWord (buf: CodeBuffer) callerRspIs8Mod16 =
    buf.Emit(X64.push Reg.R10)
    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.push Reg.R15)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitPushValueStackRootFrame buf 0
    buf.Emit(X64.subImm32 Reg.R13 8)
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.R13 0y)
    // The helper saves four regs and pushes two raw-call args, so it preserves
    // the caller's stack parity. Pad only when the embedding word reaches the
    // helper at SysV post-call parity (8 mod 16).
    if callerRspIs8Mod16 then
        buf.Emit(X64.subImm32 Reg.RSP 8)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.RAX)
    emitRawCall buf "normalize_heap_value"
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 8)
    buf.Emit(X64.pop Reg.R13)
    if callerRspIs8Mod16 then
        buf.Emit(X64.addImm32 Reg.RSP 8)
    emitPopValueStackRootFrame buf
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.pop Reg.RDX)
    buf.Emit(X64.pop Reg.R10)

let private compilePushGlobalThisWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R14 globalThisDisp)
    emitNormalizeRaxForThreadedWord buf true
    buf.Emit(movMemDisp32Reg Reg.R14 globalThisDisp Reg.RAX)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compilePushGlobalThisWord" buf

let private compilePushThisWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.RBP 16y)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compilePushThisWord" buf

let private compileLoadLocalWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(movsxdRegMem Reg.RAX Reg.R10)
    buf.Emit(X64.addImm32 Reg.R10 4)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(X64.movRegReg Reg.R11 Reg.RBP)
    buf.Emit(X64.addRegReg Reg.R11 Reg.RAX)
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.R11 0y)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileLoadLocalWord" buf

let private emitStackCachePushPrefix (buf: CodeBuffer) depth =
    match depth with
    | d when d >= 2 ->
        buf.Emit(movMemDisp8Reg Reg.R13 -16y Reg.RDX)
        buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
    | 1 ->
        buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
    | _ -> ()
    buf.Emit(X64.addImm32 Reg.R13 8)

let private compilePushI32CachedWord (jit: JitCompiler) depth =
    let buf = CodeBuffer()
    buf.Emit(X64.pop Reg.R10)
    emitStackCachePushPrefix buf depth
    buf.Emit(movsxdRegMem Reg.RAX Reg.R10)
    buf.Emit(X64.addImm32 Reg.R10 4)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compilePushI32CachedWord" buf

let private compilePushUndefinedCachedWord (jit: JitCompiler) depth =
    let buf = CodeBuffer()
    emitStackCachePushPrefix buf depth
    buf.Emit(X64.movImm32 Reg.RAX (uint32 Js.Value.Tagged.jsUndefined))
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compilePushUndefinedCachedWord" buf

let private compilePushGlobalThisCachedWord (jit: JitCompiler) depth =
    let buf = CodeBuffer()
    emitStackCachePushPrefix buf depth
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R14 globalThisDisp)
    emitNormalizeRaxForThreadedWord buf true
    buf.Emit(movMemDisp32Reg Reg.R14 globalThisDisp Reg.RAX)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compilePushGlobalThisCachedWord" buf

let private compilePushThisCachedWord (jit: JitCompiler) depth =
    let buf = CodeBuffer()
    emitStackCachePushPrefix buf depth
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.RBP 16y)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compilePushThisCachedWord" buf

let private compileLoadLocalCachedWord (jit: JitCompiler) depth =
    let buf = CodeBuffer()
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(movsxdRegMem Reg.R11 Reg.R10)
    buf.Emit(X64.addImm32 Reg.R10 4)
    buf.Emit(X64.push Reg.R10)
    emitStackCachePushPrefix buf depth
    buf.Emit(X64.movRegReg Reg.RAX Reg.RBP)
    buf.Emit(X64.addRegReg Reg.RAX Reg.R11)
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.RAX 0y)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileLoadLocalCachedWord" buf

let private compileLoadEnvSlotWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.push Reg.R15)
    buf.Emit(mov32RegMemDisp32 Reg.RBX Reg.R10 0)
    buf.Emit(mov32RegMemDisp32 Reg.R15 Reg.R10 4)
    buf.Emit(X64.addImm32 Reg.R10 8)

    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.RBP envFrameDisp)
    emitNormalizeRaxForThreadedWord buf false
    buf.Emit(movMemDisp32Reg32 Reg.RBP envFrameDisp Reg.RAX)
    buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)

    let loopPos = buf.Position
    buf.Emit(X64.cmpImm32 Reg.RBX 0)
    buf.Emit(X64.jleRel32 0)
    let donePatch = buf.Position - 4
    buf.Emit(X64.addRegReg Reg.RDX Reg.R14)
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.RDX 4)
    emitNormalizeRaxForThreadedWord buf false
    buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
    buf.Emit(X64.subImm32 Reg.RBX 1)
    let backPatch = buf.Position
    buf.Emit(X64.jmpRel32 0)
    patchRel32 buf (backPatch + 1) loopPos
    patchRel32 buf donePatch buf.Position

    buf.Emit(X64.addRegReg Reg.RDX Reg.R14)
    buf.Emit(movReg32MemSibDisp8 Reg.RAX Reg.RDX Reg.R15 4 8y)
    emitNormalizeRaxForThreadedWord buf false
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileLoadEnvSlotWord" buf

let private compileFunctionObjectWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    let slotCount = 4
    let objectSize = 24
    let headerBits = int64 Js.Value.Tagged.HeapTag.Function ||| (0x42L <<< 8) ||| (int64 slotCount <<< 16)
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(mov32RegMemDisp32 Reg.R15 Reg.R10 0)
    buf.Emit(mov32RegMemDisp32 Reg.RDX Reg.R10 4)
    buf.Emit(X64.addImm32 Reg.R10 8)

    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.RBP envFrameDisp)
    emitNormalizeRaxForThreadedWord buf false
    buf.Emit(movMemDisp32Reg32 Reg.RBP envFrameDisp Reg.RAX)
    buf.Emit(X64.movRegReg Reg.R11 Reg.RAX)

    buf.Emit(X64.movRegReg Reg.RAX Reg.R12)
    buf.Emit(subRegReg Reg.RAX Reg.R14)
    buf.Emit(X64.movImm64 Reg.RCX (uint64 headerBits))
    buf.Emit(movMemDisp32Reg32 Reg.R12 0 Reg.RCX)
    buf.Emit(movMemDisp32Reg32 Reg.R12 4 Reg.R15)
    buf.Emit(X64.movImm64 Reg.RCX (uint64 Js.Value.Tagged.jsUndefined))
    buf.Emit(movMemDisp32Reg32 Reg.R12 8 Reg.RCX)
    buf.Emit(movMemDisp32Reg32 Reg.R12 12 Reg.RDX)
    buf.Emit(movMemDisp32Reg32 Reg.R12 16 Reg.R11)
    buf.Emit(X64.addImm32 Reg.R12 objectSize)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileFunctionObjectWord" buf

let private compileStoreLocalWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(movsxdRegMem Reg.RAX Reg.R10)
    buf.Emit(X64.addImm32 Reg.R10 4)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(X64.subImm32 Reg.R13 8)
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.R13 0y)
    buf.Emit(X64.movRegReg Reg.R11 Reg.RBP)
    buf.Emit(X64.addRegReg Reg.R11 Reg.RAX)
    buf.Emit(movMemDisp8Reg Reg.R11 0y Reg.RDX)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RDX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileStoreLocalWord" buf

let private compileStoreLocalPopWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(movsxdRegMem Reg.RAX Reg.R10)
    buf.Emit(X64.addImm32 Reg.R10 4)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(X64.subImm32 Reg.R13 8)
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.R13 0y)
    buf.Emit(X64.movRegReg Reg.R11 Reg.RBP)
    buf.Emit(X64.addRegReg Reg.R11 Reg.RAX)
    buf.Emit(movMemDisp8Reg Reg.R11 0y Reg.RDX)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileStoreLocalPopWord" buf

let private compileInitLocalUndefinedWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(movsxdRegMem Reg.RAX Reg.R10)
    buf.Emit(X64.addImm32 Reg.R10 4)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(X64.movRegReg Reg.R11 Reg.RBP)
    buf.Emit(X64.addRegReg Reg.R11 Reg.RAX)
    buf.Emit(X64.movImm64 Reg.RDX (uint64 Js.Value.Tagged.jsUndefined))
    buf.Emit(movMemDisp8Reg Reg.R11 0y Reg.RDX)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileInitLocalUndefinedWord" buf

let private compileDupWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.R13 -8y)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileDupWord" buf

let private compileDropWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.subImm32 Reg.R13 8)
    buf.Emit(movRegMemDisp8 Reg.R11 Reg.RBP (int8 valueStackBaseDisp))
    buf.Emit(X64.cmpRegReg Reg.R11 Reg.R13)
    buf.Emit(X64.jleRel32 0)
    let inRangePatch = buf.Position - 4
    buf.Emit(X64.movRegReg Reg.R13 Reg.R11)
    patchRel32 buf inRangePatch buf.Position
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileDropWord" buf

let private compileDropPushUndefinedWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.subImm32 Reg.R13 8)
    buf.Emit(movRegMemDisp8 Reg.R11 Reg.RBP (int8 valueStackBaseDisp))
    buf.Emit(X64.cmpRegReg Reg.R11 Reg.R13)
    buf.Emit(X64.jleRel32 0)
    let inRangePatch = buf.Position - 4
    buf.Emit(X64.movRegReg Reg.R13 Reg.R11)
    patchRel32 buf inRangePatch buf.Position
    buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileDropPushUndefinedWord" buf

let private compileUnsupportedWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    // Temporary runtime word while coverage is brought up: preserve stream
    // progress and make unsupported nodes visible through counters/tracing.
    buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileUnsupportedWord" buf

let private emitReadRel32Operand (buf: CodeBuffer) =
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(movsxdRegMem Reg.R11 Reg.R10)
    buf.Emit(X64.addImm32 Reg.R10 4)

let private emitContinueToNextThreadedWord (buf: CodeBuffer) =
    buf.Emit(X64.push Reg.R10)
    buf.Emit(X64.ret())

let private emitJumpToThreadedOperand (buf: CodeBuffer) =
    buf.Emit(X64.addRegReg Reg.R10 Reg.R11)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(X64.ret())

let private emitJsNotPreservingThreadState (buf: CodeBuffer) =
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(X64.push Reg.R11)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.RAX)
    emitRawCall buf "js_not"
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.RSP 0y)
    buf.Emit(X64.addImm32 Reg.RSP 8)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.pop Reg.R11)
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)

let private emitFalsyJumpPatches (buf: CodeBuffer) =
    buf.Emit(X64.cmpImm32 Reg.RAX (int32 Js.Value.Tagged.jsUndefined))
    let jeUndefined = buf.Position
    buf.Emit(X64.jeRel32 0)
    buf.Emit(X64.cmpImm32 Reg.RAX (int32 Js.Value.Tagged.jsNull))
    let jeNull = buf.Position
    buf.Emit(X64.jeRel32 0)
    buf.Emit(X64.cmpImm32 Reg.RAX (int32 (Js.Value.Tagged.mkBool false)))
    let jeFalse = buf.Position
    buf.Emit(X64.jeRel32 0)
    buf.Emit(X64.cmpImm32 Reg.RAX (int32 (Js.Value.Tagged.mkSmi 0)))
    let jeZero = buf.Position
    buf.Emit(X64.jeRel32 0)
    buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
    buf.Emit(andImm32 Reg.RDX 7)
    buf.Emit(X64.cmpImm32 Reg.RDX (int32 Js.Value.Tagged.Tag.Heap))
    let jneNotHeap = buf.Position
    buf.Emit(X64.jneRel32 0)
    buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
    let jeRawZero = buf.Position
    buf.Emit(X64.jeRel32 0)
    emitJsNotPreservingThreadState buf
    buf.Emit(X64.cmpImm32 Reg.RDX (int32 Js.Value.Tagged.jsTrue))
    let jeHeapFalsy = buf.Position
    buf.Emit(X64.jeRel32 0)
    let truthyPos = buf.Position
    patchRel32 buf (jneNotHeap + 2) truthyPos
    [jeUndefined + 2; jeNull + 2; jeFalse + 2; jeZero + 2; jeRawZero + 2; jeHeapFalsy + 2]

let private emitNullishJumpPatches (buf: CodeBuffer) =
    buf.Emit(X64.cmpImm32 Reg.RAX (int32 Js.Value.Tagged.jsUndefined))
    let jeUndefined = buf.Position
    buf.Emit(X64.jeRel32 0)
    buf.Emit(X64.cmpImm32 Reg.RAX (int32 Js.Value.Tagged.jsNull))
    let jeNull = buf.Position
    buf.Emit(X64.jeRel32 0)
    [jeUndefined + 2; jeNull + 2]

let private compileJumpIfFalseWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    emitReadRel32Operand buf
    buf.Emit(X64.subImm32 Reg.R13 8)
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.R13 0y)
    let falsePatches = emitFalsyJumpPatches buf
    emitContinueToNextThreadedWord buf
    let falsePos = buf.Position
    emitJumpToThreadedOperand buf
    for patch in falsePatches do
        patchRel32 buf patch falsePos
    writePerfMappedBuffer jit "b4_compileJumpIfFalseWord" buf

let private compileJumpIfFalseCachedWord (jit: JitCompiler) depth =
    let depth = min 2 (max 0 depth)
    let buf = CodeBuffer()
    emitReadRel32Operand buf
    if depth = 1 then
        buf.Emit(X64.subImm32 Reg.R13 8)
        let falsePatches = emitFalsyJumpPatches buf
        emitContinueToNextThreadedWord buf
        let falsePos = buf.Position
        emitJumpToThreadedOperand buf
        for patch in falsePatches do
            patchRel32 buf patch falsePos
    else
        if depth >= 2 then
            buf.Emit(movMemDisp8Reg Reg.R13 -16y Reg.RDX)
            buf.Emit(movMemDisp8Reg Reg.R13 -8y Reg.RAX)
        elif depth = 1 then
            buf.Emit(movMemDisp8Reg Reg.R13 -8y Reg.RAX)
        buf.Emit(X64.subImm32 Reg.R13 8)
        buf.Emit(movRegMemDisp8 Reg.RAX Reg.R13 0y)
        let falsePatches = emitFalsyJumpPatches buf
        emitContinueToNextThreadedWord buf
        let falsePos = buf.Position
        emitJumpToThreadedOperand buf
        for patch in falsePatches do
            patchRel32 buf patch falsePos
    writePerfMappedBuffer jit "b4_compileJumpIfFalseCachedWord" buf

let private compileAndKeepFalseWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    emitReadRel32Operand buf
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.R13 -8y)
    let falsePatches = emitFalsyJumpPatches buf
    buf.Emit(X64.subImm32 Reg.R13 8)
    emitContinueToNextThreadedWord buf
    let falsePos = buf.Position
    emitJumpToThreadedOperand buf
    for patch in falsePatches do
        patchRel32 buf patch falsePos
    writePerfMappedBuffer jit "b4_compileAndKeepFalseWord" buf

let private compileOrKeepTrueWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    emitReadRel32Operand buf
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.R13 -8y)
    let falsePatches = emitFalsyJumpPatches buf
    emitJumpToThreadedOperand buf
    let falsePos = buf.Position
    buf.Emit(X64.subImm32 Reg.R13 8)
    emitContinueToNextThreadedWord buf
    for patch in falsePatches do
        patchRel32 buf patch falsePos
    writePerfMappedBuffer jit "b4_compileOrKeepTrueWord" buf

let private compileNullishKeepWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    emitReadRel32Operand buf
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.R13 -8y)
    let nullishPatches = emitNullishJumpPatches buf
    emitJumpToThreadedOperand buf
    let nullishPos = buf.Position
    buf.Emit(X64.subImm32 Reg.R13 8)
    emitContinueToNextThreadedWord buf
    for patch in nullishPatches do
        patchRel32 buf patch nullishPos
    writePerfMappedBuffer jit "b4_compileNullishKeepWord" buf

let private compileSemanticWord (jit: JitCompiler) (popCount: int) (pushUndefined: bool) =
    let buf = CodeBuffer()
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R10 0)
    buf.Emit(X64.addImm32 Reg.R10 4)
    buf.Emit(X64.push Reg.R10)
    if popCount > 0 then
        buf.Emit(X64.subImm32 Reg.R13 (popCount * 8))
    if pushUndefined then
        buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
        buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
        buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileSemanticWord" buf

let private compileNamedReadWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    let typeErrorThrowAddr = Js.IR.LowCodeGen.getTypeErrorThrow()
    let prototypeSymbol = getNameSymbol "prototype"
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R10 0)
    buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R10 4)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(movMemDisp32Reg Reg.R14 currentNameSymbolDisp Reg.RAX)
    buf.Emit(movRegMemDisp32 Reg.R11 Reg.R14 nameTableBaseDisp)
    buf.Emit(X64.shlImm Reg.RAX 4)
    buf.Emit(X64.addRegReg Reg.R11 Reg.RAX)
    buf.Emit(mov32RegMemDisp32 Reg.RSI Reg.R11 nameEntryStringBitsOffset)
    buf.Emit(X64.subImm32 Reg.R13 8)
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 0y)
    buf.Emit(X64.cmpImm32 Reg.RDI (int32 Js.Value.Tagged.jsUndefined))
    buf.Emit(X64.jeRel32 0)
    let jeUndefinedPatch = buf.Position - 4
    buf.Emit(X64.cmpImm32 Reg.RDI (int32 Js.Value.Tagged.jsNull))
    buf.Emit(X64.jeRel32 0)
    let jeNullPatch = buf.Position - 4
    buf.Emit(X64.cmpImm32 Reg.RDX prototypeSymbol)
    buf.Emit(X64.jneRel32 0)
    let jneNotPrototypePatch = buf.Position - 4
    buf.Emit(X64.movRegReg Reg.RCX Reg.RDI)
    buf.Emit(andImm32 Reg.RCX 7)
    buf.Emit(X64.testRegReg Reg.RCX Reg.RCX)
    buf.Emit(X64.jneRel32 0)
    let jnePrototypeNonHeapPatch = buf.Position - 4
    buf.Emit(X64.movRegReg Reg.RCX Reg.RDI)
    buf.Emit(X64.addRegReg Reg.RCX Reg.R14)
    buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.RCX 0)
    buf.Emit(andImm32 Reg.RCX 0xFF)
    buf.Emit(X64.cmpImm32 Reg.RCX 3)
    buf.Emit(X64.jneRel32 0)
    let jnePrototypeNonFunctionPatch = buf.Position - 4
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitRootedRawBuiltinCall buf 8 2 "objGetFunctionByName"
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    emitInvokeAccessorGetterIfNeeded buf 8
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    let genericGetPos = buf.Position
    patchRel32 buf jneNotPrototypePatch genericGetPos
    patchRel32 buf jnePrototypeNonHeapPatch genericGetPos
    patchRel32 buf jnePrototypeNonFunctionPatch genericGetPos
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitRootedRawBuiltinCall buf 8 2 "obj_get_by_name"
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    emitInvokeAccessorGetterIfNeeded buf 8
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    let throwPos = buf.Position
    patchRel32 buf jeUndefinedPatch throwPos
    patchRel32 buf jeNullPatch throwPos
    emitTypeErrorDiagFromNameEntry buf 4L
    buf.Emit(X64.push Reg.RDI)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 typeErrorThrowAddr))
    buf.Emit(X64.callReg Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 8)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileNamedReadWord" buf

let private emitStringPrimitiveProtoICFastPath (buf: CodeBuffer) (emitHit: unit -> unit) =
    let missPatches = ResizeArray<int>()

    buf.Emit(X64.cmpImm32 Reg.RDX 1)
    buf.Emit(X64.jneRel32 0)
    let jneNotStringPatch = buf.Position - 4

    buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.R9 (int32 icSlotShapeIdOffset))
    buf.Emit(X64.cmpImm32 Reg.RCX (int32 stringPrimitiveProtoICGuardId))
    buf.Emit(X64.jneRel32 0)
    missPatches.Add(buf.Position - 4)

    buf.Emit(mov32RegMemDisp32 Reg.RDX Reg.R9 (int32 icSlotProtoValidityOffset))
    buf.Emit(X64.testRegReg Reg.RDX Reg.RDX)
    buf.Emit(X64.jeRel32 0)
    missPatches.Add(buf.Position - 4)

    buf.Emit(movRegMemDisp32 Reg.R11 Reg.R14 validityCellBaseDisp)
    buf.Emit(movReg32MemSib Reg.R11 Reg.R11 Reg.RDX)
    buf.Emit(X64.testRegReg Reg.R11 Reg.R11)
    buf.Emit(X64.jeRel32 0)
    missPatches.Add(buf.Position - 4)

    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R9 (int32 icSlotByteOffsetOffset))
    emitHit()

    let notStringPos = buf.Position
    patchRel32 buf jneNotStringPatch notStringPos
    missPatches |> Seq.toList

let private emitFunctionCompanionOwnICFastPath (buf: CodeBuffer) (emitHit: unit -> unit) =
    let missPatches = ResizeArray<int>()

    buf.Emit(X64.cmpImm32 Reg.RDX 3)
    buf.Emit(X64.jneRel32 0)
    let jneNotFunctionPatch = buf.Position - 4

    buf.Emit(mov32RegMemDisp32 Reg.R10 Reg.R9 (int32 icSlotShapeIdOffset))
    buf.Emit(X64.cmpImm32 Reg.R10 functionPrototypeICGuardId)
    buf.Emit(X64.jeRel32 0)
    let jeFunctionPrototypeEntryPatch = buf.Position - 4

    buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.R8 8)          // function companion
    buf.Emit(X64.movRegReg Reg.RCX Reg.R11)
    buf.Emit(andImm32 Reg.RCX 7)
    buf.Emit(X64.testRegReg Reg.RCX Reg.RCX)
    buf.Emit(X64.jneRel32 0)
    missPatches.Add(buf.Position - 4)
    buf.Emit(X64.cmpImm32 Reg.R11 0)
    buf.Emit(X64.jeRel32 0)
    missPatches.Add(buf.Position - 4)

    buf.Emit(X64.addRegReg Reg.R11 Reg.R14)               // R11 = companion abs
    buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.R11 0)
    buf.Emit(X64.movRegReg Reg.R10 Reg.RCX)
    buf.Emit(andImm32 Reg.R10 0xFF)
    buf.Emit(X64.cmpImm32 Reg.R10 2)
    buf.Emit(X64.jneRel32 0)
    missPatches.Add(buf.Position - 4)

    buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.R11 4)         // companion shape ID
    buf.Emit(mov32RegMemDisp32 Reg.R10 Reg.R9 8)          // cached shape ID
    buf.Emit(X64.cmpRegReg32 Reg.RCX Reg.R10)
    buf.Emit(X64.jneRel32 0)
    missPatches.Add(buf.Position - 4)

    buf.Emit(mov32RegMemDisp32 Reg.R10 Reg.R9 20)
    buf.Emit(X64.testRegReg Reg.R10 Reg.R10)
    buf.Emit(X64.jneRel32 0)
    missPatches.Add(buf.Position - 4)

    buf.Emit(mov32RegMemDisp32 Reg.R10 Reg.R9 16)         // old object byteOffset = 8 + slot*4
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R11 8)         // companion Props ref
    buf.Emit(X64.addRegReg Reg.RAX Reg.R14)               // RAX = props abs
    buf.Emit(X64.subImm32 Reg.R10 4)                      // props slot offset = 4 + slot*4
    buf.Emit(movReg32MemSib Reg.RAX Reg.RAX Reg.R10)
    emitHit()

    let notFunctionPos = buf.Position
    patchRel32 buf jneNotFunctionPatch notFunctionPos
    patchRel32 buf jeFunctionPrototypeEntryPatch notFunctionPos
    missPatches |> Seq.toList

let private emitFunctionPrototypeICFastPath (buf: CodeBuffer) (emitHit: unit -> unit) =
    let missPatches = ResizeArray<int>()

    buf.Emit(X64.cmpImm32 Reg.RDX 3)
    buf.Emit(X64.jneRel32 0)
    let jneNotFunctionPatch = buf.Position - 4

    buf.Emit(mov32RegMemDisp32 Reg.R10 Reg.R9 (int32 icSlotShapeIdOffset))
    buf.Emit(X64.cmpImm32 Reg.R10 functionPrototypeICGuardId)
    buf.Emit(X64.jneRel32 0)
    missPatches.Add(buf.Position - 4)

    // This cache is only valid while the function has no heap companion object.
    // Own statics and Object.setPrototypeOf install one and force a slow lookup.
    buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.R8 8)
    buf.Emit(X64.testRegReg Reg.R11 Reg.R11)
    buf.Emit(X64.jeRel32 0)
    let jeNoCompanionPatch = buf.Position - 4
    buf.Emit(X64.movRegReg Reg.RCX Reg.R11)
    buf.Emit(andImm32 Reg.RCX 7)
    buf.Emit(X64.testRegReg Reg.RCX Reg.RCX)
    buf.Emit(X64.jeRel32 0)
    missPatches.Add(buf.Position - 4)
    let noHeapCompanionPos = buf.Position
    patchRel32 buf jeNoCompanionPatch noHeapCompanionPos

    buf.Emit(mov32RegMemDisp32 Reg.RDX Reg.R9 (int32 icSlotProtoValidityOffset))
    buf.Emit(X64.testRegReg Reg.RDX Reg.RDX)
    buf.Emit(X64.jeRel32 0)
    missPatches.Add(buf.Position - 4)

    buf.Emit(movRegMemDisp32 Reg.R11 Reg.R14 validityCellBaseDisp)
    buf.Emit(movReg32MemSib Reg.R11 Reg.R11 Reg.RDX)
    buf.Emit(X64.testRegReg Reg.R11 Reg.R11)
    buf.Emit(X64.jeRel32 0)
    missPatches.Add(buf.Position - 4)

    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R9 (int32 icSlotByteOffsetOffset))
    emitHit()

    let notFunctionPos = buf.Position
    patchRel32 buf jneNotFunctionPatch notFunctionPos
    missPatches |> Seq.toList

/// IC-aware named-read word.  Call-stream layout after the call site:
///   <symbol_idx: 4 bytes>
///   <ic_slot_addr: 8 bytes>
/// Fast path: tag-check obj, compare its shape ID to the cached shape (low 32
/// bits at slot+8), require ProtoValidity==0 (own property), and read the
/// cached value at obj + ByteOffset (slot+16).  Slow path: call ic_slow_get,
/// which performs the property lookup AND updates the IC slot for next time.
/// The propHash needed by ic_slow_get is pre-baked into the IC slot's metadata
/// tail by allocNamedReadICSlot.
let private compileNamedReadICWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    let typeErrorThrowAddr = Js.IR.LowCodeGen.getTypeErrorThrow()
    let icSlowGetAddr = Js.IR.LowCodeGen.getICSlowPath()
    let lengthSymbol = getNameSymbol "length"
    let prototypeSymbol = getNameSymbol "prototype"
    let objDynMapRefDisp = int32 Js.QuoteLang.TypedPtr.Offsets.ObjDynMapRef
    let dynMapCapacitySmiDisp = int32 Js.QuoteLang.TypedPtr.Offsets.DynMapCapacitySmi
    let dynMapBucketsDisp = int32 Js.QuoteLang.TypedPtr.Offsets.DynMapBuckets
    let arrayDataDisp = sbyte Js.QuoteLang.TypedPtr.Offsets.ArrayData
    let dynMapTag = int32 Js.QuoteLang.TypedPtr.Offsets.DynMapTag
    let largeArrayLengthSentinel = int32 Js.QuoteLang.TypedPtr.Offsets.LargeArrayLengthSentinel
    if icSlowGetAddr = 0L then
        failwith "BaselineV4 IC: ic_slow_get not yet compiled"

    // --- Read 12 bytes of immediates from the call stream ---
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R10 0)         // RAX = symbol_idx (4 bytes)
    buf.Emit(movRegMemDisp8 Reg.R9 Reg.R10 4y)            // R9 = ic_slot_addr (8 bytes)
    buf.Emit(X64.addImm32 Reg.R10 12)
    buf.Emit(X64.push Reg.R10)

    // --- Pop obj from the value stack ---
    buf.Emit(X64.subImm32 Reg.R13 8)
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 0y)

    // --- TypeError for undefined / null ---
    buf.Emit(X64.cmpImm32 Reg.RDI (int32 Js.Value.Tagged.jsUndefined))
    buf.Emit(X64.jeRel32 0)
    let jeUndefinedPatch = buf.Position - 4
    buf.Emit(X64.cmpImm32 Reg.RDI (int32 Js.Value.Tagged.jsNull))
    buf.Emit(X64.jeRel32 0)
    let jeNullPatch = buf.Position - 4

    // --- Tag check: only heap objects use the inline cache. ---
    buf.Emit(X64.movRegReg Reg.RDX Reg.RDI)
    buf.Emit(andImm32 Reg.RDX 7)
    buf.Emit(X64.testRegReg Reg.RDX Reg.RDX)
    buf.Emit(X64.jneRel32 0)
    let jneNonHeapPatch = buf.Position - 4

    // --- Heap: convert offset -> abs in R8.  Only ordinary objects store a
    // shape id at +4; functions/arrays/regexps have different layouts and must
    // use the slow builtin path.
    buf.Emit(X64.movRegReg Reg.R8 Reg.RDI)
    buf.Emit(X64.addRegReg Reg.R8 Reg.R14)                // R8 = abs(obj)

    // Follow forwarding headers (heap tag 7).  Arrays grown via `push` relocate
    // and leave a forwarding header at the old location while the holding
    // variable keeps the stale pointer; without this every read on such an
    // array bails to the obj_get_by_name slow builtin (measured ~100x slower
    // for `.length`).  obj_get_by_name/fn_apply already follow forwarding; the
    // inline IC must too.  Loop to chase multi-hop chains.  Updates RDI so the
    // ic_slow_get slow path also sees the resolved object.
    let fwdLoopPos = buf.Position
    buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.R8 0)          // RCX = header word
    buf.Emit(X64.movRegReg Reg.RDX Reg.RCX)
    buf.Emit(andImm32 Reg.RDX 0xFF)                       // RDX = heap tag
    buf.Emit(X64.cmpImm32 Reg.RDX 7)
    buf.Emit(X64.jneRel32 0)
    let jneNotForwardedPatch = buf.Position - 4
    buf.Emit([| 0x4Duy; 0x63uy; 0x58uy; 0x04uy |])        // movsxd r11, [r8+4] (forwarded offset)
    buf.Emit(X64.movRegReg Reg.RDI Reg.R11)               // live obj offset
    buf.Emit(X64.movRegReg Reg.R8 Reg.R11)
    buf.Emit(X64.addRegReg Reg.R8 Reg.R14)                // R8 = abs(live obj)
    buf.Emit(X64.jmpRel32 (fwdLoopPos - (buf.Position + 5)))
    patchRel32 buf jneNotForwardedPatch buf.Position

    // Arrays and strings do not use ordinary object shapes, but `length` is a
    // dominant hot read on large bundles. Keep all other receivers on the
    // existing semantic lookup path.
    buf.Emit(X64.cmpImm32 Reg.RAX lengthSymbol)
    buf.Emit(X64.jneRel32 0)
    let jneNotLengthFastPath = buf.Position - 4
    buf.Emit(X64.cmpImm32 Reg.RDX 4)
    buf.Emit(X64.jneRel32 0)
    let jneNotArrayLengthFastPath = buf.Position - 4
    buf.Emit(X64.shrImm Reg.RCX 16)
    // 0xFFFF length sentinel = large array; real 32-bit length is in the flat
    // large layout (+4). Jump to the inline large length path below.
    buf.Emit(X64.cmpImm32 Reg.RCX 0xFFFF)
    buf.Emit(X64.jeRel32 0)
    let jeArrayLengthSentinel = buf.Position - 4
    // Small array: length already in RCX.
    buf.Emit(X64.shlImm Reg.RCX 3)
    buf.Emit(X64.orImm32 Reg.RCX 1)
    buf.Emit(X64.movRegReg Reg.RAX Reg.RCX)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RCX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    // Large array: read 32-bit length from the flat layout (+4), smi-encode.
    patchRel32 buf jeArrayLengthSentinel buf.Position
    buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.R8 4)
    buf.Emit(X64.shlImm Reg.RCX 3)
    buf.Emit(X64.orImm32 Reg.RCX 1)
    buf.Emit(X64.movRegReg Reg.RAX Reg.RCX)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RCX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    let notArrayLengthFastPath = buf.Position
    patchRel32 buf jneNotArrayLengthFastPath notArrayLengthFastPath
    buf.Emit(X64.cmpImm32 Reg.RDX 1)
    buf.Emit(X64.jneRel32 0)
    let jneNotStringLengthFastPath = buf.Position - 4
    buf.Emit(X64.shrImm Reg.RCX 8)
    buf.Emit(X64.shlImm Reg.RCX 3)
    buf.Emit(X64.orImm32 Reg.RCX 1)
    buf.Emit(X64.movRegReg Reg.RAX Reg.RCX)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RCX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    let notLengthFastPath = buf.Position
    patchRel32 buf jneNotLengthFastPath notLengthFastPath
    patchRel32 buf jneNotStringLengthFastPath notLengthFastPath

    buf.Emit(X64.cmpImm32 Reg.RAX prototypeSymbol)
    buf.Emit(X64.jeRel32 0)
    let jePrototypeSkipCompanionICPatch = buf.Position - 4

    let stringProtoICMissPatches =
        emitStringPrimitiveProtoICFastPath buf (fun () ->
            buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
            buf.Emit(X64.addImm32 Reg.R13 8)
            buf.Emit(X64.ret()))

    let functionCompanionICMissPatches =
        emitFunctionCompanionOwnICFastPath buf (fun () ->
            buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
            buf.Emit(X64.addImm32 Reg.R13 8)
            buf.Emit(X64.ret()))
    let functionPrototypeICMissPatches =
        emitFunctionPrototypeICFastPath buf (fun () ->
            buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
            buf.Emit(X64.addImm32 Reg.R13 8)
            buf.Emit(X64.ret()))
    patchRel32 buf jePrototypeSkipCompanionICPatch buf.Position

    buf.Emit(X64.cmpImm32 Reg.RDX 2)
    buf.Emit(X64.jneRel32 0)
    let jneNonOrdinaryHeapPatch = buf.Position - 4
    buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.R8 4)          // RCX = shape ID (also kills tag=7 case)

    // --- Polymorphic own-data IC search. Entry0 may also hold the conservative
    // inherited-property cache; entries 1-3 are own-data only.
    let icMissPatches = ResizeArray<int>()
    let entryShapeOffset entry = int32 icSlotShapeIdOffset + entry * icSlotEntrySize
    let entryByteOffset entry = int32 icSlotByteOffsetOffset + entry * icSlotEntrySize
    let entryProtoOffset entry = int32 icSlotProtoValidityOffset + entry * icSlotEntrySize

    buf.Emit(mov32RegMemDisp32 Reg.RDX Reg.R9 (int32 icSlotEntryCountOffset))
    buf.Emit(X64.testRegReg Reg.RDX Reg.RDX)
    buf.Emit(X64.jeRel32 0)
    icMissPatches.Add(buf.Position - 4)

    buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.R9 (entryShapeOffset 0))
    buf.Emit(X64.cmpRegReg32 Reg.RCX Reg.R11)
    buf.Emit(X64.jeRel32 0)
    let jeEntry0Patch = buf.Position - 4
    buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.R9 (entryProtoOffset 0))
    buf.Emit(X64.cmpImm32 Reg.R11 ownDynMapICGuardId)
    buf.Emit(X64.jeRel32 0)
    let jeEntry0DynMapShapeMissPatch = buf.Position - 4

    let entry1SearchPos = buf.Position
    buf.Emit(X64.cmpImm32 Reg.RDX 1)
    buf.Emit(X64.jleRel32 0)
    icMissPatches.Add(buf.Position - 4)
    buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.R9 (entryShapeOffset 1))
    buf.Emit(X64.cmpRegReg32 Reg.RCX Reg.R11)
    buf.Emit(X64.jeRel32 0)
    let jeEntry1Patch = buf.Position - 4
    buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.R9 (entryProtoOffset 1))
    buf.Emit(X64.cmpImm32 Reg.R11 ownDynMapICGuardId)
    buf.Emit(X64.jeRel32 0)
    let jeEntry1DynMapShapeMissPatch = buf.Position - 4

    let entry2SearchPos = buf.Position
    buf.Emit(X64.cmpImm32 Reg.RDX 2)
    buf.Emit(X64.jleRel32 0)
    icMissPatches.Add(buf.Position - 4)
    buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.R9 (entryShapeOffset 2))
    buf.Emit(X64.cmpRegReg32 Reg.RCX Reg.R11)
    buf.Emit(X64.jeRel32 0)
    let jeEntry2Patch = buf.Position - 4
    buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.R9 (entryProtoOffset 2))
    buf.Emit(X64.cmpImm32 Reg.R11 ownDynMapICGuardId)
    buf.Emit(X64.jeRel32 0)
    let jeEntry2DynMapShapeMissPatch = buf.Position - 4

    let entry3SearchPos = buf.Position
    buf.Emit(X64.cmpImm32 Reg.RDX 3)
    buf.Emit(X64.jleRel32 0)
    icMissPatches.Add(buf.Position - 4)
    buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.R9 (entryShapeOffset 3))
    buf.Emit(X64.cmpRegReg32 Reg.RCX Reg.R11)
    buf.Emit(X64.jeRel32 0)
    let jeEntry3Patch = buf.Position - 4
    buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.R9 (entryProtoOffset 3))
    buf.Emit(X64.cmpImm32 Reg.R11 ownDynMapICGuardId)
    buf.Emit(X64.jeRel32 0)
    let jeEntry3DynMapShapeMissPatch = buf.Position - 4
    buf.Emit(X64.jmpRel32 0)
    icMissPatches.Add(buf.Position - 4)

    let emitOwnShapeEntryHit entry =
        buf.Emit(mov32RegMemDisp32 Reg.RDX Reg.R9 (entryByteOffset entry))
        buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R8 8)
        buf.Emit(X64.addRegReg Reg.RAX Reg.R14)
        buf.Emit(X64.subImm32 Reg.RDX 4)
        buf.Emit(movReg32MemSib Reg.RAX Reg.RAX Reg.RDX)
        buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
        buf.Emit(X64.addImm32 Reg.R13 8)
        buf.Emit(X64.ret())

    let dynMapContinueSearchPos entry =
        match entry with
        | 0 -> Some entry1SearchPos
        | 1 -> Some entry2SearchPos
        | 2 -> Some entry3SearchPos
        | _ -> None

    let patchDynMapShapeMiss entry dynMapPos =
        let patch =
            match entry with
            | 0 -> jeEntry0DynMapShapeMissPatch
            | 1 -> jeEntry1DynMapShapeMissPatch
            | 2 -> jeEntry2DynMapShapeMissPatch
            | 3 -> jeEntry3DynMapShapeMissPatch
            | _ -> failwith "invalid IC entry"
        patchRel32 buf patch dynMapPos

    let emitOwnDynMapEntryHit entry =
        let dynMissPatches = ResizeArray<int>()
        let dynHashProbePatches = ResizeArray<int>()

        buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R8 objDynMapRefDisp)
        buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
        buf.Emit(X64.jeRel32 0)
        dynMissPatches.Add(buf.Position - 4)
        buf.Emit(X64.movRegReg Reg.R11 Reg.RAX)
        buf.Emit(andImm32 Reg.R11 7)
        buf.Emit(X64.jneRel32 0)
        dynMissPatches.Add(buf.Position - 4)

        buf.Emit(X64.addRegReg Reg.RAX Reg.R14)                // RAX = dyn-map abs
        buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.RAX 0)
        buf.Emit(andImm32 Reg.R11 0xFF)
        buf.Emit(X64.cmpImm32 Reg.R11 dynMapTag)
        buf.Emit(X64.jneRel32 0)
        dynMissPatches.Add(buf.Position - 4)

        buf.Emit(mov32RegMemDisp32 Reg.RDX Reg.RAX dynMapBucketsDisp)
        buf.Emit(X64.testRegReg Reg.RDX Reg.RDX)
        buf.Emit(X64.jeRel32 0)
        dynMissPatches.Add(buf.Position - 4)
        buf.Emit(X64.movRegReg Reg.R11 Reg.RDX)
        buf.Emit(andImm32 Reg.R11 7)
        buf.Emit(X64.jneRel32 0)
        dynMissPatches.Add(buf.Position - 4)
        buf.Emit(X64.addRegReg Reg.RDX Reg.R14)                // RDX = bucket array abs

        buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.RDX 0)
        buf.Emit(X64.movRegReg Reg.R10 Reg.R11)
        buf.Emit(andImm32 Reg.R10 0xFF)
        buf.Emit(X64.cmpImm32 Reg.R10 4)
        buf.Emit(X64.jneRel32 0)
        dynMissPatches.Add(buf.Position - 4)
        // Dyn-map entries sit at arrayDataDisp for BOTH small and large buckets — the
        // QuoteLang readers use tailArr<JsArrayHeader> (offset 8) consistently, so a
        // "large" buckets array just stores entry0 over the large header's spare
        // fields. So do NOT bail on the large-array sentinel — proceed at
        // arrayDataDisp. The original `je miss` here disengaged the inline IC for
        // large dyn-maps (the +1.9s stride-4 regression and a pre-existing slow path).

        buf.Emit(mov32RegMemDisp32 Reg.R10 Reg.R9 ((entryShapeOffset entry) + 4))
        buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.R9 (entryByteOffset entry)) // cached bucket pair index
        buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.RAX dynMapCapacitySmiDisp)
        buf.Emit(X64.shrImm Reg.R11 3)
        buf.Emit(X64.shlImm Reg.R11 1)
        buf.Emit(X64.cmpRegReg Reg.RCX Reg.R11)
        buf.Emit(X64.jgeRel32 0)
        dynHashProbePatches.Add(buf.Position - 4)

        buf.Emit(movReg32MemSibDisp8 Reg.R11 Reg.RDX Reg.RCX 4 arrayDataDisp)
        buf.Emit(X64.cmpRegReg32 Reg.R11 Reg.R10)
        buf.Emit(X64.jneRel32 0)
        dynHashProbePatches.Add(buf.Position - 4)
        buf.Emit(X64.addImm32 Reg.RCX 1)
        buf.Emit(movReg32MemSibDisp8 Reg.RAX Reg.RDX Reg.RCX 4 arrayDataDisp)
        buf.Emit(X64.cmpImm32 Reg.RAX 0x7)
        buf.Emit(X64.jeRel32 0)
        dynMissPatches.Add(buf.Position - 4)
        buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
        buf.Emit(X64.addImm32 Reg.R13 8)
        buf.Emit(X64.ret())

        let hashProbePos = buf.Position
        for patch in dynHashProbePatches do
            patchRel32 buf patch hashProbePos
        buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.RAX dynMapCapacitySmiDisp)
        buf.Emit(X64.shrImm Reg.RAX 3)
        buf.Emit(X64.subImm32 Reg.RAX 1)                  // RAX = bucket mask
        buf.Emit(movRegMemDisp8 Reg.RCX Reg.R9 (sbyte Js.Runtime.Context.ICDataPropHashOffset))
        buf.Emit(andRegReg Reg.RCX Reg.RAX)               // RCX = bucket index
        let probeLoopPos = buf.Position
        buf.Emit(X64.movRegReg Reg.R11 Reg.RCX)
        buf.Emit(X64.shlImm Reg.R11 1)                    // pair index = bucket * 2
        buf.Emit(movReg32MemSibDisp8 Reg.R11 Reg.RDX Reg.R11 4 arrayDataDisp)
        buf.Emit(X64.testRegReg Reg.R11 Reg.R11)
        buf.Emit(X64.jeRel32 0)
        dynMissPatches.Add(buf.Position - 4)
        buf.Emit(X64.cmpRegReg32 Reg.R11 Reg.R10)
        buf.Emit(X64.jeRel32 0)
        let jeHashKeyFoundPatch = buf.Position - 4
        buf.Emit(X64.addImm32 Reg.RCX 1)
        buf.Emit(andRegReg Reg.RCX Reg.RAX)
        buf.Emit(X64.jmpRel32 (probeLoopPos - (buf.Position + 5)))
        let hashKeyFoundPos = buf.Position
        patchRel32 buf jeHashKeyFoundPatch hashKeyFoundPos
        buf.Emit(X64.movRegReg Reg.R11 Reg.RCX)
        buf.Emit(X64.shlImm Reg.R11 1)
        buf.Emit(X64.addImm32 Reg.R11 1)
        buf.Emit(movReg32MemSibDisp8 Reg.RAX Reg.RDX Reg.R11 4 arrayDataDisp)
        buf.Emit(X64.cmpImm32 Reg.RAX 0x7)
        buf.Emit(X64.jeRel32 0)
        dynMissPatches.Add(buf.Position - 4)
        buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
        buf.Emit(X64.addImm32 Reg.R13 8)
        buf.Emit(X64.ret())

        match dynMapContinueSearchPos entry with
        | Some continueSearchPos ->
            let resumeSearchPos = buf.Position
            for patch in dynMissPatches do
                patchRel32 buf patch resumeSearchPos
            buf.Emit(mov32RegMemDisp32 Reg.RDX Reg.R9 (int32 icSlotEntryCountOffset))
            buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.R8 4)
            buf.Emit(X64.jmpRel32 0)
            patchRel32 buf (buf.Position - 4) continueSearchPos
        | None ->
            for patch in dynMissPatches do
                icMissPatches.Add patch

    let emitEntryHit entry inheritedForEntry0 =
        buf.Emit(mov32RegMemDisp32 Reg.RDX Reg.R9 (entryProtoOffset entry))
        buf.Emit(X64.testRegReg Reg.RDX Reg.RDX)
        buf.Emit(X64.jeRel32 0)
        let jeOwnShapePatch = buf.Position - 4
        buf.Emit(X64.cmpImm32 Reg.RDX ownDynMapICGuardId)
        buf.Emit(X64.jeRel32 0)
        let jeDynMapPatch = buf.Position - 4
        if inheritedForEntry0 then
            buf.Emit(X64.jmpRel32 0)
            let inheritedPatch = buf.Position - 4
            let ownShapePos = buf.Position
            patchRel32 buf jeOwnShapePatch ownShapePos
            emitOwnShapeEntryHit entry
            let dynMapPos = buf.Position
            patchRel32 buf jeDynMapPatch dynMapPos
            patchDynMapShapeMiss entry dynMapPos
            emitOwnDynMapEntryHit entry
            Some inheritedPatch
        else
            buf.Emit(X64.jmpRel32 0)
            icMissPatches.Add(buf.Position - 4)
            let ownShapePos = buf.Position
            patchRel32 buf jeOwnShapePatch ownShapePos
            emitOwnShapeEntryHit entry
            let dynMapPos = buf.Position
            patchRel32 buf jeDynMapPatch dynMapPos
            patchDynMapShapeMiss entry dynMapPos
            emitOwnDynMapEntryHit entry
            None

    let entry0Pos = buf.Position
    patchRel32 buf jeEntry0Patch entry0Pos
    let entry0InheritedPatch =
        match emitEntryHit 0 true with
        | Some patch -> patch
        | None -> failwith "entry0 IC hit must expose inherited patch"

    let entry1Pos = buf.Position
    patchRel32 buf jeEntry1Patch entry1Pos
    emitEntryHit 1 false |> ignore

    let entry2Pos = buf.Position
    patchRel32 buf jeEntry2Patch entry2Pos
    emitEntryHit 2 false |> ignore

    let entry3Pos = buf.Position
    patchRel32 buf jeEntry3Patch entry3Pos
    emitEntryHit 3 false |> ignore

    // --- Inherited-property path: check validity cell at base+RDX.  If
    // the cell is non-zero, the cached value at slot+16 is still good. ---
    let inheritedPos = buf.Position
    patchRel32 buf entry0InheritedPatch inheritedPos
    buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.R9 (int32 icSlotReceiverProtoOffset))
    buf.Emit(X64.testRegReg Reg.R11 Reg.R11)
    buf.Emit(X64.jeRel32 0)
    let jeMissingProtoGuardPatch = buf.Position - 4
    buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.R8 8)
    buf.Emit(X64.addRegReg Reg.RCX Reg.R14)
    buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.RCX 4)
    buf.Emit(X64.cmpRegReg32 Reg.RCX Reg.R11)
    buf.Emit(X64.jneRel32 0)
    let jneProtoGuardPatch = buf.Position - 4
    buf.Emit(movRegMemDisp32 Reg.R11 Reg.R14 validityCellBaseDisp)
    buf.Emit(movReg32MemSib Reg.R11 Reg.R11 Reg.RDX)      // R11 = validityCellBase[RDX]
    buf.Emit(X64.testRegReg Reg.R11 Reg.R11)
    buf.Emit(X64.jeRel32 0)
    let jeInvalidCellPatch = buf.Position - 4
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R9 16)         // EAX = cached value (zero-extended)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())

    // --- Non-object slow path: primitives/arrays use the canonical name-aware
    // heap accessor. Function receivers have their own direct helper below;
    // ordinary object misses still go through ic_slow_get so the IC can be
    // populated.
    let nonOrdinaryHeapDispatchPos = buf.Position
    patchRel32 buf jneNonOrdinaryHeapPatch nonOrdinaryHeapDispatchPos
    buf.Emit(X64.cmpImm32 Reg.RDX 3)
    buf.Emit(X64.jeRel32 0)
    let jeFunctionHeapPatch = buf.Position - 4

    let namedSlowPos = buf.Position
    patchRel32 buf jneNonHeapPatch namedSlowPos

    // Non-ordinary receivers use the name-aware accessor because function
    // companion properties, arrays, and primitive prototypes need string-key
    // identity, not hash-only lookup.
    buf.Emit(movMemDisp32Reg Reg.R14 currentNameSymbolDisp Reg.RAX)
    buf.Emit(movRegMemDisp32 Reg.R11 Reg.R14 nameTableBaseDisp)
    buf.Emit(X64.shlImm Reg.RAX 4)
    buf.Emit(X64.addRegReg Reg.R11 Reg.RAX)
    buf.Emit(mov32RegMemDisp32 Reg.RSI Reg.R11 nameEntryStringBitsOffset)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitRootedRawBuiltinCall buf 8 2 "obj_get_by_name"
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    let namedSlowDoneJump = buf.Position
    buf.Emit(X64.jmpRel32 0)

    // Function receivers are common in Closure/Kevlar startup. Keep special
    // function fields on the exact helper path; other named reads use ic_slow_get
    // so Function.prototype methods can populate the function-prototype IC.
    let functionSlowPos = buf.Position
    patchRel32 buf jeFunctionHeapPatch functionSlowPos
    let functionSpecialPatches = ResizeArray<int>()
    for specialSymbol in [| prototypeSymbol; getNameSymbol "name"; getNameSymbol "__proto__"; lengthSymbol |] do
        buf.Emit(X64.cmpImm32 Reg.RAX specialSymbol)
        buf.Emit(X64.jeRel32 0)
        functionSpecialPatches.Add(buf.Position - 4)
    buf.Emit(X64.jmpRel32 0)
    let functionICSlowJump = buf.Position - 4
    let functionSpecialPos = buf.Position
    for patch in functionSpecialPatches do
        patchRel32 buf patch functionSpecialPos
    buf.Emit(movMemDisp32Reg Reg.R14 currentNameSymbolDisp Reg.RAX)
    buf.Emit(movRegMemDisp32 Reg.R11 Reg.R14 nameTableBaseDisp)
    buf.Emit(X64.shlImm Reg.RAX 4)
    buf.Emit(X64.addRegReg Reg.R11 Reg.RAX)
    buf.Emit(mov32RegMemDisp32 Reg.RSI Reg.R11 nameEntryStringBitsOffset)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitRootedRawBuiltinCall buf 8 2 "objGetFunctionByName"
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    let functionSlowDoneJump = buf.Position
    buf.Emit(X64.jmpRel32 0)

    // --- Ordinary object cold own-dyn-map probe. A large share of YouTube's
    // first-run named IC slow paths resolve to own dynamic-map properties. Try
    // that narrow case before the full semantic path scans shape/prototypes.
    let ownDynProbePos = buf.Position
    for patch in icMissPatches do
        patchRel32 buf patch ownDynProbePos
    patchRel32 buf jeMissingProtoGuardPatch ownDynProbePos
    patchRel32 buf jneProtoGuardPatch ownDynProbePos
    patchRel32 buf jeInvalidCellPatch ownDynProbePos

    let ownDynProbeMissPatches = ResizeArray<int>()
    buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.R8 objDynMapRefDisp)
    buf.Emit(X64.testRegReg Reg.R11 Reg.R11)
    buf.Emit(X64.jeRel32 0)
    ownDynProbeMissPatches.Add(buf.Position - 4)
    buf.Emit(andImm32 Reg.R11 7)
    buf.Emit(X64.jneRel32 0)
    ownDynProbeMissPatches.Add(buf.Position - 4)

    // Preserve the receiver, IC slot, and symbol index across the helper so a
    // miss can continue into ic_slow_get exactly as before. Use a 32-byte save
    // area to keep the call-frame alignment unchanged.
    buf.Emit(X64.subImm32 Reg.RSP 32)
    buf.Emit(movMemReg Reg.RSP Reg.R9)
    buf.Emit(movMemDisp8Reg Reg.RSP 8y Reg.RAX)
    buf.Emit(movMemDisp8Reg Reg.RSP 16y Reg.RDI)
    buf.Emit(movMemDisp32Reg Reg.R14 currentNameSymbolDisp Reg.RAX)
    buf.Emit(X64.movRegReg Reg.RSI Reg.R9)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitPushValueStackRootFrame buf 8
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    emitRawCall buf "ic_try_get_own_dynmap"
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 16)
    buf.Emit(X64.pop Reg.R13)
    emitPopValueStackRootFrame buf
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(X64.cmpImm32 Reg.RAX 0x7)
    buf.Emit(X64.jeRel32 0)
    let jeOwnDynProbeMissPatch = buf.Position - 4
    buf.Emit(X64.addImm32 Reg.RSP 32)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())

    let ownDynProbeRestorePos = buf.Position
    patchRel32 buf jeOwnDynProbeMissPatch ownDynProbeRestorePos
    buf.Emit(movRegMem Reg.R9 Reg.RSP)
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.RSP 8y)
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.RSP 16y)
    buf.Emit(X64.addImm32 Reg.RSP 32)

    // --- Full semantic slow path: shape mismatch / invalid validity cell.
    // Call ic_slow_get(obj, propHash, ic_slot_addr).  The builtin updates
    // the slot.
    let icSlowPos = buf.Position
    for patch in ownDynProbeMissPatches do
        patchRel32 buf patch icSlowPos
    for patch in stringProtoICMissPatches do
        patchRel32 buf patch icSlowPos
    for patch in functionCompanionICMissPatches do
        patchRel32 buf patch icSlowPos
    for patch in functionPrototypeICMissPatches do
        patchRel32 buf patch icSlowPos
    patchRel32 buf functionICSlowJump icSlowPos

    // --- Global read stub cache probe (own-data). Mirrors the own-dyn probe
    // above. The 32-byte save area also carries the IC slot across ic_slow_get so
    // the populate after the slow path can read the resulting per-site IC entry.
    buf.Emit(X64.subImm32 Reg.RSP 32)
    buf.Emit(movMemReg Reg.RSP Reg.R9)                 // [RSP]    = R9 (IC slot)
    buf.Emit(movMemDisp8Reg Reg.RSP 8y Reg.RAX)        // [RSP+8]  = RAX (symbol)
    buf.Emit(movMemDisp8Reg Reg.RSP 16y Reg.RDI)       // [RSP+16] = RDI (obj)
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.R9 (sbyte Js.Runtime.Context.ICDataPropHashOffset))  // RSI = propHash
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitPushValueStackRootFrame buf 8
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    emitRawCall buf "objStubProbe"
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 16)
    buf.Emit(X64.pop Reg.R13)
    emitPopValueStackRootFrame buf
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(X64.cmpImm32 Reg.RAX 0x7)
    buf.Emit(X64.jeRel32 0)
    let jeStubProbeMissPatch = buf.Position - 4
    // Stub HIT: pop save area, push value, return.
    buf.Emit(X64.addImm32 Reg.RSP 32)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    // Stub MISS: restore receiver/symbol/IC-slot, keep the save area on the stack,
    // and fall through to the ic_slow_get setup below.
    let stubProbeMissPos = buf.Position
    patchRel32 buf jeStubProbeMissPatch stubProbeMissPos
    buf.Emit(movRegMem Reg.R9 Reg.RSP)
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.RSP 8y)
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.RSP 16y)

    // Set CurrentNameSymbol (some downstream builtins use it as a fast-find hint).
    buf.Emit(movMemDisp32Reg Reg.R14 currentNameSymbolDisp Reg.RAX)

    // Load propHash from the IC slot metadata tail into RSI.
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.R9 (sbyte Js.Runtime.Context.ICDataPropHashOffset))

    // ic_slow_get(obj=rdi, propHash=rsi, icSlotAddr=rdx).
    buf.Emit(X64.movRegReg Reg.RDX Reg.R9)

    // Flush alloc ptr to context, push value-stack root frame, push args.
    // SysV pre-CALL alignment pad: 4 pushes (r13+3 args) would land pre-CALL
    // at 8 mod 16; pad -8 before the pushes to reach 0 mod 16.  Pad sits
    // below the args so the callee still reads args from `[rbp + 16 + i*8]`.
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitPushValueStackRootFrame buf 8
    buf.Emit(X64.subImm32 Reg.RSP 8)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    emitRawCallNativeAddr buf icSlowGetAddr
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 24)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.addImm32 Reg.RSP 8)
    emitPopValueStackRootFrame buf
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)

    // --- Populate the global read stub cache from the resulting own-data per-site
    // IC entry. The 32-byte save area (from the stub probe above) still holds the
    // IC slot at [RSP]. Stash the result, call objStubStoreFromIC(propHash, icSlot),
    // restore the result, pop the save area. The non-ordinary paths jump to
    // afterSlowLookupPos below (skipping this) and never set up a save area.
    buf.Emit(movMemDisp8Reg Reg.RSP 24y Reg.RAX)       // [RSP+24] = result
    buf.Emit(movRegMem Reg.R9 Reg.RSP)                 // R9 = IC slot (from save)
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.R9 (sbyte Js.Runtime.Context.ICDataPropHashOffset))  // RDI = propHash
    buf.Emit(X64.movRegReg Reg.RSI Reg.R9)             // RSI = IC slot
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitPushValueStackRootFrame buf 8
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    emitRawCall buf "objStubStoreFromIC"
    buf.Emit(X64.addImm32 Reg.RSP 16)
    buf.Emit(X64.pop Reg.R13)
    emitPopValueStackRootFrame buf
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.RSP 24y)       // RAX = result (restored)
    buf.Emit(X64.addImm32 Reg.RSP 32)                  // pop save area

    let afterSlowLookupPos = buf.Position
    patchRel32 buf (namedSlowDoneJump + 1) afterSlowLookupPos
    patchRel32 buf (functionSlowDoneJump + 1) afterSlowLookupPos

    // ic_slow_get returns 0x7 (Reserved2 tag) when it found an accessor; the
    // getter function + thisObj have been stashed in context state.  Invoke
    // the getter trampoline to actually run the JS getter.
    buf.Emit(X64.cmpImm32 Reg.RAX 0x7)
    buf.Emit(X64.jneRel32 0)
    let jneNotAccessorPatch = buf.Position - 4
    buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitPushValueStackRootFrame buf 8
    // Same SysV pad rationale: 2 pushes here would also need the pad.
    buf.Emit(X64.subImm32 Reg.RSP 8)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.RDI)
    emitRawCall buf "invoke_accessor_getter"
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 8)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.addImm32 Reg.RSP 8)
    emitPopValueStackRootFrame buf
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    let notAccessorPos = buf.Position
    patchRel32 buf jneNotAccessorPatch notAccessorPos

    // Push result, return.
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())

    // --- TypeError path for undefined / null receivers. ---
    let throwPos = buf.Position
    patchRel32 buf jeUndefinedPatch throwPos
    patchRel32 buf jeNullPatch throwPos
    emitTypeErrorDiagFromICSlot buf 1L
    buf.Emit(X64.push Reg.RDI)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 typeErrorThrowAddr))
    buf.Emit(X64.callReg Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 8)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())

    writePerfMappedBuffer jit "b4_compileNamedReadICWord" buf

let private compileMethodNamedReadWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    let typeErrorThrowAddr = Js.IR.LowCodeGen.getTypeErrorThrow()
    let emitResultWithReceiver () =
        buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 -8y)
        buf.Emit(movMemDisp8Reg Reg.R13 -8y Reg.RAX)
        buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RDI)
        buf.Emit(X64.addImm32 Reg.R13 8)
        buf.Emit(X64.ret())

    buf.Emit(X64.pop Reg.R10)
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R10 0)
    buf.Emit(X64.addImm32 Reg.R10 4)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(movMemDisp32Reg Reg.R14 currentNameSymbolDisp Reg.RAX)
    buf.Emit(movRegMemDisp32 Reg.R11 Reg.R14 nameTableBaseDisp)
    buf.Emit(X64.shlImm Reg.RAX 4)
    buf.Emit(X64.addRegReg Reg.R11 Reg.RAX)
    buf.Emit(mov32RegMemDisp32 Reg.RSI Reg.R11 nameEntryStringBitsOffset)
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 -8y)
    buf.Emit(X64.cmpImm32 Reg.RDI (int32 Js.Value.Tagged.jsUndefined))
    buf.Emit(X64.jeRel32 0)
    let jeUndefinedPatch = buf.Position - 4
    buf.Emit(X64.cmpImm32 Reg.RDI (int32 Js.Value.Tagged.jsNull))
    buf.Emit(X64.jeRel32 0)
    let jeNullPatch = buf.Position - 4
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitRootedRawBuiltinCall buf 0 2 "obj_get_by_name"
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    emitInvokeAccessorGetterIfNeeded buf 0
    emitResultWithReceiver ()

    let throwPos = buf.Position
    patchRel32 buf jeUndefinedPatch throwPos
    patchRel32 buf jeNullPatch throwPos
    emitTypeErrorDiagFromNameEntry buf 5L
    buf.Emit(X64.push Reg.RDI)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 typeErrorThrowAddr))
    buf.Emit(X64.callReg Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 8)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
    emitResultWithReceiver ()
    writePerfMappedBuffer jit "b4_compileMethodNamedReadWord" buf

/// IC-aware method-named-read word.  Looks up obj.method using the emitted
/// site's IC slot.  Output convention: replaces the obj at the top of the
/// value stack with [closure, obj] (so the call site has the closure and
/// receiver in standard order).
///
/// Call-stream layout:
///   <symbol_idx: 4 bytes>
///   <ic_slot_addr: 8 bytes>
let private compileMethodNamedReadICWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    let typeErrorThrowAddr = Js.IR.LowCodeGen.getTypeErrorThrow()
    let icSlowGetAddr = Js.IR.LowCodeGen.getICSlowPath()
    let lengthSymbol = getNameSymbol "length"
    let prototypeSymbol = getNameSymbol "prototype"
    let objDynMapRefDisp = int32 Js.QuoteLang.TypedPtr.Offsets.ObjDynMapRef
    let dynMapCapacitySmiDisp = int32 Js.QuoteLang.TypedPtr.Offsets.DynMapCapacitySmi
    let dynMapBucketsDisp = int32 Js.QuoteLang.TypedPtr.Offsets.DynMapBuckets
    let arrayDataDisp = sbyte Js.QuoteLang.TypedPtr.Offsets.ArrayData
    let dynMapTag = int32 Js.QuoteLang.TypedPtr.Offsets.DynMapTag
    let largeArrayLengthSentinel = int32 Js.QuoteLang.TypedPtr.Offsets.LargeArrayLengthSentinel
    if icSlowGetAddr = 0L then
        failwith "BaselineV4 method IC: ic_slow_get not yet compiled"

    /// Emit "result-with-receiver" tail: closure (RAX) → at -8, receiver (was
    /// at -8) → at 0, R13 += 8.
    let emitResultWithReceiver () =
        buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 -8y)
        buf.Emit(movMemDisp8Reg Reg.R13 -8y Reg.RAX)
        buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RDI)
        buf.Emit(X64.addImm32 Reg.R13 8)
        buf.Emit(X64.ret())

    // --- Read 12 bytes of immediates. ---
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R10 0)
    buf.Emit(movRegMemDisp8 Reg.R9 Reg.R10 4y)
    buf.Emit(X64.addImm32 Reg.R10 12)
    buf.Emit(X64.push Reg.R10)

    // --- Peek obj from the value stack (don't pop). ---
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 -8y)

    // --- TypeError for undefined / null. ---
    buf.Emit(X64.cmpImm32 Reg.RDI (int32 Js.Value.Tagged.jsUndefined))
    buf.Emit(X64.jeRel32 0)
    let jeUndefinedPatch = buf.Position - 4
    buf.Emit(X64.cmpImm32 Reg.RDI (int32 Js.Value.Tagged.jsNull))
    buf.Emit(X64.jeRel32 0)
    let jeNullPatch = buf.Position - 4

    // --- Tag check: heap only. ---
    buf.Emit(X64.movRegReg Reg.RDX Reg.RDI)
    buf.Emit(andImm32 Reg.RDX 7)
    buf.Emit(X64.testRegReg Reg.RDX Reg.RDX)
    buf.Emit(X64.jneRel32 0)
    let jneNonHeapPatch = buf.Position - 4

    // --- Convert to abs in R8.  Only ordinary objects store a shape id at +4;
    // functions/arrays/regexps have different layouts and must use slow path.
    buf.Emit(X64.movRegReg Reg.R8 Reg.RDI)
    buf.Emit(X64.addRegReg Reg.R8 Reg.R14)
    buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.R8 0)
    buf.Emit(X64.movRegReg Reg.RDX Reg.RCX)
    buf.Emit(andImm32 Reg.RDX 0xFF)
    buf.Emit(X64.cmpImm32 Reg.RAX prototypeSymbol)
    buf.Emit(X64.jeRel32 0)
    let jePrototypeSkipCompanionICPatch = buf.Position - 4

    let stringProtoICMissPatches =
        emitStringPrimitiveProtoICFastPath buf (fun () -> emitResultWithReceiver ())
    let functionCompanionICMissPatches =
        emitFunctionCompanionOwnICFastPath buf (fun () -> emitResultWithReceiver ())
    let functionPrototypeICMissPatches =
        emitFunctionPrototypeICFastPath buf (fun () -> emitResultWithReceiver ())
    patchRel32 buf jePrototypeSkipCompanionICPatch buf.Position
    buf.Emit(X64.cmpImm32 Reg.RDX 2)
    buf.Emit(X64.jneRel32 0)
    let jneNonOrdinaryHeapPatch = buf.Position - 4
    buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.R8 4)

    // --- Polymorphic own-data IC search. Entry0 may also be the conservative
    // inherited-property cache; entries 1-3 are own-data only.
    let icMissPatches = ResizeArray<int>()
    let entryShapeOffset entry = int32 icSlotShapeIdOffset + entry * icSlotEntrySize
    let entryByteOffset entry = int32 icSlotByteOffsetOffset + entry * icSlotEntrySize
    let entryProtoOffset entry = int32 icSlotProtoValidityOffset + entry * icSlotEntrySize

    buf.Emit(mov32RegMemDisp32 Reg.RDX Reg.R9 (int32 icSlotEntryCountOffset))
    buf.Emit(X64.testRegReg Reg.RDX Reg.RDX)
    buf.Emit(X64.jeRel32 0)
    icMissPatches.Add(buf.Position - 4)

    buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.R9 (entryShapeOffset 0))
    buf.Emit(X64.cmpRegReg32 Reg.RCX Reg.R11)
    buf.Emit(X64.jeRel32 0)
    let jeEntry0Patch = buf.Position - 4
    buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.R9 (entryProtoOffset 0))
    buf.Emit(X64.cmpImm32 Reg.R11 ownDynMapICGuardId)
    buf.Emit(X64.jeRel32 0)
    let jeEntry0DynMapShapeMissPatch = buf.Position - 4

    let entry1SearchPos = buf.Position
    buf.Emit(X64.cmpImm32 Reg.RDX 1)
    buf.Emit(X64.jleRel32 0)
    icMissPatches.Add(buf.Position - 4)
    buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.R9 (entryShapeOffset 1))
    buf.Emit(X64.cmpRegReg32 Reg.RCX Reg.R11)
    buf.Emit(X64.jeRel32 0)
    let jeEntry1Patch = buf.Position - 4
    buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.R9 (entryProtoOffset 1))
    buf.Emit(X64.cmpImm32 Reg.R11 ownDynMapICGuardId)
    buf.Emit(X64.jeRel32 0)
    let jeEntry1DynMapShapeMissPatch = buf.Position - 4

    let entry2SearchPos = buf.Position
    buf.Emit(X64.cmpImm32 Reg.RDX 2)
    buf.Emit(X64.jleRel32 0)
    icMissPatches.Add(buf.Position - 4)
    buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.R9 (entryShapeOffset 2))
    buf.Emit(X64.cmpRegReg32 Reg.RCX Reg.R11)
    buf.Emit(X64.jeRel32 0)
    let jeEntry2Patch = buf.Position - 4
    buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.R9 (entryProtoOffset 2))
    buf.Emit(X64.cmpImm32 Reg.R11 ownDynMapICGuardId)
    buf.Emit(X64.jeRel32 0)
    let jeEntry2DynMapShapeMissPatch = buf.Position - 4

    let entry3SearchPos = buf.Position
    buf.Emit(X64.cmpImm32 Reg.RDX 3)
    buf.Emit(X64.jleRel32 0)
    icMissPatches.Add(buf.Position - 4)
    buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.R9 (entryShapeOffset 3))
    buf.Emit(X64.cmpRegReg32 Reg.RCX Reg.R11)
    buf.Emit(X64.jeRel32 0)
    let jeEntry3Patch = buf.Position - 4
    buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.R9 (entryProtoOffset 3))
    buf.Emit(X64.cmpImm32 Reg.R11 ownDynMapICGuardId)
    buf.Emit(X64.jeRel32 0)
    let jeEntry3DynMapShapeMissPatch = buf.Position - 4
    buf.Emit(X64.jmpRel32 0)
    icMissPatches.Add(buf.Position - 4)

    let emitOwnShapeEntryHit entry =
        buf.Emit(mov32RegMemDisp32 Reg.RDX Reg.R9 (entryByteOffset entry))
        buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R8 8)
        buf.Emit(X64.addRegReg Reg.RAX Reg.R14)
        buf.Emit(X64.subImm32 Reg.RDX 4)
        buf.Emit(movReg32MemSib Reg.RAX Reg.RAX Reg.RDX)
        emitResultWithReceiver ()

    let dynMapContinueSearchPos entry =
        match entry with
        | 0 -> Some entry1SearchPos
        | 1 -> Some entry2SearchPos
        | 2 -> Some entry3SearchPos
        | _ -> None

    let patchDynMapShapeMiss entry dynMapPos =
        let patch =
            match entry with
            | 0 -> jeEntry0DynMapShapeMissPatch
            | 1 -> jeEntry1DynMapShapeMissPatch
            | 2 -> jeEntry2DynMapShapeMissPatch
            | 3 -> jeEntry3DynMapShapeMissPatch
            | _ -> failwith "invalid IC entry"
        patchRel32 buf patch dynMapPos

    let emitOwnDynMapEntryHit entry =
        let dynMissPatches = ResizeArray<int>()
        let dynHashProbePatches = ResizeArray<int>()

        buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R8 objDynMapRefDisp)
        buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
        buf.Emit(X64.jeRel32 0)
        dynMissPatches.Add(buf.Position - 4)
        buf.Emit(X64.movRegReg Reg.R11 Reg.RAX)
        buf.Emit(andImm32 Reg.R11 7)
        buf.Emit(X64.jneRel32 0)
        dynMissPatches.Add(buf.Position - 4)

        buf.Emit(X64.addRegReg Reg.RAX Reg.R14)
        buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.RAX 0)
        buf.Emit(andImm32 Reg.R11 0xFF)
        buf.Emit(X64.cmpImm32 Reg.R11 dynMapTag)
        buf.Emit(X64.jneRel32 0)
        dynMissPatches.Add(buf.Position - 4)

        buf.Emit(mov32RegMemDisp32 Reg.RDX Reg.RAX dynMapBucketsDisp)
        buf.Emit(X64.testRegReg Reg.RDX Reg.RDX)
        buf.Emit(X64.jeRel32 0)
        dynMissPatches.Add(buf.Position - 4)
        buf.Emit(X64.movRegReg Reg.R11 Reg.RDX)
        buf.Emit(andImm32 Reg.R11 7)
        buf.Emit(X64.jneRel32 0)
        dynMissPatches.Add(buf.Position - 4)
        buf.Emit(X64.addRegReg Reg.RDX Reg.R14)

        buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.RDX 0)
        buf.Emit(X64.movRegReg Reg.R10 Reg.R11)
        buf.Emit(andImm32 Reg.R10 0xFF)
        buf.Emit(X64.cmpImm32 Reg.R10 4)
        buf.Emit(X64.jneRel32 0)
        dynMissPatches.Add(buf.Position - 4)
        // Dyn-map entries sit at arrayDataDisp for BOTH small and large buckets — the
        // QuoteLang readers use tailArr<JsArrayHeader> (offset 8) consistently, so a
        // "large" buckets array just stores entry0 over the large header's spare
        // fields. So do NOT bail on the large-array sentinel — proceed at
        // arrayDataDisp. The original `je miss` here disengaged the inline IC for
        // large dyn-maps (the +1.9s stride-4 regression and a pre-existing slow path).

        buf.Emit(mov32RegMemDisp32 Reg.R10 Reg.R9 ((entryShapeOffset entry) + 4))
        buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.R9 (entryByteOffset entry))
        buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.RAX dynMapCapacitySmiDisp)
        buf.Emit(X64.shrImm Reg.R11 3)
        buf.Emit(X64.shlImm Reg.R11 1)
        buf.Emit(X64.cmpRegReg Reg.RCX Reg.R11)
        buf.Emit(X64.jgeRel32 0)
        dynHashProbePatches.Add(buf.Position - 4)

        buf.Emit(movReg32MemSibDisp8 Reg.R11 Reg.RDX Reg.RCX 4 arrayDataDisp)
        buf.Emit(X64.cmpRegReg32 Reg.R11 Reg.R10)
        buf.Emit(X64.jneRel32 0)
        dynHashProbePatches.Add(buf.Position - 4)
        buf.Emit(X64.addImm32 Reg.RCX 1)
        buf.Emit(movReg32MemSibDisp8 Reg.RAX Reg.RDX Reg.RCX 4 arrayDataDisp)
        buf.Emit(X64.cmpImm32 Reg.RAX 0x7)
        buf.Emit(X64.jeRel32 0)
        dynMissPatches.Add(buf.Position - 4)
        emitResultWithReceiver ()

        let hashProbePos = buf.Position
        for patch in dynHashProbePatches do
            patchRel32 buf patch hashProbePos
        buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.RAX dynMapCapacitySmiDisp)
        buf.Emit(X64.shrImm Reg.RAX 3)
        buf.Emit(X64.subImm32 Reg.RAX 1)
        buf.Emit(movRegMemDisp8 Reg.RCX Reg.R9 (sbyte Js.Runtime.Context.ICDataPropHashOffset))
        buf.Emit(andRegReg Reg.RCX Reg.RAX)
        let probeLoopPos = buf.Position
        buf.Emit(X64.movRegReg Reg.R11 Reg.RCX)
        buf.Emit(X64.shlImm Reg.R11 1)                    // pair index = bucket * 2
        buf.Emit(movReg32MemSibDisp8 Reg.R11 Reg.RDX Reg.R11 4 arrayDataDisp)
        buf.Emit(X64.testRegReg Reg.R11 Reg.R11)
        buf.Emit(X64.jeRel32 0)
        dynMissPatches.Add(buf.Position - 4)
        buf.Emit(X64.cmpRegReg32 Reg.R11 Reg.R10)
        buf.Emit(X64.jeRel32 0)
        let jeHashKeyFoundPatch = buf.Position - 4
        buf.Emit(X64.addImm32 Reg.RCX 1)
        buf.Emit(andRegReg Reg.RCX Reg.RAX)
        buf.Emit(X64.jmpRel32 (probeLoopPos - (buf.Position + 5)))
        let hashKeyFoundPos = buf.Position
        patchRel32 buf jeHashKeyFoundPatch hashKeyFoundPos
        buf.Emit(X64.movRegReg Reg.R11 Reg.RCX)
        buf.Emit(X64.shlImm Reg.R11 1)
        buf.Emit(X64.addImm32 Reg.R11 1)
        buf.Emit(movReg32MemSibDisp8 Reg.RAX Reg.RDX Reg.R11 4 arrayDataDisp)
        buf.Emit(X64.cmpImm32 Reg.RAX 0x7)
        buf.Emit(X64.jeRel32 0)
        dynMissPatches.Add(buf.Position - 4)
        emitResultWithReceiver ()

        match dynMapContinueSearchPos entry with
        | Some continueSearchPos ->
            let resumeSearchPos = buf.Position
            for patch in dynMissPatches do
                patchRel32 buf patch resumeSearchPos
            buf.Emit(mov32RegMemDisp32 Reg.RDX Reg.R9 (int32 icSlotEntryCountOffset))
            buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.R8 4)
            buf.Emit(X64.jmpRel32 0)
            patchRel32 buf (buf.Position - 4) continueSearchPos
        | None ->
            for patch in dynMissPatches do
                icMissPatches.Add patch

    let emitEntryHit entry inheritedForEntry0 =
        buf.Emit(mov32RegMemDisp32 Reg.RDX Reg.R9 (entryProtoOffset entry))
        buf.Emit(X64.testRegReg Reg.RDX Reg.RDX)
        buf.Emit(X64.jeRel32 0)
        let jeOwnShapePatch = buf.Position - 4
        buf.Emit(X64.cmpImm32 Reg.RDX ownDynMapICGuardId)
        buf.Emit(X64.jeRel32 0)
        let jeDynMapPatch = buf.Position - 4
        if inheritedForEntry0 then
            buf.Emit(X64.jmpRel32 0)
            let inheritedPatch = buf.Position - 4
            let ownShapePos = buf.Position
            patchRel32 buf jeOwnShapePatch ownShapePos
            emitOwnShapeEntryHit entry
            let dynMapPos = buf.Position
            patchRel32 buf jeDynMapPatch dynMapPos
            patchDynMapShapeMiss entry dynMapPos
            emitOwnDynMapEntryHit entry
            Some inheritedPatch
        else
            buf.Emit(X64.jmpRel32 0)
            icMissPatches.Add(buf.Position - 4)
            let ownShapePos = buf.Position
            patchRel32 buf jeOwnShapePatch ownShapePos
            emitOwnShapeEntryHit entry
            let dynMapPos = buf.Position
            patchRel32 buf jeDynMapPatch dynMapPos
            patchDynMapShapeMiss entry dynMapPos
            emitOwnDynMapEntryHit entry
            None

    let entry0Pos = buf.Position
    patchRel32 buf jeEntry0Patch entry0Pos
    let entry0InheritedPatch =
        match emitEntryHit 0 true with
        | Some patch -> patch
        | None -> failwith "entry0 method IC hit must expose inherited patch"

    let entry1Pos = buf.Position
    patchRel32 buf jeEntry1Patch entry1Pos
    emitEntryHit 1 false |> ignore

    let entry2Pos = buf.Position
    patchRel32 buf jeEntry2Patch entry2Pos
    emitEntryHit 2 false |> ignore

    let entry3Pos = buf.Position
    patchRel32 buf jeEntry3Patch entry3Pos
    emitEntryHit 3 false |> ignore

    // --- Inherited-property hit via validity cell. ---
    let inheritedPos = buf.Position
    patchRel32 buf entry0InheritedPatch inheritedPos
    buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.R9 (int32 icSlotReceiverProtoOffset))
    buf.Emit(X64.testRegReg Reg.R11 Reg.R11)
    buf.Emit(X64.jeRel32 0)
    let jeMissingProtoGuardPatch = buf.Position - 4
    buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.R8 8)
    buf.Emit(X64.addRegReg Reg.RCX Reg.R14)
    buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.RCX 4)
    buf.Emit(X64.cmpRegReg32 Reg.RCX Reg.R11)
    buf.Emit(X64.jneRel32 0)
    let jneProtoGuardPatch = buf.Position - 4
    buf.Emit(movRegMemDisp32 Reg.R11 Reg.R14 validityCellBaseDisp)
    buf.Emit(movReg32MemSib Reg.R11 Reg.R11 Reg.RDX)
    buf.Emit(X64.testRegReg Reg.R11 Reg.R11)
    buf.Emit(X64.jeRel32 0)
    let jeInvalidCellPatch = buf.Position - 4
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R9 16)
    emitResultWithReceiver ()

    // --- Non-object slow path: primitives/arrays use the canonical name-aware
    // heap accessor. Function receivers have their own direct helper below;
    // ordinary object misses still go through ic_slow_get so the IC can be
    // populated.
    let nonOrdinaryHeapDispatchPos = buf.Position
    patchRel32 buf jneNonOrdinaryHeapPatch nonOrdinaryHeapDispatchPos
    buf.Emit(X64.cmpImm32 Reg.RDX 3)
    buf.Emit(X64.jeRel32 0)
    let jeFunctionHeapPatch = buf.Position - 4

    let namedSlowPos = buf.Position
    patchRel32 buf jneNonHeapPatch namedSlowPos

    // Non-ordinary receivers use the name-aware accessor because function
    // companion properties, arrays, and primitive prototypes need string-key
    // identity, not hash-only lookup.
    buf.Emit(movMemDisp32Reg Reg.R14 currentNameSymbolDisp Reg.RAX)
    buf.Emit(movRegMemDisp32 Reg.R11 Reg.R14 nameTableBaseDisp)
    buf.Emit(X64.shlImm Reg.RAX 4)
    buf.Emit(X64.addRegReg Reg.R11 Reg.RAX)
    buf.Emit(mov32RegMemDisp32 Reg.RSI Reg.R11 nameEntryStringBitsOffset)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitRootedRawBuiltinCall buf 0 2 "obj_get_by_name"
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    let namedSlowDoneJump = buf.Position
    buf.Emit(X64.jmpRel32 0)

    // Function receivers are common in Closure/Kevlar startup. Keep special
    // function fields on the exact helper path; other named reads use ic_slow_get
    // so Function.prototype methods can populate the function-prototype IC.
    let functionSlowPos = buf.Position
    patchRel32 buf jeFunctionHeapPatch functionSlowPos
    let functionSpecialPatches = ResizeArray<int>()
    for specialSymbol in [| prototypeSymbol; getNameSymbol "name"; getNameSymbol "__proto__"; lengthSymbol |] do
        buf.Emit(X64.cmpImm32 Reg.RAX specialSymbol)
        buf.Emit(X64.jeRel32 0)
        functionSpecialPatches.Add(buf.Position - 4)
    buf.Emit(X64.jmpRel32 0)
    let functionICSlowJump = buf.Position - 4
    let functionSpecialPos = buf.Position
    for patch in functionSpecialPatches do
        patchRel32 buf patch functionSpecialPos
    buf.Emit(movMemDisp32Reg Reg.R14 currentNameSymbolDisp Reg.RAX)
    buf.Emit(movRegMemDisp32 Reg.R11 Reg.R14 nameTableBaseDisp)
    buf.Emit(X64.shlImm Reg.RAX 4)
    buf.Emit(X64.addRegReg Reg.R11 Reg.RAX)
    buf.Emit(mov32RegMemDisp32 Reg.RSI Reg.R11 nameEntryStringBitsOffset)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitRootedRawBuiltinCall buf 0 2 "objGetFunctionByName"
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    let functionSlowDoneJump = buf.Position
    buf.Emit(X64.jmpRel32 0)

    // --- Ordinary object cold own-dyn-map probe. Method reads (`o.m()`) use a
    // receiver-preserving result shape, but the lookup can take the same narrow
    // own dynamic-map fast probe as plain named reads before the full semantic
    // IC slow path.
    let ownDynProbePos = buf.Position
    for patch in icMissPatches do
        patchRel32 buf patch ownDynProbePos
    patchRel32 buf jeMissingProtoGuardPatch ownDynProbePos
    patchRel32 buf jneProtoGuardPatch ownDynProbePos
    patchRel32 buf jeInvalidCellPatch ownDynProbePos

    let ownDynProbeMissPatches = ResizeArray<int>()
    buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.R8 objDynMapRefDisp)
    buf.Emit(X64.testRegReg Reg.R11 Reg.R11)
    buf.Emit(X64.jeRel32 0)
    ownDynProbeMissPatches.Add(buf.Position - 4)
    buf.Emit(andImm32 Reg.R11 7)
    buf.Emit(X64.jneRel32 0)
    ownDynProbeMissPatches.Add(buf.Position - 4)

    // Preserve the receiver, IC slot, and symbol index across the helper so a
    // miss can continue into ic_slow_get exactly as before. The receiver remains
    // live on the value stack for method reads, so the root frame consumes 0.
    buf.Emit(X64.subImm32 Reg.RSP 32)
    buf.Emit(movMemReg Reg.RSP Reg.R9)
    buf.Emit(movMemDisp8Reg Reg.RSP 8y Reg.RAX)
    buf.Emit(movMemDisp8Reg Reg.RSP 16y Reg.RDI)
    buf.Emit(movMemDisp32Reg Reg.R14 currentNameSymbolDisp Reg.RAX)
    buf.Emit(X64.movRegReg Reg.RSI Reg.R9)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitPushValueStackRootFrame buf 0
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    emitRawCall buf "ic_try_get_own_dynmap"
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 16)
    buf.Emit(X64.pop Reg.R13)
    emitPopValueStackRootFrame buf
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(X64.cmpImm32 Reg.RAX 0x7)
    buf.Emit(X64.jeRel32 0)
    let jeOwnDynProbeMissPatch = buf.Position - 4
    buf.Emit(X64.addImm32 Reg.RSP 32)
    emitResultWithReceiver ()

    let ownDynProbeRestorePos = buf.Position
    patchRel32 buf jeOwnDynProbeMissPatch ownDynProbeRestorePos
    buf.Emit(movRegMem Reg.R9 Reg.RSP)
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.RSP 8y)
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.RSP 16y)
    buf.Emit(X64.addImm32 Reg.RSP 32)

    // --- Ordinary object slow path: call ic_slow_get to look up + populate IC. ---
    let icSlowPos = buf.Position
    for patch in ownDynProbeMissPatches do
        patchRel32 buf patch icSlowPos
    for patch in stringProtoICMissPatches do
        patchRel32 buf patch icSlowPos
    for patch in functionCompanionICMissPatches do
        patchRel32 buf patch icSlowPos
    for patch in functionPrototypeICMissPatches do
        patchRel32 buf patch icSlowPos
    patchRel32 buf functionICSlowJump icSlowPos

    // Set CurrentNameSymbol for downstream builtins.
    buf.Emit(movMemDisp32Reg Reg.R14 currentNameSymbolDisp Reg.RAX)

    // propHash from the IC slot metadata tail, ic_slot_addr in R9.
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.R9 (sbyte Js.Runtime.Context.ICDataPropHashOffset))
    buf.Emit(X64.movRegReg Reg.RDX Reg.R9)

    // SysV alignment pad before the 4 pushes — see compileNamedReadICWord
    // for rationale.  Pad below args so callee can still read them at
    // `[rbp + 16 + i*8]`.
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitPushValueStackRootFrame buf 0
    buf.Emit(X64.subImm32 Reg.RSP 8)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    emitRawCallNativeAddr buf icSlowGetAddr
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 24)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.addImm32 Reg.RSP 8)
    emitPopValueStackRootFrame buf
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)

    let afterSlowLookupPos = buf.Position
    patchRel32 buf (namedSlowDoneJump + 1) afterSlowLookupPos
    patchRel32 buf (functionSlowDoneJump + 1) afterSlowLookupPos

    // Accessor sentinel handling.
    buf.Emit(X64.cmpImm32 Reg.RAX 0x7)
    buf.Emit(X64.jneRel32 0)
    let jneNotAccessorPatch = buf.Position - 4
    buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitPushValueStackRootFrame buf 0
    buf.Emit(X64.subImm32 Reg.RSP 8)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.RDI)
    emitRawCall buf "invoke_accessor_getter"
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 8)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.addImm32 Reg.RSP 8)
    emitPopValueStackRootFrame buf
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    let notAccessorPos = buf.Position
    patchRel32 buf jneNotAccessorPatch notAccessorPos

    emitResultWithReceiver ()

    // --- TypeError path for undefined/null. ---
    let throwPos = buf.Position
    patchRel32 buf jeUndefinedPatch throwPos
    patchRel32 buf jeNullPatch throwPos
    emitTypeErrorDiagFromICSlot buf 2L
    buf.Emit(X64.push Reg.RDI)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 typeErrorThrowAddr))
    buf.Emit(X64.callReg Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 8)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
    emitResultWithReceiver ()
    writePerfMappedBuffer jit "b4_compileMethodNamedReadICWord" buf

let private emitThrowValueInRaxForWord (buf: CodeBuffer) =
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(movRegMemDisp32 Reg.RDX Reg.R14 exceptionHandlerChainDisp)
    buf.Emit(X64.testRegReg Reg.RDX Reg.RDX)
    buf.Emit(X64.jeRel32 0)
    let jeUncaughtPatch = buf.Position - 4
    buf.Emit(movRegMemDisp8 Reg.R8 Reg.RDX 8y)
    buf.Emit(movRegMem Reg.R9 Reg.RDX)
    buf.Emit(movMemDisp32Reg Reg.R14 exceptionHandlerChainDisp Reg.R9)
    buf.Emit(movRegMemDisp8 Reg.R9 Reg.RDX 24y)
    buf.Emit(movMemDisp32Reg Reg.R14 gcRootSpillBaseDisp Reg.R9)
    buf.Emit(X64.testRegReg Reg.R9 Reg.R9)
    let jeNoRootFramePatch = buf.Position
    buf.Emit(X64.jeRel32 0)
    buf.Emit(movRegMemDisp8 Reg.R9 Reg.R9 8y)
    let jmpRootCountDonePatch = buf.Position
    buf.Emit(X64.jmpRel32 0)
    let noRootFramePos = buf.Position
    patchRel32 buf (jeNoRootFramePatch + 2) noRootFramePos
    buf.Emit(X64.xorRegReg Reg.R9 Reg.R9)
    let rootCountDonePos = buf.Position
    patchRel32 buf (jmpRootCountDonePatch + 1) rootCountDonePos
    buf.Emit(movMemDisp32Reg Reg.R14 gcRootSpillCountDisp Reg.R9)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(movRegMemDisp8 Reg.RBP Reg.RDX 16y)
    buf.Emit(movRegMemDisp8 Reg.R13 Reg.RDX 32y)
    buf.Emit(movRegMemDisp8 Reg.R14 Reg.RDX 40y)
    buf.Emit(movRegMemDisp8 Reg.R15 Reg.RDX 48y)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RDX)
    buf.Emit(jmpReg Reg.R8)
    let uncaughtPos = buf.Position
    patchRel32 buf jeUncaughtPatch uncaughtPos
    buf.Emit(movMemDisp32Reg Reg.R14 exceptionValueDisp Reg.RAX)
    buf.Emit(movRegMemDisp32 Reg.RDI Reg.R14 entryRBPDisp)
    buf.Emit(X64.testRegReg Reg.RDI Reg.RDI)
    buf.Emit(X64.jeRel32 0)
    let jeFallbackPatch = buf.Position - 4
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(movRegMemDisp8 Reg.R15 Reg.RDI -32y)
    buf.Emit(movRegMemDisp8 Reg.R14 Reg.RDI -24y)
    buf.Emit(movRegMemDisp8 Reg.R13 Reg.RDI -16y)
    buf.Emit(movRegMemDisp8 Reg.R12 Reg.RDI -8y)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RDI)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret())
    let fallbackPos = buf.Position
    patchRel32 buf jeFallbackPatch fallbackPos
    buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
    buf.Emit(X64.ret())

let private emitReferenceErrorIfMissingGlobal (buf: CodeBuffer) =
    buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsUndefined))
    buf.Emit(X64.jneRel32 0)
    let jneValueFoundPatch = buf.Position - 4

    // Undefined is a valid value for an existing global binding. Throw only
    // when the binding name is absent from globalThis/prototypes.
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R14 currentNameSymbolDisp)
    buf.Emit(movRegMemDisp32 Reg.R11 Reg.R14 nameTableBaseDisp)
    buf.Emit(X64.shlImm Reg.RAX 4)
    buf.Emit(X64.addRegReg Reg.R11 Reg.RAX)
    buf.Emit(mov32RegMemDisp32 Reg.RDI Reg.R11 nameEntryStringBitsOffset)
    buf.Emit(movMemDisp32Reg Reg.R14 runtimeScratchRoot3Disp Reg.RDI)
    buf.Emit(mov32RegMemDisp32 Reg.RSI Reg.R14 globalThisDisp)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitRootedRawBuiltinCall buf 0 2 "js_in"
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsFalse))
    buf.Emit(X64.jneRel32 0)
    let jneBindingExistsPatch = buf.Position - 4

    let refSymbol = getNameSymbol "referenceErrorObj"
    buf.Emit(X64.movImm64 Reg.RAX (uint64 refSymbol))
    buf.Emit(movMemDisp32Reg Reg.R14 currentNameSymbolDisp Reg.RAX)
    buf.Emit(movRegMemDisp32 Reg.R11 Reg.R14 nameTableBaseDisp)
    buf.Emit(X64.shlImm Reg.RAX 4)
    buf.Emit(X64.addRegReg Reg.R11 Reg.RAX)
    buf.Emit(mov32RegMemDisp32 Reg.RSI Reg.R11 nameEntryStringBitsOffset)
    buf.Emit(mov32RegMemDisp32 Reg.RDI Reg.R14 globalThisDisp)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitRootedRawBuiltinCall buf 0 2 "obj_get_by_name"
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(movMemDisp32Reg Reg.R14 runtimeScratchRoot4Disp Reg.RAX)
    let missingNameSymbol = getNameSymbol "missingGlobalName"
    buf.Emit(X64.movImm64 Reg.RAX (uint64 missingNameSymbol))
    buf.Emit(movRegMemDisp32 Reg.R11 Reg.R14 nameTableBaseDisp)
    buf.Emit(X64.shlImm Reg.RAX 4)
    buf.Emit(X64.addRegReg Reg.R11 Reg.RAX)
    buf.Emit(mov32RegMemDisp32 Reg.RSI Reg.R11 nameEntryStringBitsOffset)
    buf.Emit(mov32RegMemDisp32 Reg.RDI Reg.R14 runtimeScratchRoot4Disp)
    buf.Emit(mov32RegMemDisp32 Reg.RDX Reg.R14 runtimeScratchRoot3Disp)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitRootedRawBuiltinCall buf 0 3 "obj_set_prop"
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R14 runtimeScratchRoot4Disp)
    emitThrowValueInRaxForWord buf

    let bindingExistsPos = buf.Position
    patchRel32 buf jneBindingExistsPatch bindingExistsPos
    buf.Emit(X64.xorRegReg Reg.RAX Reg.RAX)
    buf.Emit(movMemDisp32Reg Reg.R14 runtimeScratchRoot3Disp Reg.RAX)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))

    let valueFoundPos = buf.Position
    patchRel32 buf jneValueFoundPatch valueFoundPos

let private compileGlobalBindingReadWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    let traceGlobalRuntime = baselineV4TraceGlobalRuntimeEnabled ()
    let globalTraceCallbackPtr =
        if traceGlobalRuntime then getGlobalValueTraceCallbackPtr () else 0L
    let emitGlobalTraceAfterLookup () =
        if traceGlobalRuntime then
            buf.Emit(X64.push Reg.RAX)
            buf.Emit(X64.push Reg.RCX)
            buf.Emit(X64.push Reg.RDX)
            buf.Emit(X64.push Reg.R8)
            buf.Emit(X64.push Reg.R9)
            buf.Emit(X64.push Reg.RBX)
            buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)
            buf.Emit(andImm32 Reg.RSP -16)
            buf.Emit(movRegMemDisp32 Reg.RDI Reg.R14 currentNameSymbolDisp)
            buf.Emit(movRegMemDisp32 Reg.RSI Reg.R14 globalThisDisp)
            buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
            buf.Emit(movRegMemDisp32 Reg.RCX Reg.R14 propertyLookupFoundDisp)
            buf.Emit(movRegMemDisp32 Reg.R8 Reg.R14 exceptionValueDisp)
            buf.Emit(X64.movRegReg Reg.R9 Reg.R14)
            buf.Emit(X64.movImm64 Reg.RAX (uint64 globalTraceCallbackPtr))
            buf.Emit(X64.callReg Reg.RAX)
            buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
            buf.Emit(X64.pop Reg.RBX)
            buf.Emit(X64.pop Reg.R9)
            buf.Emit(X64.pop Reg.R8)
            buf.Emit(X64.pop Reg.RDX)
            buf.Emit(X64.pop Reg.RCX)
            buf.Emit(X64.pop Reg.RAX)
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R10 0)
    buf.Emit(X64.addImm32 Reg.R10 4)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(movMemDisp32Reg Reg.R14 currentNameSymbolDisp Reg.RAX)
    buf.Emit(movRegMemDisp32 Reg.R11 Reg.R14 nameTableBaseDisp)
    buf.Emit(X64.shlImm Reg.RAX 4)
    buf.Emit(X64.addRegReg Reg.R11 Reg.RAX)
    buf.Emit(mov32RegMemDisp32 Reg.RSI Reg.R11 nameEntryStringBitsOffset)
    buf.Emit(mov32RegMemDisp32 Reg.RDI Reg.R14 globalThisDisp)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitRootedRawBuiltinCall buf 0 2 "obj_get_by_name"
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    emitGlobalTraceAfterLookup ()
    emitInvokeAccessorGetterIfNeeded buf 0
    emitReferenceErrorIfMissingGlobal buf
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileGlobalBindingReadWord" buf

/// IC-aware global binding read core.  Call-stream layout:
///   <symbol_idx: 4 bytes> <ic_slot_addr: 8 bytes>
/// Fast path: load globalThis, compare its shape to the cached shape (slot+8),
/// require ProtoValidity==0 (own property), and read value at globalThis+ByteOffset.
/// Slow path: call ic_slow_get on globalThis to populate the IC; missing
/// bindings throw ReferenceError after a JIT-side `in` check unless this is the
/// `typeof` variant, where missing globals must produce undefined.
let private compileGlobalBindingReadICWordCore (throwIfMissing: bool) (jit: JitCompiler) =
    let buf = CodeBuffer()
    let icSlowGetAddr = Js.IR.LowCodeGen.getICSlowPath()
    let objDynMapRefDisp = int32 Js.QuoteLang.TypedPtr.Offsets.ObjDynMapRef
    let dynMapCapacitySmiDisp = int32 Js.QuoteLang.TypedPtr.Offsets.DynMapCapacitySmi
    let dynMapBucketsDisp = int32 Js.QuoteLang.TypedPtr.Offsets.DynMapBuckets
    let arrayDataDisp = sbyte Js.QuoteLang.TypedPtr.Offsets.ArrayData
    let dynMapTag = int32 Js.QuoteLang.TypedPtr.Offsets.DynMapTag
    let largeArrayLengthSentinel = int32 Js.QuoteLang.TypedPtr.Offsets.LargeArrayLengthSentinel
    if icSlowGetAddr = 0L then
        failwith "BaselineV4 global IC: ic_slow_get not yet compiled"

    // Read 12 bytes of immediates: symbol_idx (4) + ic_slot_addr (8).
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R10 0)
    buf.Emit(movRegMemDisp8 Reg.R9 Reg.R10 4y)
    buf.Emit(X64.addImm32 Reg.R10 12)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(movMemDisp32Reg Reg.R14 currentNameSymbolDisp Reg.RAX)

    // Load globalThis offset into RDI, absolute address into R8.
    buf.Emit(mov32RegMemDisp32 Reg.RDI Reg.R14 globalThisDisp)
    buf.Emit(X64.movRegReg Reg.R8 Reg.RDI)
    buf.Emit(X64.addRegReg Reg.R8 Reg.R14)
    // Shape ID at [R8+4] vs cached at [R9+8].  Entry0 may also be an
    // own dynamic-map entry; those are valid even after a global shape miss.
    buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.R8 4)
    buf.Emit(mov32RegMemDisp32 Reg.RDX Reg.R9 8)
    buf.Emit(X64.cmpRegReg32 Reg.RCX Reg.RDX)
    buf.Emit(X64.jeRel32 0)
    let jeEntry0Patch = buf.Position - 4
    buf.Emit(mov32RegMemDisp32 Reg.RDX Reg.R9 20)
    buf.Emit(X64.cmpImm32 Reg.RDX ownDynMapICGuardId)
    buf.Emit(X64.jeRel32 0)
    let jeDynMapShapeMissPatch = buf.Position - 4
    buf.Emit(X64.jmpRel32 0)
    let jmpShapeMissSlowPatch = buf.Position - 4

    let entry0Pos = buf.Position
    patchRel32 buf jeEntry0Patch entry0Pos
    // ProtoValidity at [R9+20] must be 0 (own shape property) or the
    // dynamic-map sentinel.
    buf.Emit(mov32RegMemDisp32 Reg.RDX Reg.R9 20)
    buf.Emit(X64.testRegReg Reg.RDX Reg.RDX)
    buf.Emit(X64.jeRel32 0)
    let jeOwnShapePatch = buf.Position - 4
    buf.Emit(X64.cmpImm32 Reg.RDX ownDynMapICGuardId)
    buf.Emit(X64.jeRel32 0)
    let jeDynMapPatch = buf.Position - 4
    buf.Emit(X64.jmpRel32 0)
    let jmpNotOwnSlowPatch = buf.Position - 4

    // Fast hit: load value at props+(byteOffset-4), push to stack, return.
    let ownShapePos = buf.Position
    patchRel32 buf jeOwnShapePatch ownShapePos
    buf.Emit(mov32RegMemDisp32 Reg.RDX Reg.R9 16)
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R8 8)
    buf.Emit(X64.addRegReg Reg.RAX Reg.R14)
    buf.Emit(X64.subImm32 Reg.RDX 4)
    buf.Emit(movReg32MemSib Reg.RAX Reg.RAX Reg.RDX)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())

    let dynMissPatches = ResizeArray<int>()
    let dynHashProbePatches = ResizeArray<int>()
    let dynMapPos = buf.Position
    patchRel32 buf jeDynMapShapeMissPatch dynMapPos
    patchRel32 buf jeDynMapPatch dynMapPos
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R8 objDynMapRefDisp)
    buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
    buf.Emit(X64.jeRel32 0)
    dynMissPatches.Add(buf.Position - 4)
    buf.Emit(X64.movRegReg Reg.R11 Reg.RAX)
    buf.Emit(andImm32 Reg.R11 7)
    buf.Emit(X64.jneRel32 0)
    dynMissPatches.Add(buf.Position - 4)

    buf.Emit(X64.addRegReg Reg.RAX Reg.R14)                // RAX = dyn-map abs
    buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.RAX 0)
    buf.Emit(andImm32 Reg.R11 0xFF)
    buf.Emit(X64.cmpImm32 Reg.R11 dynMapTag)
    buf.Emit(X64.jneRel32 0)
    dynMissPatches.Add(buf.Position - 4)

    buf.Emit(mov32RegMemDisp32 Reg.RDX Reg.RAX dynMapBucketsDisp)
    buf.Emit(X64.testRegReg Reg.RDX Reg.RDX)
    buf.Emit(X64.jeRel32 0)
    dynMissPatches.Add(buf.Position - 4)
    buf.Emit(X64.movRegReg Reg.R11 Reg.RDX)
    buf.Emit(andImm32 Reg.R11 7)
    buf.Emit(X64.jneRel32 0)
    dynMissPatches.Add(buf.Position - 4)
    buf.Emit(X64.addRegReg Reg.RDX Reg.R14)                // RDX = bucket array abs

    buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.RDX 0)
    buf.Emit(X64.movRegReg Reg.R10 Reg.R11)
    buf.Emit(andImm32 Reg.R10 0xFF)
    buf.Emit(X64.cmpImm32 Reg.R10 4)
    buf.Emit(X64.jneRel32 0)
    dynMissPatches.Add(buf.Position - 4)
    // Do NOT bail on the large-array sentinel: dyn-map entries sit at arrayDataDisp
    // for both small and large buckets (QuoteLang uses tailArr<JsArrayHeader>).

    buf.Emit(mov32RegMemDisp32 Reg.R10 Reg.R9 12)          // cached key pointer
    buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.R9 16)          // cached bucket pair index
    buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.RAX dynMapCapacitySmiDisp)
    buf.Emit(X64.shrImm Reg.R11 3)
    buf.Emit(X64.shlImm Reg.R11 1)
    buf.Emit(X64.cmpRegReg Reg.RCX Reg.R11)
    buf.Emit(X64.jgeRel32 0)
    dynHashProbePatches.Add(buf.Position - 4)

    buf.Emit(movReg32MemSibDisp8 Reg.R11 Reg.RDX Reg.RCX 4 arrayDataDisp)
    buf.Emit(X64.cmpRegReg32 Reg.R11 Reg.R10)
    buf.Emit(X64.jneRel32 0)
    dynHashProbePatches.Add(buf.Position - 4)
    buf.Emit(X64.addImm32 Reg.RCX 1)
    buf.Emit(movReg32MemSibDisp8 Reg.RAX Reg.RDX Reg.RCX 4 arrayDataDisp)
    buf.Emit(X64.cmpImm32 Reg.RAX 0x7)
    buf.Emit(X64.jeRel32 0)
    dynMissPatches.Add(buf.Position - 4)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())

    let hashProbePos = buf.Position
    for patch in dynHashProbePatches do
        patchRel32 buf patch hashProbePos
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.RAX dynMapCapacitySmiDisp)
    buf.Emit(X64.shrImm Reg.RAX 3)
    buf.Emit(X64.subImm32 Reg.RAX 1)                       // RAX = bucket mask
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.R9 (sbyte Js.Runtime.Context.ICDataPropHashOffset))
    buf.Emit(andRegReg Reg.RCX Reg.RAX)                    // RCX = bucket index
    let probeLoopPos = buf.Position
    buf.Emit(X64.movRegReg Reg.R11 Reg.RCX)
    buf.Emit(X64.shlImm Reg.R11 1)
    buf.Emit(movReg32MemSibDisp8 Reg.R11 Reg.RDX Reg.R11 4 arrayDataDisp)
    buf.Emit(X64.testRegReg Reg.R11 Reg.R11)
    buf.Emit(X64.jeRel32 0)
    dynMissPatches.Add(buf.Position - 4)
    buf.Emit(X64.cmpRegReg32 Reg.R11 Reg.R10)
    buf.Emit(X64.jeRel32 0)
    let jeHashKeyFoundPatch = buf.Position - 4
    buf.Emit(X64.addImm32 Reg.RCX 1)
    buf.Emit(andRegReg Reg.RCX Reg.RAX)
    buf.Emit(X64.jmpRel32 (probeLoopPos - (buf.Position + 5)))
    let hashKeyFoundPos = buf.Position
    patchRel32 buf jeHashKeyFoundPatch hashKeyFoundPos
    buf.Emit(X64.movRegReg Reg.R11 Reg.RCX)
    buf.Emit(X64.shlImm Reg.R11 1)
    buf.Emit(X64.addImm32 Reg.R11 1)
    buf.Emit(movReg32MemSibDisp8 Reg.RAX Reg.RDX Reg.R11 4 arrayDataDisp)
    buf.Emit(X64.cmpImm32 Reg.RAX 0x7)
    buf.Emit(X64.jeRel32 0)
    dynMissPatches.Add(buf.Position - 4)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())

    // Slow path: resolve on globalThis in JIT code. Managed must not inspect
    // globalThis or return heap words from the side global store. Use the IC
    // slow path so own data globals populate the same shape/offset cache as
    // ordinary named reads; accessor globals still return the getter sentinel
    // and are invoked below.
    let slowPos = buf.Position
    patchRel32 buf jmpShapeMissSlowPatch slowPos
    patchRel32 buf jmpNotOwnSlowPatch slowPos
    for patch in dynMissPatches do
        patchRel32 buf patch slowPos
    // Call ic_slow_get(obj=rdi, propHash=rsi, icSlotAddr=rdx). RDI is still
    // the globalThis offset loaded above; CurrentNameSymbol was set before the
    // fast path and must not be recovered from clobbered scratch registers.
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.R9 (sbyte Js.Runtime.Context.ICDataPropHashOffset))
    buf.Emit(X64.movRegReg Reg.RDX Reg.R9)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitPushValueStackRootFrame buf 0
    buf.Emit(X64.subImm32 Reg.RSP 8)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    emitRawCallNativeAddr buf icSlowGetAddr
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 24)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.addImm32 Reg.RSP 8)
    emitPopValueStackRootFrame buf
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    emitInvokeAccessorGetterIfNeeded buf 0
    if throwIfMissing then
        emitReferenceErrorIfMissingGlobal buf
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileGlobalBindingReadICWordCore" buf

let private compileGlobalBindingReadICWord (jit: JitCompiler) =
    compileGlobalBindingReadICWordCore true jit

let private compileGlobalBindingTypeofReadICWord (jit: JitCompiler) =
    compileGlobalBindingReadICWordCore false jit

/// IC-aware global named write.  Call-stream layout:
///   <symbol_idx: 4 bytes> <ic_slot_addr: 8 bytes>
/// Fast path: load globalThis, shape-check vs cached, ProtoValidity==0, then
/// store the popped value into globalThis at the cached byteOffset.
/// Slow path: fall through to the standard baseline_named_set behavior.
let private compileGlobalNamedWriteICWord (jit: JitCompiler) =
    let buf = CodeBuffer()

    // Read 12 bytes of immediates: symbol_idx (4) + ic_slot_addr (8).
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R10 0)
    buf.Emit(movRegMemDisp8 Reg.R9 Reg.R10 4y)
    buf.Emit(X64.addImm32 Reg.R10 12)
    buf.Emit(X64.push Reg.R10)

    // Pop the assigned value off the JS stack into RDX.
    buf.Emit(X64.subImm32 Reg.R13 8)
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.R13 0y)

    // Load globalThis offset into RDI, absolute into R8.
    buf.Emit(mov32RegMemDisp32 Reg.RDI Reg.R14 globalThisDisp)
    buf.Emit(X64.movRegReg Reg.R8 Reg.RDI)
    buf.Emit(X64.addRegReg Reg.R8 Reg.R14)
    // Shape check.
    buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.R8 4)
    buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.R9 8)
    buf.Emit(X64.cmpRegReg32 Reg.RCX Reg.R11)
    buf.Emit(X64.jneRel32 0)
    let jneShapeMissPatch = buf.Position - 4
    // ProtoValidity == 0 (own property).
    buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.R9 20)
    buf.Emit(X64.testRegReg Reg.R11 Reg.R11)
    buf.Emit(X64.jneRel32 0)
    let jneNotOwnPatch = buf.Position - 4
    // Hit: store value at props+(byteOffset-4).
    buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.R9 16)
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R8 8)
    buf.Emit(X64.addRegReg Reg.RAX Reg.R14)
    buf.Emit(X64.subImm32 Reg.R11 4)
    buf.Emit(movMemSibDisp8Reg32 Reg.RAX Reg.R11 1 0y Reg.RDX)
    // Push value as the assignment result.
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RDX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())

    // Slow path: replicate compileGlobalNamedWriteWord using the same
    // value-on-stack convention.
    let slowPos = buf.Position
    patchRel32 buf jneShapeMissPatch slowPos
    patchRel32 buf jneNotOwnPatch slowPos
    // Put value back on stack so baseline_named_set sees it.
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RDX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    // Name-table lookup using symbol_idx (RAX).
    buf.Emit(movMemDisp32Reg Reg.R14 currentNameSymbolDisp Reg.RAX)
    buf.Emit(movRegMemDisp32 Reg.R11 Reg.R14 nameTableBaseDisp)
    buf.Emit(X64.shlImm Reg.RAX 4)
    buf.Emit(X64.addRegReg Reg.R11 Reg.RAX)
    buf.Emit(mov32RegMemDisp32 Reg.RSI Reg.R11 nameEntryStringBitsOffset)
    buf.Emit(X64.subImm32 Reg.R13 8)
    buf.Emit(mov32RegMemDisp32 Reg.RDI Reg.R14 globalThisDisp)
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.R13 0y)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Runtime.Builtins.computedKeyWriteFlagAddr))
    buf.Emit(X64.xorRegReg Reg.RCX Reg.RCX)
    buf.Emit(movMemDisp8Reg Reg.RAX 0y Reg.RCX)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitRootedRawBuiltinCall buf 8 3 "baseline_named_set"
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.R13 0y)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileGlobalNamedWriteICWord" buf

let private compileGlobalVarDeclareWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R10 0)
    buf.Emit(X64.addImm32 Reg.R10 4)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(movMemDisp32Reg Reg.R14 currentNameSymbolDisp Reg.RAX)
    buf.Emit(movRegMemDisp32 Reg.R11 Reg.R14 nameTableBaseDisp)
    buf.Emit(X64.shlImm Reg.RAX 4)
    buf.Emit(X64.addRegReg Reg.R11 Reg.RAX)
    buf.Emit(mov32RegMemDisp32 Reg.RSI Reg.R11 nameEntryStringBitsOffset)
    buf.Emit(mov32RegMemDisp32 Reg.RDI Reg.R14 globalThisDisp)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitRootedRawBuiltinCall buf 0 2 "obj_get_by_name"
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsUndefined))
    buf.Emit(X64.jneRel32 0)
    let jneExistingPatch = buf.Position - 4
    buf.Emit(movRegMemDisp32 Reg.R11 Reg.R14 nameTableBaseDisp)
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R14 currentNameSymbolDisp)
    buf.Emit(X64.shlImm Reg.RAX 4)
    buf.Emit(X64.addRegReg Reg.R11 Reg.RAX)
    buf.Emit(mov32RegMemDisp32 Reg.RSI Reg.R11 nameEntryStringBitsOffset)
    buf.Emit(mov32RegMemDisp32 Reg.RDI Reg.R14 globalThisDisp)
    buf.Emit(X64.movImm64 Reg.RDX (uint64 Js.Value.Tagged.jsUndefined))
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitRootedRawBuiltinCall buf 0 3 "obj_define_own_data_by_name"
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    let donePos = buf.Position
    patchRel32 buf jneExistingPatch donePos
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileGlobalVarDeclareWord" buf

let private compileNamedWriteWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    let emitClearComputedWriteState () =
        buf.Emit(X64.xorRegReg Reg.RCX Reg.RCX)
        buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Runtime.Builtins.computedKeyWriteFlagAddr))
        buf.Emit(movMemDisp8Reg Reg.RAX 0y Reg.RCX)
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R10 0)
    buf.Emit(X64.addImm32 Reg.R10 4)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(movMemDisp32Reg Reg.R14 currentNameSymbolDisp Reg.RAX)
    buf.Emit(movRegMemDisp32 Reg.R11 Reg.R14 nameTableBaseDisp)
    buf.Emit(X64.shlImm Reg.RAX 4)
    buf.Emit(X64.addRegReg Reg.R11 Reg.RAX)
    buf.Emit(mov32RegMemDisp32 Reg.RSI Reg.R11 nameEntryStringBitsOffset)
    buf.Emit(X64.subImm32 Reg.R13 16)
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 0y)
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.R13 8y)
    emitClearComputedWriteState()
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitRootedRawBuiltinCall buf 16 3 "baseline_named_set"
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    emitClearComputedWriteState()
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.R13 8y)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileNamedWriteWord" buf

/// IC-aware named-write word. Uses the emitted site's IC slot. Fast path
/// requires:
///   - obj is a heap object
///   - obj's shape matches the cached shape (slot+8)
///   - ProtoValidity (slot+20) == 0 (own property)
/// On hit, stores the value directly into obj[ByteOffset].  On miss, falls
/// through to baseline_named_set, then populate the IC only if the semantic
/// setter left an own writable data property on the receiver.  Call-stream layout:
///   <symbol_idx: 4 bytes>
///   <ic_slot_addr: 8 bytes>
let private compileNamedWriteICWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    let ownDynMapICGuardId = int32 Js.Runtime.Context.ICGuardSentinel.OwnDynMapEntry
    let emitClearComputedWriteState () =
        buf.Emit(X64.xorRegReg Reg.RCX Reg.RCX)
        buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Runtime.Builtins.computedKeyWriteFlagAddr))
        buf.Emit(movMemDisp8Reg Reg.RAX 0y Reg.RCX)

    // --- Read 12 bytes of immediates. ---
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R10 0)         // RAX = symbol_idx
    buf.Emit(movRegMemDisp8 Reg.R9 Reg.R10 4y)            // R9 = ic_slot_addr
    buf.Emit(X64.addImm32 Reg.R10 12)
    buf.Emit(X64.push Reg.R10)

    // TEMP DIAG: publish the raw immediate R9 (the IC slot addr as read from the
    // instruction stream) so the harness can compare it against what populate sees.
    buf.Emit(X64.push Reg.RAX)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Runtime.Builtins.icWriteDiagImmAddr))
    buf.Emit(movMemReg Reg.RAX Reg.R9)
    buf.Emit(X64.pop Reg.RAX)

    // --- Pop obj and value from the value stack. ---
    buf.Emit(X64.subImm32 Reg.R13 16)
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 0y)           // obj
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.R13 8y)           // value

    // --- Tag check: only heap objects ---
    buf.Emit(X64.movRegReg Reg.RCX Reg.RDI)
    buf.Emit(andImm32 Reg.RCX 7)
    buf.Emit(X64.testRegReg Reg.RCX Reg.RCX)
    buf.Emit(X64.jneRel32 0)
    let jneNonHeapPatch = buf.Position - 4

    // --- Convert to abs, then ensure this is an ordinary object.  Other heap
    // layouts do not have a shape id at +4 and must use the generic setter.
    buf.Emit(X64.movRegReg Reg.R8 Reg.RDI)
    buf.Emit(X64.addRegReg Reg.R8 Reg.R14)                // R8 = abs(obj)
    buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.R8 0)
    buf.Emit(X64.movRegReg Reg.R11 Reg.RCX)
    buf.Emit(andImm32 Reg.R11 0xFF)
    buf.Emit(X64.cmpImm32 Reg.R11 2)
    buf.Emit(X64.jneRel32 0)
    let jneNonOrdinaryHeapPatch = buf.Position - 4
    buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.R8 4)          // obj shape ID
    buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.R9 8)          // cached shape ID
    buf.Emit(X64.cmpRegReg32 Reg.RCX Reg.R11)
    buf.Emit(X64.jneRel32 0)
    let jneShapeMissPatch = buf.Position - 4

    // --- ProtoValidity selects an own shape slot or own dynamic-map bucket. ---
    buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.R9 20)
    buf.Emit(X64.testRegReg Reg.R11 Reg.R11)
    buf.Emit(X64.jeRel32 0)
    let jeOwnShapePatch = buf.Position - 4
    buf.Emit(X64.cmpImm32 Reg.R11 ownDynMapICGuardId)
    buf.Emit(X64.jeRel32 0)
    let jeOwnDynMapPatch = buf.Position - 4
    buf.Emit(X64.jmpRel32 0)
    let jmpInheritedPatch = buf.Position - 4

    // --- Hit: store value to props + (byteOffset - 4). ---
    let ownShapeHitPos = buf.Position
    patchRel32 buf jeOwnShapePatch ownShapeHitPos
    buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.R9 16)         // old object byteOffset = 8 + slot*4
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R8 8)          // Props ref
    buf.Emit(X64.addRegReg Reg.RAX Reg.R14)               // props abs
    buf.Emit(X64.subImm32 Reg.R11 4)                      // props slot offset = 4 + slot*4
    buf.Emit(movMemSibDisp8Reg32 Reg.RAX Reg.R11 1 0y Reg.RDX)
    // Push value as the assignment result.
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RDX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())

    // --- Own dynamic-map hit: validate the cached bucket and descriptor flags,
    // then store through a barrier-aware helper. On miss, resume the semantic
    // setter with the rooted receiver/value reloaded from the value stack.
    let ownDynMapHitPos = buf.Position
    patchRel32 buf jeOwnDynMapPatch ownDynMapHitPos
    buf.Emit(X64.subImm32 Reg.RSP 16)
    buf.Emit(movMemReg Reg.RSP Reg.R9)
    buf.Emit(movMemDisp8Reg Reg.RSP 8y Reg.RAX)
    buf.Emit(X64.movRegReg Reg.RSI Reg.R9)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitRootedRawBuiltinCall buf 16 3 "ic_try_set_own_dynmap"
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
    buf.Emit(X64.jeRel32 0)
    let jeDynMapMissPatch = buf.Position - 4
    buf.Emit(X64.addImm32 Reg.RSP 16)
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.R13 8y)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())

    let dynMapMissPos = buf.Position
    patchRel32 buf jeDynMapMissPatch dynMapMissPos
    buf.Emit(movRegMem Reg.R9 Reg.RSP)
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.RSP 8y)
    buf.Emit(X64.addImm32 Reg.RSP 16)
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 0y)
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.R13 8y)
    buf.Emit(X64.jmpRel32 0)
    let jmpDynMapMissSlowPatch = buf.Position - 4

    // --- Slow path: call baseline_named_set just like the non-IC word. ---
    let slowPos = buf.Position
    patchRel32 buf jneNonHeapPatch slowPos
    patchRel32 buf jneNonOrdinaryHeapPatch slowPos
    patchRel32 buf jneShapeMissPatch slowPos
    patchRel32 buf jmpInheritedPatch slowPos
    patchRel32 buf jmpDynMapMissSlowPatch slowPos

    // Load name_str from name table for the builtin call.
    buf.Emit(movMemDisp32Reg Reg.R14 currentNameSymbolDisp Reg.RAX)
    buf.Emit(movRegMemDisp32 Reg.R11 Reg.R14 nameTableBaseDisp)
    buf.Emit(X64.shlImm Reg.RAX 4)
    buf.Emit(X64.addRegReg Reg.R11 Reg.RAX)
    buf.Emit(mov32RegMemDisp32 Reg.RSI Reg.R11 nameEntryStringBitsOffset)

    // Keep the IC arena address across raw runtime calls. It is not a JS heap
    // value, so it should not be part of the GC root frame.
    buf.Emit(X64.subImm32 Reg.RSP 16)
    buf.Emit(movMemReg Reg.RSP Reg.R9)
    buf.Emit(X64.xorRegReg Reg.RCX Reg.RCX)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Runtime.Builtins.computedKeyWriteFlagAddr))
    buf.Emit(movMemDisp8Reg Reg.RAX 0y Reg.RCX)

    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitRootedRawBuiltinCall buf 16 3 "baseline_named_set"
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    emitClearComputedWriteState()

    // The setter path is authoritative. After it returns, populate a write IC
    // only before the site has made any populate attempt. Uncacheable sites
    // keep using the setter path without rescanning for a cacheable slot on
    // every miss.
    buf.Emit(movRegMem Reg.R9 Reg.RSP)
    buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.R9 (int32 icSlotStateOffset))
    buf.Emit(X64.testRegReg Reg.R11 Reg.R11)
    buf.Emit(X64.jeRel32 0)
    let jePopulatePatch = buf.Position - 4
    buf.Emit(X64.jmpRel32 0)
    let jmpSkipPopulatePatch = buf.Position - 4
    let populatePos = buf.Position
    patchRel32 buf jePopulatePatch populatePos
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 0y)
    buf.Emit(X64.movRegReg Reg.RSI Reg.R9)
    // TEMP DIAG: publish RSI (populate arg1 = ic slot) and R13 (value-stack ptr)
    // right before the call, to compare against what the builtin actually reads.
    buf.Emit(X64.push Reg.RAX)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Runtime.Builtins.icWriteDiagReloadAddr))
    buf.Emit(movMemReg Reg.RAX Reg.RSI)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Runtime.Builtins.icWriteDiagR13Addr))
    buf.Emit(movMemReg Reg.RAX Reg.R13)
    buf.Emit(X64.pop Reg.RAX)
    emitRootedRawBuiltinCall buf 16 2 "ic_populate_own_data"
    let skipPopulatePos = buf.Position
    patchRel32 buf jmpSkipPopulatePatch skipPopulatePos
    buf.Emit(X64.addImm32 Reg.RSP 16)

    buf.Emit(movRegMemDisp8 Reg.RAX Reg.R13 8y)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())

    writePerfMappedBuffer jit "b4_compileNamedWriteICWord" buf

let private compilePropertyDeleteKeyWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.subImm32 Reg.R13 16)
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 0y)
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 8y)
    buf.Emit(X64.movImm64 Reg.RDX 7UL)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    // SysV alignment pad before 4-push pattern; see compileNamedReadICWord.
    buf.Emit(X64.subImm32 Reg.RSP 8)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    emitRawCall buf "obj_set_by_val"
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 24)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.addImm32 Reg.RSP 8)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsTrue))
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compilePropertyDeleteKeyWord" buf

let private getPropertyDeleteKeyWord jit =
    if wordPropertyDeleteKeyAddr = 0L then
        wordPropertyDeleteKeyAddr <- compilePropertyDeleteKeyWord jit
    wordPropertyDeleteKeyAddr

let private compileGlobalNamedWriteWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R10 0)
    buf.Emit(X64.addImm32 Reg.R10 4)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(movMemDisp32Reg Reg.R14 currentNameSymbolDisp Reg.RAX)
    buf.Emit(movRegMemDisp32 Reg.R11 Reg.R14 nameTableBaseDisp)
    buf.Emit(X64.shlImm Reg.RAX 4)
    buf.Emit(X64.addRegReg Reg.R11 Reg.RAX)
    buf.Emit(mov32RegMemDisp32 Reg.RSI Reg.R11 nameEntryStringBitsOffset)
    buf.Emit(X64.subImm32 Reg.R13 8)
    buf.Emit(mov32RegMemDisp32 Reg.RDI Reg.R14 globalThisDisp)
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.R13 0y)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Runtime.Builtins.computedKeyWriteFlagAddr))
    buf.Emit(X64.xorRegReg Reg.RCX Reg.RCX)
    buf.Emit(movMemDisp8Reg Reg.RAX 0y Reg.RCX)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitRootedRawBuiltinCall buf 8 3 "baseline_named_set"
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.R13 0y)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileGlobalNamedWriteWord" buf

let private compilePropertyReadWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R10 0)
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.R10 4y)
    buf.Emit(X64.addImm32 Reg.R10 12)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(X64.subImm32 Reg.R13 16)
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 0y)
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 8y)

    // --- Inline array-element fast path: arr[smi] where arr is a heap
    // Array. Bails to the generic obj_get_by_val on anything else.
    let slowPatches = System.Collections.Generic.List<int>()
    let slowPatch () =
        buf.Emit(X64.jneRel32 0)
        slowPatches.Add(buf.Position - 4)
    let emitReturnLoadedArrayElement () =
        // Match the visible hole part of arr_get semantics without probing the
        // heap header of every object-valued element on the hot path.
        buf.Emit(X64.cmpImm32 Reg.RAX 7)
        buf.Emit(X64.jneRel32 0)
        let jneNotHolePatch = buf.Position - 4
        buf.Emit(X64.movImm32 Reg.RAX (uint32 Js.Value.Tagged.jsUndefined))
        patchRel32 buf jneNotHolePatch buf.Position
        buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
        buf.Emit(X64.addImm32 Reg.R13 8)
        buf.Emit(X64.ret())

    // obj must be heap (low 3 bits 000)
    buf.Emit(X64.movRegReg Reg.RAX Reg.RDI)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
    slowPatch ()
    // key must be Smi (low 3 bits 001)
    buf.Emit(X64.movRegReg Reg.RAX Reg.RSI)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.Emit(X64.cmpImm32 Reg.RAX 1)
    slowPatch ()
    // abs(obj) in R8, header in ECX
    buf.Emit(X64.movRegReg Reg.R8 Reg.RDI)
    buf.Emit(X64.addRegReg Reg.R8 Reg.R14)
    // Follow forwarding headers (heap tag 7): arrays grown via push relocate and
    // leave a forwarding header at the old location; without this arr[i] on such
    // an array bails to the generic obj_get_by_val (~13x slower). See
    // compileNamedReadICWord. Leaves RAX = live heap tag, RCX = live header,
    // R8 = abs(live), RDI = live offset.
    let fwdLoopPos = buf.Position
    buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.R8 0)
    buf.Emit(X64.movRegReg Reg.RAX Reg.RCX)
    buf.Emit(andImm32 Reg.RAX 0xFF)
    buf.Emit(X64.cmpImm32 Reg.RAX 7)
    buf.Emit(X64.jneRel32 0)
    let jneNotForwardedPatch = buf.Position - 4
    buf.Emit([| 0x4Duy; 0x63uy; 0x58uy; 0x04uy |])        // movsxd r11, [r8+4]
    buf.Emit(X64.movRegReg Reg.RDI Reg.R11)
    buf.Emit(X64.movRegReg Reg.R8 Reg.R11)
    buf.Emit(X64.addRegReg Reg.R8 Reg.R14)
    buf.Emit(X64.jmpRel32 (fwdLoopPos - (buf.Position + 5)))
    patchRel32 buf jneNotForwardedPatch buf.Position
    // header low byte = heap tag; must be 4 (Array)
    buf.Emit(X64.cmpImm32 Reg.RAX 4)
    slowPatch ()
    // length = (header >> 16) & 0xFFFF
    buf.Emit(X64.shrImm Reg.RCX 16)
    buf.Emit(andImm32 Reg.RCX 0xFFFF)
    // 0xFFFF sentinel = large array (flat layout has a map ref before
    // LargeArrayData); jump to the inline large fast path below.
    buf.Emit(X64.cmpImm32 Reg.RCX 0xFFFF)
    buf.Emit(X64.jeRel32 0)
    let jeLargeRead = buf.Position - 4
    // --- Small array fast path (elements @ +8). ---
    // idx = rsi >> 3 (signed)
    buf.Emit(X64.movRegReg Reg.RAX Reg.RSI)
    buf.Emit(X64.sarImm Reg.RAX 3)
    // negative index → slow
    buf.Emit(X64.cmpImm32 Reg.RAX 0)
    buf.Emit(X64.jlRel32 0)
    slowPatches.Add(buf.Position - 4)
    // out of bounds → slow
    buf.Emit(X64.cmpRegReg Reg.RAX Reg.RCX)
    buf.Emit(X64.jgeRel32 0)
    slowPatches.Add(buf.Position - 4)
    // load element at R8 + RAX*4 + 8 (32-bit, zero-extends)
    buf.Emit(movReg32MemSibDisp8 Reg.RAX Reg.R8 Reg.RAX 4 8y)
    emitReturnLoadedArrayElement ()
    // --- Large array inline fast path (struct-derived offsets). ---
    patchRel32 buf jeLargeRead buf.Position
    buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.R8 (int Js.QuoteLang.TypedPtr.Offsets.LargeArrayLength))  // RCX = len32
    buf.Emit(X64.movRegReg Reg.RAX Reg.RSI)
    buf.Emit(X64.sarImm Reg.RAX 3)                      // idx
    buf.Emit(X64.cmpImm32 Reg.RAX 0)
    buf.Emit(X64.jlRel32 0)
    slowPatches.Add(buf.Position - 4)
    buf.Emit(X64.cmpRegReg Reg.RAX Reg.RCX)
    buf.Emit(X64.jgeRel32 0)
    slowPatches.Add(buf.Position - 4)
    buf.Emit(movReg32MemSibDisp8 Reg.RAX Reg.R8 Reg.RAX 4 (sbyte Js.QuoteLang.TypedPtr.Offsets.LargeArrayData))
    emitReturnLoadedArrayElement ()

    // --- Slow path: generic obj_get_by_val. ---
    let slowPos = buf.Position
    for p in slowPatches do patchRel32 buf p slowPos
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 0y)
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 8y)

    // RequireObjectCoercible: `undefined[key]` / `null[key]` throw a TypeError, as the
    // named read words do. (They used to read as undefined here.)
    buf.Emit(X64.cmpImm32 Reg.RDI (int32 Js.Value.Tagged.jsUndefined))
    buf.Emit(X64.jeRel32 0)
    let jeUndefinedReceiverPatch = buf.Position - 4
    buf.Emit(X64.cmpImm32 Reg.RDI (int32 Js.Value.Tagged.jsNull))
    buf.Emit(X64.jeRel32 0)
    let jeNullReceiverPatch = buf.Position - 4

    let genericGetPatches = System.Collections.Generic.List<int>()
    let jumpGenericGetIfNotEqual () =
        buf.Emit(X64.jneRel32 0)
        genericGetPatches.Add(buf.Position - 4)
    let jumpGenericGetIfEqual () =
        buf.Emit(X64.jeRel32 0)
        genericGetPatches.Add(buf.Position - 4)

    // String-key dynamic reads should share the named-read path so Proxy
    // accessors/traps are invoked for obj["dash-case"] just like obj.camelCase.
    buf.Emit(X64.movRegReg Reg.RAX Reg.RSI)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
    jumpGenericGetIfNotEqual ()
    buf.Emit(X64.testRegReg Reg.RSI Reg.RSI)
    jumpGenericGetIfEqual ()
    buf.Emit(X64.movRegReg Reg.R8 Reg.RSI)
    buf.Emit(X64.addRegReg Reg.R8 Reg.R14)
    buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.R8 0)
    buf.Emit(andImm32 Reg.RCX 0xFF)
    buf.Emit(X64.cmpImm32 Reg.RCX 1)
    jumpGenericGetIfNotEqual ()

    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitRootedRawBuiltinCall buf 16 3 "computed_string_dynmap_get_ic"
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    emitInvokeAccessorGetterIfNeeded buf 16
    buf.Emit(X64.jmpRel32 0)
    let namedGetDonePatch = buf.Position - 4

    let genericGetPos = buf.Position
    for p in genericGetPatches do patchRel32 buf p genericGetPos
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    emitRawCall buf "obj_get_by_val"
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 16)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    emitInvokeAccessorGetterIfNeeded buf 16

    let getDonePos = buf.Position
    patchRel32 buf namedGetDonePatch getDonePos
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())

    // --- TypeError path for undefined / null receivers. ---
    let throwPos = buf.Position
    patchRel32 buf jeUndefinedReceiverPatch throwPos
    patchRel32 buf jeNullReceiverPatch throwPos
    buf.Emit(X64.xorRegReg Reg.RCX Reg.RCX)
    buf.Emit(X64.movImm64 Reg.RDX Js.IR.LowCodeGen.typeErrorDiagPropHashAddr)
    buf.Emit(movMemReg Reg.RDX Reg.RCX)
    buf.Emit(X64.movImm64 Reg.RDX Js.IR.LowCodeGen.typeErrorDiagCallSiteAddr)
    buf.Emit(movMemReg Reg.RDX Reg.RCX)
    buf.Emit(X64.movImm64 Reg.RDX Js.IR.LowCodeGen.typeErrorDiagReasonAddr)
    buf.Emit(X64.movImm64 Reg.RCX 6UL)
    buf.Emit(movMemReg Reg.RDX Reg.RCX)
    buf.Emit(X64.movImm64 Reg.RDX Js.IR.LowCodeGen.typeErrorDiagAuxAddr)
    buf.Emit(movMemReg Reg.RDX Reg.RDI)
    buf.Emit(X64.push Reg.RDI)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.IR.LowCodeGen.getTypeErrorThrow())))
    buf.Emit(X64.callReg Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 8)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compilePropertyReadWord" buf

let private compileMethodValueReadWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    let emitResultWithReceiver () =
        buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 -16y)
        buf.Emit(movMemDisp8Reg Reg.R13 -16y Reg.RAX)
        buf.Emit(movMemDisp8Reg Reg.R13 -8y Reg.RDI)
        buf.Emit(X64.ret())

    buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 -16y)
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 -8y)

    let genericMethodGetPatches = System.Collections.Generic.List<int>()
    let jumpGenericMethodGetIfNotEqual () =
        buf.Emit(X64.jneRel32 0)
        genericMethodGetPatches.Add(buf.Position - 4)
    let jumpGenericMethodGetIfEqual () =
        buf.Emit(X64.jeRel32 0)
        genericMethodGetPatches.Add(buf.Position - 4)

    buf.Emit(X64.movRegReg Reg.RAX Reg.RSI)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
    jumpGenericMethodGetIfNotEqual ()
    buf.Emit(X64.testRegReg Reg.RSI Reg.RSI)
    jumpGenericMethodGetIfEqual ()
    buf.Emit(X64.movRegReg Reg.R8 Reg.RSI)
    buf.Emit(X64.addRegReg Reg.R8 Reg.R14)
    buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.R8 0)
    buf.Emit(andImm32 Reg.RCX 0xFF)
    buf.Emit(X64.cmpImm32 Reg.RCX 1)
    jumpGenericMethodGetIfNotEqual ()

    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitRootedRawBuiltinCall buf 0 2 "baseline_named_get"
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(X64.jmpRel32 0)
    let namedMethodGetDonePatch = buf.Position - 4

    let genericMethodGetPos = buf.Position
    for p in genericMethodGetPatches do patchRel32 buf p genericMethodGetPos
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    emitRawCall buf "obj_get_by_val"
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 16)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    emitInvokeAccessorGetterIfNeeded buf 0

    let methodGetDonePos = buf.Position
    patchRel32 buf namedMethodGetDonePatch methodGetDonePos
    emitResultWithReceiver ()
    writePerfMappedBuffer jit "b4_compileMethodValueReadWord" buf

let private compilePropertyWriteWordCore (jit: JitCompiler) (computedStringIC: bool) =
    let buf = CodeBuffer()
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R10 0)
    if computedStringIC then
        buf.Emit(movRegMemDisp8 Reg.R9 Reg.R10 4y)
        buf.Emit(X64.addImm32 Reg.R10 12)
    else
        buf.Emit(X64.addImm32 Reg.R10 4)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(X64.subImm32 Reg.R13 24)
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 0y)
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 8y)
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.R13 16y)

    // --- Inline array-element-write fast path. ---
    let slowPatches = System.Collections.Generic.List<int>()
    let slowPatch () =
        buf.Emit(X64.jneRel32 0)
        slowPatches.Add(buf.Position - 4)
    buf.Emit(X64.movRegReg Reg.RAX Reg.RDI)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
    slowPatch ()
    buf.Emit(X64.movRegReg Reg.RAX Reg.RSI)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.Emit(X64.cmpImm32 Reg.RAX 1)
    slowPatch ()
    buf.Emit(X64.movRegReg Reg.R8 Reg.RDI)
    buf.Emit(X64.addRegReg Reg.R8 Reg.R14)
    // Follow forwarding headers (heap tag 7) so element writes to push-grown
    // (relocated) arrays hit this inline store instead of bailing to the generic
    // obj_set_by_val. See compileNamedReadICWord. RDX holds the value; use
    // RAX/RCX/R11 as scratch. Leaves RAX = live tag, RCX = live header.
    let fwdLoopPosW = buf.Position
    buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.R8 0)
    buf.Emit(X64.movRegReg Reg.RAX Reg.RCX)
    buf.Emit(andImm32 Reg.RAX 0xFF)
    buf.Emit(X64.cmpImm32 Reg.RAX 7)
    buf.Emit(X64.jneRel32 0)
    let jneNotForwardedPatchW = buf.Position - 4
    buf.Emit([| 0x4Duy; 0x63uy; 0x58uy; 0x04uy |])        // movsxd r11, [r8+4]
    buf.Emit(X64.movRegReg Reg.RDI Reg.R11)
    buf.Emit(X64.movRegReg Reg.R8 Reg.R11)
    buf.Emit(X64.addRegReg Reg.R8 Reg.R14)
    buf.Emit(X64.jmpRel32 (fwdLoopPosW - (buf.Position + 5)))
    patchRel32 buf jneNotForwardedPatchW buf.Position
    buf.Emit(X64.cmpImm32 Reg.RAX 4)
    slowPatch ()
    buf.Emit(X64.shrImm Reg.RCX 16)
    buf.Emit(andImm32 Reg.RCX 0xFFFF)
    // 0xFFFF sentinel = large array (flat layout has a map ref before
    // LargeArrayData); jump to the inline large write path below.
    buf.Emit(X64.cmpImm32 Reg.RCX 0xFFFF)
    buf.Emit(X64.jeRel32 0)
    let jeLargeWrite = buf.Position - 4
    // --- Small array write (elements @ +8). ---
    buf.Emit(X64.movRegReg Reg.RAX Reg.RSI)
    buf.Emit(X64.sarImm Reg.RAX 3)
    buf.Emit(X64.cmpImm32 Reg.RAX 0)
    buf.Emit(X64.jlRel32 0); slowPatches.Add(buf.Position - 4)
    buf.Emit(X64.cmpRegReg Reg.RAX Reg.RCX)
    buf.Emit(X64.jgeRel32 0); slowPatches.Add(buf.Position - 4)
    // Store 32-bit value at R8 + RAX*4 + 8
    buf.Emit(movMemSibDisp8Reg32 Reg.R8 Reg.RAX 4 8y Reg.RDX)
    // Push value as the assignment result.
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RDX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    // --- Large array inline write (struct-derived offsets). ---
    patchRel32 buf jeLargeWrite buf.Position
    buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.R8 (int Js.QuoteLang.TypedPtr.Offsets.LargeArrayLength))
    buf.Emit(X64.movRegReg Reg.RAX Reg.RSI)
    buf.Emit(X64.sarImm Reg.RAX 3)
    buf.Emit(X64.cmpImm32 Reg.RAX 0)
    buf.Emit(X64.jlRel32 0); slowPatches.Add(buf.Position - 4)
    buf.Emit(X64.cmpRegReg Reg.RAX Reg.RCX)
    buf.Emit(X64.jgeRel32 0); slowPatches.Add(buf.Position - 4)
    buf.Emit(movMemSibDisp8Reg32 Reg.R8 Reg.RAX 4 (sbyte Js.QuoteLang.TypedPtr.Offsets.LargeArrayData) Reg.RDX)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RDX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())

    // --- Slow path: generic obj_set_by_val. ---
    let slowPos = buf.Position
    for p in slowPatches do patchRel32 buf p slowPos
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 0y)
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 8y)
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.R13 16y)

    let genericSetPatches = System.Collections.Generic.List<int>()
    let jumpGenericSetIfNotEqual () =
        buf.Emit(X64.jneRel32 0)
        genericSetPatches.Add(buf.Position - 4)
    let jumpGenericSetIfEqual () =
        buf.Emit(X64.jeRel32 0)
        genericSetPatches.Add(buf.Position - 4)

    // String-key dynamic writes should share the named-set path so Proxy
    // traps/accessor setters are invoked for obj["dash-case"] writes.
    buf.Emit(X64.movRegReg Reg.RAX Reg.RSI)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
    jumpGenericSetIfNotEqual ()
    buf.Emit(X64.testRegReg Reg.RSI Reg.RSI)
    jumpGenericSetIfEqual ()
    buf.Emit(X64.movRegReg Reg.R8 Reg.RSI)
    buf.Emit(X64.addRegReg Reg.R8 Reg.R14)
    buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.R8 0)
    buf.Emit(andImm32 Reg.RCX 0xFF)
    buf.Emit(X64.cmpImm32 Reg.RCX 1)
    jumpGenericSetIfNotEqual ()

    // Syntax-directed signal: this is a computed o[expr] write with a runtime
    // string key. Set the computed-key-write flag so obj_set_prop (reached via
    // baseline_named_set) routes a brand-new key to the per-object dynamic map
    // instead of churning a new shape. obj_set_prop reads+resets it at entry.
    // RAX/RCX are scratch here (baseline_named_set re-reads its args from R13).
    if computedStringIC then
        // Fast path: the per-site slot caches one own dynamic-map data bucket.
        // Validate the current runtime key against the cached bucket before
        // storing, since computed writes are not tied to one source name.
        buf.Emit(X64.subImm32 Reg.RSP 16)
        buf.Emit(movMemReg Reg.RSP Reg.R9)
        buf.Emit(X64.movRegReg Reg.RCX Reg.RDX)           // arg3 = value
        buf.Emit(X64.movRegReg Reg.RDX Reg.R9)            // arg2 = ic slot
        buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
        emitRootedRawBuiltinCall buf 24 4 "ic_try_set_own_dynmap_key"
        buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
        buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
        buf.Emit(X64.jeRel32 0)
        let jeDynWriteICMissPatch = buf.Position - 4
        buf.Emit(X64.addImm32 Reg.RSP 16)
        buf.Emit(movRegMemDisp8 Reg.RAX Reg.R13 16y)
        buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
        buf.Emit(X64.addImm32 Reg.R13 8)
        buf.Emit(X64.ret())

        let dynWriteICMissPos = buf.Position
        patchRel32 buf jeDynWriteICMissPatch dynWriteICMissPos
        buf.Emit(movRegMem Reg.R9 Reg.RSP)
        buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 0y)
        buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 8y)
        buf.Emit(movRegMemDisp8 Reg.RDX Reg.R13 16y)
        buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Runtime.Builtins.computedKeyWriteFlagAddr))
        buf.Emit(X64.movImm64 Reg.RCX 1UL)
        buf.Emit(movMemDisp8Reg Reg.RAX 0y Reg.RCX)
        buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
        emitRootedRawBuiltinCall buf 24 3 "baseline_named_set"
        buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)

        buf.Emit(movRegMem Reg.R9 Reg.RSP)
        buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 0y)
        buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 8y)
        buf.Emit(X64.movRegReg Reg.RDX Reg.R9)
        emitRootedRawBuiltinCall buf 24 3 "ic_populate_own_dynmap_key"
        buf.Emit(X64.addImm32 Reg.RSP 16)
        buf.Emit(movRegMemDisp8 Reg.RAX Reg.R13 16y)
        buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
        buf.Emit(X64.addImm32 Reg.R13 8)
        buf.Emit(X64.ret())
    else
        buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Runtime.Builtins.computedKeyWriteFlagAddr))
        buf.Emit(X64.movImm64 Reg.RCX 1UL)
        buf.Emit(movMemDisp8Reg Reg.RAX 0y Reg.RCX)
        buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
        emitRootedRawBuiltinCall buf 24 3 "baseline_named_set"
        buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
        buf.Emit(movRegMemDisp8 Reg.RAX Reg.R13 16y)
        buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
        buf.Emit(X64.addImm32 Reg.R13 8)
        buf.Emit(X64.ret())

    let genericSetPos = buf.Position
    for p in genericSetPatches do patchRel32 buf p genericSetPos
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(X64.subImm32 Reg.RSP 8)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    emitRawCall buf "obj_set_by_val"
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.RSP 16y)
    buf.Emit(X64.addImm32 Reg.RSP 24)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.addImm32 Reg.RSP 8)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compilePropertyWriteWordCore" buf

let private compilePropertyWriteWord (jit: JitCompiler) =
    compilePropertyWriteWordCore jit false

let private compilePropertyWriteICWord (jit: JitCompiler) =
    compilePropertyWriteWordCore jit true

let private compileCreateObjectWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    // New layout: fixed 24-byte object [packed][shapeId][Props][DynMap][Hidden] (gc=4)
    // + out-of-line props array (cap=16). proto = props[0]. RDX=objAddr, RAX=objOff.
    let cap = 16
    let propsBytes = align8 (4 + cap * 4)   // 72
    let totalSize = 24 + propsBytes          // 96
    let objectHeader = 2L ||| (0x42L <<< 8) ||| (4L <<< 16)
    let propsHeader = 8L ||| (0x42L <<< 8) ||| (int64 cap <<< 16)
    let protoBaseShapeId = int64 Js.Object.Shape.registry.ProtoBaseShape.Id
    buf.Emit(X64.movRegReg Reg.RDX Reg.R12)
    buf.Emit(X64.movRegReg Reg.RAX Reg.R12)
    buf.Emit(subRegReg Reg.RAX Reg.R14)                          // RAX = objOff
    buf.Emit(X64.movImm64 Reg.RCX (uint64 objectHeader))
    buf.Emit(movMemDisp32Reg32 Reg.RDX 0 Reg.RCX)
    buf.Emit(X64.movImm64 Reg.RCX (uint64 protoBaseShapeId))
    buf.Emit(movMemDisp32Reg32 Reg.RDX 4 Reg.RCX)
    // Props = objOff + 24
    buf.Emit(X64.movRegReg Reg.RCX Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RCX 24)
    buf.Emit(movMemDisp32Reg32 Reg.RDX 8 Reg.RCX)
    buf.Emit(X64.xorRegReg Reg.RCX Reg.RCX)
    buf.Emit(movMemDisp32Reg32 Reg.RDX 12 Reg.RCX)               // DynMap = 0
    buf.Emit(movMemDisp32Reg32 Reg.RDX 16 Reg.RCX)               // Hidden = 0
    buf.Emit(X64.movImm64 Reg.RCX (uint64 propsHeader))
    buf.Emit(movMemDisp32Reg32 Reg.RDX 24 Reg.RCX)               // props array header
    buf.Emit(X64.xorRegReg Reg.RCX Reg.RCX)
    for offset in 28 .. 4 .. (24 + propsBytes - 4) do
        buf.Emit(movMemDisp32Reg32 Reg.RDX offset Reg.RCX)       // zero props slots
    buf.Emit(movRegMemDisp32 Reg.RCX Reg.R14 objectProtoDisp)
    buf.Emit(X64.cmpImm32 Reg.RCX 0)
    buf.Emit(X64.movImm64 Reg.R11 (uint64 Js.Value.Tagged.jsNull))
    buf.Emit(X64.cmove Reg.RCX Reg.R11)
    buf.Emit(movMemDisp32Reg32 Reg.RDX 28 Reg.RCX)               // props[0] = proto
    buf.Emit(X64.addImm32 Reg.R12 totalSize)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileCreateObjectWord" buf

let private compileArrayFromStackWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(mov32RegMemDisp32 Reg.R8 Reg.R10 0)
    buf.Emit(X64.addImm32 Reg.R10 4)
    buf.Emit(X64.push Reg.R10)

    // capacity = count == 0 ? 4 : count; arraySize = align8(8 + capacity * 4)
    buf.Emit(X64.movRegReg Reg.R9 Reg.R8)
    buf.Emit(X64.cmpImm32 Reg.R9 0)
    let nonEmptyCapacityPatch = buf.Position
    buf.Emit(X64.jneRel32 0)
    buf.Emit(X64.movImm64 Reg.R9 4UL)
    patchRel32 buf (nonEmptyCapacityPatch + 2) buf.Position
    buf.Emit(X64.movRegReg Reg.R15 Reg.R9)
    buf.Emit(X64.shlImm Reg.R15 2)
    buf.Emit(X64.addImm32 Reg.R15 15)
    buf.Emit(andImm32 Reg.R15 -8)

    buf.Emit(X64.movRegReg Reg.RDX Reg.R12)
    buf.Emit(X64.movRegReg Reg.RAX Reg.R12)
    buf.Emit(X64.addRegReg Reg.RAX Reg.R15)
    buf.Emit(movRegMemDisp32 Reg.RCX Reg.R14 allocEndDisp)
    buf.Emit(X64.cmpRegReg Reg.RAX Reg.RCX)
    buf.Emit(X64.jleRel32 0)
    let inlinePatch = buf.Position - 4

    // No room: collect (the elements are on the eval stack, hence roots), then
    // allocate from the new allocation pointer.
    emitWordAllocationSlowPath buf [ Reg.R8; Reg.R9; Reg.R15 ]
    buf.Emit(X64.movRegReg Reg.RDX Reg.R12)

    let inlinePos = buf.Position
    patchRel32 buf inlinePatch inlinePos
    buf.Emit(X64.movRegReg Reg.RCX Reg.R8)
    buf.Emit(X64.shlImm Reg.RCX 16)
    buf.Emit(X64.orImm32 Reg.RCX 0x4204)
    buf.Emit(movMemDisp32Reg32 Reg.RDX 0 Reg.RCX)
    buf.Emit(X64.movRegReg Reg.RCX Reg.R9)
    buf.Emit(X64.shlImm Reg.RCX 3)
    buf.Emit(X64.orImm32 Reg.RCX 1)
    buf.Emit(movMemDisp32Reg32 Reg.RDX 4 Reg.RCX)

    buf.Emit(X64.movRegReg Reg.RAX Reg.R8)
    buf.Emit(X64.shlImm Reg.RAX 3)
    buf.Emit(X64.movRegReg Reg.R11 Reg.R13)
    buf.Emit(subRegReg Reg.R11 Reg.RAX)
    buf.Emit(X64.xorRegReg Reg.RCX Reg.RCX)
    let loopPos = buf.Position
    buf.Emit(X64.cmpRegReg Reg.R8 Reg.RCX)
    buf.Emit(X64.jleRel32 0)
    let donePatch = buf.Position - 4
    buf.Emit(movReg32MemSibDisp8 Reg.RAX Reg.R11 Reg.RCX 8 0y)
    buf.Emit(movMemSibDisp8Reg32 Reg.RDX Reg.RCX 4 8y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RCX 1)
    let backPatch = buf.Position
    buf.Emit(X64.jmpRel32 0)
    patchRel32 buf (backPatch + 1) loopPos
    patchRel32 buf donePatch buf.Position

    buf.Emit(X64.addRegReg Reg.R12 Reg.R15)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(X64.movRegReg Reg.RAX Reg.RDX)
    buf.Emit(subRegReg Reg.RAX Reg.R14)
    buf.Emit(X64.movRegReg Reg.RCX Reg.R8)
    buf.Emit(X64.shlImm Reg.RCX 3)
    buf.Emit(subRegReg Reg.R13 Reg.RCX)

    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileArrayFromStackWord" buf

let private compileRecordCallSiteWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(mov32RegMemDisp32 Reg.R9 Reg.R10 0)
    buf.Emit(X64.addImm32 Reg.R10 4)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(X64.movImm64 Reg.RAX Js.IR.LowCodeGen.typeErrorDiagCallSiteAddr)
    buf.Emit(movMemReg Reg.RAX Reg.R9)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileRecordCallSiteWord" buf

let private compileCallFromStackWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    rejectRemovedBaselineV4RawCallTraceFlag ()
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(mov32RegMemDisp32 Reg.R8 Reg.R10 0)
    buf.Emit(X64.addImm32 Reg.R10 4)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(andImm32 Reg.R8 0xFFFF)
    emitValueStackDepthCheckCountedSlots buf 2 Reg.R8

    // Convert top N values into the call argument array in place:
    // before: [fn][this][arg0]...[argN-1]
    // after:  [fn][this][argsArray]
    buf.Emit(X64.cmpImm32 Reg.R8 0)
    buf.Emit(X64.jneRel32 0)
    let nonZeroCountPatch = buf.Position - 4
    buf.Emit(X64.movImm64 Reg.RDX (uint64 Js.Value.Tagged.jsUndefined))
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RDX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    let zeroArgsReadyJump = buf.Position
    buf.Emit(X64.jmpRel32 0)

    let nonZeroCountPos = buf.Position
    patchRel32 buf nonZeroCountPatch nonZeroCountPos
    buf.Emit(X64.movRegReg Reg.R9 Reg.R8)
    buf.Emit(X64.shlImm Reg.R9 3)
    buf.Emit(X64.movRegReg Reg.R11 Reg.R13)
    buf.Emit(subRegReg Reg.R11 Reg.R9)

    buf.Emit(X64.movRegReg Reg.R9 Reg.R8)
    buf.Emit(X64.shlImm Reg.R9 2)
    buf.Emit(X64.addImm32 Reg.R9 15)
    buf.Emit(andImm32 Reg.R9 -8)

    buf.Emit(X64.movRegReg Reg.RDX Reg.R12)
    buf.Emit(X64.movRegReg Reg.RAX Reg.R12)
    buf.Emit(X64.addRegReg Reg.RAX Reg.R9)
    buf.Emit(movRegMemDisp32 Reg.RCX Reg.R14 allocEndDisp)
    buf.Emit(X64.cmpRegReg Reg.RAX Reg.RCX)
    buf.Emit(X64.jleRel32 0)
    let inlinePatch = buf.Position - 4

    // No room for the argument array: collect (callee, receiver and arguments are
    // on the eval stack, hence roots), then allocate from the new allocation pointer.
    emitWordAllocationSlowPath buf [ Reg.R8; Reg.R9; Reg.R11 ]
    buf.Emit(X64.movRegReg Reg.RDX Reg.R12)

    let inlinePos = buf.Position
    patchRel32 buf inlinePatch inlinePos
    buf.Emit(X64.movRegReg Reg.RCX Reg.R8)
    buf.Emit(X64.shlImm Reg.RCX 16)
    buf.Emit(X64.orImm32 Reg.RCX 0x4204)
    buf.Emit(movMemDisp32Reg32 Reg.RDX 0 Reg.RCX)
    buf.Emit(X64.xorRegReg Reg.RCX Reg.RCX)
    buf.Emit(movMemDisp32Reg32 Reg.RDX 4 Reg.RCX)

    buf.Emit(X64.xorRegReg Reg.RCX Reg.RCX)
    let loopPos = buf.Position
    buf.Emit(X64.cmpRegReg Reg.R8 Reg.RCX)
    buf.Emit(X64.jleRel32 0)
    let donePatch = buf.Position - 4
    buf.Emit(movReg32MemSibDisp8 Reg.RAX Reg.R11 Reg.RCX 8 0y)
    buf.Emit(movMemSibDisp8Reg32 Reg.RDX Reg.RCX 4 8y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RCX 1)
    let backPatch = buf.Position
    buf.Emit(X64.jmpRel32 0)
    patchRel32 buf (backPatch + 1) loopPos
    patchRel32 buf donePatch buf.Position

    buf.Emit(X64.addRegReg Reg.R12 Reg.R9)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(subRegReg Reg.RDX Reg.R14)

    buf.Emit(movMemDisp8Reg Reg.R11 0y Reg.RDX)
    buf.Emit(X64.movRegReg Reg.R13 Reg.R11)
    buf.Emit(X64.addImm32 Reg.R13 8)

    let argsReadyPos = buf.Position
    patchRel32 buf (zeroArgsReadyJump + 1) argsReadyPos
    buf.Emit(X64.subImm32 Reg.R13 24)
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 0y)
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 8y)
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.R13 16y)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitPushValueStackRootFrame buf 24
    // SysV alignment pad before 4-push pattern.  Word entry RSP = 8 mod 16
    // (SysV post-CALL); pop+push r10 prologue is net 0; rootframe is 16-
    // aligned shift; 4 pushes are -32 (0 mod 16); pre-CALL would land at
    // 8 mod 16 (wrong).  Insert -8 before pushes; args remain at top so the
    // callee reads them at `[rbp + 16 + i*8]`.
    buf.Emit(X64.subImm32 Reg.RSP 8)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    emitRawCall buf "fn_apply"
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 24)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.addImm32 Reg.RSP 8)
    emitPopValueStackRootFrame buf
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileCallFromStackWord" buf

let private compileCallNoThisFromStackWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    rejectRemovedBaselineV4RawCallTraceFlag ()
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(mov32RegMemDisp32 Reg.R8 Reg.R10 0)
    buf.Emit(X64.addImm32 Reg.R10 4)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(andImm32 Reg.R8 0xFFFF)
    emitValueStackDepthCheckCountedSlots buf 1 Reg.R8

    // Convert top N values into [undefined this][argsArray] above the callee:
    // before: [fn][arg0]...[argN-1]
    // after:  [fn][undefined][argsArray]
    buf.Emit(X64.cmpImm32 Reg.R8 0)
    buf.Emit(X64.jneRel32 0)
    let nonZeroCountPatch = buf.Position - 4
    buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(movMemDisp8Reg Reg.R13 8y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 16)
    let zeroArgsReadyJump = buf.Position
    buf.Emit(X64.jmpRel32 0)

    let nonZeroCountPos = buf.Position
    patchRel32 buf nonZeroCountPatch nonZeroCountPos
    buf.Emit(X64.movRegReg Reg.R9 Reg.R8)
    buf.Emit(X64.shlImm Reg.R9 3)
    buf.Emit(X64.movRegReg Reg.R11 Reg.R13)
    buf.Emit(subRegReg Reg.R11 Reg.R9)

    buf.Emit(X64.movRegReg Reg.R9 Reg.R8)
    buf.Emit(X64.shlImm Reg.R9 2)
    buf.Emit(X64.addImm32 Reg.R9 15)
    buf.Emit(andImm32 Reg.R9 -8)

    buf.Emit(X64.movRegReg Reg.RDX Reg.R12)
    buf.Emit(X64.movRegReg Reg.RAX Reg.R12)
    buf.Emit(X64.addRegReg Reg.RAX Reg.R9)
    buf.Emit(movRegMemDisp32 Reg.RCX Reg.R14 allocEndDisp)
    buf.Emit(X64.cmpRegReg Reg.RAX Reg.RCX)
    buf.Emit(X64.jleRel32 0)
    let inlinePatch = buf.Position - 4

    // No room for the argument array: collect (callee, receiver and arguments are
    // on the eval stack, hence roots), then allocate from the new allocation pointer.
    emitWordAllocationSlowPath buf [ Reg.R8; Reg.R9; Reg.R11 ]
    buf.Emit(X64.movRegReg Reg.RDX Reg.R12)

    let inlinePos = buf.Position
    patchRel32 buf inlinePatch inlinePos
    buf.Emit(X64.movRegReg Reg.RCX Reg.R8)
    buf.Emit(X64.shlImm Reg.RCX 16)
    buf.Emit(X64.orImm32 Reg.RCX 0x4204)
    buf.Emit(movMemDisp32Reg32 Reg.RDX 0 Reg.RCX)
    buf.Emit(X64.xorRegReg Reg.RCX Reg.RCX)
    buf.Emit(movMemDisp32Reg32 Reg.RDX 4 Reg.RCX)

    buf.Emit(X64.xorRegReg Reg.RCX Reg.RCX)
    let loopPos = buf.Position
    buf.Emit(X64.cmpRegReg Reg.R8 Reg.RCX)
    buf.Emit(X64.jleRel32 0)
    let donePatch = buf.Position - 4
    buf.Emit(movReg32MemSibDisp8 Reg.RAX Reg.R11 Reg.RCX 8 0y)
    buf.Emit(movMemSibDisp8Reg32 Reg.RDX Reg.RCX 4 8y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RCX 1)
    let backPatch = buf.Position
    buf.Emit(X64.jmpRel32 0)
    patchRel32 buf (backPatch + 1) loopPos
    patchRel32 buf donePatch buf.Position

    buf.Emit(X64.addRegReg Reg.R12 Reg.R9)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(subRegReg Reg.RDX Reg.R14)

    buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
    buf.Emit(movMemDisp8Reg Reg.R11 0y Reg.RAX)
    buf.Emit(movMemDisp8Reg Reg.R11 8y Reg.RDX)
    buf.Emit(X64.movRegReg Reg.R13 Reg.R11)
    buf.Emit(X64.addImm32 Reg.R13 16)

    let argsReadyPos = buf.Position
    patchRel32 buf (zeroArgsReadyJump + 1) argsReadyPos
    buf.Emit(X64.subImm32 Reg.R13 24)
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 0y)
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 8y)
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.R13 16y)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitPushValueStackRootFrame buf 24
    // SysV alignment pad: same rationale as in compileCallFromStackWord above.
    buf.Emit(X64.subImm32 Reg.RSP 8)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    emitRawCall buf "fn_apply"
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 24)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.addImm32 Reg.RSP 8)
    emitPopValueStackRootFrame buf
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileCallNoThisFromStackWord" buf

let private compileConstructNoThisFromStackWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(mov32RegMemDisp32 Reg.R8 Reg.R10 0)
    buf.Emit(X64.addImm32 Reg.R10 4)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(andImm32 Reg.R8 0xFFFF)
    emitValueStackDepthCheckCountedSlots buf 1 Reg.R8

    // Convert top N values into [newThis/proto/result][argsArray] above the ctor:
    // before: [ctor][arg0]...[argN-1]
    // after args build: [ctor][undefined][argsArray]
    buf.Emit(X64.movRegReg Reg.R9 Reg.R8)
    buf.Emit(X64.shlImm Reg.R9 3)
    buf.Emit(X64.movRegReg Reg.R11 Reg.R13)
    buf.Emit(subRegReg Reg.R11 Reg.R9)

    buf.Emit(X64.movRegReg Reg.R9 Reg.R8)
    buf.Emit(X64.shlImm Reg.R9 2)
    buf.Emit(X64.addImm32 Reg.R9 15)
    buf.Emit(andImm32 Reg.R9 -8)

    buf.Emit(X64.movRegReg Reg.RDX Reg.R12)
    buf.Emit(X64.movRegReg Reg.RAX Reg.R12)
    buf.Emit(X64.addRegReg Reg.RAX Reg.R9)
    buf.Emit(movRegMemDisp32 Reg.RCX Reg.R14 allocEndDisp)
    buf.Emit(X64.cmpRegReg Reg.RAX Reg.RCX)
    buf.Emit(X64.jleRel32 0)
    let inlinePatch = buf.Position - 4

    // No room for the argument array: collect (callee, receiver and arguments are
    // on the eval stack, hence roots), then allocate from the new allocation pointer.
    emitWordAllocationSlowPath buf [ Reg.R8; Reg.R9; Reg.R11 ]
    buf.Emit(X64.movRegReg Reg.RDX Reg.R12)

    let inlinePos = buf.Position
    patchRel32 buf inlinePatch inlinePos
    buf.Emit(X64.movRegReg Reg.RCX Reg.R8)
    buf.Emit(X64.shlImm Reg.RCX 16)
    buf.Emit(X64.orImm32 Reg.RCX 0x4204)
    buf.Emit(movMemDisp32Reg32 Reg.RDX 0 Reg.RCX)
    buf.Emit(X64.xorRegReg Reg.RCX Reg.RCX)
    buf.Emit(movMemDisp32Reg32 Reg.RDX 4 Reg.RCX)

    buf.Emit(X64.xorRegReg Reg.RCX Reg.RCX)
    let loopPos = buf.Position
    buf.Emit(X64.cmpRegReg Reg.R8 Reg.RCX)
    buf.Emit(X64.jleRel32 0)
    let donePatch = buf.Position - 4
    buf.Emit(movReg32MemSibDisp8 Reg.RAX Reg.R11 Reg.RCX 8 0y)
    buf.Emit(movMemSibDisp8Reg32 Reg.RDX Reg.RCX 4 8y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RCX 1)
    let backPatch = buf.Position
    buf.Emit(X64.jmpRel32 0)
    patchRel32 buf (backPatch + 1) loopPos
    patchRel32 buf donePatch buf.Position

    buf.Emit(X64.addRegReg Reg.R12 Reg.R9)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(subRegReg Reg.RDX Reg.R14)

    buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
    buf.Emit(movMemDisp8Reg Reg.R11 0y Reg.RAX)
    buf.Emit(movMemDisp8Reg Reg.R11 8y Reg.RDX)
    buf.Emit(X64.movRegReg Reg.R13 Reg.R11)
    buf.Emit(X64.addImm32 Reg.R13 16)

    // Construct through the shared runtime path so bound functions and
    // Reflect.construct use the same receiver/prototype semantics.
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 -24y) // ctor
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 -8y)  // argsArray
    buf.Emit(X64.movImm64 Reg.RDX (uint64 Js.Value.Tagged.jsUndefined))
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitRootedRawBuiltinCall buf 0 3 "js_construct_apply"
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(X64.subImm32 Reg.R13 24)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileConstructNoThisFromStackWord" buf

let private compileObjectLiteralStaticWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    let minPropsCapacity = 16
    let objectHeader = 2L ||| (0x42L <<< 8) ||| (4L <<< 16)
    let propsHeaderBase = 8L ||| (0x42L <<< 8)
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(movRegMemDisp32 Reg.R8 Reg.R10 0)
    buf.Emit(X64.addImm32 Reg.R10 8)
    buf.Emit(X64.push Reg.R10)

    // cap = max(shape.SlotCount, 16); propsBytes = align8(4 + cap * 4)
    buf.Emit(mov32RegMemDisp32 Reg.R9 Reg.R8 4)
    buf.Emit(X64.cmpImm32 Reg.R9 minPropsCapacity)
    buf.Emit(X64.jgeRel32 0)
    let capOkPatch = buf.Position - 4
    buf.Emit(X64.movImm64 Reg.R9 (uint64 minPropsCapacity))
    patchRel32 buf capOkPatch buf.Position
    buf.Emit(X64.movRegReg Reg.R11 Reg.R9)
    buf.Emit(X64.shlImm Reg.R11 2)
    buf.Emit(X64.addImm32 Reg.R11 11)
    buf.Emit(andImm32 Reg.R11 -8)

    buf.Emit(X64.movRegReg Reg.RDX Reg.R12)
    buf.Emit(X64.movRegReg Reg.RAX Reg.R12)
    buf.Emit(subRegReg Reg.RAX Reg.R14)
    buf.Emit(X64.movImm64 Reg.RCX (uint64 objectHeader))
    buf.Emit(movMemDisp32Reg32 Reg.RDX 0 Reg.RCX)
    buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.R8 0)
    buf.Emit(movMemDisp32Reg32 Reg.RDX 4 Reg.R11)
    buf.Emit(X64.movRegReg Reg.RCX Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RCX 24)
    buf.Emit(movMemDisp32Reg32 Reg.RDX 8 Reg.RCX)
    buf.Emit(X64.xorRegReg Reg.RCX Reg.RCX)
    buf.Emit(movMemDisp32Reg32 Reg.RDX 12 Reg.RCX)
    buf.Emit(movMemDisp32Reg32 Reg.RDX 16 Reg.RCX)

    buf.Emit(X64.movRegReg Reg.R10 Reg.RDX)
    buf.Emit(X64.addImm32 Reg.R10 24)
    buf.Emit(X64.movRegReg Reg.RCX Reg.R9)
    buf.Emit(X64.shlImm Reg.RCX 16)
    buf.Emit(X64.orImm32 Reg.RCX (int propsHeaderBase))
    buf.Emit(movMemDisp32Reg32 Reg.R10 0 Reg.RCX)

    // Initialize props slots to undefined.
    buf.Emit(X64.xorRegReg Reg.RCX Reg.RCX)
    buf.Emit(X64.movImm64 Reg.R15 (uint64 Js.Value.Tagged.jsUndefined))
    let zeroLoopPos = buf.Position
    buf.Emit(X64.cmpRegReg Reg.R9 Reg.RCX)
    buf.Emit(X64.jleRel32 0)
    let zeroDonePatch = buf.Position - 4
    buf.Emit(movMemSibDisp8Reg32 Reg.R10 Reg.RCX 4 4y Reg.R15)
    buf.Emit(X64.addImm32 Reg.RCX 1)
    let zeroBackPatch = buf.Position
    buf.Emit(X64.jmpRel32 0)
    patchRel32 buf (zeroBackPatch + 1) zeroLoopPos
    patchRel32 buf zeroDonePatch buf.Position

    buf.Emit(movRegMemDisp32 Reg.RCX Reg.R14 objectProtoDisp)
    buf.Emit(X64.cmpImm32 Reg.RCX 0)
    buf.Emit(X64.movImm64 Reg.R15 (uint64 Js.Value.Tagged.jsNull))
    buf.Emit(X64.cmove Reg.RCX Reg.R15)
    buf.Emit(movMemDisp32Reg32 Reg.R10 4 Reg.RCX)

    buf.Emit(mov32RegMemDisp32 Reg.R15 Reg.R8 8)
    buf.Emit(X64.movRegReg Reg.RSI Reg.R13)
    buf.Emit(X64.movRegReg Reg.RAX Reg.R15)
    buf.Emit(X64.shlImm Reg.RAX 3)
    buf.Emit(subRegReg Reg.RSI Reg.RAX)
    buf.Emit(X64.xorRegReg Reg.RCX Reg.RCX)
    let fillLoopPos = buf.Position
    buf.Emit(X64.cmpRegReg Reg.R15 Reg.RCX)
    buf.Emit(X64.jleRel32 0)
    let fillDonePatch = buf.Position - 4
    buf.Emit(movReg32MemSibDisp8 Reg.RAX Reg.R8 Reg.RCX 4 16y)
    buf.Emit(movReg32MemSibDisp8 Reg.RDI Reg.RSI Reg.RCX 8 0y)
    buf.Emit(movMemSibDisp8Reg32 Reg.R10 Reg.RAX 4 4y Reg.RDI)
    buf.Emit(X64.addImm32 Reg.RCX 1)
    let fillBackPatch = buf.Position
    buf.Emit(X64.jmpRel32 0)
    patchRel32 buf (fillBackPatch + 1) fillLoopPos
    patchRel32 buf fillDonePatch buf.Position

    buf.Emit(X64.movRegReg Reg.R11 Reg.R9)
    buf.Emit(X64.shlImm Reg.R11 2)
    buf.Emit(X64.addImm32 Reg.R11 11)
    buf.Emit(andImm32 Reg.R11 -8)
    buf.Emit(X64.addImm32 Reg.R11 24)
    buf.Emit(X64.addRegReg Reg.R12 Reg.R11)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(X64.movRegReg Reg.RAX Reg.RDX)
    buf.Emit(subRegReg Reg.RAX Reg.R14)
    buf.Emit(X64.movRegReg Reg.RCX Reg.R15)
    buf.Emit(X64.shlImm Reg.RCX 3)
    buf.Emit(subRegReg Reg.R13 Reg.RCX)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileObjectLiteralStaticWord" buf

let private compileThrowWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(X64.addImm32 Reg.R10 4)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(X64.subImm32 Reg.R13 8)
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.R13 0y)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(movRegMemDisp32 Reg.RDX Reg.R14 exceptionHandlerChainDisp)
    buf.Emit(X64.testRegReg Reg.RDX Reg.RDX)
    buf.Emit(X64.jeRel32 0)
    let jeUncaughtPatch = buf.Position - 4
    buf.Emit(movRegMemDisp8 Reg.R8 Reg.RDX 8y)
    buf.Emit(movRegMem Reg.R9 Reg.RDX)
    buf.Emit(movMemDisp32Reg Reg.R14 exceptionHandlerChainDisp Reg.R9)
    buf.Emit(movRegMemDisp8 Reg.R9 Reg.RDX 24y)
    buf.Emit(movMemDisp32Reg Reg.R14 gcRootSpillBaseDisp Reg.R9)
    buf.Emit(X64.testRegReg Reg.R9 Reg.R9)
    let jeNoRootFramePatch = buf.Position
    buf.Emit(X64.jeRel32 0)
    buf.Emit(movRegMemDisp8 Reg.R9 Reg.R9 8y)
    let jmpRootCountDonePatch = buf.Position
    buf.Emit(X64.jmpRel32 0)
    let noRootFramePos = buf.Position
    patchRel32 buf (jeNoRootFramePatch + 2) noRootFramePos
    buf.Emit(X64.xorRegReg Reg.R9 Reg.R9)
    let rootCountDonePos = buf.Position
    patchRel32 buf (jmpRootCountDonePatch + 1) rootCountDonePos
    buf.Emit(movMemDisp32Reg Reg.R14 gcRootSpillCountDisp Reg.R9)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(movRegMemDisp8 Reg.RBP Reg.RDX 16y)
    buf.Emit(movRegMemDisp8 Reg.R13 Reg.RDX 32y)
    buf.Emit(movRegMemDisp8 Reg.R14 Reg.RDX 40y)
    buf.Emit(movRegMemDisp8 Reg.R15 Reg.RDX 48y)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RDX)
    buf.Emit(jmpReg Reg.R8)
    let uncaughtPos = buf.Position
    patchRel32 buf jeUncaughtPatch uncaughtPos
    buf.Emit(movMemDisp32Reg Reg.R14 exceptionValueDisp Reg.RAX)
    buf.Emit(movRegMemDisp32 Reg.RDI Reg.R14 entryRBPDisp)
    buf.Emit(X64.testRegReg Reg.RDI Reg.RDI)
    buf.Emit(X64.jeRel32 0)
    let jeFallbackPatch = buf.Position - 4
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(movRegMemDisp8 Reg.R15 Reg.RDI -32y)
    buf.Emit(movRegMemDisp8 Reg.R14 Reg.RDI -24y)
    buf.Emit(movRegMemDisp8 Reg.R13 Reg.RDI -16y)
    buf.Emit(movRegMemDisp8 Reg.R12 Reg.RDI -8y)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RDI)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret())
    let fallbackPos = buf.Position
    patchRel32 buf jeFallbackPatch fallbackPos
    buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileThrowWord" buf

let private compileUnaryBuiltinWord (jit: JitCompiler) (builtinName: string) =
    let buf = CodeBuffer()
    buf.Emit(X64.subImm32 Reg.R13 8)
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 0y)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    match builtinName with
    | "to_number_runtime" ->
        emitRootedRawBuiltinCall buf 8 1 builtinName
    | _ ->
        buf.Emit(X64.subImm32 Reg.RSP 8)
        buf.Emit(X64.push Reg.R13)
        buf.Emit(X64.push Reg.RDI)
        emitRawCall buf builtinName
        buf.Emit(X64.truncate32 Reg.RAX)
        buf.Emit(X64.addImm32 Reg.RSP 8)
        buf.Emit(X64.pop Reg.R13)
        buf.Emit(X64.addImm32 Reg.RSP 8)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileUnaryBuiltinWord" buf

let private compileNullaryBuiltinWord (jit: JitCompiler) (builtinName: string) =
    let buf = CodeBuffer()
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(X64.push Reg.R13)
    emitRawCall buf builtinName
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileNullaryBuiltinWord" buf

let private compileBinaryBuiltinWord (jit: JitCompiler) (builtinName: string) (invertBool: bool) (swapOperands: bool) =
    let buf = CodeBuffer()
    buf.Emit(X64.subImm32 Reg.R13 16)
    if swapOperands then
        buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 8y)
        buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 0y)
    else
        buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 0y)
        buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 8y)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    match builtinName with
    | "js_sub_slow_runtime"
    | "js_mul_slow_runtime"
    | "js_div_slow_runtime"
    | "js_mod_slow_runtime"
    | "array_spread_append"
    | "iter_take"
    | "method_arr_push"
    | "arr_push" ->
        emitRootedRawBuiltinCall buf 16 2 builtinName
    | _ ->
        buf.Emit(X64.push Reg.R13)
        buf.Emit(X64.push Reg.RSI)
        buf.Emit(X64.push Reg.RDI)
        emitRawCall buf builtinName
        buf.Emit(X64.truncate32 Reg.RAX)
        buf.Emit(X64.addImm32 Reg.RSP 16)
        buf.Emit(X64.pop Reg.R13)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    if invertBool then
        buf.Emit(X64.cmpImm32 Reg.RAX (int32 (Js.Value.Tagged.mkBool true)))
        buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkBool true)))
        buf.Emit(X64.movImm64 Reg.RDX (uint64 (Js.Value.Tagged.mkBool false)))
        buf.Emit(X64.cmove Reg.RAX Reg.RDX)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileBinaryBuiltinWord" buf

let private compileUnaryBuiltinCachedWord (jit: JitCompiler) (builtinName: string) depth =
    let depth = min 2 (max 0 depth)
    let buf = CodeBuffer()
    if depth >= 2 then
        buf.Emit(movMemDisp8Reg Reg.R13 -16y Reg.RDX)
    if depth >= 1 then
        buf.Emit(movMemDisp8Reg Reg.R13 -8y Reg.RAX)
        buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
    else
        buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 -8y)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    match builtinName with
    | "to_number_runtime" ->
        emitRootedRawBuiltinCall buf 0 1 builtinName
    | _ ->
        buf.Emit(X64.subImm32 Reg.RSP 8)
        buf.Emit(X64.push Reg.R13)
        buf.Emit(X64.push Reg.RDI)
        emitRawCall buf builtinName
        buf.Emit(X64.truncate32 Reg.RAX)
        buf.Emit(X64.addImm32 Reg.RSP 8)
        buf.Emit(X64.pop Reg.R13)
        buf.Emit(X64.addImm32 Reg.RSP 8)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    if depth >= 2 then
        buf.Emit(movRegMemDisp8 Reg.RDX Reg.R13 -16y)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileUnaryBuiltinCachedWord" buf

let private compileBinaryBuiltinCachedWord (jit: JitCompiler) (builtinName: string) (invertBool: bool) (swapOperands: bool) depth =
    let depth = min 2 (max 0 depth)
    let buf = CodeBuffer()
    if depth >= 2 then
        buf.Emit(movMemDisp8Reg Reg.R13 -16y Reg.RDX)
        buf.Emit(movMemDisp8Reg Reg.R13 -8y Reg.RAX)
    elif depth >= 1 then
        buf.Emit(movMemDisp8Reg Reg.R13 -8y Reg.RAX)

    match depth, swapOperands with
    | d, false when d >= 2 ->
        buf.Emit(X64.movRegReg Reg.RDI Reg.RDX)
        buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
    | 1, false ->
        buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 -16y)
        buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
    | _, false ->
        buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 -16y)
        buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 -8y)
    | d, true when d >= 2 ->
        buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
        buf.Emit(X64.movRegReg Reg.RSI Reg.RDX)
    | 1, true ->
        buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
        buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 -16y)
    | _, true ->
        buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 -8y)
        buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 -16y)

    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    match builtinName with
    | "js_sub_slow_runtime"
    | "js_mul_slow_runtime"
    | "js_div_slow_runtime"
    | "js_mod_slow_runtime"
    | "array_spread_append"
    | "iter_take"
    | "method_arr_push"
    | "arr_push" ->
        emitRootedRawBuiltinCall buf 0 2 builtinName
    | _ ->
        buf.Emit(X64.push Reg.R13)
        buf.Emit(X64.push Reg.RSI)
        buf.Emit(X64.push Reg.RDI)
        emitRawCall buf builtinName
        buf.Emit(X64.truncate32 Reg.RAX)
        buf.Emit(X64.addImm32 Reg.RSP 16)
        buf.Emit(X64.pop Reg.R13)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    if invertBool then
        buf.Emit(X64.cmpImm32 Reg.RAX (int32 (Js.Value.Tagged.mkBool true)))
        buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkBool true)))
        buf.Emit(X64.movImm64 Reg.RDX (uint64 (Js.Value.Tagged.mkBool false)))
        buf.Emit(X64.cmove Reg.RAX Reg.RDX)
    buf.Emit(X64.subImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileBinaryBuiltinCachedWord" buf

let private emitTypeofCodeReturn (buf: CodeBuffer) (donePatches: ResizeArray<int>) code =
    buf.Emit(X64.movImm32 Reg.RAX (uint32 code))
    buf.Emit(X64.jmpRel32 0)
    donePatches.Add(buf.Position - 4)

let private emitTypeofCodeFromRdi (buf: CodeBuffer) =
    let donePatches = ResizeArray<int>()
    buf.Emit(X64.truncate32 Reg.RDI)
    buf.Emit(X64.xorRegReg Reg.RAX Reg.RAX) // default: "undefined"
    buf.Emit(X64.movRegReg Reg.RCX Reg.RDI)
    buf.Emit(andImm32 Reg.RCX 7)

    buf.Emit(X64.cmpImm32 Reg.RCX 1)
    buf.Emit(X64.jneRel32 0)
    let notSmiPatch = buf.Position - 4
    emitTypeofCodeReturn buf donePatches typeofNumberCode

    patchRel32 buf notSmiPatch buf.Position
    buf.Emit(X64.cmpImm32 Reg.RCX 2)
    buf.Emit(X64.jneRel32 0)
    let notNullPatch = buf.Position - 4
    emitTypeofCodeReturn buf donePatches typeofObjectCode

    patchRel32 buf notNullPatch buf.Position
    buf.Emit(X64.cmpImm32 Reg.RCX 3)
    buf.Emit(X64.jeRel32 0)
    donePatches.Add(buf.Position - 4)

    buf.Emit(X64.cmpImm32 Reg.RCX 4)
    buf.Emit(X64.jeRel32 0)
    let falseBoolPatch = buf.Position - 4
    buf.Emit(X64.cmpImm32 Reg.RCX 5)
    buf.Emit(X64.jneRel32 0)
    let notBoolPatch = buf.Position - 4
    patchRel32 buf falseBoolPatch buf.Position
    emitTypeofCodeReturn buf donePatches typeofBooleanCode

    patchRel32 buf notBoolPatch buf.Position
    buf.Emit(X64.cmpImm32 Reg.RCX 6)
    buf.Emit(X64.jneRel32 0)
    let notImmediateSymbolPatch = buf.Position - 4
    emitTypeofCodeReturn buf donePatches typeofSymbolCode

    patchRel32 buf notImmediateSymbolPatch buf.Position
    buf.Emit(X64.cmpImm32 Reg.RCX 0)
    buf.Emit(X64.jneRel32 0)
    donePatches.Add(buf.Position - 4)
    buf.Emit(X64.testRegReg Reg.RDI Reg.RDI)
    buf.Emit(X64.jeRel32 0)
    donePatches.Add(buf.Position - 4)

    buf.Emit(X64.movRegReg Reg.RDX Reg.RDI)
    buf.Emit(X64.addRegReg Reg.RDX Reg.R14)
    let heapLoopPos = buf.Position
    buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.RDX 0)
    buf.Emit(andImm32 Reg.RCX 0xFF)
    buf.Emit(X64.cmpImm32 Reg.RCX 7)
    buf.Emit(X64.jneRel32 0)
    let heapResolvedPatch = buf.Position - 4
    buf.Emit(mov32RegMemDisp32 Reg.RDX Reg.RDX 4)
    buf.Emit(X64.addRegReg Reg.RDX Reg.R14)
    buf.Emit(X64.jmpRel32 0)
    patchRel32 buf (buf.Position - 4) heapLoopPos

    patchRel32 buf heapResolvedPatch buf.Position
    buf.Emit(X64.cmpImm32 Reg.RCX 0)
    buf.Emit(X64.jneRel32 0)
    let heapNotNumberPatch = buf.Position - 4
    emitTypeofCodeReturn buf donePatches typeofNumberCode

    patchRel32 buf heapNotNumberPatch buf.Position
    buf.Emit(X64.cmpImm32 Reg.RCX 1)
    buf.Emit(X64.jneRel32 0)
    let heapNotStringPatch = buf.Position - 4
    emitTypeofCodeReturn buf donePatches typeofStringCode

    patchRel32 buf heapNotStringPatch buf.Position
    buf.Emit(X64.cmpImm32 Reg.RCX 3)
    buf.Emit(X64.jneRel32 0)
    let heapNotFunctionPatch = buf.Position - 4
    emitTypeofCodeReturn buf donePatches typeofFunctionCode

    patchRel32 buf heapNotFunctionPatch buf.Position
    buf.Emit(X64.cmpImm32 Reg.RCX 5)
    buf.Emit(X64.jneRel32 0)
    let heapNotSymbolPatch = buf.Position - 4
    emitTypeofCodeReturn buf donePatches typeofSymbolCode

    patchRel32 buf heapNotSymbolPatch buf.Position
    buf.Emit(X64.movImm32 Reg.RAX (uint32 typeofObjectCode))

    let donePos = buf.Position
    for patch in donePatches do
        patchRel32 buf patch donePos

let private emitTypeofCompareFromRdi (buf: CodeBuffer) expectedCode invertBool =
    emitTypeofCodeFromRdi buf
    buf.Emit(X64.cmpImm32 Reg.RAX expectedCode)
    buf.Emit(X64.movImm32 Reg.RAX 0u)
    buf.Emit((if invertBool then setne else sete) Reg.RAX)
    buf.Emit(X64.orImm32 Reg.RAX 4)

let private compileTypeofCompareWord (jit: JitCompiler) expectedCode invertBool =
    let buf = CodeBuffer()
    buf.Emit(X64.subImm32 Reg.R13 8)
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 0y)
    emitTypeofCompareFromRdi buf expectedCode invertBool
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileTypeofCompareWord" buf

let private compileTypeofCompareCachedWord (jit: JitCompiler) expectedCode invertBool depth =
    let depth = min 2 (max 0 depth)
    let buf = CodeBuffer()
    if depth >= 1 then
        buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
    else
        buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 -8y)
    emitTypeofCompareFromRdi buf expectedCode invertBool
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileTypeofCompareCachedWord" buf

let private compileTypeofWord (jit: JitCompiler) =
    compileUnaryBuiltinWord jit "js_typeof"

let private compilePushNumberWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(movRegMem Reg.RDI Reg.R10)
    buf.Emit(X64.addImm32 Reg.R10 8)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(X64.subImm32 Reg.RSP 8)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.RDI)
    emitRawCall buf "num_from_f64_bits"
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 8)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.addImm32 Reg.RSP 8)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compilePushNumberWord" buf

/// Operand-tag check for Smi+Smi binops.  Branches to slowLabel hooks if
/// either RDI or RSI is not a Smi (low 3 bits != 001).
let private emitSmiSmiTagCheck (buf: CodeBuffer) (recordSlowPatch: int -> unit) =
    buf.Emit(X64.movRegReg Reg.RAX Reg.RDI)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.Emit(X64.cmpImm32 Reg.RAX 1)
    buf.Emit(X64.jneRel32 0); recordSlowPatch (buf.Position - 4)
    buf.Emit(X64.movRegReg Reg.RAX Reg.RSI)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.Emit(X64.cmpImm32 Reg.RAX 1)
    buf.Emit(X64.jneRel32 0); recordSlowPatch (buf.Position - 4)

/// Emit a Smi+Smi fast path for `+`. Operands in RDI and RSI; result in RAX
/// on success. On miss branches to slowLabel.
/// a = (av<<3)|1, b = (bv<<3)|1. a + b = (av+bv)<<3 + 2 = ((av+bv)<<3 | 1) + 1.
/// So result = a + b - 1 (with 32-bit overflow check).
let private emitSmiSmiAddFastPath (buf: CodeBuffer) (recordSlowPatch: int -> unit) =
    emitSmiSmiTagCheck buf recordSlowPatch
    buf.Emit(X64.truncate32 Reg.RDI)
    buf.Emit(X64.addRegReg32 Reg.RDI Reg.RSI)
    buf.Emit(X64.joRel32 0); recordSlowPatch (buf.Position - 4)
    buf.Emit(X64.movRegReg Reg.RAX Reg.RDI)
    buf.Emit(X64.subImm32 Reg.RAX 1)
    buf.Emit(X64.movsxd Reg.RAX)

/// Emit a Smi-Smi fast path for `-`. Operands in RDI and RSI; result in RAX.
/// a - b = (av<<3 | 1) - (bv<<3 | 1) = (av - bv) << 3. Restore tag with `+ 1`.
let private emitSmiSmiSubFastPath (buf: CodeBuffer) (recordSlowPatch: int -> unit) =
    emitSmiSmiTagCheck buf recordSlowPatch
    buf.Emit(X64.truncate32 Reg.RDI)
    buf.Emit(subRegReg32 Reg.RDI Reg.RSI)
    buf.Emit(X64.joRel32 0); recordSlowPatch (buf.Position - 4)
    buf.Emit(X64.movRegReg Reg.RAX Reg.RDI)
    buf.Emit(X64.addImm32 Reg.RAX 1)
    buf.Emit(X64.movsxd Reg.RAX)

/// Emit a Smi-Smi fast path for a signed comparison.  Both operands must be
/// Smi; the result is jsTrue/jsFalse based on `setccByte(rdi cmp rsi)`.
let private emitSmiSmiCompareFastPath
    (setccByte: Reg -> byte[])
    (buf: CodeBuffer)
    (recordSlowPatch: int -> unit) =
    emitSmiSmiTagCheck buf recordSlowPatch
    buf.Emit(X64.xorRegReg Reg.RAX Reg.RAX)
    buf.Emit(X64.cmpRegReg32 Reg.RDI Reg.RSI)
    buf.Emit(setccByte Reg.RAX)
    // OR rax, 4 -> jsFalse (4) when al was 0, jsTrue (5) when al was 1.
    buf.Emit(X64.orImm32 Reg.RAX 4)

let private emitSmiSmiLtFastPath (buf: CodeBuffer) (recordSlowPatch: int -> unit) =
    emitSmiSmiCompareFastPath setl buf recordSlowPatch

let private emitSmiSmiLeFastPath (buf: CodeBuffer) (recordSlowPatch: int -> unit) =
    emitSmiSmiCompareFastPath setle buf recordSlowPatch

/// Conservative strict-equality fast path.  Strings and heap numbers still go
/// to the slow builtin because strings compare by contents and numbers need
/// NaN/+0/-0 handling; immediate values and object identity can be decided here.
let private emitStrictEqFastPath (buf: CodeBuffer) (recordSlowPatch: int -> unit) =
    let truePatches = ResizeArray<int>()
    let falsePatches = ResizeArray<int>()
    let jmpTo (patches: ResizeArray<int>) =
        buf.Emit(X64.jmpRel32 0)
        patches.Add(buf.Position - 4)

    // Stack slots store compressed 32-bit JS values; upper halves can be stale
    // when a producer used a 32-bit store. Normalize before comparing or adding
    // the heap base.
    buf.Emit(X64.truncate32 Reg.RDI)
    buf.Emit(X64.truncate32 Reg.RSI)

    buf.Emit(X64.cmpRegReg32 Reg.RDI Reg.RSI)
    buf.Emit(X64.jneRel32 0)
    let jneNotSamePatch = buf.Position - 4

    // Same bits: true for immediates and same heap object/string.  Same heap
    // number can be NaN, so leave that one to the slow path.
    buf.Emit(X64.movRegReg Reg.RAX Reg.RDI)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.Emit(X64.cmpImm32 Reg.RAX 0)
    buf.Emit(X64.jneRel32 0)
    truePatches.Add(buf.Position - 4)
    buf.Emit(X64.testRegReg Reg.RDI Reg.RDI)
    buf.Emit(X64.jeRel32 0)
    truePatches.Add(buf.Position - 4)
    buf.Emit(X64.movRegReg Reg.RAX Reg.RDI)
    buf.Emit(X64.addRegReg Reg.RAX Reg.R14)
    buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.RAX 0)
    buf.Emit(andImm32 Reg.RCX 0xFF)
    buf.Emit(X64.cmpImm32 Reg.RCX 0)
    buf.Emit(X64.jeRel32 0)
    recordSlowPatch (buf.Position - 4)
    jmpTo truePatches

    let notSamePos = buf.Position
    patchRel32 buf jneNotSamePatch notSamePos

    buf.Emit(X64.movRegReg Reg.RAX Reg.RDI)
    buf.Emit(andImm32 Reg.RAX 7)                    // tagA
    buf.Emit(X64.movRegReg Reg.RCX Reg.RSI)
    buf.Emit(andImm32 Reg.RCX 7)                    // tagB
    buf.Emit(X64.cmpRegReg32 Reg.RAX Reg.RCX)
    buf.Emit(X64.jeRel32 0)
    let jeSameTagPatch = buf.Position - 4

    // Different tags are false except Smi-vs-heap-number, which needs the
    // numeric slow path to decide e.g. 1 === 1.0.  Smi-vs-non-number-heap is
    // common in framework probes and can be decided without entering the
    // generic builtin.
    buf.Emit(X64.cmpImm32 Reg.RAX 1)
    buf.Emit(X64.jneRel32 0)
    let jneTagANotSmiPatch = buf.Position - 4
    buf.Emit(X64.cmpImm32 Reg.RCX 0)
    buf.Emit(X64.jeRel32 0)
    let jeSmiVsHeapPatch = buf.Position - 4
    jmpTo falsePatches

    let smiVsHeapPos = buf.Position
    patchRel32 buf jeSmiVsHeapPatch smiVsHeapPos
    buf.Emit(X64.movRegReg Reg.RDX Reg.RSI)
    buf.Emit(X64.addRegReg Reg.RDX Reg.R14)
    buf.Emit(mov32RegMemDisp32 Reg.RDX Reg.RDX 0)
    buf.Emit(andImm32 Reg.RDX 0xFF)
    buf.Emit(X64.cmpImm32 Reg.RDX 7)
    buf.Emit(X64.jeRel32 0)
    recordSlowPatch (buf.Position - 4)
    buf.Emit(X64.cmpImm32 Reg.RDX 0)
    buf.Emit(X64.jeRel32 0)
    recordSlowPatch (buf.Position - 4)
    jmpTo falsePatches

    let tagANotSmiPos = buf.Position
    patchRel32 buf jneTagANotSmiPatch tagANotSmiPos
    buf.Emit(X64.cmpImm32 Reg.RAX 0)
    buf.Emit(X64.jneRel32 0)
    let jneTagANotHeapPatch = buf.Position - 4
    buf.Emit(X64.cmpImm32 Reg.RCX 1)
    buf.Emit(X64.jeRel32 0)
    let jeHeapVsSmiPatch = buf.Position - 4
    jmpTo falsePatches

    let heapVsSmiPos = buf.Position
    patchRel32 buf jeHeapVsSmiPatch heapVsSmiPos
    buf.Emit(X64.movRegReg Reg.RDX Reg.RDI)
    buf.Emit(X64.addRegReg Reg.RDX Reg.R14)
    buf.Emit(mov32RegMemDisp32 Reg.RDX Reg.RDX 0)
    buf.Emit(andImm32 Reg.RDX 0xFF)
    buf.Emit(X64.cmpImm32 Reg.RDX 7)
    buf.Emit(X64.jeRel32 0)
    recordSlowPatch (buf.Position - 4)
    buf.Emit(X64.cmpImm32 Reg.RDX 0)
    buf.Emit(X64.jeRel32 0)
    recordSlowPatch (buf.Position - 4)
    jmpTo falsePatches

    let tagANotHeapPos = buf.Position
    patchRel32 buf jneTagANotHeapPatch tagANotHeapPos
    jmpTo falsePatches

    let sameTagPos = buf.Position
    patchRel32 buf jeSameTagPatch sameTagPos
    buf.Emit(X64.cmpImm32 Reg.RAX 1)
    buf.Emit(X64.jeRel32 0)
    falsePatches.Add(buf.Position - 4)
    buf.Emit(X64.cmpImm32 Reg.RAX 0)
    buf.Emit(X64.jneRel32 0)
    falsePatches.Add(buf.Position - 4)

    // Different heap references.  Forwarded pointers, strings, and numbers
    // need slow handling; other heap values compare by identity and are false.
    buf.Emit(X64.movRegReg Reg.RDX Reg.RDI)
    buf.Emit(X64.addRegReg Reg.RDX Reg.R14)
    buf.Emit(mov32RegMemDisp32 Reg.RDX Reg.RDX 0)
    buf.Emit(andImm32 Reg.RDX 0xFF)
    buf.Emit(X64.cmpImm32 Reg.RDX 7)
    buf.Emit(X64.jeRel32 0)
    recordSlowPatch (buf.Position - 4)
    buf.Emit(X64.movRegReg Reg.R10 Reg.RSI)
    buf.Emit(X64.addRegReg Reg.R10 Reg.R14)
    buf.Emit(mov32RegMemDisp32 Reg.R10 Reg.R10 0)
    buf.Emit(andImm32 Reg.R10 0xFF)
    buf.Emit(X64.cmpImm32 Reg.R10 7)
    buf.Emit(X64.jeRel32 0)
    recordSlowPatch (buf.Position - 4)
    buf.Emit(X64.cmpRegReg32 Reg.RDX Reg.R10)
    buf.Emit(X64.jneRel32 0)
    falsePatches.Add(buf.Position - 4)
    buf.Emit(X64.cmpImm32 Reg.RDX 0)
    buf.Emit(X64.jeRel32 0)
    recordSlowPatch (buf.Position - 4)
    buf.Emit(X64.cmpImm32 Reg.RDX 1)
    buf.Emit(X64.jeRel32 0)
    let jeBothStringsPatch = buf.Position - 4
    jmpTo falsePatches

    let bothStringsPos = buf.Position
    patchRel32 buf jeBothStringsPatch bothStringsPos
    buf.Emit(X64.movRegReg Reg.RCX Reg.RDI)
    buf.Emit(X64.addRegReg Reg.RCX Reg.R14)
    buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.RCX 0)
    buf.Emit(X64.shrImm Reg.RCX 8)
    buf.Emit(X64.movRegReg Reg.R11 Reg.RSI)
    buf.Emit(X64.addRegReg Reg.R11 Reg.R14)
    buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.R11 0)
    buf.Emit(X64.shrImm Reg.R11 8)
    buf.Emit(X64.cmpRegReg32 Reg.RCX Reg.R11)
    buf.Emit(X64.jneRel32 0)
    falsePatches.Add(buf.Position - 4)
    buf.Emit(X64.testRegReg Reg.RCX Reg.RCX)
    buf.Emit(X64.jeRel32 0)
    truePatches.Add(buf.Position - 4)
    buf.Emit(X64.jmpRel32 0)
    recordSlowPatch (buf.Position - 4)

    let truePos = buf.Position
    for p in truePatches do patchRel32 buf p truePos
    buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkBool true)))
    buf.Emit(X64.jmpRel32 0)
    let doneFromTruePatch = buf.Position - 4

    let falsePos = buf.Position
    for p in falsePatches do patchRel32 buf p falsePos
    buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkBool false)))

    let donePos = buf.Position
    patchRel32 buf doneFromTruePatch donePos

/// Smi & Smi: a = (av<<3)|1, b = (bv<<3)|1.  a & b = ((av&bv)<<3) | 1,
/// already the right encoding.
let private emitSmiSmiBitAndFastPath (buf: CodeBuffer) (recordSlowPatch: int -> unit) =
    emitSmiSmiTagCheck buf recordSlowPatch
    buf.Emit(X64.movRegReg Reg.RAX Reg.RDI)
    buf.Emit(andRegReg Reg.RAX Reg.RSI)

/// Smi | Smi: a | b = ((av|bv)<<3) | 1, already encoded.
let private emitSmiSmiBitOrFastPath (buf: CodeBuffer) (recordSlowPatch: int -> unit) =
    emitSmiSmiTagCheck buf recordSlowPatch
    buf.Emit(X64.movRegReg Reg.RAX Reg.RDI)
    buf.Emit(orRegReg Reg.RAX Reg.RSI)

/// Smi ^ Smi: a ^ b = ((av^bv)<<3) | 0 — XOR clears the duplicate tag bits.
/// Restore the Smi tag with OR 1.
let private emitSmiSmiBitXorFastPath (buf: CodeBuffer) (recordSlowPatch: int -> unit) =
    emitSmiSmiTagCheck buf recordSlowPatch
    buf.Emit(X64.movRegReg Reg.RAX Reg.RDI)
    buf.Emit(X64.xorRegReg Reg.RAX Reg.RSI)
    buf.Emit(X64.orImm32 Reg.RAX 1)

/// Verify the value in RAX (64-bit signed) fits the 29-bit Smi range
/// [-2^28, 2^28 - 1] and re-encode it as a Smi. On overflow, jumps to slow.
let private emitSmiRangeCheckAndEncode (buf: CodeBuffer) (recordSlowPatch: int -> unit) =
    buf.Emit(X64.cmpImm32 Reg.RAX 0x10000000)
    buf.Emit(X64.jgeRel32 0); recordSlowPatch (buf.Position - 4)
    buf.Emit(X64.cmpImm32 Reg.RAX -0x10000000)
    buf.Emit(X64.jlRel32 0); recordSlowPatch (buf.Position - 4)
    buf.Emit(X64.shlImm Reg.RAX 3)
    buf.Emit(X64.orImm32 Reg.RAX 1)

/// Smi << Smi: strip both tags, shift by (bv & 31), re-tag. Bail to slow
/// path if the result doesn't fit in the 29-bit Smi range.  Uses RCX as the
/// shift count (required by SHL r/m32, CL).
let private emitSmiSmiShlFastPath (buf: CodeBuffer) (recordSlowPatch: int -> unit) =
    emitSmiSmiTagCheck buf recordSlowPatch
    buf.Emit(X64.movRegReg Reg.RCX Reg.RSI)
    buf.Emit(X64.sarImm Reg.RCX 3)
    buf.Emit(andImm32 Reg.RCX 31)
    buf.Emit(X64.movRegReg Reg.RAX Reg.RDI)
    buf.Emit(X64.movsxd Reg.RAX)
    buf.Emit(X64.sarImm Reg.RAX 3)
    buf.Emit(shlRegCl32 Reg.RAX)
    buf.Emit(X64.movsxd Reg.RAX)
    emitSmiRangeCheckAndEncode buf recordSlowPatch

/// Smi >> Smi (arithmetic): result always fits since we're losing precision.
let private emitSmiSmiShrFastPath (buf: CodeBuffer) (recordSlowPatch: int -> unit) =
    emitSmiSmiTagCheck buf recordSlowPatch
    buf.Emit(X64.movRegReg Reg.RCX Reg.RSI)
    buf.Emit(X64.sarImm Reg.RCX 3)
    buf.Emit(andImm32 Reg.RCX 31)
    buf.Emit(X64.movRegReg Reg.RAX Reg.RDI)
    buf.Emit(X64.movsxd Reg.RAX)
    buf.Emit(X64.sarImm Reg.RAX 3)
    buf.Emit(sarRegCl32 Reg.RAX)
    buf.Emit(X64.movsxd Reg.RAX)
    buf.Emit(X64.shlImm Reg.RAX 3)
    buf.Emit(X64.orImm32 Reg.RAX 1)

/// Smi >>> Smi (zero-extending shift): result is uint32, which may exceed
/// 2^28-1.  Bail to slow path on overflow so the slow path can allocate a
/// heap number.
let private emitSmiSmiUShrFastPath (buf: CodeBuffer) (recordSlowPatch: int -> unit) =
    emitSmiSmiTagCheck buf recordSlowPatch
    buf.Emit(X64.movRegReg Reg.RCX Reg.RSI)
    buf.Emit(X64.sarImm Reg.RCX 3)
    buf.Emit(andImm32 Reg.RCX 31)
    buf.Emit(X64.movRegReg Reg.RAX Reg.RDI)
    buf.Emit(X64.movsxd Reg.RAX)
    buf.Emit(X64.sarImm Reg.RAX 3)
    // Truncate to uint32 before the shift so SHR produces a logical right
    // shift of the unsigned representation.  movsxd-ing av first means
    // negative inputs have ffffffff80000000-style high bits; we re-truncate
    // to 32 bits by zero-extending with `mov eax, eax`.
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(shrRegCl32 Reg.RAX)
    // Result in EAX (zero-extended).  Range check: must be < 2^28 to encode.
    emitSmiRangeCheckAndEncode buf recordSlowPatch

let private compileAddWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.subImm32 Reg.R13 16)
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 0y)
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 8y)
    let slowPatches = System.Collections.Generic.List<int>()
    emitSmiSmiAddFastPath buf slowPatches.Add
    // Fast-path return: push result, bump R13 by one slot.
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    // Slow path stays on the JIT side.  The consumed operands are still live
    // inputs to js_add_slow, so include them in the transient root frame.
    let slowPos = buf.Position
    for p in slowPatches do patchRel32 buf p slowPos
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 0y)
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 8y)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitRootedRawBuiltinCall buf 16 2 "js_add_slow_runtime"
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileAddWord" buf

let private compileAddCachedWord (jit: JitCompiler) depth =
    let depth = min 2 (max 0 depth)
    let buf = CodeBuffer()
    // TOS/NOS are VM state, not caller-save temporaries.  Materialize cached
    // operands before the fast path so any slow raw call sees walkable homes.
    if depth >= 2 then
        buf.Emit(movMemDisp8Reg Reg.R13 -16y Reg.RDX)
        buf.Emit(movMemDisp8Reg Reg.R13 -8y Reg.RAX)
    elif depth >= 1 then
        buf.Emit(movMemDisp8Reg Reg.R13 -8y Reg.RAX)
    // Set up RDI = a, RSI = b from the cached/memory operands.  RSI is
    // preserved through the Smi+Smi fast path; RDI is clobbered.
    match depth with
    | d when d >= 2 ->
        // Top-2 = RDX (a), Top-1 = RAX (b).
        buf.Emit(X64.movRegReg Reg.RDI Reg.RDX)
        buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
    | 1 ->
        // Top-1 = [r13-16] (a, in memory), Top = RAX (b, cached).
        buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 -16y)
        buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
    | _ ->
        buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 -16y)
        buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 -8y)
    let slowPatches = System.Collections.Generic.List<int>()
    emitSmiSmiAddFastPath buf slowPatches.Add
    // Fast path: result already in RAX, pop one stack slot.
    buf.Emit(X64.subImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    let slowPos = buf.Position
    for p in slowPatches do patchRel32 buf p slowPos
    // Slow path: recover both operands from flushed homes and stay entirely in
    // JIT code.  R13 still points at the old top, so consumedBytes=0 roots the
    // cached operands already materialized on the eval stack.
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 -16y)
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 -8y)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitRootedRawBuiltinCall buf 0 2 "js_add_slow_runtime"
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(X64.subImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileAddCachedWord" buf

/// Compile a binary builtin word with a Smi+Smi fast path inlined before the
/// builtin call.  The fast-path emitter must leave the result in RAX (low 32
/// bits zero-extended) on success.
let private compileBinaryBuiltinWordWithFastPath
    (jit: JitCompiler)
    (builtinName: string)
    (invertBool: bool)
    (swapOperands: bool)
    (emitFastPath: CodeBuffer -> (int -> unit) -> unit) =
    let buf = CodeBuffer()
    buf.Emit(X64.subImm32 Reg.R13 16)
    if swapOperands then
        buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 8y)
        buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 0y)
    else
        buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 0y)
        buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 8y)
    let slowPatches = System.Collections.Generic.List<int>()
    emitFastPath buf slowPatches.Add
    if invertBool then
        buf.Emit(X64.cmpImm32 Reg.RAX (int32 (Js.Value.Tagged.mkBool true)))
        buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkBool true)))
        buf.Emit(X64.movImm64 Reg.RDX (uint64 (Js.Value.Tagged.mkBool false)))
        buf.Emit(X64.cmove Reg.RAX Reg.RDX)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    let slowPos = buf.Position
    for p in slowPatches do patchRel32 buf p slowPos
    if swapOperands then
        buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 8y)
        buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 0y)
    else
        buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 0y)
        buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 8y)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    match builtinName with
    | "js_sub_slow_runtime"
    | "js_mul_slow_runtime"
    | "js_div_slow_runtime"
    | "js_mod_slow_runtime" ->
        emitRootedRawBuiltinCall buf 16 2 builtinName
    | _ ->
        buf.Emit(X64.push Reg.R13)
        buf.Emit(X64.push Reg.RSI)
        buf.Emit(X64.push Reg.RDI)
        emitRawCall buf builtinName
        buf.Emit(X64.truncate32 Reg.RAX)
        buf.Emit(X64.addImm32 Reg.RSP 16)
        buf.Emit(X64.pop Reg.R13)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    if invertBool then
        buf.Emit(X64.cmpImm32 Reg.RAX (int32 (Js.Value.Tagged.mkBool true)))
        buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkBool true)))
        buf.Emit(X64.movImm64 Reg.RDX (uint64 (Js.Value.Tagged.mkBool false)))
        buf.Emit(X64.cmove Reg.RAX Reg.RDX)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileBinaryBuiltinWordWithFastPath" buf

/// Compile a cached binary builtin word with an inline Smi+Smi fast path.
/// Strategy: write the cached values back to memory in the prologue so that
/// (a) GC during the slow-path call sees the right values and (b) the slow
/// path can re-read from memory exactly like the uncached version.  The fast
/// path doesn't touch memory after that (it works on the registers we set
/// up), so the only extra cost vs the no-flush version is the memory stores.
let private compileBinaryBuiltinCachedWordWithFastPath
    (jit: JitCompiler)
    (builtinName: string)
    (invertBool: bool)
    (swapOperands: bool)
    depth
    (emitFastPath: CodeBuffer -> (int -> unit) -> unit) =
    let depth = min 2 (max 0 depth)
    let buf = CodeBuffer()
    // Flush stack cache to memory so the slow path can re-read operands.
    if depth >= 2 then
        buf.Emit(movMemDisp8Reg Reg.R13 -16y Reg.RDX)
        buf.Emit(movMemDisp8Reg Reg.R13 -8y Reg.RAX)
    elif depth >= 1 then
        buf.Emit(movMemDisp8Reg Reg.R13 -8y Reg.RAX)
    // Set up RDI/RSI from memory (matches uncached convention).
    if swapOperands then
        buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 -8y)
        buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 -16y)
    else
        buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 -16y)
        buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 -8y)
    let slowPatches = System.Collections.Generic.List<int>()
    emitFastPath buf slowPatches.Add
    if invertBool then
        buf.Emit(X64.cmpImm32 Reg.RAX (int32 (Js.Value.Tagged.mkBool true)))
        buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkBool true)))
        buf.Emit(X64.movImm64 Reg.RDX (uint64 (Js.Value.Tagged.mkBool false)))
        buf.Emit(X64.cmove Reg.RAX Reg.RDX)
    buf.Emit(X64.subImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    let slowPos = buf.Position
    for p in slowPatches do patchRel32 buf p slowPos
    // Slow path: reload operands from memory (which we already flushed in the
    // prologue).  This mirrors compileBinaryBuiltinCachedWord's slow path.
    if swapOperands then
        buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 -8y)
        buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 -16y)
    else
        buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 -16y)
        buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 -8y)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    match builtinName with
    | "js_sub_slow_runtime"
    | "js_mul_slow_runtime"
    | "js_div_slow_runtime"
    | "js_mod_slow_runtime" ->
        emitRootedRawBuiltinCall buf 0 2 builtinName
    | _ ->
        buf.Emit(X64.push Reg.R13)
        buf.Emit(X64.push Reg.RSI)
        buf.Emit(X64.push Reg.RDI)
        emitRawCall buf builtinName
        buf.Emit(X64.truncate32 Reg.RAX)
        buf.Emit(X64.addImm32 Reg.RSP 16)
        buf.Emit(X64.pop Reg.R13)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    if invertBool then
        buf.Emit(X64.cmpImm32 Reg.RAX (int32 (Js.Value.Tagged.mkBool true)))
        buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkBool true)))
        buf.Emit(X64.movImm64 Reg.RDX (uint64 (Js.Value.Tagged.mkBool false)))
        buf.Emit(X64.cmove Reg.RAX Reg.RDX)
    buf.Emit(X64.subImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileBinaryBuiltinCachedWordWithFastPath" buf

let private getAddWord jit =
    if wordAddAddr = 0L then
        wordAddAddr <- compileAddWord jit
    wordAddAddr

let private getPushNumberWord jit =
    if wordPushNumberAddr = 0L then
        wordPushNumberAddr <- compilePushNumberWord jit
    wordPushNumberAddr

let private getTypeofWord jit =
    if wordTypeofAddr = 0L then
        wordTypeofAddr <- compileTypeofWord jit
    wordTypeofAddr

let private getTypeofCompareWord jit expectedCode invertBool =
    let key = (expectedCode, invertBool, -1)
    match typeofCompareWordAddrCache.TryGetValue key with
    | true, addr -> addr
    | _ ->
        let addr = compileTypeofCompareWord jit expectedCode invertBool
        typeofCompareWordAddrCache.[key] <- addr
        addr

let private getTypeofCompareCachedWord jit expectedCode invertBool depth =
    let depth = min 2 (max 0 depth)
    let key = (expectedCode, invertBool, depth)
    match typeofCompareWordAddrCache.TryGetValue key with
    | true, addr -> addr
    | _ ->
        let addr = compileTypeofCompareCachedWord jit expectedCode invertBool depth
        typeofCompareWordAddrCache.[key] <- addr
        addr

let private binaryBuiltinSmiFastPath = function
    | "js_sub_slow"
    | "js_sub_slow_runtime" -> Some emitSmiSmiSubFastPath
    | "jsLessThan"   -> Some emitSmiSmiLtFastPath
    | "jsLessOrEqual" -> Some emitSmiSmiLeFastPath
    | "strictEqual"  -> Some emitStrictEqFastPath
    // For two smis, `==`/`!=` are identical to `===`/`!==` (both numeric value
    // compare; smis are never NaN). Non-smi operands fall through to loose_eq.
    | "loose_eq"     -> Some (emitSmiSmiCompareFastPath sete)
    | "js_bitand"    -> Some emitSmiSmiBitAndFastPath
    | "js_bitor"     -> Some emitSmiSmiBitOrFastPath
    | "js_bitxor"    -> Some emitSmiSmiBitXorFastPath
    | "js_shl"       -> Some emitSmiSmiShlFastPath
    | "js_shr"       -> Some emitSmiSmiShrFastPath
    | "js_ushr"      -> Some emitSmiSmiUShrFastPath
    | _ -> None

let private getBinaryBuiltinWord jit builtinName invertBool =
    let key = (builtinName, invertBool, false)
    match binaryWordAddrCache.TryGetValue key with
    | true, addr -> addr
    | _ ->
        let addr =
            match binaryBuiltinSmiFastPath builtinName with
            | Some emitFastPath ->
                compileBinaryBuiltinWordWithFastPath jit builtinName invertBool false emitFastPath
            | None ->
                compileBinaryBuiltinWord jit builtinName invertBool false
        binaryWordAddrCache.[key] <- addr
        addr

let private getBinaryBuiltinWordSwapped jit builtinName invertBool =
    let key = (builtinName, invertBool, true)
    match binaryWordAddrCache.TryGetValue key with
    | true, addr -> addr
    | _ ->
        let addr =
            match binaryBuiltinSmiFastPath builtinName with
            | Some emitFastPath ->
                compileBinaryBuiltinWordWithFastPath jit builtinName invertBool true emitFastPath
            | None ->
                compileBinaryBuiltinWord jit builtinName invertBool true
        binaryWordAddrCache.[key] <- addr
        addr

let private getUnaryBuiltinWord jit builtinName =
    match unaryWordAddrCache.TryGetValue builtinName with
    | true, addr -> addr
    | _ ->
        let addr = compileUnaryBuiltinWord jit builtinName
        unaryWordAddrCache.[builtinName] <- addr
        addr

let private getNullaryBuiltinWord jit builtinName =
    match nullaryWordAddrCache.TryGetValue builtinName with
    | true, addr -> addr
    | _ ->
        let addr = compileNullaryBuiltinWord jit builtinName
        nullaryWordAddrCache.[builtinName] <- addr
        addr

let private getBinaryBuiltinCachedWord jit builtinName invertBool swapOperands depth =
    let depth = min 2 (max 0 depth)
    let key = (builtinName, invertBool, swapOperands, depth)
    match binaryCachedWordAddrCache.TryGetValue key with
    | true, addr -> addr
    | _ ->
        let addr =
            match binaryBuiltinSmiFastPath builtinName with
            | Some emitFastPath ->
                compileBinaryBuiltinCachedWordWithFastPath
                    jit builtinName invertBool swapOperands depth emitFastPath
            | None ->
                compileBinaryBuiltinCachedWord jit builtinName invertBool swapOperands depth
        binaryCachedWordAddrCache.[key] <- addr
        addr

let private getUnaryBuiltinCachedWord jit builtinName depth =
    let depth = min 2 (max 0 depth)
    let key = (builtinName, depth)
    match unaryCachedWordAddrCache.TryGetValue key with
    | true, addr -> addr
    | _ ->
        let addr = compileUnaryBuiltinCachedWord jit builtinName depth
        unaryCachedWordAddrCache.[key] <- addr
        addr

let private tryGetUnaryBuiltinSpec = function
    | Js.Lang.Ast.Not -> Some "js_not"
    | Js.Lang.Ast.BitNot -> Some "js_bitnot"
    | _ -> None

let private tryGetBinaryBuiltinSpec = function
    | Js.Lang.Ast.Sub -> Some("js_sub_slow_runtime", false, false)
    | Js.Lang.Ast.Mul -> Some("js_mul_slow_runtime", false, false)
    | Js.Lang.Ast.Div -> Some("js_div_slow_runtime", false, false)
    | Js.Lang.Ast.Mod -> Some("js_mod_slow_runtime", false, false)
    | Js.Lang.Ast.Exp -> Some("math_pow", false, false)
    | Js.Lang.Ast.Eq -> Some("loose_eq", false, false)
    | Js.Lang.Ast.Ne -> Some("loose_eq", true, false)
    | Js.Lang.Ast.StrictEq -> Some("strictEqual", false, false)
    | Js.Lang.Ast.StrictNe -> Some("strictEqual", true, false)
    | Js.Lang.Ast.Lt -> Some("jsLessThan", false, false)
    | Js.Lang.Ast.Gt -> Some("jsLessThan", false, true)
    | Js.Lang.Ast.Le -> Some("jsLessOrEqual", false, false)
    | Js.Lang.Ast.Ge -> Some("jsLessOrEqual", false, true)
    | Js.Lang.Ast.BitAnd -> Some("js_bitand", false, false)
    | Js.Lang.Ast.BitOr -> Some("js_bitor", false, false)
    | Js.Lang.Ast.BitXor -> Some("js_bitxor", false, false)
    | Js.Lang.Ast.Shl -> Some("js_shl", false, false)
    | Js.Lang.Ast.Shr -> Some("js_shr", false, false)
    | Js.Lang.Ast.UShr -> Some("js_ushr", false, false)
    | Js.Lang.Ast.In -> Some("js_in", false, false)
    | Js.Lang.Ast.InstanceOf -> Some("js_instanceof", false, false)
    | _ -> None

let private tryGetUnaryWordForOp jit = function
    | Js.Lang.Ast.Not -> Some(getUnaryBuiltinWord jit "js_not")
    | Js.Lang.Ast.BitNot -> Some(getUnaryBuiltinWord jit "js_bitnot")
    | Js.Lang.Ast.TypeOf -> Some(getTypeofWord jit)
    | _ -> None

let private tryGetBinaryWordForOp jit = function
    | Js.Lang.Ast.Add -> Some(getAddWord jit)
    | Js.Lang.Ast.Sub -> Some(getBinaryBuiltinWord jit "js_sub_slow_runtime" false)
    | Js.Lang.Ast.Mul -> Some(getBinaryBuiltinWord jit "js_mul_slow_runtime" false)
    | Js.Lang.Ast.Div -> Some(getBinaryBuiltinWord jit "js_div_slow_runtime" false)
    | Js.Lang.Ast.Mod -> Some(getBinaryBuiltinWord jit "js_mod_slow_runtime" false)
    | Js.Lang.Ast.Exp -> Some(getBinaryBuiltinWord jit "math_pow" false)
    | Js.Lang.Ast.Eq -> Some(getBinaryBuiltinWord jit "loose_eq" false)
    | Js.Lang.Ast.Ne -> Some(getBinaryBuiltinWord jit "loose_eq" true)
    | Js.Lang.Ast.StrictEq -> Some(getBinaryBuiltinWord jit "strictEqual" false)
    | Js.Lang.Ast.StrictNe -> Some(getBinaryBuiltinWord jit "strictEqual" true)
    | Js.Lang.Ast.Lt -> Some(getBinaryBuiltinWord jit "jsLessThan" false)
    | Js.Lang.Ast.Gt -> Some(getBinaryBuiltinWordSwapped jit "jsLessThan" false)
    | Js.Lang.Ast.Le -> Some(getBinaryBuiltinWord jit "jsLessOrEqual" false)
    | Js.Lang.Ast.Ge -> Some(getBinaryBuiltinWordSwapped jit "jsLessOrEqual" false)
    | Js.Lang.Ast.BitAnd -> Some(getBinaryBuiltinWord jit "js_bitand" false)
    | Js.Lang.Ast.BitOr -> Some(getBinaryBuiltinWord jit "js_bitor" false)
    | Js.Lang.Ast.BitXor -> Some(getBinaryBuiltinWord jit "js_bitxor" false)
    | Js.Lang.Ast.Shl -> Some(getBinaryBuiltinWord jit "js_shl" false)
    | Js.Lang.Ast.Shr -> Some(getBinaryBuiltinWord jit "js_shr" false)
    | Js.Lang.Ast.UShr -> Some(getBinaryBuiltinWord jit "js_ushr" false)
    | Js.Lang.Ast.In -> Some(getBinaryBuiltinWord jit "js_in" false)
    | Js.Lang.Ast.InstanceOf -> Some(getBinaryBuiltinWord jit "js_instanceof" false)
    | _ -> None

let private tryTypeofOperand = function
    | EUnary(Js.Lang.Ast.TypeOf, inner) -> Some inner
    | ETypeOf inner -> Some inner
    | _ -> None

let private tryTypeofLiteralCompare op left right =
    let invert =
        match op with
        | Js.Lang.Ast.StrictEq
        | Js.Lang.Ast.Eq -> Some false
        | Js.Lang.Ast.StrictNe
        | Js.Lang.Ast.Ne -> Some true
        | _ -> None
    match invert with
    | None -> None
    | Some invertBool ->
        match tryTypeofOperand left, right, tryTypeofOperand right, left with
        | Some inner, ELiteral(LString expected), _, _
        | _, _, Some inner, ELiteral(LString expected) ->
            tryTypeofLiteralCode expected
            |> Option.map (fun expectedCode -> inner, expectedCode, invertBool)
        | _ -> None

let private (|TypeofLiteralCompare|_|) = function
    | EBinary(op, left, right) -> tryTypeofLiteralCompare op left right
    | _ -> None

let private tryStrictEqImmediateBits = function
    | ELiteral LUndefined -> Some(int64 Js.Value.Tagged.jsUndefined)
    | ELiteral LNull -> Some(int64 Js.Value.Tagged.jsNull)
    | ELiteral(LBool value) -> Some(int64 (Js.Value.Tagged.mkBool value))
    | EUnary(Js.Lang.Ast.Void, ELiteral _) -> Some(int64 Js.Value.Tagged.jsUndefined)
    | _ -> None

let private tryStrictImmediateCompare op left right =
    let invert =
        match op with
        | Js.Lang.Ast.StrictEq -> Some false
        | Js.Lang.Ast.StrictNe -> Some true
        | _ -> None
    match invert with
    | None -> None
    | Some invertBool ->
        match tryStrictEqImmediateBits left, tryStrictEqImmediateBits right with
        | Some bits, None -> Some(right, bits, invertBool)
        | None, Some bits -> Some(left, bits, invertBool)
        | _ -> None

let private (|StrictImmediateCompare|_|) = function
    | EBinary(op, left, right) -> tryStrictImmediateCompare op left right
    | _ -> None

let private compileForInKeysWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.subImm32 Reg.R13 8)
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 0y)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitRootedRawBuiltinCall buf 8 1 "obj_keys_enum_proto"
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    writePerfMappedBuffer jit "b4_compileForInKeysWord" buf

let private getForInKeysWord jit =
    if wordForInKeysAddr = 0L then wordForInKeysAddr <- compileForInKeysWord jit
    wordForInKeysAddr

let private getPushI32Word jit =
    if wordPushI32Addr = 0L then wordPushI32Addr <- compilePushI32Word jit
    wordPushI32Addr

let private getStackCacheWord jit name depth compile =
    let depth = min 2 (max 0 depth)
    let key = (name, depth)
    match stackCacheWordAddrCache.TryGetValue key with
    | true, addr -> addr
    | _ ->
        let addr = compile jit depth
        stackCacheWordAddrCache.[key] <- addr
        addr

let private getAddCachedWord jit depth =
    getStackCacheWord jit "add" depth compileAddCachedWord

let private getPushI32CachedWord jit depth =
    getStackCacheWord jit "pushI32" depth compilePushI32CachedWord

let private getPushUndefinedCachedWord jit depth =
    getStackCacheWord jit "pushUndefined" depth compilePushUndefinedCachedWord

let private getPushGlobalThisCachedWord jit depth =
    getStackCacheWord jit "pushGlobalThis" depth compilePushGlobalThisCachedWord

let private getPushThisCachedWord jit depth =
    getStackCacheWord jit "pushThis" depth compilePushThisCachedWord

let private getLoadLocalCachedWord jit depth =
    getStackCacheWord jit "loadLocal" depth compileLoadLocalCachedWord

let private getPushUndefinedWord jit =
    if wordPushUndefinedAddr = 0L then wordPushUndefinedAddr <- compilePushUndefinedWord jit
    wordPushUndefinedAddr

let private getPushGlobalThisWord jit =
    if wordPushGlobalThisAddr = 0L then wordPushGlobalThisAddr <- compilePushGlobalThisWord jit
    wordPushGlobalThisAddr

let private getPushThisWord jit =
    if wordPushThisAddr = 0L then wordPushThisAddr <- compilePushThisWord jit
    wordPushThisAddr

let private getLoadLocalWord jit =
    if wordLoadLocalAddr = 0L then wordLoadLocalAddr <- compileLoadLocalWord jit
    wordLoadLocalAddr

let private getLoadEnvSlotWord jit =
    if wordLoadEnvSlotAddr = 0L then wordLoadEnvSlotAddr <- compileLoadEnvSlotWord jit
    wordLoadEnvSlotAddr

let private getStoreLocalWord jit =
    if wordStoreLocalAddr = 0L then wordStoreLocalAddr <- compileStoreLocalWord jit
    wordStoreLocalAddr

let private getStoreLocalPopWord jit =
    if wordStoreLocalPopAddr = 0L then wordStoreLocalPopAddr <- compileStoreLocalPopWord jit
    wordStoreLocalPopAddr

let private getInitLocalUndefinedWord jit =
    if wordInitLocalUndefinedAddr = 0L then wordInitLocalUndefinedAddr <- compileInitLocalUndefinedWord jit
    wordInitLocalUndefinedAddr

let private getDupWord jit =
    if wordDupAddr = 0L then wordDupAddr <- compileDupWord jit
    wordDupAddr

let private getDropWord jit =
    if wordDropAddr = 0L then wordDropAddr <- compileDropWord jit
    wordDropAddr

let private getDropPushUndefinedWord jit =
    if wordDropPushUndefinedAddr = 0L then wordDropPushUndefinedAddr <- compileDropPushUndefinedWord jit
    wordDropPushUndefinedAddr

let private getUnsupportedWord jit =
    if wordUnsupportedAddr = 0L then wordUnsupportedAddr <- compileUnsupportedWord jit
    wordUnsupportedAddr

let private getJumpIfFalseWord jit =
    if wordJumpIfFalseAddr = 0L then wordJumpIfFalseAddr <- compileJumpIfFalseWord jit
    wordJumpIfFalseAddr

let private getJumpIfFalseCachedWord jit depth =
    getStackCacheWord jit "jumpIfFalse" depth compileJumpIfFalseCachedWord

let private getAndKeepFalseWord jit =
    if wordAndKeepFalseAddr = 0L then wordAndKeepFalseAddr <- compileAndKeepFalseWord jit
    wordAndKeepFalseAddr

let private getOrKeepTrueWord jit =
    if wordOrKeepTrueAddr = 0L then wordOrKeepTrueAddr <- compileOrKeepTrueWord jit
    wordOrKeepTrueAddr

let private getNullishKeepWord jit =
    if wordNullishKeepAddr = 0L then wordNullishKeepAddr <- compileNullishKeepWord jit
    wordNullishKeepAddr

let private getSemanticUnaryWord jit =
    if wordSemanticUnaryAddr = 0L then wordSemanticUnaryAddr <- compileSemanticWord jit 1 true
    wordSemanticUnaryAddr

let private getSemanticBinaryFallbackWord jit =
    if wordSemanticBinaryFallbackAddr = 0L then wordSemanticBinaryFallbackAddr <- compileSemanticWord jit 2 true
    wordSemanticBinaryFallbackAddr

let private getSemanticReadWord jit =
    if wordSemanticReadAddr = 0L then wordSemanticReadAddr <- compilePropertyReadWord jit
    wordSemanticReadAddr

let private getSemanticWriteWord jit =
    if wordSemanticWriteAddr = 0L then wordSemanticWriteAddr <- compilePropertyWriteWord jit
    wordSemanticWriteAddr

let private getSemanticWriteICWord jit =
    if wordSemanticWriteICAddr = 0L then wordSemanticWriteICAddr <- compilePropertyWriteICWord jit
    wordSemanticWriteICAddr

let private getSemanticNamedReadWord jit =
    if wordSemanticNamedReadAddr = 0L then wordSemanticNamedReadAddr <- compileNamedReadWord jit
    wordSemanticNamedReadAddr

let private getSemanticNamedReadICWord jit =
    if wordSemanticNamedReadICAddr = 0L then wordSemanticNamedReadICAddr <- compileNamedReadICWord jit
    wordSemanticNamedReadICAddr

/// Emit a named-property read through the per-site IC: a threaded call to the
/// shared named-read IC word, with the symbol and IC slot address in the call
/// stream.  The receiver sits at [R13-8] and the result replaces it in place.
let private emitNamedReadIC (jit: JitCompiler) (emitter: ThreadedEmitter) (symbolOperand: int32) (icSlotAddr: int64) =
    emitThreadedCall emitter (getSemanticNamedReadICWord jit)
    emitI32 emitter symbolOperand
    emitI64 emitter icSlotAddr

let private getMethodNamedReadWord jit =
    if wordMethodNamedReadAddr = 0L then wordMethodNamedReadAddr <- compileMethodNamedReadWord jit
    wordMethodNamedReadAddr

let private getMethodNamedReadICWord jit =
    if wordMethodNamedReadICAddr = 0L then wordMethodNamedReadICAddr <- compileMethodNamedReadICWord jit
    wordMethodNamedReadICAddr

let private getMethodValueReadWord jit =
    if wordMethodValueReadAddr = 0L then wordMethodValueReadAddr <- compileMethodValueReadWord jit
    wordMethodValueReadAddr

let private getGlobalBindingReadWord jit =
    if wordGlobalBindingReadAddr = 0L then wordGlobalBindingReadAddr <- compileGlobalBindingReadWord jit
    wordGlobalBindingReadAddr

let private getGlobalBindingReadICWord jit =
    if wordGlobalBindingReadICAddr = 0L then wordGlobalBindingReadICAddr <- compileGlobalBindingReadICWord jit
    wordGlobalBindingReadICAddr

let private getGlobalBindingTypeofReadICWord jit =
    if wordGlobalBindingTypeofReadICAddr = 0L then wordGlobalBindingTypeofReadICAddr <- compileGlobalBindingTypeofReadICWord jit
    wordGlobalBindingTypeofReadICAddr

let private getGlobalVarDeclareWord jit =
    if wordGlobalVarDeclareAddr = 0L then wordGlobalVarDeclareAddr <- compileGlobalVarDeclareWord jit
    wordGlobalVarDeclareAddr

let private getSemanticNamedWriteWord jit =
    if wordSemanticNamedWriteAddr = 0L then wordSemanticNamedWriteAddr <- compileNamedWriteWord jit
    wordSemanticNamedWriteAddr

let private getSemanticNamedWriteICWord jit =
    if wordSemanticNamedWriteICAddr = 0L then wordSemanticNamedWriteICAddr <- compileNamedWriteICWord jit
    wordSemanticNamedWriteICAddr

let private getSemanticGlobalNamedWriteWord jit =
    if wordSemanticGlobalNamedWriteAddr = 0L then wordSemanticGlobalNamedWriteAddr <- compileGlobalNamedWriteWord jit
    wordSemanticGlobalNamedWriteAddr

let private getSemanticGlobalNamedWriteICWord jit =
    if wordSemanticGlobalNamedWriteICAddr = 0L then wordSemanticGlobalNamedWriteICAddr <- compileGlobalNamedWriteICWord jit
    wordSemanticGlobalNamedWriteICAddr

let private getRecordCallSiteWord jit =
    if wordRecordCallSiteAddr = 0L then wordRecordCallSiteAddr <- compileRecordCallSiteWord jit
    wordRecordCallSiteAddr

let private getCallFromStackWord jit =
    if wordCallFromStackAddr = 0L then wordCallFromStackAddr <- compileCallFromStackWord jit
    wordCallFromStackAddr

let private getCallNoThisFromStackWord jit =
    if wordCallNoThisFromStackAddr = 0L then wordCallNoThisFromStackAddr <- compileCallNoThisFromStackWord jit
    wordCallNoThisFromStackAddr

let private getConstructNoThisFromStackWord jit =
    if wordConstructNoThisFromStackAddr = 0L then wordConstructNoThisFromStackAddr <- compileConstructNoThisFromStackWord jit
    wordConstructNoThisFromStackAddr

let private getForceMinorGcWord jit =
    if wordForceMinorGcAddr = 0L then wordForceMinorGcAddr <- compileForceMinorGcWord jit
    wordForceMinorGcAddr

let private getRestoreSuspendFrameWord jit =
    if wordRestoreSuspendFrameAddr = 0L then wordRestoreSuspendFrameAddr <- compileRestoreSuspendFrameWord jit
    wordRestoreSuspendFrameAddr

let private getSemanticObjectWord jit =
    if wordSemanticObjectAddr = 0L then wordSemanticObjectAddr <- compileCreateObjectWord jit
    wordSemanticObjectAddr

let private getArrayFromStackWord jit =
    if wordArrayFromStackAddr = 0L then wordArrayFromStackAddr <- compileArrayFromStackWord jit
    wordArrayFromStackAddr

let private getObjectLiteralStaticWord jit =
    if wordObjectLiteralStaticAddr = 0L then wordObjectLiteralStaticAddr <- compileObjectLiteralStaticWord jit
    wordObjectLiteralStaticAddr

let private getFunctionObjectWord jit =
    if wordFunctionObjectAddr = 0L then wordFunctionObjectAddr <- compileFunctionObjectWord jit
    wordFunctionObjectAddr

let private getSemanticFunctionWord jit =
    if wordSemanticFunctionAddr = 0L then wordSemanticFunctionAddr <- compileSemanticWord jit 0 true
    wordSemanticFunctionAddr

let private getSemanticThrowWord jit =
    if wordSemanticThrowAddr = 0L then wordSemanticThrowAddr <- compileThrowWord jit
    wordSemanticThrowAddr

let private emitPushRaxMemoryInline emitter =
    emitter.Buffer.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    emitter.Buffer.Emit(X64.addImm32 Reg.R13 8)
    emitter.StackCacheDepth <- 0

let private emitStackCachePushWord emitter word =
    let oldDepth = emitter.StackCacheDepth
    emitThreadedCallStackCacheAware emitter (word emitter.Jit oldDepth)
    emitter.StackCacheDepth <- min 2 (oldDepth + 1)

let private emitMovTaggedImmToRax (emitter: ThreadedEmitter) bits =
    if bits >= 0L && bits <= int64 UInt32.MaxValue then
        emitter.Buffer.Emit(X64.movImm32 Reg.RAX (uint32 bits))
    else
        emitter.Buffer.Emit(X64.movImm64 Reg.RAX (uint64 bits))

let private emitPushCachedRaxResult emitter emitValue =
    if stackCacheActive emitter then
        match emitter.StackCacheDepth with
        | depth when depth >= 2 ->
            emitter.Buffer.Emit(movMemDisp8Reg Reg.R13 -16y Reg.RDX)
            emitter.Buffer.Emit(X64.addImm32 Reg.R13 8)
            emitter.Buffer.Emit(X64.movRegReg Reg.RDX Reg.RAX)
            emitValue()
            emitter.StackCacheDepth <- 2
        | 1 ->
            emitter.Buffer.Emit(X64.addImm32 Reg.R13 8)
            emitter.Buffer.Emit(X64.movRegReg Reg.RDX Reg.RAX)
            emitValue()
            emitter.StackCacheDepth <- 2
        | _ ->
            emitter.Buffer.Emit(X64.addImm32 Reg.R13 8)
            emitValue()
            emitter.StackCacheDepth <- 1
    else
        emitValue()
        emitPushRaxMemoryInline emitter

let private emitPushExistingRaxCachedFromK0 emitter =
    if stackCacheActive emitter && emitter.StackCacheDepth = 0 then
        emitter.Buffer.Emit(X64.addImm32 Reg.R13 8)
        emitter.StackCacheDepth <- 1
    else
        emitFlushStackCache emitter
        emitPushRaxMemoryInline emitter

let private emitPushBits jit emitter bits =
    if stackCacheActive emitter then
        emitStackCachePushWord emitter getPushI32CachedWord
        emitI32 emitter (int32 bits)
    else
        emitThreadedCall emitter (getPushI32Word jit)
        emitI32 emitter (int32 bits)

let private emitPushUndefinedInline emitter =
    if stackCacheActive emitter then
        emitStackCachePushWord emitter getPushUndefinedCachedWord
    else
        emitThreadedCall emitter (getPushUndefinedWord emitter.Jit)

let private emitUnaryBuiltinInline emitter builtinName =
    if stackCacheActive emitter then
        let oldDepth = emitter.StackCacheDepth
        emitThreadedCallStackCacheAware emitter (getUnaryBuiltinCachedWord emitter.Jit builtinName oldDepth)
        emitter.StackCacheDepth <- max 1 oldDepth
    else
        emitThreadedCall emitter (getUnaryBuiltinWord emitter.Jit builtinName)

let private emitNullaryBuiltinInline emitter builtinName =
    emitFlushStackCache emitter
    emitThreadedCall emitter (getNullaryBuiltinWord emitter.Jit builtinName)

let private emitBinaryBuiltinInline emitter builtinName invertBool swapOperands =
    if stackCacheActive emitter then
        let oldDepth = emitter.StackCacheDepth
        emitThreadedCallStackCacheAware emitter (getBinaryBuiltinCachedWord emitter.Jit builtinName invertBool swapOperands oldDepth)
        emitter.StackCacheDepth <- 1
    else
        let word =
            if swapOperands then
                getBinaryBuiltinWordSwapped emitter.Jit builtinName invertBool
            else
                getBinaryBuiltinWord emitter.Jit builtinName invertBool
        emitThreadedCall emitter word

let private emitTypeofCompareInline emitter expectedCode invertBool =
    if stackCacheActive emitter then
        let oldDepth = emitter.StackCacheDepth
        emitThreadedCallStackCacheAware emitter (getTypeofCompareCachedWord emitter.Jit expectedCode invertBool oldDepth)
        emitter.StackCacheDepth <- max 1 oldDepth
    else
        emitThreadedCall emitter (getTypeofCompareWord emitter.Jit expectedCode invertBool)

let private emitStrictImmediateCompareInline emitter bits invertBool =
    let emitCompareFromRax () =
        emitter.Buffer.Emit(X64.truncate32 Reg.RAX)
        emitter.Buffer.Emit(X64.cmpImm32 Reg.RAX (int32 bits))
        emitter.Buffer.Emit(X64.movImm32 Reg.RAX 0u)
        emitter.Buffer.Emit((if invertBool then setne else sete) Reg.RAX)
        emitter.Buffer.Emit(X64.orImm32 Reg.RAX 4)
    if stackCacheActive emitter && emitter.StackCacheDepth > 0 then
        emitCompareFromRax()
    else
        emitFlushStackCache emitter
        emitter.Buffer.Emit(movRegMemDisp8 Reg.RAX Reg.R13 -8y)
        emitCompareFromRax()
        emitter.Buffer.Emit(movMemDisp8Reg Reg.R13 -8y Reg.RAX)

let private emitAddInline emitter =
    if effectCheckEnabledLazy.Value then
        emitThreadedCallWithValueStackEffect emitter (getAddWord emitter.Jit) -8 (fun () -> ())
    elif stackCacheActive emitter then
        let oldDepth = emitter.StackCacheDepth
        emitThreadedCallStackCacheAware emitter (getAddCachedWord emitter.Jit oldDepth)
        emitter.StackCacheDepth <- 1
    else
        emitThreadedCall emitter (getAddWord emitter.Jit)

let private emitDropInline emitter =
    if stackCacheActive emitter then
        match emitter.StackCacheDepth with
        | depth when depth >= 2 ->
            emitter.Buffer.Emit(X64.subImm32 Reg.R13 8)
            emitter.Buffer.Emit(X64.movRegReg Reg.RAX Reg.RDX)
            emitter.StackCacheDepth <- 1
        | 1 ->
            emitter.Buffer.Emit(X64.subImm32 Reg.R13 8)
            emitter.StackCacheDepth <- 0
        | _ ->
            emitThreadedCall emitter (getDropWord emitter.Jit)
    else
        emitThreadedCall emitter (getDropWord emitter.Jit)

let private emitDropPushUndefinedInline emitter =
    if stackCacheActive emitter then
        match emitter.StackCacheDepth with
        | 0 ->
            emitThreadedCall emitter (getDropPushUndefinedWord emitter.Jit)
        | _ ->
            emitMovTaggedImmToRax emitter Js.Value.Tagged.jsUndefined
    else
        emitThreadedCall emitter (getDropPushUndefinedWord emitter.Jit)

let private emitDupInline emitter =
    if stackCacheActive emitter then
        match emitter.StackCacheDepth with
        | depth when depth >= 2 ->
            emitter.Buffer.Emit(movMemDisp8Reg Reg.R13 -16y Reg.RDX)
            emitter.Buffer.Emit(X64.addImm32 Reg.R13 8)
            emitter.Buffer.Emit(X64.movRegReg Reg.RDX Reg.RAX)
            emitter.StackCacheDepth <- 2
        | 1 ->
            emitter.Buffer.Emit(X64.addImm32 Reg.R13 8)
            emitter.Buffer.Emit(X64.movRegReg Reg.RDX Reg.RAX)
            emitter.StackCacheDepth <- 2
        | _ ->
            emitter.Buffer.Emit(movRegMemDisp8 Reg.RAX Reg.R13 -8y)
            emitter.Buffer.Emit(X64.addImm32 Reg.R13 8)
            emitter.Buffer.Emit(X64.movRegReg Reg.RDX Reg.RAX)
            emitter.StackCacheDepth <- 2
    else
        emitThreadedCall emitter (getDupWord emitter.Jit)

let private emitResultInline emitter =
    if stackCacheActive emitter && emitter.StackCacheDepth > 0 then
        emitter.Buffer.Emit(X64.subImm32 Reg.R13 8)
        emitter.StackCacheDepth <- 0
    else
        emitFlushStackCache emitter
        emitter.Buffer.Emit(X64.subImm32 Reg.R13 8)
        emitter.Buffer.Emit(movRegMemDisp8 Reg.RAX Reg.R13 0y)

let private emitPushRaxInline emitter =
    emitFlushStackCache emitter
    emitPushRaxMemoryInline emitter

let private emitStoreRaxToTempInline emitter name =
    let disp = localRootDisp emitter name
    emitter.Buffer.Emit(movMemDisp32Reg Reg.RBP disp Reg.RAX)

/// Displacement of the caller-pushed `this` of a function frame.
let private thisFrameDisp = 16

/// A function that reads `this` re-reads the caller-pushed slot at every use, so
/// the slot has to be a GC root of this frame: nobody else keeps it current (the
/// caller pushed a copy and owes nothing more: the callee owns the rooting of what
/// it was passed - see AllocCtx.JsArgsAreaRoot in LowCodeGen.fs). Listing it in the frame's root table makes every
/// root frame of this function carry it and write the updated value back.
let private markThisRooted (emitter: ThreadedEmitter) =
    if emitter.FunctionIndex.IsSome then markLocalRootDisp emitter thisFrameDisp

let private emitLoadCurrentThisInline emitter =
    emitFlushStackCache emitter
    if emitter.FunctionIndex.IsSome then
        markThisRooted emitter
        emitter.Buffer.Emit(movRegMemDisp8 Reg.RAX Reg.RBP 16y)
    else
        emitter.Buffer.Emit(mov32RegMemDisp32 Reg.RAX Reg.R14 globalThisDisp)
        emitBuiltinCall1Rax emitter (getBuiltinAddr "normalize_heap_value")

let private emitReserveStackFrame emitter =
    emitter.Buffer.Emit(X64.subImm32 Reg.RSP 0)
    emitter.StackSizePatches.Add(emitter.Buffer.Position - 4)

let private emitInitializeRootMetadata emitter =
    emitter.Buffer.Emit(movMemDisp8Reg Reg.RBP (int8 valueStackBaseDisp) Reg.RSP)
    emitRspCheckSave emitter.Buffer

    emitter.Buffer.Emit(X64.movImm64 Reg.RAX 0UL)
    emitter.LocalRootTablePatches.Add(emitter.Buffer.Position - 8)
    emitter.Buffer.Emit(movMemDisp8Reg Reg.RBP (int8 localRootTableDisp) Reg.RAX)

    emitter.Buffer.Emit(X64.movImm64 Reg.RAX 0UL)
    emitter.LocalRootCountPatches.Add(emitter.Buffer.Position - 8)
    emitter.Buffer.Emit(movMemDisp8Reg Reg.RBP (int8 localRootCountDisp) Reg.RAX)

    emitter.Buffer.Emit(X64.xorRegReg Reg.RCX Reg.RCX)
    emitter.Buffer.Emit(movMemDisp32Reg Reg.RBP ownRootFrameDisp Reg.RCX)

    // Every rooted frame slot is copied into each GC root frame of this function
    // (and into a suspended activation's saved frame) whether or not the path that
    // reached the call-out wrote it: compiler temps such as the finally completion
    // record are written on some paths only. Give them all a defined value before
    // the first call-out, so the collector never scans a stale stack word.
    // RAX = number of rooted slots in the frame itself, patched together with the
    // table. The table is sorted, so those come first; the caller-pushed slots after
    // them (positive displacements: `this`) hold live values already.
    emitter.Buffer.Emit(X64.movImm64 Reg.RAX 0UL)
    emitter.LocalRootInitCountPatches.Add(emitter.Buffer.Position - 8)
    emitter.Buffer.Emit(movRegMemDisp8 Reg.R11 Reg.RBP (int8 localRootTableDisp))
    emitter.Buffer.Emit(X64.movImm64 Reg.RDX (uint64 Js.Value.Tagged.jsUndefined))
    let initLoopPos = emitter.Buffer.Position
    emitter.Buffer.Emit(X64.testRegReg Reg.RAX Reg.RAX)
    emitter.Buffer.Emit(X64.jeRel32 0)
    let initDonePatch = emitter.Buffer.Position - 4
    emitter.Buffer.Emit(X64.subImm32 Reg.RAX 1)
    emitter.Buffer.Emit(movsxdRegMemSibDisp8 Reg.RCX Reg.R11 Reg.RAX 4 0y)
    emitter.Buffer.Emit(movMemSibDisp8Reg Reg.RBP Reg.RCX 1 0y Reg.RDX)
    let initBackPatch = emitter.Buffer.Position
    emitter.Buffer.Emit(X64.jmpRel32 0)
    patchRel32 emitter.Buffer (initBackPatch + 1) initLoopPos
    patchRel32 emitter.Buffer initDonePatch emitter.Buffer.Position

let private emitReleaseStackFrame emitter =
    emitter.Buffer.Emit(X64.addImm32 Reg.RSP 0)
    emitter.StackSizePatches.Add(emitter.Buffer.Position - 4)

let private patchStackFrameSize emitter =
    // The static value-stack estimator models JS-visible stack effects. Reserve
    // extra proportional headroom for transient receiver/key/argument shuffles in
    // threaded helper words so large generated functions do not overlap locals.
    let valueStackBytes = max 1 emitter.ValueStackSlots * 32
    let frameBytes = max 8192 (align8 (emitter.NextLocalDisp + valueStackBytes + 256))
    let frameBytes = (frameBytes + 15) &&& ~~~15
    emitter.StackBytes <- frameBytes
    let localRootDisps =
        emitter.LocalRootDisps
        |> Seq.distinct
        |> Seq.sort
        |> Seq.toList
    let localRootCount = localRootDisps.Length
    let localRootTable =
        if localRootCount = 0 then nativeint 0
        else rootDispTableFor localRootDisps
    if emitter.Suspend.IsSome then
        // Invariant I3: the saved frame of an activation is the GC root set, so a
        // frame slot outside it would silently not survive a suspension.
        for kv in emitter.Locals do
            if kv.Key <> callerBaselineFtTemp && not (emitter.LocalRootDisps.Contains kv.Value) then
                failwithf "B4 suspend invariant I3: frame slot %s of %s is not rooted" kv.Key emitter.FunctionName
        // Invariant I6: nothing reads the caller-pushed argument area after site 0.
        if not (Set.isEmpty emitter.RestFrameReadNames) then
            failwithf "B4 suspend invariant I6: rest frame reads in suspendable function %s" emitter.FunctionName
        // The saved frame must stay a small array (b4_restore_frame reads that layout).
        if localRootCount + emitter.ValueStackSlots * 4 + 64 >= 0xFFFF then
            failwithf "B4 suspend: frame of %s is too large to save (%d rooted slots)" emitter.FunctionName localRootCount
    if System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_TRACE_FRAME") = "1" then
        eprintfn
            "[b4-frame] fn=%s localsBytes=%d localRoots=%d valueSlots=%d frameBytes=%d patches=%d"
            emitter.FunctionName
            emitter.NextLocalDisp
            localRootCount
            emitter.ValueStackSlots
            frameBytes
            emitter.StackSizePatches.Count
    for patch in emitter.StackSizePatches do
        emitter.Buffer.PatchInt32(patch, frameBytes)
    for patch in emitter.LocalRootTablePatches do
        emitter.Buffer.PatchInt64(patch, int64 localRootTable)
    for patch in emitter.LocalRootCountPatches do
        emitter.Buffer.PatchInt64(patch, int64 localRootCount)
    let ownRootCount = localRootDisps |> List.filter (fun disp -> disp < 0) |> List.length
    for patch in emitter.LocalRootInitCountPatches do
        emitter.Buffer.PatchInt64(patch, int64 ownRootCount)

let private emitReturnRaxWithEpilogue emitter =
    emitRestoreCurrentBaselineFtIdxInline emitter
    emitter.Buffer.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitReleaseStackFrame emitter
    emitter.Buffer.Emit(X64.pop Reg.R15)
    emitter.Buffer.Emit(X64.pop Reg.R14)
    emitter.Buffer.Emit(X64.pop Reg.R13)
    emitter.Buffer.Emit(X64.pop Reg.R12)
    emitter.Buffer.Emit(X64.pop Reg.RBP)
    emitter.Buffer.Emit(X64.ret())

let private bindingRef emitter name =
    match emitter.Layout.Bindings.TryGetValue name with
    | true, binding -> binding
    | false, _ ->
        match emitter.Layout.EnvSlots.TryGetValue name with
        | true, slot -> LocalEnv slot
        | false, _ -> if emitter.Layout.Locals.Contains name then StackLocal else Global

let private emitLoadEnvToRDX emitter depth =
    emitter.Buffer.Emit(mov32RegMemDisp32 Reg.RAX Reg.RBP envFrameDisp)
    emitBuiltinCall1Rax emitter (getBuiltinAddr "normalize_heap_value")
    emitter.Buffer.Emit(movMemDisp32Reg32 Reg.RBP envFrameDisp Reg.RAX)
    emitter.Buffer.Emit(X64.movRegReg Reg.RDX Reg.RAX)
    for _ = 1 to depth do
        emitter.Buffer.Emit(X64.addRegReg Reg.RDX Reg.R14)
        emitter.Buffer.Emit(mov32RegMemDisp32 Reg.RAX Reg.RDX 4)
        emitBuiltinCall1Rax emitter (getBuiltinAddr "normalize_heap_value")
        emitter.Buffer.Emit(X64.movRegReg Reg.RDX Reg.RAX)

let private emitLoadBindingToRax emitter name =
    emitFlushStackCache emitter
    match bindingRef emitter name with
    | StackLocal ->
        let disp = localRootDisp emitter name
        emitter.Buffer.Emit(movRegMemDisp32 Reg.RAX Reg.RBP disp)
    | LocalEnv slot ->
        emitter.Buffer.Emit(mov32RegMemDisp32 Reg.RDX Reg.RBP envFrameDisp)
        emitter.Buffer.Emit(X64.addRegReg Reg.RDX Reg.R14)
        emitter.Buffer.Emit(movRegMemDisp32 Reg.RAX Reg.RDX (8 + slot * 4))
        emitBuiltinCall1Rax emitter (getBuiltinAddr "normalize_heap_value")
    | ParentEnv(depth, slot) ->
        emitLoadEnvToRDX emitter depth
        emitter.Buffer.Emit(X64.addRegReg Reg.RDX Reg.R14)
        emitter.Buffer.Emit(movRegMemDisp32 Reg.RAX Reg.RDX (8 + slot * 4))
        emitBuiltinCall1Rax emitter (getBuiltinAddr "normalize_heap_value")
    | Global ->
        emitter.Buffer.Emit(mov32RegMemDisp32 Reg.RAX Reg.R14 globalThisDisp)

/// Canonical frame slot order for a function's locals: JsIR declaration order
/// (self binding, parameters, rest, then bindings as declared). Both tiers agree
/// because the IR — not an alphabetical sort of names — defines the order.
let private declarationOrderedLocalNames (layout: FunctionLayout) (selfBinding: string option) (parameters: string list) (restParameter: string option) (body: Stmt list) =
    let seen = newNameHashSet()
    let ordered = ResizeArray<string>()
    let add name =
        if layout.Locals.Contains name && seen.Add name then ordered.Add name
    selfBinding |> Option.iter add
    for name in parameters do add name
    restParameter |> Option.iter add
    let declOrder = ResizeArray<string>()
    let declSeen = newNameHashSet()
    for stmt in body do collectDeclOrderInto declOrder declSeen stmt
    for name in declOrder do add name
    // Set-preserving safety net: any layout local the IR walk did not surface
    // still gets a slot rather than silently vanishing from the frame.
    for name in layout.Locals do add name
    List.ofSeq ordered

/// Canonical frame slot order for a function's captures: first-reference order in
/// the function's own JsIR body, which is the same order the layout resolves
/// parent-env bindings in.
let private referenceOrderedCaptureNames (layout: FunctionLayout) (body: Stmt list) =
    let seen = newNameHashSet()
    let ordered = ResizeArray<string>()
    let add name =
        match layout.Bindings.TryGetValue name with
        | true, ParentEnv _ -> if seen.Add name then ordered.Add name
        | _ -> ()
    for stmt in body do
        for name in stmtRefs stmt do add name
    for KeyValue(name, _) in layout.Bindings do add name
    List.ofSeq ordered

let private emitLoadFrameOriginToRdx (emitter: ThreadedEmitter) origin =
    let rec load origin =
        match origin with
        | Js.IR.FrameState.FrameConst bits ->
            emitter.Buffer.Emit(X64.movImm64 Reg.RDX (uint64 bits))
        | Js.IR.FrameState.FrameCompletionKind kind ->
            emitter.Buffer.Emit(X64.movImm64 Reg.RDX (uint64 (Js.Value.Tagged.mkSmi (Js.IR.FrameState.completionKindCode kind))))
        | Js.IR.FrameState.FrameCompletionValue valueOrigin ->
            load valueOrigin
        | Js.IR.FrameState.FrameThis ->
            emitLoadCurrentThisInline emitter
            emitter.Buffer.Emit(X64.movRegReg Reg.RDX Reg.RAX)
        | Js.IR.FrameState.FrameGlobalThis ->
            emitter.Buffer.Emit(mov32RegMemDisp32 Reg.RAX Reg.R14 globalThisDisp)
            emitBuiltinCall1Rax emitter (getBuiltinAddr "normalize_heap_value")
            emitter.Buffer.Emit(X64.movRegReg Reg.RDX Reg.RAX)
        | Js.IR.FrameState.FrameArg idx ->
            match emitter.Parameters |> List.tryItem idx with
            | Some name ->
                emitLoadBindingToRax emitter name
                emitter.Buffer.Emit(X64.movRegReg Reg.RDX Reg.RAX)
            | None ->
                emitter.Buffer.Emit(X64.movImm64 Reg.RDX (uint64 Js.Value.Tagged.jsUndefined))
        | Js.IR.FrameState.FrameLocal name ->
            match bindingRef emitter name with
            | Global ->
                emitThreadedCall emitter (getGlobalBindingReadWord emitter.Jit)
                emitI32 emitter (getNameSymbol name)
                emitter.Buffer.Emit(X64.subImm32 Reg.R13 8)
                emitter.Buffer.Emit(movRegMemDisp8 Reg.RDX Reg.R13 0y)
            | _ ->
                emitLoadBindingToRax emitter name
                emitter.Buffer.Emit(X64.movRegReg Reg.RDX Reg.RAX)
        | Js.IR.FrameState.FrameCapture idx ->
            match emitter.SnapshotCaptures |> List.tryItem idx with
            | Some name ->
                emitLoadBindingToRax emitter name
                emitter.Buffer.Emit(X64.movRegReg Reg.RDX Reg.RAX)
            | None ->
                emitter.Buffer.Emit(X64.movImm64 Reg.RDX (uint64 Js.Value.Tagged.jsUndefined))
        | Js.IR.FrameState.FrameEval idx ->
            emitFlushStackCache emitter
            if idx >= 0 && idx < emitter.ValueStackSlots then
                emitter.Buffer.Emit(movRegMemDisp32 Reg.RDX Reg.RSP (idx * 8))
            else
                emitter.Buffer.Emit(X64.movImm64 Reg.RDX (uint64 Js.Value.Tagged.jsUndefined))
        | Js.IR.FrameState.FrameEnv ->
            emitter.Buffer.Emit(movRegMemDisp32 Reg.RDX Reg.RBP envFrameDisp)
        | Js.IR.FrameState.FrameEnvSlot slot ->
            emitLoadEnvToRDX emitter 0
            emitter.Buffer.Emit(X64.addRegReg Reg.RDX Reg.R14)
            emitter.Buffer.Emit(movRegMemDisp32 Reg.RDX Reg.RDX (8 + slot * 4))
            emitter.Buffer.Emit(X64.movRegReg Reg.RAX Reg.RDX)
            emitBuiltinCall1Rax emitter (getBuiltinAddr "normalize_heap_value")
            emitter.Buffer.Emit(X64.movRegReg Reg.RDX Reg.RAX)
        | Js.IR.FrameState.FrameProperty(baseOrigin, name) ->
            load baseOrigin
            emitter.Buffer.Emit(X64.movRegReg Reg.RDI Reg.RDX)
            emitter.Buffer.Emit(X64.movImm64 Reg.RSI (uint64 (propertyKeyBits (Named name))))
            emitBuiltinCall2RdiRsi emitter (getBuiltinAddr "obj_get_by_val")
            emitter.Buffer.Emit(X64.movRegReg Reg.RDX Reg.RAX)
        | Js.IR.FrameState.FrameBox(_, storageOrigin) ->
            let emitEnvSlotBoxAlias depth slot =
                emitLoadEnvToRDX emitter depth
                emitter.Buffer.Emit(X64.addImm32 Reg.RDX (8 + slot * 4))
                emitter.Buffer.Emit(X64.movRegReg Reg.RAX Reg.R12)
                emitter.Buffer.Emit(subRegReg Reg.RAX Reg.R14)
                emitter.Buffer.Emit(X64.movImm64 Reg.RCX (uint64 Js.IR.LowerToLowIR.BoxLayout.AliasHeader))
                emitter.Buffer.Emit(movMemDisp32Reg32 Reg.R12 (int Js.IR.LowerToLowIR.BoxLayout.HeaderOffset) Reg.RCX)
                emitter.Buffer.Emit(movMemDisp32Reg32 Reg.R12 (int Js.IR.LowerToLowIR.BoxLayout.AliasTargetOffset) Reg.RDX)
                emitter.Buffer.Emit(X64.addImm32 Reg.R12 (int Js.IR.LowerToLowIR.BoxLayout.AliasSize))
                emitter.Buffer.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
                emitter.Buffer.Emit(X64.movRegReg Reg.RDX Reg.RAX)
            match storageOrigin with
            | Js.IR.FrameState.FrameLocal name ->
                match bindingRef emitter name with
                | LocalEnv slot -> emitEnvSlotBoxAlias 0 slot
                | ParentEnv(depth, slot) -> emitEnvSlotBoxAlias depth slot
                | StackLocal
                | Global -> emitter.Buffer.Emit(X64.movImm64 Reg.RDX (uint64 Js.Value.Tagged.jsUndefined))
            | Js.IR.FrameState.FrameEnvSlot slot ->
                emitEnvSlotBoxAlias 0 slot
            | _ ->
                emitter.Buffer.Emit(X64.movImm64 Reg.RDX (uint64 Js.Value.Tagged.jsUndefined))
        | Js.IR.FrameState.FrameAsyncPromise ->
            emitter.Buffer.Emit(movRegMemDisp32 Reg.RDX Reg.RBP (localDisp emitter "$b4$async_promise"))
        | Js.IR.FrameState.FrameAsyncResolve ->
            emitter.Buffer.Emit(movRegMemDisp32 Reg.RDX Reg.RBP (localDisp emitter "$b4$async_resolve"))
        | Js.IR.FrameState.FrameAsyncReject ->
            emitter.Buffer.Emit(movRegMemDisp32 Reg.RDX Reg.RBP (localDisp emitter "$b4$async_reject"))
        | _ ->
            emitter.Buffer.Emit(X64.movImm64 Reg.RDX (uint64 Js.Value.Tagged.jsUndefined))
    load origin

let private emitStoreRaxToBinding emitter name =
    match bindingRef emitter name with
    | StackLocal ->
        let disp = localRootDisp emitter name
        emitter.Buffer.Emit(movMemDisp32Reg Reg.RBP disp Reg.RAX)
    | LocalEnv slot ->
        emitter.Buffer.Emit(X64.movRegReg Reg.R15 Reg.RAX)
        emitLoadEnvToRDX emitter 0
        emitter.Buffer.Emit(X64.addRegReg Reg.RDX Reg.R14)
        emitter.Buffer.Emit(movMemDisp32Reg32 Reg.RDX (8 + slot * 4) Reg.R15)
    | ParentEnv(depth, slot) ->
        emitter.Buffer.Emit(X64.movRegReg Reg.R15 Reg.RAX)
        emitLoadEnvToRDX emitter depth
        emitter.Buffer.Emit(X64.addRegReg Reg.RDX Reg.R14)
        emitter.Buffer.Emit(movMemDisp32Reg32 Reg.RDX (8 + slot * 4) Reg.R15)
    | Global -> ()

let private emitInitializeStackLocalsInline emitter =
    for name in emitter.SnapshotLocals do
        match bindingRef emitter name with
        | StackLocal ->
            emitThreadedCall emitter (getInitLocalUndefinedWord emitter.Jit)
            emitI32 emitter (localRootDisp emitter name)
        | _ -> ()

let private emitLoadEnvSlotInline emitter depth slot =
    emitThreadedCall emitter (getLoadEnvSlotWord emitter.Jit)
    emitI32 emitter depth
    emitI32 emitter slot

let private emitGlobalBindingReadInline jit emitter name =
    // Global reads are a single-value push. The optional effect check catches
    // rare JIT-word paths that fail to materialize that push before a later
    // call observes an under-depth stack.
    if globalICEnabled() then
        let icSlotAddr = getOrAllocGlobalICSlot name
        emitThreadedCallWithValueStackEffect emitter (getGlobalBindingReadICWord jit) 8 (fun () ->
            emitI32 emitter (getNameSymbol name)
            emitI64 emitter icSlotAddr)
    else
        emitThreadedCallWithValueStackEffect emitter (getGlobalBindingReadWord jit) 8 (fun () ->
            emitI32 emitter (getNameSymbol name))

let private emitLoadNameInline jit emitter name =
    match bindingRef emitter name with
    | StackLocal when stackCacheActive emitter ->
        emitStackCachePushWord emitter getLoadLocalCachedWord
        emitI32 emitter (localRootDisp emitter name)
    | StackLocal ->
        emitThreadedCall emitter (getLoadLocalWord emitter.Jit)
        emitI32 emitter (localRootDisp emitter name)
    | LocalEnv slot ->
        emitLoadEnvSlotInline emitter 0 slot
    | ParentEnv(depth, slot) ->
        emitLoadEnvSlotInline emitter depth slot
    | Global ->
        // Global binding ICs are enabled by default and can be disabled with
        // JS_BASELINE_V4_GLOBAL_IC=0 for isolation.
        emitGlobalBindingReadInline jit emitter name

let private emitPushGlobalThisInline emitter =
    if stackCacheActive emitter then
        emitStackCachePushWord emitter getPushGlobalThisCachedWord
    else
        emitThreadedCall emitter (getPushGlobalThisWord emitter.Jit)

let private emitPushThisInline emitter =
    markThisRooted emitter
    if stackCacheActive emitter && emitter.FunctionIndex.IsSome then
        emitStackCachePushWord emitter getPushThisCachedWord
    elif emitter.FunctionIndex.IsSome then
        emitThreadedCall emitter (getPushThisWord emitter.Jit)
    else
        emitLoadCurrentThisInline emitter
        emitPushExistingRaxCachedFromK0 emitter

let private emitCreateArrayFromStackInline emitter count =
    emitThreadedCall emitter (getArrayFromStackWord emitter.Jit)
    emitI32 emitter count

let private emitCallFromStackInline emitter count kind target =
    let wantCallSite = baselineV4CallSiteMetadataEnabled () || callCounterTracingEnabled ()
    let rawCallSite =
        if wantCallSite then
            Some (allocateCallSite emitter kind target count)
        else
            None
    let callSite = rawCallSite |> Option.map (fun site -> site + 1) |> Option.defaultValue 0
    let dynamicCallCounterSlot =
        rawCallSite |> Option.bind (fun site -> allocateDynamicCallCounterForSite emitter site kind target count)
    if callSite <> 0 && baselineV4CallSiteDiagEnabled () then
        emitThreadedCall emitter (getRecordCallSiteWord emitter.Jit)
        emitI32 emitter callSite
    emitCallCounterInline emitter kind count dynamicCallCounterSlot
    emitThreadedCallWithValueStackEffect
        emitter
        (getCallFromStackWord emitter.Jit)
        (-((count + 1) * 8))
        (fun () -> emitI32 emitter (count ||| ((callKindOpcode kind) <<< 16)))

let private emitCallNoThisFromStackInline emitter count kind target =
    let wantCallSite = baselineV4CallSiteMetadataEnabled () || callCounterTracingEnabled ()
    let rawCallSite =
        if wantCallSite then
            Some (allocateCallSite emitter kind target count)
        else
            None
    let callSite = rawCallSite |> Option.map (fun site -> site + 1) |> Option.defaultValue 0
    let dynamicCallCounterSlot =
        rawCallSite |> Option.bind (fun site -> allocateDynamicCallCounterForSite emitter site kind target count)
    if callSite <> 0 && baselineV4CallSiteDiagEnabled () then
        emitThreadedCall emitter (getRecordCallSiteWord emitter.Jit)
        emitI32 emitter callSite
    let word =
        match kind with
        | Construct -> getConstructNoThisFromStackWord emitter.Jit
        | _ -> getCallNoThisFromStackWord emitter.Jit
    emitCallCounterInline emitter kind count dynamicCallCounterSlot
    emitThreadedCallWithValueStackEffect
        emitter
        word
        (-(count * 8))
        (fun () -> emitI32 emitter (count ||| ((callKindOpcode kind) <<< 16)))

let private emitObjectLiteralStaticInline emitter descriptorAddr =
    emitThreadedCall emitter (getObjectLiteralStaticWord emitter.Jit)
    emitI64 emitter descriptorAddr

let private emitMethodNamedReadInline emitter nameSymbol =
    emitThreadedCall emitter (getMethodNamedReadWord emitter.Jit)
    emitI32 emitter nameSymbol

let private emitMethodNamedReadICInline emitter nameSymbol (icSlotAddr: int64) =
    emitThreadedCall emitter (getMethodNamedReadICWord emitter.Jit)
    emitI32 emitter nameSymbol
    emitI64 emitter icSlotAddr

let private emitMethodValueReadInline emitter =
    emitThreadedCall emitter (getMethodValueReadWord emitter.Jit)

let private emitComputedWriteInline jit emitter key =
    if baselineV4MonoICEnabled () then
        let icSlotAddr = allocDynamicWriteICSlot()
        emitThreadedCall emitter (getSemanticWriteICWord jit)
        emitI32 emitter (propertyKeyOperand key)
        emitI64 emitter icSlotAddr
    else
        emitThreadedCall emitter (getSemanticWriteWord jit)
        emitI32 emitter (propertyKeyOperand key)

let private emitComputedReadInline jit emitter key =
    let icSlotAddr =
        if baselineV4MonoICEnabled () then allocDynamicReadICSlot()
        else 0L
    emitThreadedCall emitter (getSemanticReadWord jit)
    emitI32 emitter (propertyKeyOperand key)
    emitI64 emitter icSlotAddr

let private emitPushFunctionObjectInline emitter funcIdx nameBits =
    let funcIdxSmiBits = int64 ((funcIdx <<< 3) ||| 1)
    // Function layout is shared with the runtime:
    // [header][funcIdx][companion object][name][B4 env]
    emitThreadedCall emitter (getFunctionObjectWord emitter.Jit)
    emitI32 emitter (int32 funcIdxSmiBits)
    emitI32 emitter (int32 nameBits)

let private asyncCapabilityTemp = "$b4$async_capability"
let private asyncPromiseTemp = "$b4$async_promise"
let private asyncResolveTemp = "$b4$async_resolve"
let private asyncRejectTemp = "$b4$async_reject"
let private asyncReturnValueTemp = "$b4$async_return_value"

let private emitStoreLocalInline emitter name =
    match bindingRef emitter name with
    | StackLocal when stackCacheActive emitter && emitter.StackCacheDepth > 0 ->
        emitter.Buffer.Emit(movMemDisp32Reg Reg.RBP (localRootDisp emitter name) Reg.RAX)
    | StackLocal ->
        emitThreadedCall emitter (getStoreLocalWord emitter.Jit)
        emitI32 emitter (localRootDisp emitter name)
    | _ ->
        emitFlushStackCache emitter
        emitter.Buffer.Emit(movRegMemDisp8 Reg.RAX Reg.R13 -8y)
        emitStoreRaxToBinding emitter name

let private emitStoreTopToTempInline emitter name =
    if stackCacheActive emitter && emitter.StackCacheDepth > 0 then
        ()
    else
        emitFlushStackCache emitter
        emitter.Buffer.Emit(movRegMemDisp8 Reg.RAX Reg.R13 -8y)
    let disp = localRootDisp emitter name
    emitter.Buffer.Emit(movMemDisp32Reg Reg.RBP disp Reg.RAX)
    emitDropInline emitter

let private emitPushTempInline emitter name =
    let disp = localRootDisp emitter name
    if stackCacheActive emitter then
        emitPushCachedRaxResult emitter (fun () ->
            emitter.Buffer.Emit(movRegMemDisp32 Reg.RAX Reg.RBP disp))
    else
        emitter.Buffer.Emit(movRegMemDisp32 Reg.RAX Reg.RBP disp)
        emitPushRaxMemoryInline emitter

let private emitStoreRawToTempInline emitter name reg =
    let disp = localDisp emitter name
    emitter.Buffer.Emit(movMemDisp32Reg Reg.RBP disp reg)

let private emitStoreTaggedRegToTempInline emitter name reg =
    let disp = localRootDisp emitter name
    emitter.Buffer.Emit(movMemDisp32Reg Reg.RBP disp reg)

let private emitLoadTempToRegInline emitter name reg =
    let disp = localDisp emitter name
    emitter.Buffer.Emit(movRegMemDisp32 reg Reg.RBP disp)

let private emitArrayLenSmiToTempInline emitter iterTemp lenTemp =
    emitFlushStackCache emitter
    emitLoadTempToRegInline emitter iterTemp Reg.RAX
    emitter.Buffer.Emit(X64.addRegReg Reg.RAX Reg.R14)
    emitter.Buffer.Emit(mov32RegMemDisp32 Reg.RCX Reg.RAX 0)
    emitter.Buffer.Emit(X64.shrImm Reg.RCX 16)
    emitter.Buffer.Emit(X64.shlImm Reg.RCX 3)
    emitter.Buffer.Emit(X64.orImm32 Reg.RCX 1)
    emitStoreRawToTempInline emitter lenTemp Reg.RCX

let private emitArrayGetToStackInline emitter iterTemp idxTemp =
    emitFlushStackCache emitter
    emitLoadTempToRegInline emitter iterTemp Reg.RDX
    emitter.Buffer.Emit(X64.addRegReg Reg.RDX Reg.R14)
    emitLoadTempToRegInline emitter idxTemp Reg.RAX
    emitter.Buffer.Emit(X64.sarImm Reg.RAX 3)
    emitter.Buffer.Emit(movReg32MemSibDisp8 Reg.RAX Reg.RDX Reg.RAX 4 8y)
    emitPushExistingRaxCachedFromK0 emitter

/// Header of a baseline env object: `[header][parent env][slot 0]...`.
/// Heap tag 2 with magic 0x43 (ordinary objects are tag 2 / magic 0x42 and keep a
/// shape id at +4): the collector recognises the combination and traces the parent
/// link at +4 together with the value slots. With the object magic the parent link
/// was never traced or updated - it only kept resolving through from-space
/// forwarding markers until that memory was reused.
let private b4EnvHeaderBits (objectSlots: int) =
    2L ||| (0x43L <<< 8) ||| (int64 objectSlots <<< 16)

let private emitAllocateEnvInline emitter =
    let slotCount = emitter.Layout.EnvSlots.Count
    if slotCount > 0 then
        let objectSlots = 1 + slotCount
        let objectSize = align8 (8 + slotCount * 4)
        emitter.Buffer.Emit(X64.movRegReg Reg.RAX Reg.R12)
        emitter.Buffer.Emit(subRegReg Reg.RAX Reg.R14)
        emitter.Buffer.Emit(X64.movImm64 Reg.RCX (uint64 (b4EnvHeaderBits objectSlots)))
        emitter.Buffer.Emit(movMemDisp32Reg32 Reg.R12 0 Reg.RCX)
        emitter.Buffer.Emit(movRegMemDisp32 Reg.RCX Reg.RBP envFrameDisp)
        emitter.Buffer.Emit(movMemDisp32Reg32 Reg.R12 4 Reg.RCX)
        for i = 0 to slotCount - 1 do
            emitter.Buffer.Emit(X64.movImm64 Reg.RCX (uint64 Js.Value.Tagged.jsUndefined))
            emitter.Buffer.Emit(movMemDisp32Reg32 Reg.R12 (8 + i * 4) Reg.RCX)
        emitter.Buffer.Emit(X64.addImm32 Reg.R12 objectSize)
        emitter.Buffer.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
        emitter.Buffer.Emit(movMemDisp32Reg Reg.RBP envFrameDisp Reg.RAX)

let private emitCloneEnvInline emitter =
    let slotCount = emitter.Layout.EnvSlots.Count
    if slotCount > 0 then
        let objectSlots = 1 + slotCount
        let objectSize = align8 (8 + slotCount * 4)
        emitter.Buffer.Emit(mov32RegMemDisp32 Reg.RAX Reg.RBP envFrameDisp)
        emitBuiltinCall1Rax emitter (getBuiltinAddr "normalize_heap_value")
        emitter.Buffer.Emit(movMemDisp32Reg32 Reg.RBP envFrameDisp Reg.RAX)
        emitter.Buffer.Emit(X64.movRegReg Reg.R11 Reg.RAX)
        emitter.Buffer.Emit(X64.addRegReg Reg.R11 Reg.R14)
        emitter.Buffer.Emit(X64.movRegReg Reg.RAX Reg.R12)
        emitter.Buffer.Emit(subRegReg Reg.RAX Reg.R14)
        emitter.Buffer.Emit(X64.movImm64 Reg.RCX (uint64 (b4EnvHeaderBits objectSlots)))
        emitter.Buffer.Emit(movMemDisp32Reg32 Reg.R12 0 Reg.RCX)
        emitter.Buffer.Emit(mov32RegMemDisp32 Reg.RCX Reg.R11 4)
        emitter.Buffer.Emit(movMemDisp32Reg32 Reg.R12 4 Reg.RCX)
        for i = 0 to slotCount - 1 do
            emitter.Buffer.Emit(mov32RegMemDisp32 Reg.RCX Reg.R11 (8 + i * 4))
            emitter.Buffer.Emit(movMemDisp32Reg32 Reg.R12 (8 + i * 4) Reg.RCX)
        emitter.Buffer.Emit(X64.addImm32 Reg.R12 objectSize)
        emitter.Buffer.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
        emitter.Buffer.Emit(movMemDisp32Reg Reg.RBP envFrameDisp Reg.RAX)

let private emitInitializeRestParameterInline emitter fixedArgCount restName =
    emitter.Buffer.Emit(movRegMemDisp8 Reg.R8 Reg.RBP 24y)
    emitter.Buffer.Emit(X64.subImm32 Reg.R8 (fixedArgCount + 1))
    emitter.Buffer.Emit(X64.xorRegReg Reg.R9 Reg.R9)
    emitter.Buffer.Emit(X64.cmpRegReg Reg.R8 Reg.R9)
    emitter.Buffer.Emit(X64.cmovl Reg.R8 Reg.R9)

    emitter.Buffer.Emit(X64.movRegReg Reg.RDX Reg.R12)
    emitter.Buffer.Emit(X64.movRegReg Reg.RAX Reg.R8)
    emitter.Buffer.Emit(X64.shlImm Reg.RAX 16)
    emitter.Buffer.Emit(X64.movImm64 Reg.R9 0x4204UL)
    emitter.Buffer.Emit(orRegReg Reg.RAX Reg.R9)
    emitter.Buffer.Emit(movMemDisp32Reg32 Reg.RDX 0 Reg.RAX)
    emitter.Buffer.Emit(X64.movRegReg Reg.RAX Reg.R8)
    emitter.Buffer.Emit(X64.shlImm Reg.RAX 3)
    emitter.Buffer.Emit(X64.movImm64 Reg.R9 1UL)
    emitter.Buffer.Emit(orRegReg Reg.RAX Reg.R9)
    emitter.Buffer.Emit(movMemDisp32Reg32 Reg.RDX 4 Reg.RAX)

    emitter.Buffer.Emit(X64.xorRegReg Reg.RCX Reg.RCX)
    let loopPos = emitter.Buffer.Position
    emitter.Buffer.Emit(X64.cmpRegReg Reg.R8 Reg.RCX)
    emitter.Buffer.Emit(X64.jleRel32 0)
    let donePatch = emitter.Buffer.Position - 4
    emitter.Buffer.Emit(X64.movRegReg Reg.R9 Reg.RCX)
    emitter.Buffer.Emit(X64.addImm32 Reg.R9 fixedArgCount)
    emitter.Buffer.Emit(X64.shlImm Reg.R9 3)
    emitter.Buffer.Emit(X64.addRegReg Reg.R9 Reg.RBP)
    emitter.Buffer.Emit(X64.addImm32 Reg.R9 40)
    emitter.Buffer.Emit(movRegMem Reg.RSI Reg.R9)
    emitter.Buffer.Emit(movMemSibDisp8Reg32 Reg.RDX Reg.RCX 4 8y Reg.RSI)
    emitter.Buffer.Emit(X64.addImm32 Reg.RCX 1)
    let backPatch = emitter.Buffer.Position
    emitter.Buffer.Emit(X64.jmpRel32 0)
    patchRel32FromAfterOperand emitter (backPatch + 1) loopPos
    patchRel32 emitter.Buffer donePatch emitter.Buffer.Position

    emitter.Buffer.Emit(X64.movRegReg Reg.RAX Reg.RDX)
    emitter.Buffer.Emit(subRegReg Reg.RAX Reg.R14)
    emitter.Buffer.Emit(X64.movRegReg Reg.R10 Reg.RAX)
    emitter.Buffer.Emit(X64.movRegReg Reg.R9 Reg.R8)
    emitter.Buffer.Emit(X64.shlImm Reg.R9 2)
    emitter.Buffer.Emit(X64.addImm32 Reg.R9 15)
    emitter.Buffer.Emit(andImm32 Reg.R9 -8)
    emitter.Buffer.Emit(X64.addRegReg Reg.R12 Reg.R9)
    emitter.Buffer.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitter.Buffer.Emit(X64.movRegReg Reg.RAX Reg.R10)
    match emitter.FunctionIndex with
    | Some ftIdx when baselineV4TraceRestEnabled ftIdx ->
        let callbackPtr = getRestTraceCallbackPtr ()
        emitter.Buffer.Emit(X64.push Reg.RAX)
        emitter.Buffer.Emit(X64.push Reg.R8)
        emitter.Buffer.Emit(X64.push Reg.RBX)
        emitter.Buffer.Emit(X64.movRegReg Reg.RBX Reg.RSP)
        emitter.Buffer.Emit(andImm32 Reg.RSP -16)
        emitter.Buffer.Emit(X64.movImm64 Reg.RDI (uint64 (int64 ftIdx)))
        emitter.Buffer.Emit(X64.movImm64 Reg.RSI (uint64 (int64 fixedArgCount)))
        emitter.Buffer.Emit(X64.movRegReg Reg.RDX Reg.R8)
        emitter.Buffer.Emit(X64.movRegReg Reg.RCX Reg.RAX)
        emitter.Buffer.Emit(X64.movRegReg Reg.R8 Reg.R14)
        emitter.Buffer.Emit(X64.movImm64 Reg.RAX (uint64 callbackPtr))
        emitter.Buffer.Emit(X64.callReg Reg.RAX)
        emitter.Buffer.Emit(X64.movRegReg Reg.RSP Reg.RBX)
        emitter.Buffer.Emit(X64.pop Reg.RBX)
        emitter.Buffer.Emit(X64.pop Reg.R8)
        emitter.Buffer.Emit(X64.pop Reg.RAX)
    | _ -> ()
    emitStoreRaxToBinding emitter restName

let private emitRestFrameLengthToRaxInline emitter =
    emitter.Buffer.Emit(movRegMemDisp8 Reg.RAX Reg.RBP 24y)
    emitter.Buffer.Emit(X64.subImm32 Reg.RAX (emitter.Parameters.Length + 1))
    emitter.Buffer.Emit(X64.xorRegReg Reg.R8 Reg.R8)
    emitter.Buffer.Emit(X64.cmpRegReg Reg.RAX Reg.R8)
    emitter.Buffer.Emit(X64.cmovl Reg.RAX Reg.R8)
    emitter.Buffer.Emit(X64.shlImm Reg.RAX 3)
    emitter.Buffer.Emit(X64.orImm32 Reg.RAX 1)

/// `rest[index]` with a constant index, for a rest parameter that is never
/// materialised. The element is read from a rooted frame slot of its own, which the
/// prologue filled from the caller-pushed argument (emitRestFrameCopyStub); an index
/// past the passed arguments reads the slot's initial `undefined`. It used to be read
/// from the caller-pushed argument area at the point of use, which no collection
/// updates: after a collection the read returned the pre-collection address.
let private emitRestFrameIndexToRaxInline emitter index =
    let disp =
        match emitter.RestFrameReads.TryGetValue index with
        | true, disp -> disp
        | false, _ ->
            let disp = localRootDisp emitter (sprintf "$b4$rest%d" index)
            emitter.RestFrameReads.[index] <- disp
            disp
    emitter.Buffer.Emit(movRegMemDisp32 Reg.RAX Reg.RBP disp)

/// Prologue half of the constant-index rest reads: a jump to the copy stub, which
/// can only be emitted after the body (the set of indices is known then).
let private emitRestFrameCopyJump emitter =
    if not (Set.isEmpty emitter.RestFrameReadNames) then
        emitFlushStackCache emitter
        emitter.Buffer.Emit(X64.jmpRel32 0)
        emitter.RestFrameCopyJump <- Some (emitter.Buffer.Position - 4)

/// The copy stub: every rest element the body reads by index is copied from the
/// caller-pushed argument area into its rooted slot, before anything can collect.
/// [RBP+24] = argument count including the callee, [RBP+40+8k] = argument k.
let private emitRestFrameCopyStub emitter =
    match emitter.RestFrameCopyJump with
    | None -> ()
    | Some jump ->
        let returnPos = jump + 4
        patchRel32FromAfterOperand emitter jump emitter.Buffer.Position
        let donePatches = ResizeArray<int>()
        for kv in emitter.RestFrameReads do
            let argIndex = emitter.Parameters.Length + kv.Key
            emitter.Buffer.Emit(movRegMemDisp8 Reg.RAX Reg.RBP 24y)
            emitter.Buffer.Emit(X64.cmpImm32 Reg.RAX (argIndex + 2))
            emitter.Buffer.Emit(X64.jlRel32 0)
            donePatches.Add(emitter.Buffer.Position - 4)
            emitter.Buffer.Emit(movRegMemDisp32 Reg.RAX Reg.RBP (40 + argIndex * 8))
            emitter.Buffer.Emit(movMemDisp32Reg Reg.RBP kv.Value Reg.RAX)
        for patch in donePatches do
            patchRel32 emitter.Buffer patch emitter.Buffer.Position
        emitter.Buffer.Emit(X64.jmpRel32 0)
        patchRel32FromAfterOperand emitter (emitter.Buffer.Position - 4) returnPos

let private tryEmitRestFrameReadInline emitter baseExpr key =
    match baseExpr, key with
    | EVar name, Named "length" when Set.contains name emitter.RestFrameReadNames ->
        emitPushCachedRaxResult emitter (fun () -> emitRestFrameLengthToRaxInline emitter)
        true
    | EVar name, Computed keyExpr when Set.contains name emitter.RestFrameReadNames ->
        match tryRestFrameReadIndexExpr keyExpr with
        | Some index ->
            emitPushCachedRaxResult emitter (fun () -> emitRestFrameIndexToRaxInline emitter index)
            true
        | None -> false
    | _ -> false

let private emitB4CatchRestoreStub (buf: CodeBuffer) =
    // Generic throw trampolines only promise RSP = handler frame and RAX =
    // exception value. Restore B4's VM registers here before entering the
    // actual catch body.
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.RSP 24y)
    buf.Emit(movMemDisp32Reg Reg.R14 gcRootSpillBaseDisp Reg.RDX)
    buf.Emit(X64.testRegReg Reg.RDX Reg.RDX)
    let jeNoRootFramePatch = buf.Position
    buf.Emit(X64.jeRel32 0)
    buf.Emit(movRegMemDisp8 Reg.R9 Reg.RDX 8y)
    let jmpRootCountDonePatch = buf.Position
    buf.Emit(X64.jmpRel32 0)
    let noRootFramePos = buf.Position
    patchRel32 buf (jeNoRootFramePatch + 2) noRootFramePos
    buf.Emit(X64.xorRegReg Reg.R9 Reg.R9)
    let rootCountDonePos = buf.Position
    patchRel32 buf (jmpRootCountDonePatch + 1) rootCountDonePos
    buf.Emit(movMemDisp32Reg Reg.R14 gcRootSpillCountDisp Reg.R9)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(movRegMemDisp8 Reg.RBP Reg.RSP 16y)
    buf.Emit(movRegMemDisp8 Reg.R13 Reg.RSP 32y)
    buf.Emit(movRegMemDisp8 Reg.R14 Reg.RSP 40y)
    buf.Emit(movRegMemDisp8 Reg.R15 Reg.RSP 48y)
    emitResyncFrameFromOwnRootFrame buf
    buf.Emit(movRegMemDisp8 Reg.R8 Reg.RSP 56y)
    buf.Emit(X64.xorRegReg Reg.RDX Reg.RDX)
    buf.Emit(movMemDisp32Reg Reg.R14 exceptionValueDisp Reg.RDX)
    buf.Emit(jmpReg Reg.R8)

let private emitPushExceptionHandlerInline emitter =
    emitter.Buffer.Emit(movRegMemDisp32 Reg.RDX Reg.R14 exceptionHandlerChainDisp)
    // Allocate 64 bytes (was 56).  Frame uses offsets 0..48 (7 qwords); the
    // 8-byte tail at [rsp+56] is unused padding to keep RSP 16-byte aligned
    // for downstream threaded calls.  56 = 8 mod 16 would shift body-RSP off
    // SysV pre-CALL alignment for every threaded call inside a try block.
    emitter.Buffer.Emit(X64.subImm32 Reg.RSP 64)
    emitter.Buffer.Emit(movMemReg Reg.RSP Reg.RDX)
    let restoreStubPatch = emitLeaRipRel32Placeholder emitter.Buffer Reg.RDX
    emitter.Buffer.Emit(movMemDisp8Reg Reg.RSP 8y Reg.RDX)
    emitter.Buffer.Emit(movMemDisp8Reg Reg.RSP 16y Reg.RBP)
    emitter.Buffer.Emit(movRegMemDisp32 Reg.RDX Reg.R14 gcRootSpillBaseDisp)
    emitter.Buffer.Emit(movMemDisp8Reg Reg.RSP 24y Reg.RDX)
    emitter.Buffer.Emit(movMemDisp8Reg Reg.RSP 32y Reg.R13)
    emitter.Buffer.Emit(movMemDisp8Reg Reg.RSP 40y Reg.R14)
    emitter.Buffer.Emit(movMemDisp8Reg Reg.RSP 48y Reg.R15)
    let catchTargetPatch = emitLeaRipRel32Placeholder emitter.Buffer Reg.RDX
    emitter.Buffer.Emit(movMemDisp8Reg Reg.RSP 56y Reg.RDX)
    emitter.Buffer.Emit(movMemDisp32Reg Reg.R14 exceptionHandlerChainDisp Reg.RSP)
    emitRspCheckSave emitter.Buffer
    restoreStubPatch, catchTargetPatch

let private emitPopExceptionHandlerInline emitter =
    emitter.Buffer.Emit(movRegMem Reg.RDX Reg.RSP)
    emitter.Buffer.Emit(movMemDisp32Reg Reg.R14 exceptionHandlerChainDisp Reg.RDX)
    emitter.Buffer.Emit(X64.addImm32 Reg.RSP 64)
    emitRspCheckSave emitter.Buffer

let private emitPopActiveExceptionHandlersInline emitter =
    for _ = 1 to emitter.ActiveExceptionHandlers do
        emitPopExceptionHandlerInline emitter

let private emitGlobalNamedStore jit emitter name =
    if globalICEnabled() then
        let icSlotAddr = getOrAllocGlobalICSlot name
        emitThreadedCall emitter (getSemanticGlobalNamedWriteICWord jit)
        emitI32 emitter (getNameSymbol name)
        emitI64 emitter icSlotAddr
    else
        emitThreadedCall emitter (getSemanticGlobalNamedWriteWord jit)
        emitI32 emitter (getNameSymbol name)

let private emitGlobalVarDeclare jit emitter name =
    emitThreadedCall emitter (getGlobalVarDeclareWord jit)
    emitI32 emitter (getNameSymbol name)

let private emitGlobalNamedStoreIfNeeded jit emitter name =
    match bindingRef emitter name with
    | Global -> emitGlobalNamedStore jit emitter name
    | _ -> ()

let private emitGlobalVarDeclareIfNeeded jit emitter name =
    match bindingRef emitter name with
    | Global -> emitGlobalVarDeclare jit emitter name
    | _ -> ()

let private emitStoreLocalAndDropInline jit emitter name =
    match bindingRef emitter name with
    | StackLocal when stackCacheActive emitter && emitter.StackCacheDepth > 0 ->
        emitter.Buffer.Emit(movMemDisp32Reg Reg.RBP (localRootDisp emitter name) Reg.RAX)
        emitDropInline emitter
    | StackLocal ->
        emitThreadedCall emitter (getStoreLocalPopWord emitter.Jit)
        emitI32 emitter (localRootDisp emitter name)
    | _ ->
        emitStoreLocalInline emitter name
        emitGlobalNamedStoreIfNeeded jit emitter name
        emitDropInline emitter

let private emitInitializeUndefinedAndDropInline jit emitter name =
    match bindingRef emitter name with
    | StackLocal ->
        emitThreadedCall emitter (getInitLocalUndefinedWord emitter.Jit)
        emitI32 emitter (localRootDisp emitter name)
    | _ ->
        emitPushUndefinedInline emitter
        emitStoreLocalAndDropInline jit emitter name

let private emitJumpInline emitter =
    emitFlushStackCache emitter
    let pos = emitter.Buffer.Position
    emitter.Buffer.Emit(X64.jmpRel32 0)
    pos + 1

let private makeJumpTarget (emitter: ThreadedEmitter) : JumpTarget =
    { Patches = ResizeArray(); HandlerDepth = emitter.ActiveExceptionHandlers }

let private emitPopExceptionHandlersToDepthInline (emitter: ThreadedEmitter) targetDepth =
    let popCount = max 0 (emitter.ActiveExceptionHandlers - targetDepth)
    for _ = 1 to popCount do
        emitPopExceptionHandlerInline emitter

let private finallyKindNormal = 0
let private finallyKindThrow = 1
let private finallyKindReturn = 2
let private finallyKindFirstJump = 3

let private makeFinallyScope (emitter: ThreadedEmitter) : FinallyScope =
    let suffix = emitter.Buffer.Position
    { HandlerDepth = emitter.ActiveExceptionHandlers
      KindTemp = sprintf "$b4$finKind%d" suffix
      ValueTemp = sprintf "$b4$finValue%d" suffix
      EntryPatches = ResizeArray()
      HasReturn = false
      JumpExits = ResizeArray() }

/// Leave the region protected by `scope` for its finally body: pop every handler
/// pushed since the try began (the try's own and those of trys nested in it),
/// record the completion kind and jump to the finally entry. The eval stack must
/// be empty; a completion value is already in scope.ValueTemp.
let private emitEnterFinallyInline (emitter: ThreadedEmitter) (scope: FinallyScope) kind =
    emitFlushStackCache emitter
    emitPopExceptionHandlersToDepthInline emitter scope.HandlerDepth
    emitter.Buffer.Emit(X64.movImm64 Reg.RDX (uint64 (Js.Value.Tagged.mkSmi kind)))
    emitStoreTaggedRegToTempInline emitter scope.KindTemp Reg.RDX
    scope.EntryPatches.Add(emitJumpInline emitter)

/// break/continue. A target outside the innermost enclosing try..finally is reached
/// through that finally: the jump becomes a recorded completion, and the dispatch
/// after the finally body re-issues it from there (so it passes through each
/// enclosing finally in turn). Otherwise jump directly, popping handlers to the
/// target's depth.
let private emitJumpToTargetInline (emitter: ThreadedEmitter) (target: JumpTarget) =
    match emitter.FinallyStack with
    | scope :: _ when target.HandlerDepth <= scope.HandlerDepth ->
        let index =
            match scope.JumpExits.FindIndex(fun known -> obj.ReferenceEquals(known.Patches, target.Patches)) with
            | -1 ->
                scope.JumpExits.Add target
                scope.JumpExits.Count - 1
            | known -> known
        emitEnterFinallyInline emitter scope (finallyKindFirstJump + index)
    | _ ->
        emitPopExceptionHandlersToDepthInline emitter target.HandlerDepth
        target.Patches.Add(emitJumpInline emitter)

let private patchJumpTarget (emitter: ThreadedEmitter) (target: JumpTarget) targetPos =
    for patch in target.Patches do
        patchRel32FromAfterOperand emitter patch targetPos

let private bindPendingLabel (emitter: ThreadedEmitter) (breakTarget: JumpTarget) (continueTarget: JumpTarget option) =
    match emitter.PendingLabel with
    | Some label ->
        let hadOld, oldTarget = emitter.Labels.TryGetValue label
        emitter.Labels.[label] <- { BreakTarget = breakTarget; ContinueTarget = continueTarget }
        emitter.PendingLabel <- None
        fun () ->
            if hadOld then emitter.Labels.[label] <- oldTarget
            else ignore (emitter.Labels.Remove label)
    | None ->
        fun () -> ()

let private emitJumpIfTrueInline emitter =
    if stackCacheActive emitter && emitter.StackCacheDepth = 1 then
        emitter.Buffer.Emit(X64.subImm32 Reg.R13 8)
        emitter.StackCacheDepth <- 0
    else
        emitFlushStackCache emitter
        emitter.Buffer.Emit(X64.subImm32 Reg.R13 8)
        emitter.Buffer.Emit(movRegMemDisp8 Reg.RAX Reg.R13 0y)
    emitter.Buffer.Emit(X64.cmpImm32 Reg.RAX (int32 (Js.Value.Tagged.mkBool true)))
    emitter.Buffer.Emit(X64.jeRel32 0)
    emitter.Buffer.Position - 4

let private emitJumpIfFalseInline emitter =
    if stackCacheActive emitter && emitter.StackCacheDepth = 1 then
        emitThreadedCallStackCacheAware emitter (getJumpIfFalseCachedWord emitter.Jit 1)
        emitter.StackCacheDepth <- 0
    else
        emitThreadedCall emitter (getJumpIfFalseWord emitter.Jit)
    [emitI32Placeholder emitter]

let private emitAndKeepFalseInline emitter =
    emitThreadedCall emitter (getAndKeepFalseWord emitter.Jit)
    emitI32Placeholder emitter

let private emitOrKeepTrueInline emitter =
    emitThreadedCall emitter (getOrKeepTrueWord emitter.Jit)
    emitI32Placeholder emitter

let private emitNullishKeepInline emitter =
    emitThreadedCall emitter (getNullishKeepWord emitter.Jit)
    emitI32Placeholder emitter

let private patchRel32Operands emitter patches targetPos =
    for patch in patches do
        patchRel32FromAfterOperand emitter patch targetPos

let private emitUnsupported jit emitter =
    emitter.UnsupportedCount <- emitter.UnsupportedCount + 1
    emitThreadedCall emitter (getUnsupportedWord jit)

let private stmtTraceKind = function
    | SExpr _ -> 1L
    | SBlock _ -> 2L
    | SVarDecl _ -> 3L
    | SFunctionDecl _ -> 4L
    | SReturn _ -> 5L
    | SThrow _ -> 6L
    | SIf _ -> 7L
    | SLoop _ -> 8L
    | STry _ -> 13L
    | SSwitch _ -> 14L
    | SWith _ -> 15L
    | SLabel _ -> 16L
    | SBreak _ -> 17L
    | SContinue _ -> 18L
    | SExportDefault _
    | SExportNamed _ -> 19L

let private forLoopTargetName = function
    | Some(SVarDecl [{ Name = name }]) -> Some name
    | Some(SExpr(EVar name)) -> Some name
    | _ -> None

let rec private capturedLexicalDeclNames (emitter: ThreadedEmitter) (stmt: Stmt) =
    seq {
        match stmt with
        | SVarDecl decls ->
            for decl in decls do
                match decl.Kind, bindingRef emitter decl.Name with
                | Var, _ -> ()
                | (Let | Const), LocalEnv _ -> yield decl.Name
                | _ -> ()
        | SBlock body ->
            for stmt in body do yield! capturedLexicalDeclNames emitter stmt
        | _ -> ()
    }

let private loopNeedsCapturedLexicalClone emitter init =
    match init with
    | Some stmt -> capturedLexicalDeclNames emitter stmt |> Seq.isEmpty |> not
    | None -> false

let private emitAllocArrayToTemp emitter tempName length =
    emitFlushStackCache emitter
    let arraySize = align8 (8 + length * 4)
    let arrayHeader = int32 (0x4204L ||| (int64 length <<< 16))
    emitter.Buffer.Emit(X64.movRegReg Reg.RDX Reg.R12)
    emitter.Buffer.Emit(X64.movImm64 Reg.RAX (uint64 arrayHeader))
    emitter.Buffer.Emit(movMemDisp32Reg32 Reg.RDX 0 Reg.RAX)
    emitter.Buffer.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkSmi length)))
    emitter.Buffer.Emit(movMemDisp32Reg32 Reg.RDX 4 Reg.RAX)
    for i = 0 to length - 1 do
        emitter.Buffer.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
        emitter.Buffer.Emit(movMemDisp32Reg32 Reg.RDX (8 + i * 4) Reg.RAX)
    emitter.Buffer.Emit(X64.addImm32 Reg.R12 arraySize)
    emitter.Buffer.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitter.Buffer.Emit(X64.movRegReg Reg.RAX Reg.RDX)
    emitter.Buffer.Emit(subRegReg Reg.RAX Reg.R14)
    emitStoreRaxToTempInline emitter tempName

let private emitArraySetFromRdx emitter arrayTemp index =
    emitLoadTempToRegInline emitter arrayTemp Reg.RDI
    emitter.Buffer.Emit(X64.movImm64 Reg.RSI (uint64 (Js.Value.Tagged.mkSmi index)))
    emitBuiltinCall3RdiRsiRdx emitter (getBuiltinAddr "arr_set")

let private emitBuildAwaitResumeClosure emitter (pointInfo: Js.Compile.BaselineOsr.OsrPointInfo) awaitedTemp closureTemp =
    match pointInfo.AwaitResume with
    | None ->
        emitter.Buffer.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
        emitStoreRaxToTempInline emitter closureTemp
    | Some desc ->
        let capturesTemp = "$b4$osr_resume_captures"
        let linearityFtIndices = lazy (Js.IR.LowerToLowIR.getLinearityFuncTableIndices())
        let rec canonicalFrameOrigin seen origin =
            match origin with
            | Js.IR.FrameState.FrameEval idx when not (Set.contains idx seen) ->
                match pointInfo.CanonicalEvalStack |> List.tryItem idx with
                | Some (Js.IR.FrameState.FrameResult _) ->
                    origin
                | Some canonical when canonical <> origin ->
                    canonicalFrameOrigin (Set.add idx seen) canonical
                | _ -> origin
            | Js.IR.FrameState.FrameCompletionValue valueOrigin ->
                Js.IR.FrameState.FrameCompletionValue(canonicalFrameOrigin seen valueOrigin)
            | Js.IR.FrameState.FrameClosure(name, captures) ->
                Js.IR.FrameState.FrameClosure(name, captures |> List.map (canonicalFrameOrigin seen))
            | Js.IR.FrameState.FrameBox(name, initialOrigin) ->
                Js.IR.FrameState.FrameBox(name, canonicalFrameOrigin seen initialOrigin)
            | Js.IR.FrameState.FrameProperty(baseOrigin, name) ->
                Js.IR.FrameState.FrameProperty(canonicalFrameOrigin seen baseOrigin, name)
            | _ -> origin
        let rec emitLoadResumeOriginToRdx depth origin =
            let origin = canonicalFrameOrigin Set.empty origin
            match origin with
            | Js.IR.FrameState.FrameClosure(name, captures) ->
                match Map.tryFind name linearityFtIndices.Value with
                | Some ftIdx ->
                    let nestedCapsTemp = sprintf "$b4$osr_resume_nested_caps_%d" depth
                    emitAllocArrayToTemp emitter nestedCapsTemp captures.Length
                    for capIdx, captureOrigin in List.indexed captures do
                        emitLoadResumeOriginToRdx (depth + 1) captureOrigin
                        emitArraySetFromRdx emitter nestedCapsTemp capIdx
                    let funcIdxSmi = Js.Value.Tagged.mkSmi ftIdx
                    let callMetaPayload = 1L
                    let callMeta = ((-(callMetaPayload + 1L)) <<< 3) ||| 1L
                    emitter.Buffer.Emit(X64.movImm64 Reg.RDI (uint64 funcIdxSmi))
                    emitter.Buffer.Emit(X64.movImm64 Reg.RSI (uint64 Js.Value.Tagged.jsUndefined))
                    emitter.Buffer.Emit(X64.movImm64 Reg.RDX (uint64 callMeta))
                    emitLoadTempToRegInline emitter nestedCapsTemp Reg.RCX
                    emitBuiltinCall4RdiRsiRdxRcx emitter (getBuiltinAddr "linearity_closure_create_env")
                    emitter.Buffer.Emit(X64.movRegReg Reg.RDX Reg.RAX)
                | None ->
                    emitter.Buffer.Emit(X64.movImm64 Reg.RDX (uint64 Js.Value.Tagged.jsUndefined))
            | _ ->
                emitLoadFrameOriginToRdx emitter origin
        emitAllocArrayToTemp emitter capturesTemp desc.CaptureOrigins.Length
        for i, origin in List.indexed desc.CaptureOrigins do
            let canonicalOrigin = canonicalFrameOrigin Set.empty origin
            let isAwaitedPromiseCapture =
                match desc.AwaitPendingOrigin with
                | Some pending when pending = origin || pending = canonicalOrigin -> true
                | _ ->
                    match pointInfo.CanonicalPending with
                    | Some pending when pending = origin || pending = canonicalOrigin -> true
                    | _ -> false
            if isAwaitedPromiseCapture then
                emitLoadTempToRegInline emitter awaitedTemp Reg.RDX
            elif origin = Js.IR.FrameState.FrameEnv
                 && desc.EnclosingEnvCaptureCount.IsSome
                 && emitter.Layout.EnvSlots.Count = 0 then
                let envCapsTemp = "$b4$osr_resume_env_caps"
                let envTemp = "$b4$osr_resume_env"
                let envCaptureCount = desc.EnclosingEnvCaptureCount.Value
                let envCaptureOrigins = desc.EnclosingEnvCaptureOrigins |> Option.defaultValue []
                let requestedSlots =
                    desc.EnclosingEnvResumeSlots
                    |> Option.map Set.ofList
                let envSlotToFrameCapture =
                    match desc.EnclosingEnvResumeSlots with
                    | Some slots when not (List.isEmpty slots) ->
                        slots
                        |> List.map (fun envSlot -> envSlot, envSlot)
                        |> Map.ofList
                    | _ ->
                        [ 0 .. envCaptureCount - 1 ]
                        |> List.map (fun idx -> idx, idx)
                        |> Map.ofList
                emitAllocArrayToTemp emitter envCapsTemp envCaptureCount
                for envIdx in 0 .. envCaptureCount - 1 do
                    let shouldPopulate =
                        requestedSlots
                        |> Option.map (Set.contains envIdx)
                        |> Option.defaultValue true
                    if not shouldPopulate then
                        emitter.Buffer.Emit(X64.movImm64 Reg.RDX (uint64 Js.Value.Tagged.jsUndefined))
                    else
                        match envCaptureOrigins |> List.tryItem envIdx with
                        | Some origin -> emitLoadResumeOriginToRdx 0 origin
                        | None ->
                            match Map.tryFind envIdx envSlotToFrameCapture with
                            | Some frameCaptureIdx ->
                                emitLoadFrameOriginToRdx emitter (Js.IR.FrameState.FrameCapture frameCaptureIdx)
                            | None ->
                                emitter.Buffer.Emit(X64.movImm64 Reg.RDX (uint64 Js.Value.Tagged.jsUndefined))
                    emitArraySetFromRdx emitter envCapsTemp envIdx
                emitter.Buffer.Emit(X64.movImm64 Reg.RDI (uint64 Js.Value.Tagged.jsUndefined))
                emitter.Buffer.Emit(X64.movImm64 Reg.RSI (uint64 Js.Value.Tagged.jsUndefined))
                emitter.Buffer.Emit(X64.movImm64 Reg.RDX (uint64 Js.Value.Tagged.jsUndefined))
                emitLoadTempToRegInline emitter envCapsTemp Reg.RCX
                emitBuiltinCall4RdiRsiRdxRcx emitter (getBuiltinAddr "linearity_closure_create_env")
                emitStoreRaxToTempInline emitter envTemp
                emitLoadTempToRegInline emitter envTemp Reg.RDX
            else
                emitLoadResumeOriginToRdx 0 canonicalOrigin
            emitArraySetFromRdx emitter capturesTemp i
        let funcIdxSmi = Js.Value.Tagged.mkSmi desc.ContinuationFuncTableIndex
        let callMetaPayload = (int64 desc.ContinuationUserParamCount <<< 1) ||| (if desc.HasEnvParam then 1L else 0L)
        let callMeta = ((-(callMetaPayload + 1L)) <<< 3) ||| 1L
        emitter.Buffer.Emit(X64.movImm64 Reg.RDI (uint64 funcIdxSmi))
        emitter.Buffer.Emit(X64.movImm64 Reg.RSI (uint64 Js.Value.Tagged.jsUndefined))
        emitter.Buffer.Emit(X64.movImm64 Reg.RDX (uint64 callMeta))
        emitLoadTempToRegInline emitter capturesTemp Reg.RCX
        emitBuiltinCall4RdiRsiRdxRcx emitter (getBuiltinAddr "linearity_closure_create_env")
        emitStoreRaxToTempInline emitter closureTemp

// ---------------------------------------------------------------------------
// Suspension (docs/SUSPENSION-DESIGN.md, stage S2)
// ---------------------------------------------------------------------------

module CoroLayout = Js.QuoteLang.CoroutineLayout

/// The activation of the running frame. A rooted frame temp, so every saved frame
/// carries it and a resumed frame gets it back with the rest of the locals.
let private coroActTemp = "$b4$coro_act"
/// `this` and the callee, captured at the top of the normal entry: the caller-pushed
/// copies at [rbp+16] / [rbp+32] are not GC roots, these temps are.
let private coroThisTemp = "$b4$coro_this"
let private coroCalleeTemp = "$b4$coro_callee"
let private coroFunctionTemp = "$b4$coro_fn"

/// JS_B4_SUSPEND_GC_STRESS=1: force a minor collection at every suspend (after the
/// frame is saved, before the frame is left) and at every resume (after the frame
/// is restored, before the resume request is delivered).
let private suspendGcStressLazy =
    lazy (System.Environment.GetEnvironmentVariable("JS_B4_SUSPEND_GC_STRESS") = "1")

/// JS_SUSPEND=activation|osr: see `Js.Compile.JsIR.suspendOnActivations`.
let suspendOnActivations () = Js.Compile.JsIR.suspendOnActivations ()

let private runtimeContextSlotDisp (slot: int64) =
    int32 (Js.IR.RuntimeContextLayout.RuntimeContextHeapSlotsBase + slot * 8L - int64 contextSize)

/// Push an intrinsic kept in a runtime-context heap slot. The slot is a GC root and
/// is not reachable from page code, so this is not a name lookup.
let private emitPushRuntimeContextSlotInline (emitter: ThreadedEmitter) (slot: int64) =
    emitFlushStackCache emitter
    emitter.Buffer.Emit(mov32RegMemDisp32 Reg.RAX Reg.R14 (runtimeContextSlotDisp slot))
    emitPushRaxMemoryInline emitter

let private emitForceMinorGcForStress (jit: JitCompiler) (emitter: ThreadedEmitter) =
    if suspendGcStressLazy.Value then
        emitThreadedCall emitter (getForceMinorGcWord jit)
        emitDropInline emitter

/// Invariant I2 under JS_B4_STACK_CHECK=1: at a suspend the stack cache is flushed
/// and the only thing on the native stack below the value-stack base is the live
/// handler records, 64 bytes each. ud2 on violation.
let private emitSuspendInvariantCheck (emitter: ThreadedEmitter) =
    if emitter.StackCacheDepth <> 0 then
        failwithf "B4 suspend invariant I2: stack cache depth %d at a suspend in %s" emitter.StackCacheDepth emitter.FunctionName
    if stackCheckEnabledLazy.Value then
        emitter.Buffer.Emit(X64.movRegReg Reg.R11 Reg.RSP)
        emitter.Buffer.Emit(X64.addImm32 Reg.R11 (64 * emitter.ActiveExceptionHandlers))
        emitter.Buffer.Emit(movRegMemDisp8 Reg.R9 Reg.RBP (int8 valueStackBaseDisp))
        emitter.Buffer.Emit(X64.cmpRegReg Reg.R11 Reg.R9)
        emitter.Buffer.Emit([| 0x74uy; 0x02uy |])  // je +2
        emitter.Buffer.Emit([| 0x0Fuy; 0x0Buy |])  // ud2

/// The frame prologue shared by the normal entry and the resume entry.
let private emitFramePrologue (emitter: ThreadedEmitter) (funcIdx: int) =
    emitter.Buffer.Emit(X64.push Reg.RBP)
    emitter.Buffer.Emit(X64.movRegReg Reg.RBP Reg.RSP)
    emitter.Buffer.Emit(X64.push Reg.R12)
    emitter.Buffer.Emit(X64.push Reg.R13)
    emitter.Buffer.Emit(X64.push Reg.R14)
    emitter.Buffer.Emit(X64.push Reg.R15)
    emitReserveStackFrame emitter
    emitEnterCurrentBaselineFtIdxInline emitter funcIdx
    emitInitializeRootMetadata emitter
    emitter.Buffer.Emit(X64.movRegReg Reg.R13 Reg.RSP)

/// Everything of a suspendable function that lives after its epilogue: the resume
/// entry, one resume stub per site and the dispatch table. Returns the code offset
/// of the resume entry.
///
/// The body of a suspendable function only ever runs in a frame entered through the
/// resume entry, which the runtime driver calls through `fn_apply_protected`. An
/// exception that leaves the body unwinds to that call, and the driver marks the
/// activation completed and rethrows (CoroutineRuntime `resume`).
///
/// Resume entry: frame prologue only - no parameter binding, no `this`
/// substitution, no env allocation; all of that is in the saved frame. Argument 0
/// is the activation. Reads `state`, traps unless it is a site of this function
/// (I4), marks the activation executing and jumps through the table.
///
/// Resume stub k: re-push one handler record per record that was live at site k,
/// outermost first (R13 is at the value-stack base, as at every `try` entry),
/// restore the saved frame, continue at the site.
let private emitSuspendTail
    (jit: JitCompiler)
    (emitter: ThreadedEmitter)
    (suspend: SuspendState)
    (funcIdx: int) =
    let buf = emitter.Buffer

    // -- resume entry
    let resumeEntryPos = buf.Position
    emitFramePrologue emitter funcIdx
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.RBP 40)
    buf.Emit(X64.addRegReg Reg.RAX Reg.R14)
    buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.RAX (coroSlotDisp CoroLayout.state))
    // I4: state must be a smi k with 0 <= k < siteCount.
    buf.Emit(X64.movRegReg Reg.RDX Reg.RCX)
    buf.Emit(andImm32 Reg.RDX 7)
    buf.Emit(X64.cmpImm32 Reg.RDX 1)
    buf.Emit([| 0x74uy; 0x02uy |])  // je +2
    buf.Emit([| 0x0Fuy; 0x0Buy |])  // ud2
    buf.Emit(X64.shrImm Reg.RCX 3)
    buf.Emit(X64.cmpImm32 Reg.RCX suspend.Sites.Count)
    buf.Emit([| 0x72uy; 0x02uy |])  // jb +2
    buf.Emit([| 0x0Fuy; 0x0Buy |])  // ud2
    buf.Emit(X64.movImm64 Reg.RDX (uint64 (uint32 (Js.Value.Tagged.mkSmi (int CoroLayout.stateExecuting)))))
    buf.Emit(movMemDisp32Reg32 Reg.RAX (coroSlotDisp CoroLayout.state) Reg.RDX)
    let tablePatch = emitLeaRipRel32Placeholder buf Reg.R11
    buf.Emit(movsxdRegMemSibDisp8 Reg.RCX Reg.R11 Reg.RCX 4 0y)
    buf.Emit(X64.addRegReg Reg.R11 Reg.RCX)
    buf.Emit(jmpReg Reg.R11)

    // -- resume stubs
    let stubPositions =
        suspend.Sites
        |> Seq.map (fun site ->
            let stubPos = buf.Position
            for handler in site.Handlers do
                if handler.RestoreStubPos < 0 || handler.TargetPos < 0 || site.ResumePos < 0 then
                    failwithf "B4 suspend: unresolved resume position in %s" emitter.FunctionName
                let stubPatch, targetPatch = emitPushExceptionHandlerInline emitter
                patchRel32 buf stubPatch handler.RestoreStubPos
                patchRel32 buf targetPatch handler.TargetPos
            buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.RBP 40)
            buf.Emit(X64.addRegReg Reg.RAX Reg.R14)
            buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.RAX (coroSlotDisp CoroLayout.frame))
            emitThreadedCallUnchecked emitter (getRestoreSuspendFrameWord jit)
            if stackCheckEnabledLazy.Value then
                // I5: the handler chain head is the innermost record just pushed
                // (with none, it is the driver's protected-call record, outside
                // this frame), and the native stack holds exactly the re-pushed
                // records.
                if not site.Handlers.IsEmpty then
                    buf.Emit(movRegMemDisp32 Reg.R11 Reg.R14 exceptionHandlerChainDisp)
                    buf.Emit(X64.cmpRegReg Reg.R11 Reg.RSP)
                    buf.Emit([| 0x74uy; 0x02uy |])  // je +2
                    buf.Emit([| 0x0Fuy; 0x0Buy |])  // ud2
                buf.Emit(X64.movRegReg Reg.R11 Reg.RSP)
                buf.Emit(X64.addImm32 Reg.R11 (64 * site.Handlers.Length))
                buf.Emit(movRegMemDisp8 Reg.R9 Reg.RBP (int8 valueStackBaseDisp))
                buf.Emit(X64.cmpRegReg Reg.R11 Reg.R9)
                buf.Emit([| 0x74uy; 0x02uy |])  // je +2
                buf.Emit([| 0x0Fuy; 0x0Buy |])  // ud2
            buf.Emit(X64.jmpRel32 0)
            patchRel32 buf (buf.Position - 4) site.ResumePos
            stubPos)
        |> Seq.toArray

    // -- dispatch table: rel32 from the table to each stub
    let tablePos = buf.Position
    patchRel32 buf tablePatch tablePos
    for stubPos in stubPositions do
        buf.Emit(BitConverter.GetBytes(int32 (stubPos - tablePos)))
    resumeEntryPos

/// `siteId` is the identity stamped on the JsIR EAwait node. The OSR point is
/// registered under that id and takes its frame layout from that id's canonical
/// safepoint — the baseline never re-derives which await this is.
let rec private emitAwaitOsrInline jit emitter siteId awaited =
    let osrPointId =
        Js.Compile.BaselineOsr.registerOsrPoint
            siteId
            emitter.FunctionName
            emitter.FunctionIndex
            emitter.SnapshotLocals
            emitter.SnapshotCaptures
            emitter.Parameters
            0
            emitter.IsAsyncFunction
    let awaitedTemp = "$b4$awaited"
    let resumeClosureTemp = "$b4$osr_resume_closure"
    let pointInfo = Js.Compile.BaselineOsr.tryGetOsrPointInfo osrPointId
    emitExpr jit emitter awaited
    emitStoreTopToTempInline emitter awaitedTemp

    let emitLegacyAwaitFallback () =
        emitLoadTempToRegInline emitter awaitedTemp Reg.RAX
        emitBuiltinCall1Rax emitter (getBuiltinAddr "promise_get_state_any")
        emitter.Buffer.Emit(X64.cmpImm32 Reg.RAX Js.Runtime.Promise.StateResolved)
        emitter.Buffer.Emit(X64.jeRel32 0)
        let resolvedPatch = emitter.Buffer.Position - 4
        emitter.Buffer.Emit(X64.cmpImm32 Reg.RAX Js.Runtime.Promise.StatePending)
        emitter.Buffer.Emit(X64.jeRel32 0)
        let pendingPatch = emitter.Buffer.Position - 4

        emitLoadTempToRegInline emitter awaitedTemp Reg.RAX
        emitBuiltinCall1Rax emitter (getBuiltinAddr "promise_get_value_any")
        emitPushRaxInline emitter
        emitThreadedCall emitter (getSemanticThrowWord jit)
        let throwDonePatch = emitJumpInline emitter

        let resolvedPos = emitter.Buffer.Position
        patchRel32 emitter.Buffer resolvedPatch resolvedPos
        emitLoadTempToRegInline emitter awaitedTemp Reg.RAX
        emitBuiltinCall1Rax emitter (getBuiltinAddr "promise_get_value_any")
        emitPushRaxInline emitter
        let resolvedDonePatch = emitJumpInline emitter

        let pendingPos = emitter.Buffer.Position
        patchRel32 emitter.Buffer pendingPatch pendingPos
        if emitter.IsAsyncFunction then
            match pointInfo with
            | Some info when info.AwaitResume.IsSome ->
                emitBuildAwaitResumeClosure emitter info awaitedTemp resumeClosureTemp
                emitLoadTempToRegInline emitter awaitedTemp Reg.RDI
                emitLoadTempToRegInline emitter resumeClosureTemp Reg.RSI
                emitBuiltinCall2RdiRsi emitter (getBuiltinAddr "promise_set_continuation_any")
            | _ -> ()
            emitLoadTempToRegInline emitter asyncPromiseTemp Reg.RAX
            emitPopActiveExceptionHandlersInline emitter
        else
            emitter.Buffer.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
        emitReturnRaxWithEpilogue emitter

        let donePos = emitter.Buffer.Position
        patchRel32FromAfterOperand emitter throwDonePatch donePos
        patchRel32FromAfterOperand emitter resolvedDonePatch donePos

    if emitter.IsAsyncFunction then
        match pointInfo with
        | Some info when info.AwaitResume.IsSome ->
            emitBuildAwaitResumeClosure emitter info awaitedTemp resumeClosureTemp
            emitLoadTempToRegInline emitter awaitedTemp Reg.RDI
            emitLoadTempToRegInline emitter resumeClosureTemp Reg.RSI
            emitBuiltinCall2RdiRsi emitter (getBuiltinAddr "promise_set_continuation_any")
            emitLoadTempToRegInline emitter asyncPromiseTemp Reg.RAX
            emitPopActiveExceptionHandlersInline emitter
            emitReturnRaxWithEpilogue emitter
        | _ ->
            emitLegacyAwaitFallback ()
    else
        emitLegacyAwaitFallback ()

and private childLayoutForFunction (emitter: ThreadedEmitter) (fn: FuncDef) fallbackIndex =
    match emitter.Layout.ChildByFunction.TryGetValue fn with
    | true, childLayout -> childLayout
    | false, _ ->
        let childName = fn.Name |> Option.defaultValue "<anonymous>"
        let emitStack =
            emitter.EmitStack
            |> List.map (fun frame -> frame.Kind)
            |> List.rev
            |> fun kinds -> String.Join(">", kinds)
        failwithf
            "B4 child layout missing in %s: child=%s index=%d children=%d stack=%s"
            emitter.FunctionName
            childName
            fallbackIndex
            emitter.Layout.Children.Length
            emitStack

and private registerDeferredFunctionBody
    (jit: JitCompiler)
    (onFunctionCompiled: (int -> FuncDef -> bool -> unit) option)
    (shapeRegistry: Js.Object.Shape.ShapeRegistry option)
    (syncShapeTable: (Js.Object.Shape.ShapeRegistry -> unit) option)
    (lazyStubBatch: ResizeArray<string * int> option)
    (deferFunctionBodies: bool)
    (funcIdx: int)
    (fn: FuncDef)
    (layout: FunctionLayout) =
    let functionName = fn.Name |> Option.defaultValue (sprintf "<b4-lazy-%d>" layout.Id)
    pendingLazyFunctions.[funcIdx] <- {
        LazyJit = jit
        Fn = fn
        LazyLayout = layout
        LazyOnFunctionCompiled = onFunctionCompiled
        LazyShapeRegistry = shapeRegistry
        LazySyncShapeTable = syncShapeTable
        LazyDeferFunctionBodies = deferFunctionBodies
    }
    match lazyStubBatch with
    | Some batch -> batch.Add((functionName, funcIdx))
    | None ->
        let batch = ResizeArray<string * int>()
        batch.Add((functionName, funcIdx))
        installLazyStubsImpl jit batch

and private compileFunctionBodyIntoSlot
    (jit: JitCompiler)
    (onFunctionCompiled: (int -> FuncDef -> bool -> unit) option)
    (profile: CompileProfileAccumulator option)
    (shapeRegistry: Js.Object.Shape.ShapeRegistry option)
    (syncShapeTable: (Js.Object.Shape.ShapeRegistry -> unit) option)
    (lazyStubBatch: ResizeArray<string * int> option)
    (deferFunctionBodies: bool)
    (funcIdx: int)
    (fn: FuncDef)
    (layout: FunctionLayout)
    (activationLazy: bool) =
    let profileEnabled = profile.IsSome
    let valueStackSlots, _ = measureTicks profileEnabled (fun () -> stmtListValueStackSlots fn.Body)
    // A generator is suspendable: one code blob, a normal entry and a resume entry
    // (its own FuncTable slot), a frame that can be saved into an activation.
    let asyncOnActivation = fn.Kind = Async && suspendOnActivations ()
    let suspend =
        if fn.Kind = Generator || asyncOnActivation then
            Some { ResumeFuncIdx = Js.Runtime.FuncTable.allocSlot(); Sites = ResizeArray(); HandlerStack = []; IsAsync = asyncOnActivation }
        else
            None
    // The start site and the generator-function wiring use a few eval slots themselves.
    let valueStackSlots = if suspend.IsSome then max 8 valueStackSlots else valueStackSlots
    // I6: a resumed frame has no caller-pushed arguments, so a suspendable function
    // never reads the rest parameter from the frame; it is always materialised.
    let restFrameReadNames = if suspend.IsSome then Set.empty else computeRestFrameReadNames fn
    let materializeRestParameter =
        match fn.RestParameter with
        | Some _ ->
            Set.isEmpty restFrameReadNames ||
            childFunctionReferencesAny restFrameReadNames fn.Body
        | None -> false
    let emitter = {
        Jit = jit
        Buffer = CodeBuffer(1024)
        Patches = ResizeArray()
        Locals = System.Collections.Generic.Dictionary<string, int32>()
        Layout = layout
        FunctionName = Js.Compile.JsIRFrameState.canonicalFunctionName fn
        FunctionIndex = Some funcIdx
        Parameters = fn.Parameters
        SnapshotLocals = declarationOrderedLocalNames layout fn.SelfBinding fn.Parameters fn.RestParameter fn.Body
        SnapshotCaptures = referenceOrderedCaptureNames layout fn.Body
        RestFrameReadNames = restFrameReadNames
        // The promise-capability prologue and the resolve-on-return belong to the
        // await-OSR path; on activations the runtime driver owns the promise.
        IsAsyncFunction = fn.Kind = Async && not asyncOnActivation
        Suspend = suspend
        OnFunctionCompiled = onFunctionCompiled
        ShapeRegistry = shapeRegistry
        SyncShapeTable = syncShapeTable
        DeferFunctionBodies = deferFunctionBodies
        LazyStubBatch = lazyStubBatch
        StackBytes = 0
        StackSizePatches = ResizeArray()
        LocalRootTablePatches = ResizeArray()
        LocalRootCountPatches = ResizeArray()
        LocalRootInitCountPatches = ResizeArray()
        LocalRootDisps = ResizeArray()
        RestFrameReads = System.Collections.Generic.SortedDictionary<int, int32>()
        RestFrameCopyJump = None
        ValueStackSlots = valueStackSlots
        ReturnPatches = ResizeArray()
        Labels = System.Collections.Generic.Dictionary<string, LabelTarget>(StringComparer.Ordinal)
        WordCount = 0
        UnsupportedCount = 0
        NextLocalDisp = initialInternalLocalBytes ()
        ActiveExceptionHandlers = 0
        NextChildIndex = 0
        NextTraceSite = 0
        NextCallSite = 0
        CurrentTraceStmtSite = None
        TraceExec = baselineV4TraceExecEnabled (Some funcIdx)
        TraceSiteMarkers = baselineV4TraceSiteMarkersEnabled ()
        Profile = profile
        EmitStats = profile |> Option.bind (fun p -> p.EmitStats)
        EmitStack = []
        PendingLabel = None
        LoopStack = []
        BreakStack = []
        FinallyStack = []
        StackCacheDepth = 0
        StackCacheSuppression = 0
    }
    if baselineV4TraceLayoutEnabled funcIdx then
        let envSlots =
            layout.EnvSlots
            |> Seq.map (fun kv -> sprintf "%s:%d" kv.Key kv.Value)
            |> String.concat ","
        let bindings =
            layout.Bindings
            |> Seq.map (fun kv -> sprintf "%s:%A" kv.Key kv.Value)
            |> String.concat ","
        eprintfn
            "[b4-layout] ft=%d name=%s layout=%d params=%A rest=%A restFrameReads=%A materializeRest=%b locals=%A envSlots=[%s] bindings=[%s] needsEnv=%b activationLazy=%b defer=%b"
            funcIdx
            emitter.FunctionName
            layout.Id
            fn.Parameters
            fn.RestParameter
            restFrameReadNames
            materializeRestParameter
            layout.Locals
            envSlots
            bindings
            layout.NeedsEnv
            activationLazy
            deferFunctionBodies
    // Body-entry SysV alignment assert: post-CALL RSP must be 8 mod 16.
    // Equivalently RSP - 8 must be 0 mod 16, i.e. `test rsp, 0xf` should equal 8.
    // We do this by lea r10, [rsp-8]; test r10, 0xf; jz +1; int3.
    if alignAssertEnabled then
        // lea r10, [rsp-8]  →  4C 8D 54 24 F8
        emitter.Buffer.Emit([| 0x4Cuy; 0x8Duy; 0x54uy; 0x24uy; 0xF8uy |])
        // test r10d, 0xf  →  41 F7 C2 0F 00 00 00
        emitter.Buffer.Emit([| 0x41uy; 0xF7uy; 0xC2uy; 0x0Fuy; 0x00uy; 0x00uy; 0x00uy |])
        // jz +1
        emitter.Buffer.Emit([| 0x74uy; 0x01uy |])
        // int3
        emitter.Buffer.Emit([| 0xCCuy |])
    emitFramePrologue emitter funcIdx

    if not fn.IsStrict then
        emitter.Buffer.Emit(movRegMemDisp8 Reg.RAX Reg.RBP 16y)
        emitter.Buffer.Emit(X64.cmpImm32 Reg.RAX (int32 Js.Value.Tagged.jsUndefined))
        let jeUndefinedThisPatch = emitter.Buffer.Position
        emitter.Buffer.Emit(X64.jeRel32 0)
        emitter.Buffer.Emit(X64.cmpImm32 Reg.RAX (int32 Js.Value.Tagged.jsNull))
        let jeNullThisPatch = emitter.Buffer.Position
        emitter.Buffer.Emit(X64.jeRel32 0)
        let keepThisPatch = emitJumpInline emitter
        let substituteThisPos = emitter.Buffer.Position
        patchRel32 emitter.Buffer (jeUndefinedThisPatch + 2) substituteThisPos
        patchRel32 emitter.Buffer (jeNullThisPatch + 2) substituteThisPos
        emitter.Buffer.Emit(mov32RegMemDisp32 Reg.RAX Reg.R14 globalThisDisp)
        emitter.Buffer.Emit(movMemDisp8Reg Reg.RBP 16y Reg.RAX)
        patchRel32FromAfterOperand emitter keepThisPatch emitter.Buffer.Position

    if suspend.IsSome then
        // Nothing has allocated yet: the caller-pushed `this` and callee are current.
        emitter.Buffer.Emit(mov32RegMemDisp32 Reg.RAX Reg.RBP 16)
        emitStoreRaxToTempInline emitter coroThisTemp
        emitter.Buffer.Emit(mov32RegMemDisp32 Reg.RAX Reg.RBP 32)
        emitStoreRaxToTempInline emitter coroCalleeTemp

    emitter.Buffer.Emit(movRegMemDisp8 Reg.RAX Reg.RBP 32y)
    emitter.Buffer.Emit(X64.addRegReg Reg.RAX Reg.R14)
    emitter.Buffer.Emit(mov32RegMemDisp32 Reg.RAX Reg.RAX 16)
    emitter.Buffer.Emit(movMemDisp32Reg Reg.RBP envFrameDisp Reg.RAX)
    emitAllocateEnvInline emitter
    emitInitializeStackLocalsInline emitter

    fn.SelfBinding
    |> Option.iter (fun name ->
        emitter.Buffer.Emit(movRegMemDisp8 Reg.RAX Reg.RBP 32y)
        emitStoreRaxToBinding emitter name)

    fn.Parameters
    |> List.iteri (fun i name ->
        emitter.Buffer.Emit(movRegMemDisp8 Reg.RAX Reg.RBP 24y)
        emitter.Buffer.Emit(X64.cmpImm32 Reg.RAX (i + 2))
        let hasArgPos = emitter.Buffer.Position
        emitter.Buffer.Emit([| 0x0Fuy; 0x8Duy; 0uy; 0uy; 0uy; 0uy |])
        emitter.Buffer.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
        let endPatch = emitJumpInline emitter
        let loadPos = emitter.Buffer.Position
        emitter.Buffer.PatchInt32(hasArgPos + 2, loadPos - (hasArgPos + 6))
        emitter.Buffer.Emit(movRegMemDisp32 Reg.RAX Reg.RBP (40 + i * 8))
        patchRel32FromAfterOperand emitter endPatch emitter.Buffer.Position
        emitStoreRaxToBinding emitter name)

    if materializeRestParameter then
        fn.RestParameter
        |> Option.iter (emitInitializeRestParameterInline emitter fn.Parameters.Length)
    else
        emitRestFrameCopyJump emitter

    emitAsyncCapabilityPrologue jit emitter

    let hoistedDecls =
        if emitter.Layout.Children.Length = 0 then [] else hoistedFunctionDecls fn.Body
    if not (List.isEmpty hoistedDecls) then
        let escapingFunctionRefs =
            if emitter.DeferFunctionBodies then Set.empty
            else collectEscapingFunctionRefs fn.Body
        for name, hoistedFn, childIndex in hoistedDecls do
            emitTraceHoistIfNeeded emitter "before" name childIndex
            emitFunctionObjectWithLayout
                jit
                emitter
                hoistedFn
                (childLayoutForFunction emitter hoistedFn childIndex)
                (emitter.DeferFunctionBodies || Set.contains name escapingFunctionRefs)
            emitStoreLocalAndDropInline jit emitter name
            emitTraceHoistIfNeeded emitter "after" name childIndex

    // Suspendable: the normal entry ends at site 0. From here on the code runs only
    // in frames entered through the resume entry.
    suspend |> Option.iter (fun state -> emitSuspendStartSite jit emitter state)

    for stmt in fn.Body do
        emitStmt jit emitter stmt
    emitPushUndefinedInline emitter
    if emitter.IsAsyncFunction then
        emitResolveAsyncWithTopValue jit emitter
    emitFlushStackCache emitter
    let epiloguePos = emitter.Buffer.Position
    for patch in emitter.ReturnPatches do
        patchRel32FromAfterOperand emitter patch epiloguePos
    emitResultInline emitter
    emitRestoreCurrentBaselineFtIdxInline emitter
    emitter.Buffer.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitReleaseStackFrame emitter
    emitter.Buffer.Emit(X64.pop Reg.R15)
    emitter.Buffer.Emit(X64.pop Reg.R14)
    emitter.Buffer.Emit(X64.pop Reg.R13)
    emitter.Buffer.Emit(X64.pop Reg.R12)
    emitter.Buffer.Emit(X64.pop Reg.RBP)
    emitter.Buffer.Emit(X64.ret())
    let resumeEntryPos =
        suspend |> Option.map (fun state -> emitSuspendTail jit emitter state funcIdx)
    emitRestFrameCopyStub emitter
    patchStackFrameSize emitter
    let code = emitter.Buffer.ToArray()
    let patches = List.ofSeq emitter.Patches @ addrPatchesOfBuffer emitter.Buffer
    let addr, writeTicks =
        measureTicks profileEnabled (fun () -> int64 (jit.WriteCodeWithPatches(code, patches)))
    match recordCodeBlockForPerfMap with
    | Some sink -> sink addr code.Length (Map.ofList [ perfMapFunctionLabel funcIdx emitter.FunctionName, 0 ])
    | None -> ()
    profile
    |> Option.iter (fun p ->
        p.NestedFunctionCount <- p.NestedFunctionCount + 1
        p.NestedFunctionBytes <- p.NestedFunctionBytes + code.Length
        p.NestedFunctionWriteTicks <- p.NestedFunctionWriteTicks + writeTicks)
    match suspend, resumeEntryPos with
    | Some state, Some pos -> Js.Runtime.FuncTable.patch state.ResumeFuncIdx (addr + int64 pos)
    | _ -> ()
    if activationLazy && baselineV4ActivationStubsEnabled() then
        let stubAddr = compileActivationStub jit funcIdx addr
        Js.Runtime.FuncTable.patch funcIdx stubAddr
    else
        Js.Runtime.FuncTable.patch funcIdx addr
    funcIdx

and private compileFunctionBody
    (jit: JitCompiler)
    (onFunctionCompiled: (int -> FuncDef -> bool -> unit) option)
    (profile: CompileProfileAccumulator option)
    (shapeRegistry: Js.Object.Shape.ShapeRegistry option)
    (syncShapeTable: (Js.Object.Shape.ShapeRegistry -> unit) option)
    (lazyStubBatch: ResizeArray<string * int> option)
    (deferFunctionBodies: bool)
    (fn: FuncDef)
    (layout: FunctionLayout)
    (activationLazy: bool) =
    let funcIdx = Js.Runtime.FuncTable.allocSlot()
    onFunctionCompiled |> Option.iter (fun callback -> callback funcIdx fn layout.NeedsEnv)
    if deferFunctionBodies && activationLazy then
        registerDeferredFunctionBody
            jit
            onFunctionCompiled
            shapeRegistry
            syncShapeTable
            lazyStubBatch
            deferFunctionBodies
            funcIdx
            fn
            layout
    else
        compileFunctionBodyIntoSlot
            jit
            onFunctionCompiled
            profile
            shapeRegistry
            syncShapeTable
            lazyStubBatch
            deferFunctionBodies
            funcIdx
            fn
            layout
            activationLazy
        |> ignore
    funcIdx

and private emitFunctionObjectWithLayout (jit: JitCompiler) (emitter: ThreadedEmitter) (fn: FuncDef) (childLayout: FunctionLayout) (activationLazy: bool) =
    let funcIdx =
        compileFunctionBody
            jit
            emitter.OnFunctionCompiled
            emitter.Profile
            emitter.ShapeRegistry
            emitter.SyncShapeTable
            emitter.LazyStubBatch
            emitter.DeferFunctionBodies
            fn
            childLayout
            activationLazy
    // `fn.name`: the source name, or the NamedEvaluation name the front-end inferred
    // from the binding context. Both ride on the FuncDef node — the label the
    // function is compiled under (canonicalFunctionName) is a separate question and
    // stays separate.
    let nameBits =
        Js.Compile.JsIR.jsVisibleName fn
        |> Option.map getInternedStringBits
        |> Option.defaultValue (int64 Js.Value.Tagged.jsUndefined)
    emitPushFunctionObjectInline emitter funcIdx nameBits
    if fn.Kind = Generator then
        // coroInitFunction(fn) returns fn with [[Prototype]] %GeneratorFunction.prototype%
        // and a fresh `prototype` object inheriting from %GeneratorPrototype%.
        emitStoreTopToTempInline emitter coroFunctionTemp
        emitPushRuntimeContextSlotInline emitter CoroLayout.ContextSlot.coroInitFunction
        emitPushUndefinedInline emitter
        emitPushTempInline emitter coroFunctionTemp
        emitCallFromStackInline emitter 1 Plain (ELiteral LUndefined)

and private emitFunctionExpressionObject (jit: JitCompiler) (emitter: ThreadedEmitter) (fn: FuncDef) (activationLazy: bool) =
    let childLayout = childLayoutForFunction emitter fn emitter.NextChildIndex
    emitter.NextChildIndex <- emitter.NextChildIndex + 1
    emitFunctionObjectWithLayout jit emitter fn childLayout activationLazy

and private emitAsyncCapabilityPrologue (jit: JitCompiler) (emitter: ThreadedEmitter) =
    if emitter.IsAsyncFunction then
        let promiseCtor = EVar "Promise"
        let withResolvers =
            ECall(
                ERead(promiseCtor, Named "withResolvers", false),
                Some promiseCtor,
                [],
                Method,
                false)
        emitExpr jit emitter withResolvers
        emitStoreTopToTempInline emitter asyncCapabilityTemp
        let storeCapabilityProp propName tempName =
            emitPushTempInline emitter asyncCapabilityTemp
            emitThreadedCall emitter (getSemanticNamedReadWord jit)
            emitI32 emitter (getNameSymbol propName)
            emitStoreTopToTempInline emitter tempName
        storeCapabilityProp "promise" asyncPromiseTemp
        storeCapabilityProp "resolve" asyncResolveTemp
        storeCapabilityProp "reject" asyncRejectTemp

and private emitResolveAsyncWithTopValue (jit: JitCompiler) (emitter: ThreadedEmitter) =
    emitStoreTopToTempInline emitter asyncReturnValueTemp
    emitPushTempInline emitter asyncResolveTemp
    emitPushUndefinedInline emitter
    emitPushTempInline emitter asyncReturnValueTemp
    emitCallFromStackInline emitter 1 Plain (EVar "$b4$async_resolve")
    emitDropInline emitter
    emitPushTempInline emitter asyncPromiseTemp

/// Return the value on top of the eval stack. Inside a try..finally the return is
/// a recorded completion (the value moves to a rooted temp, so it survives whatever
/// the finally body allocates or calls) and the finally dispatch calls this again
/// one level out; with no enclosing finally it is the function's real return.
and private emitReturnTopValue (jit: JitCompiler) (emitter: ThreadedEmitter) =
    match emitter.FinallyStack with
    | scope :: _ ->
        emitStoreTopToTempInline emitter scope.ValueTemp
        scope.HasReturn <- true
        emitEnterFinallyInline emitter scope finallyKindReturn
    | [] ->
        if emitter.IsAsyncFunction then
            emitResolveAsyncWithTopValue jit emitter
        emitPopActiveExceptionHandlersInline emitter
        emitter.ReturnPatches.Add(emitJumpInline emitter)

/// Site 0 of a suspendable function, at the end of the normal entry: parameters are
/// bound and declarations hoisted, the body has not run. Create the activation, save
/// the frame, and return what the runtime makes of it (the generator object). The
/// body that follows is only ever entered through the resume entry.
and private emitSuspendStartSite (jit: JitCompiler) (emitter: ThreadedEmitter) (suspend: SuspendState) =
    let site = { Handlers = List.rev suspend.HandlerStack; ResumePos = -1 }
    suspend.Sites.Add site
    emitPushRuntimeContextSlotInline emitter CoroLayout.ContextSlot.coroCreate
    emitPushUndefinedInline emitter
    emitPushTempInline emitter coroThisTemp
    emitPushTempInline emitter coroCalleeTemp
    emitPushFunctionObjectInline emitter suspend.ResumeFuncIdx (int64 Js.Value.Tagged.jsUndefined)
    emitCallFromStackInline emitter 3 Plain (ELiteral LUndefined)
    emitStoreTopToTempInline emitter coroActTemp
    emitFlushStackCache emitter
    emitLoadTempToRegInline emitter coroActTemp Reg.RDI
    emitter.Buffer.Emit(X64.movImm64 Reg.RSI (uint64 (Js.Value.Tagged.mkSmi 0)))
    emitter.Buffer.Emit(X64.movImm64 Reg.RDX (uint64 Js.Value.Tagged.jsUndefined))
    emitBuiltinCall3RdiRsiRdx emitter (getBuiltinAddr "coro_save_frame")
    emitPushRuntimeContextSlotInline emitter
        (if suspend.IsAsync then CoroLayout.ContextSlot.asyncStart else CoroLayout.ContextSlot.coroStart)
    emitPushUndefinedInline emitter
    emitPushTempInline emitter coroActTemp
    emitCallFromStackInline emitter 1 Plain (ELiteral LUndefined)
    emitForceMinorGcForStress jit emitter
    // No handler is live in the normal-entry frame.
    emitter.ReturnPatches.Add(emitJumpInline emitter)
    site.ResumePos <- emitter.Buffer.Position
    emitter.StackCacheDepth <- 0
    // The value sent by the first resume is dropped; throw/return on a start-suspended
    // activation never reach the body (the driver completes it without resuming).
    emitForceMinorGcForStress jit emitter

/// Suspend with the operand on top of the eval stack: save the frame (eval stack
/// below the operand, env, rooted locals), leave the frame returning the operand.
/// What follows the call is the resume point: the stub restored the frame, the eval
/// stack is what it was under the operand, the handler records are back. `isDelegate`
/// marks the suspension as one of a `yield*`, whose operand the driver hands to the
/// caller as it is.
and private emitSuspendSave (jit: JitCompiler) (emitter: ThreadedEmitter) (suspend: SuspendState) (kind: int64) =
    let siteIndex = suspend.Sites.Count
    let site = { Handlers = List.rev suspend.HandlerStack; ResumePos = -1 }
    suspend.Sites.Add site
    emitFlushStackCache emitter
    emitSuspendInvariantCheck emitter
    emitter.Buffer.Emit(X64.subImm32 Reg.R13 8)
    emitter.Buffer.Emit(movRegMemDisp8 Reg.RDX Reg.R13 0y)
    emitLoadTempToRegInline emitter coroActTemp Reg.RDI
    emitter.Buffer.Emit(X64.movImm64 Reg.RSI (uint64 (Js.Value.Tagged.mkSmi siteIndex)))
    emitBuiltinCall3RdiRsiRdx emitter (getBuiltinAddr "coro_save_frame")
    emitPushRaxMemoryInline emitter
    if kind <> CoroLayout.kindYield then
        // coro_save_frame recorded an ordinary yield; a smi store needs no barrier.
        emitLoadTempToRegInline emitter coroActTemp Reg.RCX
        emitter.Buffer.Emit(X64.addRegReg Reg.RCX Reg.R14)
        emitter.Buffer.Emit(X64.movImm64 Reg.RDX (uint64 (uint32 (Js.Value.Tagged.mkSmi (int kind)))))
        emitter.Buffer.Emit(movMemDisp32Reg32 Reg.RCX (coroSlotDisp CoroLayout.suspendKind) Reg.RDX)
    emitForceMinorGcForStress jit emitter
    emitPopActiveExceptionHandlersInline emitter
    emitter.ReturnPatches.Add(emitJumpInline emitter)

    site.ResumePos <- emitter.Buffer.Position
    emitter.StackCacheDepth <- 0
    emitForceMinorGcForStress jit emitter

/// Return from the suspendable function with the value on top of the eval stack,
/// from inside an expression: whatever else the expression had on the eval stack is
/// abandoned first. The same completion a `return` statement at this position
/// produces, so enclosing finally blocks (and for-of closes) run.
and private emitReturnTopValueAbandoningEvalStack (jit: JitCompiler) (emitter: ThreadedEmitter) =
    emitFlushStackCache emitter
    emitter.Buffer.Emit(movRegMemDisp8 Reg.RAX Reg.R13 -8y)
    emitter.Buffer.Emit(movRegMemDisp8 Reg.R13 Reg.RBP (int8 valueStackBaseDisp))
    emitPushRaxMemoryInline emitter
    emitReturnTopValue jit emitter
    emitter.StackCacheDepth <- 0

/// A yield: the operand is on top of the eval stack. Suspend with it and - at the
/// resume point - deliver the resume request as the value of the yield expression.
/// An `await` in an async function on activations is the same site with kind
/// `kindAwait`: the driver subscribes the activation to the operand and a reaction
/// job delivers Next (the settled value) or Throw (the rejection reason) here.
and private emitSuspendYield (jit: JitCompiler) (emitter: ThreadedEmitter) (kind: int64) (suspend: SuspendState) =
    emitSuspendSave jit emitter suspend kind
    emitLoadTempToRegInline emitter coroActTemp Reg.RAX
    emitter.Buffer.Emit(X64.addRegReg Reg.RAX Reg.R14)
    emitter.Buffer.Emit(mov32RegMemDisp32 Reg.RCX Reg.RAX (coroSlotDisp CoroLayout.resumeMode))
    emitter.Buffer.Emit(mov32RegMemDisp32 Reg.RAX Reg.RAX (coroSlotDisp CoroLayout.resumeValue))
    emitPushRaxMemoryInline emitter
    // Next: the sent value is the value of the yield expression.
    emitter.Buffer.Emit(X64.cmpImm32 Reg.RCX (int32 (Js.Value.Tagged.mkSmi (int CoroLayout.modeNext))))
    emitter.Buffer.Emit(X64.jeRel32 0)
    let nextPatch = emitter.Buffer.Position - 4
    emitter.Buffer.Emit(X64.cmpImm32 Reg.RCX (int32 (Js.Value.Tagged.mkSmi (int CoroLayout.modeThrow))))
    emitter.Buffer.Emit(X64.jneRel32 0)
    let returnPatch = emitter.Buffer.Position - 4
    // Throw: raise it here, so the re-pushed handlers run the generator's own
    // catch/finally. The frame was entered through the driver's protected call,
    // whose handler record is below all of these, so this does not return.
    emitThreadedCall emitter (getSemanticThrowWord jit)
    emitI32 emitter 0
    emitter.Buffer.Emit([| 0x0Fuy; 0x0Buy |])  // ud2
    // Return: the same completion a `return` statement at this position produces.
    patchRel32 emitter.Buffer returnPatch emitter.Buffer.Position
    emitReturnTopValueAbandoningEvalStack jit emitter
    patchRel32 emitter.Buffer nextPatch emitter.Buffer.Position

/// `yield* operand` (docs/SUSPENSION-DESIGN.md, stage S3); the operand is on top of
/// the eval stack. `delegateBegin` turns it into a delegate record (a rooted frame
/// temp, so it is in every saved frame). Then, until the inner iterator is done:
/// `delegateStep` forwards the pending resume request (next / throw / return and its
/// value, read from the activation) to the inner iterator and reports in the record
/// what to do with the result -
///   yield:  suspend with the inner result object; the resume request is not
///           delivered here but forwarded by the next step (raw delivery);
///   done:   the result's value is the value of the `yield*` expression;
///   return: a `return` request finished the inner iterator: return that value
///           from here, through the enclosing finally blocks.
/// What forwarding means for each request is entirely the runtime's business.
and private emitYieldDelegate (jit: JitCompiler) (emitter: ThreadedEmitter) (suspend: SuspendState) =
    let recordTemp = sprintf "$b4$delegate%d" emitter.Buffer.Position
    let argTemp = sprintf "$b4$delegateArg%d" emitter.Buffer.Position
    emitStoreTopToTempInline emitter argTemp
    emitPushRuntimeContextSlotInline emitter CoroLayout.ContextSlot.delegateBegin
    emitPushUndefinedInline emitter
    emitPushTempInline emitter argTemp
    emitCallFromStackInline emitter 1 Plain (ELiteral LUndefined)
    emitStoreTopToTempInline emitter recordTemp
    emitFlushStackCache emitter
    let loopPos = emitter.Buffer.Position
    emitPushRuntimeContextSlotInline emitter CoroLayout.ContextSlot.delegateStep
    emitPushUndefinedInline emitter
    emitPushTempInline emitter recordTemp
    emitPushTempInline emitter coroActTemp
    emitCallFromStackInline emitter 2 Plain (ELiteral LUndefined)
    emitFlushStackCache emitter
    let emitLoadStatusToRcx () =
        emitLoadTempToRegInline emitter recordTemp Reg.RCX
        emitter.Buffer.Emit(X64.addRegReg Reg.RCX Reg.R14)
        emitter.Buffer.Emit(mov32RegMemDisp32 Reg.RCX Reg.RCX (coroSlotDisp CoroLayout.Delegate.status))
    emitLoadStatusToRcx ()
    emitter.Buffer.Emit(X64.cmpImm32 Reg.RCX (int32 (Js.Value.Tagged.mkSmi (int CoroLayout.Delegate.statusYield))))
    emitter.Buffer.Emit(X64.jneRel32 0)
    let finishedPatch = emitter.Buffer.Position - 4
    emitSuspendSave jit emitter suspend CoroLayout.kindYieldDelegate
    let backPatch = emitJumpInline emitter
    patchRel32FromAfterOperand emitter backPatch loopPos
    patchRel32 emitter.Buffer finishedPatch emitter.Buffer.Position
    emitter.StackCacheDepth <- 0
    emitter.Buffer.Emit(X64.cmpImm32 Reg.RCX (int32 (Js.Value.Tagged.mkSmi (int CoroLayout.Delegate.statusReturn))))
    emitter.Buffer.Emit(X64.jneRel32 0)
    let donePatch = emitter.Buffer.Position - 4
    emitReturnTopValueAbandoningEvalStack jit emitter
    patchRel32 emitter.Buffer donePatch emitter.Buffer.Position

and private emitExpr (jit: JitCompiler) (emitter: ThreadedEmitter) (expr: Expr) =
    match emitter.EmitStats with
    | None -> emitExprBody jit emitter expr
    | Some _ ->
        withEmitNode emitter (exprEmitNodeKind expr) (fun () ->
            emitExprBody jit emitter expr)

and private emitTypeofOperandValue (jit: JitCompiler) (emitter: ThreadedEmitter) (inner: Expr) =
    match inner with
    | EVar name ->
        match bindingRef emitter name with
        | Global ->
            if globalICEnabled() then
                let icSlotAddr = getOrAllocGlobalICSlot name
                emitThreadedCall emitter (getGlobalBindingTypeofReadICWord jit)
                emitI32 emitter (getNameSymbol name)
                emitI64 emitter icSlotAddr
            else
                withStackCacheSuppressed emitter (fun () -> emitPushGlobalThisInline emitter)
                emitThreadedCall emitter (getSemanticNamedReadWord jit)
                emitI32 emitter (getNameSymbol name)
        | _ ->
            emitExpr jit emitter inner
    | _ ->
        emitExpr jit emitter inner

and private emitExprBody (jit: JitCompiler) (emitter: ThreadedEmitter) (expr: Expr) =
    let traceExpr =
        (emitter.TraceExec || emitter.TraceSiteMarkers) &&
        baselineV4TraceExprFtMatches (emitter.FunctionIndex |> Option.defaultValue -1) &&
        match emitter.CurrentTraceStmtSite with
        | Some site -> baselineV4TraceExprStmtSiteMatches site
        | None -> false
    if traceExpr then
        if emitter.TraceExec then
            emitTracePositionInlineDetail emitter 20L (Some(fun () -> sprintf "%A" expr))
        elif emitter.TraceSiteMarkers then
            emitExprSiteMarkerInline emitter 20L (markerExprDetail expr)
    match expr with
    | ELiteral lit ->
        match lit, taggedLiteralBits lit with
        | LUndefined, _ -> emitPushUndefinedInline emitter
        | _, Some bits -> emitPushBits jit emitter bits
        | LString s, None -> emitPushBits jit emitter (getInternedStringBits s)
        | LNumber n, None ->
            emitThreadedCall emitter (getPushNumberWord jit)
            emitI64 emitter (BitConverter.DoubleToInt64Bits n)
        | _, None ->
            emitThreadedCall emitter (getSemanticFunctionWord jit)
            emitI32 emitter (match lit with | LString s -> stableNameId s | LBigInt s -> stableNameId s | LNumber _ -> 0 | _ -> 0)
    | EVar name ->
        emitLoadNameInline jit emitter name
    | ESequence items ->
        match items with
        | [] -> emitPushUndefinedInline emitter
        | _ ->
            let leading, last = items |> List.rev |> fun xs -> List.rev xs.Tail, xs.Head
            for item in leading do
                emitExpr jit emitter item
                emitDropInline emitter
            emitExpr jit emitter last
    | EThis ->
        match emitter.Suspend with
        | Some _ ->
            // The caller-pushed `this` at [rbp+16] is not a GC root, and a resumed
            // frame got it from the driver's call: after a collection in this frame
            // it can point at the object's old location. The rooted temp captured at
            // the normal entry is saved and restored with the frame and is current.
            emitPushTempInline emitter coroThisTemp
        | None ->
            emitPushThisInline emitter
    | EGlobalThis ->
        emitPushGlobalThisInline emitter
    | EObject props ->
        let staticDescriptor =
            if System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_NO_STATIC_OBJ") = "1" then None
            else tryCreateStaticObjectLiteralDescriptor emitter.ShapeRegistry props
        match staticDescriptor with
        | Some descriptorAddr ->
            for _, value in props do
                withStackCacheSuppressed emitter (fun () -> emitExpr jit emitter value)
            emitObjectLiteralStaticInline emitter descriptorAddr
        | None ->
            emitThreadedCall emitter (getSemanticObjectWord jit)
            for (key, value) in props do
                emitDupInline emitter
                match key with
                | Named name when baselineV4MonoICEnabled () ->
                    let icSlotAddr = allocNamedWriteICSlot name
                    withStackCacheSuppressed emitter (fun () -> emitExpr jit emitter value)
                    emitThreadedCall emitter (getSemanticNamedWriteICWord jit)
                    emitI32 emitter (propertyKeyOperand key)
                    emitI64 emitter icSlotAddr
                | Named _ ->
                    withStackCacheSuppressed emitter (fun () -> emitExpr jit emitter value)
                    emitThreadedCall emitter (getSemanticNamedWriteWord jit)
                    emitI32 emitter (propertyKeyOperand key)
                | Computed((ELiteral(LString _)) as keyExpr) ->
                    withStackCacheSuppressed emitter (fun () -> emitExpr jit emitter keyExpr)
                    withStackCacheSuppressed emitter (fun () -> emitExpr jit emitter value)
                    emitComputedWriteInline jit emitter key
                | Computed keyExpr ->
                    withStackCacheSuppressed emitter (fun () -> emitExpr jit emitter keyExpr)
                    withStackCacheSuppressed emitter (fun () -> emitExpr jit emitter value)
                    emitComputedWriteInline jit emitter key
                | _ ->
                    withStackCacheSuppressed emitter (fun () -> emitPushBits jit emitter (propertyKeyBits key))
                    withStackCacheSuppressed emitter (fun () -> emitExpr jit emitter value)
                    emitThreadedCall emitter (getSemanticWriteWord jit)
                    emitI32 emitter (propertyKeyOperand key)
                emitDropInline emitter
    | EArray items ->
        for item in items do
            withStackCacheSuppressed emitter (fun () -> emitExpr jit emitter item)
        emitCreateArrayFromStackInline emitter items.Length
    | EFunction fn ->
        emitFunctionExpressionObject jit emitter fn true
    | ERead(baseExpr, key, isOptional) ->
        if (not isOptional) && tryEmitRestFrameReadInline emitter baseExpr key then
            ()
        else
            withStackCacheSuppressed emitter (fun () -> emitExpr jit emitter baseExpr)
            match key with
            | Named name when baselineV4MonoICEnabled () ->
                let icSlotAddr = allocNamedReadICSlot name
                emitNamedReadIC jit emitter (propertyKeyOperand key) icSlotAddr
            | Named _ ->
                emitThreadedCall emitter (getSemanticNamedReadWord jit)
                emitI32 emitter (propertyKeyOperand key)
            | Computed(ELiteral(LString name)) when baselineV4MonoICEnabled () ->
                let icSlotAddr = allocNamedReadICSlot name
                emitNamedReadIC jit emitter (getNameSymbol name) icSlotAddr
            | Computed(ELiteral(LString name)) ->
                emitThreadedCall emitter (getSemanticNamedReadWord jit)
                emitI32 emitter (getNameSymbol name)
            | Computed keyExpr ->
                withStackCacheSuppressed emitter (fun () -> emitExpr jit emitter keyExpr)
                emitComputedReadInline jit emitter key
            | _ ->
                withStackCacheSuppressed emitter (fun () -> emitPushBits jit emitter (propertyKeyBits key))
                emitComputedReadInline jit emitter key
    | EWrite(baseExpr, key, value, _isStrict) ->
        withStackCacheSuppressed emitter (fun () -> emitExpr jit emitter baseExpr)
        match key with
        | Computed((ELiteral(LString _)) as keyExpr) -> withStackCacheSuppressed emitter (fun () -> emitExpr jit emitter keyExpr)
        | Computed keyExpr -> withStackCacheSuppressed emitter (fun () -> emitExpr jit emitter keyExpr)
        | Named _ -> ()
        | _ -> withStackCacheSuppressed emitter (fun () -> emitPushBits jit emitter (propertyKeyBits key))
        withStackCacheSuppressed emitter (fun () -> emitExpr jit emitter value)
        match key with
        | Computed _ ->
            emitComputedWriteInline jit emitter key
        | Named name when baselineV4MonoICEnabled () ->
            let icSlotAddr = allocNamedWriteICSlot name
            emitThreadedCall emitter (getSemanticNamedWriteICWord jit)
            emitI32 emitter (propertyKeyOperand key)
            emitI64 emitter icSlotAddr
        | Named _ ->
            emitThreadedCall emitter (getSemanticNamedWriteWord jit)
            emitI32 emitter (propertyKeyOperand key)
        | _ ->
            emitThreadedCall emitter (getSemanticWriteWord jit)
            emitI32 emitter (propertyKeyOperand key)
    | EDelete(baseExpr, key) ->
        withStackCacheSuppressed emitter (fun () -> emitExpr jit emitter baseExpr)
        match key with
        | Computed keyExpr -> withStackCacheSuppressed emitter (fun () -> emitExpr jit emitter keyExpr)
        | _ -> withStackCacheSuppressed emitter (fun () -> emitPushBits jit emitter (propertyKeyBits key))
        emitThreadedCall emitter (getPropertyDeleteKeyWord jit)
    | ECall(EVar "__forceMinorGC", _, [], Plain, _isOptional)
    | ECall(ERead(EGlobalThis, Named "__forceMinorGC", false), _, [], _, _isOptional) ->
        emitThreadedCall emitter (getForceMinorGcWord jit)
    | ECall(ERead(baseExpr, key, false), Some _, args, Method, _isOptional) ->
        withStackCacheSuppressed emitter (fun () -> emitExpr jit emitter baseExpr)
        let methodTraceSite = emitTraceMethodCallIfNeeded emitter key baseExpr args.Length
        let mutable methodNameSymbolForTrace = 0
        match key with
        | Named name when baselineV4MonoICEnabled () ->
            let icSlotAddr = allocNamedReadICSlot name
            let nameSymbol = propertyKeyOperand key
            methodNameSymbolForTrace <- nameSymbol
            emitMethodNamedReadICInline emitter nameSymbol icSlotAddr
            emitTraceMethodValueAfterReadIfNeeded emitter methodTraceSite nameSymbol
        | Named _ ->
            let nameSymbol = propertyKeyOperand key
            methodNameSymbolForTrace <- nameSymbol
            emitMethodNamedReadInline emitter nameSymbol
            emitTraceMethodValueAfterReadIfNeeded emitter methodTraceSite nameSymbol
        | Computed(ELiteral(LString name)) when baselineV4MonoICEnabled () ->
            let icSlotAddr = allocNamedReadICSlot name
            let nameSymbol = getNameSymbol name
            methodNameSymbolForTrace <- nameSymbol
            emitMethodNamedReadICInline emitter nameSymbol icSlotAddr
            emitTraceMethodValueAfterReadIfNeeded emitter methodTraceSite nameSymbol
        | Computed(ELiteral(LString name)) ->
            let nameSymbol = getNameSymbol name
            methodNameSymbolForTrace <- nameSymbol
            emitMethodNamedReadInline emitter nameSymbol
            emitTraceMethodValueAfterReadIfNeeded emitter methodTraceSite nameSymbol
        | Computed keyExpr ->
            withStackCacheSuppressed emitter (fun () -> emitExpr jit emitter keyExpr)
            emitMethodValueReadInline emitter
        | _ ->
            withStackCacheSuppressed emitter (fun () -> emitPushBits jit emitter (propertyKeyBits key))
            emitMethodValueReadInline emitter
        for arg in args do
            withStackCacheSuppressed emitter (fun () -> emitExpr jit emitter arg)
        emitTraceMethodValueBeforeCallIfNeeded emitter methodTraceSite methodNameSymbolForTrace args.Length
        emitCallFromStackInline emitter args.Length Method (ERead(baseExpr, key, false))
    | ECall(target, thisArg, args, kind, _isOptional) ->
        match target with
        | EFunction fn ->
            withStackCacheSuppressed emitter (fun () -> emitFunctionExpressionObject jit emitter fn false)
        | ERead(EGlobalThis, Named name, false) ->
            emitGlobalBindingReadInline jit emitter name
        | _ -> withStackCacheSuppressed emitter (fun () -> emitExpr jit emitter target)
        match thisArg with
        | Some thisExpr ->
            withStackCacheSuppressed emitter (fun () -> emitExpr jit emitter thisExpr)
            for arg in args do
                withStackCacheSuppressed emitter (fun () -> emitExpr jit emitter arg)
            emitCallFromStackInline emitter args.Length kind target
        | None ->
            for arg in args do
                withStackCacheSuppressed emitter (fun () -> emitExpr jit emitter arg)
            emitCallNoThisFromStackInline emitter args.Length kind target
    | EBuiltinCall(name, args) ->
        match args with
        | [] ->
            emitNullaryBuiltinInline emitter name
        | [arg] ->
            emitExpr jit emitter arg
            emitUnaryBuiltinInline emitter name
        | [left; right] ->
            emitExpr jit emitter left
            emitExpr jit emitter right
            emitBinaryBuiltinInline emitter name false false
        | _ ->
            failwithf "BaselineV4: builtin access supports up to 2 arguments for '%s' (%d provided)" name args.Length
    | EUnary(Js.Lang.Ast.Neg, inner) ->
        emitPushBits jit emitter (int64 (Js.Value.Tagged.mkSmi 0))
        emitExpr jit emitter inner
        emitBinaryBuiltinInline emitter "js_sub_slow_runtime" false false
    | EUnary(Js.Lang.Ast.Pos, inner) ->
        emitExpr jit emitter inner
        emitUnaryBuiltinInline emitter "to_number_runtime"
    | EUnary(Js.Lang.Ast.Void, inner) ->
        emitExpr jit emitter inner
        emitDropPushUndefinedInline emitter
    | EUnary(Js.Lang.Ast.TypeOf, inner) ->
        emitTypeofOperandValue jit emitter inner
        emitThreadedCall emitter (getTypeofWord jit)
    | EUnary(op, inner) ->
        match tryGetUnaryBuiltinSpec op with
        | Some builtinName ->
            emitExpr jit emitter inner
            emitUnaryBuiltinInline emitter builtinName
        | None ->
            withStackCacheSuppressed emitter (fun () -> emitExpr jit emitter inner)
            match tryGetUnaryWordForOp jit op with
            | Some word -> emitThreadedCall emitter word
            | None ->
                emitThreadedCall emitter (getSemanticUnaryWord jit)
                emitI32 emitter (unaryOpcode op)
    | EBinary(Js.Lang.Ast.And, a, b) ->
        withStackCacheSuppressed emitter (fun () -> emitExpr jit emitter a)
        let falsePatch = emitAndKeepFalseInline emitter
        withStackCacheSuppressed emitter (fun () -> emitExpr jit emitter b)
        patchRel32FromAfterOperand emitter falsePatch emitter.Buffer.Position
    | EBinary(Js.Lang.Ast.Or, a, b) ->
        withStackCacheSuppressed emitter (fun () -> emitExpr jit emitter a)
        let keepLeftPatch = emitOrKeepTrueInline emitter
        withStackCacheSuppressed emitter (fun () -> emitExpr jit emitter b)
        patchRel32FromAfterOperand emitter keepLeftPatch emitter.Buffer.Position
    | EBinary(Js.Lang.Ast.NullCoalesce, a, b) ->
        withStackCacheSuppressed emitter (fun () -> emitExpr jit emitter a)
        let keepLeftPatch = emitNullishKeepInline emitter
        withStackCacheSuppressed emitter (fun () -> emitExpr jit emitter b)
        patchRel32FromAfterOperand emitter keepLeftPatch emitter.Buffer.Position
    | TypeofLiteralCompare(inner, expectedCode, invertBool) ->
        emitTypeofOperandValue jit emitter inner
        emitTypeofCompareInline emitter expectedCode invertBool
    | StrictImmediateCompare(inner, bits, invertBool) ->
        emitExpr jit emitter inner
        emitStrictImmediateCompareInline emitter bits invertBool
    | EBinary(Js.Lang.Ast.Add, a, b) ->
        emitExpr jit emitter a
        emitExpr jit emitter b
        emitAddInline emitter
    | EBinary(op, a, b) ->
        match tryGetBinaryBuiltinSpec op with
        | Some(builtinName, invertBool, swapOperands) ->
            emitExpr jit emitter a
            emitExpr jit emitter b
            emitBinaryBuiltinInline emitter builtinName invertBool swapOperands
        | None ->
            withStackCacheSuppressed emitter (fun () -> emitExpr jit emitter a)
            withStackCacheSuppressed emitter (fun () -> emitExpr jit emitter b)
            match tryGetBinaryWordForOp jit op with
            | Some word -> emitThreadedCall emitter word
            | None ->
                emitThreadedCall emitter (getSemanticBinaryFallbackWord jit)
                emitI32 emitter (binaryOpcode op)
    | EConditional(cond, thn, els) ->
        let elsePatches =
            match cond with
            | EBinary(Js.Lang.Ast.And, a, b) ->
                emitExpr jit emitter a
                let leftFalse = emitJumpIfFalseInline emitter
                emitExpr jit emitter b
                let rightFalse = emitJumpIfFalseInline emitter
                leftFalse @ rightFalse
            | EBinary(Js.Lang.Ast.Or, a, b) ->
                emitExpr jit emitter a
                let evalRightPatches = emitJumpIfFalseInline emitter
                let thenPatch = emitJumpInline emitter
                let rightPos = emitter.Buffer.Position
                patchRel32Operands emitter evalRightPatches rightPos
                emitExpr jit emitter b
                let rightFalse = emitJumpIfFalseInline emitter
                patchRel32FromAfterOperand emitter thenPatch emitter.Buffer.Position
                rightFalse
            | _ ->
                emitExpr jit emitter cond
                emitJumpIfFalseInline emitter
        emitExpr jit emitter thn
        let endPatch = emitJumpInline emitter
        let elsePos = emitter.Buffer.Position
        patchRel32Operands emitter elsePatches elsePos
        emitExpr jit emitter els
        emitFlushStackCache emitter
        patchRel32FromAfterOperand emitter endPatch emitter.Buffer.Position
    | EAssign(EVar name, value) ->
        emitExpr jit emitter value
        emitStoreLocalInline emitter name
        emitGlobalNamedStoreIfNeeded jit emitter name
    | EAssign(ERead(baseExpr, key, _), value) ->
        emitExpr jit emitter baseExpr
        match key with
        | Computed((ELiteral(LString _)) as keyExpr) -> emitExpr jit emitter keyExpr
        | Computed keyExpr -> emitExpr jit emitter keyExpr
        | Named _ -> ()
        | _ -> emitPushBits jit emitter (propertyKeyBits key)
        emitExpr jit emitter value
        match key with
        | Computed _ ->
            emitComputedWriteInline jit emitter key
        | Named name when baselineV4MonoICEnabled () ->
            let icSlotAddr = allocNamedWriteICSlot name
            emitThreadedCall emitter (getSemanticNamedWriteICWord jit)
            emitI32 emitter (propertyKeyOperand key)
            emitI64 emitter icSlotAddr
        | Named _ ->
            emitThreadedCall emitter (getSemanticNamedWriteWord jit)
            emitI32 emitter (propertyKeyOperand key)
        | _ ->
            emitThreadedCall emitter (getSemanticWriteWord jit)
            emitI32 emitter (propertyKeyOperand key)
    | EAssign(lhs, value) ->
        emitExpr jit emitter lhs
        emitExpr jit emitter value
        emitThreadedCall emitter (getSemanticWriteWord jit)
        emitI32 emitter 0
    | EAwait(siteId, inner) ->
        match emitter.Suspend with
        | Some suspend when suspend.IsAsync ->
            emitExpr jit emitter inner
            emitSuspendYield jit emitter CoroLayout.kindAwait suspend
        | _ ->
            emitAwaitOsrInline jit emitter siteId inner
    | EYield(_, operand) ->
        match operand with
        | Some inner -> emitExpr jit emitter inner
        | None -> emitPushUndefinedInline emitter
        // Outside a suspendable function (which the parser does not produce) a
        // yield is just its operand, as before.
        emitter.Suspend |> Option.iter (emitSuspendYield jit emitter CoroLayout.kindYield)
    | EYieldStar(_, inner) ->
        emitExpr jit emitter inner
        // Outside a suspendable function (which the parser does not produce) there
        // is nothing to delegate from; the operand is the value, like a bare yield.
        emitter.Suspend |> Option.iter (emitYieldDelegate jit emitter)
    | ETypeOf inner ->
        emitTypeofOperandValue jit emitter inner
        emitThreadedCall emitter (getTypeofWord jit)
    | EInstanceOf(a, b) ->
        emitExpr jit emitter a
        emitExpr jit emitter b
        emitBinaryBuiltinInline emitter "js_instanceof" false false
    | EIn(a, b) ->
        emitExpr jit emitter a
        emitExpr jit emitter b
        emitBinaryBuiltinInline emitter "js_in" false false
    | _ ->
        emitUnsupported jit emitter
    if traceExpr then
        if emitter.TraceExec then
            emitTracePositionInlineDetail emitter 21L (Some(fun () -> sprintf "%A" expr))
        elif emitter.TraceSiteMarkers then
            emitExprSiteMarkerInline emitter 21L "ExprDone"

/// After a finally body (or a for-of close): continue the completion recorded in
/// `s`. Emitted outside the scope of `s`, so each re-issued exit passes through the
/// next enclosing finally in turn. Every non-normal arm ends in a jump or a throw,
/// so RAX still holds the kind on each fall-through.
and private emitFinallyDispatch (jit: JitCompiler) (emitter: ThreadedEmitter) (s: FinallyScope) =
    emitFlushStackCache emitter
    emitLoadTempToRegInline emitter s.KindTemp Reg.RAX
    let emitArm kind (emitBody: unit -> unit) =
        emitter.Buffer.Emit(X64.cmpImm32 Reg.RAX (int32 (Js.Value.Tagged.mkSmi kind)))
        emitter.Buffer.Emit(X64.jneRel32 0)
        let skipPatch = emitter.Buffer.Position - 4
        emitBody ()
        emitFlushStackCache emitter
        patchRel32 emitter.Buffer skipPatch emitter.Buffer.Position
    emitter.Buffer.Emit(X64.cmpImm32 Reg.RAX (int32 (Js.Value.Tagged.mkSmi finallyKindNormal)))
    emitter.Buffer.Emit(X64.jeRel32 0)
    let normalPatch = emitter.Buffer.Position - 4
    if s.HasReturn then
        emitArm finallyKindReturn (fun () ->
            emitPushTempInline emitter s.ValueTemp
            emitReturnTopValue jit emitter)
    s.JumpExits
    |> Seq.iteri (fun index target ->
        emitArm (finallyKindFirstJump + index) (fun () -> emitJumpToTargetInline emitter target))
    // Whatever is left is the throw completion: rethrow to the enclosing handler.
    emitPushTempInline emitter s.ValueTemp
    emitThreadedCall emitter (getSemanticThrowWord jit)
    emitI32 emitter 0
    emitDropInline emitter
    emitFlushStackCache emitter
    patchRel32 emitter.Buffer normalPatch emitter.Buffer.Position

/// `for (target of source) body` (docs/SUSPENSION-DESIGN.md, stage S3).
///
/// `forofOpen(source)` answers with either an array or an iterator record; the
/// runtime alone decides which (an array whose iteration is unobservable comes back
/// as itself). The emitted loop tells them apart by heap tag, never by anything
/// about the source expression:
///   - an array is indexed in place, with tag, length and element re-read on every
///     iteration, so growing or shrinking the array inside the loop is seen (an
///     array relocated by growing is followed through its forwarding header);
///   - anything else - a record, a hole in an array - asks `forofNext(record,
///     index)`, which returns the next value or the done sentinel.
///
/// Closing. The loop is the protected region of a completion scope (the S1 finally
/// machinery) whose "finally body" is the close: `break`, `return`, a labeled
/// `continue` to an outer loop and a throw all record their completion and arrive
/// at one place, `forofClose` runs when the iterator was not exhausted, and the
/// dispatch re-issues the completion outwards - through user finally blocks and
/// enclosing for-of loops alike. A generator's injected return/throw is such a
/// completion too. For a throw completion whatever `return()` does or throws is
/// discarded and the original exception continues.
///
/// The record and the index are frame temps; in a suspendable function both are
/// rooted and so are part of every saved frame.
and private emitForOf
    (jit: JitCompiler)
    (emitter: ThreadedEmitter)
    (init: Stmt option)
    (targetName: string)
    (source: Expr)
    (body: Stmt list) =
    let buf = emitter.Buffer
    let suffix = buf.Position
    let iterTemp = sprintf "$b4$iter%d" suffix
    let idxTemp = sprintf "$b4$iterIdx%d" suffix
    let sourceTemp = sprintf "$b4$forOfSource%d" suffix
    let outerDepth = emitter.ActiveExceptionHandlers
    // `break` leaves the protected region (depth outside the handler); `continue`
    // stays inside it.
    let loopCtrl: LoopControl =
        { BreakTarget = makeJumpTarget emitter
          ContinueTarget = { Patches = ResizeArray(); HandlerDepth = outerDepth + 1 } }
    let restoreLabel = bindPendingLabel emitter loopCtrl.BreakTarget (Some loopCtrl.ContinueTarget)

    emitExpr jit emitter source
    emitStoreTopToTempInline emitter sourceTemp
    emitPushRuntimeContextSlotInline emitter CoroLayout.ContextSlot.forofOpen
    emitPushUndefinedInline emitter
    emitPushTempInline emitter sourceTemp
    emitCallFromStackInline emitter 1 Plain (ELiteral LUndefined)
    emitStoreTopToTempInline emitter iterTemp
    emitFlushStackCache emitter
    buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkSmi 0)))
    emitStoreRawToTempInline emitter idxTemp Reg.RAX

    let outerFinallyStack = emitter.FinallyStack
    let scope = makeFinallyScope emitter
    let outerHandlerStack = emitter.Suspend |> Option.map (fun suspend -> suspend.HandlerStack)
    let setLiveHandlers (live: HandlerRecordInfo list) =
        match emitter.Suspend, outerHandlerStack with
        | Some suspend, Some outer -> suspend.HandlerStack <- live @ outer
        | _ -> ()
    let handlerInfo = { RestoreStubPos = -1; TargetPos = -1 }
    let restoreStubPatch, catchTargetPatch = emitPushExceptionHandlerInline emitter
    emitter.ActiveExceptionHandlers <- outerDepth + 1
    setLiveHandlers [ handlerInfo ]
    emitter.FinallyStack <- scope :: outerFinallyStack
    emitter.LoopStack <- loopCtrl :: emitter.LoopStack
    emitter.BreakStack <- loopCtrl.BreakTarget :: emitter.BreakStack

    // -- loop head: the next value onto the eval stack, or leave.
    emitFlushStackCache emitter
    let loopPos = buf.Position
    emitTracePositionInline emitter 12L
    emitFlushStackCache emitter
    let iterDisp = localRootDisp emitter iterTemp
    buf.Emit(mov32RegMemDisp32 Reg.RSI Reg.RBP iterDisp)
    buf.Emit(X64.addRegReg Reg.RSI Reg.R14)
    buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.RSI 0)                 // header
    buf.Emit(X64.movRegReg Reg.RDX Reg.RCX)
    buf.Emit(andImm32 Reg.RDX 0xFF)
    buf.Emit(X64.cmpImm32 Reg.RDX (int32 Js.Value.Tagged.HeapTag.Array))
    buf.Emit(X64.jeRel32 0)
    let isArrayPatch = buf.Position - 4
    // An array that outgrew its storage leaves a forwarding header (tag 7, new
    // reference at +4) behind, and references to the old place stay valid. Follow it
    // once and keep the new reference, so the loop indexes the live array.
    buf.Emit(X64.cmpImm32 Reg.RDX 7)
    buf.Emit(X64.jneRel32 0)
    let notArrayPatch = buf.Position - 4
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.RSI 4)
    buf.Emit(movMemDisp32Reg Reg.RBP iterDisp Reg.RAX)
    buf.Emit(X64.jmpRel32 0)
    patchRel32 buf (buf.Position - 4) loopPos
    patchRel32 buf isArrayPatch buf.Position
    buf.Emit(X64.shrImm Reg.RCX 16)                               // small length, or the large sentinel
    buf.Emit(X64.cmpImm32 Reg.RCX (int32 Js.QuoteLang.TypedPtr.Offsets.LargeArrayLengthSentinel))
    buf.Emit(X64.jeRel32 0)
    let largePatch = buf.Position - 4
    buf.Emit(X64.addImm32 Reg.RSI (int32 Js.QuoteLang.TypedPtr.Offsets.ArrayData))
    buf.Emit(X64.jmpRel32 0)
    let haveLengthPatch = buf.Position - 4
    patchRel32 buf largePatch buf.Position
    buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.RSI (int32 Js.QuoteLang.TypedPtr.Offsets.LargeArrayLength))
    buf.Emit(X64.addImm32 Reg.RSI (int32 Js.QuoteLang.TypedPtr.Offsets.LargeArrayData))
    patchRel32 buf haveLengthPatch buf.Position
    // RCX = length, RSI = address of element 0.
    emitLoadTempToRegInline emitter idxTemp Reg.RAX
    buf.Emit(X64.sarImm Reg.RAX 3)
    buf.Emit(X64.cmpRegReg Reg.RCX Reg.RAX)
    buf.Emit(X64.jleRel32 0)
    let arrayDonePatch = buf.Position - 4
    buf.Emit(movReg32MemSibDisp8 Reg.RAX Reg.RSI Reg.RAX 4 0y)
    buf.Emit(X64.cmpImm32 Reg.RAX 7)                              // hole
    buf.Emit(X64.jeRel32 0)
    let holePatch = buf.Position - 4
    emitPushRaxMemoryInline emitter
    buf.Emit(X64.jmpRel32 0)
    let haveValuePatch = buf.Position - 4
    // Not indexable inline: ask the runtime.
    patchRel32 buf notArrayPatch buf.Position
    patchRel32 buf holePatch buf.Position
    emitter.StackCacheDepth <- 0
    emitPushRuntimeContextSlotInline emitter CoroLayout.ContextSlot.forofNext
    emitPushUndefinedInline emitter
    emitPushTempInline emitter iterTemp
    emitFlushStackCache emitter
    emitLoadTempToRegInline emitter idxTemp Reg.RAX
    emitPushRaxMemoryInline emitter
    emitCallFromStackInline emitter 2 Plain (ELiteral LUndefined)
    emitFlushStackCache emitter
    buf.Emit(movReg32MemDisp8 Reg.RAX Reg.R13 -8y)
    buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.R14 (runtimeContextSlotDisp CoroLayout.ContextSlot.forofDone))
    buf.Emit(X64.cmpRegReg Reg.RAX Reg.RCX)
    buf.Emit(X64.jneRel32 0)
    let slowValuePatch = buf.Position - 4
    buf.Emit(X64.subImm32 Reg.R13 8)
    patchRel32 buf arrayDonePatch buf.Position
    // Exhausted: a normal completion; nothing to close.
    emitter.StackCacheDepth <- 0
    emitEnterFinallyInline emitter scope finallyKindNormal
    // The value is on the eval stack (in memory).
    patchRel32 buf haveValuePatch buf.Position
    patchRel32 buf slowValuePatch buf.Position
    emitter.StackCacheDepth <- 0
    emitLoadTempToRegInline emitter idxTemp Reg.RAX
    buf.Emit(X64.addImm32 Reg.RAX 8)
    emitStoreRawToTempInline emitter idxTemp Reg.RAX
    emitStoreLocalAndDropInline jit emitter targetName

    for stmt in body do emitStmt jit emitter stmt
    let continuePos = buf.Position
    patchJumpTarget emitter loopCtrl.ContinueTarget continuePos
    emitTracePositionInline emitter 10L
    if loopNeedsCapturedLexicalClone emitter init then
        emitCloneEnvInline emitter
    let backPatch = emitJumpInline emitter
    patchRel32FromAfterOperand emitter backPatch loopPos
    emitter.LoopStack <- List.tail emitter.LoopStack
    emitter.BreakStack <- List.tail emitter.BreakStack
    emitter.ActiveExceptionHandlers <- outerDepth
    setLiveHandlers []
    emitter.FinallyStack <- outerFinallyStack

    // -- an exception left the loop: record the throw completion.
    let restoreStubPos = buf.Position
    patchRel32 buf restoreStubPatch restoreStubPos
    handlerInfo.RestoreStubPos <- restoreStubPos
    emitB4CatchRestoreStub buf
    patchRel32 buf catchTargetPatch buf.Position
    handlerInfo.TargetPos <- buf.Position
    buf.Emit(X64.addImm32 Reg.RSP 64)
    emitRspCheckSave buf
    emitValueStackAtBaseCheck buf
    emitter.StackCacheDepth <- 0
    emitStoreTaggedRegToTempInline emitter scope.ValueTemp Reg.RAX
    buf.Emit(X64.movImm64 Reg.RDX (uint64 (Js.Value.Tagged.mkSmi finallyKindThrow)))
    emitStoreTaggedRegToTempInline emitter scope.KindTemp Reg.RDX

    // -- the close, entered by every completion of the loop.
    emitFlushStackCache emitter
    patchRel32Operands emitter (List.ofSeq scope.EntryPatches) buf.Position
    emitValueStackAtBaseCheck buf
    emitLoadTempToRegInline emitter scope.KindTemp Reg.RAX
    buf.Emit(X64.cmpImm32 Reg.RAX (int32 (Js.Value.Tagged.mkSmi finallyKindNormal)))
    buf.Emit(X64.jeRel32 0)
    let nothingToClosePatch = buf.Position - 4
    // An array that is still in place has no iterator to close.
    buf.Emit(mov32RegMemDisp32 Reg.RSI Reg.RBP iterDisp)
    buf.Emit(X64.addRegReg Reg.RSI Reg.R14)
    buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.RSI 0)
    buf.Emit(andImm32 Reg.RCX 0xFF)
    buf.Emit(X64.cmpImm32 Reg.RCX (int32 Js.Value.Tagged.HeapTag.Array))
    buf.Emit(X64.jeRel32 0)
    let arrayNoClosePatch = buf.Position - 4
    let emitCloseCall (isThrow: bool) =
        emitPushRuntimeContextSlotInline emitter CoroLayout.ContextSlot.forofClose
        emitPushUndefinedInline emitter
        emitPushTempInline emitter iterTemp
        emitPushBits jit emitter (int64 (Js.Value.Tagged.mkBool isThrow))
        emitCallFromStackInline emitter 2 Plain (ELiteral LUndefined)
        emitDropInline emitter
        emitFlushStackCache emitter
    buf.Emit(X64.cmpImm32 Reg.RAX (int32 (Js.Value.Tagged.mkSmi finallyKindThrow)))
    buf.Emit(X64.jeRel32 0)
    let throwClosePatch = buf.Position - 4
    // break / return / continue-outer: an exception from `return()` replaces the
    // completion and propagates from here, outside the loop's own handler.
    emitCloseCall false
    buf.Emit(X64.jmpRel32 0)
    let closedPatch = buf.Position - 4
    // throw: close under a handler of its own and discard whatever it throws.
    patchRel32 buf throwClosePatch buf.Position
    emitter.StackCacheDepth <- 0
    let closeStubPatch, closeTargetPatch = emitPushExceptionHandlerInline emitter
    emitter.ActiveExceptionHandlers <- outerDepth + 1
    emitCloseCall true
    emitPopExceptionHandlerInline emitter
    emitter.ActiveExceptionHandlers <- outerDepth
    buf.Emit(X64.jmpRel32 0)
    let closedAfterThrowPatch = buf.Position - 4
    patchRel32 buf closeStubPatch buf.Position
    emitB4CatchRestoreStub buf
    patchRel32 buf closeTargetPatch buf.Position
    buf.Emit(X64.addImm32 Reg.RSP 64)
    emitRspCheckSave buf
    emitValueStackAtBaseCheck buf
    patchRel32 buf closedPatch buf.Position
    patchRel32 buf closedAfterThrowPatch buf.Position
    patchRel32 buf nothingToClosePatch buf.Position
    patchRel32 buf arrayNoClosePatch buf.Position
    emitter.StackCacheDepth <- 0
    emitFinallyDispatch jit emitter scope
    let donePos = buf.Position
    patchJumpTarget emitter loopCtrl.BreakTarget donePos
    restoreLabel ()

and private emitStmt (jit: JitCompiler) (emitter: ThreadedEmitter) (stmt: Stmt) =
    match emitter.EmitStats with
    | None -> emitStmtBody jit emitter stmt
    | Some _ ->
        withEmitNode emitter (stmtEmitNodeKind stmt) (fun () ->
            emitStmtBody jit emitter stmt)

and private emitStmtBody (jit: JitCompiler) (emitter: ThreadedEmitter) (stmt: Stmt) =
    let traceKind = stmtTraceKind stmt
    let useTraceSite = emitter.TraceExec || emitter.TraceSiteMarkers
    let traceSite = if useTraceSite then Some emitter.NextTraceSite else None
    if emitter.TraceExec && baselineV4TraceExecMapEnabled () then
        emitTracePositionInlineDetail emitter traceKind (Some(fun () -> sprintf "%A" stmt))
    elif emitter.TraceExec then
        emitTracePositionInline emitter traceKind
    elif emitter.TraceSiteMarkers then
        let site = emitter.NextTraceSite
        emitter.NextTraceSite <- site + 1
        emitSiteMarkerDetail emitter site traceKind (traceKindName traceKind) (markerStmtDetail stmt)
    emitter.CurrentTraceStmtSite <- traceSite
    emitValueStackAtBaseCheck emitter.Buffer
    match stmt with
    | SExpr expr ->
        emitExpr jit emitter expr
        emitDropInline emitter
    | SBlock body ->
        for stmt in body do emitStmt jit emitter stmt
    | SVarDecl decls ->
        for decl in decls do
            match decl.Value with
            | Some value ->
                emitExpr jit emitter value
                emitStoreLocalAndDropInline jit emitter decl.Name
            | None ->
                match decl.Kind with
                | Var -> emitGlobalVarDeclareIfNeeded jit emitter decl.Name
                | Let
                | Const ->
                    emitInitializeUndefinedAndDropInline jit emitter decl.Name
    | SFunctionDecl(_, _) ->
        emitter.NextChildIndex <- emitter.NextChildIndex + 1
    | SReturn value ->
        match value with
        | Some expr -> emitExpr jit emitter expr
        | None -> emitPushUndefinedInline emitter
        emitReturnTopValue jit emitter
    | SThrow expr ->
        emitExpr jit emitter expr
        emitThreadedCall emitter (getSemanticThrowWord jit)
        emitI32 emitter 0
        emitDropInline emitter
    | SIf(cond, thn, els) ->
        emitExpr jit emitter cond
        let elsePatches = emitJumpIfFalseInline emitter
        for stmt in thn do emitStmt jit emitter stmt
        let endPatch = emitJumpInline emitter
        let elsePos = emitter.Buffer.Position
        patchRel32Operands emitter elsePatches elsePos
        match els with
        | Some body -> for stmt in body do emitStmt jit emitter stmt
        | None -> ()
        emitFlushStackCache emitter
        patchRel32FromAfterOperand emitter endPatch emitter.Buffer.Position
    | SLoop(ForIn, init, Some source, None, body) ->
        match forLoopTargetName init with
        | None ->
            emitUnsupported jit emitter
            emitDropInline emitter
        | Some targetName ->
            let loopCtrl: LoopControl = { BreakTarget = makeJumpTarget emitter; ContinueTarget = makeJumpTarget emitter }
            let restoreLabel = bindPendingLabel emitter loopCtrl.BreakTarget (Some loopCtrl.ContinueTarget)
            let suffix = emitter.Buffer.Position
            let iterTemp = sprintf "$b4$iter%d" suffix
            let lenTemp = sprintf "$b4$iterLen%d" suffix
            let idxTemp = sprintf "$b4$iterIdx%d" suffix
            emitExpr jit emitter source
            emitThreadedCall emitter (getForInKeysWord jit)
            emitStoreTopToTempInline emitter iterTemp
            emitArrayLenSmiToTempInline emitter iterTemp lenTemp
            emitter.Buffer.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkSmi 0)))
            emitStoreRawToTempInline emitter idxTemp Reg.RAX
            emitter.LoopStack <- loopCtrl :: emitter.LoopStack
            emitter.BreakStack <- loopCtrl.BreakTarget :: emitter.BreakStack
            emitFlushStackCache emitter
            let loopPos = emitter.Buffer.Position
            emitTracePositionInline emitter 12L
            emitLoadTempToRegInline emitter idxTemp Reg.RAX
            emitLoadTempToRegInline emitter lenTemp Reg.RCX
            emitter.Buffer.Emit(X64.cmpRegReg Reg.RCX Reg.RAX)
            emitter.Buffer.Emit(X64.jleRel32 0)
            let donePatch = emitter.Buffer.Position - 4
            emitArrayGetToStackInline emitter iterTemp idxTemp
            emitStoreLocalAndDropInline jit emitter targetName
            for stmt in body do emitStmt jit emitter stmt
            let continuePos = emitter.Buffer.Position
            patchJumpTarget emitter loopCtrl.ContinueTarget continuePos
            emitTracePositionInline emitter 10L
            if loopNeedsCapturedLexicalClone emitter init then
                emitCloneEnvInline emitter
            emitLoadTempToRegInline emitter idxTemp Reg.RAX
            emitter.Buffer.Emit(X64.addImm32 Reg.RAX 8)
            emitStoreRawToTempInline emitter idxTemp Reg.RAX
            let backPatch = emitJumpInline emitter
            patchRel32FromAfterOperand emitter backPatch loopPos
            let donePos = emitter.Buffer.Position
            patchRel32 emitter.Buffer donePatch donePos
            patchJumpTarget emitter loopCtrl.BreakTarget donePos
            emitter.LoopStack <- List.tail emitter.LoopStack
            emitter.BreakStack <- List.tail emitter.BreakStack
            restoreLabel ()
    | SLoop(ForOf, init, Some source, None, body) ->
        match forLoopTargetName init with
        | None ->
            emitUnsupported jit emitter
            emitDropInline emitter
        | Some targetName ->
            emitForOf jit emitter init targetName source body
    | SLoop(kind, init, cond, step, body) ->
        let loopCtrl: LoopControl = { BreakTarget = makeJumpTarget emitter; ContinueTarget = makeJumpTarget emitter }
        let restoreLabel = bindPendingLabel emitter loopCtrl.BreakTarget (Some loopCtrl.ContinueTarget)
        init |> Option.iter (emitStmt jit emitter)
        emitter.LoopStack <- loopCtrl :: emitter.LoopStack
        emitter.BreakStack <- loopCtrl.BreakTarget :: emitter.BreakStack
        emitFlushStackCache emitter
        let loopPos = emitter.Buffer.Position
        emitTracePositionInline emitter 9L
        let exitPatch =
            match cond with
            | Some condExpr when kind <> DoWhile ->
                emitExpr jit emitter condExpr
                Some(emitJumpIfFalseInline emitter)
            | None -> None
            | Some _ -> None
        for stmt in body do emitStmt jit emitter stmt
        let continuePos = emitter.Buffer.Position
        patchJumpTarget emitter loopCtrl.ContinueTarget continuePos
        emitTracePositionInline emitter 10L
        if loopNeedsCapturedLexicalClone emitter init then
            emitCloneEnvInline emitter
        match kind, cond with
        | DoWhile, Some condExpr ->
            emitExpr jit emitter condExpr
            let donePatch = emitJumpIfFalseInline emitter
            let backPatch = emitJumpInline emitter
            patchRel32FromAfterOperand emitter backPatch loopPos
            patchRel32Operands emitter donePatch emitter.Buffer.Position
        | _ ->
            step |> Option.iter (fun expr -> emitTracePositionInline emitter 11L; emitExpr jit emitter expr; emitDropInline emitter)
            let backPatch = emitJumpInline emitter
            patchRel32FromAfterOperand emitter backPatch loopPos
            exitPatch |> Option.iter (fun patches -> patchRel32Operands emitter patches emitter.Buffer.Position)
        let donePos = emitter.Buffer.Position
        patchJumpTarget emitter loopCtrl.BreakTarget donePos
        emitter.LoopStack <- List.tail emitter.LoopStack
        emitter.BreakStack <- List.tail emitter.BreakStack
        restoreLabel ()
    | STry(body, catchClause, finallyBody) ->
        // Completion-record finally (docs/SUSPENSION-DESIGN.md, stage S1). A try
        // without a finally gets no scope and compiles exactly as it always did.
        let outerDepth = emitter.ActiveExceptionHandlers
        let outerFinallyStack = emitter.FinallyStack
        let scope = finallyBody |> Option.map (fun _ -> makeFinallyScope emitter)
        // In a suspendable function a resume stub re-pushes every handler record that
        // is live at its site: keep the live records' code positions on a stack that
        // mirrors ActiveExceptionHandlers.
        let outerHandlerStack = emitter.Suspend |> Option.map (fun suspend -> suspend.HandlerStack)
        let setLiveHandlers (live: HandlerRecordInfo list) =
            match emitter.Suspend, outerHandlerStack with
            | Some suspend, Some outer -> suspend.HandlerStack <- live @ outer
            | _ -> ()
        let tryHandlerInfo = { RestoreStubPos = -1; TargetPos = -1 }
        let catchHandlerInfo = { RestoreStubPos = -1; TargetPos = -1 }
        let restoreStubPatch, catchTargetPatch = emitPushExceptionHandlerInline emitter
        emitter.ActiveExceptionHandlers <- outerDepth + 1
        setLiveHandlers [ tryHandlerInfo ]
        scope |> Option.iter (fun s -> emitter.FinallyStack <- s :: outerFinallyStack)
        for stmt in body do emitStmt jit emitter stmt
        // Normal completion of the try body.
        let noExceptionPatch =
            match scope with
            | Some s ->
                emitEnterFinallyInline emitter s finallyKindNormal
                None
            | None ->
                emitPopExceptionHandlerInline emitter
                Some(emitJumpInline emitter)
        emitter.ActiveExceptionHandlers <- outerDepth
        setLiveHandlers []
        let restoreStubPos = emitter.Buffer.Position
        patchRel32 emitter.Buffer restoreStubPatch restoreStubPos
        tryHandlerInfo.RestoreStubPos <- restoreStubPos
        catchHandlerInfo.RestoreStubPos <- restoreStubPos
        emitB4CatchRestoreStub emitter.Buffer
        // Landing of a handler of this try: the throw word already unlinked the
        // record; release its 64 bytes (see emitPushExceptionHandlerInline). RAX
        // holds the exception, R13 is what it was when the handler was pushed.
        let emitHandlerLanding (info: HandlerRecordInfo) targetPatch =
            patchRel32 emitter.Buffer targetPatch emitter.Buffer.Position
            info.TargetPos <- emitter.Buffer.Position
            emitter.Buffer.Emit(X64.addImm32 Reg.RSP 64)
            emitRspCheckSave emitter.Buffer
            emitValueStackAtBaseCheck emitter.Buffer
            emitter.StackCacheDepth <- 0
        let emitBindCatchParameter (c: CatchClause) =
            match c.Binding with
            | Some name ->
                emitPushExistingRaxCachedFromK0 emitter
                emitStoreLocalAndDropInline jit emitter name
            | None -> ()
        // An exception leaving the protected region: record it and fall into the finally body.
        let emitRecordThrowCompletion (s: FinallyScope) =
            emitStoreTaggedRegToTempInline emitter s.ValueTemp Reg.RAX
            emitter.Buffer.Emit(X64.movImm64 Reg.RDX (uint64 (Js.Value.Tagged.mkSmi finallyKindThrow)))
            emitStoreTaggedRegToTempInline emitter s.KindTemp Reg.RDX
        emitHandlerLanding tryHandlerInfo catchTargetPatch
        match catchClause, scope with
        | Some c, None ->
            emitBindCatchParameter c
            for stmt in c.Body do emitStmt jit emitter stmt
        | Some c, Some s ->
            emitBindCatchParameter c
            // The catch body is part of the region the finally protects: give it a
            // handler of its own that lands on the throw completion, so a throw,
            // return, break or continue inside catch still runs the finally body.
            let catchStubPatch, catchThrowPatch = emitPushExceptionHandlerInline emitter
            patchRel32 emitter.Buffer catchStubPatch restoreStubPos
            emitter.ActiveExceptionHandlers <- outerDepth + 1
            setLiveHandlers [ catchHandlerInfo ]
            for stmt in c.Body do emitStmt jit emitter stmt
            emitEnterFinallyInline emitter s finallyKindNormal
            emitter.ActiveExceptionHandlers <- outerDepth
            setLiveHandlers []
            emitHandlerLanding catchHandlerInfo catchThrowPatch
            emitRecordThrowCompletion s
        | None, Some s ->
            emitRecordThrowCompletion s
        | None, None ->
            emitPushRaxInline emitter
            emitThreadedCall emitter (getSemanticThrowWord jit)
            emitI32 emitter 0
            emitDropInline emitter
        emitter.FinallyStack <- outerFinallyStack
        match scope, finallyBody with
        | Some s, Some finallyStmts ->
            // The one copy of the finally body. It is outside its own scope: a
            // return/throw/break of its own simply replaces the recorded completion.
            emitFlushStackCache emitter
            patchRel32Operands emitter (List.ofSeq s.EntryPatches) emitter.Buffer.Position
            emitValueStackAtBaseCheck emitter.Buffer
            for stmt in finallyStmts do emitStmt jit emitter stmt
            emitFinallyDispatch jit emitter s
        | _ ->
            noExceptionPatch
            |> Option.iter (fun patch -> patchRel32FromAfterOperand emitter patch emitter.Buffer.Position)
    | SSwitch(expr, cases) ->
        let switchBreakTarget: JumpTarget = makeJumpTarget emitter
        let restoreLabel = bindPendingLabel emitter switchBreakTarget None
        emitter.BreakStack <- switchBreakTarget :: emitter.BreakStack
        let switchTemp = sprintf "$b4$switch%d" emitter.Buffer.Position
        emitExpr jit emitter expr
        emitStoreTopToTempInline emitter switchTemp
        let switchDisp = localRootDisp emitter switchTemp
        let caseEntries = ResizeArray<SwitchCase * int option>()
        for case in cases do
            match case.Test with
            | Some test ->
                emitExpr jit emitter test
                emitPushCachedRaxResult emitter (fun () ->
                    emitter.Buffer.Emit(movRegMemDisp32 Reg.RAX Reg.RBP switchDisp))
                emitBinaryBuiltinInline emitter "strictEqual" false false
                let matchPatch = emitJumpIfTrueInline emitter
                caseEntries.Add(case, Some matchPatch)
            | None ->
                caseEntries.Add(case, None)
        let noMatchPatch = emitJumpInline emitter
        let mutable defaultCasePos : int option = None
        for (case, patchOpt) in caseEntries do
            let casePos = emitter.Buffer.Position
            match patchOpt with
            | Some patch -> patchRel32 emitter.Buffer patch casePos
            | None -> defaultCasePos <- Some casePos
            for stmt in case.Body do emitStmt jit emitter stmt
        let donePos = emitter.Buffer.Position
        let noMatchTarget = defaultCasePos |> Option.defaultValue donePos
        patchRel32FromAfterOperand emitter noMatchPatch noMatchTarget
        patchJumpTarget emitter switchBreakTarget donePos
        emitter.BreakStack <- List.tail emitter.BreakStack
        restoreLabel ()
    | SWith(expr, body) ->
        emitExpr jit emitter expr
        emitDropInline emitter
        for stmt in body do emitStmt jit emitter stmt
    | SLabel(label, body) ->
        match body with
        | [single] ->
            match single with
            | SLoop _
            | SSwitch _ ->
                emitter.PendingLabel <- Some label
                emitStmt jit emitter single
            | _ ->
                let breakTarget: JumpTarget = makeJumpTarget emitter
                let hadOld, oldTarget = emitter.Labels.TryGetValue label
                emitter.Labels.[label] <- { BreakTarget = breakTarget; ContinueTarget = None }
                for stmt in body do emitStmt jit emitter stmt
                let donePos = emitter.Buffer.Position
                patchJumpTarget emitter breakTarget donePos
                if hadOld then emitter.Labels.[label] <- oldTarget
                else ignore (emitter.Labels.Remove label)
        | _ ->
            let breakTarget: JumpTarget = makeJumpTarget emitter
            let hadOld, oldTarget = emitter.Labels.TryGetValue label
            emitter.Labels.[label] <- { BreakTarget = breakTarget; ContinueTarget = None }
            for stmt in body do emitStmt jit emitter stmt
            let donePos = emitter.Buffer.Position
            patchJumpTarget emitter breakTarget donePos
            if hadOld then emitter.Labels.[label] <- oldTarget
            else ignore (emitter.Labels.Remove label)
    | SBreak None ->
        match emitter.BreakStack with
        | target :: _ -> emitJumpToTargetInline emitter target
        | [] -> emitUnsupported jit emitter
    | SContinue None ->
        match emitter.LoopStack with
        | loop :: _ -> emitJumpToTargetInline emitter loop.ContinueTarget
        | [] -> emitUnsupported jit emitter
    | SBreak (Some label) ->
        match emitter.Labels.TryGetValue label with
        | true, target -> emitJumpToTargetInline emitter target.BreakTarget
        | _ -> emitUnsupported jit emitter
    | SContinue (Some label) ->
        match emitter.Labels.TryGetValue label with
        | true, { ContinueTarget = Some target } -> emitJumpToTargetInline emitter target
        | _ -> emitUnsupported jit emitter
    | SExportNamed _ -> ()
    | SExportDefault expr ->
        emitExpr jit emitter expr
        emitDropInline emitter

let compileProgramWithOptions
    (jit: JitCompiler)
    (options: CompileOptions)
    (program: Program)
    : CompileResult =
    let profileEnabled = baselineV4ProfileEnabled()
    let emitStats =
        if profileEnabled && baselineV4ProfileNodeStatsEnabled() then Some(makeEmitNodeStats())
        else None
    let profileAcc =
        if profileEnabled then
            Some {
                NestedFunctionCount = 0
                NestedFunctionBytes = 0
                NestedFunctionWriteTicks = 0L
                EmitStats = emitStats
            }
        else
            None
    let lazyStubBatch = ResizeArray<string * int>()
    let layout, analyzeTicks = measureTicks profileEnabled (fun () -> analyzeProgram program)
    let valueStackSlots, stackSlotsTicks =
        measureTicks profileEnabled (fun () -> stmtListValueStackSlots program.Body)
    let emitter = {
        Jit = jit
        Buffer = CodeBuffer(4096)
        Patches = ResizeArray()
        Locals = System.Collections.Generic.Dictionary<string, int32>()
        Layout = layout
        FunctionName = Js.Compile.JsIRFrameState.ScriptFunctionName
        FunctionIndex = None
        Parameters = []
        SnapshotLocals = declarationOrderedLocalNames layout None [] None program.Body
        SnapshotCaptures = referenceOrderedCaptureNames layout program.Body
        RestFrameReadNames = Set.empty
        IsAsyncFunction = false
        Suspend = None
        OnFunctionCompiled = options.OnFunctionCompiled
        ShapeRegistry = options.ShapeRegistry
        SyncShapeTable = options.SyncShapeTable
        DeferFunctionBodies = options.DeferFunctionBodies
        LazyStubBatch = Some lazyStubBatch
        StackBytes = 0
        StackSizePatches = ResizeArray()
        LocalRootTablePatches = ResizeArray()
        LocalRootCountPatches = ResizeArray()
        LocalRootInitCountPatches = ResizeArray()
        LocalRootDisps = ResizeArray()
        RestFrameReads = System.Collections.Generic.SortedDictionary<int, int32>()
        RestFrameCopyJump = None
        ValueStackSlots = valueStackSlots
        ReturnPatches = ResizeArray()
        Labels = System.Collections.Generic.Dictionary<string, LabelTarget>(StringComparer.Ordinal)
        WordCount = 0
        UnsupportedCount = 0
        NextLocalDisp = initialInternalLocalBytes ()
        ActiveExceptionHandlers = 0
        NextChildIndex = 0
        NextTraceSite = 0
        NextCallSite = 0
        CurrentTraceStmtSite = None
        TraceExec = baselineV4TraceExecEnabled None
        TraceSiteMarkers = baselineV4TraceSiteMarkersEnabled ()
        Profile = profileAcc
        EmitStats = emitStats
        EmitStack = []
        PendingLabel = None
        LoopStack = []
        BreakStack = []
        FinallyStack = []
        StackCacheDepth = 0
        StackCacheSuppression = 0
    }
    let initTicks =
        measureUnitTicks profileEnabled (fun () ->
            emitter.Buffer.Emit(X64.push Reg.RBP)
            emitter.Buffer.Emit(X64.movRegReg Reg.RBP Reg.RSP)
            emitter.Buffer.Emit(X64.push Reg.R12)
            emitter.Buffer.Emit(X64.push Reg.R13)
            emitter.Buffer.Emit(X64.push Reg.R14)
            emitter.Buffer.Emit(X64.push Reg.R15)
            emitter.Buffer.Emit(movRegMemDisp8 Reg.R14 Reg.RDI 48y)
            emitter.Buffer.Emit(movRegMemDisp8 Reg.R12 Reg.RDI 0y)
            emitter.Buffer.Emit(movRegMemDisp32 Reg.RAX Reg.R14 entryRBPDisp)
            emitter.Buffer.Emit(X64.cmpImm32 Reg.RAX 0)
            emitter.Buffer.Emit(X64.cmove Reg.RAX Reg.RBP)
            emitter.Buffer.Emit(movMemDisp32Reg Reg.R14 entryRBPDisp Reg.RAX)
            emitReserveStackFrame emitter
            emitEnterCurrentBaselineFtIdxInline emitter -1
            emitInitializeRootMetadata emitter
            emitter.Buffer.Emit(X64.movRegReg Reg.R13 Reg.RSP)
            emitter.Buffer.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
            emitter.Buffer.Emit(movMemDisp32Reg Reg.RBP envFrameDisp Reg.RAX)
            emitAllocateEnvInline emitter
            emitInitializeStackLocalsInline emitter)

    let hoistTicks =
        measureUnitTicks profileEnabled (fun () ->
            let hoistedDecls =
                if emitter.Layout.Children.Length = 0 then [] else hoistedFunctionDecls program.Body
            if not (List.isEmpty hoistedDecls) then
                let escapingFunctionRefs =
                    if emitter.DeferFunctionBodies then Set.empty
                    else collectEscapingFunctionRefs program.Body
                for name, hoistedFn, childIndex in hoistedDecls do
                    emitTraceHoistIfNeeded emitter "before" name childIndex
                    emitFunctionObjectWithLayout
                        jit
                        emitter
                        hoistedFn
                        (childLayoutForFunction emitter hoistedFn childIndex)
                        (emitter.DeferFunctionBodies || Set.contains name escapingFunctionRefs)
                    emitStoreLocalInline emitter name
                    if program.Kind = Script then emitGlobalNamedStore jit emitter name
                    else emitGlobalNamedStoreIfNeeded jit emitter name
                    emitDropInline emitter
                    emitTraceHoistIfNeeded emitter "after" name childIndex)

    let bodyTicks =
        measureUnitTicks profileEnabled (fun () ->
            match program.Body with
            | [] ->
                emitPushUndefinedInline emitter
            | _ ->
                let leading, lastStmt =
                    program.Body
                    |> List.rev
                    |> function
                        | last :: revLeading -> List.rev revLeading, last
                        | [] -> [], SBlock []
                for stmt in leading do
                    emitStmt jit emitter stmt
                match lastStmt with
                | SExpr expr -> emitExpr jit emitter expr
                | stmt ->
                    emitStmt jit emitter stmt
                    emitPushUndefinedInline emitter)

    let (code, patches), finishTicks =
        measureTicks profileEnabled (fun () ->
            emitResultInline emitter
            emitRestoreCurrentBaselineFtIdxInline emitter

            emitter.Buffer.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
            emitReleaseStackFrame emitter
            emitter.Buffer.Emit(X64.pop Reg.R15)
            emitter.Buffer.Emit(X64.pop Reg.R14)
            emitter.Buffer.Emit(X64.pop Reg.R13)
            emitter.Buffer.Emit(X64.pop Reg.R12)
            emitter.Buffer.Emit(X64.pop Reg.RBP)
            emitter.Buffer.Emit(X64.ret())
            patchStackFrameSize emitter
            emitter.Buffer.ToArray(), List.ofSeq emitter.Patches @ addrPatchesOfBuffer emitter.Buffer)
    let profile =
        match profileAcc with
        | Some acc ->
            {
                AnalyzeUs = ticksToUs analyzeTicks
                StackSlotsUs = ticksToUs stackSlotsTicks
                InitUs = ticksToUs initTicks
                HoistUs = ticksToUs hoistTicks
                BodyUs = ticksToUs bodyTicks
                FinishUs = ticksToUs finishTicks
                NestedFunctionCount = acc.NestedFunctionCount
                NestedFunctionBytes = acc.NestedFunctionBytes
                NestedFunctionWriteUs = ticksToUs acc.NestedFunctionWriteTicks
                NodeProfileLines =
                    match acc.EmitStats with
                    | Some stats -> formatEmitNodeStats stats
                    | None -> []
            }
        | None -> emptyCompileProfile
    installLazyStubsImpl jit lazyStubBatch
    {
        Code = code
        AddrPatches = patches
        WordCount = emitter.WordCount
        UnsupportedCount = emitter.UnsupportedCount
        Profile = profile
    }

let private baselineV4LazyTraceEnabled () =
    System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_LAZY_TRACE") = "1"

type BaselineV4LazyCompileMetrics = {
    Count: int64
    Ticks: int64
    ShapeCountDelta: int64
    ShapeTransitionDelta: int64
}

let mutable private baselineV4LazyCompileCount = 0L
let mutable private baselineV4LazyCompileTicks = 0L
let mutable private baselineV4LazyShapeCountDelta = 0L
let mutable private baselineV4LazyShapeTransitionDelta = 0L

let readBaselineV4LazyCompileMetrics () =
    { Count = System.Threading.Interlocked.Read(&baselineV4LazyCompileCount)
      Ticks = System.Threading.Interlocked.Read(&baselineV4LazyCompileTicks)
      ShapeCountDelta = System.Threading.Interlocked.Read(&baselineV4LazyShapeCountDelta)
      ShapeTransitionDelta = System.Threading.Interlocked.Read(&baselineV4LazyShapeTransitionDelta) }

let lazyCompileTicksToMs ticks =
    ticks * 1000L / Stopwatch.Frequency

let private baselineV4LazyCompile (ftIdx: int32) (framePtr: nativeint) =
    let idx = int ftIdx
    try
        match pendingLazyFunctions.TryGetValue idx with
        | false, _ -> ()
        | true, pending ->
            Js.Runtime.Heap.syncWithJitAllocPtr
                (Js.Runtime.Context.readCtx (int Js.Runtime.Context.ContextOffsets.AllocPtr))
            let shapeCountBefore =
                Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.ShapeCount)
            let shapeTransitionBefore =
                Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.ShapeTransitionCount)
            let startShapeCounter =
                pending.LazyShapeRegistry
                |> Option.map (fun registry ->
                    let currentShapeCount =
                        Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.ShapeCount)
                    registry.SyncCounter(currentShapeCount)
                    registry.NextCounter)

            let childLazyStubs = ResizeArray<string * int>()
            let sw = Stopwatch.StartNew()
            compileFunctionBodyIntoSlot
                pending.LazyJit
                pending.LazyOnFunctionCompiled
                None
                pending.LazyShapeRegistry
                pending.LazySyncShapeTable
                (Some childLazyStubs)
                pending.LazyDeferFunctionBodies
                idx
                pending.Fn
                pending.LazyLayout
                false
            |> ignore

            match pending.LazyShapeRegistry, pending.LazySyncShapeTable, startShapeCounter with
            | Some registry, Some sync, Some start when registry.NextCounter <> start -> sync registry
            | _ -> ()
            let shapeCountAfter =
                Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.ShapeCount)
            let shapeTransitionAfter =
                Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.ShapeTransitionCount)
            installLazyStubsImpl pending.LazyJit childLazyStubs
            pendingLazyFunctions.Remove idx |> ignore
            let activationCounterAddr = Js.Runtime.FuncTable.activationCountAddress()
            Marshal.WriteInt64(activationCounterAddr, Marshal.ReadInt64(activationCounterAddr) + 1L)
            let newAllocPtr = Js.Runtime.Heap.get().FreePtr()
            Js.Runtime.Context.writeCtx (int Js.Runtime.Context.ContextOffsets.AllocPtr) newAllocPtr
            forceMinorGcInLazyCallbackForTesting framePtr
            let newAllocPtr = Js.Runtime.Heap.get().FreePtr()
            Js.Runtime.Context.writeCtx (int Js.Runtime.Context.ContextOffsets.AllocPtr) newAllocPtr
            refreshLazyJsCallFrameHeapPointers framePtr
            System.Threading.Interlocked.Increment(&baselineV4LazyCompileCount) |> ignore
            System.Threading.Interlocked.Add(&baselineV4LazyCompileTicks, sw.ElapsedTicks) |> ignore
            System.Threading.Interlocked.Add(&baselineV4LazyShapeCountDelta, shapeCountAfter - shapeCountBefore) |> ignore
            System.Threading.Interlocked.Add(&baselineV4LazyShapeTransitionDelta, shapeTransitionAfter - shapeTransitionBefore) |> ignore
            if baselineV4LazyTraceEnabled() then
                let name = pending.Fn.Name |> Option.defaultValue (sprintf "<b4-lazy-%d>" pending.LazyLayout.Id)
                eprintfn
                    "[baseline-v4-lazy] compiled ftIdx=%d name=%s elapsed=%dms childStubs=%d shapes=+%d transitions=+%d"
                    idx
                    name
                    sw.ElapsedMilliseconds
                    childLazyStubs.Count
                    (shapeCountAfter - shapeCountBefore)
                    (shapeTransitionAfter - shapeTransitionBefore)
    with ex ->
        eprintfn "[baseline-v4-lazy] fatal ftIdx=%d: %s" idx (ex.ToString())
        System.Environment.FailFast(sprintf "BaselineV4 lazy compile failed for ftIdx=%d" idx, ex)

let private ensureBaselineV4LazyCompileDelegate () =
    if obj.ReferenceEquals(baselineV4LazyCompileDelegate, null) then
        baselineV4LazyCompileDelegate <- BaselineV4LazyCompileDelegate(baselineV4LazyCompile)
        baselineV4LazyCompileHandle <-
            Some(System.Runtime.InteropServices.GCHandle.Alloc(baselineV4LazyCompileDelegate))
    baselineV4LazyCompileDelegate

let private compileBaselineV4LazyStubs (jit: JitCompiler) (deferrableIndices: ResizeArray<string * int>) =
    let entries =
        deferrableIndices
        |> Seq.distinctBy snd
        |> Seq.filter (fun (_, ftIdx) -> pendingLazyFunctions.ContainsKey ftIdx)
        |> Seq.sortBy snd
        |> Seq.toList
    if not entries.IsEmpty then
        let buf = CodeBuffer()
        let stubPositions = Dictionary<int, int>()
        for _, ftIdx in entries do
            let stubPos = buf.Position
            stubPositions.[ftIdx] <- stubPos
            buf.Emit([| 0xBFuy |])
            buf.Emit(BitConverter.GetBytes(int32 ftIdx))
            buf.Emit(X64.jmpRel32 0)

        let sharedBodyPos = buf.Position
        for _, ftIdx in entries do
            let stubJmpPos = stubPositions.[ftIdx] + 5
            let rel = sharedBodyPos - (stubJmpPos + 5)
            buf.PatchInt32(stubJmpPos + 1, int32 rel)

        buf.Emit(X64.push Reg.RBX)
        buf.Emit(X64.push Reg.RBP)
        buf.Emit(X64.push Reg.R12)
        buf.Emit(X64.push Reg.R13)
        buf.Emit(X64.push Reg.R14)
        buf.Emit(X64.push Reg.R15)
        buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)
        buf.Emit([| 0x41uy; 0x89uy; modrm 0b11 (Reg.low3 Reg.RDI) (Reg.low3 Reg.R15) |])
        buf.Emit(X64.movRegReg Reg.RAX Reg.RSP)
        buf.Emit(andImm32 Reg.RAX 15)
        buf.Emit(subRegReg Reg.RSP Reg.RAX)
        buf.Emit(X64.movRegReg Reg.RSI Reg.RBX)
        buf.Emit(X64.addImm32 Reg.RSI 48)
        let callbackPtr = Marshal.GetFunctionPointerForDelegate(ensureBaselineV4LazyCompileDelegate())
        buf.Emit(X64.movImm64 Reg.RAX (uint64 callbackPtr))
        buf.Emit(X64.callReg Reg.RAX)
        buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
        buf.Emit([| 0x44uy; 0x89uy; modrm 0b11 (Reg.low3 Reg.R15) (Reg.low3 Reg.RAX) |])
        buf.Emit(X64.pop Reg.R15)
        buf.Emit(X64.pop Reg.R14)
        buf.Emit(X64.pop Reg.R13)
        buf.Emit(X64.pop Reg.R12)
        buf.Emit(X64.pop Reg.RBP)
        buf.Emit(X64.pop Reg.RBX)
        buf.Emit(X64.shlImm Reg.RAX 3)
        buf.Emit(X64.movImm64 Reg.RCX (uint64 (Js.Runtime.FuncTable.baseAddress())))
        buf.Emit(X64.addRegReg Reg.RAX Reg.RCX)
        buf.Emit(movRegMem Reg.RAX Reg.RAX)
        // Guard the runtime-loaded jump target: an unpopulated/garbage func-table
        // entry must die HERE (ud2 at a perf-mapped address) rather than as an
        // anonymous jump to 0/3. Real code addresses are far above 64KB.
        buf.Emit(X64.cmpImm32 Reg.RAX 0x10000)
        buf.Emit([| 0x73uy; 0x02uy |])                 // jae +2 (skip ud2)
        buf.Emit([| 0x0Fuy; 0x0Buy |])                 // ud2
        buf.Emit(jmpReg Reg.RAX)

        let code = buf.ToArray()
        let codeBase = jit.WriteCode(code)
        let perfLabels =
            [ yield "b4_lazy_stub_shared", sharedBodyPos
              for KeyValue(ftIdx, stubPos) in stubPositions do
                  yield sprintf "b4_lazy_stub_ft%d" ftIdx, stubPos ]
            |> Map.ofList
        recordPerfMapBlock (int64 codeBase) code.Length perfLabels
        for _, ftIdx in entries do
            let stubAddr = int64 codeBase + int64 stubPositions.[ftIdx]
            Js.Runtime.FuncTable.patch ftIdx stubAddr
        if baselineV4LazyTraceEnabled() then
            eprintfn
                "[baseline-v4-lazy] installed stubs=%d bytes=%d base=0x%X"
                entries.Length
                buf.Position
                codeBase

do installLazyStubsImpl <- compileBaselineV4LazyStubs

let compileProgram (jit: JitCompiler) (program: Program) : CompileResult =
    compileProgramWithOptions jit defaultCompileOptions program
