module Js.Compile.BaselineV4

open System
open System.Collections.Generic
open System.Diagnostics
open System.Runtime.InteropServices
open Js.Asm.Encoding
open Js.Asm.Jit
open Js.Asm.X64Codec
open Js.Compile.JsIR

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
}

type CompileResult = {
    Code: byte[]
    AddrPatches: Js.Asm.StructuredAsm.AddrPatch list
    WordCount: int
    UnsupportedCount: int
    Profile: CompileProfile
    /// Where the code's statements start: (code offset, source id, line, column), for
    /// FuncTable.registerCodePositions once the code is written.
    Positions: struct(int * int * int * int) list
}

type private CompileProfileAccumulator = {
    mutable NestedFunctionCount: int
    mutable NestedFunctionBytes: int
    mutable NestedFunctionWriteTicks: int64
}

// First-call timings only. Preparation includes materializing cold syntax and
// its concrete layout, sizing the stack and setting up the emitter.
type private LazyBodyProfile = {
    mutable Prepared: int64
    mutable Emitted: int64
    mutable CodeBytes: int
}

let private profileLazyBodies = System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_LAZY_PROFILE") = "1"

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
    Kind: FuncKind
}

type TieringOptions = {
    CallThreshold: int
    BackedgeThreshold: int
    Trace: bool
    /// The optional native cell is an execution witness, present only in trace mode.
    CompileFunction: FuncDef -> int64 option -> Result<int64, string>
    CompileLoop: FuncDef -> Stmt -> string list -> int64 option -> Result<int64, string>
}

type private ThreadedEmitter = {
    Jit: JitCompiler
    Buffer: CodeBuffer
    Patches: ResizeArray<Js.Asm.StructuredAsm.AddrPatch>
    Locals: System.Collections.Generic.Dictionary<string, int32>
    Layout: FunctionLayout
    FunctionName: string
    FunctionIndex: int option
    GlobalLexicals: Set<string>
    Parameters: string list
    /// Canonical frame slot order, in JsIR declaration order (never name-sorted).
    SnapshotLocals: string list
    RestFrameReadNames: Set<string>
    PlainArgumentsNames: Set<string>
    /// Some for a suspendable function (a generator): its frame can be saved into an
    /// activation and restored through the resume entry.
    Suspend: SuspendState option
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
    LocalRootDisps: HashSet<int32>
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
    Profile: CompileProfileAccumulator option
    mutable PendingLabel: string option
    mutable LoopStack: LoopControl list
    mutable BreakStack: JumpTarget list
    /// Enclosing try..finally scopes whose protected region we are inside, innermost first.
    mutable FinallyStack: FinallyScope list
    StackCacheEnabled: bool
    mutable StackCacheDepth: int
    /// Where the statements start in the code (Ast.StatementPositions): (code offset,
    /// source id, line, column), in code order. Read only to describe an Error's stack.
    Positions: ResizeArray<struct(int * int * int * int)>
}

and private BindingRef =
    | StackLocal
    | LocalEnv of slot: int
    | ParentEnv of depth: int * slot: int
    | Global

and private FunctionLayout = {
    Function: FuncDef option
    Tiering: TieringOptions option
    Locals: HashSet<string>
    CapturedLocals: HashSet<string>
    EnvSlots: System.Collections.Generic.Dictionary<string, int>
    ParentEnvs: System.Collections.Generic.Dictionary<string, int> list
    Bindings: System.Collections.Generic.Dictionary<string, BindingRef>
    Children: FunctionLayout array
    ChildByFunction: System.Collections.Generic.Dictionary<FuncDef, FunctionLayout>
    NeedsEnv: bool
    HasBodyDecls: bool
}

type ThreadedEmitter with
    member e.Tiering = e.Layout.Tiering

type CompileOptions = {
    ShapeRegistry: Js.Object.Shape.ShapeRegistry option
    SyncShapeTable: (Js.Object.Shape.ShapeRegistry -> unit) option
    DeferFunctionBodies: bool
    Tiering: TieringOptions option
}

let defaultCompileOptions = {
    ShapeRegistry = None
    SyncShapeTable = None
    DeferFunctionBodies = false
    Tiering = None
}

type private PendingLazyFunction = {
    LazyJit: JitCompiler
    Fn: FuncDef
    LazyLayout: FunctionLayout
    LazyShapeRegistry: Js.Object.Shape.ShapeRegistry option
    LazySyncShapeTable: (Js.Object.Shape.ShapeRegistry -> unit) option
    LazyDeferFunctionBodies: bool
}

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private BaselineV4LazyCompileDelegate = delegate of int32 -> unit

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private BaselineV4GcTrampolineFunc = delegate of int64 * int64 -> int64

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private TierCompileDelegate = delegate of int -> int64

let private tierCellAddress = Js.Runtime.FuncTable.tierSiteAddress
let private pendingTierSites = Dictionary<int, unit -> int64>()
let private committedTierSites = ResizeArray<struct (int * int * int64)>()
let private tierWitnesses = ResizeArray<struct (int * int * int * int option)>()

/// Only the generated optimized entry can mark the spent countdown -1. Thus
/// compilation/publication without a native transfer cannot produce this line.
let reportEnteredPageTiers () =
    for i = tierWitnesses.Count - 1 downto 0 do
        let struct (site, id, ftIdx, loopSite) = tierWitnesses.[i]
        if Marshal.ReadInt64(nativeint (tierCellAddress site)) = -1L then
            match loopSite with
            | Some loop -> eprintfn "[tier-enter] backedge FuncId=%d siteId=%d ftIdx=%d" id loop ftIdx
            | None -> eprintfn "[tier-enter] call FuncId=%d ftIdx=%d" id ftIdx
            tierWitnesses.RemoveAt i

let private registerTierSite threshold funcId ftIdx loopSite trace compile publish =
    // Even threshold 1 starts the function's first invocation in its B4 body.
    // A call probe counts *prior* entries; an OSR probe counts taken backedges.
    let remaining = int64 threshold + (if Option.isNone loopSite then 1L else 0L)
    let site = Js.Runtime.FuncTable.allocTierSite remaining
    pendingTierSites.Add(site, fun () ->
        let kind = if Option.isSome loopSite then "backedge" else "call"
        match compile (if trace then Some (tierCellAddress site) else None) with
        | Error reason ->
            if trace then eprintfn "[tier-skip] %s FuncId=%d ftIdx=%d: %s" kind funcId ftIdx reason
            0L
        | Ok addr ->
            if addr = 0L then failwith "null optimized entry"
            let oldEntry = if Option.isNone loopSite then Js.Runtime.FuncTable.lookup ftIdx else 0L
            committedTierSites.Add(struct (site, ftIdx, oldEntry))
            publish addr
            Marshal.WriteInt64(nativeint (tierCellAddress site) + 8n, addr)
            if trace then
                tierWitnesses.Add(struct (site, funcId, ftIdx, loopSite))
                match loopSite with
                | Some loop -> eprintfn "[tier-up] backedge FuncId=%d siteId=%d ftIdx=%d" funcId loop ftIdx
                | None -> eprintfn "[tier-up] call FuncId=%d ftIdx=%d" funcId ftIdx
            addr)
    site

/// A world checkpoint rewinds heap literals and the shape tables, not machine
/// code. Revert published entries and disarm embedded sites before that rewind.
/// The old B4 body may still be reachable from another document checkpoint.
let invalidatePageTiers () =
    for site in pendingTierSites.Keys do
        Marshal.WriteInt64(nativeint (tierCellAddress site), 0L)
    pendingTierSites.Clear()
    for struct (site, ftIdx, oldEntry) in committedTierSites do
        Marshal.WriteInt64(nativeint (tierCellAddress site), 0L)
        Marshal.WriteInt64(nativeint (tierCellAddress site) + 8n, 0L)
        if oldEntry <> 0L then Js.Runtime.FuncTable.patch ftIdx oldEntry
    committedTierSites.Clear()
    tierWitnesses.Clear()

let private tierCompileDelegate = TierCompileDelegate(fun site ->
    match pendingTierSites.TryGetValue site with
    | false, _ -> 0L
    | true, compile ->
        pendingTierSites.Remove site |> ignore
        let allocSlot = int Js.Runtime.Context.ContextOffsets.AllocPtr
        try
            let heap = Js.Runtime.Heap.get()
            heap.SyncWithNativeYoungState(
                Js.Runtime.Context.readCtx (int Js.Runtime.Context.ContextOffsets.YoungFromBase),
                Js.Runtime.Context.readCtx allocSlot)
            try compile ()
            finally Js.Runtime.Context.writeCtx allocSlot (heap.FreePtr())
        with ex ->
            eprintfn "[tier-error] site=%d: %s" site (ex.ToString())
            0L)

let tierCompileImportKey = "baseline:tier_compile"
let tierCompileCallbackPtr () = int64 (Marshal.GetFunctionPointerForDelegate tierCompileDelegate)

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
let private multiArgWordAddrCache = System.Collections.Generic.Dictionary<struct (string * int), int64>()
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
    System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_STACK_CACHE") <> "0"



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

let private contextSize = Js.Runtime.Context.ContextSize
let private globalThisDisp = int32 (Js.Runtime.Context.ContextOffsets.GlobalThis - int64 contextSize)
let private allocPtrDisp = int32 (Js.Runtime.Context.ContextOffsets.AllocPtr - int64 contextSize)
let private allocEndDisp = int32 (Js.Runtime.Context.ContextOffsets.AllocEnd - int64 contextSize)
let private youngFromBaseDisp = int32 (Js.Runtime.Context.ContextOffsets.YoungFromBase - int64 contextSize)
let private youngSizeDisp = int32 (Js.Runtime.Context.ContextOffsets.YoungSize - int64 contextSize)
let private exceptionValueDisp = int32 (Js.Runtime.Context.ContextOffsets.ExceptionValue - int64 contextSize)
let private entryRBPDisp = int32 (Js.Runtime.Context.ContextOffsets.EntryRBP - int64 contextSize)
let private exceptionHandlerChainDisp = int32 (Js.Runtime.Context.ContextOffsets.ExceptionHandlerChain - int64 contextSize)
let private stackLimitDisp = int32 (Js.Runtime.Context.ContextOffsets.StackLimit - int64 contextSize)
let private gcRootSpillBaseDisp = int32 (Js.Runtime.Context.ContextOffsets.GcRootSpillBase - int64 contextSize)
let private gcRootSpillCountDisp = int32 (Js.Runtime.Context.ContextOffsets.GcRootSpillCount - int64 contextSize)
let private nameTableBaseDisp = int32 (Js.Runtime.Context.ContextOffsets.NameTableBase - int64 contextSize)
let private currentNameSymbolDisp = int32 (Js.Runtime.Context.ContextOffsets.CurrentNameSymbol - int64 contextSize)
let private validityCellBaseDisp = int32 (Js.Runtime.Context.ContextOffsets.ValidityCellBase - int64 contextSize)
let private accessorGetterFnDisp = int32 (Js.Runtime.Context.ContextOffsets.AccessorGetterFn - int64 contextSize)
let private accessorThisObjDisp = int32 (Js.Runtime.Context.ContextOffsets.AccessorThisObj - int64 contextSize)
let private shapeTableBaseDisp = int32 (Js.Runtime.Context.ContextOffsets.ShapeTableBase - int64 contextSize)
let private objectProtoDisp = int32 (Js.Runtime.Context.ContextOffsets.ObjectProtoAddr - int64 contextSize)
let private currentBaselineFtIdxDisp = int32 (Js.Runtime.Context.ContextOffsets.CurrentBaselineFtIdx - int64 contextSize)
let private runtimeScratchRoot3Disp = int32 (Js.Runtime.Context.ContextOffsets.RuntimeScratchRoot3 - int64 contextSize)
let private runtimeScratchRoot4Disp = int32 (Js.Runtime.Context.ContextOffsets.RuntimeScratchRoot4 - int64 contextSize)
let private hiddenSlotICEntriesBaseDisp = int32 (Js.Runtime.Context.ContextOffsets.HiddenSlotICEntriesBase - int64 contextSize)
let private typedArrayIcByteOffset =
    int32 (int64 (Js.QuoteLang.TypedPtr.HiddenSlotICLayout.EntryCapacity
                  - Js.QuoteLang.TypedPtr.HiddenSlotICLayout.PrivateFieldEntries
                  - Js.QuoteLang.TypedPtr.HiddenSlotICLayout.TypedArrayEntries) * 24L)
let private nameEntryStringBitsOffset = Js.Runtime.NameSymbols.StringBitsOffset
/// Named IC payload layout. Own data-property reads use the four PolyIC entries:
///   [icSlot+0]  entry count
///   [icSlot+4]  state
///   [icSlot+8]  entry0 shape ID
///   [icSlot+16] entry0 byte offset within obj, or dyn-map pair index
///   [icSlot+20] entry0 proto validity cell index (0 = own property,
///               OwnDynMapEntry = own dyn-map bucket)
///   [icSlot+24] entry1 shape ID
/// Inherited-property caches remain conservative and use only entry0; the
/// receiver prototype guard is stored at +24 while entry count is 1, and +28
/// (the high word of entry1's shape ID, unused then) says what +16 caches:
/// 0 the property's value, 1 its getter function (an accessor on a prototype).
let private icSlotEntryCountOffset = 0y
let private icSlotStateOffset = 4y
let private icSlotShapeIdOffset = 8y
let private icSlotByteOffsetOffset = 16y
let private icSlotProtoValidityOffset = 20y
let private icSlotReceiverProtoOffset = 24y
let private icSlotInheritedAccessorOffset = 28y
let private icSlotEntrySize = 16
let private globalICVerifiedLexEpochOffset = 56 // entry3.ShapeId (unused by global ICs)
let private globalLexicalEpochAddr : int64 =
    let p = Marshal.AllocHGlobal(8)
    Marshal.WriteInt64(p, 1L)
    int64 p
let private bumpGlobalLexicalEpoch () =
    let cur = Marshal.ReadInt64(nativeint globalLexicalEpochAddr)
    Marshal.WriteInt64(nativeint globalLexicalEpochAddr, cur + 1L)
let private stringPrimitiveProtoICGuardId = Js.Runtime.Context.ICGuardSentinel.StringPrimitivePrototype
let private arrayPrototypeICGuardId = int32 Js.Runtime.Context.ICGuardSentinel.ArrayPrototype
let private ownDynMapICGuardId = int32 Js.Runtime.Context.ICGuardSentinel.OwnDynMapEntry
let private ownAccessorICGuardId = int32 Js.Runtime.Context.ICGuardSentinel.OwnAccessor
let private functionPrototypeICGuardId = int32 Js.Runtime.Context.ICGuardSentinel.FunctionPrototype
let mutable private wordPushGlobalThisAddr = 0L
let mutable private wordLoadEnvSlotAddr = 0L
let mutable private wordDropAddr = 0L
let mutable private wordDropPushUndefinedAddr = 0L
let mutable private wordBuiltinCall1RaxAddr = 0L
let mutable private wordBuiltinCall3RdiRsiRdxAddr = 0L
let mutable private wordUnsupportedAddr = 0L
let mutable private wordHeapIsFalsyAddr = 0L
let mutable private wordSemanticReadAddr = 0L
let mutable private wordSemanticWriteAddr = 0L
let mutable private wordSemanticWriteICAddr = 0L
let mutable private wordSemanticNamedReadICAddr = 0L
let mutable private wordSemanticNamedWriteICAddr = 0L
// The strict-mode variants of the three write words (their slow paths refuse a store
// OrdinarySet would refuse with a TypeError: the `_strict` builtins).
let mutable private wordSemanticWriteStrictAddr = 0L
let mutable private wordSemanticWriteICStrictAddr = 0L
let mutable private wordSemanticNamedWriteICStrictAddr = 0L
let mutable private wordMethodNamedReadICAddr = 0L
let mutable private wordMethodValueReadAddr = 0L
let mutable private wordGlobalBindingReadICAddr = 0L
let mutable private wordGlobalBindingTypeofReadICAddr = 0L
let mutable private wordGlobalVarDeclareAddr = 0L
let mutable private wordSemanticGlobalNamedWriteICAddr = 0L
let private wordGlobalDeclarationAddrs = Array.zeroCreate<int64> 6
let mutable private wordGlobalLexicalInitAddr = 0L
let mutable private wordGlobalBindingDeleteAddr = 0L
let mutable private wordSemanticCallAddr = 0L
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
let mutable private wordSemanticThrowAddr = 0L
let mutable private wordForInKeysAddr = 0L
let mutable private wordPropertyDeleteKeyAddr = 0L
let mutable private wordDeleteByValueKeyAddr = 0L
let mutable private wordAddAddr = 0L
let mutable private wordTypeofAddr = 0L
let mutable private wordPushNumberAddr = 0L
let mutable private wordForceMinorGcAddr = 0L
let mutable private wordCollectForInlineAllocationAddr = 0L
let mutable private wordCollectForProgramAllocationAddr = 0L
let mutable private wordRestoreSuspendFrameAddr = 0L
let mutable private wordObjectGetOwnPropertyDescriptorAddr = 0L

let private stackCacheActive (emitter: ThreadedEmitter) =
    emitter.StackCacheEnabled

let private emitFlushStackCache (emitter: ThreadedEmitter) =
    if stackCacheActive emitter then
        match emitter.StackCacheDepth with
        | depth when depth >= 2 ->
            emitter.Buffer.MovMemDisp8Reg(Reg.R13, -16y, Reg.RDX)
            emitter.Buffer.MovMemDisp8Reg(Reg.R13, -8y, Reg.RAX)
            emitter.StackCacheDepth <- 0
        | 1 ->
            emitter.Buffer.MovMemDisp8Reg(Reg.R13, -8y, Reg.RAX)
            emitter.StackCacheDepth <- 0
        | _ ->
            emitter.StackCacheDepth <- 0
    else
        emitter.StackCacheDepth <- 0

module B4Frame = Js.Runtime.Context.BaselineFrame
let private envFrameDisp = B4Frame.EnvDisp
let private valueStackBaseDisp = B4Frame.EvalBaseDisp
let private localRootTableDisp = B4Frame.LocalTableDisp
let private localRootCountDisp = B4Frame.LocalCountDisp
// JS_B4_STACK_CHECK=1 diagnostic: shadow copy of the body RSP. Threaded words
// must be RSP-neutral; the check at every threaded call site compares live RSP
// against this slot and ud2s on drift (perf-mapped rip names the call site).
// Re-saved at the legitimate inline RSP transitions (try push/pop, catch entry).
let private rspCheckDisp = -72
let private effectCheckDisp = -80

let private stackCheckEnabledLazy =
    lazy (System.Environment.GetEnvironmentVariable("JS_B4_STACK_CHECK") = "1")

let private effectCheckEnabledLazy =
    lazy (System.Environment.GetEnvironmentVariable("JS_B4_EFFECT_CHECK") = "1")

let private initialInternalLocalBytes () =
    if effectCheckEnabledLazy.Value then -effectCheckDisp else -rspCheckDisp

/// JS_B4_STACK_CHECK=1: re-save the body RSP into the shadow slot at a
/// legitimate inline RSP transition (prologue, try push/pop, catch entry).
let private emitRspCheckSave (buf: CodeBuffer) =
    if stackCheckEnabledLazy.Value then
        buf.MovMemDisp32Reg(Reg.RBP, rspCheckDisp, Reg.RSP)

/// JS_B4_STACK_CHECK=1, invariant I1 of docs/SUSPENSION-DESIGN.md: at a statement
/// boundary the eval stack is empty, i.e. R13 equals the value-stack base. Handler
/// records capture R13 and finally completions are entered by jumps from several
/// eval-stack contexts, so both rely on it. ud2 on violation.
let private emitValueStackAtBaseCheck (buf: CodeBuffer) =
    if stackCheckEnabledLazy.Value then
        buf.MovRegMemDisp8(Reg.R11, Reg.RBP, (int8 valueStackBaseDisp))
        buf.CmpRegReg(Reg.R13, Reg.R11)
        buf.Emit([| 0x74uy; 0x02uy |])  // je +2
        buf.Emit([| 0x0Fuy; 0x0Buy |])  // ud2

let private emitValueStackDepthCheckCountedSlots (buf: CodeBuffer) fixedSlots countReg =
    if stackCheckEnabledLazy.Value then
        buf.MovRegMemDisp8(Reg.R11, Reg.RBP, (int8 valueStackBaseDisp))
        buf.MovRegReg(Reg.R9, countReg)
        if fixedSlots <> 0 then
            buf.AddImm32(Reg.R9, fixedSlots)
        buf.ShlImm(Reg.R9, 3)
        buf.AddRegReg(Reg.R11, Reg.R9)
        buf.CmpRegReg(Reg.R13, Reg.R11)
        buf.Emit([| 0x73uy; 0x02uy |])  // jae +2
        buf.Emit([| 0x0Fuy; 0x0Buy |])  // ud2

let private callThreadedWord = X64.callReg Reg.R11

let private emitThreadedCallUnchecked (emitter: ThreadedEmitter) (target: int64) =
    // Diagnostic: threaded words must be RSP-neutral. Compare live RSP against
    // the shadow slot; drift since the previous checkpoint dies HERE with a
    // perf-mapped ud2 instead of a delayed stack-collision crash.
    if stackCheckEnabledLazy.Value then
        emitter.Buffer.MovRegMemDisp32(Reg.R11, Reg.RBP, rspCheckDisp)
        emitter.Buffer.CmpRegReg(Reg.RSP, Reg.R11)
        emitter.Buffer.Emit([| 0x74uy; 0x02uy |])  // je +2
        emitter.Buffer.Emit([| 0x0Fuy; 0x0Buy |])  // ud2
        // Value-stack underflow check: R13 must never sink below the value
        // stack base (body RSP). Underflow means a word popped operands that
        // were never pushed on this control path — the next word's result
        // store would land on a return-address slot (the observed ret-to-
        // undefined crash). jae = unsigned R13 >= base.
        emitter.Buffer.MovRegMemDisp8(Reg.R11, Reg.RBP, (int8 valueStackBaseDisp))
        emitter.Buffer.CmpRegReg(Reg.R13, Reg.R11)
        emitter.Buffer.Emit([| 0x73uy; 0x02uy |])  // jae +2
        emitter.Buffer.Emit([| 0x0Fuy; 0x0Buy |])  // ud2
    emitter.Buffer.MovImm64(Reg.R11, uint64 target)
    emitter.Buffer.Emit(callThreadedWord)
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

/// Record that the code from here on is that of statement `stmt` (when it has a source
/// position). Emits nothing.
let private notePosition (emitter: ThreadedEmitter) (stmt: obj) =
    match Js.Lang.Ast.StatementPositions.tryFind stmt with
    | null -> ()
    | position ->
        emitter.Positions.Add(struct(emitter.Buffer.Position, position.SourceId, position.Line, position.Column))

let private emitStoreCurrentBaselineFtIdxInline (emitter: ThreadedEmitter) (ftIdx: int) =
    emitter.Buffer.MovImm64(Reg.RAX, uint64 (int64 ftIdx))
    emitter.Buffer.MovMemDisp32Reg(Reg.R14, currentBaselineFtIdxDisp, Reg.RAX)

let private emitValueStackEffectSave (emitter: ThreadedEmitter) =
    if effectCheckEnabledLazy.Value then
        emitter.Buffer.MovMemDisp32Reg(Reg.RBP, effectCheckDisp, Reg.R13)

let private emitValueStackEffectCheck (emitter: ThreadedEmitter) deltaBytes =
    if effectCheckEnabledLazy.Value then
        emitter.Buffer.MovRegMemDisp32(Reg.R11, Reg.RBP, effectCheckDisp)
        if deltaBytes > 0 then
            emitter.Buffer.AddImm32(Reg.R11, deltaBytes)
        elif deltaBytes < 0 then
            emitter.Buffer.SubImm32(Reg.R11, (-deltaBytes))
        emitter.Buffer.CmpRegReg(Reg.R13, Reg.R11)
        emitter.Buffer.Emit([| 0x74uy; 0x02uy |])  // je +2
        emitter.Buffer.Emit([| 0x0Fuy; 0x0Buy |])  // ud2

let private emitThreadedCallWithValueStackEffect (emitter: ThreadedEmitter) target deltaBytes emitOperands =
    emitFlushStackCache emitter
    emitValueStackEffectSave emitter
    emitOperands()
    emitThreadedCallNoLiveCache emitter target
    emitValueStackEffectCheck emitter deltaBytes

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
        if emitter.Suspend.IsSome && name <> callerBaselineFtTemp then
            emitter.LocalRootDisps.Add disp |> ignore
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
    emitter.LocalRootDisps.Add disp |> ignore

let private localRootDisp (emitter: ThreadedEmitter) name =
    let disp = localDisp emitter name
    markLocalRootDisp emitter disp
    disp

let private emitEnterCurrentBaselineFtIdxInline (emitter: ThreadedEmitter) (ftIdx: int) =
    let callerFtDisp = localDisp emitter callerBaselineFtTemp
    emitter.Buffer.MovRegMemDisp32(Reg.RAX, Reg.R14, currentBaselineFtIdxDisp)
    emitter.Buffer.MovMemDisp32Reg(Reg.RBP, callerFtDisp, Reg.RAX)
    emitStoreCurrentBaselineFtIdxInline emitter ftIdx

let private emitRestoreCurrentBaselineFtIdxInline (emitter: ThreadedEmitter) =
    match emitter.Locals.TryGetValue callerBaselineFtTemp with
    | true, callerFtDisp ->
        emitter.Buffer.MovRegMemDisp32(Reg.R11, Reg.RBP, callerFtDisp)
        emitter.Buffer.MovMemDisp32Reg(Reg.R14, currentBaselineFtIdxDisp, Reg.R11)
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


// Both B4 descriptor kinds are four native words. The last field (eval end or
// argument count) is on the stack already. Publish only the completed record.
// R11 is the only scratch register, so all arguments and managed caller saves survive.
let private emitLinkRootDescriptor (buf: CodeBuffer) (kind: int64) =
    buf.Push(Reg.RBP)
    buf.MovImm64(Reg.R11, (uint64 kind))
    buf.Push(Reg.R11)
    buf.MovMemDisp32Reg(Reg.R14, gcRootSpillCountDisp, Reg.R11)
    buf.MovRegMemDisp32(Reg.R11, Reg.R14, gcRootSpillBaseDisp)
    buf.Push(Reg.R11)
    buf.MovMemDisp32Reg(Reg.R14, gcRootSpillBaseDisp, Reg.RSP)

let private emitPushValueStackRootFrame (buf: CodeBuffer) consumedBytes =
    // Threaded words can pop their operands before calling out. Include those
    // physical slots too; R13 itself can change after publication. No heap value
    // is copied or kept in a register by this descriptor.
    if consumedBytes = 0 then buf.Push(Reg.R13)
    else
        buf.MovRegReg(Reg.R11, Reg.R13)
        buf.AddImm32(Reg.R11, consumedBytes)
        buf.Push(Reg.R11)
    emitLinkRootDescriptor buf B4Frame.Kind

let private emitPushJsArgsRootFrame (buf: CodeBuffer) =
    // Includes the closure, excludes the separate receiver; the -2 walker
    // traces both. Only valid for a JS call, never the managed program entry.
    buf.MovRegMemDisp8(Reg.R11, Reg.RBP, 24y)
    buf.Push(Reg.R11)
    emitLinkRootDescriptor buf -2L

let private emitPopRootDescriptor (buf: CodeBuffer) =
    // Normal return: the collector updated the original slots. An exceptional
    // return restores the handler's saved link instead and needs no copy-back.
    buf.Emit(movRegMem Reg.R11 Reg.RSP)
    buf.MovMemDisp32Reg(Reg.R14, gcRootSpillBaseDisp, Reg.R11)
    buf.TestRegReg(Reg.R11, Reg.R11)
    buf.JeRel32(0)
    let noPrev = buf.Position - 4
    buf.MovRegMemDisp8(Reg.R11, Reg.R11, 8y)
    patchRel32 buf noPrev buf.Position
    buf.MovMemDisp32Reg(Reg.R14, gcRootSpillCountDisp, Reg.R11)
    buf.AddImm32(Reg.RSP, 32)

/// Visit declarations in slot order: a catch parameter follows the protected
/// body and precedes its handler's locals. Never enter a nested function.
let private iterDeclarations varsOnly body add =
    Walk.run (Walk.body body) (fun push node ->
        match node with
        | Walk.Declaration d -> if not varsOnly || d.Kind = Var then add d.Name
        | Walk.Statement(SFunctionDecl(name, _)) -> if not varsOnly then add name
        | Walk.Catch c ->
            if not varsOnly then Option.iter add c.Binding
            Walk.body c.Body push
        | Walk.Statement _ -> Walk.children push node
        | _ -> ()
        true) |> ignore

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

let private computeRestCandidateSet (restName: string) (fn: FuncDef) =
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
    Set.add restName directAliases

let private exprMentionsAny (names: Set<string>) (expr: Expr) =
    not (Walk.run (Walk.single (Walk.Expression expr)) (fun push node ->
        match node with
        | Walk.VariableRead name -> not (Set.contains name names)
        | Walk.Function _ -> true
        | _ -> Walk.children push node; true))

let private validateCandidateArgumentReads (candidates: Set<string>) (allowRead: Expr -> bool) (fn: FuncDef) =
    let valid =
        Walk.run (Walk.body fn.Body) (fun push node ->
            match node with
            | Walk.Expression e when allowRead e -> true
            // Making the Arguments object of an array that is never made.
            | Walk.Statement(SExpr(RealmIntrinsicCall Js.Lang.Ast.MakeArguments (EVar name :: _))) when Set.contains name candidates ->
                true
            // `r[0](x)` calls with the rest array as `this`: the array escapes,
            // so it must exist (the method-call emission reads the receiver).
            | Walk.Expression(ECall(ERead(EVar name, _, _), Some _, _, _, _)) when Set.contains name candidates ->
                false
            | Walk.VariableRead name | Walk.Statement(SFunctionDecl(name, _)) ->
                not (Set.contains name candidates)
            | Walk.Expression(EAssign(target, value)) ->
                push (Walk.Expression value)
                not (exprMentionsAny candidates target)
            | Walk.Declaration d when Set.contains d.Name candidates ->
                match d.Value with
                | Some(EVar name) ->
                    match fn.RestParameter with
                    | Some restName -> d.Name <> restName && name = restName
                    | None -> false
                | _ -> false
            | Walk.Catch c ->
                Walk.body c.Body push
                Option.forall (fun n -> not (Set.contains n candidates)) c.Binding
            | Walk.Function _ -> true
            | _ -> Walk.children push node; true)
    if valid then candidates else Set.empty

let private computeRestFrameReadNames (fn: FuncDef) =
    match fn.Kind, fn.RestParameter with
    | Ordinary, Some restName ->
        let candidates = computeRestCandidateSet restName fn
        let isAllowedRestRead = function
            | ERead(EVar name, Named "length", false) when Set.contains name candidates -> true
            | ERead(EVar name, Computed keyExpr, false) when Set.contains name candidates ->
                tryRestFrameReadIndexExpr keyExpr |> Option.isSome
            | _ -> false
        validateCandidateArgumentReads candidates isAllowedRestRead fn
    | _ -> Set.empty

[<Struct>]
type private FunctionChildRef = {
    DeclName: string option
    Fn: FuncDef
}

let private bodyChildRefs body =
    let refs = ResizeArray<FunctionChildRef>()
    Walk.run (Walk.body body) (fun push node ->
        match node with
        | Walk.Statement(SFunctionDecl(name, fn)) -> refs.Add { DeclName = Some name; Fn = fn }
        | Walk.Function fn -> refs.Add { DeclName = None; Fn = fn }
        | _ -> Walk.scopeChildren push node
        true) |> ignore
    refs

let private childFunctionReferencesAny names body =
    if Set.isEmpty names then false else
    let pending = Stack<FuncDef>()
    let addChildren body =
        let children = bodyChildRefs body
        for i = children.Count - 1 downto 0 do pending.Push children.[i].Fn
    addChildren body
    let mutable found = false
    while not found && pending.Count <> 0 do
        let fn = pending.Pop()
        found <- not (Walk.run (Walk.body fn.Body) (fun push node ->
            match node with
            | Walk.VariableRead name -> not (Set.contains name names)
            | Walk.Function _ -> true
            | _ -> Walk.children push node; true))
        if not found then addChildren fn.Body
    found

let private computeNumericLocals (excludedNames: Set<string>) (fn: FuncDef) =
    let banned = HashSet<string>(excludedNames, StringComparer.Ordinal)
    for p in fn.Parameters do banned.Add p |> ignore
    Option.iter (fun n -> banned.Add n |> ignore) fn.SelfBinding
    Option.iter (fun n -> banned.Add n |> ignore) fn.CalleeBinding
    let decls = HashSet<string>(StringComparer.Ordinal)
    let assigns = System.Collections.Generic.Dictionary<string, ResizeArray<Expr>>(StringComparer.Ordinal)
    let addAssign name expr =
        let list =
            match assigns.TryGetValue name with
            | true, l -> l
            | false, _ ->
                let l = ResizeArray<Expr>()
                assigns.[name] <- l
                l
        list.Add expr
    Walk.run (Walk.body fn.Body) (fun push node ->
        match node with
        | Walk.Statement(SLoop(_, (ForIn | ForOf), initOpt, condOpt, stepOpt, body)) ->
            Option.iter (fun initStmt ->
                Walk.run (Walk.single (Walk.Statement initStmt)) (fun push2 n2 ->
                    match n2 with
                    | Walk.Declaration d -> banned.Add d.Name |> ignore
                    | Walk.VariableRead n -> banned.Add n |> ignore
                    | Walk.Expression(EAssign(EVar n, _)) -> banned.Add n |> ignore
                    | Walk.Function _ -> ()
                    | _ -> Walk.children push2 n2
                    true) |> ignore) initOpt
            Option.iter (Walk.Expression >> push) condOpt
            Option.iter (Walk.Expression >> push) stepOpt
            Walk.body body push
        | Walk.Declaration d ->
            match d.Value with
            | Some value ->
                decls.Add d.Name |> ignore
                addAssign d.Name value
                push (Walk.Expression value)
            | None ->
                banned.Add d.Name |> ignore
        | Walk.Catch c ->
            Option.iter (fun n -> banned.Add n |> ignore) c.Binding
            Walk.body c.Body push
        | Walk.Expression(EAssign(target, value)) ->
            match target with
            | EVar n -> addAssign n value
            | _ -> ()
            push (Walk.Expression value)
        | Walk.Statement(SFunctionDecl(name, _)) ->
            banned.Add name |> ignore
        | Walk.Function _ -> ()
        | _ -> Walk.children push node
        true) |> ignore
    let nonBannedCandidates =
        decls
        |> Seq.filter (fun n -> not (banned.Contains n))
        |> Set.ofSeq
    let capturedByChild =
        if Set.isEmpty nonBannedCandidates then Set.empty
        else
            nonBannedCandidates
            |> Set.filter (fun n -> childFunctionReferencesAny (Set.singleton n) fn.Body)
    let mutSet = ref (Set.difference nonBannedCandidates capturedByChild)
    let rec isNumericExpr (nums: Set<string>) = function
        | ELiteral(LNumber _) -> true
        | EVar name -> Set.contains name nums
        | EUnary((Js.Lang.Ast.PreInc | Js.Lang.Ast.PreDec | Js.Lang.Ast.PostInc | Js.Lang.Ast.PostDec | Js.Lang.Ast.Pos | Js.Lang.Ast.Neg | Js.Lang.Ast.BitNot | Js.Lang.Ast.ToNumeric), inner) ->
            isNumericExpr nums inner
        | EBinary((Js.Lang.Ast.Add | Js.Lang.Ast.Sub | Js.Lang.Ast.Mul | Js.Lang.Ast.Div | Js.Lang.Ast.Mod | Js.Lang.Ast.Exp | Js.Lang.Ast.BitAnd | Js.Lang.Ast.BitOr | Js.Lang.Ast.BitXor | Js.Lang.Ast.Shl | Js.Lang.Ast.Shr | Js.Lang.Ast.UShr), a, b) ->
            isNumericExpr nums a && isNumericExpr nums b
        | EAssign(EVar _, rhs) -> isNumericExpr nums rhs
        | _ -> false
    let mutable changed = true
    while changed do
        changed <- false
        let current = mutSet.Value
        let next =
            current
            |> Set.filter (fun name ->
                match assigns.TryGetValue name with
                | true, rhss -> rhss |> Seq.forall (isNumericExpr current)
                | false, _ -> false)
        if next.Count <> current.Count then
            mutSet.Value <- next
            changed <- true
    mutSet.Value

let private isPlainNumericIndexExpr (numericLocals: Set<string>) =
    let rec isNumeric = function
        | ELiteral(LNumber _) -> true
        | EVar name -> Set.contains name numericLocals
        | EUnary((Js.Lang.Ast.PreInc | Js.Lang.Ast.PreDec | Js.Lang.Ast.PostInc | Js.Lang.Ast.PostDec | Js.Lang.Ast.Pos | Js.Lang.Ast.Neg | Js.Lang.Ast.BitNot | Js.Lang.Ast.ToNumeric), inner) ->
            isNumeric inner
        | EBinary((Js.Lang.Ast.Add | Js.Lang.Ast.Sub | Js.Lang.Ast.Mul | Js.Lang.Ast.Div | Js.Lang.Ast.Mod | Js.Lang.Ast.Exp | Js.Lang.Ast.BitAnd | Js.Lang.Ast.BitOr | Js.Lang.Ast.BitXor | Js.Lang.Ast.Shl | Js.Lang.Ast.Shr | Js.Lang.Ast.UShr), a, b) ->
            isNumeric a && isNumeric b
        | EAssign(EVar _, rhs) -> isNumeric rhs
        | _ -> false
    isNumeric

let private computePlainArgumentsNames (fn: FuncDef) (restFrameReadNames: Set<string>) =
    match fn.Kind, fn.RestParameter with
    | Ordinary, Some restName when Set.isEmpty restFrameReadNames ->
        let candidates = computeRestCandidateSet restName fn
        let numericLocals = computeNumericLocals candidates fn
        let isNumericIndex = isPlainNumericIndexExpr numericLocals
        let isAllowedPlainRead = function
            | ERead(EVar name, Named "length", false) when Set.contains name candidates -> true
            | ERead(EVar name, Computed keyExpr, false) when Set.contains name candidates ->
                isNumericIndex keyExpr && not (exprMentionsAny candidates keyExpr)
            | _ -> false
        validateCandidateArgumentReads candidates isAllowedPlainRead fn
    | _ -> Set.empty

let private collectEscapingFunctionRefs body =
    let mutable names = Set.empty
    Walk.run (Walk.body body) (fun push node ->
        match node with
        | Walk.VariableRead name -> names <- Set.add name names
        | Walk.Function _ -> ()
        | Walk.Expression(ECall(EVar _, receiver, args, _, _)) ->
            receiver |> Option.iter (Walk.Expression >> push)
            for arg in args do push (Walk.Expression arg)
        | _ -> Walk.children push node
        true) |> ignore
    names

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

// Shared read-only empties for leaf/deferred nodes (must never be mutated).
let private emptyReadOnlyHashSet = HashSet<string>(StringComparer.Ordinal)
let private emptyReadOnlyEnvSlots = Dictionary<string, int>(StringComparer.Ordinal)
let private emptyReadOnlyBindings = Dictionary<string, BindingRef>(StringComparer.Ordinal)
let private emptyReadOnlyChildByFunction = Dictionary<FuncDef, FunctionLayout>(HashIdentity.Reference)
let private emptyFunctionLayouts = Array.empty<FunctionLayout>

let private isHeaderLocal (fn: FuncDef) (name: string) =
    match fn.SelfBinding, fn.CalleeBinding, fn.RestParameter with
    | Some s, _, _ when s = name -> true
    | _, Some c, _ when c = name -> true
    | _, _, Some r when r = name -> true
    | _ ->
        let rec loop = function
            | [] -> false
            | p :: rest -> p = name || loop rest
        loop fn.Parameters

let private differenceNameHashSet (left: HashSet<string>) (right: HashSet<string>) =
    let result = HashSet<string>(left, StringComparer.Ordinal)
    result.ExceptWith(right)
    result

let private collectLayoutBodyInfo (body: Stmt list) =
    let childFns = ResizeArray<FuncDef>()
    let refs = newNameHashSet()
    let decls = newNameHashSet()
    let collect node =
        match node with
        | Walk.Function fn -> childFns.Add fn
        | Walk.VariableRead name -> refs.Add name |> ignore
        | Walk.Declaration d -> decls.Add d.Name |> ignore
        | Walk.Statement(SFunctionDecl(name, _)) -> decls.Add name |> ignore
        | Walk.Catch c -> Option.iter (fun name -> decls.Add name |> ignore) c.Binding
        | _ -> ()
    // Small trees need no scratch array. At a fixed depth switch the whole
    // subtree to the worklist; both routes enumerate the same scope edges.
    let mutable depth = 0
    let rec scan node =
        collect node
        if depth < 16 then
            depth <- depth + 1
            Walk.scopeChildren scan node
            depth <- depth - 1
        else
            Walk.run (fun push -> Walk.scopeChildren push node) (fun push child ->
                collect child
                Walk.scopeChildren push child
                true) |> ignore
    Walk.body body scan
    childFns.ToArray(), refs, decls

let private collectRootDecls (body: Stmt list) =
    let decls = newNameHashSet()
    let vars = newNameHashSet()
    Walk.run (Walk.body body) (fun push node ->
        match node with
        | Walk.Declaration d ->
            decls.Add d.Name |> ignore
            if d.Kind = Var then vars.Add d.Name |> ignore
        | Walk.Statement(SFunctionDecl(name, _)) -> decls.Add name |> ignore
        | Walk.Catch c ->
            Option.iter (fun name -> decls.Add name |> ignore) c.Binding
            Walk.body c.Body push
        | Walk.Statement _ -> Walk.children push node
        | _ -> ()
        true) |> ignore
    decls, vars


type private RawFunctionLayout = {
    Fn: FuncDef option
    Locals: HashSet<string>
    DirectRefs: HashSet<string>
    UpwardRefs: HashSet<string>
    CapturedLocals: HashSet<string>
    Children: RawFunctionLayout array
    IsDeferredStub: bool
    HasBodyDecls: bool
}
[<Struct>]
type private LayoutWork =
    | VisitLayout of RawFunctionLayout array * int * FuncDef option
    | FinishLayout of RawFunctionLayout

let private emptyRawChildren = Array.empty<RawFunctionLayout>

let private analyzeFunctionTree (rootFunction: FuncDef option) (locals: HashSet<string>) (body: Stmt list) =
    // Allocate the child array on entry; publish upward captures only on exit.
    let root = Array.zeroCreate<RawFunctionLayout> 1
    let work = Stack<LayoutWork>()
    work.Push(VisitLayout(root, 0, rootFunction))
    while work.Count > 0 do
        match work.Pop() with
        | VisitLayout(target, slot, fnOpt) ->
            match fnOpt with
            | Some fn when (match fn.Body with [SDeferredBody _] -> true | _ -> false) ->
                let refs =
                    match fn.Body with
                    | [SDeferredBody(r, _)] -> r
                    | _ -> []
                let mutable upwardRefs = emptyReadOnlyHashSet
                for name in refs do
                    if not (isHeaderLocal fn name) then
                        if obj.ReferenceEquals(upwardRefs, emptyReadOnlyHashSet) then
                            upwardRefs <- newNameHashSet()
                        upwardRefs.Add name |> ignore
                target.[slot] <- {
                    Fn = Some fn
                    Locals = emptyReadOnlyHashSet
                    DirectRefs = emptyReadOnlyHashSet
                    UpwardRefs = upwardRefs
                    CapturedLocals = emptyReadOnlyHashSet
                    Children = emptyRawChildren
                    IsDeferredStub = true
                    HasBodyDecls = false
                }
            | _ ->
                let body = match fnOpt with Some fn -> fn.Body | None -> body
                let childFns, refs, bodyDecls = collectLayoutBodyInfo body
                let hasBodyDecls = bodyDecls.Count > 0
                let locals =
                    match fnOpt with
                    | None -> locals
                    | Some fn ->
                        Option.iter (fun name -> bodyDecls.Add name |> ignore) fn.SelfBinding
                        Option.iter (fun name -> bodyDecls.Add name |> ignore) fn.CalleeBinding
                        for name in fn.Parameters do bodyDecls.Add name |> ignore
                        Option.iter (fun name -> bodyDecls.Add name |> ignore) fn.RestParameter
                        bodyDecls
                let directRefs = if fnOpt.IsNone && childFns.Length = 0 then emptyNameHashSet() else refs
                let children = if childFns.Length = 0 then emptyRawChildren else Array.zeroCreate childFns.Length
                let upwardRefs = newNameHashSet()
                for name in directRefs do
                    if not (locals.Contains name) then upwardRefs.Add name |> ignore
                let captured = if childFns.Length = 0 then emptyReadOnlyHashSet else newNameHashSet()
                let node = {
                    Fn = fnOpt; Locals = locals; DirectRefs = directRefs
                    UpwardRefs = upwardRefs; CapturedLocals = captured; Children = children
                    IsDeferredStub = false; HasBodyDecls = hasBodyDecls
                }
                target.[slot] <- node
                if childFns.Length > 0 then
                    work.Push(FinishLayout node)
                    for i = childFns.Length - 1 downto 0 do
                        work.Push(VisitLayout(children, i, Some childFns.[i]))
        | FinishLayout node ->
            for child in node.Children do
                for name in child.UpwardRefs do
                    if node.Locals.Contains name then node.CapturedLocals.Add name |> ignore
                    else node.UpwardRefs.Add name |> ignore
    root.[0]

let private buildFunctionLayouts tiering parentEnvs rootRaw =
    let root = Array.zeroCreate<FunctionLayout> 1
    let work = Stack<struct (Dictionary<string, int> list * RawFunctionLayout * FunctionLayout array * int * Dictionary<FuncDef,FunctionLayout> option)>()
    work.Push(struct (parentEnvs, rootRaw, root, 0, None))
    while work.Count > 0 do
        let struct (ancestors, raw, target, slot, parentIndex) = work.Pop()
        if raw.IsDeferredStub then
            let layout = {
                Function = raw.Fn
                Tiering = tiering
                Locals = emptyReadOnlyHashSet
                CapturedLocals = emptyReadOnlyHashSet
                EnvSlots = emptyReadOnlyEnvSlots
                ParentEnvs = ancestors
                Bindings = emptyReadOnlyBindings
                Children = emptyFunctionLayouts
                ChildByFunction = emptyReadOnlyChildByFunction
                NeedsEnv = false
                HasBodyDecls = false
            }
            target.[slot] <- layout
            match raw.Fn, parentIndex with
            | Some fn, Some index -> index.[fn] <- layout
            | _ -> ()
        else
            let envSlots =
                if raw.CapturedLocals.Count = 0 then emptyReadOnlyEnvSlots
                else
                    let d = Dictionary<string, int>(raw.CapturedLocals.Count, StringComparer.Ordinal)
                    let mutable i = 0
                    for name in raw.CapturedLocals do
                        d.[name] <- i
                        i <- i + 1
                    d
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
                    let firstParentDepth = if envSlots.Count > 0 then 1 else 0
                    find firstParentDepth ancestors
            let bindings =
                if raw.DirectRefs.Count = 0 then emptyReadOnlyBindings
                else
                    let d = Dictionary<string, BindingRef>(raw.DirectRefs.Count, StringComparer.Ordinal)
                    for name in raw.DirectRefs do
                        d.[name] <- resolve name
                    d
            // Only functions that actually allocate an environment object appear
            // in the runtime parent-env chain. No-env intermediate functions pass
            // their current env pointer straight through to child closures, so
            // counting an empty layout here shifts captured parent bindings by one
            // depth and breaks nested callbacks.
            let childAncestors =
                if envSlots.Count > 0 then envSlots :: ancestors else ancestors
            let children =
                if raw.Children.Length = 0 then emptyFunctionLayouts
                else Array.zeroCreate raw.Children.Length
            let childByFunction =
                if raw.Children.Length = 0 then emptyReadOnlyChildByFunction
                else Dictionary<FuncDef, FunctionLayout>(raw.Children.Length, HashIdentity.Reference)
            let layout = {
                Function = raw.Fn
                Tiering = tiering
                Locals = raw.Locals
                CapturedLocals = raw.CapturedLocals
                EnvSlots = envSlots
                ParentEnvs = ancestors
                Bindings = bindings
                Children = children
                ChildByFunction = childByFunction
                NeedsEnv = envSlots.Count > 0
                HasBodyDecls = raw.HasBodyDecls
            }
            target.[slot] <- layout
            match raw.Fn, parentIndex with
            | Some fn, Some index -> index.[fn] <- layout
            | _ -> ()
            for i = raw.Children.Length - 1 downto 0 do
                work.Push(struct (childAncestors, raw.Children.[i], children, i, Some childByFunction))
    root.[0]

let private analyzeProgram tiering (program: Program) =
    let rootDecls, rootVars = collectRootDecls program.Body
    let rootGlobalVars =
        match program.Kind with
        | Script ->
            let globals = rootVars
            for name, _ in program.ScriptLexicalDecls do
                globals.Add name |> ignore
            for name in program.SyntheticLocals do
                globals.Remove name |> ignore
            globals
        | Module -> emptyNameHashSet()
    let rootLocals = differenceNameHashSet rootDecls rootGlobalVars
    let raw = analyzeFunctionTree None rootLocals program.Body
    buildFunctionLayouts tiering [] raw

/// Each operand runs above a known number of values already on the eval
/// stack. Propagate that offset downwards and take a single global maximum.
let private stmtListValueStackSlots (stmts: Stmt list) =
    let mutable high = 1
    let mutable pending : Stack<struct (int * Walk.Node)> = null
    let rec visitNode depth (n: int) (node: Walk.Node) =
        high <- max high (n + 1)
        if depth >= 32 then
            if isNull pending then pending <- Stack<struct (int * Walk.Node)>()
            pending.Push(struct (n, node))
        else
            let d1 = depth + 1
            let visitArgs offset items =
                let mutable i = 0
                for item in items do
                    visitNode d1 (offset + i) (Walk.Expression item)
                    i <- i + 1
            match node with
            | Walk.Expression e ->
                match e with
                | EVar _ | EThis | ELiteral _ | EFunction _ | EGlobalThis | EIntrinsic _ -> ()
                | ESequence vs -> for v in vs do visitNode d1 n (Walk.Expression v)
                | EBuiltinCall(_, vs) | EArray vs -> visitArgs n vs
                | EObject props ->
                    match tryStaticObjectLiteralNames props with
                    | Some _ ->
                        let mutable i = 0
                        for _, v in props do
                            visitNode d1 (n + i) (Walk.Expression v)
                            i <- i + 1
                    | None ->
                        for k, v in props do
                            match k with
                            | Computed key ->
                                visitNode d1 (n + 2) (Walk.Expression key)
                                visitNode d1 (n + 3) (Walk.Expression v)
                            | _ -> visitNode d1 (n + 2) (Walk.Expression v)
                | ERead(b,k,_) | EDelete(b,k) ->
                    visitNode d1 n (Walk.Expression b)
                    match k with Computed key -> visitNode d1 (n + 1) (Walk.Expression key) | _ -> ()
                | EWrite(b,k,v,_) ->
                    visitNode d1 n (Walk.Expression b)
                    match k with
                    | Computed key ->
                        visitNode d1 (n + 1) (Walk.Expression key)
                        visitNode d1 (n + 2) (Walk.Expression v)
                    | _ -> visitNode d1 (n + 1) (Walk.Expression v)
                | ECall(ERead(b,k,false), Some _, vs, Method, _) ->
                    visitNode d1 n (Walk.Expression b)
                    match k with Computed key -> visitNode d1 (n + 2) (Walk.Expression key) | _ -> ()
                    high <- max high (n + 2)
                    visitArgs (n + 2) vs
                | ECall(f,r,vs,_,_) ->
                    visitNode d1 n (Walk.Expression f)
                    match r with Some receiver -> visitNode d1 (n + 1) (Walk.Expression receiver) | None -> ()
                    high <- max high (n + 2)
                    visitArgs (n + 2) vs
                | EUnary(_,v) -> visitNode d1 n (Walk.Expression v)
                | EAwait(_,v) -> visitNode d1 (n + 3) (Walk.Expression v)
                | EYield(_,v) ->
                    high <- max high (n + 4)
                    match v with Some value -> visitNode d1 (n + 3) (Walk.Expression value) | None -> ()
                | EYieldStar(_,v) ->
                    high <- max high (n + 4)
                    visitNode d1 (n + 2) (Walk.Expression v)
                | EBinary((Js.Lang.Ast.And | Js.Lang.Ast.Or | Js.Lang.Ast.NullCoalesce), a, b) ->
                    visitNode d1 n (Walk.Expression a)
                    visitNode d1 n (Walk.Expression b)
                | EBinary(_,a,b) | EAssign(a,b) ->
                    visitNode d1 n (Walk.Expression a)
                    visitNode d1 (n + 1) (Walk.Expression b)
                | EConditional(c,t,f) ->
                    visitNode d1 n (Walk.Expression c)
                    visitNode d1 n (Walk.Expression t)
                    visitNode d1 n (Walk.Expression f)
            | Walk.Statement(SSwitch(e,cases)) ->
                visitNode d1 0 (Walk.Expression e)
                for c in cases do
                    match c.Test with Some t -> visitNode d1 1 (Walk.Expression t) | None -> ()
                    for s in c.Body do visitNode d1 0 (Walk.Statement s)
            | Walk.Statement(SLoop(_,ForOf,i,c,step,body)) ->
                high <- max high 4
                match i with Some s -> visitNode d1 0 (Walk.Statement s) | None -> ()
                match c with Some e -> visitNode d1 2 (Walk.Expression e) | None -> ()
                match step with Some e -> visitNode d1 0 (Walk.Expression e) | None -> ()
                for s in body do visitNode d1 0 (Walk.Statement s)
            | Walk.Statement(SFunctionDecl _) -> ()
            | _ -> Walk.children (fun child -> visitNode d1 0 child) node
    for s in stmts do visitNode 0 0 (Walk.Statement s)
    if not (isNull pending) then
        let expr offset e = pending.Push(struct (offset, Walk.Expression e))
        let stmt s = pending.Push(struct (0, Walk.Statement s))
        let args offset items = List.iteri (fun i e -> expr (offset + i) e) items
        while pending.Count > 0 do
            let struct (n, node) = pending.Pop()
            high <- max high (n + 1)
            match node with
            | Walk.Expression e ->
                match e with
                | EVar _ | EThis | ELiteral _ | EFunction _ | EGlobalThis | EIntrinsic _ -> ()
                | ESequence vs -> List.iter (expr n) vs
                | EBuiltinCall(_, vs) | EArray vs -> args n vs
                | EObject props ->
                    match tryStaticObjectLiteralNames props with
                    | Some _ -> props |> List.iteri (fun i (_, v) -> expr (n + i) v)
                    | None ->
                        for k, v in props do
                            match k with
                            | Computed key -> expr (n + 2) key; expr (n + 3) v
                            | _ -> expr (n + 2) v
                | ERead(b,k,_) | EDelete(b,k) ->
                    expr n b
                    match k with Computed key -> expr (n + 1) key | _ -> ()
                | EWrite(b,k,v,_) ->
                    expr n b
                    match k with
                    | Computed key -> expr (n + 1) key; expr (n + 2) v
                    | _ -> expr (n + 1) v
                | ECall(ERead(b,k,false), Some _, vs, Method, _) ->
                    expr n b
                    match k with Computed key -> expr (n + 2) key | _ -> ()
                    high <- max high (n + 2)
                    args (n + 2) vs
                | ECall(f,r,vs,_,_) ->
                    expr n f; Option.iter (expr (n + 1)) r
                    high <- max high (n + 2)
                    args (n + 2) vs
                | EUnary(_,v) -> expr n v
                | EAwait(_,v) -> expr (n + 3) v
                | EYield(_,v) -> high <- max high (n + 4); Option.iter (expr (n + 3)) v
                | EYieldStar(_,v) -> high <- max high (n + 4); expr (n + 2) v
                | EBinary((Js.Lang.Ast.And | Js.Lang.Ast.Or | Js.Lang.Ast.NullCoalesce), a, b) -> expr n a; expr n b
                | EBinary(_,a,b) | EAssign(a,b) -> expr n a; expr (n + 1) b
                | EConditional(c,t,f) -> expr n c; expr n t; expr n f
            | Walk.Statement(SSwitch(e,cases)) ->
                expr 0 e
                for c in cases do Option.iter (expr 1) c.Test; List.iter stmt c.Body
            | Walk.Statement(SLoop(_,ForOf,i,c,step,body)) ->
                high <- max high 4
                Option.iter stmt i; Option.iter (expr 2) c; Option.iter (expr 0) step; List.iter stmt body
            | Walk.Statement(SFunctionDecl _) -> ()
            | _ -> Walk.children (fun child -> pending.Push(struct (0,child))) node
    high

let private taggedLiteralBits = function
    | LUndefined -> Some(int64 Js.Value.Tagged.jsUndefined)
    | LNull -> Some(int64 Js.Value.Tagged.jsNull)
    | LBool value -> Some(int64 (Js.Value.Tagged.mkBool value))
    // -0 is integral and in range, but no Smi holds it: it is pushed as a heap number.
    | LNumber n when Double.IsFinite n && Math.Truncate n = n && n >= -268435456.0 && n <= 268435455.0
                     && not (n = 0.0 && Double.IsNegative n) ->
        Some(int64 (Js.Value.Tagged.mkSmi (int32 n)))
    // An elided array-literal element: the hole marker an array element slot holds.
    | LHole -> Some 7L
    | _ -> None

let private getNameSymbol (value: string) =
    // Keep the diagnostics hash table warm even when this name is used by a
    // non-IC property path.
    let struct(sym, _, hash) = Js.Runtime.NameSymbols.internNameInfo value
    Js.Runtime.StructuredClone.registerPropertyNameWithHash hash value
    sym

let private getPropertyNameOffset (value: string) =
    let struct(_, bits, hash) = Js.Runtime.NameSymbols.internNameInfo value
    Js.Runtime.StructuredClone.registerPropertyNameWithHash hash value
    int64 bits

let private getInternedStringBits (value: string) =
    getPropertyNameOffset value

let private emitTypeErrorDiagFromICSlot (buf: CodeBuffer) (reason: int64) =
    buf.MovRegMemDisp8(Reg.RCX, Reg.R9, (sbyte Js.Runtime.Context.ICDataPropHashOffset))
    buf.MovImm64(Reg.RDX, Js.IR.LowCodeGen.typeErrorDiagPropHashAddr)
    buf.Emit(movMemReg Reg.RDX Reg.RCX)
    buf.MovImm64(Reg.RDX, Js.IR.LowCodeGen.typeErrorDiagReasonAddr)
    buf.MovImm64(Reg.RCX, (uint64 reason))
    buf.Emit(movMemReg Reg.RDX Reg.RCX)
    buf.MovImm64(Reg.RDX, Js.IR.LowCodeGen.typeErrorDiagAuxAddr)
    buf.Emit(movMemReg Reg.RDX Reg.RDI)
    buf.MovImm64(Reg.RDX, Js.IR.LowCodeGen.typeErrorDiagCallSiteAddr)
    buf.XorRegReg(Reg.RCX, Reg.RCX)
    buf.Emit(movMemReg Reg.RDX Reg.RCX)

/// Global binding ICs are keyed by name within the active world. Ordinary
/// property ICs are allocated per emitted site below;
/// sharing one slot for all `obj.x` sites makes unrelated receiver shapes evict
/// each other.
let private globalICSlotByName =
    System.Collections.Generic.Dictionary<string, int64>(StringComparer.Ordinal)

let private allNamedICSlots = ResizeArray<int64>()

let private writeNamedICMetadata (name: string) (addr: int64) =
    let struct(_, nameStr, propHash) = Js.Runtime.NameSymbols.internNameInfo name
    Js.Runtime.StructuredClone.registerPropertyNameWithHash propHash name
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
    match globalICSlotByName.TryGetValue name with
    | true, addr -> addr
    | _ ->
        let addr = int64 (Js.Compile.IcSlots.allocICSlot())
        writeNamedICMetadata name addr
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
    // The arena-tail name string belongs to its world. Sharing a slot with code
    // compiled in another world would overwrite that identity even after its
    // shape payload was invalidated. Existing code keeps its original slots.
    bumpGlobalLexicalEpoch ()
    globalICSlotByName.Clear()
    for slotAddr in allNamedICSlots do
        let addr = nativeint slotAddr
        Marshal.WriteInt32(addr + 0n, 0)
        Marshal.WriteInt32(addr + 4n, 0)
        for entryOffset in [ 8n; 24n; 40n; 56n ] do
            Marshal.WriteInt64(addr + entryOffset, 0xDEADBEEFL)
            Marshal.WriteInt32(addr + entryOffset + 8n, 0)
            Marshal.WriteInt32(addr + entryOffset + 12n, 0)

let resetProcessLocalCachesForTesting () =
    // FuncTable.reset has already cleared all code addresses and tier cells.
    pendingTierSites.Clear()
    committedTierSites.Clear()
    tierWitnesses.Clear()
    pendingLazyFunctions.Clear()
    builtinAddrCache.Clear()
    binaryWordAddrCache.Clear()
    unaryWordAddrCache.Clear()
    nullaryWordAddrCache.Clear()
    multiArgWordAddrCache.Clear()
    binaryCachedWordAddrCache.Clear()
    unaryCachedWordAddrCache.Clear()
    typeofCompareWordAddrCache.Clear()
    stackCacheWordAddrCache.Clear()
    rootDispTableCache.Clear()
    bumpGlobalLexicalEpoch ()
    globalICSlotByName.Clear()
    bumpGlobalLexicalEpoch ()
    allNamedICSlots.Clear()
    wordPushGlobalThisAddr <- 0L
    wordLoadEnvSlotAddr <- 0L
    wordDropAddr <- 0L
    wordDropPushUndefinedAddr <- 0L
    wordBuiltinCall1RaxAddr <- 0L
    wordBuiltinCall3RdiRsiRdxAddr <- 0L
    wordUnsupportedAddr <- 0L
    wordHeapIsFalsyAddr <- 0L
    wordSemanticReadAddr <- 0L
    wordSemanticWriteAddr <- 0L
    wordSemanticWriteICAddr <- 0L
    wordSemanticNamedReadICAddr <- 0L
    wordSemanticNamedWriteICAddr <- 0L
    wordSemanticWriteStrictAddr <- 0L
    wordSemanticWriteICStrictAddr <- 0L
    wordSemanticNamedWriteICStrictAddr <- 0L
    wordMethodNamedReadICAddr <- 0L
    wordMethodValueReadAddr <- 0L
    wordGlobalBindingReadICAddr <- 0L
    wordGlobalBindingTypeofReadICAddr <- 0L
    wordGlobalVarDeclareAddr <- 0L
    wordSemanticGlobalNamedWriteICAddr <- 0L
    Array.Clear(wordGlobalDeclarationAddrs, 0, wordGlobalDeclarationAddrs.Length)
    wordGlobalLexicalInitAddr <- 0L
    wordGlobalBindingDeleteAddr <- 0L
    wordSemanticCallAddr <- 0L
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
    wordSemanticThrowAddr <- 0L
    wordForInKeysAddr <- 0L
    wordPropertyDeleteKeyAddr <- 0L
    wordDeleteByValueKeyAddr <- 0L
    wordAddAddr <- 0L
    wordTypeofAddr <- 0L
    wordPushNumberAddr <- 0L
    wordForceMinorGcAddr <- 0L
    wordCollectForInlineAllocationAddr <- 0L
    wordCollectForProgramAllocationAddr <- 0L
    wordRestoreSuspendFrameAddr <- 0L
    wordObjectGetOwnPropertyDescriptorAddr <- 0L

let private getBuiltinAddr (name: string) =
    match builtinAddrCache.TryGetValue name with
    | true, addr -> addr
    | _ ->
        let addr = Js.Runtime.BuiltinRegistry.getAddress name
        builtinAddrCache.[name] <- addr
        addr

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
    buf.MovRegReg(Reg.R13, Reg.R14)
    buf.SubImm32(Reg.R13, contextSize)
    buf.MovImm64(Reg.R11, (uint64 addr))
    buf.Emit(X64.callReg Reg.R11)

let private emitRawCall (buf: CodeBuffer) (name: string) =
    let addr = getBuiltinAddr name
    let managed = Js.Runtime.BuiltinRegistry.isManaged name
    emitRawCallCore buf addr managed

let private emitRawCallNativeAddr (buf: CodeBuffer) (addr: int64) =
    emitRawCallCore buf addr false

let private emitRawCallReg (buf: CodeBuffer) (addrReg: Reg) =
    buf.MovRegReg(Reg.R13, Reg.R14)
    buf.SubImm32(Reg.R13, contextSize)
    buf.Emit(X64.callReg addrReg)

let private emitRootedRawBuiltinCall (buf: CodeBuffer) consumedBytes argCount builtinName =
    if argCount > 4 then
        failwithf "emitRootedRawBuiltinCall supports at most 4 register args, got %d for %s" argCount builtinName

    emitPushValueStackRootFrame buf consumedBytes
    // Word entry is 8 modulo 16. The descriptor does not change alignment;
    // pad before the R13 save and args so the callee's argument offsets stay fixed.
    let needPad = (argCount &&& 1) = 1
    if needPad then buf.SubImm32(Reg.RSP, 8)
    buf.Push(Reg.R13)
    if argCount >= 4 then buf.Push(Reg.RCX)
    if argCount >= 3 then buf.Push(Reg.RDX)
    if argCount >= 2 then buf.Push(Reg.RSI)
    if argCount >= 1 then buf.Push(Reg.RDI)
    emitRawCall buf builtinName
    buf.Emit(X64.truncate32 Reg.RAX)
    if argCount > 0 then
        buf.AddImm32(Reg.RSP, (argCount * 8))
    buf.Pop(Reg.R13)
    if needPad then buf.AddImm32(Reg.RSP, 8)
    emitPopRootDescriptor buf

/// Does a call of this runtime builtin have to run under a root frame?
///
/// A builtin can collect unless the registry says otherwise (BuiltinCallEffect:
/// NoSafepoint is what a builtin defined in the no-GC mode gets, and QuoteLang
/// rejects allocation in that mode). When it collects, everything this frame owns
/// - eval stack, env, rooted locals - moves, so the call must publish them.
/// The builtin words used to root only a hand-kept list of names
/// (the arithmetic slow paths and the push words); `a ** b`, `x >>> 0`, `a < b`
/// with a valueOf, and every `EBuiltinCall` ran unrooted.
///
/// The two names below are the hot operator helpers, kept raw: they compare or
/// test their operands and return an immediate - no allocation, no call-out.
let private builtinCallNeedsRootFrame (name: string) =
    match name with
    | "js_not"
    | "strictEqual" -> false
    | _ ->
        match Js.Runtime.BuiltinRegistry.tryGet name with
        | Some b -> b.Mode <> Some Js.QuoteLang.Compile.LowLevelNoGc
        | None -> true

let private emitInvokeAccessorGetterIfNeeded (buf: CodeBuffer) consumedBytes =
    buf.CmpImm32(Reg.RAX, 0x7)
    buf.JneRel32(0)
    let jneNotAccessorPatch = buf.Position - 4
    buf.MovRegReg(Reg.RDI, Reg.RAX)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitPushValueStackRootFrame buf consumedBytes
    buf.SubImm32(Reg.RSP, 8)
    buf.Push(Reg.R13)
    buf.Push(Reg.RDI)
    emitRawCall buf "invoke_accessor_getter"
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.AddImm32(Reg.RSP, 8)
    buf.Pop(Reg.R13)
    buf.AddImm32(Reg.RSP, 8)
    emitPopRootDescriptor buf
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    let notAccessorPos = buf.Position
    patchRel32 buf jneNotAccessorPatch notAccessorPos

let private compileBuiltinCall1RaxWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    // Target address arrives in R10; push R15 keeps RSP 0 mod 16 before raw call pushes.
    buf.Push(Reg.R15)
    buf.MovRegReg(Reg.R15, Reg.R10)
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitPushValueStackRootFrame buf 0
    buf.SubImm32(Reg.R13, 8)
    buf.MovRegMemDisp8(Reg.RAX, Reg.R13, 0y)
    buf.Push(Reg.R13)
    buf.Push(Reg.RAX)
    emitRawCallReg buf Reg.R15
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.AddImm32(Reg.RSP, 8)
    buf.Pop(Reg.R13)
    emitPopRootDescriptor buf
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    buf.Pop(Reg.R15)
    buf.Ret()
    writePerfMappedBuffer jit "b4_compileBuiltinCall1RaxWord" buf

let private compileBuiltinCall3RdiRsiRdxWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    // Target address arrives in R10; push R15 keeps RSP 0 mod 16 before raw call pushes.
    buf.Push(Reg.R15)
    buf.MovRegReg(Reg.R15, Reg.R10)
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RDI)
    buf.MovMemDisp8Reg(Reg.R13, 8y, Reg.RSI)
    buf.MovMemDisp8Reg(Reg.R13, 16y, Reg.RDX)
    buf.AddImm32(Reg.R13, 24)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitPushValueStackRootFrame buf 0
    buf.SubImm32(Reg.R13, 24)
    buf.MovRegMemDisp8(Reg.RDI, Reg.R13, 0y)
    buf.MovRegMemDisp8(Reg.RSI, Reg.R13, 8y)
    buf.MovRegMemDisp8(Reg.RDX, Reg.R13, 16y)
    buf.Push(Reg.R13)
    buf.Push(Reg.RDX)
    buf.Push(Reg.RSI)
    buf.Push(Reg.RDI)
    emitRawCallReg buf Reg.R15
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.AddImm32(Reg.RSP, 24)
    buf.Pop(Reg.R13)
    emitPopRootDescriptor buf
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    buf.Pop(Reg.R15)
    buf.Ret()
    writePerfMappedBuffer jit "b4_compileBuiltinCall3RdiRsiRdxWord" buf

let private getBuiltinCall1RaxWord jit =
    if wordBuiltinCall1RaxAddr = 0L then wordBuiltinCall1RaxAddr <- compileBuiltinCall1RaxWord jit
    wordBuiltinCall1RaxAddr

let private getBuiltinCall3RdiRsiRdxWord jit =
    if wordBuiltinCall3RdiRsiRdxAddr = 0L then wordBuiltinCall3RdiRsiRdxAddr <- compileBuiltinCall3RdiRsiRdxWord jit
    wordBuiltinCall3RdiRsiRdxAddr

/// Run a minor collection from inside a threaded word. Everything the frame owns -
/// the eval stack up to R13 + `consumedBytes`, env and the rooted locals - is
/// traced in place through the value-stack descriptor.
/// Clobbers the scratch registers (RAX, RCX, RDX, RSI, RDI, R8-R11); R12 is
/// reloaded from the context by the caller. Entered with RSP = 8 mod 16.
let private emitCollectFromWord (buf: CodeBuffer) (consumedBytes: int) =
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitPushValueStackRootFrame buf consumedBytes
    let gcTrampoline = Js.IR.LowCodeGen.getGcTrampoline()
    if gcTrampoline <> 0L then
        // Use the same native GC entry as CPS/optimizing. The trampoline
        // preserves the baseline callee-saved VM registers and calls the
        // collector with the context register convention it expects.
        buf.MovRegReg(Reg.RDI, Reg.RBP)
        buf.MovRegMemDisp32(Reg.RSI, Reg.R14, gcRootSpillBaseDisp)
        buf.SubImm32(Reg.RSP, 8)
        buf.MovImm64(Reg.RAX, (uint64 gcTrampoline))
        buf.Emit(X64.callReg Reg.RAX)
        buf.AddImm32(Reg.RSP, 8)
    else
        buf.Push(Reg.RBX)
        buf.Push(Reg.R12)
        buf.Push(Reg.R13)
        buf.Push(Reg.R14)
        buf.Push(Reg.R15)
        buf.XorRegReg(Reg.RDI, Reg.RDI)
        buf.XorRegReg(Reg.RSI, Reg.RSI)
        buf.Push(Reg.RSI)
        buf.Push(Reg.RDI)
        emitRawCall buf "gc_collect_minor"
        buf.AddImm32(Reg.RSP, 16)
        buf.Pop(Reg.R15)
        buf.Pop(Reg.R14)
        buf.Pop(Reg.R13)
        buf.Pop(Reg.R12)
        buf.Pop(Reg.RBX)
    emitPopRootDescriptor buf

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
    for reg in saved do buf.Push(reg)
    emitCollectFromWord buf 0
    for reg in List.rev saved do buf.Pop(reg)
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)

/// Limit check of a word's fixed-size inline bump allocation: falls through with
/// room for `size` bytes at R12, collecting first if the nursery has none
/// (emitWordAllocationSlowPath). Must run before the word loads anything from the
/// heap into a register. Clobbers RAX, RCX and, on the slow path, every scratch
/// register that is not in `preserve`.
let private emitWordAllocationLimitCheck (buf: CodeBuffer) (size: int) (preserve: Reg list) =
    buf.MovRegReg(Reg.RAX, Reg.R12)
    buf.AddImm32(Reg.RAX, size)
    buf.MovRegMemDisp32(Reg.RCX, Reg.R14, allocEndDisp)
    buf.CmpRegReg(Reg.RAX, Reg.RCX)
    buf.Emit(X64.jleRel32 0)
    let roomPatch = buf.Position - 4
    emitWordAllocationSlowPath buf preserve
    patchRel32 buf roomPatch buf.Position

/// The collection behind an INLINE bump allocation in a function body (env object,
/// per-iteration env copy, rest array): `call` this word when the allocation does
/// not fit, then allocate at R12. The function's prologue has run as far as
/// emitInitializeRootMetadata, so env, the rooted locals and `this` are roots; but
/// at function entry the parameters are still only in the caller-pushed argument
/// area, which no root table covers. An argument-area root frame (kind -2:
/// `[prev][-2][frame pointer][argument count]`, the collector updates `this` and
/// the slots from [rbp+32] in place) is pushed around the collection, so the
/// prologue reads current values afterwards. Clobbers the scratch registers.
///
/// `jsFrame` = false is the word for the top-level program frame, which was entered
/// from managed code: it has no argument area (and no arguments), so only the
/// frame's own roots are published.
let private compileCollectForInlineAllocationWord (jit: JitCompiler) (jsFrame: bool) =
    let buf = CodeBuffer()
    if jsFrame then
        emitPushJsArgsRootFrame buf
    emitCollectFromWord buf 0
    if jsFrame then
        emitPopRootDescriptor buf
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    buf.Ret()
    writePerfMappedBuffer jit (if jsFrame then "b4_compileCollectForInlineAllocationWord" else "b4_compileCollectForProgramAllocationWord") buf

/// The second check of an inline allocation whose size is not bounded (an array
/// literal, an argument list, a rest array): after the collection of the slow path,
/// `sizeReg + extraBytes` bytes at R12 must end inside the semispace - its real
/// end, not the allocation limit, which may be the stress limit. If they do not,
/// the heap is exhausted (gc_heap_exhausted does not return). Clobbers RAX, RCX, RDX.
let private emitAllocationHardLimitCheck (buf: CodeBuffer) (sizeReg: Reg) (extraBytes: int) =
    buf.MovRegReg(Reg.RAX, Reg.R12)
    buf.AddRegReg(Reg.RAX, sizeReg)
    if extraBytes <> 0 then buf.AddImm32(Reg.RAX, extraBytes)
    buf.MovRegMemDisp32(Reg.RCX, Reg.R14, youngFromBaseDisp)
    buf.MovRegMemDisp32(Reg.RDX, Reg.R14, youngSizeDisp)
    buf.AddRegReg(Reg.RCX, Reg.RDX)                    // rcx = end of the semispace
    buf.CmpRegReg(Reg.RAX, Reg.RCX)
    buf.Emit(X64.jleRel32 0)
    let fitsPatch = buf.Position - 4
    buf.MovImm64(Reg.RAX, 2UL)
    buf.Push(Reg.RAX)
    buf.Push(Reg.RAX)
    emitRawCall buf "gc_heap_exhausted"
    patchRel32 buf fitsPatch buf.Position

let private compileForceMinorGcWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    emitCollectFromWord buf 0
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    buf.MovImm64(Reg.RAX, (uint64 Js.Value.Tagged.jsUndefined))
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()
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
    buf.AddRegReg(Reg.RAX, Reg.R14)
    buf.Emit(movReg32MemDisp8 Reg.RCX Reg.RAX dataDisp)        // frame[0] = smi evalCount
    buf.ShrImm(Reg.RCX, 3)
    buf.MovRegMemDisp8(Reg.R10, Reg.RBP, (int8 localRootCountDisp))
    buf.Emit(movReg32MemDisp8 Reg.RDX Reg.RAX 0y)              // header: length in bits 16-31
    buf.ShrImm(Reg.RDX, 16)
    buf.MovRegReg(Reg.R9, Reg.RCX)
    buf.AddRegReg(Reg.R9, Reg.R10)
    buf.AddImm32(Reg.R9, 2)
    buf.CmpRegReg(Reg.RDX, Reg.R9)
    buf.Emit([| 0x74uy; 0x02uy |])  // je +2
    buf.Emit([| 0x0Fuy; 0x0Buy |])  // ud2

    buf.MovRegMemDisp8(Reg.R11, Reg.RBP, (int8 valueStackBaseDisp))
    buf.XorRegReg(Reg.R9, Reg.R9)
    let evalLoopPos = buf.Position
    buf.CmpRegReg(Reg.RCX, Reg.R9)
    buf.Emit(X64.jleRel32 0)
    let evalDonePatch = buf.Position - 4
    buf.Emit(movReg32MemSibDisp8 Reg.RDX Reg.RAX Reg.R9 4 firstSlotDisp)
    buf.Emit(movMemSibDisp8Reg Reg.R11 Reg.R9 8 0y Reg.RDX)
    buf.AddImm32(Reg.R9, 1)
    let evalBackPatch = buf.Position
    buf.JmpRel32(0)
    patchRel32 buf (evalBackPatch + 1) evalLoopPos
    patchRel32 buf evalDonePatch buf.Position
    buf.MovRegReg(Reg.R13, Reg.RCX)
    buf.ShlImm(Reg.R13, 3)
    buf.AddRegReg(Reg.R13, Reg.R11)

    buf.Emit(movReg32MemSibDisp8 Reg.RDX Reg.RAX Reg.RCX 4 firstSlotDisp)   // env
    buf.MovMemDisp32Reg(Reg.RBP, envFrameDisp, Reg.RDX)

    buf.MovRegMemDisp8(Reg.RSI, Reg.RBP, (int8 localRootTableDisp))
    buf.XorRegReg(Reg.R9, Reg.R9)
    let localLoopPos = buf.Position
    buf.CmpRegReg(Reg.R10, Reg.R9)
    buf.Emit(X64.jleRel32 0)
    let localDonePatch = buf.Position - 4
    buf.MovRegReg(Reg.RDI, Reg.RCX)
    buf.AddImm32(Reg.RDI, 1)
    buf.AddRegReg(Reg.RDI, Reg.R9)
    buf.Emit(movReg32MemSibDisp8 Reg.RDX Reg.RAX Reg.RDI 4 firstSlotDisp)
    buf.Emit(movsxdRegMemSibDisp8 Reg.R8 Reg.RSI Reg.R9 4 0y)
    buf.Emit(movMemSibDisp8Reg Reg.RBP Reg.R8 1 0y Reg.RDX)
    buf.AddImm32(Reg.R9, 1)
    let localBackPatch = buf.Position
    buf.JmpRel32(0)
    patchRel32 buf (localBackPatch + 1) localLoopPos
    patchRel32 buf localDonePatch buf.Position
    buf.Ret()
    writePerfMappedBuffer jit "b4_compileRestoreSuspendFrameWord" buf

let private emitBuiltinCall1Rax (emitter: ThreadedEmitter) (addr: int64) =
    emitFlushStackCache emitter
    emitter.Buffer.MovImm64(Reg.R10, uint64 addr)
    emitThreadedCallNoLiveCache emitter (getBuiltinCall1RaxWord emitter.Jit)

let private emitBuiltinCall3RdiRsiRdx (emitter: ThreadedEmitter) (addr: int64) =
    emitFlushStackCache emitter
    emitter.Buffer.MovImm64(Reg.R10, uint64 addr)
    emitThreadedCallNoLiveCache emitter (getBuiltinCall3RdiRsiRdxWord emitter.Jit)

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
    | Js.Lang.Ast.ToNumeric -> 11

let private binaryOpcode = function
    | Js.Lang.Ast.Add -> 0 | Js.Lang.Ast.Sub -> 1 | Js.Lang.Ast.Mul -> 2 | Js.Lang.Ast.Div -> 3
    | Js.Lang.Ast.Mod -> 4 | Js.Lang.Ast.Exp -> 5 | Js.Lang.Ast.Lt -> 6 | Js.Lang.Ast.Gt -> 7
    | Js.Lang.Ast.Le -> 8 | Js.Lang.Ast.Ge -> 9 | Js.Lang.Ast.Eq -> 10 | Js.Lang.Ast.Ne -> 11
    | Js.Lang.Ast.StrictEq -> 12 | Js.Lang.Ast.StrictNe -> 13 | Js.Lang.Ast.And -> 14 | Js.Lang.Ast.Or -> 15
    | Js.Lang.Ast.NullCoalesce -> 16 | Js.Lang.Ast.BitAnd -> 17 | Js.Lang.Ast.BitOr -> 18 | Js.Lang.Ast.BitXor -> 19
    | Js.Lang.Ast.Shl -> 20 | Js.Lang.Ast.Shr -> 21 | Js.Lang.Ast.UShr -> 22 | Js.Lang.Ast.In -> 23
    | Js.Lang.Ast.InstanceOf -> 24
// The argument area is native stack storage. Also, a callee can materialize all
// its arguments in a small-layout rest array (0xffff is the large-layout sentinel).
let internal maxCallArgumentCount = int Js.QuoteLang.TypedPtr.Offsets.LargeArrayLengthSentinel - 1

// Snapshot-relocatable private adapter entry, not a JS intrinsic identifier.
let internal rootedStackCallEntry = "b4:call-rooted-stack"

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

/// The caller has published every live JS value. A managed callback preserves
/// the JIT's RBP/R13/R14; synchronize its allocator frontier both ways.
let private emitTierCompileCall (buf: CodeBuffer) site =
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    buf.Push(Reg.RBX)
    buf.MovRegReg(Reg.RBX, Reg.RSP)
    buf.Emit(andImm32 Reg.RSP -16)
    buf.MovImm64(Reg.RDI, (uint64 site))
    buf.Emit(Js.Asm.Memory.ImportSlots.movRaxFromBoundSlot tierCompileImportKey (tierCompileCallbackPtr ()))
    buf.Emit(X64.callReg Reg.RAX)
    buf.MovRegReg(Reg.RSP, Reg.RBX)
    buf.Pop(Reg.RBX)
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)

/// Entered through the original closure's function table slot. Count calls
/// before the prologue, so a transfer keeps exactly the original JS call frame.
let private compileTierEntryStub jit site baselineAddr =
    let buf = CodeBuffer()
    buf.MovImm64(Reg.R11, (uint64 (tierCellAddress site)))
    buf.Emit(movRegMem Reg.RAX Reg.R11)
    buf.TestRegReg(Reg.RAX, Reg.RAX)
    buf.JeRel32(0)   // disabled (e.g. restored snapshot), or already tried
    let disabled = buf.Position - 4
    buf.SubImm32(Reg.RAX, 1)
    buf.Emit(movMemReg Reg.R11 Reg.RAX)
    buf.JneRel32(0)
    let cold = buf.Position - 4
    // Publish this, the actual callee, and every caller-pushed argument in
    // place, exactly like the B4 allocating prologue. No forwarding guesses.
    buf.Push(Reg.RBP)
    buf.MovRegReg(Reg.RBP, Reg.RSP)
    emitPushJsArgsRootFrame buf
    emitTierCompileCall buf site
    emitPopRootDescriptor buf
    buf.MovRegReg(Reg.RSP, Reg.RBP)
    buf.Pop(Reg.RBP)
    buf.TestRegReg(Reg.RAX, Reg.RAX)
    buf.JeRel32(0)
    let unsupported = buf.Position - 4
    buf.Emit(jmpReg Reg.RAX)
    for patch in [disabled; cold; unsupported] do patchRel32 buf patch buf.Position
    buf.EmitMovAddrSlot(Reg.RAX, baselineAddr)
    buf.Emit(jmpReg Reg.RAX)
    writePerfMappedBuffer jit (sprintf "b4_tier_entry_%d" site) buf

let private compileActivationStub (jit: JitCompiler) (ftIdx: int) (actualAddr: int64) =
    let buf = CodeBuffer()
    let ftSlotAddr = int64 (Js.Runtime.FuncTable.baseAddress()) + int64 (ftIdx * 8)
    let activationCounterAddr = int64 (Js.Runtime.FuncTable.activationCountAddress())
    buf.MovImm64(Reg.R11, (uint64 ftSlotAddr))
    buf.EmitMovAddrSlot(Reg.RAX, actualAddr)
    buf.Emit(movMemReg Reg.R11 Reg.RAX)
    buf.MovImm64(Reg.R11, (uint64 activationCounterAddr))
    buf.Emit(movRegMem Reg.RAX Reg.R11)
    buf.AddImm32(Reg.RAX, 1)
    buf.Emit(movMemReg Reg.R11 Reg.RAX)
    buf.EmitMovAddrSlot(Reg.RAX, actualAddr)
    buf.Emit(jmpReg Reg.RAX)
    writePerfMappedBuffer jit (sprintf "b4_activation_stub_ft%d" ftIdx) buf

let private forceMinorGcInLazyCallbackForTesting () =
    if System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_LAZY_FORCE_GC_IN_CALLBACK") = "1" then
        let gcAddr = Js.IR.LowCodeGen.getGcTrampoline()
        if gcAddr <> 0L then
            // The native lazy entry has published its incoming JS argument area
            // above the caller chain. Both remain live during this managed call.
            let del = Marshal.GetDelegateForFunctionPointer<BaselineV4GcTrampolineFunc>(nativeint gcAddr)
            del.Invoke(0L, 0L) |> ignore
            Js.Runtime.Heap.get().SyncWithNativeYoungState(
                Js.Runtime.Context.readCtx (int Js.Runtime.Context.ContextOffsets.YoungFromBase),
                Js.Runtime.Context.readCtx (int Js.Runtime.Context.ContextOffsets.AllocPtr))

let private emitNormalizeRaxForThreadedWord (buf: CodeBuffer) callerRspIs8Mod16 =
    buf.Push(Reg.R10)
    buf.Push(Reg.RDX)
    buf.Push(Reg.RBX)
    buf.Push(Reg.R15)
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitPushValueStackRootFrame buf 0
    buf.SubImm32(Reg.R13, 8)
    buf.MovRegMemDisp8(Reg.RAX, Reg.R13, 0y)
    // The helper saves four regs and pushes two raw-call args, so it preserves
    // the caller's stack parity. Pad only when the embedding word reaches the
    // helper at SysV post-call parity (8 mod 16).
    if callerRspIs8Mod16 then
        buf.SubImm32(Reg.RSP, 8)
    buf.Push(Reg.R13)
    buf.Push(Reg.RAX)
    emitRawCall buf "normalize_heap_value"
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.AddImm32(Reg.RSP, 8)
    buf.Pop(Reg.R13)
    if callerRspIs8Mod16 then
        buf.AddImm32(Reg.RSP, 8)
    emitPopRootDescriptor buf
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    buf.Pop(Reg.R15)
    buf.Pop(Reg.RBX)
    buf.Pop(Reg.RDX)
    buf.Pop(Reg.R10)

let private compilePushGlobalThisWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.R14, globalThisDisp)
    emitNormalizeRaxForThreadedWord buf true
    buf.MovMemDisp32Reg(Reg.R14, globalThisDisp, Reg.RAX)
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()
    writePerfMappedBuffer jit "b4_compilePushGlobalThisWord" buf

let private emitStackCachePushPrefix (buf: CodeBuffer) depth =
    match depth with
    | d when d >= 2 ->
        buf.MovMemDisp8Reg(Reg.R13, -16y, Reg.RDX)
        buf.MovRegReg(Reg.RDX, Reg.RAX)
    | 1 ->
        buf.MovRegReg(Reg.RDX, Reg.RAX)
    | _ -> ()
    buf.AddImm32(Reg.R13, 8)

let private compilePushGlobalThisCachedWord (jit: JitCompiler) depth =
    let buf = CodeBuffer()
    emitStackCachePushPrefix buf depth
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.R14, globalThisDisp)
    emitNormalizeRaxForThreadedWord buf true
    buf.MovMemDisp32Reg(Reg.R14, globalThisDisp, Reg.RAX)
    buf.Ret()
    writePerfMappedBuffer jit "b4_compilePushGlobalThisCachedWord" buf

let private compileLoadEnvSlotWord (jit: JitCompiler) =
    // Inputs: R10 = depth (uint32), R9 = slot (uint32). Entry RSP is 8 mod 16.
    // Two pushes (RBX, R15) preserve 8 mod 16 before emitNormalizeRaxForThreadedWord(..., true).
    let buf = CodeBuffer()
    buf.Push(Reg.RBX)
    buf.Push(Reg.R15)
    buf.MovRegReg(Reg.RBX, Reg.R10)
    buf.MovRegReg(Reg.R15, Reg.R9)

    buf.Mov32RegMemDisp32(Reg.RAX, Reg.RBP, envFrameDisp)
    emitNormalizeRaxForThreadedWord buf true
    buf.MovMemDisp32Reg32(Reg.RBP, envFrameDisp, Reg.RAX)
    buf.MovRegReg(Reg.RDX, Reg.RAX)

    let loopPos = buf.Position
    buf.CmpImm32(Reg.RBX, 0)
    buf.Emit(X64.jleRel32 0)
    let donePatch = buf.Position - 4
    buf.AddRegReg(Reg.RDX, Reg.R14)
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.RDX, 4)
    emitNormalizeRaxForThreadedWord buf true
    buf.MovRegReg(Reg.RDX, Reg.RAX)
    buf.SubImm32(Reg.RBX, 1)
    let backPatch = buf.Position
    buf.JmpRel32(0)
    patchRel32 buf (backPatch + 1) loopPos
    patchRel32 buf donePatch buf.Position

    buf.AddRegReg(Reg.RDX, Reg.R14)
    buf.Emit(movReg32MemSibDisp8 Reg.RAX Reg.RDX Reg.R15 4 8y)
    emitNormalizeRaxForThreadedWord buf true
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Pop(Reg.R15)
    buf.Pop(Reg.RBX)
    buf.Ret()
    writePerfMappedBuffer jit "b4_compileLoadEnvSlotWord" buf

let private compileFunctionObjectWord (jit: JitCompiler) =
    // Inputs: R10 = funcIdxSmiBits, R9 = nameBits. Entry RSP is 8 mod 16.
    let buf = CodeBuffer()
    let slotCount = 4
    let objectSize = 24
    let headerBits = int64 Js.Value.Tagged.HeapTag.Function ||| (0x42L <<< 8) ||| (int64 slotCount <<< 16)
    emitWordAllocationLimitCheck buf objectSize [Reg.R10; Reg.R9]
    buf.MovRegReg(Reg.R15, Reg.R10)
    buf.MovRegReg(Reg.RDX, Reg.R9)

    buf.Mov32RegMemDisp32(Reg.RAX, Reg.RBP, envFrameDisp)
    emitNormalizeRaxForThreadedWord buf true
    buf.MovMemDisp32Reg32(Reg.RBP, envFrameDisp, Reg.RAX)
    buf.MovRegReg(Reg.R11, Reg.RAX)

    buf.MovRegReg(Reg.RAX, Reg.R12)
    buf.Emit(subRegReg Reg.RAX Reg.R14)
    buf.MovImm64(Reg.RCX, (uint64 headerBits))
    buf.MovMemDisp32Reg32(Reg.R12, 0, Reg.RCX)  // gc-store: fresh
    buf.MovMemDisp32Reg32(Reg.R12, 4, Reg.R15)  // gc-store: fresh
    buf.MovImm64(Reg.RCX, (uint64 Js.Value.Tagged.jsUndefined))
    buf.MovMemDisp32Reg32(Reg.R12, 8, Reg.RCX)  // gc-store: fresh
    buf.MovMemDisp32Reg32(Reg.R12, 12, Reg.RDX)  // gc-store: fresh
    buf.MovMemDisp32Reg32(Reg.R12, 16, Reg.R11)  // gc-store: fresh
    buf.AddImm32(Reg.R12, objectSize)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()
    writePerfMappedBuffer jit "b4_compileFunctionObjectWord" buf

let private compileDropWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.SubImm32(Reg.R13, 8)
    buf.MovRegMemDisp8(Reg.R11, Reg.RBP, (int8 valueStackBaseDisp))
    buf.CmpRegReg(Reg.R11, Reg.R13)
    buf.Emit(X64.jleRel32 0)
    let inRangePatch = buf.Position - 4
    buf.MovRegReg(Reg.R13, Reg.R11)
    patchRel32 buf inRangePatch buf.Position
    buf.Ret()
    writePerfMappedBuffer jit "b4_compileDropWord" buf

let private compileDropPushUndefinedWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.SubImm32(Reg.R13, 8)
    buf.MovRegMemDisp8(Reg.R11, Reg.RBP, (int8 valueStackBaseDisp))
    buf.CmpRegReg(Reg.R11, Reg.R13)
    buf.Emit(X64.jleRel32 0)
    let inRangePatch = buf.Position - 4
    buf.MovRegReg(Reg.R13, Reg.R11)
    patchRel32 buf inRangePatch buf.Position
    buf.MovImm64(Reg.RAX, (uint64 Js.Value.Tagged.jsUndefined))
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()
    writePerfMappedBuffer jit "b4_compileDropPushUndefinedWord" buf

let private compileUnsupportedWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    // Temporary runtime word while coverage is brought up: preserve stream
    // progress and make unsupported nodes visible through counters/tracing.
    buf.MovImm64(Reg.RAX, (uint64 Js.Value.Tagged.jsUndefined))
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()
    writePerfMappedBuffer jit "b4_compileUnsupportedWord" buf

/// Out-of-line slow check for heap truthiness (`RAX` holds non-zero heap offset, preserved).
/// Preserves `RAX`, `RDX`, `R13`, `R12`, `RBP`, `R14`; returns `ECX = 1` if falsy, `0` if truthy.
let private compileHeapIsFalsyWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.MovRegReg(Reg.R11, Reg.RAX)
    buf.Emit(X64.truncate32 Reg.R11)
    buf.AddRegReg(Reg.R11, Reg.R14)
    buf.Mov32RegMemDisp32(Reg.RCX, Reg.R11, 0)
    buf.Emit(andImm32 Reg.RCX 0xFF)
    // Ordinary JS objects, functions, and arrays are always truthy.
    buf.Emit(X64.cmpImmBest Reg.RCX (int32 Js.Value.Tagged.HeapTag.Object))
    buf.JeRel32(0)
    let jeObj = buf.Position - 4
    buf.Emit(X64.cmpImmBest Reg.RCX (int32 Js.Value.Tagged.HeapTag.Function))
    buf.JeRel32(0)
    let jeFn = buf.Position - 4
    buf.Emit(X64.cmpImmBest Reg.RCX (int32 Js.Value.Tagged.HeapTag.Array))
    buf.JeRel32(0)
    let jeArr = buf.Position - 4
    // Slow path for String, HeapNumber, BigInt, or forwarding header: call js_not(RAX).
    // Entry RSP is 8 mod 16 -> 3 pushes (24 bytes) leave RSP 0 mod 16 before raw call.
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    buf.Push(Reg.RDX)
    buf.Push(Reg.R13)
    buf.Push(Reg.RAX)
    emitRawCall buf "js_not"
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.XorRegReg(Reg.RCX, Reg.RCX)
    buf.CmpImm32(Reg.RAX, (int32 Js.Value.Tagged.jsTrue))
    buf.JneRel32(0)
    let jneNotFalsy = buf.Position - 4
    buf.MovImm32(Reg.RCX, 1u)
    patchRel32 buf jneNotFalsy buf.Position
    buf.Pop(Reg.RAX)
    buf.Pop(Reg.R13)
    buf.Pop(Reg.RDX)
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    buf.Ret()
    let truthyPos = buf.Position
    patchRel32 buf jeObj truthyPos
    patchRel32 buf jeFn truthyPos
    patchRel32 buf jeArr truthyPos
    buf.XorRegReg(Reg.RCX, Reg.RCX)
    buf.Ret()
    writePerfMappedBuffer jit "b4_compileHeapIsFalsyWord" buf

let private emitStringPrimitiveProtoICFastPath (buf: CodeBuffer) (emitHit: unit -> unit) =
    let missPatches = ResizeArray<int>()

    buf.CmpImm32(Reg.RDX, 1)
    buf.JneRel32(0)
    let jneNotStringPatch = buf.Position - 4

    buf.Mov32RegMemDisp32(Reg.RCX, Reg.R9, (int32 icSlotShapeIdOffset))
    buf.CmpImm32(Reg.RCX, (int32 stringPrimitiveProtoICGuardId))
    buf.JneRel32(0)
    missPatches.Add(buf.Position - 4)

    buf.Mov32RegMemDisp32(Reg.RDX, Reg.R9, (int32 icSlotProtoValidityOffset))
    buf.TestRegReg(Reg.RDX, Reg.RDX)
    buf.JeRel32(0)
    missPatches.Add(buf.Position - 4)

    buf.MovRegMemDisp32(Reg.R11, Reg.R14, validityCellBaseDisp)
    buf.Emit(movReg32MemSib Reg.R11 Reg.R11 Reg.RDX)
    buf.TestRegReg(Reg.R11, Reg.R11)
    buf.JeRel32(0)
    missPatches.Add(buf.Position - 4)

    buf.Mov32RegMemDisp32(Reg.RAX, Reg.R9, (int32 icSlotByteOffsetOffset))
    emitHit()

    let notStringPos = buf.Position
    patchRel32 buf jneNotStringPatch notStringPos
    missPatches |> Seq.toList

let private emitArrayPrototypeICFastPath (buf: CodeBuffer) (emitHit: unit -> unit) =
    let missPatches = ResizeArray<int>()
    let notPlainPatches = ResizeArray<int>()

    buf.CmpImm32(Reg.RDX, 4)
    buf.JneRel32(0)
    notPlainPatches.Add(buf.Position - 4)

    // Plain array fast check: length bits in RCX must not be 0xFFFF with a heap MapRef,
    // and small-array Companion (+4) must be 0 or Smi capacity ((val & 7) == 1).
    buf.MovRegReg(Reg.R10, Reg.RCX)
    buf.ShrImm(Reg.R10, 16)
    buf.CmpImm32(Reg.R10, 0xFFFF)
    buf.JeRel32(0)
    let jeLargeArrayPatch = buf.Position - 4

    buf.Mov32RegMemDisp32(Reg.R10, Reg.R8, 4)
    buf.TestRegReg(Reg.R10, Reg.R10)
    buf.JeRel32(0)
    let jeSmallPlainPatch = buf.Position - 4
    buf.Emit(andImm32 Reg.R10 7)
    buf.CmpImm32(Reg.R10, 1)
    buf.JneRel32(0)
    notPlainPatches.Add(buf.Position - 4)
    buf.JmpRel32(0)
    let jmpCheckIcPatch = buf.Position - 4

    patchRel32 buf jeLargeArrayPatch buf.Position
    buf.Mov32RegMemDisp32(Reg.R10, Reg.R8, (int32 Js.QuoteLang.TypedPtr.Offsets.LargeArrayMapRef))
    buf.TestRegReg(Reg.R10, Reg.R10)
    buf.JneRel32(0)
    notPlainPatches.Add(buf.Position - 4)

    let checkIcPos = buf.Position
    patchRel32 buf jeSmallPlainPatch checkIcPos
    patchRel32 buf jmpCheckIcPatch checkIcPos

    buf.Mov32RegMemDisp32(Reg.RCX, Reg.R9, (int32 icSlotShapeIdOffset))
    buf.CmpImm32(Reg.RCX, arrayPrototypeICGuardId)
    buf.JneRel32(0)
    missPatches.Add(buf.Position - 4)

    buf.Mov32RegMemDisp32(Reg.RDX, Reg.R9, (int32 icSlotProtoValidityOffset))
    buf.TestRegReg(Reg.RDX, Reg.RDX)
    buf.JeRel32(0)
    missPatches.Add(buf.Position - 4)

    buf.MovRegMemDisp32(Reg.R11, Reg.R14, validityCellBaseDisp)
    buf.Emit(movReg32MemSib Reg.R11 Reg.R11 Reg.RDX)
    buf.TestRegReg(Reg.R11, Reg.R11)
    buf.JeRel32(0)
    missPatches.Add(buf.Position - 4)

    buf.Mov32RegMemDisp32(Reg.RAX, Reg.R9, (int32 icSlotByteOffsetOffset))
    emitHit()

    let notArrayPos = buf.Position
    for patch in notPlainPatches do
        patchRel32 buf patch notArrayPos
    missPatches |> Seq.toList

let private emitFunctionCompanionOwnICFastPath (buf: CodeBuffer) (emitHit: unit -> unit) =
    let missPatches = ResizeArray<int>()

    buf.CmpImm32(Reg.RDX, 3)
    buf.JneRel32(0)
    let jneNotFunctionPatch = buf.Position - 4

    buf.Mov32RegMemDisp32(Reg.R10, Reg.R9, (int32 icSlotShapeIdOffset))
    buf.CmpImm32(Reg.R10, functionPrototypeICGuardId)
    buf.JeRel32(0)
    let jeFunctionPrototypeEntryPatch = buf.Position - 4

    buf.Mov32RegMemDisp32(Reg.R11, Reg.R8, 8)          // function companion
    buf.MovRegReg(Reg.RCX, Reg.R11)
    buf.Emit(andImm32 Reg.RCX 7)
    buf.TestRegReg(Reg.RCX, Reg.RCX)
    buf.JneRel32(0)
    missPatches.Add(buf.Position - 4)
    buf.CmpImm32(Reg.R11, 0)
    buf.JeRel32(0)
    missPatches.Add(buf.Position - 4)

    buf.AddRegReg(Reg.R11, Reg.R14)               // R11 = companion abs
    buf.Mov32RegMemDisp32(Reg.RCX, Reg.R11, 0)
    buf.MovRegReg(Reg.R10, Reg.RCX)
    buf.Emit(andImm32 Reg.R10 0xFF)
    buf.CmpImm32(Reg.R10, 2)
    buf.JneRel32(0)
    missPatches.Add(buf.Position - 4)

    buf.Mov32RegMemDisp32(Reg.RCX, Reg.R11, 4)         // companion shape ID
    buf.Mov32RegMemDisp32(Reg.R10, Reg.R9, 8)          // cached shape ID
    buf.Emit(X64.cmpRegReg32 Reg.RCX Reg.R10)
    buf.JneRel32(0)
    missPatches.Add(buf.Position - 4)

    buf.Mov32RegMemDisp32(Reg.R10, Reg.R9, 20)
    buf.TestRegReg(Reg.R10, Reg.R10)
    buf.JneRel32(0)
    missPatches.Add(buf.Position - 4)

    buf.Mov32RegMemDisp32(Reg.R10, Reg.R9, 16)         // old object byteOffset = 8 + slot*4
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.R11, 8)         // companion Props ref
    buf.AddRegReg(Reg.RAX, Reg.R14)               // RAX = props abs
    buf.SubImm32(Reg.R10, 4)                      // props slot offset = 4 + slot*4
    buf.Emit(movReg32MemSib Reg.RAX Reg.RAX Reg.R10)
    emitHit()

    let notFunctionPos = buf.Position
    patchRel32 buf jneNotFunctionPatch notFunctionPos
    patchRel32 buf jeFunctionPrototypeEntryPatch notFunctionPos
    missPatches |> Seq.toList

let private emitFunctionPrototypeICFastPath (buf: CodeBuffer) (emitHit: unit -> unit) =
    let missPatches = ResizeArray<int>()

    buf.CmpImm32(Reg.RDX, 3)
    buf.JneRel32(0)
    let jneNotFunctionPatch = buf.Position - 4

    buf.Mov32RegMemDisp32(Reg.R10, Reg.R9, (int32 icSlotShapeIdOffset))
    buf.CmpImm32(Reg.R10, functionPrototypeICGuardId)
    buf.JneRel32(0)
    missPatches.Add(buf.Position - 4)

    // This cache is only valid while the function has no heap companion object.
    // Own statics and Object.setPrototypeOf install one and force a slow lookup.
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R8, 8)
    buf.TestRegReg(Reg.R11, Reg.R11)
    buf.JeRel32(0)
    let jeNoCompanionPatch = buf.Position - 4
    buf.MovRegReg(Reg.RCX, Reg.R11)
    buf.Emit(andImm32 Reg.RCX 7)
    buf.TestRegReg(Reg.RCX, Reg.RCX)
    buf.JeRel32(0)
    missPatches.Add(buf.Position - 4)
    let noHeapCompanionPos = buf.Position
    patchRel32 buf jeNoCompanionPatch noHeapCompanionPos

    buf.Mov32RegMemDisp32(Reg.RDX, Reg.R9, (int32 icSlotProtoValidityOffset))
    buf.TestRegReg(Reg.RDX, Reg.RDX)
    buf.JeRel32(0)
    missPatches.Add(buf.Position - 4)

    buf.MovRegMemDisp32(Reg.R11, Reg.R14, validityCellBaseDisp)
    buf.Emit(movReg32MemSib Reg.R11 Reg.R11 Reg.RDX)
    buf.TestRegReg(Reg.R11, Reg.R11)
    buf.JeRel32(0)
    missPatches.Add(buf.Position - 4)

    buf.Mov32RegMemDisp32(Reg.RAX, Reg.R9, (int32 icSlotByteOffsetOffset))
    emitHit()

    let notFunctionPos = buf.Position
    patchRel32 buf jneNotFunctionPatch notFunctionPos
    missPatches |> Seq.toList

/// At a matching dynamic-map bucket, RCX holds its pair index (key slot).
/// The map's optional flags array has one entry per pair. Only data values
/// may be returned directly; accessors must take the semantic read path.
/// R8 is the receiver address; RDI and R9 remain intact for that path.
let private emitDynMapReadAccessorGuard
    (buf: CodeBuffer)
    (dynMissPatches: ResizeArray<int>)
    (accessorSlowPatches: ResizeArray<int>) =
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R8, (int32 Js.QuoteLang.TypedPtr.Offsets.ObjDynMapRef))
    buf.AddRegReg(Reg.R11, Reg.R14)
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R11, (int32 Js.QuoteLang.TypedPtr.Offsets.DynMapFlags))
    buf.TestRegReg(Reg.R11, Reg.R11)
    buf.JeRel32(0)
    let noFlagsPatch = buf.Position - 4
    buf.MovRegReg(Reg.R10, Reg.R11)
    buf.Emit(andImm32 Reg.R10 7)
    buf.JneRel32(0)
    dynMissPatches.Add(buf.Position - 4)
    buf.AddRegReg(Reg.R11, Reg.R14)
    buf.MovRegReg(Reg.R10, Reg.RCX)
    buf.ShrImm(Reg.R10, 1)
    buf.Emit(movReg32MemSibDisp8 Reg.R11 Reg.R11 Reg.R10 4 (sbyte Js.QuoteLang.TypedPtr.Offsets.ArrayData))
    // Encoded Smi flags have tag 1; legacy untagged flags use their low 7
    // bits. A zero entry is default data metadata (7).
    buf.MovRegReg(Reg.R10, Reg.R11)
    buf.Emit(andImm32 Reg.R10 7)
    buf.CmpImm32(Reg.R10, 1)
    buf.JneRel32(0)
    let rawFlagsPatch = buf.Position - 4
    buf.ShrImm(Reg.R11, 3)
    patchRel32 buf rawFlagsPatch buf.Position
    buf.Emit(andImm32 Reg.R11 24)
    buf.JneRel32(0)
    accessorSlowPatches.Add(buf.Position - 4)
    patchRel32 buf noFlagsPatch buf.Position

/// The end of an inherited entry-0 hit, after its receiver-prototype and validity
/// guards: the receiver (R8 abs, RDI value) must have no dynamic map (an own entry can
/// appear there without a shape change), then the cached value is loaded into EAX. A
/// data entry continues inline; a getter entry publishes the getter and the receiver as
/// the slow path does and leaves EAX = 7 (the accessor sentinel) for the caller's
/// accessor call. Returns (dynamic-map miss patch, accessor jump patch).
let private emitInheritedEntryLoad (buf: CodeBuffer) =
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R8, (int32 Js.QuoteLang.TypedPtr.Offsets.ObjDynMapRef))
    buf.TestRegReg(Reg.R11, Reg.R11)
    buf.JneRel32(0)
    let jneDynMapPatch = buf.Position - 4
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.R9, (int32 icSlotByteOffsetOffset))
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R9, (int32 icSlotInheritedAccessorOffset))
    buf.TestRegReg(Reg.R11, Reg.R11)
    buf.JeRel32(0)
    let jeDataPatch = buf.Position - 4
    buf.MovMemDisp32Reg(Reg.R14, accessorGetterFnDisp, Reg.RAX)
    buf.MovMemDisp32Reg(Reg.R14, accessorThisObjDisp, Reg.RDI)
    buf.MovImm32(Reg.RAX, 7u)
    buf.JmpRel32(0)
    let jmpAccessorPatch = buf.Position - 4
    patchRel32 buf jeDataPatch buf.Position
    jneDynMapPatch, jmpAccessorPatch

/// An own-accessor entry hit (ProtoValidity = OwnAccessor): the receiver (R8 abs, RDI
/// value) matched the entry's shape, whose slot at ByteOffset holds the getter. It is
/// read live from the slot, so a getter redefined in place is seen; anything but a
/// function reference there (undefined: a setter-only accessor) is a miss. A hit
/// publishes getter and receiver as ic_slow_get does and leaves EAX = 7 for the
/// caller's accessor call. RAX and RDI are kept for the slow path until the hit; clobbers
/// RDX, R10, R11. Returns the accessor jump patch.
let private emitOwnAccessorEntryLoad (buf: CodeBuffer) (byteOffsetDisp: int32) (missPatches: ResizeArray<int>) =
    buf.Mov32RegMemDisp32(Reg.RDX, Reg.R9, byteOffsetDisp)
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R8, 8)
    buf.AddRegReg(Reg.R11, Reg.R14)
    buf.SubImm32(Reg.RDX, 4)
    buf.Emit(movReg32MemSib Reg.R11 Reg.R11 Reg.RDX)
    buf.TestRegReg(Reg.R11, Reg.R11)
    buf.JeRel32(0)
    missPatches.Add(buf.Position - 4)
    buf.MovRegReg(Reg.R10, Reg.R11)
    buf.Emit(andImm32 Reg.R10 7)
    buf.JneRel32(0)
    missPatches.Add(buf.Position - 4)
    buf.MovMemDisp32Reg(Reg.R14, accessorGetterFnDisp, Reg.R11)
    buf.MovMemDisp32Reg(Reg.R14, accessorThisObjDisp, Reg.RDI)
    buf.MovImm32(Reg.RAX, 7u)
    buf.JmpRel32(0)
    buf.Position - 4

/// After a named write stored into an own shape slot (R8 = object abs, RCX = its
/// shape ID): if the shape carries a validity cell, zero it. Inherited read caches
/// keep a prototype's VALUE, guarded by the cell, so a write that bypasses the
/// setter builtin must invalidate as that builtin does. Clobbers R10 and R11.
let private emitInvalidateShapeValidityCell (buf: CodeBuffer) =
    buf.MovRegReg(Reg.R11, Reg.RCX)
    buf.ShrImm(Reg.R11, 8)
    buf.ShlImm(Reg.R11, (int (System.Math.Log2(float Js.Runtime.Context.ShapeDescriptorSize))))
    buf.MovRegMemDisp32(Reg.R10, Reg.R14, shapeTableBaseDisp)
    buf.AddRegReg(Reg.R11, Reg.R10)
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R11, (int32 (Marshal.OffsetOf<Js.Runtime.Context.ShapeHeader>("ValidityCellIdx"))))
    buf.TestRegReg(Reg.R11, Reg.R11)
    buf.JeRel32(0)
    let jeNoCellPatch = buf.Position - 4
    buf.MovRegMemDisp32(Reg.R10, Reg.R14, validityCellBaseDisp)
    buf.AddRegReg(Reg.R10, Reg.R11)
    buf.MovImm32(Reg.R11, 0u)
    buf.Emit(movMemReg32 Reg.R10 Reg.R11)  // gc-store: native
    patchRel32 buf jeNoCellPatch buf.Position

/// IC-aware named-read word.  Call-stream layout after the call site:
///   <symbol_idx: 4 bytes>
///   <ic_slot_addr: 8 bytes>
/// Fast path: tag-check obj, compare its shape ID to the cached shape (low 32
/// bits at slot+8), require ProtoValidity==0 (own property), and read the
/// cached value at obj + ByteOffset (slot+16).  Slow path: call ic_slow_get,
/// which performs the property lookup AND updates the IC slot for next time.
/// The propHash needed by ic_slow_get is pre-baked into the IC slot's metadata
/// tail by allocNamedReadICSlot.
/// Emit polymorphic inherited/negative receiver shape check when EntryCount == 1
/// and Entry0.ShapeId missed. Uses extra shape IDs packed at +40, +44, +56, +60
/// (with extraCount at +32) when Entry0 is an inherited/negative validity-cell entry.
let private emitInheritedExtraShapeCheck (buf: CodeBuffer) (icMissPatches: ResizeArray<int>) (inheritedHitPatches: ResizeArray<int>) =
    buf.Mov32RegMemDisp32(Reg.R10, Reg.R9, 32)
    buf.TestRegReg(Reg.R10, Reg.R10)
    buf.JeRel32(0)
    icMissPatches.Add(buf.Position - 4)
    buf.Mov32RegMemDisp32(Reg.RDX, Reg.R9, (int32 icSlotProtoValidityOffset))
    buf.TestRegReg(Reg.RDX, Reg.RDX)
    buf.JeRel32(0)
    icMissPatches.Add(buf.Position - 4)
    buf.CmpImm32(Reg.RDX, int32 ownDynMapICGuardId)
    buf.JeRel32(0)
    icMissPatches.Add(buf.Position - 4)
    buf.CmpImm32(Reg.RDX, int32 ownAccessorICGuardId)
    buf.JeRel32(0)
    icMissPatches.Add(buf.Position - 4)
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R9, 40)
    buf.Emit(X64.cmpRegReg32 Reg.RCX Reg.R11)
    buf.JeRel32(0)
    inheritedHitPatches.Add(buf.Position - 4)
    buf.CmpImm32(Reg.R10, 1)
    buf.Emit(X64.jleRel32 0)
    icMissPatches.Add(buf.Position - 4)
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R9, 44)
    buf.Emit(X64.cmpRegReg32 Reg.RCX Reg.R11)
    buf.JeRel32(0)
    inheritedHitPatches.Add(buf.Position - 4)
    buf.CmpImm32(Reg.R10, 2)
    buf.Emit(X64.jleRel32 0)
    icMissPatches.Add(buf.Position - 4)
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R9, 56)
    buf.Emit(X64.cmpRegReg32 Reg.RCX Reg.R11)
    buf.JeRel32(0)
    inheritedHitPatches.Add(buf.Position - 4)
    buf.CmpImm32(Reg.R10, 3)
    buf.Emit(X64.jleRel32 0)
    icMissPatches.Add(buf.Position - 4)
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R9, 60)
    buf.Emit(X64.cmpRegReg32 Reg.RCX Reg.R11)
    buf.JeRel32(0)
    inheritedHitPatches.Add(buf.Position - 4)
    buf.JmpRel32(0)
    icMissPatches.Add(buf.Position - 4)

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

    // --- Inputs: RAX = symbol_idx, R9 = ic_slot_addr ---
    // Ordinary-object monomorphic hits never need `currentNameSymbolDisp` stored
    // upfront; it is populated only on non-ordinary receivers or IC/dynmap slow paths.

    // --- Pop obj from the value stack ---
    buf.SubImm32(Reg.R13, 8)
    buf.MovRegMemDisp8(Reg.RDI, Reg.R13, 0y)

    // --- TypeError for undefined / null ---
    buf.CmpImm32(Reg.RDI, (int32 Js.Value.Tagged.jsUndefined))
    buf.JeRel32(0)
    let jeUndefinedPatch = buf.Position - 4
    buf.CmpImm32(Reg.RDI, (int32 Js.Value.Tagged.jsNull))
    buf.JeRel32(0)
    let jeNullPatch = buf.Position - 4

    // --- Tag check: only heap objects use the inline cache. ---
    buf.MovRegReg(Reg.RDX, Reg.RDI)
    buf.Emit(andImm32 Reg.RDX 7)
    buf.TestRegReg(Reg.RDX, Reg.RDX)
    buf.JneRel32(0)
    let jneNonHeapPatch = buf.Position - 4

    // --- Heap: convert offset -> abs in R8.
    buf.MovRegReg(Reg.R8, Reg.RDI)
    buf.AddRegReg(Reg.R8, Reg.R14)                // R8 = abs(obj)

    // Follow forwarding headers (heap tag 7).
    let fwdLoopPos = buf.Position
    buf.Mov32RegMemDisp32(Reg.RCX, Reg.R8, 0)          // RCX = header word
    buf.MovRegReg(Reg.RDX, Reg.RCX)
    buf.Emit(andImm32 Reg.RDX 0xFF)                       // RDX = heap tag
    buf.CmpImm32(Reg.RDX, 7)
    buf.JneRel32(0)
    let jneNotForwardedPatch = buf.Position - 4
    buf.Emit([| 0x4Duy; 0x63uy; 0x58uy; 0x04uy |])        // movsxd r11, [r8+4] (forwarded offset)
    buf.MovRegReg(Reg.RDI, Reg.R11)               // live obj offset
    buf.MovRegReg(Reg.R8, Reg.R11)
    buf.AddRegReg(Reg.R8, Reg.R14)                // R8 = abs(live obj)
    buf.JmpRel32((fwdLoopPos - (buf.Position + 5)))
    patchRel32 buf jneNotForwardedPatch buf.Position

    // Ordinary JS objects (heap tag 2) jump straight to the shape IC without checking
    // `length`/`prototype`/string/function guards or writing `currentNameSymbolDisp`.
    buf.CmpImm32(Reg.RDX, 2)
    buf.JeRel32(0)
    let jeOrdinaryObjectFastPatch = buf.Position - 4

    // Arrays and strings do not use ordinary object shapes, but `length` is a
    // dominant hot read on large bundles. Keep all other receivers on the
    // existing semantic lookup path.
    buf.CmpImm32(Reg.RAX, lengthSymbol)
    buf.JneRel32(0)
    let jneNotLengthFastPath = buf.Position - 4
    buf.CmpImm32(Reg.RDX, 4)
    buf.JneRel32(0)
    let jneNotArrayLengthFastPath = buf.Position - 4
    buf.ShrImm(Reg.RCX, 16)
    // 0xFFFF length sentinel = large array; real 32-bit length is in the flat
    // large layout (+4). Jump to the inline large length path below.
    buf.CmpImm32(Reg.RCX, 0xFFFF)
    buf.JeRel32(0)
    let jeArrayLengthSentinel = buf.Position - 4
    // Small array: length already in RCX.
    buf.ShlImm(Reg.RCX, 3)
    buf.OrImm32(Reg.RCX, 1)
    buf.MovRegReg(Reg.RAX, Reg.RCX)
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RCX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()
    // Large array: read 32-bit length from the flat layout (+4), smi-encode.
    patchRel32 buf jeArrayLengthSentinel buf.Position
    buf.Mov32RegMemDisp32(Reg.RCX, Reg.R8, 4)
    buf.ShlImm(Reg.RCX, 3)
    buf.OrImm32(Reg.RCX, 1)
    buf.MovRegReg(Reg.RAX, Reg.RCX)
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RCX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()
    let notArrayLengthFastPath = buf.Position
    patchRel32 buf jneNotArrayLengthFastPath notArrayLengthFastPath
    buf.CmpImm32(Reg.RDX, 1)
    buf.JneRel32(0)
    let jneNotStringLengthFastPath = buf.Position - 4
    buf.ShrImm(Reg.RCX, 8)
    buf.ShlImm(Reg.RCX, 3)
    buf.OrImm32(Reg.RCX, 1)
    buf.MovRegReg(Reg.RAX, Reg.RCX)
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RCX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()
    let notLengthFastPath = buf.Position
    patchRel32 buf jneNotLengthFastPath notLengthFastPath
    patchRel32 buf jneNotStringLengthFastPath notLengthFastPath
    buf.MovMemDisp32Reg(Reg.R14, currentNameSymbolDisp, Reg.RAX)

    buf.CmpImm32(Reg.RAX, prototypeSymbol)
    buf.JeRel32(0)
    let jePrototypeSkipCompanionICPatch = buf.Position - 4

    let stringProtoICMissPatches =
        emitStringPrimitiveProtoICFastPath buf (fun () ->
            buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
            buf.AddImm32(Reg.R13, 8)
            buf.Ret())

    let arrayProtoICMissPatches =
        emitArrayPrototypeICFastPath buf (fun () ->
            buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
            buf.AddImm32(Reg.R13, 8)
            buf.Ret())

    let functionCompanionICMissPatches =
        emitFunctionCompanionOwnICFastPath buf (fun () ->
            buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
            buf.AddImm32(Reg.R13, 8)
            buf.Ret())
    let functionPrototypeICMissPatches =
        emitFunctionPrototypeICFastPath buf (fun () ->
            buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
            buf.AddImm32(Reg.R13, 8)
            buf.Ret())
    patchRel32 buf jePrototypeSkipCompanionICPatch buf.Position

    buf.CmpImm32(Reg.RDX, 2)
    buf.JneRel32(0)
    let jneNonOrdinaryHeapPatch = buf.Position - 4
    patchRel32 buf jeOrdinaryObjectFastPatch buf.Position
    buf.Mov32RegMemDisp32(Reg.RCX, Reg.R8, 4)          // RCX = shape ID (also kills tag=7 case)
    // Proxy objects use a private inline layout, not the ordinary object's
    // props/dyn-map slots. Always resolve them through the semantic runtime
    // helper; neither shape hits nor trap results may enter this IC.
    buf.CmpImm32(Reg.RCX, (int Js.Object.Shape.registry.ProxyShape.Id))
    buf.JeRel32(0)
    let jeProxySemanticReadPatch = buf.Position - 4

    // --- Polymorphic own-data IC search. Entry0 may also hold the conservative
    // inherited-property cache; entries 1-3 are own-data only.
    let icMissPatches = ResizeArray<int>()
    let icAccessorSlowPatches = ResizeArray<int>()
    let ownAccessorJumpPatches = ResizeArray<int>()
    let entryShapeOffset entry = int32 icSlotShapeIdOffset + entry * icSlotEntrySize
    let entryByteOffset entry = int32 icSlotByteOffsetOffset + entry * icSlotEntrySize
    let entryProtoOffset entry = int32 icSlotProtoValidityOffset + entry * icSlotEntrySize

    buf.Mov32RegMemDisp32(Reg.RDX, Reg.R9, (int32 icSlotEntryCountOffset))
    buf.TestRegReg(Reg.RDX, Reg.RDX)
    buf.JeRel32(0)
    icMissPatches.Add(buf.Position - 4)

    buf.Mov32RegMemDisp32(Reg.R11, Reg.R9, (entryShapeOffset 0))
    buf.Emit(X64.cmpRegReg32 Reg.RCX Reg.R11)
    buf.JeRel32(0)
    let jeEntry0Patch = buf.Position - 4
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R9, (entryProtoOffset 0))
    buf.CmpImm32(Reg.R11, ownDynMapICGuardId)
    buf.JeRel32(0)
    let jeEntry0DynMapShapeMissPatch = buf.Position - 4

    let entry1SearchPos = buf.Position
    buf.CmpImm32(Reg.RDX, 1)
    buf.Emit(X64.jleRel32 0)
    let jleEntry1InheritedExtraPatch = buf.Position - 4
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R9, (entryShapeOffset 1))
    buf.Emit(X64.cmpRegReg32 Reg.RCX Reg.R11)
    buf.JeRel32(0)
    let jeEntry1Patch = buf.Position - 4
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R9, (entryProtoOffset 1))
    buf.CmpImm32(Reg.R11, ownDynMapICGuardId)
    buf.JeRel32(0)
    let jeEntry1DynMapShapeMissPatch = buf.Position - 4

    let entry2SearchPos = buf.Position
    buf.CmpImm32(Reg.RDX, 2)
    buf.Emit(X64.jleRel32 0)
    icMissPatches.Add(buf.Position - 4)
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R9, (entryShapeOffset 2))
    buf.Emit(X64.cmpRegReg32 Reg.RCX Reg.R11)
    buf.JeRel32(0)
    let jeEntry2Patch = buf.Position - 4
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R9, (entryProtoOffset 2))
    buf.CmpImm32(Reg.R11, ownDynMapICGuardId)
    buf.JeRel32(0)
    let jeEntry2DynMapShapeMissPatch = buf.Position - 4

    let entry3SearchPos = buf.Position
    buf.CmpImm32(Reg.RDX, 3)
    buf.Emit(X64.jleRel32 0)
    icMissPatches.Add(buf.Position - 4)
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R9, (entryShapeOffset 3))
    buf.Emit(X64.cmpRegReg32 Reg.RCX Reg.R11)
    buf.JeRel32(0)
    let jeEntry3Patch = buf.Position - 4
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R9, (entryProtoOffset 3))
    buf.CmpImm32(Reg.R11, ownDynMapICGuardId)
    buf.JeRel32(0)
    let jeEntry3DynMapShapeMissPatch = buf.Position - 4
    buf.JmpRel32(0)
    icMissPatches.Add(buf.Position - 4)

    // A deleted property leaves the hole marker (7) in its slot while the object keeps
    // its shape, so a shape hit can land on a hole: that is a miss, and the slow path
    // decides (absent, or found further up the chain). The value is loaded through R11
    // so RAX (symbol index) and RDI (receiver) stay intact for the slow path.
    let emitOwnShapeEntryHit entry =
        buf.Mov32RegMemDisp32(Reg.RDX, Reg.R9, (entryByteOffset entry))
        buf.Mov32RegMemDisp32(Reg.R11, Reg.R8, 8)
        buf.AddRegReg(Reg.R11, Reg.R14)
        buf.SubImm32(Reg.RDX, 4)
        buf.Emit(movReg32MemSib Reg.R11 Reg.R11 Reg.RDX)
        buf.CmpImm32(Reg.R11, 7)
        buf.JeRel32(0)
        icMissPatches.Add(buf.Position - 4)
        buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.R11)
        buf.AddImm32(Reg.R13, 8)
        buf.Ret()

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
        let accessorSlowPatches = ResizeArray<int>()
        let dynHashProbePatches = ResizeArray<int>()

        buf.MovMemDisp32Reg(Reg.R14, currentNameSymbolDisp, Reg.RAX)
        buf.Mov32RegMemDisp32(Reg.RAX, Reg.R8, objDynMapRefDisp)
        buf.TestRegReg(Reg.RAX, Reg.RAX)
        buf.JeRel32(0)
        dynMissPatches.Add(buf.Position - 4)
        buf.MovRegReg(Reg.R11, Reg.RAX)
        buf.Emit(andImm32 Reg.R11 7)
        buf.JneRel32(0)
        dynMissPatches.Add(buf.Position - 4)

        buf.AddRegReg(Reg.RAX, Reg.R14)                // RAX = dyn-map abs
        buf.Mov32RegMemDisp32(Reg.R11, Reg.RAX, 0)
        buf.Emit(andImm32 Reg.R11 0xFF)
        buf.CmpImm32(Reg.R11, dynMapTag)
        buf.JneRel32(0)
        dynMissPatches.Add(buf.Position - 4)

        buf.Mov32RegMemDisp32(Reg.RDX, Reg.RAX, dynMapBucketsDisp)
        buf.TestRegReg(Reg.RDX, Reg.RDX)
        buf.JeRel32(0)
        dynMissPatches.Add(buf.Position - 4)
        buf.MovRegReg(Reg.R11, Reg.RDX)
        buf.Emit(andImm32 Reg.R11 7)
        buf.JneRel32(0)
        dynMissPatches.Add(buf.Position - 4)
        buf.AddRegReg(Reg.RDX, Reg.R14)                // RDX = bucket array abs

        buf.Mov32RegMemDisp32(Reg.R11, Reg.RDX, 0)
        buf.MovRegReg(Reg.R10, Reg.R11)
        buf.Emit(andImm32 Reg.R10 0xFF)
        buf.CmpImm32(Reg.R10, 4)
        buf.JneRel32(0)
        dynMissPatches.Add(buf.Position - 4)
        // Dyn-map entries sit at arrayDataDisp for BOTH small and large buckets — the
        // QuoteLang readers use tailArr<JsArrayHeader> (offset 8) consistently, so a
        // "large" buckets array just stores entry0 over the large header's spare
        // fields. So do NOT bail on the large-array sentinel — proceed at
        // arrayDataDisp. The original `je miss` here disengaged the inline IC for
        // large dyn-maps (the +1.9s stride-4 regression and a pre-existing slow path).

        buf.Mov32RegMemDisp32(Reg.R10, Reg.R9, ((entryShapeOffset entry) + 4))
        buf.Mov32RegMemDisp32(Reg.RCX, Reg.R9, (entryByteOffset entry)) // cached bucket pair index
        buf.Mov32RegMemDisp32(Reg.R11, Reg.RAX, dynMapCapacitySmiDisp)
        buf.ShrImm(Reg.R11, 3)
        buf.ShlImm(Reg.R11, 1)
        buf.CmpRegReg(Reg.RCX, Reg.R11)
        buf.Emit(X64.jgeRel32 0)
        dynHashProbePatches.Add(buf.Position - 4)

        buf.Emit(movReg32MemSibDisp8 Reg.R11 Reg.RDX Reg.RCX 4 arrayDataDisp)
        buf.Emit(X64.cmpRegReg32 Reg.R11 Reg.R10)
        buf.JneRel32(0)
        dynHashProbePatches.Add(buf.Position - 4)
        emitDynMapReadAccessorGuard buf dynMissPatches accessorSlowPatches
        buf.AddImm32(Reg.RCX, 1)
        buf.Emit(movReg32MemSibDisp8 Reg.RAX Reg.RDX Reg.RCX 4 arrayDataDisp)
        buf.CmpImm32(Reg.RAX, 0x7)
        buf.JeRel32(0)
        dynMissPatches.Add(buf.Position - 4)
        buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
        buf.AddImm32(Reg.R13, 8)
        buf.Ret()

        let hashProbePos = buf.Position
        for patch in dynHashProbePatches do
            patchRel32 buf patch hashProbePos
        buf.Mov32RegMemDisp32(Reg.RAX, Reg.RAX, dynMapCapacitySmiDisp)
        buf.ShrImm(Reg.RAX, 3)
        buf.SubImm32(Reg.RAX, 1)                  // RAX = bucket mask
        buf.MovRegMemDisp8(Reg.RCX, Reg.R9, (sbyte Js.Runtime.Context.ICDataPropHashOffset))
        buf.Emit(andRegReg Reg.RCX Reg.RAX)               // RCX = bucket index
        let probeLoopPos = buf.Position
        buf.MovRegReg(Reg.R11, Reg.RCX)
        buf.ShlImm(Reg.R11, 1)                    // pair index = bucket * 2
        buf.Emit(movReg32MemSibDisp8 Reg.R11 Reg.RDX Reg.R11 4 arrayDataDisp)
        buf.TestRegReg(Reg.R11, Reg.R11)
        buf.JeRel32(0)
        dynMissPatches.Add(buf.Position - 4)
        buf.Emit(X64.cmpRegReg32 Reg.R11 Reg.R10)
        buf.JeRel32(0)
        let jeHashKeyFoundPatch = buf.Position - 4
        buf.AddImm32(Reg.RCX, 1)
        buf.Emit(andRegReg Reg.RCX Reg.RAX)
        buf.JmpRel32((probeLoopPos - (buf.Position + 5)))
        let hashKeyFoundPos = buf.Position
        patchRel32 buf jeHashKeyFoundPatch hashKeyFoundPos
        buf.ShlImm(Reg.RCX, 1)                    // bucket -> pair index
        emitDynMapReadAccessorGuard buf dynMissPatches accessorSlowPatches
        buf.MovRegReg(Reg.R11, Reg.RCX)
        buf.AddImm32(Reg.R11, 1)
        buf.Emit(movReg32MemSibDisp8 Reg.RAX Reg.RDX Reg.R11 4 arrayDataDisp)
        buf.CmpImm32(Reg.RAX, 0x7)
        buf.JeRel32(0)
        dynMissPatches.Add(buf.Position - 4)
        buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
        buf.AddImm32(Reg.R13, 8)
        buf.Ret()
        // Unlike a missing entry, an accessor is a found property: do not
        // continue searching other polymorphic IC entries.
        for patch in accessorSlowPatches do
            icAccessorSlowPatches.Add patch

        match dynMapContinueSearchPos entry with
        | Some continueSearchPos ->
            let resumeSearchPos = buf.Position
            for patch in dynMissPatches do
                patchRel32 buf patch resumeSearchPos
            buf.Mov32RegMemDisp32(Reg.RDX, Reg.R9, (int32 icSlotEntryCountOffset))
            buf.Mov32RegMemDisp32(Reg.RCX, Reg.R8, 4)
            buf.JmpRel32(0)
            patchRel32 buf (buf.Position - 4) continueSearchPos
        | None ->
            for patch in dynMissPatches do
                icMissPatches.Add patch

    let emitEntryHit entry inheritedForEntry0 =
        buf.Mov32RegMemDisp32(Reg.RDX, Reg.R9, (entryProtoOffset entry))
        buf.TestRegReg(Reg.RDX, Reg.RDX)
        buf.JeRel32(0)
        let jeOwnShapePatch = buf.Position - 4
        buf.CmpImm32(Reg.RDX, ownDynMapICGuardId)
        buf.JeRel32(0)
        let jeDynMapPatch = buf.Position - 4
        // An own accessor: call the getter the shape slot holds.
        buf.CmpImm32(Reg.RDX, ownAccessorICGuardId)
        buf.JneRel32(0)
        let jneNotOwnAccessorPatch = buf.Position - 4
        buf.MovMemDisp32Reg(Reg.R14, currentNameSymbolDisp, Reg.RAX)
        ownAccessorJumpPatches.Add(emitOwnAccessorEntryLoad buf (entryByteOffset entry) icMissPatches)
        patchRel32 buf jneNotOwnAccessorPatch buf.Position
        if inheritedForEntry0 then
            buf.JmpRel32(0)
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
            buf.JmpRel32(0)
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

    let inheritedExtraCheckPos = buf.Position
    patchRel32 buf jleEntry1InheritedExtraPatch inheritedExtraCheckPos
    let inheritedHitPatches = ResizeArray<int>()
    emitInheritedExtraShapeCheck buf icMissPatches inheritedHitPatches

    // --- Inherited-property path: check validity cell at base+RDX.  If
    // the cell is non-zero, the cached value at slot+16 is still good. ---
    let inheritedPos = buf.Position
    patchRel32 buf entry0InheritedPatch inheritedPos
    for p in inheritedHitPatches do patchRel32 buf p inheritedPos
    buf.MovMemDisp32Reg(Reg.R14, currentNameSymbolDisp, Reg.RAX)
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R9, (int32 icSlotReceiverProtoOffset))
    buf.TestRegReg(Reg.R11, Reg.R11)
    buf.JeRel32(0)
    let jeMissingProtoGuardPatch = buf.Position - 4
    buf.Mov32RegMemDisp32(Reg.RCX, Reg.R8, 8)
    buf.AddRegReg(Reg.RCX, Reg.R14)
    buf.Mov32RegMemDisp32(Reg.RCX, Reg.RCX, 4)
    buf.Emit(X64.cmpRegReg32 Reg.RCX Reg.R11)
    buf.JneRel32(0)
    let jneProtoGuardPatch = buf.Position - 4
    buf.MovRegMemDisp32(Reg.R11, Reg.R14, validityCellBaseDisp)
    buf.Emit(movReg32MemSib Reg.R11 Reg.R11 Reg.RDX)      // R11 = validityCellBase[RDX]
    buf.TestRegReg(Reg.R11, Reg.R11)
    buf.JeRel32(0)
    let jeInvalidCellPatch = buf.Position - 4
    let jneInheritedDynMapPatch, jmpInheritedAccessorPatch = emitInheritedEntryLoad buf
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()

    // --- Non-object slow path: primitives/arrays use the canonical name-aware
    // heap accessor. Function receivers have their own direct helper below;
    // ordinary object misses still go through ic_slow_get so the IC can be
    // populated.
    let nonOrdinaryHeapDispatchPos = buf.Position
    patchRel32 buf jneNonOrdinaryHeapPatch nonOrdinaryHeapDispatchPos
    buf.CmpImm32(Reg.RDX, 3)
    buf.JeRel32(0)
    let jeFunctionHeapPatch = buf.Position - 4

    let namedSlowPos = buf.Position
    patchRel32 buf jneNonHeapPatch namedSlowPos

    // Non-ordinary receivers use the name-aware accessor because function
    // companion properties, arrays, and primitive prototypes need string-key
    // identity, not hash-only lookup.
    buf.MovMemDisp32Reg(Reg.R14, currentNameSymbolDisp, Reg.RAX)
    buf.MovRegMemDisp32(Reg.R11, Reg.R14, nameTableBaseDisp)
    buf.ShlImm(Reg.RAX, 4)
    buf.AddRegReg(Reg.R11, Reg.RAX)
    buf.Mov32RegMemDisp32(Reg.RSI, Reg.R11, nameEntryStringBitsOffset)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitRootedRawBuiltinCall buf 8 2 "obj_get_by_name"
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    let namedSlowDoneJump = buf.Position
    buf.JmpRel32(0)
    let proxySlowPos = buf.Position
    patchRel32 buf jeProxySemanticReadPatch proxySlowPos
    buf.MovMemDisp32Reg(Reg.R14, currentNameSymbolDisp, Reg.RAX)
    buf.MovRegMemDisp32(Reg.R11, Reg.R14, nameTableBaseDisp)
    buf.ShlImm(Reg.RAX, 4)
    buf.AddRegReg(Reg.R11, Reg.RAX)
    buf.Mov32RegMemDisp32(Reg.RSI, Reg.R11, nameEntryStringBitsOffset)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitRootedRawBuiltinCall buf 8 2 "baseline_named_get"
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    let proxySlowDoneJump = buf.Position
    buf.JmpRel32(0)

    // Function receivers are common in Closure/Kevlar startup. Keep special
    // function fields on the exact helper path; other named reads use ic_slow_get
    // so Function.prototype methods can populate the function-prototype IC.
    let functionSlowPos = buf.Position
    patchRel32 buf jeFunctionHeapPatch functionSlowPos
    let functionSpecialPatches = ResizeArray<int>()
    for specialSymbol in [| prototypeSymbol; getNameSymbol "name"; getNameSymbol "__proto__"; lengthSymbol |] do
        buf.CmpImm32(Reg.RAX, specialSymbol)
        buf.JeRel32(0)
        functionSpecialPatches.Add(buf.Position - 4)
    buf.JmpRel32(0)
    let functionICSlowJump = buf.Position - 4
    let functionSpecialPos = buf.Position
    for patch in functionSpecialPatches do
        patchRel32 buf patch functionSpecialPos
    buf.MovMemDisp32Reg(Reg.R14, currentNameSymbolDisp, Reg.RAX)
    buf.MovRegMemDisp32(Reg.R11, Reg.R14, nameTableBaseDisp)
    buf.ShlImm(Reg.RAX, 4)
    buf.AddRegReg(Reg.R11, Reg.RAX)
    buf.Mov32RegMemDisp32(Reg.RSI, Reg.R11, nameEntryStringBitsOffset)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitRootedRawBuiltinCall buf 8 2 "objGetFunctionByName"
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    let functionSlowDoneJump = buf.Position
    buf.JmpRel32(0)

    // --- Ordinary object cold own-dyn-map probe. A large share of YouTube's
    // first-run named IC slow paths resolve to own dynamic-map properties. Try
    // that narrow case before the full semantic path scans shape/prototypes.
    let ownDynProbePos = buf.Position
    for patch in icMissPatches do
        patchRel32 buf patch ownDynProbePos
    patchRel32 buf jeMissingProtoGuardPatch ownDynProbePos
    patchRel32 buf jneProtoGuardPatch ownDynProbePos
    patchRel32 buf jeInvalidCellPatch ownDynProbePos
    patchRel32 buf jneInheritedDynMapPatch ownDynProbePos

    let ownDynProbeMissPatches = ResizeArray<int>()
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R8, objDynMapRefDisp)
    buf.TestRegReg(Reg.R11, Reg.R11)
    buf.JeRel32(0)
    ownDynProbeMissPatches.Add(buf.Position - 4)
    buf.Emit(andImm32 Reg.R11 7)
    buf.JneRel32(0)
    ownDynProbeMissPatches.Add(buf.Position - 4)

    // Preserve the receiver, IC slot, and symbol index across the helper so a
    // miss can continue into ic_slow_get exactly as before. Use a 32-byte save
    // area to keep the call-frame alignment unchanged.
    buf.SubImm32(Reg.RSP, 32)
    buf.Emit(movMemReg Reg.RSP Reg.R9)
    buf.MovMemDisp8Reg(Reg.RSP, 8y, Reg.RAX)
    buf.MovMemDisp8Reg(Reg.RSP, 16y, Reg.RDI)
    buf.MovMemDisp32Reg(Reg.R14, currentNameSymbolDisp, Reg.RAX)
    buf.MovRegReg(Reg.RSI, Reg.R9)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitPushValueStackRootFrame buf 8
    buf.Push(Reg.R13)
    buf.Push(Reg.RSI)
    buf.Push(Reg.RDI)
    emitRawCall buf "ic_try_get_own_dynmap"
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.AddImm32(Reg.RSP, 16)
    buf.Pop(Reg.R13)
    emitPopRootDescriptor buf
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    buf.CmpImm32(Reg.RAX, 0x7)
    buf.JeRel32(0)
    let jeOwnDynProbeMissPatch = buf.Position - 4
    buf.AddImm32(Reg.RSP, 32)
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()

    let ownDynProbeRestorePos = buf.Position
    patchRel32 buf jeOwnDynProbeMissPatch ownDynProbeRestorePos
    buf.Emit(movRegMem Reg.R9 Reg.RSP)
    buf.MovRegMemDisp8(Reg.RAX, Reg.RSP, 8y)
    buf.MovRegMemDisp8(Reg.RDI, Reg.RSP, 16y)
    buf.AddImm32(Reg.RSP, 32)

    // --- Full semantic slow path: shape mismatch / invalid validity cell.
    // Call ic_slow_get(obj, propHash, ic_slot_addr).  The builtin updates
    // the slot.
    let accessorSlowPos = buf.Position
    for patch in icAccessorSlowPatches do
        patchRel32 buf patch accessorSlowPos
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.R14, currentNameSymbolDisp)
    let icSlowPos = buf.Position
    for patch in ownDynProbeMissPatches do
        patchRel32 buf patch icSlowPos
    for patch in stringProtoICMissPatches do
        patchRel32 buf patch icSlowPos
    for patch in arrayProtoICMissPatches do
        patchRel32 buf patch icSlowPos
    for patch in functionCompanionICMissPatches do
        patchRel32 buf patch icSlowPos
    for patch in functionPrototypeICMissPatches do
        patchRel32 buf patch icSlowPos
    patchRel32 buf functionICSlowJump icSlowPos

    // Set CurrentNameSymbol (some downstream builtins use it as a fast-find hint).
    buf.MovMemDisp32Reg(Reg.R14, currentNameSymbolDisp, Reg.RAX)

    // Load propHash from the IC slot metadata tail into RSI.
    buf.MovRegMemDisp8(Reg.RSI, Reg.R9, (sbyte Js.Runtime.Context.ICDataPropHashOffset))

    // ic_slow_get(obj=rdi, propHash=rsi, icSlotAddr=rdx).
    buf.MovRegReg(Reg.RDX, Reg.R9)

    // Flush alloc ptr to context, push value-stack root frame, push args.
    // SysV pre-CALL alignment pad: 4 pushes (r13+3 args) would land pre-CALL
    // at 8 mod 16; pad -8 before the pushes to reach 0 mod 16.  Pad sits
    // below the args so the callee still reads args from `[rbp + 16 + i*8]`.
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitPushValueStackRootFrame buf 8
    buf.SubImm32(Reg.RSP, 8)
    buf.Push(Reg.R13)
    buf.Push(Reg.RDX)
    buf.Push(Reg.RSI)
    buf.Push(Reg.RDI)
    emitRawCallNativeAddr buf icSlowGetAddr
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.AddImm32(Reg.RSP, 24)
    buf.Pop(Reg.R13)
    buf.AddImm32(Reg.RSP, 8)
    emitPopRootDescriptor buf
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)

    let afterSlowLookupPos = buf.Position
    patchRel32 buf (namedSlowDoneJump + 1) afterSlowLookupPos
    patchRel32 buf jmpInheritedAccessorPatch afterSlowLookupPos
    for patch in ownAccessorJumpPatches do
        patchRel32 buf patch afterSlowLookupPos
    patchRel32 buf (functionSlowDoneJump + 1) afterSlowLookupPos
    patchRel32 buf (proxySlowDoneJump + 1) afterSlowLookupPos

    // ic_slow_get returns 0x7 (Reserved2 tag) when it found an accessor; the
    // getter function + thisObj have been stashed in context state.  Invoke
    // the getter trampoline to actually run the JS getter.
    buf.CmpImm32(Reg.RAX, 0x7)
    buf.JneRel32(0)
    let jneNotAccessorPatch = buf.Position - 4
    buf.MovRegReg(Reg.RDI, Reg.RAX)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitPushValueStackRootFrame buf 8
    // Same SysV pad rationale: 2 pushes here would also need the pad.
    buf.SubImm32(Reg.RSP, 8)
    buf.Push(Reg.R13)
    buf.Push(Reg.RDI)
    emitRawCall buf "invoke_accessor_getter"
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.AddImm32(Reg.RSP, 8)
    buf.Pop(Reg.R13)
    buf.AddImm32(Reg.RSP, 8)
    emitPopRootDescriptor buf
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    let notAccessorPos = buf.Position
    patchRel32 buf jneNotAccessorPatch notAccessorPos

    // Push result, return.
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()

    // --- TypeError path for undefined / null receivers. ---
    let throwPos = buf.Position
    patchRel32 buf jeUndefinedPatch throwPos
    patchRel32 buf jeNullPatch throwPos
    emitTypeErrorDiagFromICSlot buf 1L
    buf.Push(Reg.RDI)
    buf.MovImm64(Reg.RAX, (uint64 typeErrorThrowAddr))
    buf.Emit(X64.callReg Reg.RAX)
    buf.AddImm32(Reg.RSP, 8)
    buf.MovImm64(Reg.RAX, (uint64 Js.Value.Tagged.jsUndefined))
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()

    writePerfMappedBuffer jit "b4_compileNamedReadICWord" buf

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
        buf.MovRegMemDisp8(Reg.RDI, Reg.R13, -8y)
        buf.MovMemDisp8Reg(Reg.R13, -8y, Reg.RAX)
        buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RDI)
        buf.AddImm32(Reg.R13, 8)
        buf.Ret()

    // --- Inputs: RAX = symbol_idx, R9 = ic_slot_addr ---
    // Ordinary-object monomorphic hits never need `currentNameSymbolDisp` stored
    // upfront; it is populated only on non-ordinary receivers or IC/dynmap slow paths.

    // --- Peek obj from the value stack (don't pop). ---
    buf.MovRegMemDisp8(Reg.RDI, Reg.R13, -8y)

    // --- TypeError for undefined / null. ---
    buf.CmpImm32(Reg.RDI, (int32 Js.Value.Tagged.jsUndefined))
    buf.JeRel32(0)
    let jeUndefinedPatch = buf.Position - 4
    buf.CmpImm32(Reg.RDI, (int32 Js.Value.Tagged.jsNull))
    buf.JeRel32(0)
    let jeNullPatch = buf.Position - 4

    // --- Tag check: heap only. ---
    buf.MovRegReg(Reg.RDX, Reg.RDI)
    buf.Emit(andImm32 Reg.RDX 7)
    buf.TestRegReg(Reg.RDX, Reg.RDX)
    buf.JneRel32(0)
    let jneNonHeapPatch = buf.Position - 4

    // --- Convert to abs in R8.  Only ordinary objects store a shape id at +4;
    // functions/arrays/regexps have different layouts and must use slow path.
    buf.MovRegReg(Reg.R8, Reg.RDI)
    buf.AddRegReg(Reg.R8, Reg.R14)
    // Method calls keep the original receiver on the value stack, while
    // guards inspect the current object if a collection forwarded it.
    let methodFwdLoopPos = buf.Position
    buf.Mov32RegMemDisp32(Reg.RCX, Reg.R8, 0)
    buf.MovRegReg(Reg.RDX, Reg.RCX)
    buf.Emit(andImm32 Reg.RDX 0xFF)
    buf.CmpImm32(Reg.RDX, 7)
    buf.JneRel32(0)
    let jneMethodNotForwardedPatch = buf.Position - 4
    buf.Mov32RegMemDisp32(Reg.R8, Reg.R8, 4)
    buf.AddRegReg(Reg.R8, Reg.R14)
    buf.JmpRel32((methodFwdLoopPos - (buf.Position + 5)))
    patchRel32 buf jneMethodNotForwardedPatch buf.Position

    // Ordinary JS objects (heap tag 2) bypass `prototype`/string/function
    // companion IC checks and avoid storing `currentNameSymbolDisp` on fast hits.
    buf.CmpImm32(Reg.RDX, 2)
    buf.JeRel32(0)
    let jeOrdinaryObjectFastPatch = buf.Position - 4

    buf.MovMemDisp32Reg(Reg.R14, currentNameSymbolDisp, Reg.RAX)
    buf.CmpImm32(Reg.RAX, prototypeSymbol)
    buf.JeRel32(0)
    let jePrototypeSkipCompanionICPatch = buf.Position - 4

    let stringProtoICMissPatches =
        emitStringPrimitiveProtoICFastPath buf (fun () -> emitResultWithReceiver ())
    let arrayProtoICMissPatches =
        emitArrayPrototypeICFastPath buf (fun () -> emitResultWithReceiver ())
    let functionCompanionICMissPatches =
        emitFunctionCompanionOwnICFastPath buf (fun () -> emitResultWithReceiver ())
    let functionPrototypeICMissPatches =
        emitFunctionPrototypeICFastPath buf (fun () -> emitResultWithReceiver ())
    patchRel32 buf jePrototypeSkipCompanionICPatch buf.Position
    buf.CmpImm32(Reg.RDX, 2)
    buf.JneRel32(0)
    let jneNonOrdinaryHeapPatch = buf.Position - 4
    patchRel32 buf jeOrdinaryObjectFastPatch buf.Position
    buf.Mov32RegMemDisp32(Reg.RCX, Reg.R8, 4)
    buf.CmpImm32(Reg.RCX, (int Js.Object.Shape.registry.ProxyShape.Id))
    buf.JeRel32(0)
    let jeProxySemanticMethodReadPatch = buf.Position - 4

    // --- Polymorphic own-data IC search. Entry0 may also be the conservative
    // inherited-property cache; entries 1-3 are own-data only.
    let icMissPatches = ResizeArray<int>()
    let icAccessorSlowPatches = ResizeArray<int>()
    let ownAccessorJumpPatches = ResizeArray<int>()
    let entryShapeOffset entry = int32 icSlotShapeIdOffset + entry * icSlotEntrySize
    let entryByteOffset entry = int32 icSlotByteOffsetOffset + entry * icSlotEntrySize
    let entryProtoOffset entry = int32 icSlotProtoValidityOffset + entry * icSlotEntrySize

    buf.Mov32RegMemDisp32(Reg.RDX, Reg.R9, (int32 icSlotEntryCountOffset))
    buf.TestRegReg(Reg.RDX, Reg.RDX)
    buf.JeRel32(0)
    icMissPatches.Add(buf.Position - 4)

    buf.Mov32RegMemDisp32(Reg.R11, Reg.R9, (entryShapeOffset 0))
    buf.Emit(X64.cmpRegReg32 Reg.RCX Reg.R11)
    buf.JeRel32(0)
    let jeEntry0Patch = buf.Position - 4
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R9, (entryProtoOffset 0))
    buf.CmpImm32(Reg.R11, ownDynMapICGuardId)
    buf.JeRel32(0)
    let jeEntry0DynMapShapeMissPatch = buf.Position - 4

    let entry1SearchPos = buf.Position
    buf.CmpImm32(Reg.RDX, 1)
    buf.Emit(X64.jleRel32 0)
    let jleEntry1InheritedExtraPatch = buf.Position - 4
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R9, (entryShapeOffset 1))
    buf.Emit(X64.cmpRegReg32 Reg.RCX Reg.R11)
    buf.JeRel32(0)
    let jeEntry1Patch = buf.Position - 4
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R9, (entryProtoOffset 1))
    buf.CmpImm32(Reg.R11, ownDynMapICGuardId)
    buf.JeRel32(0)
    let jeEntry1DynMapShapeMissPatch = buf.Position - 4

    let entry2SearchPos = buf.Position
    buf.CmpImm32(Reg.RDX, 2)
    buf.Emit(X64.jleRel32 0)
    icMissPatches.Add(buf.Position - 4)
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R9, (entryShapeOffset 2))
    buf.Emit(X64.cmpRegReg32 Reg.RCX Reg.R11)
    buf.JeRel32(0)
    let jeEntry2Patch = buf.Position - 4
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R9, (entryProtoOffset 2))
    buf.CmpImm32(Reg.R11, ownDynMapICGuardId)
    buf.JeRel32(0)
    let jeEntry2DynMapShapeMissPatch = buf.Position - 4

    let entry3SearchPos = buf.Position
    buf.CmpImm32(Reg.RDX, 3)
    buf.Emit(X64.jleRel32 0)
    icMissPatches.Add(buf.Position - 4)
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R9, (entryShapeOffset 3))
    buf.Emit(X64.cmpRegReg32 Reg.RCX Reg.R11)
    buf.JeRel32(0)
    let jeEntry3Patch = buf.Position - 4
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R9, (entryProtoOffset 3))
    buf.CmpImm32(Reg.R11, ownDynMapICGuardId)
    buf.JeRel32(0)
    let jeEntry3DynMapShapeMissPatch = buf.Position - 4
    buf.JmpRel32(0)
    icMissPatches.Add(buf.Position - 4)

    // A hole (7) in the slot is a deleted property: a miss (see compileNamedReadICWord).
    let emitOwnShapeEntryHit entry =
        buf.Mov32RegMemDisp32(Reg.RDX, Reg.R9, (entryByteOffset entry))
        buf.Mov32RegMemDisp32(Reg.R11, Reg.R8, 8)
        buf.AddRegReg(Reg.R11, Reg.R14)
        buf.SubImm32(Reg.RDX, 4)
        buf.Emit(movReg32MemSib Reg.R11 Reg.R11 Reg.RDX)
        buf.CmpImm32(Reg.R11, 7)
        buf.JeRel32(0)
        icMissPatches.Add(buf.Position - 4)
        buf.MovRegReg(Reg.RAX, Reg.R11)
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
        let accessorSlowPatches = ResizeArray<int>()

        buf.MovMemDisp32Reg(Reg.R14, currentNameSymbolDisp, Reg.RAX)
        buf.Mov32RegMemDisp32(Reg.RAX, Reg.R8, objDynMapRefDisp)
        buf.TestRegReg(Reg.RAX, Reg.RAX)
        buf.JeRel32(0)
        dynMissPatches.Add(buf.Position - 4)
        buf.MovRegReg(Reg.R11, Reg.RAX)
        buf.Emit(andImm32 Reg.R11 7)
        buf.JneRel32(0)
        dynMissPatches.Add(buf.Position - 4)

        buf.AddRegReg(Reg.RAX, Reg.R14)
        buf.Mov32RegMemDisp32(Reg.R11, Reg.RAX, 0)
        buf.Emit(andImm32 Reg.R11 0xFF)
        buf.CmpImm32(Reg.R11, dynMapTag)
        buf.JneRel32(0)
        dynMissPatches.Add(buf.Position - 4)

        buf.Mov32RegMemDisp32(Reg.RDX, Reg.RAX, dynMapBucketsDisp)
        buf.TestRegReg(Reg.RDX, Reg.RDX)
        buf.JeRel32(0)
        dynMissPatches.Add(buf.Position - 4)
        buf.MovRegReg(Reg.R11, Reg.RDX)
        buf.Emit(andImm32 Reg.R11 7)
        buf.JneRel32(0)
        dynMissPatches.Add(buf.Position - 4)
        buf.AddRegReg(Reg.RDX, Reg.R14)

        buf.Mov32RegMemDisp32(Reg.R11, Reg.RDX, 0)
        buf.MovRegReg(Reg.R10, Reg.R11)
        buf.Emit(andImm32 Reg.R10 0xFF)
        buf.CmpImm32(Reg.R10, 4)
        buf.JneRel32(0)
        dynMissPatches.Add(buf.Position - 4)
        // Dyn-map entries sit at arrayDataDisp for BOTH small and large buckets — the
        // QuoteLang readers use tailArr<JsArrayHeader> (offset 8) consistently, so a
        // "large" buckets array just stores entry0 over the large header's spare
        // fields. So do NOT bail on the large-array sentinel — proceed at
        // arrayDataDisp. The original `je miss` here disengaged the inline IC for
        // large dyn-maps (the +1.9s stride-4 regression and a pre-existing slow path).

        buf.Mov32RegMemDisp32(Reg.R10, Reg.R9, ((entryShapeOffset entry) + 4))
        buf.Mov32RegMemDisp32(Reg.RCX, Reg.R9, (entryByteOffset entry))
        buf.Mov32RegMemDisp32(Reg.R11, Reg.RAX, dynMapCapacitySmiDisp)
        buf.ShrImm(Reg.R11, 3)
        buf.ShlImm(Reg.R11, 1)
        buf.CmpRegReg(Reg.RCX, Reg.R11)
        buf.Emit(X64.jgeRel32 0)
        dynHashProbePatches.Add(buf.Position - 4)

        buf.Emit(movReg32MemSibDisp8 Reg.R11 Reg.RDX Reg.RCX 4 arrayDataDisp)
        buf.Emit(X64.cmpRegReg32 Reg.R11 Reg.R10)
        buf.JneRel32(0)
        dynHashProbePatches.Add(buf.Position - 4)
        emitDynMapReadAccessorGuard buf dynMissPatches accessorSlowPatches
        buf.AddImm32(Reg.RCX, 1)
        buf.Emit(movReg32MemSibDisp8 Reg.RAX Reg.RDX Reg.RCX 4 arrayDataDisp)
        buf.CmpImm32(Reg.RAX, 0x7)
        buf.JeRel32(0)
        dynMissPatches.Add(buf.Position - 4)
        emitResultWithReceiver ()

        let hashProbePos = buf.Position
        for patch in dynHashProbePatches do
            patchRel32 buf patch hashProbePos
        buf.Mov32RegMemDisp32(Reg.RAX, Reg.RAX, dynMapCapacitySmiDisp)
        buf.ShrImm(Reg.RAX, 3)
        buf.SubImm32(Reg.RAX, 1)
        buf.MovRegMemDisp8(Reg.RCX, Reg.R9, (sbyte Js.Runtime.Context.ICDataPropHashOffset))
        buf.Emit(andRegReg Reg.RCX Reg.RAX)
        let probeLoopPos = buf.Position
        buf.MovRegReg(Reg.R11, Reg.RCX)
        buf.ShlImm(Reg.R11, 1)                    // pair index = bucket * 2
        buf.Emit(movReg32MemSibDisp8 Reg.R11 Reg.RDX Reg.R11 4 arrayDataDisp)
        buf.TestRegReg(Reg.R11, Reg.R11)
        buf.JeRel32(0)
        dynMissPatches.Add(buf.Position - 4)
        buf.Emit(X64.cmpRegReg32 Reg.R11 Reg.R10)
        buf.JeRel32(0)
        let jeHashKeyFoundPatch = buf.Position - 4
        buf.AddImm32(Reg.RCX, 1)
        buf.Emit(andRegReg Reg.RCX Reg.RAX)
        buf.JmpRel32((probeLoopPos - (buf.Position + 5)))
        let hashKeyFoundPos = buf.Position
        patchRel32 buf jeHashKeyFoundPatch hashKeyFoundPos
        buf.ShlImm(Reg.RCX, 1)                    // bucket -> pair index
        emitDynMapReadAccessorGuard buf dynMissPatches accessorSlowPatches
        buf.MovRegReg(Reg.R11, Reg.RCX)
        buf.AddImm32(Reg.R11, 1)
        buf.Emit(movReg32MemSibDisp8 Reg.RAX Reg.RDX Reg.R11 4 arrayDataDisp)
        buf.CmpImm32(Reg.RAX, 0x7)
        buf.JeRel32(0)
        dynMissPatches.Add(buf.Position - 4)
        emitResultWithReceiver ()
        for patch in accessorSlowPatches do
            icAccessorSlowPatches.Add patch

        match dynMapContinueSearchPos entry with
        | Some continueSearchPos ->
            let resumeSearchPos = buf.Position
            for patch in dynMissPatches do
                patchRel32 buf patch resumeSearchPos
            buf.Mov32RegMemDisp32(Reg.RDX, Reg.R9, (int32 icSlotEntryCountOffset))
            buf.Mov32RegMemDisp32(Reg.RCX, Reg.R8, 4)
            buf.JmpRel32(0)
            patchRel32 buf (buf.Position - 4) continueSearchPos
        | None ->
            for patch in dynMissPatches do
                icMissPatches.Add patch

    let emitEntryHit entry inheritedForEntry0 =
        buf.Mov32RegMemDisp32(Reg.RDX, Reg.R9, (entryProtoOffset entry))
        buf.TestRegReg(Reg.RDX, Reg.RDX)
        buf.JeRel32(0)
        let jeOwnShapePatch = buf.Position - 4
        buf.CmpImm32(Reg.RDX, ownDynMapICGuardId)
        buf.JeRel32(0)
        let jeDynMapPatch = buf.Position - 4
        // An own accessor: call the getter the shape slot holds.
        buf.CmpImm32(Reg.RDX, ownAccessorICGuardId)
        buf.JneRel32(0)
        let jneNotOwnAccessorPatch = buf.Position - 4
        buf.MovMemDisp32Reg(Reg.R14, currentNameSymbolDisp, Reg.RAX)
        ownAccessorJumpPatches.Add(emitOwnAccessorEntryLoad buf (entryByteOffset entry) icMissPatches)
        patchRel32 buf jneNotOwnAccessorPatch buf.Position
        if inheritedForEntry0 then
            buf.JmpRel32(0)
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
            buf.JmpRel32(0)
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

    let inheritedExtraCheckPos = buf.Position
    patchRel32 buf jleEntry1InheritedExtraPatch inheritedExtraCheckPos
    let inheritedHitPatches = ResizeArray<int>()
    emitInheritedExtraShapeCheck buf icMissPatches inheritedHitPatches

    // --- Inherited-property hit via validity cell. ---
    let inheritedPos = buf.Position
    patchRel32 buf entry0InheritedPatch inheritedPos
    for p in inheritedHitPatches do patchRel32 buf p inheritedPos
    buf.MovMemDisp32Reg(Reg.R14, currentNameSymbolDisp, Reg.RAX)
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R9, (int32 icSlotReceiverProtoOffset))
    buf.TestRegReg(Reg.R11, Reg.R11)
    buf.JeRel32(0)
    let jeMissingProtoGuardPatch = buf.Position - 4
    buf.Mov32RegMemDisp32(Reg.RCX, Reg.R8, 8)
    buf.AddRegReg(Reg.RCX, Reg.R14)
    buf.Mov32RegMemDisp32(Reg.RCX, Reg.RCX, 4)
    buf.Emit(X64.cmpRegReg32 Reg.RCX Reg.R11)
    buf.JneRel32(0)
    let jneProtoGuardPatch = buf.Position - 4
    buf.MovRegMemDisp32(Reg.R11, Reg.R14, validityCellBaseDisp)
    buf.Emit(movReg32MemSib Reg.R11 Reg.R11 Reg.RDX)
    buf.TestRegReg(Reg.R11, Reg.R11)
    buf.JeRel32(0)
    let jeInvalidCellPatch = buf.Position - 4
    let jneInheritedDynMapPatch, jmpInheritedAccessorPatch = emitInheritedEntryLoad buf
    emitResultWithReceiver ()

    // --- Non-object slow path: primitives/arrays use the canonical name-aware
    // heap accessor. Function receivers have their own direct helper below;
    // ordinary object misses still go through ic_slow_get so the IC can be
    // populated.
    let nonOrdinaryHeapDispatchPos = buf.Position
    patchRel32 buf jneNonOrdinaryHeapPatch nonOrdinaryHeapDispatchPos
    buf.CmpImm32(Reg.RDX, 3)
    buf.JeRel32(0)
    let jeFunctionHeapPatch = buf.Position - 4

    let namedSlowPos = buf.Position
    patchRel32 buf jneNonHeapPatch namedSlowPos

    // Non-ordinary receivers use the name-aware accessor because function
    // companion properties, arrays, and primitive prototypes need string-key
    // identity, not hash-only lookup.
    buf.MovMemDisp32Reg(Reg.R14, currentNameSymbolDisp, Reg.RAX)
    buf.MovRegMemDisp32(Reg.R11, Reg.R14, nameTableBaseDisp)
    buf.ShlImm(Reg.RAX, 4)
    buf.AddRegReg(Reg.R11, Reg.RAX)
    buf.Mov32RegMemDisp32(Reg.RSI, Reg.R11, nameEntryStringBitsOffset)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitRootedRawBuiltinCall buf 0 2 "obj_get_by_name"
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    let namedSlowDoneJump = buf.Position
    buf.JmpRel32(0)
    let proxySlowPos = buf.Position
    patchRel32 buf jeProxySemanticMethodReadPatch proxySlowPos
    buf.MovMemDisp32Reg(Reg.R14, currentNameSymbolDisp, Reg.RAX)
    buf.MovRegMemDisp32(Reg.R11, Reg.R14, nameTableBaseDisp)
    buf.ShlImm(Reg.RAX, 4)
    buf.AddRegReg(Reg.R11, Reg.RAX)
    buf.Mov32RegMemDisp32(Reg.RSI, Reg.R11, nameEntryStringBitsOffset)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitRootedRawBuiltinCall buf 0 2 "baseline_named_get"
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    let proxySlowDoneJump = buf.Position
    buf.JmpRel32(0)

    // Function receivers are common in Closure/Kevlar startup. Keep special
    // function fields on the exact helper path; other named reads use ic_slow_get
    // so Function.prototype methods can populate the function-prototype IC.
    let functionSlowPos = buf.Position
    patchRel32 buf jeFunctionHeapPatch functionSlowPos
    let functionSpecialPatches = ResizeArray<int>()
    for specialSymbol in [| prototypeSymbol; getNameSymbol "name"; getNameSymbol "__proto__"; lengthSymbol |] do
        buf.CmpImm32(Reg.RAX, specialSymbol)
        buf.JeRel32(0)
        functionSpecialPatches.Add(buf.Position - 4)
    buf.JmpRel32(0)
    let functionICSlowJump = buf.Position - 4
    let functionSpecialPos = buf.Position
    for patch in functionSpecialPatches do
        patchRel32 buf patch functionSpecialPos
    buf.MovMemDisp32Reg(Reg.R14, currentNameSymbolDisp, Reg.RAX)
    buf.MovRegMemDisp32(Reg.R11, Reg.R14, nameTableBaseDisp)
    buf.ShlImm(Reg.RAX, 4)
    buf.AddRegReg(Reg.R11, Reg.RAX)
    buf.Mov32RegMemDisp32(Reg.RSI, Reg.R11, nameEntryStringBitsOffset)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitRootedRawBuiltinCall buf 0 2 "objGetFunctionByName"
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    let functionSlowDoneJump = buf.Position
    buf.JmpRel32(0)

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
    patchRel32 buf jneInheritedDynMapPatch ownDynProbePos

    let ownDynProbeMissPatches = ResizeArray<int>()
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R8, objDynMapRefDisp)
    buf.TestRegReg(Reg.R11, Reg.R11)
    buf.JeRel32(0)
    ownDynProbeMissPatches.Add(buf.Position - 4)
    buf.Emit(andImm32 Reg.R11 7)
    buf.JneRel32(0)
    ownDynProbeMissPatches.Add(buf.Position - 4)

    // Preserve the receiver, IC slot, and symbol index across the helper so a
    // miss can continue into ic_slow_get exactly as before. The receiver remains
    // live on the value stack for method reads, so the root frame consumes 0.
    buf.SubImm32(Reg.RSP, 32)
    buf.Emit(movMemReg Reg.RSP Reg.R9)
    buf.MovMemDisp8Reg(Reg.RSP, 8y, Reg.RAX)
    buf.MovMemDisp8Reg(Reg.RSP, 16y, Reg.RDI)
    buf.MovMemDisp32Reg(Reg.R14, currentNameSymbolDisp, Reg.RAX)
    buf.MovRegReg(Reg.RSI, Reg.R9)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitPushValueStackRootFrame buf 0
    buf.Push(Reg.R13)
    buf.Push(Reg.RSI)
    buf.Push(Reg.RDI)
    emitRawCall buf "ic_try_get_own_dynmap"
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.AddImm32(Reg.RSP, 16)
    buf.Pop(Reg.R13)
    emitPopRootDescriptor buf
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    buf.CmpImm32(Reg.RAX, 0x7)
    buf.JeRel32(0)
    let jeOwnDynProbeMissPatch = buf.Position - 4
    buf.AddImm32(Reg.RSP, 32)
    emitResultWithReceiver ()

    let ownDynProbeRestorePos = buf.Position
    patchRel32 buf jeOwnDynProbeMissPatch ownDynProbeRestorePos
    buf.Emit(movRegMem Reg.R9 Reg.RSP)
    buf.MovRegMemDisp8(Reg.RAX, Reg.RSP, 8y)
    buf.MovRegMemDisp8(Reg.RDI, Reg.RSP, 16y)
    buf.AddImm32(Reg.RSP, 32)

    // --- Ordinary object slow path: call ic_slow_get to look up + populate IC. ---
    let accessorSlowPos = buf.Position
    for patch in icAccessorSlowPatches do
        patchRel32 buf patch accessorSlowPos
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.R14, currentNameSymbolDisp)
    let icSlowPos = buf.Position
    for patch in ownDynProbeMissPatches do
        patchRel32 buf patch icSlowPos
    for patch in stringProtoICMissPatches do
        patchRel32 buf patch icSlowPos
    for patch in arrayProtoICMissPatches do
        patchRel32 buf patch icSlowPos
    for patch in functionCompanionICMissPatches do
        patchRel32 buf patch icSlowPos
    for patch in functionPrototypeICMissPatches do
        patchRel32 buf patch icSlowPos
    patchRel32 buf functionICSlowJump icSlowPos

    // Set CurrentNameSymbol for downstream builtins.
    buf.MovMemDisp32Reg(Reg.R14, currentNameSymbolDisp, Reg.RAX)

    // propHash from the IC slot metadata tail, ic_slot_addr in R9.
    buf.MovRegMemDisp8(Reg.RSI, Reg.R9, (sbyte Js.Runtime.Context.ICDataPropHashOffset))
    buf.MovRegReg(Reg.RDX, Reg.R9)

    // SysV alignment pad before the 4 pushes — see compileNamedReadICWord
    // for rationale.  Pad below args so callee can still read them at
    // `[rbp + 16 + i*8]`.
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitPushValueStackRootFrame buf 0
    buf.SubImm32(Reg.RSP, 8)
    buf.Push(Reg.R13)
    buf.Push(Reg.RDX)
    buf.Push(Reg.RSI)
    buf.Push(Reg.RDI)
    emitRawCallNativeAddr buf icSlowGetAddr
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.AddImm32(Reg.RSP, 24)
    buf.Pop(Reg.R13)
    buf.AddImm32(Reg.RSP, 8)
    emitPopRootDescriptor buf
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)

    let afterSlowLookupPos = buf.Position
    patchRel32 buf (namedSlowDoneJump + 1) afterSlowLookupPos
    patchRel32 buf jmpInheritedAccessorPatch afterSlowLookupPos
    for patch in ownAccessorJumpPatches do
        patchRel32 buf patch afterSlowLookupPos
    patchRel32 buf (functionSlowDoneJump + 1) afterSlowLookupPos
    patchRel32 buf (proxySlowDoneJump + 1) afterSlowLookupPos

    // Accessor sentinel handling.
    buf.CmpImm32(Reg.RAX, 0x7)
    buf.JneRel32(0)
    let jneNotAccessorPatch = buf.Position - 4
    buf.MovRegReg(Reg.RDI, Reg.RAX)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitPushValueStackRootFrame buf 0
    buf.SubImm32(Reg.RSP, 8)
    buf.Push(Reg.R13)
    buf.Push(Reg.RDI)
    emitRawCall buf "invoke_accessor_getter"
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.AddImm32(Reg.RSP, 8)
    buf.Pop(Reg.R13)
    buf.AddImm32(Reg.RSP, 8)
    emitPopRootDescriptor buf
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    let notAccessorPos = buf.Position
    patchRel32 buf jneNotAccessorPatch notAccessorPos

    emitResultWithReceiver ()

    // --- TypeError path for undefined/null. ---
    let throwPos = buf.Position
    patchRel32 buf jeUndefinedPatch throwPos
    patchRel32 buf jeNullPatch throwPos
    emitTypeErrorDiagFromICSlot buf 2L
    buf.Push(Reg.RDI)
    buf.MovImm64(Reg.RAX, (uint64 typeErrorThrowAddr))
    buf.Emit(X64.callReg Reg.RAX)
    buf.AddImm32(Reg.RSP, 8)
    buf.MovImm64(Reg.RAX, (uint64 Js.Value.Tagged.jsUndefined))
    emitResultWithReceiver ()
    writePerfMappedBuffer jit "b4_compileMethodNamedReadICWord" buf

let private emitThrowValueInRaxForWord (buf: CodeBuffer) =
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    buf.MovRegMemDisp32(Reg.RDX, Reg.R14, exceptionHandlerChainDisp)
    buf.TestRegReg(Reg.RDX, Reg.RDX)
    buf.JeRel32(0)
    let jeUncaughtPatch = buf.Position - 4
    buf.MovRegMemDisp8(Reg.R8, Reg.RDX, 8y)
    buf.Emit(movRegMem Reg.R9 Reg.RDX)
    buf.MovMemDisp32Reg(Reg.R14, exceptionHandlerChainDisp, Reg.R9)
    buf.MovRegMemDisp8(Reg.R9, Reg.RDX, 24y)
    buf.MovMemDisp32Reg(Reg.R14, gcRootSpillBaseDisp, Reg.R9)
    buf.TestRegReg(Reg.R9, Reg.R9)
    let jeNoRootFramePatch = buf.Position
    buf.JeRel32(0)
    buf.MovRegMemDisp8(Reg.R9, Reg.R9, 8y)
    let jmpRootCountDonePatch = buf.Position
    buf.JmpRel32(0)
    let noRootFramePos = buf.Position
    patchRel32 buf (jeNoRootFramePatch + 2) noRootFramePos
    buf.XorRegReg(Reg.R9, Reg.R9)
    let rootCountDonePos = buf.Position
    patchRel32 buf (jmpRootCountDonePatch + 1) rootCountDonePos
    buf.MovMemDisp32Reg(Reg.R14, gcRootSpillCountDisp, Reg.R9)
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    buf.MovRegMemDisp8(Reg.RBP, Reg.RDX, 16y)
    // R13 / R15 as a baseline catch frame saved them. R14 (heap and context base, pinned) is
    // the same in every frame of the chain and is NOT reloaded: the handler may be a LowCodeGen
    // catch frame (an F# `try` around a call of JS code, QuoteLang), whose frame is three words
    // and a bookmark (JitConvention.CatchFrame), with a root frame where this one has R14.
    buf.MovRegMemDisp8(Reg.R13, Reg.RDX, 32y)
    buf.MovRegMemDisp8(Reg.R15, Reg.RDX, 48y)
    // The thrown value also in the context: a LowCodeGen handler reads it from there (a
    // baseline one takes RAX, and its restore stub clears the slot).
    buf.MovMemDisp32Reg(Reg.R14, exceptionValueDisp, Reg.RAX)
    buf.MovRegReg(Reg.RSP, Reg.RDX)
    buf.Emit(jmpReg Reg.R8)
    let uncaughtPos = buf.Position
    patchRel32 buf jeUncaughtPatch uncaughtPos
    buf.MovMemDisp32Reg(Reg.R14, exceptionValueDisp, Reg.RAX)
    buf.MovRegMemDisp32(Reg.RDI, Reg.R14, entryRBPDisp)
    buf.TestRegReg(Reg.RDI, Reg.RDI)
    buf.JeRel32(0)
    let jeFallbackPatch = buf.Position - 4
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    buf.MovRegMemDisp8(Reg.R15, Reg.RDI, -32y)
    buf.MovRegMemDisp8(Reg.R14, Reg.RDI, -24y)
    buf.MovRegMemDisp8(Reg.R13, Reg.RDI, -16y)
    buf.MovRegMemDisp8(Reg.R12, Reg.RDI, -8y)
    buf.MovRegReg(Reg.RSP, Reg.RDI)
    buf.Pop(Reg.RBP)
    buf.Ret()
    let fallbackPos = buf.Position
    patchRel32 buf jeFallbackPatch fallbackPos
    buf.MovImm64(Reg.RAX, (uint64 Js.Value.Tagged.jsUndefined))
    buf.Ret()

/// Load a name-table string for an internal global property lookup.
let private emitConstantNameString (buf: CodeBuffer) (name: string) =
    buf.MovImm64(Reg.RAX, (uint64 (getNameSymbol name)))
    buf.MovMemDisp32Reg(Reg.R14, currentNameSymbolDisp, Reg.RAX)
    buf.MovRegMemDisp32(Reg.R11, Reg.R14, nameTableBaseDisp)
    buf.ShlImm(Reg.RAX, 4)
    buf.AddRegReg(Reg.R11, Reg.RAX)
    buf.Mov32RegMemDisp32(Reg.RSI, Reg.R11, nameEntryStringBitsOffset)

type private BindingError = BindingReferenceError | BindingTypeError | BindingSyntaxError

let private emitThrowBindingError (buf: CodeBuffer) kind =
    let intrinsic, name =
        match kind with
        | BindingReferenceError -> Js.QuoteLang.JsHeap.IteratorIntrinsic.errorReferencePrototype, "ReferenceError"
        | BindingTypeError -> Js.QuoteLang.JsHeap.IteratorIntrinsic.errorTypePrototype, "TypeError"
        | BindingSyntaxError -> Js.QuoteLang.JsHeap.IteratorIntrinsic.errorSyntaxPrototype, "SyntaxError"
    let intrinsicsOffset =
        Js.IR.RuntimeContextLayout.RuntimeContextHeapSlotsBase
        + Js.QuoteLang.JsHeap.RuntimeContextSlot.iteratorIntrinsics * 8L
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.R14, (int32 (intrinsicsOffset - int64 contextSize)))
    buf.AddRegReg(Reg.RAX, Reg.R14)
    buf.Emit(mov32RegMemDisp32 Reg.RDI Reg.RAX
        (int32 (Js.QuoteLang.TypedPtr.Offsets.ArrayData + intrinsic * 4L)))
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitRootedRawBuiltinCall buf 0 1 "obj_create"
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    // ErrorRuntime's constructors set an own name; creating directly from the
    // captured prototype avoids consulting an author-replaced constructor.
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    emitConstantNameString buf name
    buf.MovRegReg(Reg.RDX, Reg.RSI)
    emitConstantNameString buf "name"
    buf.MovRegMemDisp8(Reg.RDI, Reg.R13, -8y)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitRootedRawBuiltinCall buf 0 3 "obj_define_own_data_by_name"
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    buf.SubImm32(Reg.R13, 8)
    buf.MovRegMemDisp8(Reg.RAX, Reg.R13, 0y)
    emitThrowValueInRaxForWord buf

/// CurrentNameSymbol identifies the binding. Preserve the raw IC slot in R9
/// across the collecting helper; the returned cell itself is a live heap value.
let private emitGlobalLexicalCellLookup (buf: CodeBuffer) =
    buf.Push(Reg.R9)
    buf.SubImm32(Reg.RSP, 8)
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.R14, currentNameSymbolDisp)
    buf.MovRegMemDisp32(Reg.R11, Reg.R14, nameTableBaseDisp)
    buf.ShlImm(Reg.RAX, 4)
    buf.AddRegReg(Reg.R11, Reg.RAX)
    buf.Mov32RegMemDisp32(Reg.RDI, Reg.R11, nameEntryStringBitsOffset)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitRootedRawBuiltinCall buf 0 1 "baseline_global_lex_cell"
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    buf.AddImm32(Reg.RSP, 8)
    buf.Pop(Reg.R9)

let private emitReferenceErrorIfMissingGlobal (buf: CodeBuffer) =
    buf.CmpImm32(Reg.RAX, (int Js.Value.Tagged.jsUndefined))
    buf.JneRel32(0)
    let jneValueFoundPatch = buf.Position - 4

    // Undefined is a valid value for an existing global binding. Throw only
    // when the binding name is absent from globalThis/prototypes.
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.R14, currentNameSymbolDisp)
    buf.MovRegMemDisp32(Reg.R11, Reg.R14, nameTableBaseDisp)
    buf.ShlImm(Reg.RAX, 4)
    buf.AddRegReg(Reg.R11, Reg.RAX)
    buf.Mov32RegMemDisp32(Reg.RDI, Reg.R11, nameEntryStringBitsOffset)
    buf.MovMemDisp32Reg(Reg.R14, runtimeScratchRoot3Disp, Reg.RDI)
    buf.Mov32RegMemDisp32(Reg.RSI, Reg.R14, globalThisDisp)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitRootedRawBuiltinCall buf 0 2 "js_in"
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    buf.CmpImm32(Reg.RAX, (int Js.Value.Tagged.jsFalse))
    buf.JneRel32(0)
    let jneBindingExistsPatch = buf.Position - 4

    let refSymbol = getNameSymbol "referenceErrorObj"
    buf.MovImm64(Reg.RAX, (uint64 refSymbol))
    buf.MovMemDisp32Reg(Reg.R14, currentNameSymbolDisp, Reg.RAX)
    buf.MovRegMemDisp32(Reg.R11, Reg.R14, nameTableBaseDisp)
    buf.ShlImm(Reg.RAX, 4)
    buf.AddRegReg(Reg.R11, Reg.RAX)
    buf.Mov32RegMemDisp32(Reg.RSI, Reg.R11, nameEntryStringBitsOffset)
    buf.Mov32RegMemDisp32(Reg.RDI, Reg.R14, globalThisDisp)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitRootedRawBuiltinCall buf 0 2 "obj_get_by_name"
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    buf.MovMemDisp32Reg(Reg.R14, runtimeScratchRoot4Disp, Reg.RAX)
    let missingNameSymbol = getNameSymbol "missingGlobalName"
    buf.MovImm64(Reg.RAX, (uint64 missingNameSymbol))
    buf.MovRegMemDisp32(Reg.R11, Reg.R14, nameTableBaseDisp)
    buf.ShlImm(Reg.RAX, 4)
    buf.AddRegReg(Reg.R11, Reg.RAX)
    buf.Mov32RegMemDisp32(Reg.RSI, Reg.R11, nameEntryStringBitsOffset)
    buf.Mov32RegMemDisp32(Reg.RDI, Reg.R14, runtimeScratchRoot4Disp)
    buf.Mov32RegMemDisp32(Reg.RDX, Reg.R14, runtimeScratchRoot3Disp)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitRootedRawBuiltinCall buf 0 3 "obj_set_prop"
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    // The frames of the throw, for the pre-built error's `stack`
    // (FuncTable.lastEngineErrorFrames): a native call on an aligned stack.
    buf.MovRegReg(Reg.RDI, Reg.RSP)
    buf.MovRegReg(Reg.RAX, Reg.RSP)
    buf.Emit(andImm32 Reg.RSP -16)
    buf.SubImm32(Reg.RSP, 8)
    buf.Push(Reg.RAX)
    buf.Emit(Js.Asm.Memory.ImportSlots.movRaxFromBoundSlot
                Js.Runtime.FuncTable.engineErrorFramesImportKey (Js.Runtime.FuncTable.engineErrorFramesCallbackPtr ()))
    buf.Emit(X64.callReg Reg.RAX)
    buf.Pop(Reg.RAX)
    buf.MovRegReg(Reg.RSP, Reg.RAX)
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.R14, runtimeScratchRoot4Disp)
    emitThrowValueInRaxForWord buf

    let bindingExistsPos = buf.Position
    patchRel32 buf jneBindingExistsPatch bindingExistsPos
    buf.XorRegReg(Reg.RAX, Reg.RAX)
    buf.MovMemDisp32Reg(Reg.R14, runtimeScratchRoot3Disp, Reg.RAX)
    buf.MovImm64(Reg.RAX, (uint64 Js.Value.Tagged.jsUndefined))

    let valueFoundPos = buf.Position
    patchRel32 buf jneValueFoundPatch valueFoundPos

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

    // Inputs: RAX = symbol_idx, R9 = ic_slot_addr.
    // Skip global lexical cell hash probing and `currentNameSymbolDisp` store
    // when no global lexical declaration has been installed since this IC slot was
    // last verified against the lexical environment.
    buf.MovImm64(Reg.R11, (uint64 globalLexicalEpochAddr))
    buf.MovRegMemDisp8(Reg.R10, Reg.R11, 0y)
    buf.MovRegMemDisp8(Reg.RCX, Reg.R9, (sbyte globalICVerifiedLexEpochOffset))
    buf.CmpRegReg(Reg.RCX, Reg.R10)
    buf.JeRel32(0)
    let jeLexVerifiedPatch = buf.Position - 4

    buf.MovMemDisp32Reg(Reg.R14, currentNameSymbolDisp, Reg.RAX)
    emitGlobalLexicalCellLookup buf
    buf.CmpImm32(Reg.RAX, (int Js.Value.Tagged.jsUndefined))
    buf.JeRel32(0)
    let noLexicalPatch = buf.Position - 4
    buf.AddRegReg(Reg.RAX, Reg.R14)
    buf.Mov32RegMemDisp32(Reg.RDX, Reg.RAX, (int32 Js.QuoteLang.TypedPtr.Offsets.ArrayData))
    buf.CmpImm32(Reg.RDX, (int32 (Js.Value.Tagged.mkSmi 2)))
    buf.Emit(X64.jgeRel32 0)
    let lexicalInitializedPatch = buf.Position - 4
    emitThrowBindingError buf BindingReferenceError
    patchRel32 buf lexicalInitializedPatch buf.Position
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.RAX, (int32 Js.QuoteLang.TypedPtr.Offsets.ArrayData + 4))
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()
    patchRel32 buf noLexicalPatch buf.Position
    buf.MovImm64(Reg.R11, (uint64 globalLexicalEpochAddr))
    buf.MovRegMemDisp8(Reg.R10, Reg.R11, 0y)
    buf.MovMemDisp8Reg(Reg.R9, (sbyte globalICVerifiedLexEpochOffset), Reg.R10) // gc-store: native
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.R14, currentNameSymbolDisp)
    patchRel32 buf jeLexVerifiedPatch buf.Position

    // Load globalThis offset into RDI (needed on both fast path and ic_slow_get).
    buf.Mov32RegMemDisp32(Reg.RDI, Reg.R14, globalThisDisp)
    buf.Mov32RegMemDisp32(Reg.RDX, Reg.R9, (int32 icSlotEntryCountOffset))
    buf.TestRegReg(Reg.RDX, Reg.RDX)
    buf.JeRel32(0)
    let jeEmptyGlobalICPatch = buf.Position - 4
    buf.MovRegReg(Reg.R8, Reg.RDI)
    buf.AddRegReg(Reg.R8, Reg.R14)
    // Shape ID at [R8+4] vs cached at [R9+8].  Entry0 may also be an
    // own dynamic-map entry; those are valid even after a global shape miss.
    buf.Mov32RegMemDisp32(Reg.RCX, Reg.R8, 4)
    buf.Mov32RegMemDisp32(Reg.RDX, Reg.R9, 8)
    buf.Emit(X64.cmpRegReg32 Reg.RCX Reg.RDX)
    buf.JeRel32(0)
    let jeEntry0Patch = buf.Position - 4
    buf.Mov32RegMemDisp32(Reg.RDX, Reg.R9, 20)
    buf.CmpImm32(Reg.RDX, ownDynMapICGuardId)
    buf.JeRel32(0)
    let jeDynMapShapeMissPatch = buf.Position - 4
    buf.JmpRel32(0)
    let jmpShapeMissSlowPatch = buf.Position - 4

    let entry0Pos = buf.Position
    patchRel32 buf jeEntry0Patch entry0Pos
    // ProtoValidity at [R9+20] must be 0 (own shape property) or the
    // dynamic-map sentinel.
    buf.Mov32RegMemDisp32(Reg.RDX, Reg.R9, 20)
    buf.TestRegReg(Reg.RDX, Reg.RDX)
    buf.JeRel32(0)
    let jeOwnShapePatch = buf.Position - 4
    buf.CmpImm32(Reg.RDX, ownDynMapICGuardId)
    buf.JeRel32(0)
    let jeDynMapPatch = buf.Position - 4
    buf.JmpRel32(0)
    let jmpNotOwnSlowPatch = buf.Position - 4

    // Fast hit: load value at props+(byteOffset-4), push to stack, return.
    let ownShapePos = buf.Position
    patchRel32 buf jeOwnShapePatch ownShapePos
    buf.Mov32RegMemDisp32(Reg.RDX, Reg.R9, 16)
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.R8, 8)
    buf.AddRegReg(Reg.RAX, Reg.R14)
    buf.SubImm32(Reg.RDX, 4)
    buf.Emit(movReg32MemSib Reg.RAX Reg.RAX Reg.RDX)
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()

    let dynMissPatches = ResizeArray<int>()
    let dynHashProbePatches = ResizeArray<int>()
    let accessorSlowPatches = ResizeArray<int>()
    let dynMapPos = buf.Position
    patchRel32 buf jeDynMapShapeMissPatch dynMapPos
    patchRel32 buf jeDynMapPatch dynMapPos
    buf.MovMemDisp32Reg(Reg.R14, currentNameSymbolDisp, Reg.RAX)
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.R8, objDynMapRefDisp)
    buf.TestRegReg(Reg.RAX, Reg.RAX)
    buf.JeRel32(0)
    dynMissPatches.Add(buf.Position - 4)
    buf.MovRegReg(Reg.R11, Reg.RAX)
    buf.Emit(andImm32 Reg.R11 7)
    buf.JneRel32(0)
    dynMissPatches.Add(buf.Position - 4)

    buf.AddRegReg(Reg.RAX, Reg.R14)                // RAX = dyn-map abs
    buf.Mov32RegMemDisp32(Reg.R11, Reg.RAX, 0)
    buf.Emit(andImm32 Reg.R11 0xFF)
    buf.CmpImm32(Reg.R11, dynMapTag)
    buf.JneRel32(0)
    dynMissPatches.Add(buf.Position - 4)

    buf.Mov32RegMemDisp32(Reg.RDX, Reg.RAX, dynMapBucketsDisp)
    buf.TestRegReg(Reg.RDX, Reg.RDX)
    buf.JeRel32(0)
    dynMissPatches.Add(buf.Position - 4)
    buf.MovRegReg(Reg.R11, Reg.RDX)
    buf.Emit(andImm32 Reg.R11 7)
    buf.JneRel32(0)
    dynMissPatches.Add(buf.Position - 4)
    buf.AddRegReg(Reg.RDX, Reg.R14)                // RDX = bucket array abs

    buf.Mov32RegMemDisp32(Reg.R11, Reg.RDX, 0)
    buf.MovRegReg(Reg.R10, Reg.R11)
    buf.Emit(andImm32 Reg.R10 0xFF)
    buf.CmpImm32(Reg.R10, 4)
    buf.JneRel32(0)
    dynMissPatches.Add(buf.Position - 4)
    // Do NOT bail on the large-array sentinel: dyn-map entries sit at arrayDataDisp
    // for both small and large buckets (QuoteLang uses tailArr<JsArrayHeader>).

    buf.Mov32RegMemDisp32(Reg.R10, Reg.R9, 12)          // cached key pointer
    buf.Mov32RegMemDisp32(Reg.RCX, Reg.R9, 16)          // cached bucket pair index
    buf.Mov32RegMemDisp32(Reg.R11, Reg.RAX, dynMapCapacitySmiDisp)
    buf.ShrImm(Reg.R11, 3)
    buf.ShlImm(Reg.R11, 1)
    buf.CmpRegReg(Reg.RCX, Reg.R11)
    buf.Emit(X64.jgeRel32 0)
    dynHashProbePatches.Add(buf.Position - 4)

    buf.Emit(movReg32MemSibDisp8 Reg.R11 Reg.RDX Reg.RCX 4 arrayDataDisp)
    buf.Emit(X64.cmpRegReg32 Reg.R11 Reg.R10)
    buf.JneRel32(0)
    dynHashProbePatches.Add(buf.Position - 4)
    emitDynMapReadAccessorGuard buf dynMissPatches accessorSlowPatches
    buf.AddImm32(Reg.RCX, 1)
    buf.Emit(movReg32MemSibDisp8 Reg.RAX Reg.RDX Reg.RCX 4 arrayDataDisp)
    buf.CmpImm32(Reg.RAX, 0x7)
    buf.JeRel32(0)
    dynMissPatches.Add(buf.Position - 4)
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()

    let hashProbePos = buf.Position
    for patch in dynHashProbePatches do
        patchRel32 buf patch hashProbePos
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.RAX, dynMapCapacitySmiDisp)
    buf.ShrImm(Reg.RAX, 3)
    buf.SubImm32(Reg.RAX, 1)                       // RAX = bucket mask
    buf.MovRegMemDisp8(Reg.RCX, Reg.R9, (sbyte Js.Runtime.Context.ICDataPropHashOffset))
    buf.Emit(andRegReg Reg.RCX Reg.RAX)                    // RCX = bucket index
    let probeLoopPos = buf.Position
    buf.MovRegReg(Reg.R11, Reg.RCX)
    buf.ShlImm(Reg.R11, 1)
    buf.Emit(movReg32MemSibDisp8 Reg.R11 Reg.RDX Reg.R11 4 arrayDataDisp)
    buf.TestRegReg(Reg.R11, Reg.R11)
    buf.JeRel32(0)
    dynMissPatches.Add(buf.Position - 4)
    buf.Emit(X64.cmpRegReg32 Reg.R11 Reg.R10)
    buf.JeRel32(0)
    let jeHashKeyFoundPatch = buf.Position - 4
    buf.AddImm32(Reg.RCX, 1)
    buf.Emit(andRegReg Reg.RCX Reg.RAX)
    buf.JmpRel32((probeLoopPos - (buf.Position + 5)))
    let hashKeyFoundPos = buf.Position
    patchRel32 buf jeHashKeyFoundPatch hashKeyFoundPos
    buf.ShlImm(Reg.RCX, 1)                        // bucket -> pair index
    emitDynMapReadAccessorGuard buf dynMissPatches accessorSlowPatches
    buf.MovRegReg(Reg.R11, Reg.RCX)
    buf.AddImm32(Reg.R11, 1)
    buf.Emit(movReg32MemSibDisp8 Reg.RAX Reg.RDX Reg.R11 4 arrayDataDisp)
    buf.CmpImm32(Reg.RAX, 0x7)
    buf.JeRel32(0)
    dynMissPatches.Add(buf.Position - 4)
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()

    // Slow path: resolve on globalThis in JIT code. Managed must not inspect
    // globalThis or return heap words from the side global store. Use the IC
    // slow path so own data globals populate the same shape/offset cache as
    // ordinary named reads; accessor globals still return the getter sentinel
    // and are invoked below.
    let slowSaveSymPos = buf.Position
    patchRel32 buf jeEmptyGlobalICPatch slowSaveSymPos
    patchRel32 buf jmpShapeMissSlowPatch slowSaveSymPos
    patchRel32 buf jmpNotOwnSlowPatch slowSaveSymPos
    buf.MovMemDisp32Reg(Reg.R14, currentNameSymbolDisp, Reg.RAX)

    let slowPos = buf.Position
    for patch in dynMissPatches do
        patchRel32 buf patch slowPos
    for patch in accessorSlowPatches do
        patchRel32 buf patch slowPos
    // Reset EntryCount and State so ic_slow_get always refreshes entry0 instead
    // of spilling into entry3 (+56), which holds the verified lexical epoch.
    buf.XorRegReg(Reg.R11, Reg.R11)
    buf.MovMemDisp8Reg(Reg.R9, (sbyte icSlotEntryCountOffset), Reg.R11) // gc-store: native
    // Call ic_slow_get(obj=rdi, propHash=rsi, icSlotAddr=rdx). RDI is still
    // the globalThis offset loaded above; CurrentNameSymbol was set before
    // falling through here.
    buf.MovRegMemDisp8(Reg.RSI, Reg.R9, (sbyte Js.Runtime.Context.ICDataPropHashOffset))
    buf.MovRegReg(Reg.RDX, Reg.R9)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitPushValueStackRootFrame buf 0
    buf.SubImm32(Reg.RSP, 8)
    buf.Push(Reg.R13)
    buf.Push(Reg.RDX)
    buf.Push(Reg.RSI)
    buf.Push(Reg.RDI)
    emitRawCallNativeAddr buf icSlowGetAddr
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.AddImm32(Reg.RSP, 24)
    buf.Pop(Reg.R13)
    buf.AddImm32(Reg.RSP, 8)
    emitPopRootDescriptor buf
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    emitInvokeAccessorGetterIfNeeded buf 0
    if throwIfMissing then
        emitReferenceErrorIfMissingGlobal buf
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()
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

    // Inputs: RAX = symbol_idx, R9 = ic_slot_addr.
    buf.MovImm64(Reg.R11, (uint64 globalLexicalEpochAddr))
    buf.MovRegMemDisp8(Reg.R10, Reg.R11, 0y)
    buf.MovRegMemDisp8(Reg.RCX, Reg.R9, (sbyte globalICVerifiedLexEpochOffset))
    buf.CmpRegReg(Reg.RCX, Reg.R10)
    buf.JeRel32(0)
    let jeLexVerifiedPatch = buf.Position - 4

    buf.MovMemDisp32Reg(Reg.R14, currentNameSymbolDisp, Reg.RAX)
    emitGlobalLexicalCellLookup buf
    buf.CmpImm32(Reg.RAX, (int Js.Value.Tagged.jsUndefined))
    buf.JeRel32(0)
    let noLexicalPatch = buf.Position - 4
    buf.MovRegReg(Reg.RDI, Reg.RAX)
    buf.MovRegMemDisp8(Reg.RSI, Reg.R13, -8y)
    buf.XorRegReg(Reg.RDX, Reg.RDX)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitRootedRawBuiltinCall buf 0 3 "baseline_global_lex_store"
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    buf.CmpImm32(Reg.RAX, 0)
    buf.JneRel32(0)
    let notTdzPatch = buf.Position - 4
    emitThrowBindingError buf BindingReferenceError
    patchRel32 buf notTdzPatch buf.Position
    buf.CmpImm32(Reg.RAX, 1)
    buf.JneRel32(0)
    let notConstPatch = buf.Position - 4
    emitThrowBindingError buf BindingTypeError
    patchRel32 buf notConstPatch buf.Position
    buf.Ret()
    patchRel32 buf noLexicalPatch buf.Position
    buf.MovImm64(Reg.R11, (uint64 globalLexicalEpochAddr))
    buf.MovRegMemDisp8(Reg.R10, Reg.R11, 0y)
    buf.MovMemDisp8Reg(Reg.R9, (sbyte globalICVerifiedLexEpochOffset), Reg.R10) // gc-store: native
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.R14, currentNameSymbolDisp)
    patchRel32 buf jeLexVerifiedPatch buf.Position

    // Pop the assigned value off the JS stack into RDX.
    buf.SubImm32(Reg.R13, 8)
    buf.MovRegMemDisp8(Reg.RDX, Reg.R13, 0y)

    // Load globalThis offset into RDI, absolute into R8.
    buf.Mov32RegMemDisp32(Reg.RDI, Reg.R14, globalThisDisp)
    buf.MovRegReg(Reg.R8, Reg.RDI)
    buf.AddRegReg(Reg.R8, Reg.R14)
    // Shape check.
    buf.Mov32RegMemDisp32(Reg.RCX, Reg.R8, 4)
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R9, 8)
    buf.Emit(X64.cmpRegReg32 Reg.RCX Reg.R11)
    buf.JneRel32(0)
    let jneShapeMissPatch = buf.Position - 4
    // ProtoValidity == 0 (own property).
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R9, 20)
    buf.TestRegReg(Reg.R11, Reg.R11)
    buf.JneRel32(0)
    let jneNotOwnPatch = buf.Position - 4
    emitInvalidateShapeValidityCell buf
    // Hit: store value at props+(byteOffset-4).
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R9, 16)
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.R8, 8)
    buf.AddRegReg(Reg.RAX, Reg.R14)
    buf.SubImm32(Reg.R11, 4)
    buf.Emit(movMemSibDisp8Reg32 Reg.RAX Reg.R11 1 0y Reg.RDX)
    buf.AddRegReg(Reg.RAX, Reg.R11)
    buf.Emit(Js.IR.LowCodeGen.storeBarrierBytes Reg.RAX Reg.RDX Reg.R11)
    // Push value as the assignment result.
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RDX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()

    // Slow path: the generic global named write, using the same
    // value-on-stack convention.
    let slowPos = buf.Position
    patchRel32 buf jneShapeMissPatch slowPos
    patchRel32 buf jneNotOwnPatch slowPos
    // Put value back on stack so baseline_named_set sees it.
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RDX)
    buf.AddImm32(Reg.R13, 8)
    // Name-table lookup using symbol_idx (RAX).
    buf.MovMemDisp32Reg(Reg.R14, currentNameSymbolDisp, Reg.RAX)
    buf.MovRegMemDisp32(Reg.R11, Reg.R14, nameTableBaseDisp)
    buf.ShlImm(Reg.RAX, 4)
    buf.AddRegReg(Reg.R11, Reg.RAX)
    buf.Mov32RegMemDisp32(Reg.RSI, Reg.R11, nameEntryStringBitsOffset)
    buf.SubImm32(Reg.R13, 8)
    buf.Mov32RegMemDisp32(Reg.RDI, Reg.R14, globalThisDisp)
    buf.MovRegMemDisp8(Reg.RDX, Reg.R13, 0y)
    buf.MovImm64(Reg.RAX, (uint64 Js.Runtime.Builtins.computedKeyWriteFlagAddr))
    buf.XorRegReg(Reg.RCX, Reg.RCX)
    buf.MovMemDisp8Reg(Reg.RAX, 0y, Reg.RCX)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitRootedRawBuiltinCall buf 8 3 "baseline_named_set"
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    buf.MovRegMemDisp8(Reg.RAX, Reg.R13, 0y)
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()
    writePerfMappedBuffer jit "b4_compileGlobalNamedWriteICWord" buf

/// Delete an unqualified global binding: a declarative binding is never
/// deletable; otherwise delete the global object's own property.
let private compileGlobalBindingDeleteWord (jit: JitCompiler) =
    // Input: RAX = symbol_idx.
    let buf = CodeBuffer()
    buf.MovMemDisp32Reg(Reg.R14, currentNameSymbolDisp, Reg.RAX)
    emitGlobalLexicalCellLookup buf
    buf.CmpImm32(Reg.RAX, (int Js.Value.Tagged.jsUndefined))
    buf.JeRel32(0)
    let noLexical = buf.Position - 4
    buf.MovImm64(Reg.RAX, (uint64 Js.Value.Tagged.jsFalse))
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()
    patchRel32 buf noLexical buf.Position
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.R14, currentNameSymbolDisp)
    buf.MovRegMemDisp32(Reg.R11, Reg.R14, nameTableBaseDisp)
    buf.ShlImm(Reg.RAX, 4)
    buf.AddRegReg(Reg.R11, Reg.RAX)
    buf.Mov32RegMemDisp32(Reg.RSI, Reg.R11, nameEntryStringBitsOffset)
    buf.Mov32RegMemDisp32(Reg.RDI, Reg.R14, globalThisDisp)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitRootedRawBuiltinCall buf 0 2 "reflect_delete_property"
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()
    writePerfMappedBuffer jit "b4_global_binding_delete" buf

let private compileGlobalVarDeclareWord (jit: JitCompiler) =
    // Input: RAX = symbol_idx.
    let buf = CodeBuffer()
    buf.MovMemDisp32Reg(Reg.R14, currentNameSymbolDisp, Reg.RAX)
    buf.MovRegMemDisp32(Reg.R11, Reg.R14, nameTableBaseDisp)
    buf.ShlImm(Reg.RAX, 4)
    buf.AddRegReg(Reg.R11, Reg.RAX)
    buf.Mov32RegMemDisp32(Reg.RDI, Reg.R11, nameEntryStringBitsOffset)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    // CreateGlobalVarBinding: absent -> undefined, not configurable (the runtime decides).
    emitRootedRawBuiltinCall buf 0 1 "baseline_global_var_create"
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    buf.Ret()
    writePerfMappedBuffer jit "b4_compileGlobalVarDeclareWord" buf

/// mode 0/1 validate var/lexical, 2/3/4 install var/let/const, 5
/// rejects a conflict found between declarations in the same script.
let private compileGlobalDeclarationWord (jit: JitCompiler) mode =
    // Input: RAX = symbol_idx.
    let buf = CodeBuffer()
    if mode = 5 then
        emitThrowBindingError buf BindingSyntaxError
    else
        buf.MovRegMemDisp32(Reg.R11, Reg.R14, nameTableBaseDisp)
        buf.ShlImm(Reg.RAX, 4)
        buf.AddRegReg(Reg.R11, Reg.RAX)
        buf.Mov32RegMemDisp32(Reg.RDI, Reg.R11, nameEntryStringBitsOffset)
        buf.MovImm64(Reg.RSI, (uint64 (if mode < 2 then mode else mode - 2)))
        buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
        emitRootedRawBuiltinCall buf 0 2
            (if mode < 2 then "baseline_global_decl_check" else "baseline_global_decl_install")
        buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
        if mode >= 3 then
            buf.MovImm64(Reg.R11, (uint64 globalLexicalEpochAddr))
            buf.MovRegMemDisp8(Reg.RAX, Reg.R11, 0y)
            buf.Emit(X64.addImmBest Reg.RAX 1)
            buf.MovMemDisp8Reg(Reg.R11, 0y, Reg.RAX) // gc-store: native
        if mode < 2 then
            buf.TestRegReg(Reg.RAX, Reg.RAX)
            buf.JeRel32(0)
            let validPatch = buf.Position - 4
            emitThrowBindingError buf BindingSyntaxError
            patchRel32 buf validPatch buf.Position
        buf.Ret()
    writePerfMappedBuffer jit (sprintf "b4_global_declaration_%d" mode) buf

/// Initialize the pre-created global lexical cell from the top value.
let private compileGlobalLexicalInitWord (jit: JitCompiler) =
    // Input: RAX = symbol_idx.
    let buf = CodeBuffer()
    buf.MovMemDisp32Reg(Reg.R14, currentNameSymbolDisp, Reg.RAX)
    emitGlobalLexicalCellLookup buf
    buf.CmpImm32(Reg.RAX, (int Js.Value.Tagged.jsUndefined))
    buf.JneRel32(0)
    let cellFound = buf.Position - 4
    emitThrowBindingError buf BindingReferenceError
    patchRel32 buf cellFound buf.Position
    buf.MovRegReg(Reg.RDI, Reg.RAX)
    buf.MovRegMemDisp8(Reg.RSI, Reg.R13, -8y)
    buf.MovImm64(Reg.RDX, 1UL)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitRootedRawBuiltinCall buf 0 3 "baseline_global_lex_store"
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    buf.CmpImm32(Reg.RAX, 2)
    buf.JeRel32(0)
    let stored = buf.Position - 4
    emitThrowBindingError buf BindingTypeError
    patchRel32 buf stored buf.Position
    buf.Ret()
    writePerfMappedBuffer jit "b4_global_lexical_init" buf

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
let private compileNamedWriteICWord (jit: JitCompiler) (strict: bool) =
    let setBuiltin = if strict then "baseline_named_set_strict" else "baseline_named_set"
    let buf = CodeBuffer()
    let ownDynMapICGuardId = int32 Js.Runtime.Context.ICGuardSentinel.OwnDynMapEntry
    let writeTransitionICFlag = int32 Js.Runtime.Context.ICGuardSentinel.WriteTransitionFlag
    let writeTransitionCellMask = int32 Js.Runtime.Context.ICGuardSentinel.WriteTransitionCellMask
    let propsArrayTag = int32 Js.QuoteLang.TypedPtr.Offsets.PropsArrayTag
    let entryShapeOffset entry = int32 icSlotShapeIdOffset + entry * icSlotEntrySize
    let entryByteOffset entry = int32 icSlotByteOffsetOffset + entry * icSlotEntrySize
    let entryProtoOffset entry = int32 icSlotProtoValidityOffset + entry * icSlotEntrySize
    let emitClearComputedWriteState () =
        buf.XorRegReg(Reg.RCX, Reg.RCX)
        buf.MovImm64(Reg.RAX, (uint64 Js.Runtime.Builtins.computedKeyWriteFlagAddr))
        buf.MovMemDisp8Reg(Reg.RAX, 0y, Reg.RCX)

    // --- Inputs: RAX = symbol_idx, R9 = ic_slot_addr ---
    // Keep RAX intact along all guard/bailout paths until after all fast-path
    // checks pass or slowPos runs.

    // --- Pop obj and value from the value stack. ---
    buf.SubImm32(Reg.R13, 16)
    buf.MovRegMemDisp8(Reg.RDI, Reg.R13, 0y)           // obj
    buf.MovRegMemDisp8(Reg.RDX, Reg.R13, 8y)           // value

    // --- Tag check: only heap objects ---
    buf.MovRegReg(Reg.RCX, Reg.RDI)
    buf.Emit(andImm32 Reg.RCX 7)
    buf.TestRegReg(Reg.RCX, Reg.RCX)
    buf.JneRel32(0)
    let jneNonHeapPatch = buf.Position - 4

    // --- Convert to abs, then ensure this is an ordinary object.  Other heap
    // layouts do not have a shape id at +4 and must use the generic setter.
    buf.MovRegReg(Reg.R8, Reg.RDI)
    buf.AddRegReg(Reg.R8, Reg.R14)                // R8 = abs(obj)
    buf.Mov32RegMemDisp32(Reg.RCX, Reg.R8, 0)
    buf.MovRegReg(Reg.R11, Reg.RCX)
    buf.Emit(andImm32 Reg.R11 0xFF)
    buf.CmpImm32(Reg.R11, 2)
    buf.JneRel32(0)
    let jneNonOrdinaryHeapPatch = buf.Position - 4
    buf.Mov32RegMemDisp32(Reg.RCX, Reg.R8, 4)          // RCX = obj shape ID
    buf.CmpImm32(Reg.RCX, (int Js.Object.Shape.registry.ProxyShape.Id))
    buf.JeRel32(0)
    let jeProxyPatch = buf.Position - 4

    // --- EntryCount check (ESI = EntryCount) ---
    let missOrdinaryPatches = ResizeArray<int>()
    buf.Mov32RegMemDisp32(Reg.RSI, Reg.R9, (int32 icSlotEntryCountOffset))
    buf.TestRegReg(Reg.RSI, Reg.RSI)
    buf.JeRel32(0)
    missOrdinaryPatches.Add(buf.Position - 4)

    let jmpOwnShapeStorePatches = ResizeArray<int>()

    // --- Entry 0: own shape, own dyn-map, or WriteTransition ---
    buf.Mov32RegMemDisp32(Reg.R10, Reg.R9, (entryShapeOffset 0))
    buf.Emit(X64.cmpRegReg32 Reg.RCX Reg.R10)
    buf.JneRel32(0)
    let jneEntry0ShapePatch = buf.Position - 4
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R9, (entryProtoOffset 0))
    buf.TestRegReg(Reg.R11, Reg.R11)
    buf.JeRel32(0)
    let jeEntry0OwnShapePatch = buf.Position - 4
    buf.CmpImm32(Reg.R11, ownDynMapICGuardId)
    buf.JeRel32(0)
    let jeOwnDynMapPatch = buf.Position - 4
    buf.MovRegReg(Reg.R10, Reg.R11)
    buf.Emit(andImm32 Reg.R10 writeTransitionICFlag)
    buf.TestRegReg(Reg.R10, Reg.R10)
    buf.JneRel32(0)
    let jeWriteTransitionPatch = buf.Position - 4

    // --- Entry 0 low shape missed: check if Entry 0 is a WriteTransition matching newShapeId (upper 32 bits) ---
    let jneEntry0ShapePos = buf.Position
    patchRel32 buf jneEntry0ShapePatch jneEntry0ShapePos
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R9, (entryProtoOffset 0))
    buf.Emit(andImm32 Reg.R11 writeTransitionICFlag)
    buf.TestRegReg(Reg.R11, Reg.R11)
    buf.JeRel32(0)
    let jeNotWriteTransEntry0Patch = buf.Position - 4
    buf.Mov32RegMemDisp32(Reg.R10, Reg.R9, (entryShapeOffset 0 + 4))
    buf.Emit(X64.cmpRegReg32 Reg.RCX Reg.R10)
    buf.JneRel32(0)
    missOrdinaryPatches.Add(buf.Position - 4)
    buf.Mov32RegMemDisp32(Reg.RSI, Reg.R9, (entryByteOffset 0))
    buf.ShlImm(Reg.RSI, 2)
    buf.AddImm32(Reg.RSI, 8)
    buf.JmpRel32(0)
    jmpOwnShapeStorePatches.Add(buf.Position - 4)

    // --- Entry 1..3: polymorphic own-shape hits ---
    let entry1SearchPos = buf.Position
    patchRel32 buf jeNotWriteTransEntry0Patch entry1SearchPos
    let entryHitPatches = ResizeArray<int * int>()
    for entry in 1 .. 3 do
        buf.CmpImm32(Reg.RSI, entry)
        buf.Emit(X64.jleRel32 0)
        missOrdinaryPatches.Add(buf.Position - 4)
        buf.Mov32RegMemDisp32(Reg.R10, Reg.R9, (entryShapeOffset entry))
        buf.Emit(X64.cmpRegReg32 Reg.RCX Reg.R10)
        buf.JneRel32(0)
        let jneShape = buf.Position - 4
        buf.Mov32RegMemDisp32(Reg.R11, Reg.R9, (entryProtoOffset entry))
        buf.TestRegReg(Reg.R11, Reg.R11)
        buf.JeRel32(0)
        entryHitPatches.Add(entry, buf.Position - 4)
        patchRel32 buf jneShape buf.Position

    buf.JmpRel32(0)
    missOrdinaryPatches.Add(buf.Position - 4)

    // --- Hit (Entry 0..3 own-shape): store value to props + (byteOffset - 4). ---
    // Note: save byteOffset in RSI before emitInvalidateShapeValidityCell (clobbers R10, R11).
    let entry0OwnPos = buf.Position
    patchRel32 buf jeEntry0OwnShapePatch entry0OwnPos
    buf.Mov32RegMemDisp32(Reg.RSI, Reg.R9, (entryByteOffset 0))
    buf.JmpRel32(0)
    jmpOwnShapeStorePatches.Add(buf.Position - 4)
    for idx = 0 to entryHitPatches.Count - 1 do
        let entry, patch = entryHitPatches.[idx]
        patchRel32 buf patch buf.Position
        buf.Mov32RegMemDisp32(Reg.RSI, Reg.R9, (entryByteOffset entry))
        if idx < entryHitPatches.Count - 1 then
            buf.JmpRel32(0)
            jmpOwnShapeStorePatches.Add(buf.Position - 4)
    let ownShapeHitPos = buf.Position
    for p in jmpOwnShapeStorePatches do
        patchRel32 buf p ownShapeHitPos
    emitInvalidateShapeValidityCell buf
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.R8, 8)          // Props ref
    buf.AddRegReg(Reg.RAX, Reg.R14)               // props abs
    buf.MovRegReg(Reg.R11, Reg.RSI)               // old object byteOffset = 8 + slot*4
    buf.SubImm32(Reg.R11, 4)                      // props slot offset = 4 + slot*4
    let ownShapeStoreTailPos = buf.Position
    buf.Emit(movMemSibDisp8Reg32 Reg.RAX Reg.R11 1 0y Reg.RDX)
    buf.AddRegReg(Reg.RAX, Reg.R11)
    buf.Emit(Js.IR.LowCodeGen.storeBarrierBytes Reg.RAX Reg.RDX Reg.R11)
    // Push value as the assignment result.
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RDX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()

    // --- Adding-property WriteTransition fast path (Entry 0) ---
    // R8=objAbs, RCX=oldShapeId, RDX=value, R9=icSlotAddr, R11=ProtoValidity.
    // Keep RAX (symbol_idx) and RCX (oldShapeId) preserved across bailouts!
    let writeTransitionPos = buf.Position
    patchRel32 buf jeWriteTransitionPatch writeTransitionPos
    buf.Mov32RegMemDisp32(Reg.R10, Reg.R8, (int Js.QuoteLang.TypedPtr.Offsets.ObjDynMapRef))
    buf.TestRegReg(Reg.R10, Reg.R10)
    buf.JneRel32(0)
    missOrdinaryPatches.Add(buf.Position - 4)
    buf.Mov32RegMemDisp32(Reg.RDI, Reg.R8, 8)          // Props ref
    buf.TestRegReg(Reg.RDI, Reg.RDI)
    buf.JeRel32(0)
    missOrdinaryPatches.Add(buf.Position - 4)
    buf.MovRegReg(Reg.R10, Reg.RDI)
    buf.Emit(andImm32 Reg.R10 7)
    buf.TestRegReg(Reg.R10, Reg.R10)
    buf.JneRel32(0)
    missOrdinaryPatches.Add(buf.Position - 4)
    buf.AddRegReg(Reg.RDI, Reg.R14)               // RDI = propsAbs
    buf.Mov32RegMemDisp32(Reg.RSI, Reg.RDI, 0)         // ESI = propsHeader
    buf.MovRegReg(Reg.R10, Reg.RSI)
    buf.Emit(andImm32 Reg.R10 0xFF)
    buf.CmpImm32(Reg.R10, propsArrayTag)
    buf.JneRel32(0)
    missOrdinaryPatches.Add(buf.Position - 4)
    buf.Mov32RegMemDisp32(Reg.R10, Reg.RDI, 4)         // props[0] = __proto__
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R9, 24)
    buf.Emit(X64.cmpRegReg32 Reg.R10 Reg.R11)
    buf.JneRel32(0)
    missOrdinaryPatches.Add(buf.Position - 4)
    // Reload ProtoValidity (R11) & validate validity cell
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R9, (entryProtoOffset 0))
    buf.Emit(andImm32 Reg.R11 writeTransitionCellMask)
    buf.MovRegMemDisp32(Reg.R10, Reg.R14, validityCellBaseDisp)
    buf.Emit(movReg32MemSib Reg.R10 Reg.R10 Reg.R11)
    buf.TestRegReg(Reg.R10, Reg.R10)
    buf.JeRel32(0)
    missOrdinaryPatches.Add(buf.Position - 4)
    // Capacity check: propsCap = (ESI >>> 16) & 0xFFFF
    buf.ShrImm(Reg.RSI, 16)
    buf.Emit(andImm32 Reg.RSI 0xFFFF)
    buf.CmpImm32(Reg.RSI, 0xFFFF)
    buf.JeRel32(0)
    missOrdinaryPatches.Add(buf.Position - 4)
    buf.Mov32RegMemDisp32(Reg.R10, Reg.R9, (entryByteOffset 0)) // slotIdx
    buf.Emit(X64.cmpRegReg32 Reg.R10 Reg.RSI)
    buf.Emit(X64.jgeRel32 0)
    missOrdinaryPatches.Add(buf.Position - 4)
    // Commit WriteTransition (no bailouts below)
    emitInvalidateShapeValidityCell buf
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.R9, 12)         // upper 32 bits of Entry0.ShapeId = newShapeId
    buf.MovMemDisp32Reg32(Reg.R8, 4, Reg.RAX)          // gc-store: shapeId (non-ref)
    buf.MovRegReg(Reg.RAX, Reg.RDI)                    // RAX = propsAbs
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R9, (entryByteOffset 0)) // slotIdx
    buf.ShlImm(Reg.R11, 2)
    buf.AddImm32(Reg.R11, 4)                           // props slot offset = 4 + slotIdx * 4
    buf.JmpRel32((ownShapeStoreTailPos - (buf.Position + 5)))

    // --- Own dynamic-map hit: validate the cached bucket and descriptor flags,
    // then store through a barrier-aware helper. On miss, resume the semantic
    // setter with the rooted receiver/value reloaded from the value stack.
    let ownDynMapHitPos = buf.Position
    patchRel32 buf jeOwnDynMapPatch ownDynMapHitPos
    buf.Mov32RegMemDisp32(Reg.RCX, Reg.R8, (int Js.QuoteLang.TypedPtr.Offsets.ObjDynMapRef))
    buf.TestRegReg(Reg.RCX, Reg.RCX)
    buf.JeRel32(0)
    let jeDynMapZeroSkipPatch = buf.Position - 4
    buf.SubImm32(Reg.RSP, 16)
    buf.Emit(movMemReg Reg.RSP Reg.R9)
    buf.MovMemDisp8Reg(Reg.RSP, 8y, Reg.RAX)
    buf.MovRegReg(Reg.RSI, Reg.R9)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitRootedRawBuiltinCall buf 16 3 "ic_try_set_own_dynmap"
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    buf.TestRegReg(Reg.RAX, Reg.RAX)
    buf.JeRel32(0)
    let jeDynMapMissPatch = buf.Position - 4
    buf.AddImm32(Reg.RSP, 16)
    buf.MovRegMemDisp8(Reg.RAX, Reg.R13, 8y)
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()

    let dynMapMissPos = buf.Position
    patchRel32 buf jeDynMapMissPatch dynMapMissPos
    buf.Emit(movRegMem Reg.R9 Reg.RSP)
    buf.MovRegMemDisp8(Reg.RAX, Reg.RSP, 8y)
    buf.AddImm32(Reg.RSP, 16)
    buf.XorRegReg(Reg.R10, Reg.R10)
    buf.JmpRel32(0)
    let jmpDynMapMissSlowPatch = buf.Position - 4

    // --- Slow path: call baseline_named_set just like the non-IC word. ---
    let slowNonOrdinaryPos = buf.Position
    patchRel32 buf jneNonHeapPatch slowNonOrdinaryPos
    patchRel32 buf jneNonOrdinaryHeapPatch slowNonOrdinaryPos
    patchRel32 buf jeProxyPatch slowNonOrdinaryPos
    patchRel32 buf jeDynMapZeroSkipPatch slowNonOrdinaryPos
    buf.XorRegReg(Reg.R10, Reg.R10)
    buf.JmpRel32(0)
    let jmpSlowCallSetupFromNonOrd = buf.Position - 4

    let slowOrdinaryPos = buf.Position
    for p in missOrdinaryPatches do patchRel32 buf p slowOrdinaryPos
    buf.MovRegReg(Reg.R10, Reg.RCX)                    // oldShapeId

    let slowCallSetupPos = buf.Position
    patchRel32 buf jmpSlowCallSetupFromNonOrd slowCallSetupPos
    patchRel32 buf jmpDynMapMissSlowPatch slowCallSetupPos

    // Reload receiver & value cleanly (WriteTransition checks may clobber RDI/RSI)
    buf.MovRegMemDisp8(Reg.RDI, Reg.R13, 0y)
    buf.MovRegMemDisp8(Reg.RDX, Reg.R13, 8y)

    // Load name_str from name table for the builtin call.
    buf.MovMemDisp32Reg(Reg.R14, currentNameSymbolDisp, Reg.RAX)
    buf.MovRegMemDisp32(Reg.R11, Reg.R14, nameTableBaseDisp)
    buf.ShlImm(Reg.RAX, 4)
    buf.AddRegReg(Reg.R11, Reg.RAX)
    buf.Mov32RegMemDisp32(Reg.RSI, Reg.R11, nameEntryStringBitsOffset)

    // Keep the IC arena address and oldShapeId across raw runtime calls.
    buf.SubImm32(Reg.RSP, 16)
    buf.Emit(movMemReg Reg.RSP Reg.R9)
    buf.MovMemDisp8Reg(Reg.RSP, 8y, Reg.R10)
    buf.XorRegReg(Reg.RCX, Reg.RCX)
    buf.MovImm64(Reg.RAX, (uint64 Js.Runtime.Builtins.computedKeyWriteFlagAddr))
    buf.MovMemDisp8Reg(Reg.RAX, 0y, Reg.RCX)

    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitRootedRawBuiltinCall buf 16 3 setBuiltin
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    emitClearComputedWriteState()

    // Populate write IC when state < 3 (uninit / mono / poly; 3 = locked/mega).
    buf.Emit(movRegMem Reg.R9 Reg.RSP)
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R9, (int32 icSlotStateOffset))
    buf.CmpImm32(Reg.R11, 3)
    buf.Emit(X64.jgeRel32 0)
    let jgeSkipPopulatePatch = buf.Position - 4
    buf.MovRegMemDisp8(Reg.RDI, Reg.R13, 0y)
    buf.MovRegReg(Reg.RSI, Reg.R9)
    buf.MovRegMemDisp8(Reg.RDX, Reg.RSP, 8y)
    emitRootedRawBuiltinCall buf 16 3 "ic_populate_own_data"
    let skipPopulatePos = buf.Position
    patchRel32 buf jgeSkipPopulatePatch skipPopulatePos
    buf.AddImm32(Reg.RSP, 16)

    buf.MovRegMemDisp8(Reg.RAX, Reg.R13, 8y)
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()

    writePerfMappedBuffer jit "b4_compileNamedWriteICWord" buf

let private compilePropertyDeleteKeyWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.SubImm32(Reg.R13, 16)
    buf.MovRegMemDisp8(Reg.RDI, Reg.R13, 0y)
    buf.MovRegMemDisp8(Reg.RSI, Reg.R13, 8y)
    // `delete` on undefined / null is a TypeError (as in compilePropertyWriteWordCore).
    buf.CmpImm32(Reg.RDI, (int32 Js.Value.Tagged.jsUndefined))
    buf.JeRel32(0)
    let jeUndefinedReceiverPatch = buf.Position - 4
    buf.CmpImm32(Reg.RDI, (int32 Js.Value.Tagged.jsNull))
    buf.JeRel32(0)
    let jeNullReceiverPatch = buf.Position - 4
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    // The shared deletion builtin checks configurability and also updates
    // global var bookkeeping after a successful own-property deletion.
    emitRootedRawBuiltinCall buf 16 2 "reflect_delete_property"
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()

    let throwPos = buf.Position
    patchRel32 buf jeUndefinedReceiverPatch throwPos
    patchRel32 buf jeNullReceiverPatch throwPos
    buf.XorRegReg(Reg.RCX, Reg.RCX)
    buf.MovImm64(Reg.RDX, Js.IR.LowCodeGen.typeErrorDiagPropHashAddr)
    buf.Emit(movMemReg Reg.RDX Reg.RCX)
    buf.MovImm64(Reg.RDX, Js.IR.LowCodeGen.typeErrorDiagCallSiteAddr)
    buf.Emit(movMemReg Reg.RDX Reg.RCX)
    buf.MovImm64(Reg.RDX, Js.IR.LowCodeGen.typeErrorDiagReasonAddr)
    buf.MovImm64(Reg.RCX, 6UL)
    buf.Emit(movMemReg Reg.RDX Reg.RCX)
    buf.MovImm64(Reg.RDX, Js.IR.LowCodeGen.typeErrorDiagAuxAddr)
    buf.Emit(movMemReg Reg.RDX Reg.RDI)
    buf.Push(Reg.RDI)
    buf.MovImm64(Reg.RAX, (uint64 (Js.IR.LowCodeGen.getTypeErrorThrow())))
    buf.Emit(X64.callReg Reg.RAX)
    buf.AddImm32(Reg.RSP, 8)
    buf.MovImm64(Reg.RAX, (uint64 Js.Value.Tagged.jsUndefined))
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()
    writePerfMappedBuffer jit "b4_compilePropertyDeleteKeyWord" buf

let private getPropertyDeleteKeyWord jit =
    if wordPropertyDeleteKeyAddr = 0L then
        wordPropertyDeleteKeyAddr <- compilePropertyDeleteKeyWord jit
    wordPropertyDeleteKeyAddr

// R8 points at a checked runtime string. Decimal element keys must go through
// value-key dispatch, not the own-property cache: a typed array can detach.
// The runtime helper decides whether the entire key is a valid element index.
let private routePotentialElementString (buf: CodeBuffer) (generic: ResizeArray<int>) =
    buf.Mov32RegMemDisp32(Reg.RCX, Reg.R8, 0)
    buf.ShrImm(Reg.RCX, 8)
    buf.TestRegReg(Reg.RCX, Reg.RCX)
    buf.JeRel32(0)
    let empty = buf.Position - 4
    buf.Mov32RegMemDisp32(Reg.RCX, Reg.R8, 4)
    buf.Emit(andImm32 Reg.RCX 0xffff)
    buf.SubImm32(Reg.RCX, (int '0'))
    buf.CmpImm32(Reg.RCX, 0)
    buf.Emit(X64.jlRel32 0)
    let below = buf.Position - 4
    buf.CmpImm32(Reg.RCX, 10)
    buf.Emit(X64.jlRel32 0)
    generic.Add(buf.Position - 4)
    patchRel32 buf empty buf.Position
    patchRel32 buf below buf.Position

/// Resolve a TypedArray receiver's backing width-1 BytesBlock via the shared
/// runtime HiddenSlotIC (entries typedArrayIcBase + 0..4).
/// Assumes R8 = abs(obj) with heap tag 2 (JsObject) verified. Preserves RSI
/// (Smi key) and RDX (write value); never clobbers R12/R13/R14/RBP/RSP.
/// On success: R10 = abs(BytesBlock), R9 = byteOffset >= 0, R8 = byteLength,
/// RCX = element info ((kind << 4) | width); RAX/R11/RDI free scratch.
/// On any IC miss, non-TypedArray object, forwarding header, or detached/legacy
/// backing, appends jump patches to `slowPatches`.
let private emitResolveTypedArrayBytesBlock (buf: CodeBuffer) (slowPatches: System.Collections.Generic.List<int>) =
    let bailEq () =
        buf.JeRel32(0)
        slowPatches.Add(buf.Position - 4)
    let bailNe () =
        buf.JneRel32(0)
        slowPatches.Add(buf.Position - 4)
    let bailLt () =
        buf.Emit(X64.jlRel32 0)
        slowPatches.Add(buf.Position - 4)

    // obj.Hidden -> storageHdr (heap tag 2, non-zero shapeId)
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.R8, 16)
    buf.TestRegReg(Reg.RAX, Reg.RAX); bailEq ()
    buf.MovRegReg(Reg.R9, Reg.RAX); buf.Emit(andImm32 Reg.R9 7); buf.TestRegReg(Reg.R9, Reg.R9); bailNe ()
    buf.MovRegReg(Reg.R9, Reg.RAX); buf.AddRegReg(Reg.R9, Reg.R14)
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.R9, 0); buf.Emit(andImm32 Reg.RAX 0xFF); buf.CmpImm32(Reg.RAX, 2); bailNe ()
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R9, 4); buf.TestRegReg(Reg.R11, Reg.R11); bailEq ()

    // R10 = &HiddenSlotICEntries[typedArrayIcBase]
    buf.MovRegMemDisp32(Reg.R10, Reg.R14, hiddenSlotICEntriesBaseDisp)
    buf.AddImm32(Reg.R10, typedArrayIcByteOffset)

    // Verify CachedShapeId for entries 0 (+0), 1 (+24), 2 (+48), 4 (+96)
    buf.MovRegMemDisp8(Reg.RAX, Reg.R10, 0y); buf.CmpRegReg(Reg.RAX, Reg.R11); bailNe ()
    buf.MovRegMemDisp8(Reg.RAX, Reg.R10, 24y); buf.CmpRegReg(Reg.RAX, Reg.R11); bailNe ()
    buf.MovRegMemDisp8(Reg.RAX, Reg.R10, 48y); buf.CmpRegReg(Reg.RAX, Reg.R11); bailNe ()
    buf.MovRegMemDisp8(Reg.RAX, Reg.R10, 96y); buf.CmpRegReg(Reg.RAX, Reg.R11); bailNe ()

    // storageHdr.Props -> propsArr (heap tag 8 = PropsArrayTag)
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.R9, 8)
    buf.TestRegReg(Reg.RAX, Reg.RAX); bailEq ()
    buf.MovRegReg(Reg.R9, Reg.RAX); buf.Emit(andImm32 Reg.R9 7); buf.TestRegReg(Reg.R9, Reg.R9); bailNe ()
    buf.MovRegReg(Reg.R9, Reg.RAX); buf.AddRegReg(Reg.R9, Reg.R14)
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.R9, 0); buf.Emit(andImm32 Reg.RAX 0xFF); buf.CmpImm32(Reg.RAX, 8); bailNe ()

    // Slot 0: typedArrayElementInfo -> RCX = (kind << 4) | width
    buf.MovRegMemDisp8(Reg.R11, Reg.R10, 16y)
    buf.Emit(movReg32MemSibDisp8 Reg.RCX Reg.R9 Reg.R11 4 4y)
    buf.MovRegReg(Reg.RAX, Reg.RCX); buf.Emit(andImm32 Reg.RAX 7); buf.CmpImm32(Reg.RAX, 1); bailNe ()
    buf.Emit(X64.movsxd Reg.RCX)
    buf.Emit(X64.sarImm Reg.RCX 3)

    // Slot 1: typedArrayByteLength -> R8 = byteLength
    buf.MovRegMemDisp8(Reg.R11, Reg.R10, 40y)
    buf.Emit(movReg32MemSibDisp8 Reg.R8 Reg.R9 Reg.R11 4 4y)
    buf.MovRegReg(Reg.RAX, Reg.R8); buf.Emit(andImm32 Reg.RAX 7); buf.CmpImm32(Reg.RAX, 1); bailNe ()
    buf.Emit(X64.movsxd Reg.R8)
    buf.Emit(X64.sarImm Reg.R8 3)

    // Slot 2: typedArrayBuffer -> RDI = buffer offset
    buf.MovRegMemDisp8(Reg.R11, Reg.R10, 64y)
    buf.Emit(movReg32MemSibDisp8 Reg.RDI Reg.R9 Reg.R11 4 4y)
    buf.TestRegReg(Reg.RDI, Reg.RDI); bailEq ()
    buf.MovRegReg(Reg.RAX, Reg.RDI); buf.Emit(andImm32 Reg.RAX 7); buf.TestRegReg(Reg.RAX, Reg.RAX); bailNe ()

    // Slot 4: typedArrayByteOffset -> R9 = byteOffset (>= 0)
    buf.MovRegMemDisp8(Reg.R11, Reg.R10, 112y)
    buf.Emit(movReg32MemSibDisp8 Reg.R9 Reg.R9 Reg.R11 4 4y)
    buf.MovRegReg(Reg.RAX, Reg.R9); buf.Emit(andImm32 Reg.RAX 7); buf.CmpImm32(Reg.RAX, 1); bailNe ()
    buf.Emit(X64.movsxd Reg.R9)
    buf.Emit(X64.sarImm Reg.R9 3)
    buf.CmpImm32(Reg.R9, 0); bailLt ()

    // Follow buffer -> buffer.Hidden -> arrayBufferData (IC entry 3 at +72/+88)
    buf.AddRegReg(Reg.RDI, Reg.R14)
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.RDI, 0); buf.Emit(andImm32 Reg.RAX 0xFF); buf.CmpImm32(Reg.RAX, 2); bailNe ()
    buf.Mov32RegMemDisp32(Reg.R11, Reg.RDI, 16)
    buf.TestRegReg(Reg.R11, Reg.R11); bailEq ()
    buf.MovRegReg(Reg.RAX, Reg.R11); buf.Emit(andImm32 Reg.RAX 7); buf.TestRegReg(Reg.RAX, Reg.RAX); bailNe ()
    buf.MovRegReg(Reg.RDI, Reg.R11); buf.AddRegReg(Reg.RDI, Reg.R14)
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.RDI, 0); buf.Emit(andImm32 Reg.RAX 0xFF); buf.CmpImm32(Reg.RAX, 2); bailNe ()
    buf.Mov32RegMemDisp32(Reg.R11, Reg.RDI, 4); buf.TestRegReg(Reg.R11, Reg.R11); bailEq ()
    buf.MovRegMemDisp8(Reg.RAX, Reg.R10, 72y); buf.CmpRegReg(Reg.RAX, Reg.R11); bailNe ()
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.RDI, 8)
    buf.TestRegReg(Reg.RAX, Reg.RAX); bailEq ()
    buf.MovRegReg(Reg.R11, Reg.RAX); buf.Emit(andImm32 Reg.R11 7); buf.TestRegReg(Reg.R11, Reg.R11); bailNe ()
    buf.MovRegReg(Reg.RDI, Reg.RAX); buf.AddRegReg(Reg.RDI, Reg.R14)
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.RDI, 0); buf.Emit(andImm32 Reg.RAX 0xFF); buf.CmpImm32(Reg.RAX, 8); bailNe ()
    buf.MovRegMemDisp8(Reg.R11, Reg.R10, 88y)
    buf.Emit(movReg32MemSibDisp8 Reg.RAX Reg.RDI Reg.R11 4 4y)
    buf.TestRegReg(Reg.RAX, Reg.RAX); bailEq ()
    buf.MovRegReg(Reg.R11, Reg.RAX); buf.Emit(andImm32 Reg.R11 7); buf.TestRegReg(Reg.R11, Reg.R11); bailNe ()
    buf.MovRegReg(Reg.R10, Reg.RAX); buf.AddRegReg(Reg.R10, Reg.R14)
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.R10, 0)
    buf.Emit(andImm32 Reg.RAX 0xFFFF)
    buf.CmpImm32(Reg.RAX, 0x010D); bailNe ()

/// Direct-mapped 8-entry cache for TypedArray element accesses.
/// Assumes R8 = abs(obj) with heap tag 2 verified and RDI = live 32-bit receiverOffset.
/// Preserves RSI and RDX. On success: R10 = abs(BytesBlock)+8+byteOffset, RCX = elemInfo,
/// R8 = validByteLimit = min(viewByteLength, max(0, blockLen - byteOffset)).
/// Cache epoch bumps on GC, Wasm memory.grow, host-chain attach, and world restore/reset.
let private emitResolveTypedArrayCached (buf: CodeBuffer) (slowPatches: System.Collections.Generic.List<int>) =
    buf.Emit(X64.truncate32 Reg.RDI)
    buf.MovRegReg(Reg.R11, Reg.RDI)
    buf.ShlImm(Reg.R11, 2)
    buf.Emit(andImm32 Reg.R11 0xE0)
    buf.MovImm64(Reg.R10, uint64 (Js.Runtime.Builtins.typedArrayFastCacheBase + 64L))
    buf.AddRegReg(Reg.R11, Reg.R10)
    buf.MovImm64(Reg.R10, uint64 Js.Runtime.Builtins.typedArrayCacheEpochAddr)
    buf.Emit(movRegMem Reg.RAX Reg.R10)
    buf.ShlImm(Reg.RAX, 32)
    buf.Emit(orRegReg Reg.RAX Reg.RDI)
    buf.Emit(movRegMem Reg.RCX Reg.R11)
    buf.CmpRegReg(Reg.RAX, Reg.RCX)
    buf.JneRel32(0)
    let jneCacheMiss = buf.Position - 4
    // Hit: load dataBasePtr, elemInfo, validByteLimit directly.
    buf.MovRegMemDisp8(Reg.R10, Reg.R11, 8y)
    buf.Mov32RegMemDisp32(Reg.RCX, Reg.R11, 16)
    buf.Mov32RegMemDisp32(Reg.R8, Reg.R11, 20)
    buf.JmpRel32(0)
    let jmpResolved = buf.Position - 4
    // Miss: resolve via HiddenSlotIC while preserving R11 (entry) and RDI (receiverOffset).
    patchRel32 buf jneCacheMiss buf.Position
    let missSlowPatches = System.Collections.Generic.List<int>()
    buf.Push(Reg.R11)
    buf.Push(Reg.RDI)
    emitResolveTypedArrayBytesBlock buf missSlowPatches
    buf.Pop(Reg.RDI)
    buf.Pop(Reg.R11)
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.R10, 4)        // RAX = blockLen
    buf.SubRegReg(Reg.RAX, Reg.R9)                    // RAX = avail = blockLen - byteOffset
    buf.Emit(X64.jlRel32 0); slowPatches.Add(buf.Position - 4)
    buf.CmpRegReg(Reg.R8, Reg.RAX)
    buf.Emit(X64.jleRel32 0)
    let jleUseViewLen = buf.Position - 4
    buf.MovRegReg(Reg.R8, Reg.RAX)
    patchRel32 buf jleUseViewLen buf.Position
    buf.AddRegReg(Reg.R10, Reg.R9)
    buf.AddImm32(Reg.R10, 8)                          // R10 = abs(BytesBlock) + 8 + byteOffset
    buf.MovImm64(Reg.R9, uint64 Js.Runtime.Builtins.typedArrayCacheEpochAddr)
    buf.Emit(movRegMem Reg.RAX Reg.R9)
    buf.ShlImm(Reg.RAX, 32)
    buf.Emit(orRegReg Reg.RAX Reg.RDI)
    buf.MovMemDisp8Reg(Reg.R11, 8y, Reg.R10)
    buf.MovMemDisp32Reg32(Reg.R11, 16, Reg.RCX)
    buf.MovMemDisp32Reg32(Reg.R11, 20, Reg.R8)
    buf.MovMemDisp8Reg(Reg.R11, 0y, Reg.RAX)
    buf.JmpRel32(0)
    let jmpMissDone = buf.Position - 4
    let missBailPos = buf.Position
    for p in missSlowPatches do patchRel32 buf p missBailPos
    buf.Pop(Reg.RDI)
    buf.Pop(Reg.R11)
    buf.JmpRel32(0); slowPatches.Add(buf.Position - 4)
    patchRel32 buf jmpMissDone buf.Position
    patchRel32 buf jmpResolved buf.Position

let private compilePropertyReadWordCore (jit: JitCompiler) (depth: int) =
    // Inputs: depth=0 -> [R13-16]=recv, [R13-8]=key, RDX=icSlotAddr;
    //         depth=1 -> [R13-16]=recv, RAX=key, R9=icSlotAddr;
    //         depth>=2 -> RDX=recv, RAX=key, R9=icSlotAddr.
    let buf = CodeBuffer()
    if depth = 0 then
        buf.SubImm32(Reg.R13, 16)
        buf.MovRegMemDisp8(Reg.RDI, Reg.R13, 0y)
        buf.MovRegMemDisp8(Reg.RSI, Reg.R13, 8y)
    elif depth = 1 then
        buf.MovRegMemDisp8(Reg.RDI, Reg.R13, -16y)
        buf.MovRegReg(Reg.RSI, Reg.RAX)
        buf.MovRegReg(Reg.RDX, Reg.R9)
    else
        buf.MovRegReg(Reg.RDI, Reg.RDX)
        buf.MovRegReg(Reg.RSI, Reg.RAX)
        buf.MovRegReg(Reg.RDX, Reg.R9)

    let emitReadFastReturn () =
        if depth > 0 then
            // Result stays cached in RAX; R13 shrinks from Base+16 to Base+8 (depth=1).
            buf.SubImm32(Reg.R13, 8)
        else
            buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
            buf.AddImm32(Reg.R13, 8)
        buf.Ret()

    // --- Inline array-element fast path: arr[smi] where arr is a heap
    // Array. Bails to the generic obj_get_by_val on anything else.
    let slowPatches = System.Collections.Generic.List<int>()
    let slowPatch () =
        buf.JneRel32(0)
        slowPatches.Add(buf.Position - 4)
    let emitReturnLoadedArrayElement () =
        // Match the visible hole part of arr_get semantics without probing the
        // heap header of every object-valued element on the hot path.
        buf.CmpImm32(Reg.RAX, 7)
        buf.JneRel32(0)
        let jneNotHolePatch = buf.Position - 4
        buf.MovImm32(Reg.RAX, (uint32 Js.Value.Tagged.jsUndefined))
        patchRel32 buf jneNotHolePatch buf.Position
        emitReadFastReturn ()

    // obj must be heap (low 3 bits 000)
    buf.MovRegReg(Reg.RAX, Reg.RDI)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.TestRegReg(Reg.RAX, Reg.RAX)
    slowPatch ()
    // key must be Smi (low 3 bits 001)
    buf.MovRegReg(Reg.RAX, Reg.RSI)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.CmpImm32(Reg.RAX, 1)
    slowPatch ()
    // abs(obj) in R8, header in ECX
    buf.MovRegReg(Reg.R8, Reg.RDI)
    buf.AddRegReg(Reg.R8, Reg.R14)
    // Follow forwarding headers (heap tag 7): arrays grown via push relocate and
    // leave a forwarding header at the old location; without this arr[i] on such
    // an array bails to the generic obj_get_by_val (~13x slower). See
    // compileNamedReadICWord. Leaves RAX = live heap tag, RCX = live header,
    // R8 = abs(live), RDI = live offset.
    let fwdLoopPos = buf.Position
    buf.Mov32RegMemDisp32(Reg.RCX, Reg.R8, 0)
    buf.MovRegReg(Reg.RAX, Reg.RCX)
    buf.Emit(andImm32 Reg.RAX 0xFF)
    buf.CmpImm32(Reg.RAX, 7)
    buf.JneRel32(0)
    let jneNotForwardedPatch = buf.Position - 4
    buf.Emit([| 0x4Duy; 0x63uy; 0x58uy; 0x04uy |])        // movsxd r11, [r8+4]
    buf.MovRegReg(Reg.RDI, Reg.R11)
    buf.MovRegReg(Reg.R8, Reg.R11)
    buf.AddRegReg(Reg.R8, Reg.R14)
    buf.JmpRel32((fwdLoopPos - (buf.Position + 5)))
    patchRel32 buf jneNotForwardedPatch buf.Position
    // header low byte = heap tag; 4 = Array, 2 = Object (TypedArray fast path)
    buf.CmpImm32(Reg.RAX, 4)
    buf.JneRel32(0)
    let jneNotArrayRead = buf.Position - 4
    // length = (header >> 16) & 0xFFFF
    buf.ShrImm(Reg.RCX, 16)
    buf.Emit(andImm32 Reg.RCX 0xFFFF)
    // 0xFFFF sentinel = large array (flat layout has a map ref before
    // LargeArrayData); jump to the inline large fast path below.
    buf.CmpImm32(Reg.RCX, 0xFFFF)
    buf.JeRel32(0)
    let jeLargeRead = buf.Position - 4
    // --- Small array fast path (elements @ +8). ---
    // idx = rsi >> 3 (signed)
    buf.MovRegReg(Reg.RAX, Reg.RSI)
    buf.Emit(X64.sarImm Reg.RAX 3)
    // negative index → slow
    buf.CmpImm32(Reg.RAX, 0)
    buf.Emit(X64.jlRel32 0)
    slowPatches.Add(buf.Position - 4)
    // out of bounds → slow
    buf.CmpRegReg(Reg.RAX, Reg.RCX)
    buf.Emit(X64.jgeRel32 0)
    slowPatches.Add(buf.Position - 4)
    // load element at R8 + RAX*4 + 8 (32-bit, zero-extends)
    buf.Emit(movReg32MemSibDisp8 Reg.RAX Reg.R8 Reg.RAX 4 8y)
    emitReturnLoadedArrayElement ()
    // --- Large array inline fast path (struct-derived offsets). ---
    patchRel32 buf jeLargeRead buf.Position
    buf.Mov32RegMemDisp32(Reg.RCX, Reg.R8, (int Js.QuoteLang.TypedPtr.Offsets.LargeArrayLength))  // RCX = len32
    buf.MovRegReg(Reg.RAX, Reg.RSI)
    buf.Emit(X64.sarImm Reg.RAX 3)                      // idx
    buf.CmpImm32(Reg.RAX, 0)
    buf.Emit(X64.jlRel32 0)
    slowPatches.Add(buf.Position - 4)
    buf.CmpRegReg(Reg.RAX, Reg.RCX)
    buf.Emit(X64.jgeRel32 0)
    slowPatches.Add(buf.Position - 4)
    buf.Emit(movReg32MemSibDisp8 Reg.RAX Reg.R8 Reg.RAX 4 (sbyte Js.QuoteLang.TypedPtr.Offsets.LargeArrayData))
    emitReturnLoadedArrayElement ()

    // --- TypedArray inline fast path (heap tag 2 -> TypedArrayFastCache) ---
    patchRel32 buf jneNotArrayRead buf.Position
    buf.CmpImm32(Reg.RAX, 2)
    slowPatch ()
    emitResolveTypedArrayCached buf slowPatches
    buf.MovRegReg(Reg.RAX, Reg.RSI)
    buf.Emit(X64.movsxd Reg.RAX)
    buf.Emit(X64.sarImm Reg.RAX 3)
    // Width 4 fast path: Uint32 (info=4) or Int32 (info=20)
    buf.CmpImm32(Reg.RCX, 4)
    buf.JeRel32(0)
    let jeTaReadW4 = buf.Position - 4
    buf.CmpImm32(Reg.RCX, 20)
    buf.JeRel32(0)
    let jeTaReadW4S = buf.Position - 4
    // Width 1 fast path: Uint8 (1), Int8 (17), Uint8Clamped (33)
    buf.CmpImm32(Reg.RCX, 1)
    buf.JeRel32(0)
    let jeTaReadW1U = buf.Position - 4
    buf.CmpImm32(Reg.RCX, 33)
    buf.JeRel32(0)
    let jeTaReadW1U2 = buf.Position - 4
    buf.CmpImm32(Reg.RCX, 17)
    slowPatch ()
    // Width 1 common bounds + address -> R10 = dataBasePtr + idx
    let taReadW1Common = buf.Position
    patchRel32 buf jeTaReadW1U taReadW1Common
    patchRel32 buf jeTaReadW1U2 taReadW1Common
    buf.CmpRegReg(Reg.RAX, Reg.R8)
    buf.Emit(X64.jaeRel32 0); slowPatches.Add(buf.Position - 4)
    buf.AddRegReg(Reg.R10, Reg.RAX)
    buf.CmpImm32(Reg.RCX, 17)
    buf.JeRel32(0)
    let jeTaReadInt8 = buf.Position - 4
    buf.Emit(movzxRegMemByte Reg.RAX Reg.R10)
    buf.ShlImm(Reg.RAX, 3)
    buf.OrImm32(Reg.RAX, 1)
    emitReadFastReturn ()
    patchRel32 buf jeTaReadInt8 buf.Position
    buf.Emit(movsxRegMemByte Reg.RAX Reg.R10)
    buf.ShlImm(Reg.RAX, 3)
    buf.OrImm32(Reg.RAX, 1)
    emitReadFastReturn ()
    // Width 4 common bounds + address -> R10 = dataBasePtr + idx*4
    let taReadW4Common = buf.Position
    patchRel32 buf jeTaReadW4 taReadW4Common
    patchRel32 buf jeTaReadW4S taReadW4Common
    buf.MovRegReg(Reg.R11, Reg.R8)
    buf.ShrImm(Reg.R11, 2)
    buf.CmpRegReg(Reg.RAX, Reg.R11)
    buf.Emit(X64.jaeRel32 0); slowPatches.Add(buf.Position - 4)
    buf.ShlImm(Reg.RAX, 2)
    buf.AddRegReg(Reg.R10, Reg.RAX)
    buf.CmpImm32(Reg.RCX, 20)
    buf.JeRel32(0)
    let jeTaReadInt32 = buf.Position - 4
    buf.Emit(movReg32Mem Reg.RAX Reg.R10)
    buf.CmpImm32(Reg.RAX, 0x10000000)
    buf.Emit(X64.jgeRel32 0); slowPatches.Add(buf.Position - 4)
    buf.ShlImm(Reg.RAX, 3)
    buf.OrImm32(Reg.RAX, 1)
    emitReadFastReturn ()
    patchRel32 buf jeTaReadInt32 buf.Position
    buf.Emit(movsxdRegMem Reg.RAX Reg.R10)
    buf.CmpImm32(Reg.RAX, 0x10000000)
    buf.Emit(X64.jgeRel32 0); slowPatches.Add(buf.Position - 4)
    buf.CmpImm32(Reg.RAX, -0x10000000)
    buf.Emit(X64.jlRel32 0); slowPatches.Add(buf.Position - 4)
    buf.ShlImm(Reg.RAX, 3)
    buf.OrImm32(Reg.RAX, 1)
    emitReadFastReturn ()

    // --- Slow path: generic obj_get_by_val. ---
    let slowPos = buf.Position
    for p in slowPatches do patchRel32 buf p slowPos
    if depth > 0 then
        buf.SubImm32(Reg.R13, 16)
        buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RDI)
        buf.MovMemDisp8Reg(Reg.R13, 8y, Reg.RSI)
    else
        buf.MovRegMemDisp8(Reg.RDI, Reg.R13, 0y)
        buf.MovRegMemDisp8(Reg.RSI, Reg.R13, 8y)

    // RequireObjectCoercible: `undefined[key]` / `null[key]` throw a TypeError, as the
    // named read words do. (They used to read as undefined here.)
    buf.CmpImm32(Reg.RDI, (int32 Js.Value.Tagged.jsUndefined))
    buf.JeRel32(0)
    let jeUndefinedReceiverPatch = buf.Position - 4
    buf.CmpImm32(Reg.RDI, (int32 Js.Value.Tagged.jsNull))
    buf.JeRel32(0)
    let jeNullReceiverPatch = buf.Position - 4

    let genericGetPatches = System.Collections.Generic.List<int>()
    let jumpGenericGetIfNotEqual () =
        buf.JneRel32(0)
        genericGetPatches.Add(buf.Position - 4)
    let jumpGenericGetIfEqual () =
        buf.JeRel32(0)
        genericGetPatches.Add(buf.Position - 4)

    // String-key dynamic reads should share the named-read path so Proxy
    // accessors/traps are invoked for obj["dash-case"] just like obj.camelCase.
    buf.MovRegReg(Reg.RAX, Reg.RSI)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.TestRegReg(Reg.RAX, Reg.RAX)
    jumpGenericGetIfNotEqual ()
    buf.TestRegReg(Reg.RSI, Reg.RSI)
    jumpGenericGetIfEqual ()
    buf.MovRegReg(Reg.R8, Reg.RSI)
    buf.AddRegReg(Reg.R8, Reg.R14)
    buf.Mov32RegMemDisp32(Reg.RCX, Reg.R8, 0)
    buf.Emit(andImm32 Reg.RCX 0xFF)
    buf.CmpImm32(Reg.RCX, 1)
    jumpGenericGetIfNotEqual ()
    routePotentialElementString buf genericGetPatches
    // A Proxy cannot use the computed own-data cache. Route it through the
    // value-key semantic helper, which resolves the current handler per read.
    buf.MovRegReg(Reg.R8, Reg.RDI)
    buf.Emit(andImm32 Reg.R8 7)
    buf.TestRegReg(Reg.R8, Reg.R8)
    jumpGenericGetIfNotEqual ()
    buf.MovRegReg(Reg.R8, Reg.RDI)
    buf.AddRegReg(Reg.R8, Reg.R14)
    let computedReceiverFwdPos = buf.Position
    buf.Mov32RegMemDisp32(Reg.RCX, Reg.R8, 0)
    buf.Emit(andImm32 Reg.RCX 0xFF)
    buf.CmpImm32(Reg.RCX, 7)
    buf.JneRel32(0)
    let jneComputedReceiverLivePatch = buf.Position - 4
    buf.Mov32RegMemDisp32(Reg.R8, Reg.R8, 4)
    buf.AddRegReg(Reg.R8, Reg.R14)
    buf.JmpRel32((computedReceiverFwdPos - (buf.Position + 5)))
    patchRel32 buf jneComputedReceiverLivePatch buf.Position
    buf.Mov32RegMemDisp32(Reg.R8, Reg.R8, 4)
    buf.CmpImm32(Reg.R8, (int Js.Object.Shape.registry.ProxyShape.Id))
    buf.JeRel32(0)
    genericGetPatches.Add(buf.Position - 4)

    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitRootedRawBuiltinCall buf 16 3 "computed_string_dynmap_get_ic"
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    emitInvokeAccessorGetterIfNeeded buf 16
    buf.JmpRel32(0)
    let namedGetDonePatch = buf.Position - 4

    let genericGetPos = buf.Position
    for p in genericGetPatches do patchRel32 buf p genericGetPos
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    // The value-key runtime wrapper performs ToPropertyKey, and dispatches
    // Proxy receivers without caching the returned trap value.
    emitRootedRawBuiltinCall buf 16 2 "obj_get_by_val"
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    emitInvokeAccessorGetterIfNeeded buf 16

    let getDonePos = buf.Position
    patchRel32 buf namedGetDonePatch getDonePos
    if depth = 0 then
        buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()

    // --- TypeError path for undefined / null receivers. ---
    let throwPos = buf.Position
    patchRel32 buf jeUndefinedReceiverPatch throwPos
    patchRel32 buf jeNullReceiverPatch throwPos
    buf.XorRegReg(Reg.RCX, Reg.RCX)
    buf.MovImm64(Reg.RDX, Js.IR.LowCodeGen.typeErrorDiagPropHashAddr)
    buf.Emit(movMemReg Reg.RDX Reg.RCX)
    buf.MovImm64(Reg.RDX, Js.IR.LowCodeGen.typeErrorDiagCallSiteAddr)
    buf.Emit(movMemReg Reg.RDX Reg.RCX)
    buf.MovImm64(Reg.RDX, Js.IR.LowCodeGen.typeErrorDiagReasonAddr)
    buf.MovImm64(Reg.RCX, 6UL)
    buf.Emit(movMemReg Reg.RDX Reg.RCX)
    buf.MovImm64(Reg.RDX, Js.IR.LowCodeGen.typeErrorDiagAuxAddr)
    buf.Emit(movMemReg Reg.RDX Reg.RDI)
    buf.Push(Reg.RDI)
    buf.MovImm64(Reg.RAX, (uint64 (Js.IR.LowCodeGen.getTypeErrorThrow())))
    buf.Emit(X64.callReg Reg.RAX)
    buf.AddImm32(Reg.RSP, 8)
    buf.MovImm64(Reg.RAX, (uint64 Js.Value.Tagged.jsUndefined))
    if depth = 0 then
        buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()
    writePerfMappedBuffer jit "b4_compilePropertyReadWord" buf

let private compilePropertyReadWord (jit: JitCompiler) =
    compilePropertyReadWordCore jit 0

let private compileMethodValueReadWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    let emitResultWithReceiver () =
        buf.MovRegMemDisp8(Reg.RDI, Reg.R13, -16y)
        buf.MovMemDisp8Reg(Reg.R13, -16y, Reg.RAX)
        buf.MovMemDisp8Reg(Reg.R13, -8y, Reg.RDI)
        buf.Ret()

    buf.MovRegMemDisp8(Reg.RDI, Reg.R13, -16y)
    buf.MovRegMemDisp8(Reg.RSI, Reg.R13, -8y)

    let genericMethodGetPatches = System.Collections.Generic.List<int>()
    let jumpGenericMethodGetIfNotEqual () =
        buf.JneRel32(0)
        genericMethodGetPatches.Add(buf.Position - 4)
    let jumpGenericMethodGetIfEqual () =
        buf.JeRel32(0)
        genericMethodGetPatches.Add(buf.Position - 4)

    buf.MovRegReg(Reg.RAX, Reg.RSI)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.TestRegReg(Reg.RAX, Reg.RAX)
    jumpGenericMethodGetIfNotEqual ()
    buf.TestRegReg(Reg.RSI, Reg.RSI)
    jumpGenericMethodGetIfEqual ()
    buf.MovRegReg(Reg.R8, Reg.RSI)
    buf.AddRegReg(Reg.R8, Reg.R14)
    buf.Mov32RegMemDisp32(Reg.RCX, Reg.R8, 0)
    buf.Emit(andImm32 Reg.RCX 0xFF)
    buf.CmpImm32(Reg.RCX, 1)
    jumpGenericMethodGetIfNotEqual ()

    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitRootedRawBuiltinCall buf 0 2 "baseline_named_get"
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    buf.JmpRel32(0)
    let namedMethodGetDonePatch = buf.Position - 4

    let genericMethodGetPos = buf.Position
    for p in genericMethodGetPatches do patchRel32 buf p genericMethodGetPos
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    // obj_get_by_val can collect (a character string, a number-to-string key): root the frame.
    emitRootedRawBuiltinCall buf 0 2 "obj_get_by_val"
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    emitInvokeAccessorGetterIfNeeded buf 0

    let methodGetDonePos = buf.Position
    patchRel32 buf namedMethodGetDonePatch methodGetDonePos
    emitResultWithReceiver ()
    writePerfMappedBuffer jit "b4_compileMethodValueReadWord" buf

let private compilePropertyWriteWordCore (jit: JitCompiler) (computedStringIC: bool) (strict: bool) (depth: int) (voidResult: bool) =
    let namedSetBuiltin = if strict then "baseline_named_set_strict" else "baseline_named_set"
    let byValSetBuiltin = if strict then "obj_set_by_val_strict" else "obj_set_by_val"
    let _ = computedStringIC
    // Inputs: R9 = icSlotAddr (when computedStringIC);
    //         depth=0 -> [R13-24]=recv, [R13-16]=key, [R13-8]=val;
    //         depth=1 -> [R13-24]=recv, [R13-16]=key, RAX=val;
    //         depth>=2 -> [R13-24]=recv, RDX=key, RAX=val.
    let buf = CodeBuffer()
    if depth = 0 then
        buf.SubImm32(Reg.R13, 24)
        buf.MovRegMemDisp8(Reg.RDI, Reg.R13, 0y)
        buf.MovRegMemDisp8(Reg.RSI, Reg.R13, 8y)
        buf.MovRegMemDisp8(Reg.RDX, Reg.R13, 16y)
    elif depth = 1 then
        buf.MovRegMemDisp8(Reg.RDI, Reg.R13, -24y)
        buf.MovRegMemDisp8(Reg.RSI, Reg.R13, -16y)
        buf.MovRegReg(Reg.RDX, Reg.RAX)
    else
        // NOS (key) is in RDX, TOS (val) is in RAX -> move RSI<-RDX BEFORE overwriting RDX<-RAX!
        buf.MovRegMemDisp8(Reg.RDI, Reg.R13, -24y)
        buf.MovRegReg(Reg.RSI, Reg.RDX)
        buf.MovRegReg(Reg.RDX, Reg.RAX)

    let emitWriteFastReturn () =
        if voidResult then
            if depth > 0 then
                buf.SubImm32(Reg.R13, 24)
        else
            if depth > 0 then
                buf.MovRegReg(Reg.RAX, Reg.RDX)
                buf.SubImm32(Reg.R13, 16)
            else
                buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RDX)
                buf.AddImm32(Reg.R13, 8)
        buf.Ret()

    let emitWriteSlowReturnFromValSlot () =
        if not voidResult then
            buf.MovRegMemDisp8(Reg.RAX, Reg.R13, 16y)
            if depth = 0 then
                buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
            buf.AddImm32(Reg.R13, 8)
        buf.Ret()

    // RequireObjectCoercible: `undefined[key] = v` / `null[key] = v` throw a TypeError,
    // as the computed read and the named write do. (The write used to be dropped.)
    buf.CmpImm32(Reg.RDI, (int32 Js.Value.Tagged.jsUndefined))
    buf.JeRel32(0)
    let jeUndefinedReceiverPatch = buf.Position - 4
    buf.CmpImm32(Reg.RDI, (int32 Js.Value.Tagged.jsNull))
    buf.JeRel32(0)
    let jeNullReceiverPatch = buf.Position - 4

    // --- Inline array-element-write fast path. ---
    let slowPatches = System.Collections.Generic.List<int>()
    let slowPatch () =
        buf.JneRel32(0)
        slowPatches.Add(buf.Position - 4)
    buf.MovRegReg(Reg.RAX, Reg.RDI)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.TestRegReg(Reg.RAX, Reg.RAX)
    slowPatch ()
    buf.MovRegReg(Reg.RAX, Reg.RSI)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.CmpImm32(Reg.RAX, 1)
    slowPatch ()
    buf.MovRegReg(Reg.R8, Reg.RDI)
    buf.AddRegReg(Reg.R8, Reg.R14)
    // Follow forwarding headers (heap tag 7) so element writes to push-grown
    // (relocated) arrays hit this inline store instead of bailing to the generic
    // obj_set_by_val. See compileNamedReadICWord. RDX holds the value; use
    // RAX/RCX/R11 as scratch. Leaves RAX = live tag, RCX = live header.
    let fwdLoopPosW = buf.Position
    buf.Mov32RegMemDisp32(Reg.RCX, Reg.R8, 0)
    buf.MovRegReg(Reg.RAX, Reg.RCX)
    buf.Emit(andImm32 Reg.RAX 0xFF)
    buf.CmpImm32(Reg.RAX, 7)
    buf.JneRel32(0)
    let jneNotForwardedPatchW = buf.Position - 4
    buf.Emit([| 0x4Duy; 0x63uy; 0x58uy; 0x04uy |])        // movsxd r11, [r8+4]
    buf.MovRegReg(Reg.RDI, Reg.R11)
    buf.MovRegReg(Reg.R8, Reg.R11)
    buf.AddRegReg(Reg.R8, Reg.R14)
    buf.JmpRel32((fwdLoopPosW - (buf.Position + 5)))
    patchRel32 buf jneNotForwardedPatchW buf.Position
    buf.CmpImm32(Reg.RAX, 4)
    buf.JneRel32(0)
    let jneNotArrayWrite = buf.Position - 4
    buf.ShrImm(Reg.RCX, 16)
    buf.Emit(andImm32 Reg.RCX 0xFFFF)
    // 0xFFFF sentinel = large array (flat layout has a map ref before
    // LargeArrayData); jump to the inline large write path below.
    buf.CmpImm32(Reg.RCX, 0xFFFF)
    buf.JeRel32(0)
    let jeLargeWrite = buf.Position - 4
    // --- Small array write (elements @ +8). ---
    // Only an array without a companion (+4 holds its Smi capacity): one with a
    // companion may be frozen or not extensible (obj_integrity_level), which the
    // slow path (arr_set) checks.
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.R8, 4)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.CmpImm32(Reg.RAX, 1)
    slowPatch ()
    buf.MovRegReg(Reg.RAX, Reg.RSI)
    buf.Emit(X64.sarImm Reg.RAX 3)
    buf.CmpImm32(Reg.RAX, 0)
    buf.Emit(X64.jlRel32 0); slowPatches.Add(buf.Position - 4)
    buf.CmpRegReg(Reg.RAX, Reg.RCX)
    buf.Emit(X64.jgeRel32 0); slowPatches.Add(buf.Position - 4)
    // Store 32-bit value at R8 + RAX*4 + 8
    buf.Emit(movMemSibDisp8Reg32 Reg.R8 Reg.RAX 4 8y Reg.RDX)
    buf.ShlImm(Reg.RAX, 2)
    buf.AddRegReg(Reg.RAX, Reg.R8)
    buf.AddImm32(Reg.RAX, 8)
    buf.Emit(Js.IR.LowCodeGen.storeBarrierBytes Reg.RAX Reg.RDX Reg.R11)
    // Push value as the assignment result.
    emitWriteFastReturn ()
    // --- Large array inline write (struct-derived offsets). ---
    patchRel32 buf jeLargeWrite buf.Position
    // As above: a large array with a map or a companion takes the slow path.
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.R8, (int Js.QuoteLang.TypedPtr.Offsets.LargeArrayMapRef))
    buf.TestRegReg(Reg.RAX, Reg.RAX)
    slowPatch ()
    buf.Mov32RegMemDisp32(Reg.RCX, Reg.R8, (int Js.QuoteLang.TypedPtr.Offsets.LargeArrayLength))
    buf.MovRegReg(Reg.RAX, Reg.RSI)
    buf.Emit(X64.sarImm Reg.RAX 3)
    buf.CmpImm32(Reg.RAX, 0)
    buf.Emit(X64.jlRel32 0); slowPatches.Add(buf.Position - 4)
    buf.CmpRegReg(Reg.RAX, Reg.RCX)
    buf.Emit(X64.jgeRel32 0); slowPatches.Add(buf.Position - 4)
    buf.Emit(movMemSibDisp8Reg32 Reg.R8 Reg.RAX 4 (sbyte Js.QuoteLang.TypedPtr.Offsets.LargeArrayData) Reg.RDX)
    buf.ShlImm(Reg.RAX, 2)
    buf.AddRegReg(Reg.RAX, Reg.R8)
    buf.AddImm32(Reg.RAX, (int Js.QuoteLang.TypedPtr.Offsets.LargeArrayData))
    buf.Emit(Js.IR.LowCodeGen.storeBarrierBytes Reg.RAX Reg.RDX Reg.R11)
    emitWriteFastReturn ()

    // --- TypedArray inline write fast path (heap tag 2 -> TypedArrayFastCache) ---
    patchRel32 buf jneNotArrayWrite buf.Position
    buf.CmpImm32(Reg.RAX, 2)
    slowPatch ()
    buf.MovRegReg(Reg.RAX, Reg.RDX)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.CmpImm32(Reg.RAX, 1)
    slowPatch ()
    emitResolveTypedArrayCached buf slowPatches
    buf.MovRegReg(Reg.RAX, Reg.RSI)
    buf.Emit(X64.movsxd Reg.RAX)
    buf.Emit(X64.sarImm Reg.RAX 3)
    // Width 4 fast path: Uint32 (info=4) or Int32 (info=20)
    buf.CmpImm32(Reg.RCX, 4)
    buf.JeRel32(0)
    let jeTaWriteW4 = buf.Position - 4
    buf.CmpImm32(Reg.RCX, 20)
    buf.JeRel32(0)
    let jeTaWriteW4S = buf.Position - 4
    // Width 1 fast path: Uint8 (1), Int8 (17), Uint8Clamped (33)
    buf.CmpImm32(Reg.RCX, 1)
    buf.JeRel32(0)
    let jeTaWriteW1 = buf.Position - 4
    buf.CmpImm32(Reg.RCX, 17)
    buf.JeRel32(0)
    let jeTaWriteW1S = buf.Position - 4
    buf.CmpImm32(Reg.RCX, 33)
    slowPatch ()
    let taWriteW1Common = buf.Position
    patchRel32 buf jeTaWriteW1 taWriteW1Common
    patchRel32 buf jeTaWriteW1S taWriteW1Common
    buf.CmpRegReg(Reg.RAX, Reg.R8)
    buf.Emit(X64.jaeRel32 0); slowPatches.Add(buf.Position - 4)
    buf.AddRegReg(Reg.R10, Reg.RAX)
    buf.MovRegReg(Reg.RAX, Reg.RDX)
    buf.Emit(X64.movsxd Reg.RAX)
    buf.Emit(X64.sarImm Reg.RAX 3)
    buf.CmpImm32(Reg.RCX, 33)
    buf.JneRel32(0)
    let jneTaWriteNoClamp = buf.Position - 4
    buf.CmpImm32(Reg.RAX, 0)
    buf.Emit(X64.jgeRel32 0)
    let jgeTaClampZero = buf.Position - 4
    buf.MovImm32(Reg.RAX, 0u)
    buf.JmpRel32(0)
    let jmpTaClampDone = buf.Position - 4
    patchRel32 buf jgeTaClampZero buf.Position
    buf.CmpImm32(Reg.RAX, 256)
    buf.Emit(X64.jlRel32 0)
    let jlTaClampMax = buf.Position - 4
    buf.MovImm32(Reg.RAX, 255u)
    let taClampDone = buf.Position
    patchRel32 buf jmpTaClampDone taClampDone
    patchRel32 buf jlTaClampMax taClampDone
    patchRel32 buf jneTaWriteNoClamp taClampDone
    buf.Emit(movMemReg8 Reg.R10 Reg.RAX)
    emitWriteFastReturn ()
    // Width 4 write
    let taWriteW4Common = buf.Position
    patchRel32 buf jeTaWriteW4 taWriteW4Common
    patchRel32 buf jeTaWriteW4S taWriteW4Common
    buf.MovRegReg(Reg.R11, Reg.R8)
    buf.ShrImm(Reg.R11, 2)
    buf.CmpRegReg(Reg.RAX, Reg.R11)
    buf.Emit(X64.jaeRel32 0); slowPatches.Add(buf.Position - 4)
    buf.ShlImm(Reg.RAX, 2)
    buf.AddRegReg(Reg.R10, Reg.RAX)
    buf.MovRegReg(Reg.RAX, Reg.RDX)
    buf.Emit(X64.movsxd Reg.RAX)
    buf.Emit(X64.sarImm Reg.RAX 3)
    buf.Emit(movMemReg32 Reg.R10 Reg.RAX)
    emitWriteFastReturn ()

    // --- Slow path: generic obj_set_by_val. ---
    let slowPos = buf.Position
    for p in slowPatches do patchRel32 buf p slowPos
    if depth > 0 then
        buf.SubImm32(Reg.R13, 24)
        buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RDI)
        buf.MovMemDisp8Reg(Reg.R13, 8y, Reg.RSI)
        buf.MovMemDisp8Reg(Reg.R13, 16y, Reg.RDX)
    else
        buf.MovRegMemDisp8(Reg.RDI, Reg.R13, 0y)
        buf.MovRegMemDisp8(Reg.RSI, Reg.R13, 8y)
        buf.MovRegMemDisp8(Reg.RDX, Reg.R13, 16y)

    let genericSetPatches = System.Collections.Generic.List<int>()
    let jumpGenericSetIfNotEqual () =
        buf.JneRel32(0)
        genericSetPatches.Add(buf.Position - 4)
    let jumpGenericSetIfEqual () =
        buf.JeRel32(0)
        genericSetPatches.Add(buf.Position - 4)

    // String-key dynamic writes should share the named-set path so Proxy
    // traps/accessor setters are invoked for obj["dash-case"] writes.
    buf.MovRegReg(Reg.RAX, Reg.RSI)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.TestRegReg(Reg.RAX, Reg.RAX)
    jumpGenericSetIfNotEqual ()
    buf.TestRegReg(Reg.RSI, Reg.RSI)
    jumpGenericSetIfEqual ()
    buf.MovRegReg(Reg.R8, Reg.RSI)
    buf.AddRegReg(Reg.R8, Reg.R14)
    buf.Mov32RegMemDisp32(Reg.RCX, Reg.R8, 0)
    buf.Emit(andImm32 Reg.RCX 0xFF)
    buf.CmpImm32(Reg.RCX, 1)
    jumpGenericSetIfNotEqual ()
    routePotentialElementString buf genericSetPatches

    // Syntax-directed signal: this is a computed o[expr] write with a runtime
    // string key. Set the computed-key-write flag so obj_set_prop (reached via
    // baseline_named_set) routes a brand-new key to the per-object dynamic map
    // instead of churning a new shape. obj_set_prop reads+resets it at entry.
    // RAX/RCX are scratch here (baseline_named_set re-reads its args from R13).
    if computedStringIC then
        // Fast path: the per-site slot caches one own dynamic-map data bucket.
        // Validate the current runtime key against the cached bucket before
        // storing, since computed writes are not tied to one source name.
        buf.SubImm32(Reg.RSP, 16)
        buf.Emit(movMemReg Reg.RSP Reg.R9)
        // Skip guaranteed-miss ic_try_set_own_dynmap_key when ordinary object has ObjDynMapRef == 0.
        let mutable dynWriteZeroSkipPatch = -1
        buf.MovRegReg(Reg.RAX, Reg.RDI)
        buf.Emit(andImm32 Reg.RAX 7)
        let jnzDynObj = buf.Position
        buf.JneRel32(0)
        buf.TestRegReg(Reg.RDI, Reg.RDI)
        let jzDynObj = buf.Position
        buf.JeRel32(0)
        buf.MovRegReg(Reg.R8, Reg.RDI)
        buf.AddRegReg(Reg.R8, Reg.R14)
        buf.Mov32RegMemDisp32(Reg.RAX, Reg.R8, 0)
        buf.Emit(andImm32 Reg.RAX 0xFF)
        buf.CmpImm32(Reg.RAX, 2)
        let jneDynObj = buf.Position
        buf.JneRel32(0)
        buf.Mov32RegMemDisp32(Reg.RAX, Reg.R8, (int Js.QuoteLang.TypedPtr.Offsets.ObjDynMapRef))
        buf.TestRegReg(Reg.RAX, Reg.RAX)
        buf.JeRel32(0)
        dynWriteZeroSkipPatch <- buf.Position - 4
        let checkDynObjDone = buf.Position
        patchRel32 buf (jnzDynObj + 2) checkDynObjDone
        patchRel32 buf (jzDynObj + 2) checkDynObjDone
        patchRel32 buf (jneDynObj + 2) checkDynObjDone
        buf.MovRegReg(Reg.RCX, Reg.RDX)           // arg3 = value
        buf.MovRegReg(Reg.RDX, Reg.R9)            // arg2 = ic slot
        buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
        emitRootedRawBuiltinCall buf 24 4 "ic_try_set_own_dynmap_key"
        buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
        buf.TestRegReg(Reg.RAX, Reg.RAX)
        buf.JeRel32(0)
        let jeDynWriteICMissPatch = buf.Position - 4
        buf.AddImm32(Reg.RSP, 16)
        emitWriteSlowReturnFromValSlot ()

        let dynWriteICMissPos = buf.Position
        patchRel32 buf dynWriteZeroSkipPatch dynWriteICMissPos
        patchRel32 buf jeDynWriteICMissPatch dynWriteICMissPos
        buf.Emit(movRegMem Reg.R9 Reg.RSP)
        buf.MovRegMemDisp8(Reg.RDI, Reg.R13, 0y)
        buf.MovRegMemDisp8(Reg.RSI, Reg.R13, 8y)
        buf.MovRegMemDisp8(Reg.RDX, Reg.R13, 16y)
        buf.MovImm64(Reg.RAX, (uint64 Js.Runtime.Builtins.computedKeyWriteFlagAddr))
        buf.MovImm64(Reg.RCX, 1UL)
        buf.MovMemDisp8Reg(Reg.RAX, 0y, Reg.RCX)
        buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
        emitRootedRawBuiltinCall buf 24 3 namedSetBuiltin
        buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)

        buf.Emit(movRegMem Reg.R9 Reg.RSP)
        buf.MovRegMemDisp8(Reg.RDI, Reg.R13, 0y)
        buf.MovRegMemDisp8(Reg.RSI, Reg.R13, 8y)
        buf.MovRegReg(Reg.RDX, Reg.R9)
        emitRootedRawBuiltinCall buf 24 3 "ic_populate_own_dynmap_key"
        buf.AddImm32(Reg.RSP, 16)
        emitWriteSlowReturnFromValSlot ()
    else
        buf.MovImm64(Reg.RAX, (uint64 Js.Runtime.Builtins.computedKeyWriteFlagAddr))
        buf.MovImm64(Reg.RCX, 1UL)
        buf.MovMemDisp8Reg(Reg.RAX, 0y, Reg.RCX)
        buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
        emitRootedRawBuiltinCall buf 24 3 namedSetBuiltin
        buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
        emitWriteSlowReturnFromValSlot ()

    let genericSetPos = buf.Position
    for p in genericSetPatches do patchRel32 buf p genericSetPos
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    // obj_set_by_val can collect (array growth, a new property): root the frame.
    // The expression's value is the assigned value, read back from its eval-stack
    // slot (a root, so current) rather than from the pushed argument.
    emitRootedRawBuiltinCall buf 24 3 byValSetBuiltin
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    emitWriteSlowReturnFromValSlot ()

    // --- TypeError path for undefined / null receivers (as in compilePropertyReadWord). ---
    let throwPos = buf.Position
    patchRel32 buf jeUndefinedReceiverPatch throwPos
    patchRel32 buf jeNullReceiverPatch throwPos
    if depth > 0 then
        buf.SubImm32(Reg.R13, 24)
    buf.XorRegReg(Reg.RCX, Reg.RCX)
    buf.MovImm64(Reg.RDX, Js.IR.LowCodeGen.typeErrorDiagPropHashAddr)
    buf.Emit(movMemReg Reg.RDX Reg.RCX)
    buf.MovImm64(Reg.RDX, Js.IR.LowCodeGen.typeErrorDiagCallSiteAddr)
    buf.Emit(movMemReg Reg.RDX Reg.RCX)
    buf.MovImm64(Reg.RDX, Js.IR.LowCodeGen.typeErrorDiagReasonAddr)
    buf.MovImm64(Reg.RCX, 6UL)
    buf.Emit(movMemReg Reg.RDX Reg.RCX)
    buf.MovImm64(Reg.RDX, Js.IR.LowCodeGen.typeErrorDiagAuxAddr)
    buf.Emit(movMemReg Reg.RDX Reg.RDI)
    buf.Push(Reg.RDI)
    buf.MovImm64(Reg.RAX, (uint64 (Js.IR.LowCodeGen.getTypeErrorThrow())))
    buf.Emit(X64.callReg Reg.RAX)
    buf.AddImm32(Reg.RSP, 8)
    if not voidResult then
        buf.MovImm64(Reg.RAX, (uint64 Js.Value.Tagged.jsUndefined))
        if depth = 0 then
            buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
        buf.AddImm32(Reg.R13, 8)
    buf.Ret()
    writePerfMappedBuffer jit "b4_compilePropertyWriteWordCore" buf

let private compilePropertyWriteWord (jit: JitCompiler) (strict: bool) =
    compilePropertyWriteWordCore jit false strict 0 false

let private compilePropertyWriteICWord (jit: JitCompiler) (strict: bool) =
    compilePropertyWriteWordCore jit true strict 0 false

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
    emitWordAllocationLimitCheck buf totalSize []
    buf.MovRegReg(Reg.RDX, Reg.R12)
    buf.MovRegReg(Reg.RAX, Reg.R12)
    buf.Emit(subRegReg Reg.RAX Reg.R14)                          // RAX = objOff
    buf.MovImm64(Reg.RCX, (uint64 objectHeader))
    buf.MovMemDisp32Reg32(Reg.RDX, 0, Reg.RCX)  // gc-store: fresh
    buf.MovImm64(Reg.RCX, (uint64 protoBaseShapeId))
    buf.MovMemDisp32Reg32(Reg.RDX, 4, Reg.RCX)  // gc-store: fresh
    // Props = objOff + 24
    buf.MovRegReg(Reg.RCX, Reg.RAX)
    buf.AddImm32(Reg.RCX, 24)
    buf.MovMemDisp32Reg32(Reg.RDX, 8, Reg.RCX)  // gc-store: fresh
    buf.XorRegReg(Reg.RCX, Reg.RCX)
    buf.MovMemDisp32Reg32(Reg.RDX, 12, Reg.RCX)               // DynMap = 0 // gc-store: fresh
    buf.MovMemDisp32Reg32(Reg.RDX, 16, Reg.RCX)               // Hidden = 0 // gc-store: fresh
    buf.MovImm64(Reg.RCX, (uint64 propsHeader))
    buf.MovMemDisp32Reg32(Reg.RDX, 24, Reg.RCX)               // props array header // gc-store: fresh
    buf.XorRegReg(Reg.RCX, Reg.RCX)
    for offset in 28 .. 4 .. (24 + propsBytes - 4) do
        buf.MovMemDisp32Reg32(Reg.RDX, offset, Reg.RCX)       // zero props slots // gc-store: fresh
    buf.MovRegMemDisp32(Reg.RCX, Reg.R14, objectProtoDisp)
    buf.CmpImm32(Reg.RCX, 0)
    buf.MovImm64(Reg.R11, (uint64 Js.Value.Tagged.jsNull))
    buf.Emit(X64.cmove Reg.RCX Reg.R11)
    buf.MovMemDisp32Reg32(Reg.RDX, 28, Reg.RCX)               // props[0] = proto // gc-store: fresh
    buf.AddImm32(Reg.R12, totalSize)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()
    writePerfMappedBuffer jit "b4_compileCreateObjectWord" buf

let private compileArrayFromStackWord (jit: JitCompiler) =
    // Input: R8 = count.
    let buf = CodeBuffer()

    // capacity = count == 0 ? 4 : count; arraySize = align8(8 + capacity * 4)
    buf.MovRegReg(Reg.R9, Reg.R8)
    buf.CmpImm32(Reg.R9, 0)
    let nonEmptyCapacityPatch = buf.Position
    buf.JneRel32(0)
    buf.MovImm64(Reg.R9, 4UL)
    patchRel32 buf (nonEmptyCapacityPatch + 2) buf.Position
    buf.MovRegReg(Reg.R15, Reg.R9)
    buf.ShlImm(Reg.R15, 2)
    buf.AddImm32(Reg.R15, 15)
    buf.Emit(andImm32 Reg.R15 -8)

    buf.MovRegReg(Reg.RDX, Reg.R12)
    buf.MovRegReg(Reg.RAX, Reg.R12)
    buf.AddRegReg(Reg.RAX, Reg.R15)
    buf.MovRegMemDisp32(Reg.RCX, Reg.R14, allocEndDisp)
    buf.CmpRegReg(Reg.RAX, Reg.RCX)
    buf.Emit(X64.jleRel32 0)
    let inlinePatch = buf.Position - 4

    // No room: collect (the elements are on the eval stack, hence roots), then
    // allocate from the new allocation pointer.
    emitWordAllocationSlowPath buf [ Reg.R8; Reg.R9; Reg.R15 ]
    emitAllocationHardLimitCheck buf Reg.R15 0
    buf.MovRegReg(Reg.RDX, Reg.R12)

    let inlinePos = buf.Position
    patchRel32 buf inlinePatch inlinePos
    buf.MovRegReg(Reg.RCX, Reg.R8)
    buf.ShlImm(Reg.RCX, 16)
    buf.OrImm32(Reg.RCX, 0x4204)
    buf.MovMemDisp32Reg32(Reg.RDX, 0, Reg.RCX)  // gc-store: fresh
    buf.MovRegReg(Reg.RCX, Reg.R9)
    buf.ShlImm(Reg.RCX, 3)
    buf.OrImm32(Reg.RCX, 1)
    buf.MovMemDisp32Reg32(Reg.RDX, 4, Reg.RCX)  // gc-store: fresh

    buf.MovRegReg(Reg.RAX, Reg.R8)
    buf.ShlImm(Reg.RAX, 3)
    buf.MovRegReg(Reg.R11, Reg.R13)
    buf.Emit(subRegReg Reg.R11 Reg.RAX)
    buf.XorRegReg(Reg.RCX, Reg.RCX)
    let loopPos = buf.Position
    buf.CmpRegReg(Reg.R8, Reg.RCX)
    buf.Emit(X64.jleRel32 0)
    let donePatch = buf.Position - 4
    buf.Emit(movReg32MemSibDisp8 Reg.RAX Reg.R11 Reg.RCX 8 0y)
    buf.Emit(movMemSibDisp8Reg32 Reg.RDX Reg.RCX 4 8y Reg.RAX)  // gc-store: fresh
    buf.AddImm32(Reg.RCX, 1)
    let backPatch = buf.Position
    buf.JmpRel32(0)
    patchRel32 buf (backPatch + 1) loopPos
    patchRel32 buf donePatch buf.Position

    buf.AddRegReg(Reg.R12, Reg.R15)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    buf.MovRegReg(Reg.RAX, Reg.RDX)
    buf.Emit(subRegReg Reg.RAX Reg.R14)
    buf.MovRegReg(Reg.RCX, Reg.R8)
    buf.ShlImm(Reg.RCX, 3)
    buf.Emit(subRegReg Reg.R13 Reg.RCX)

    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()
    writePerfMappedBuffer jit "b4_compileArrayFromStackWord" buf

let private compileCallFromStackWord (jit: JitCompiler) hasReceiver =
    // Input: R8 = actual JS argument count.
    let buf = CodeBuffer()
    buf.MovRegReg(Reg.RDI, Reg.R8)
    let fixedSlots = if hasReceiver then 2 else 1
    emitValueStackDepthCheckCountedSlots buf fixedSlots Reg.RDI

    // Keep the whole [fn, (this), args...] range published until the callee
    // returns. The adapter copies directly from its end into the incoming
    // JS argument area; even a collecting lazy entry sees the normal frame.
    emitPushValueStackRootFrame buf 0
    buf.MovRegReg(Reg.R9, Reg.R13)          // end of source arguments
    buf.MovRegReg(Reg.RAX, Reg.RDI)
    buf.ShlImm(Reg.RAX, 3)
    buf.Emit(subRegReg Reg.R13 Reg.RAX)
    buf.SubImm32(Reg.R13, (fixedSlots * 8)) // result replaces the callee
    buf.MovRegMemDisp8(Reg.R10, Reg.R13, 0y)     // fn
    if hasReceiver then buf.MovRegMemDisp8(Reg.RCX, Reg.R13, 8y)
    else buf.MovImm64(Reg.RCX, (uint64 Js.Value.Tagged.jsUndefined))
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    buf.Push(Reg.R13)                      // also aligns the call
    emitRawCall buf rootedStackCallEntry
    buf.Pop(Reg.R13)
    emitPopRootDescriptor buf
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()
    writePerfMappedBuffer jit (if hasReceiver then "b4_compileCallFromStackWord" else "b4_compileCallNoThisFromStackWord") buf

let private compileConstructNoThisFromStackWord (jit: JitCompiler) =
    // Input: R8 = actual JS argument count.
    let buf = CodeBuffer()
    emitValueStackDepthCheckCountedSlots buf 1 Reg.R8

    // Convert top N values into [newThis/proto/result][argsArray] above the ctor:
    // before: [ctor][arg0]...[argN-1]
    // after args build: [ctor][undefined][argsArray]
    buf.MovRegReg(Reg.R9, Reg.R8)
    buf.ShlImm(Reg.R9, 3)
    buf.MovRegReg(Reg.R11, Reg.R13)
    buf.Emit(subRegReg Reg.R11 Reg.R9)

    buf.MovRegReg(Reg.R9, Reg.R8)
    buf.ShlImm(Reg.R9, 2)
    buf.AddImm32(Reg.R9, 15)
    buf.Emit(andImm32 Reg.R9 -8)

    buf.MovRegReg(Reg.RDX, Reg.R12)
    buf.MovRegReg(Reg.RAX, Reg.R12)
    buf.AddRegReg(Reg.RAX, Reg.R9)
    buf.MovRegMemDisp32(Reg.RCX, Reg.R14, allocEndDisp)
    buf.CmpRegReg(Reg.RAX, Reg.RCX)
    buf.Emit(X64.jleRel32 0)
    let inlinePatch = buf.Position - 4

    // No room for the argument array: collect (callee, receiver and arguments are
    // on the eval stack, hence roots), then allocate from the new allocation pointer.
    emitWordAllocationSlowPath buf [ Reg.R8; Reg.R9; Reg.R11 ]
    emitAllocationHardLimitCheck buf Reg.R9 0
    buf.MovRegReg(Reg.RDX, Reg.R12)

    let inlinePos = buf.Position
    patchRel32 buf inlinePatch inlinePos
    buf.MovRegReg(Reg.RCX, Reg.R8)
    buf.ShlImm(Reg.RCX, 16)
    buf.OrImm32(Reg.RCX, 0x4204)
    buf.MovMemDisp32Reg32(Reg.RDX, 0, Reg.RCX)  // gc-store: fresh
    buf.XorRegReg(Reg.RCX, Reg.RCX)
    buf.MovMemDisp32Reg32(Reg.RDX, 4, Reg.RCX)  // gc-store: fresh

    buf.XorRegReg(Reg.RCX, Reg.RCX)
    let loopPos = buf.Position
    buf.CmpRegReg(Reg.R8, Reg.RCX)
    buf.Emit(X64.jleRel32 0)
    let donePatch = buf.Position - 4
    buf.Emit(movReg32MemSibDisp8 Reg.RAX Reg.R11 Reg.RCX 8 0y)
    buf.Emit(movMemSibDisp8Reg32 Reg.RDX Reg.RCX 4 8y Reg.RAX)  // gc-store: fresh
    buf.AddImm32(Reg.RCX, 1)
    let backPatch = buf.Position
    buf.JmpRel32(0)
    patchRel32 buf (backPatch + 1) loopPos
    patchRel32 buf donePatch buf.Position

    buf.AddRegReg(Reg.R12, Reg.R9)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    buf.Emit(subRegReg Reg.RDX Reg.R14)

    buf.MovImm64(Reg.RAX, (uint64 Js.Value.Tagged.jsUndefined))
    buf.MovMemDisp8Reg(Reg.R11, 0y, Reg.RAX)
    buf.MovMemDisp8Reg(Reg.R11, 8y, Reg.RDX)
    buf.MovRegReg(Reg.R13, Reg.R11)
    buf.AddImm32(Reg.R13, 16)

    // Construct through the shared runtime path so bound functions and
    // Reflect.construct use the same receiver/prototype semantics.
    buf.MovRegMemDisp8(Reg.RDI, Reg.R13, -24y) // ctor
    buf.MovRegMemDisp8(Reg.RSI, Reg.R13, -8y)  // argsArray
    buf.MovImm64(Reg.RDX, (uint64 Js.Value.Tagged.jsUndefined))
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitRootedRawBuiltinCall buf 0 3 "js_construct_apply"
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    buf.SubImm32(Reg.R13, 24)
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()
    writePerfMappedBuffer jit "b4_compileConstructNoThisFromStackWord" buf

let private compileObjectLiteralStaticWord (jit: JitCompiler) =
    // Input: R8 = descriptorAddr.
    let buf = CodeBuffer()
    let minPropsCapacity = 16
    let objectHeader = 2L ||| (0x42L <<< 8) ||| (4L <<< 16)
    let propsHeaderBase = 8L ||| (0x42L <<< 8)

    // cap = max(shape.SlotCount, 16); propsBytes = align8(4 + cap * 4)
    buf.Mov32RegMemDisp32(Reg.R9, Reg.R8, 4)
    buf.CmpImm32(Reg.R9, minPropsCapacity)
    buf.Emit(X64.jgeRel32 0)
    let capOkPatch = buf.Position - 4
    buf.MovImm64(Reg.R9, (uint64 minPropsCapacity))
    patchRel32 buf capOkPatch buf.Position
    buf.MovRegReg(Reg.R11, Reg.R9)
    buf.ShlImm(Reg.R11, 2)
    buf.AddImm32(Reg.R11, 11)
    buf.Emit(andImm32 Reg.R11 -8)

    // Room for the object (24) and its props array (R11)? The property values are
    // on the eval stack, hence roots; R8 (static shape record) and R9 are not heap values.
    buf.MovRegReg(Reg.RAX, Reg.R12)
    buf.AddRegReg(Reg.RAX, Reg.R11)
    buf.AddImm32(Reg.RAX, 24)
    buf.MovRegMemDisp32(Reg.RCX, Reg.R14, allocEndDisp)
    buf.CmpRegReg(Reg.RAX, Reg.RCX)
    buf.Emit(X64.jleRel32 0)
    let literalRoomPatch = buf.Position - 4
    emitWordAllocationSlowPath buf [ Reg.R8; Reg.R9; Reg.R11 ]
    emitAllocationHardLimitCheck buf Reg.R11 24
    patchRel32 buf literalRoomPatch buf.Position

    buf.MovRegReg(Reg.RDX, Reg.R12)
    buf.MovRegReg(Reg.RAX, Reg.R12)
    buf.Emit(subRegReg Reg.RAX Reg.R14)
    buf.MovImm64(Reg.RCX, (uint64 objectHeader))
    buf.MovMemDisp32Reg32(Reg.RDX, 0, Reg.RCX)  // gc-store: fresh
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R8, 0)
    buf.MovMemDisp32Reg32(Reg.RDX, 4, Reg.R11)  // gc-store: fresh
    buf.MovRegReg(Reg.RCX, Reg.RAX)
    buf.AddImm32(Reg.RCX, 24)
    buf.MovMemDisp32Reg32(Reg.RDX, 8, Reg.RCX)  // gc-store: fresh
    buf.XorRegReg(Reg.RCX, Reg.RCX)
    buf.MovMemDisp32Reg32(Reg.RDX, 12, Reg.RCX)  // gc-store: fresh
    buf.MovMemDisp32Reg32(Reg.RDX, 16, Reg.RCX)  // gc-store: fresh

    buf.MovRegReg(Reg.R10, Reg.RDX)
    buf.AddImm32(Reg.R10, 24)
    buf.MovRegReg(Reg.RCX, Reg.R9)
    buf.ShlImm(Reg.RCX, 16)
    buf.OrImm32(Reg.RCX, (int propsHeaderBase))
    buf.MovMemDisp32Reg32(Reg.R10, 0, Reg.RCX)  // gc-store: fresh

    // Initialize props slots to undefined.
    buf.XorRegReg(Reg.RCX, Reg.RCX)
    buf.MovImm64(Reg.R15, (uint64 Js.Value.Tagged.jsUndefined))
    let zeroLoopPos = buf.Position
    buf.CmpRegReg(Reg.R9, Reg.RCX)
    buf.Emit(X64.jleRel32 0)
    let zeroDonePatch = buf.Position - 4
    buf.Emit(movMemSibDisp8Reg32 Reg.R10 Reg.RCX 4 4y Reg.R15)  // gc-store: fresh
    buf.AddImm32(Reg.RCX, 1)
    let zeroBackPatch = buf.Position
    buf.JmpRel32(0)
    patchRel32 buf (zeroBackPatch + 1) zeroLoopPos
    patchRel32 buf zeroDonePatch buf.Position

    buf.MovRegMemDisp32(Reg.RCX, Reg.R14, objectProtoDisp)
    buf.CmpImm32(Reg.RCX, 0)
    buf.MovImm64(Reg.R15, (uint64 Js.Value.Tagged.jsNull))
    buf.Emit(X64.cmove Reg.RCX Reg.R15)
    buf.MovMemDisp32Reg32(Reg.R10, 4, Reg.RCX)  // gc-store: fresh

    buf.Mov32RegMemDisp32(Reg.R15, Reg.R8, 8)
    buf.MovRegReg(Reg.RSI, Reg.R13)
    buf.MovRegReg(Reg.RAX, Reg.R15)
    buf.ShlImm(Reg.RAX, 3)
    buf.Emit(subRegReg Reg.RSI Reg.RAX)
    buf.XorRegReg(Reg.RCX, Reg.RCX)
    let fillLoopPos = buf.Position
    buf.CmpRegReg(Reg.R15, Reg.RCX)
    buf.Emit(X64.jleRel32 0)
    let fillDonePatch = buf.Position - 4
    buf.Emit(movReg32MemSibDisp8 Reg.RAX Reg.R8 Reg.RCX 4 16y)
    buf.Emit(movReg32MemSibDisp8 Reg.RDI Reg.RSI Reg.RCX 8 0y)
    buf.Emit(movMemSibDisp8Reg32 Reg.R10 Reg.RAX 4 4y Reg.RDI)  // gc-store: fresh
    buf.AddImm32(Reg.RCX, 1)
    let fillBackPatch = buf.Position
    buf.JmpRel32(0)
    patchRel32 buf (fillBackPatch + 1) fillLoopPos
    patchRel32 buf fillDonePatch buf.Position

    buf.MovRegReg(Reg.R11, Reg.R9)
    buf.ShlImm(Reg.R11, 2)
    buf.AddImm32(Reg.R11, 11)
    buf.Emit(andImm32 Reg.R11 -8)
    buf.AddImm32(Reg.R11, 24)
    buf.AddRegReg(Reg.R12, Reg.R11)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    buf.MovRegReg(Reg.RAX, Reg.RDX)
    buf.Emit(subRegReg Reg.RAX Reg.R14)
    buf.MovRegReg(Reg.RCX, Reg.R15)
    buf.ShlImm(Reg.RCX, 3)
    buf.Emit(subRegReg Reg.R13 Reg.RCX)
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()
    writePerfMappedBuffer jit "b4_compileObjectLiteralStaticWord" buf

let private compileThrowWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.SubImm32(Reg.R13, 8)
    buf.MovRegMemDisp8(Reg.RAX, Reg.R13, 0y)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    buf.MovRegMemDisp32(Reg.RDX, Reg.R14, exceptionHandlerChainDisp)
    buf.TestRegReg(Reg.RDX, Reg.RDX)
    buf.JeRel32(0)
    let jeUncaughtPatch = buf.Position - 4
    buf.MovRegMemDisp8(Reg.R8, Reg.RDX, 8y)
    buf.Emit(movRegMem Reg.R9 Reg.RDX)
    buf.MovMemDisp32Reg(Reg.R14, exceptionHandlerChainDisp, Reg.R9)
    buf.MovRegMemDisp8(Reg.R9, Reg.RDX, 24y)
    buf.MovMemDisp32Reg(Reg.R14, gcRootSpillBaseDisp, Reg.R9)
    buf.TestRegReg(Reg.R9, Reg.R9)
    let jeNoRootFramePatch = buf.Position
    buf.JeRel32(0)
    buf.MovRegMemDisp8(Reg.R9, Reg.R9, 8y)
    let jmpRootCountDonePatch = buf.Position
    buf.JmpRel32(0)
    let noRootFramePos = buf.Position
    patchRel32 buf (jeNoRootFramePatch + 2) noRootFramePos
    buf.XorRegReg(Reg.R9, Reg.R9)
    let rootCountDonePos = buf.Position
    patchRel32 buf (jmpRootCountDonePatch + 1) rootCountDonePos
    buf.MovMemDisp32Reg(Reg.R14, gcRootSpillCountDisp, Reg.R9)
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    buf.MovRegMemDisp8(Reg.RBP, Reg.RDX, 16y)
    // R13 / R15 as a baseline catch frame saved them. R14 (heap and context base, pinned) is
    // the same in every frame of the chain and is NOT reloaded: the handler may be a LowCodeGen
    // catch frame (an F# `try` around a call of JS code, QuoteLang), whose frame is three words
    // and a bookmark (JitConvention.CatchFrame), with a root frame where this one has R14.
    buf.MovRegMemDisp8(Reg.R13, Reg.RDX, 32y)
    buf.MovRegMemDisp8(Reg.R15, Reg.RDX, 48y)
    // The thrown value also in the context: a LowCodeGen handler reads it from there (a
    // baseline one takes RAX, and its restore stub clears the slot).
    buf.MovMemDisp32Reg(Reg.R14, exceptionValueDisp, Reg.RAX)
    buf.MovRegReg(Reg.RSP, Reg.RDX)
    buf.Emit(jmpReg Reg.R8)
    let uncaughtPos = buf.Position
    patchRel32 buf jeUncaughtPatch uncaughtPos
    buf.MovMemDisp32Reg(Reg.R14, exceptionValueDisp, Reg.RAX)
    buf.MovRegMemDisp32(Reg.RDI, Reg.R14, entryRBPDisp)
    buf.TestRegReg(Reg.RDI, Reg.RDI)
    buf.JeRel32(0)
    let jeFallbackPatch = buf.Position - 4
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    buf.MovRegMemDisp8(Reg.R15, Reg.RDI, -32y)
    buf.MovRegMemDisp8(Reg.R14, Reg.RDI, -24y)
    buf.MovRegMemDisp8(Reg.R13, Reg.RDI, -16y)
    buf.MovRegMemDisp8(Reg.R12, Reg.RDI, -8y)
    buf.MovRegReg(Reg.RSP, Reg.RDI)
    buf.Pop(Reg.RBP)
    buf.Ret()
    let fallbackPos = buf.Position
    patchRel32 buf jeFallbackPatch fallbackPos
    buf.MovImm64(Reg.RAX, (uint64 Js.Value.Tagged.jsUndefined))
    buf.Ret()
    writePerfMappedBuffer jit "b4_compileThrowWord" buf

/// A one-argument builtin called by address: (a -- result). `fastPath`, when given,
/// runs first with the operand in RDI: it leaves the result in RAX, or branches to the
/// slow-path patches it records (RDI intact), which call the builtin.
let private compileUnaryBuiltinWordWith (jit: JitCompiler) (builtinName: string) fastPath =
    let buf = CodeBuffer()
    buf.SubImm32(Reg.R13, 8)
    buf.MovRegMemDisp8(Reg.RDI, Reg.R13, 0y)
    match fastPath with
    | Some (emitFastPath: CodeBuffer -> (int -> unit) -> unit) ->
        let slowPatches = System.Collections.Generic.List<int>()
        emitFastPath buf slowPatches.Add
        buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
        buf.AddImm32(Reg.R13, 8)
        buf.Ret()
        let slowPos = buf.Position
        for p in slowPatches do patchRel32 buf p slowPos
    | None -> ()
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    if builtinCallNeedsRootFrame builtinName then
        emitRootedRawBuiltinCall buf 8 1 builtinName
    else
        buf.SubImm32(Reg.RSP, 8)
        buf.Push(Reg.R13)
        buf.Push(Reg.RDI)
        emitRawCall buf builtinName
        buf.Emit(X64.truncate32 Reg.RAX)
        buf.AddImm32(Reg.RSP, 8)
        buf.Pop(Reg.R13)
        buf.AddImm32(Reg.RSP, 8)
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()
    writePerfMappedBuffer jit "b4_compileUnaryBuiltinWord" buf

let private compileUnaryBuiltinWord (jit: JitCompiler) (builtinName: string) =
    compileUnaryBuiltinWordWith jit builtinName None

let private compileNullaryBuiltinWord (jit: JitCompiler) (builtinName: string) =
    let buf = CodeBuffer()
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    if builtinCallNeedsRootFrame builtinName then
        emitRootedRawBuiltinCall buf 0 0 builtinName
    else
        buf.Push(Reg.R13)
        emitRawCall buf builtinName
        buf.Emit(X64.truncate32 Reg.RAX)
        buf.Pop(Reg.R13)
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()
    writePerfMappedBuffer jit "b4_compileNullaryBuiltinWord" buf

let private compileBinaryBuiltinWord (jit: JitCompiler) (builtinName: string) (invertBool: bool) (swapOperands: bool) =
    let buf = CodeBuffer()
    buf.SubImm32(Reg.R13, 16)
    if swapOperands then
        buf.MovRegMemDisp8(Reg.RDI, Reg.R13, 8y)
        buf.MovRegMemDisp8(Reg.RSI, Reg.R13, 0y)
    else
        buf.MovRegMemDisp8(Reg.RDI, Reg.R13, 0y)
        buf.MovRegMemDisp8(Reg.RSI, Reg.R13, 8y)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    if builtinCallNeedsRootFrame builtinName then
        emitRootedRawBuiltinCall buf 16 2 builtinName
    else
        buf.Push(Reg.R13)
        buf.Push(Reg.RSI)
        buf.Push(Reg.RDI)
        emitRawCall buf builtinName
        buf.Emit(X64.truncate32 Reg.RAX)
        buf.AddImm32(Reg.RSP, 16)
        buf.Pop(Reg.R13)
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    if invertBool then
        buf.CmpImm32(Reg.RAX, (int32 (Js.Value.Tagged.mkBool true)))
        buf.MovImm64(Reg.RAX, (uint64 (Js.Value.Tagged.mkBool true)))
        buf.MovImm64(Reg.RDX, (uint64 (Js.Value.Tagged.mkBool false)))
        buf.Emit(X64.cmove Reg.RAX Reg.RDX)
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()
    writePerfMappedBuffer jit "b4_compileBinaryBuiltinWord" buf

/// Three- and four-argument stack builtin calls always publish a root frame.
let private compileMultiArgBuiltinWord (jit: JitCompiler) (builtinName: string) arity =
    let buf = CodeBuffer()
    buf.SubImm32(Reg.R13, (8 * arity))
    buf.MovRegMemDisp8(Reg.RDI, Reg.R13, 0y)
    buf.MovRegMemDisp8(Reg.RSI, Reg.R13, 8y)
    buf.MovRegMemDisp8(Reg.RDX, Reg.R13, 16y)
    if arity = 4 then buf.MovRegMemDisp8(Reg.RCX, Reg.R13, 24y)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitRootedRawBuiltinCall buf (8 * arity) arity builtinName
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()
    writePerfMappedBuffer jit "b4_compileMultiArgBuiltinWord" buf

/// The stack-cache form of compileUnaryBuiltinWordWith. A fast path must leave RDX
/// (the cached second slot) and RDI alone.
let private compileUnaryBuiltinCachedWordWith (jit: JitCompiler) (builtinName: string) depth fastPath =
    let depth = min 2 (max 0 depth)
    let buf = CodeBuffer()
    if depth >= 2 then
        buf.MovMemDisp8Reg(Reg.R13, -16y, Reg.RDX)
    if depth >= 1 then
        buf.MovMemDisp8Reg(Reg.R13, -8y, Reg.RAX)
        buf.MovRegReg(Reg.RDI, Reg.RAX)
    else
        buf.MovRegMemDisp8(Reg.RDI, Reg.R13, -8y)
    match fastPath with
    | Some (emitFastPath: CodeBuffer -> (int -> unit) -> unit) ->
        let slowPatches = System.Collections.Generic.List<int>()
        emitFastPath buf slowPatches.Add
        buf.Ret()
        let slowPos = buf.Position
        for p in slowPatches do patchRel32 buf p slowPos
    | None -> ()
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    if builtinCallNeedsRootFrame builtinName then
        emitRootedRawBuiltinCall buf 0 1 builtinName
    else
        buf.SubImm32(Reg.RSP, 8)
        buf.Push(Reg.R13)
        buf.Push(Reg.RDI)
        emitRawCall buf builtinName
        buf.Emit(X64.truncate32 Reg.RAX)
        buf.AddImm32(Reg.RSP, 8)
        buf.Pop(Reg.R13)
        buf.AddImm32(Reg.RSP, 8)
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    if depth >= 2 then
        buf.MovRegMemDisp8(Reg.RDX, Reg.R13, -16y)
    buf.Ret()
    writePerfMappedBuffer jit "b4_compileUnaryBuiltinCachedWord" buf

let private compileUnaryBuiltinCachedWord (jit: JitCompiler) (builtinName: string) depth =
    compileUnaryBuiltinCachedWordWith jit builtinName depth None

let private compileBinaryBuiltinCachedWord (jit: JitCompiler) (builtinName: string) (invertBool: bool) (swapOperands: bool) depth =
    let depth = min 2 (max 0 depth)
    let buf = CodeBuffer()
    if depth >= 2 then
        buf.MovMemDisp8Reg(Reg.R13, -16y, Reg.RDX)
        buf.MovMemDisp8Reg(Reg.R13, -8y, Reg.RAX)
    elif depth >= 1 then
        buf.MovMemDisp8Reg(Reg.R13, -8y, Reg.RAX)

    match depth, swapOperands with
    | d, false when d >= 2 ->
        buf.MovRegReg(Reg.RDI, Reg.RDX)
        buf.MovRegReg(Reg.RSI, Reg.RAX)
    | 1, false ->
        buf.MovRegMemDisp8(Reg.RDI, Reg.R13, -16y)
        buf.MovRegReg(Reg.RSI, Reg.RAX)
    | _, false ->
        buf.MovRegMemDisp8(Reg.RDI, Reg.R13, -16y)
        buf.MovRegMemDisp8(Reg.RSI, Reg.R13, -8y)
    | d, true when d >= 2 ->
        buf.MovRegReg(Reg.RDI, Reg.RAX)
        buf.MovRegReg(Reg.RSI, Reg.RDX)
    | 1, true ->
        buf.MovRegReg(Reg.RDI, Reg.RAX)
        buf.MovRegMemDisp8(Reg.RSI, Reg.R13, -16y)
    | _, true ->
        buf.MovRegMemDisp8(Reg.RDI, Reg.R13, -8y)
        buf.MovRegMemDisp8(Reg.RSI, Reg.R13, -16y)

    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    if builtinCallNeedsRootFrame builtinName then
        emitRootedRawBuiltinCall buf 0 2 builtinName
    else
        buf.Push(Reg.R13)
        buf.Push(Reg.RSI)
        buf.Push(Reg.RDI)
        emitRawCall buf builtinName
        buf.Emit(X64.truncate32 Reg.RAX)
        buf.AddImm32(Reg.RSP, 16)
        buf.Pop(Reg.R13)
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    if invertBool then
        buf.CmpImm32(Reg.RAX, (int32 (Js.Value.Tagged.mkBool true)))
        buf.MovImm64(Reg.RAX, (uint64 (Js.Value.Tagged.mkBool true)))
        buf.MovImm64(Reg.RDX, (uint64 (Js.Value.Tagged.mkBool false)))
        buf.Emit(X64.cmove Reg.RAX Reg.RDX)
    buf.SubImm32(Reg.R13, 8)
    buf.Ret()
    writePerfMappedBuffer jit "b4_compileBinaryBuiltinCachedWord" buf

let private emitTypeofCodeReturn (buf: CodeBuffer) (donePatches: ResizeArray<int>) code =
    buf.MovImm32(Reg.RAX, (uint32 code))
    buf.JmpRel32(0)
    donePatches.Add(buf.Position - 4)

let private emitTypeofCodeFromRdi (buf: CodeBuffer) =
    let donePatches = ResizeArray<int>()
    buf.Emit(X64.truncate32 Reg.RDI)
    buf.XorRegReg(Reg.RAX, Reg.RAX) // default: "undefined"
    buf.MovRegReg(Reg.RCX, Reg.RDI)
    buf.Emit(andImm32 Reg.RCX 7)

    buf.CmpImm32(Reg.RCX, 1)
    buf.JneRel32(0)
    let notSmiPatch = buf.Position - 4
    emitTypeofCodeReturn buf donePatches typeofNumberCode

    patchRel32 buf notSmiPatch buf.Position
    buf.CmpImm32(Reg.RCX, 2)
    buf.JneRel32(0)
    let notNullPatch = buf.Position - 4
    emitTypeofCodeReturn buf donePatches typeofObjectCode

    patchRel32 buf notNullPatch buf.Position
    buf.CmpImm32(Reg.RCX, 3)
    buf.JeRel32(0)
    donePatches.Add(buf.Position - 4)

    buf.CmpImm32(Reg.RCX, 4)
    buf.JeRel32(0)
    let falseBoolPatch = buf.Position - 4
    buf.CmpImm32(Reg.RCX, 5)
    buf.JneRel32(0)
    let notBoolPatch = buf.Position - 4
    patchRel32 buf falseBoolPatch buf.Position
    emitTypeofCodeReturn buf donePatches typeofBooleanCode

    patchRel32 buf notBoolPatch buf.Position
    buf.CmpImm32(Reg.RCX, 6)
    buf.JneRel32(0)
    let notImmediateSymbolPatch = buf.Position - 4
    emitTypeofCodeReturn buf donePatches typeofSymbolCode

    patchRel32 buf notImmediateSymbolPatch buf.Position
    buf.CmpImm32(Reg.RCX, 0)
    buf.JneRel32(0)
    donePatches.Add(buf.Position - 4)
    buf.TestRegReg(Reg.RDI, Reg.RDI)
    buf.JeRel32(0)
    donePatches.Add(buf.Position - 4)

    buf.MovRegReg(Reg.R8, Reg.RDI)
    buf.AddRegReg(Reg.R8, Reg.R14)
    let heapLoopPos = buf.Position
    buf.Mov32RegMemDisp32(Reg.RCX, Reg.R8, 0)
    buf.Emit(andImm32 Reg.RCX 0xFF)
    buf.CmpImm32(Reg.RCX, 7)
    buf.JneRel32(0)
    let heapResolvedPatch = buf.Position - 4
    buf.Mov32RegMemDisp32(Reg.R8, Reg.R8, 4)
    buf.AddRegReg(Reg.R8, Reg.R14)
    buf.JmpRel32(0)
    patchRel32 buf (buf.Position - 4) heapLoopPos

    patchRel32 buf heapResolvedPatch buf.Position
    buf.CmpImm32(Reg.RCX, 0)
    buf.JneRel32(0)
    let heapNotNumberPatch = buf.Position - 4
    emitTypeofCodeReturn buf donePatches typeofNumberCode

    patchRel32 buf heapNotNumberPatch buf.Position
    buf.CmpImm32(Reg.RCX, 1)
    buf.JneRel32(0)
    let heapNotStringPatch = buf.Position - 4
    emitTypeofCodeReturn buf donePatches typeofStringCode

    patchRel32 buf heapNotStringPatch buf.Position
    buf.CmpImm32(Reg.RCX, 3)
    buf.JneRel32(0)
    let heapNotFunctionPatch = buf.Position - 4
    emitTypeofCodeReturn buf donePatches typeofFunctionCode

    patchRel32 buf heapNotFunctionPatch buf.Position
    buf.CmpImm32(Reg.RCX, 5)
    buf.JneRel32(0)
    let heapNotSymbolPatch = buf.Position - 4
    emitTypeofCodeReturn buf donePatches typeofSymbolCode
    patchRel32 buf heapNotSymbolPatch buf.Position
    // A Proxy has object storage but is callable when its target is callable.
    buf.CmpImm32(Reg.RCX, 2)
    buf.JneRel32(0)
    let heapNotObjectPatch = buf.Position - 4
    buf.Mov32RegMemDisp32(Reg.RCX, Reg.R8, 4)
    buf.CmpImm32(Reg.RCX, (int Js.Object.Shape.registry.ProxyShape.Id))
    buf.JneRel32(0)
    let notProxyPatch = buf.Position - 4
    buf.Mov32RegMemDisp32(Reg.R8, Reg.R8, 12)
    buf.AddRegReg(Reg.R8, Reg.R14)
    buf.JmpRel32(0)
    patchRel32 buf (buf.Position - 4) heapLoopPos
    patchRel32 buf notProxyPatch buf.Position
    patchRel32 buf heapNotObjectPatch buf.Position

    buf.MovImm32(Reg.RAX, (uint32 typeofObjectCode))

    let donePos = buf.Position
    for patch in donePatches do
        patchRel32 buf patch donePos

let private emitTypeofCompareFromRdi (buf: CodeBuffer) expectedCode invertBool =
    emitTypeofCodeFromRdi buf
    buf.CmpImm32(Reg.RAX, expectedCode)
    buf.MovImm32(Reg.RAX, 0u)
    buf.Emit((if invertBool then setne else sete) Reg.RAX)
    buf.OrImm32(Reg.RAX, 4)

let private compileTypeofCompareWord (jit: JitCompiler) expectedCode invertBool =
    let buf = CodeBuffer()
    buf.SubImm32(Reg.R13, 8)
    buf.MovRegMemDisp8(Reg.RDI, Reg.R13, 0y)
    emitTypeofCompareFromRdi buf expectedCode invertBool
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()
    writePerfMappedBuffer jit "b4_compileTypeofCompareWord" buf

let private compileTypeofCompareCachedWord (jit: JitCompiler) expectedCode invertBool depth =
    let depth = min 2 (max 0 depth)
    let buf = CodeBuffer()
    if depth >= 1 then
        buf.MovRegReg(Reg.RDI, Reg.RAX)
    else
        buf.MovRegMemDisp8(Reg.RDI, Reg.R13, -8y)
    emitTypeofCompareFromRdi buf expectedCode invertBool
    buf.Ret()
    writePerfMappedBuffer jit "b4_compileTypeofCompareCachedWord" buf

let private compileTypeofWord (jit: JitCompiler) =
    compileUnaryBuiltinWord jit "js_typeof"

let private compilePushNumberWord (jit: JitCompiler) =
    // Input: RDI = IEEE-754 f64 bits (already known non-Smi float constant).
    let buf = CodeBuffer()
    // Fast path: bump-allocate 16-byte HeapNumber directly if R12 + 16 <= allocEnd.
    buf.MovRegReg(Reg.RAX, Reg.R12)
    buf.Emit(X64.addImmBest Reg.RAX 16)
    buf.MovRegMemDisp32(Reg.RCX, Reg.R14, allocEndDisp)
    buf.CmpRegReg(Reg.RAX, Reg.RCX)
    buf.Emit([| 0x0Fuy; 0x8Fuy; 0uy; 0uy; 0uy; 0uy |])  // jg rel32 slow
    let jgSlow = buf.Position - 4
    buf.MovRegReg(Reg.RAX, Reg.R12)
    buf.Emit(subRegReg Reg.RAX Reg.R14)
    buf.MovImm32(Reg.RCX, 0x4200u)
    buf.MovMemDisp32Reg32(Reg.R12, 0, Reg.RCX)  // gc-store: fresh
    buf.MovMemDisp32Reg(Reg.R12, 4, Reg.RDI)    // gc-store: fresh
    buf.Emit(X64.addImmBest Reg.R12 16)
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()
    patchRel32 buf jgSlow buf.Position
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    // num_from_f64_bits allocates a heap number, so it can collect: root the frame.
    emitRootedRawBuiltinCall buf 0 1 "num_from_f64_bits"
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()
    writePerfMappedBuffer jit "b4_compilePushNumberWord" buf

/// Operand-tag check for Smi+Smi binops.  Branches to slowLabel hooks if
/// either RDI or RSI is not a Smi (low 3 bits != 001).
let private emitSmiSmiTagCheck (buf: CodeBuffer) (recordSlowPatch: int -> unit) =
    buf.MovRegReg(Reg.RAX, Reg.RDI)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.CmpImm32(Reg.RAX, 1)
    buf.JneRel32(0); recordSlowPatch (buf.Position - 4)
    buf.MovRegReg(Reg.RAX, Reg.RSI)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.CmpImm32(Reg.RAX, 1)
    buf.JneRel32(0); recordSlowPatch (buf.Position - 4)

/// Emit a Smi+Smi fast path for `+`. Operands in RDI and RSI (left intact on miss);
/// result in RAX on success. On miss branches to slowLabel.
let private emitSmiSmiAddFastPath (buf: CodeBuffer) (recordSlowPatch: int -> unit) =
    emitSmiSmiTagCheck buf recordSlowPatch
    buf.MovRegReg(Reg.RCX, Reg.RDI)
    buf.Emit(X64.subImmBest Reg.RCX 1)
    buf.Emit(X64.addRegReg32 Reg.RCX Reg.RSI)
    buf.Emit(X64.joRel32 0); recordSlowPatch (buf.Position - 4)
    buf.MovRegReg(Reg.RAX, Reg.RCX)
    buf.Emit(X64.movsxd Reg.RAX)

/// Emit a Smi-Smi fast path for `-`. Operands in RDI and RSI (left intact on miss); result in RAX.
let private emitSmiSmiSubFastPath (buf: CodeBuffer) (recordSlowPatch: int -> unit) =
    emitSmiSmiTagCheck buf recordSlowPatch
    buf.MovRegReg(Reg.RCX, Reg.RDI)
    buf.Emit(subRegReg32 Reg.RCX Reg.RSI)
    buf.Emit(X64.joRel32 0); recordSlowPatch (buf.Position - 4)
    buf.Emit(X64.orImmBest Reg.RCX 1)
    buf.MovRegReg(Reg.RAX, Reg.RCX)
    buf.Emit(X64.movsxd Reg.RAX)

/// Convert Smi or non-forwarded HeapNumber in `srcReg` (`RDI` or `RSI`, left intact) into `xmm`.
/// Clobbers `RAX` and `RCX`. Any other tag/forwarding marker jumps to `recordSlowPatch`.
let private emitLoadValueAsXmm (buf: CodeBuffer) (srcReg: Reg) (xmm: Xmm) (recordSlowPatch: int -> unit) =
    buf.MovRegReg(Reg.RAX, srcReg)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.Emit(X64.cmpImmBest Reg.RAX 1)
    buf.JneRel32(0)
    let jneNotSmi = buf.Position - 4
    buf.MovRegReg(Reg.RCX, srcReg)
    buf.Emit(X64.movsxd Reg.RCX)
    buf.Emit(X64.sarImm Reg.RCX 3)
    buf.Emit(cvtsi2sdXmmReg xmm Reg.RCX)
    buf.JmpRel32(0)
    let jmpLoaded = buf.Position - 4
    patchRel32 buf jneNotSmi buf.Position
    buf.TestRegReg(Reg.RAX, Reg.RAX)
    buf.JneRel32(0); recordSlowPatch (buf.Position - 4)
    buf.MovRegReg(Reg.RCX, srcReg)
    buf.Emit(X64.truncate32 Reg.RCX)
    buf.TestRegReg(Reg.RCX, Reg.RCX)
    buf.JeRel32(0); recordSlowPatch (buf.Position - 4)
    buf.AddRegReg(Reg.RCX, Reg.R14)
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.RCX, 0)
    buf.Emit(andImm32 Reg.RAX 0xFF)
    buf.TestRegReg(Reg.RAX, Reg.RAX)
    buf.JneRel32(0); recordSlowPatch (buf.Position - 4)
    buf.Emit(movsdXmmMemDisp8 xmm Reg.RCX 4y)
    patchRel32 buf jmpLoaded buf.Position

/// SSE2 float64 binary operation fast path for `(Smi|HeapNumber, Smi|HeapNumber)` in `RDI, RSI`.
/// Leaves result in `RAX` (canonical Smi when exact integer in int29 range, else 16-byte HeapNumber).
let private emitFloatBinaryFastPath (buf: CodeBuffer) (sseOp: Xmm -> Xmm -> byte[]) (recordSlowPatch: int -> unit) =
    emitLoadValueAsXmm buf Reg.RDI Xmm.Xmm0 recordSlowPatch
    emitLoadValueAsXmm buf Reg.RSI Xmm.Xmm1 recordSlowPatch
    buf.Emit(sseOp Xmm.Xmm0 Xmm.Xmm1)
    let allocPatches = ResizeArray<int>()
    buf.Emit(cvttsd2siRegXmm Reg.RCX Xmm.Xmm0)
    buf.Emit(cvtsi2sdXmmReg Xmm.Xmm1 Reg.RCX)
    buf.Emit(ucomisd Xmm.Xmm0 Xmm.Xmm1)
    buf.Emit([| 0x0Fuy; 0x8Auy; 0uy; 0uy; 0uy; 0uy |]) // jp rel32 alloc (NaN/Inf)
    allocPatches.Add(buf.Position - 4)
    buf.JneRel32(0)
    allocPatches.Add(buf.Position - 4)
    // Preserve -0.0 as HeapNumber rather than canonicalizing to Smi 0.
    buf.TestRegReg(Reg.RCX, Reg.RCX)
    buf.JneRel32(0)
    let jneNonZero = buf.Position - 4
    buf.Emit(movqRegXmm Reg.RAX Xmm.Xmm0)
    buf.TestRegReg(Reg.RAX, Reg.RAX)
    buf.Emit([| 0x0Fuy; 0x88uy; 0uy; 0uy; 0uy; 0uy |]) // js rel32 alloc
    allocPatches.Add(buf.Position - 4)
    patchRel32 buf jneNonZero buf.Position
    buf.CmpImm32(Reg.RCX, 0x10000000)
    buf.Emit(X64.jgeRel32 0)
    allocPatches.Add(buf.Position - 4)
    buf.CmpImm32(Reg.RCX, -0x10000000)
    buf.Emit(X64.jlRel32 0)
    allocPatches.Add(buf.Position - 4)
    buf.MovRegReg(Reg.RAX, Reg.RCX)
    buf.ShlImm(Reg.RAX, 3)
    buf.Emit(X64.orImmBest Reg.RAX 1)
    buf.Emit(X64.movsxd Reg.RAX)
    buf.JmpRel32(0)
    let jmpDone = buf.Position - 4

    let allocPos = buf.Position
    for p in allocPatches do patchRel32 buf p allocPos
    buf.MovRegReg(Reg.RAX, Reg.R12)
    buf.Emit(X64.addImmBest Reg.RAX 16)
    buf.MovRegMemDisp32(Reg.RCX, Reg.R14, allocEndDisp)
    buf.CmpRegReg(Reg.RAX, Reg.RCX)
    buf.Emit([| 0x0Fuy; 0x8Fuy; 0uy; 0uy; 0uy; 0uy |]) // jg rel32 slow
    recordSlowPatch (buf.Position - 4)
    buf.MovRegReg(Reg.RAX, Reg.R12)
    buf.Emit(subRegReg Reg.RAX Reg.R14)
    buf.MovImm32(Reg.RCX, 0x4200u)
    buf.MovMemDisp32Reg32(Reg.R12, 0, Reg.RCX)  // gc-store: fresh
    buf.Emit(movqRegXmm Reg.RCX Xmm.Xmm0)
    buf.MovMemDisp32Reg(Reg.R12, 4, Reg.RCX)    // gc-store: fresh
    buf.Emit(X64.addImmBest Reg.R12 16)
    patchRel32 buf jmpDone buf.Position

let private emitSmiAndFloatBinaryFastPath
    (emitSmi: CodeBuffer -> (int -> unit) -> unit)
    (sseOp: Xmm -> Xmm -> byte[])
    (buf: CodeBuffer)
    (recordSlowPatch: int -> unit) =
    let smiMiss = ResizeArray<int>()
    emitSmi buf smiMiss.Add
    buf.JmpRel32(0)
    let jmpDone = buf.Position - 4
    let floatPos = buf.Position
    for p in smiMiss do patchRel32 buf p floatPos
    emitFloatBinaryFastPath buf sseOp recordSlowPatch
    patchRel32 buf jmpDone buf.Position

/// Emit the Smi fast path of unary `-`. Operand in RDI (left intact), result in RAX.
/// x = v<<3 | 1, so -x tagged is (-v)<<3 | 1 = 2 - x. Smi 0 (whose negation is the
/// heap number -0) and the smallest Smi (2 - x overflows) take the slow path.
let private emitSmiNegFastPath (buf: CodeBuffer) (recordSlowPatch: int -> unit) =
    buf.MovRegReg(Reg.RAX, Reg.RDI)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.CmpImm32(Reg.RAX, 1)
    buf.JneRel32(0); recordSlowPatch (buf.Position - 4)
    buf.MovRegReg(Reg.RAX, Reg.RDI)
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.CmpImm32(Reg.RAX, (int32 (Js.Value.Tagged.mkSmi 0)))
    buf.JeRel32(0); recordSlowPatch (buf.Position - 4)
    buf.MovImm32(Reg.RAX, 2u)
    buf.Emit(subRegReg32 Reg.RAX Reg.RDI)
    buf.Emit(X64.joRel32 0); recordSlowPatch (buf.Position - 4)
    buf.Emit(X64.movsxd Reg.RAX)

/// `++` / `--` of a Smi (js_increment / js_decrement): the tagged value plus or minus
/// one Smi step in 32 bits; not a Smi or an overflow is the builtin.
let private emitSmiStepFastPath (step: int) (buf: CodeBuffer) (recordSlowPatch: int -> unit) =
    buf.MovRegReg(Reg.RAX, Reg.RDI)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.CmpImm32(Reg.RAX, 1)
    buf.JneRel32(0); recordSlowPatch (buf.Position - 4)
    buf.MovRegReg(Reg.RAX, Reg.RDI)
    buf.Emit(X64.addImm32_32 Reg.RAX (step <<< 3))
    buf.Emit(X64.joRel32 0); recordSlowPatch (buf.Position - 4)
    buf.Emit(X64.movsxd Reg.RAX)

/// Emit a Smi-Smi fast path for a signed comparison.  Both operands must be
/// Smi; the result is jsTrue/jsFalse based on `setccByte(rdi cmp rsi)`.
let private emitSmiSmiCompareFastPath
    (setccByte: Reg -> byte[])
    (buf: CodeBuffer)
    (recordSlowPatch: int -> unit) =
    emitSmiSmiTagCheck buf recordSlowPatch
    buf.XorRegReg(Reg.RAX, Reg.RAX)
    buf.Emit(X64.cmpRegReg32 Reg.RDI Reg.RSI)
    buf.Emit(setccByte Reg.RAX)
    // OR rax, 4 -> jsFalse (4) when al was 0, jsTrue (5) when al was 1.
    buf.OrImm32(Reg.RAX, 4)

/// Fast path for `<` and `<=` on (Smi, Smi), (String, String), and (Smi|HeapNumber, Smi|HeapNumber).
/// Operands arrive in RDI and RSI; result in RAX (jsTrue=5 / jsFalse=4). Clobbers RAX, RCX, RDX, R8, Xmm0, Xmm1.
let private emitRelLtOrLeFastPath (isLe: bool) (buf: CodeBuffer) (recordSlowPatch: int -> unit) =
    let notBothSmi = ResizeArray<int>()
    let tryFloat = ResizeArray<int>()
    let donePatches = ResizeArray<int>()

    // 1. Smi-Smi check (same tag test as emitSmiSmiTagCheck, jumping locally on miss).
    emitSmiSmiTagCheck buf (fun p -> notBothSmi.Add p)
    buf.XorRegReg(Reg.RAX, Reg.RAX)
    buf.Emit(X64.cmpRegReg32 Reg.RDI Reg.RSI)
    buf.Emit((if isLe then setle else setl) Reg.RAX)
    buf.OrImm32(Reg.RAX, 4)
    buf.JmpRel32(0); donePatches.Add(buf.Position - 4)

    // 2. String-String fast path (non-forwarded strings, hdrTag = 1).
    let notSmiPos = buf.Position
    for p in notBothSmi do patchRel32 buf p notSmiPos
    buf.MovRegReg(Reg.RAX, Reg.RDI)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.JneRel32(0); tryFloat.Add(buf.Position - 4)
    buf.Emit(X64.truncate32 Reg.RDI)
    buf.TestRegReg(Reg.RDI, Reg.RDI)
    buf.JeRel32(0); tryFloat.Add(buf.Position - 4)
    buf.MovRegReg(Reg.RAX, Reg.RSI)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.JneRel32(0); tryFloat.Add(buf.Position - 4)
    buf.Emit(X64.truncate32 Reg.RSI)
    buf.TestRegReg(Reg.RSI, Reg.RSI)
    buf.JeRel32(0); tryFloat.Add(buf.Position - 4)

    buf.MovRegReg(Reg.RCX, Reg.RDI)
    buf.AddRegReg(Reg.RCX, Reg.R14)
    buf.Mov32RegMemDisp32(Reg.RDX, Reg.RCX, 0)
    buf.MovRegReg(Reg.RAX, Reg.RDX)
    buf.Emit(andImm32 Reg.RAX 0xFF)
    buf.Emit(X64.cmpImmBest Reg.RAX 1)
    buf.JneRel32(0); tryFloat.Add(buf.Position - 4)

    buf.MovRegReg(Reg.R8, Reg.RSI)
    buf.AddRegReg(Reg.R8, Reg.R14)
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.R8, 0)
    buf.Emit([| 0x3Cuy; 0x01uy |]) // cmp al, 1
    buf.JneRel32(0); tryFloat.Add(buf.Position - 4)

    // Identical string reference -> immediate false (<) or true (<=).
    buf.Emit(X64.cmpRegReg32 Reg.RDI Reg.RSI)
    buf.JneRel32(0)
    let jneDiffPtr = buf.Position - 4
    buf.MovImm32(Reg.RAX, (if isLe then 5u else 4u))
    buf.JmpRel32(0); donePatches.Add(buf.Position - 4)
    patchRel32 buf jneDiffPtr buf.Position

    buf.ShrImm(Reg.RDX, 8) // aLen
    buf.ShrImm(Reg.RAX, 8) // bLen
    buf.TestRegReg(Reg.RDX, Reg.RDX)
    buf.JeRel32(0)
    let emptyPatches = ResizeArray<int>()
    emptyPatches.Add(buf.Position - 4)
    buf.TestRegReg(Reg.RAX, Reg.RAX)
    buf.JneRel32(0)
    let jneBothNonEmpty = buf.Position - 4
    for p in emptyPatches do patchRel32 buf p buf.Position
    buf.Emit(X64.cmpRegReg32 Reg.RDX Reg.RAX)
    buf.Emit((if isLe then setle else setl) Reg.RAX)
    buf.Emit(andImm32 Reg.RAX 1)
    buf.OrImm32(Reg.RAX, 4)
    buf.JmpRel32(0); donePatches.Add(buf.Position - 4)

    patchRel32 buf jneBothNonEmpty buf.Position
    buf.Mov32RegMemDisp32(Reg.RDX, Reg.RCX, 4)
    buf.Emit(andImm32 Reg.RDX 0xFFFF)
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.R8, 4)
    buf.Emit(andImm32 Reg.RAX 0xFFFF)
    buf.Emit(X64.cmpRegReg32 Reg.RDX Reg.RAX)
    buf.JeRel32(0); recordSlowPatch (buf.Position - 4)
    buf.Emit(setb Reg.RAX)
    buf.Emit(andImm32 Reg.RAX 1)
    buf.OrImm32(Reg.RAX, 4)
    buf.JmpRel32(0); donePatches.Add(buf.Position - 4)

    // 3. Float64 (Smi | HeapNumber) fast path.
    let floatPos = buf.Position
    for p in tryFloat do patchRel32 buf p floatPos
    emitLoadValueAsXmm buf Reg.RDI Xmm.Xmm0 recordSlowPatch
    emitLoadValueAsXmm buf Reg.RSI Xmm.Xmm1 recordSlowPatch
    buf.Emit(ucomisd Xmm.Xmm0 Xmm.Xmm1)
    buf.Emit([| 0x0Fuy; 0x8Auy; 0uy; 0uy; 0uy; 0uy |]) // jp rel32 (NaN -> false)
    let jpNaN = buf.Position - 4
    buf.Emit((if isLe then setbe else setb) Reg.RAX)
    buf.Emit(andImm32 Reg.RAX 1)
    buf.OrImm32(Reg.RAX, 4)
    buf.JmpRel32(0); donePatches.Add(buf.Position - 4)
    patchRel32 buf jpNaN buf.Position
    buf.MovImm32(Reg.RAX, 4u)

    for p in donePatches do patchRel32 buf p buf.Position

let private emitSmiSmiLtFastPath (buf: CodeBuffer) (recordSlowPatch: int -> unit) =
    emitRelLtOrLeFastPath false buf recordSlowPatch

let private emitSmiSmiLeFastPath (buf: CodeBuffer) (recordSlowPatch: int -> unit) =
    emitRelLtOrLeFastPath true buf recordSlowPatch

/// Conservative strict-equality fast path.  Strings and heap numbers still go
/// to the slow builtin because strings compare by contents and numbers need
/// NaN/+0/-0 handling; immediate values and object identity can be decided here.
let private emitStrictEqFastPath (buf: CodeBuffer) (recordSlowPatch: int -> unit) =
    let truePatches = ResizeArray<int>()
    let falsePatches = ResizeArray<int>()
    let jmpTo (patches: ResizeArray<int>) =
        buf.JmpRel32(0)
        patches.Add(buf.Position - 4)

    // Stack slots store compressed 32-bit JS values; upper halves can be stale
    // when a producer used a 32-bit store. Normalize before comparing or adding
    // the heap base.
    buf.Emit(X64.truncate32 Reg.RDI)
    buf.Emit(X64.truncate32 Reg.RSI)

    buf.Emit(X64.cmpRegReg32 Reg.RDI Reg.RSI)
    buf.JneRel32(0)
    let jneNotSamePatch = buf.Position - 4

    // Same bits: true for immediates and same heap object/string.  Same heap
    // number can be NaN, so leave that one to the slow path.
    buf.MovRegReg(Reg.RAX, Reg.RDI)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.CmpImm32(Reg.RAX, 0)
    buf.JneRel32(0)
    truePatches.Add(buf.Position - 4)
    buf.TestRegReg(Reg.RDI, Reg.RDI)
    buf.JeRel32(0)
    truePatches.Add(buf.Position - 4)
    buf.MovRegReg(Reg.RAX, Reg.RDI)
    buf.AddRegReg(Reg.RAX, Reg.R14)
    buf.Mov32RegMemDisp32(Reg.RCX, Reg.RAX, 0)
    buf.Emit(andImm32 Reg.RCX 0xFF)
    buf.CmpImm32(Reg.RCX, 0)
    buf.JeRel32(0)
    recordSlowPatch (buf.Position - 4)
    jmpTo truePatches

    let notSamePos = buf.Position
    patchRel32 buf jneNotSamePatch notSamePos

    buf.MovRegReg(Reg.RAX, Reg.RDI)
    buf.Emit(andImm32 Reg.RAX 7)                    // tagA
    buf.MovRegReg(Reg.RCX, Reg.RSI)
    buf.Emit(andImm32 Reg.RCX 7)                    // tagB
    buf.Emit(X64.cmpRegReg32 Reg.RAX Reg.RCX)
    buf.JeRel32(0)
    let jeSameTagPatch = buf.Position - 4

    // Different tags are false except Smi-vs-heap-number, which needs the
    // numeric slow path to decide e.g. 1 === 1.0.  Smi-vs-non-number-heap is
    // common in framework probes and can be decided without entering the
    // generic builtin.
    buf.CmpImm32(Reg.RAX, 1)
    buf.JneRel32(0)
    let jneTagANotSmiPatch = buf.Position - 4
    buf.CmpImm32(Reg.RCX, 0)
    buf.JeRel32(0)
    let jeSmiVsHeapPatch = buf.Position - 4
    jmpTo falsePatches

    let smiVsHeapPos = buf.Position
    patchRel32 buf jeSmiVsHeapPatch smiVsHeapPos
    buf.MovRegReg(Reg.RDX, Reg.RSI)
    buf.AddRegReg(Reg.RDX, Reg.R14)
    buf.Mov32RegMemDisp32(Reg.RDX, Reg.RDX, 0)
    buf.Emit(andImm32 Reg.RDX 0xFF)
    buf.CmpImm32(Reg.RDX, 7)
    buf.JeRel32(0)
    recordSlowPatch (buf.Position - 4)
    buf.CmpImm32(Reg.RDX, 0)
    buf.JeRel32(0)
    recordSlowPatch (buf.Position - 4)
    jmpTo falsePatches

    let tagANotSmiPos = buf.Position
    patchRel32 buf jneTagANotSmiPatch tagANotSmiPos
    buf.CmpImm32(Reg.RAX, 0)
    buf.JneRel32(0)
    let jneTagANotHeapPatch = buf.Position - 4
    buf.CmpImm32(Reg.RCX, 1)
    buf.JeRel32(0)
    let jeHeapVsSmiPatch = buf.Position - 4
    jmpTo falsePatches

    let heapVsSmiPos = buf.Position
    patchRel32 buf jeHeapVsSmiPatch heapVsSmiPos
    buf.MovRegReg(Reg.RDX, Reg.RDI)
    buf.AddRegReg(Reg.RDX, Reg.R14)
    buf.Mov32RegMemDisp32(Reg.RDX, Reg.RDX, 0)
    buf.Emit(andImm32 Reg.RDX 0xFF)
    buf.CmpImm32(Reg.RDX, 7)
    buf.JeRel32(0)
    recordSlowPatch (buf.Position - 4)
    buf.CmpImm32(Reg.RDX, 0)
    buf.JeRel32(0)
    recordSlowPatch (buf.Position - 4)
    jmpTo falsePatches

    let tagANotHeapPos = buf.Position
    patchRel32 buf jneTagANotHeapPatch tagANotHeapPos
    jmpTo falsePatches

    let sameTagPos = buf.Position
    patchRel32 buf jeSameTagPatch sameTagPos
    buf.CmpImm32(Reg.RAX, 1)
    buf.JeRel32(0)
    falsePatches.Add(buf.Position - 4)
    buf.CmpImm32(Reg.RAX, 0)
    buf.JneRel32(0)
    falsePatches.Add(buf.Position - 4)

    // Different heap references.  Forwarded pointers, strings, and numbers
    // need slow handling; other heap values compare by identity and are false.
    buf.MovRegReg(Reg.RDX, Reg.RDI)
    buf.AddRegReg(Reg.RDX, Reg.R14)
    buf.Mov32RegMemDisp32(Reg.RDX, Reg.RDX, 0)
    buf.Emit(andImm32 Reg.RDX 0xFF)
    buf.CmpImm32(Reg.RDX, 7)
    buf.JeRel32(0)
    recordSlowPatch (buf.Position - 4)
    buf.MovRegReg(Reg.R10, Reg.RSI)
    buf.AddRegReg(Reg.R10, Reg.R14)
    buf.Mov32RegMemDisp32(Reg.R10, Reg.R10, 0)
    buf.Emit(andImm32 Reg.R10 0xFF)
    buf.CmpImm32(Reg.R10, 7)
    buf.JeRel32(0)
    recordSlowPatch (buf.Position - 4)
    buf.Emit(X64.cmpRegReg32 Reg.RDX Reg.R10)
    buf.JneRel32(0)
    falsePatches.Add(buf.Position - 4)
    buf.CmpImm32(Reg.RDX, 0)
    buf.JeRel32(0)
    recordSlowPatch (buf.Position - 4)
    buf.CmpImm32(Reg.RDX, (int32 Js.QuoteLang.TypedPtr.Offsets.BytesBlockTag))
    buf.JeRel32(0)
    recordSlowPatch (buf.Position - 4)
    buf.CmpImm32(Reg.RDX, 1)
    buf.JeRel32(0)
    let jeBothStringsPatch = buf.Position - 4
    jmpTo falsePatches

    let bothStringsPos = buf.Position
    patchRel32 buf jeBothStringsPatch bothStringsPos
    buf.MovRegReg(Reg.RCX, Reg.RDI)
    buf.AddRegReg(Reg.RCX, Reg.R14)
    buf.Mov32RegMemDisp32(Reg.RCX, Reg.RCX, 0)
    buf.ShrImm(Reg.RCX, 8)
    buf.MovRegReg(Reg.R11, Reg.RSI)
    buf.AddRegReg(Reg.R11, Reg.R14)
    buf.Mov32RegMemDisp32(Reg.R11, Reg.R11, 0)
    buf.ShrImm(Reg.R11, 8)
    buf.Emit(X64.cmpRegReg32 Reg.RCX Reg.R11)
    buf.JneRel32(0)
    falsePatches.Add(buf.Position - 4)
    buf.TestRegReg(Reg.RCX, Reg.RCX)
    buf.JeRel32(0)
    truePatches.Add(buf.Position - 4)
    buf.JmpRel32(0)
    recordSlowPatch (buf.Position - 4)

    let truePos = buf.Position
    for p in truePatches do patchRel32 buf p truePos
    buf.MovImm64(Reg.RAX, (uint64 (Js.Value.Tagged.mkBool true)))
    buf.JmpRel32(0)
    let doneFromTruePatch = buf.Position - 4

    let falsePos = buf.Position
    for p in falsePatches do patchRel32 buf p falsePos
    buf.MovImm64(Reg.RAX, (uint64 (Js.Value.Tagged.mkBool false)))

    let donePos = buf.Position
    patchRel32 buf doneFromTruePatch donePos

/// Smi & Smi: a = (av<<3)|1, b = (bv<<3)|1.  a & b = ((av&bv)<<3) | 1,
/// already the right encoding.
let private emitSmiSmiBitAndFastPath (buf: CodeBuffer) (recordSlowPatch: int -> unit) =
    emitSmiSmiTagCheck buf recordSlowPatch
    buf.MovRegReg(Reg.RAX, Reg.RDI)
    buf.Emit(andRegReg Reg.RAX Reg.RSI)

/// Smi | Smi: a | b = ((av|bv)<<3) | 1, already encoded.
let private emitSmiSmiBitOrFastPath (buf: CodeBuffer) (recordSlowPatch: int -> unit) =
    emitSmiSmiTagCheck buf recordSlowPatch
    buf.MovRegReg(Reg.RAX, Reg.RDI)
    buf.Emit(orRegReg Reg.RAX Reg.RSI)

/// Smi ^ Smi: a ^ b = ((av^bv)<<3) | 0 — XOR clears the duplicate tag bits.
/// Restore the Smi tag with OR 1.
let private emitSmiSmiBitXorFastPath (buf: CodeBuffer) (recordSlowPatch: int -> unit) =
    emitSmiSmiTagCheck buf recordSlowPatch
    buf.MovRegReg(Reg.RAX, Reg.RDI)
    buf.XorRegReg(Reg.RAX, Reg.RSI)
    buf.OrImm32(Reg.RAX, 1)

/// Verify the value in RAX (64-bit signed) fits the 29-bit Smi range
/// [-2^28, 2^28 - 1] and re-encode it as a Smi. On overflow, jumps to slow.
let private emitSmiRangeCheckAndEncode (buf: CodeBuffer) (recordSlowPatch: int -> unit) =
    buf.CmpImm32(Reg.RAX, 0x10000000)
    buf.Emit(X64.jgeRel32 0); recordSlowPatch (buf.Position - 4)
    buf.CmpImm32(Reg.RAX, -0x10000000)
    buf.Emit(X64.jlRel32 0); recordSlowPatch (buf.Position - 4)
    buf.ShlImm(Reg.RAX, 3)
    buf.OrImm32(Reg.RAX, 1)

let private emitSmiSmiMulFastPath (buf: CodeBuffer) (recordSlowPatch: int -> unit) =
    emitSmiSmiTagCheck buf recordSlowPatch
    buf.MovRegReg(Reg.RCX, Reg.RDI)
    buf.Emit(X64.movsxd Reg.RCX)
    buf.Emit(X64.sarImm Reg.RCX 3)
    buf.MovRegReg(Reg.RAX, Reg.RSI)
    buf.Emit(X64.movsxd Reg.RAX)
    buf.Emit(X64.sarImm Reg.RAX 3)
    buf.Emit(X64.imulRegReg Reg.RCX Reg.RAX)
    buf.TestRegReg(Reg.RCX, Reg.RCX)
    buf.JneRel32(0)
    let jneNonZero = buf.Position - 4
    buf.MovRegReg(Reg.RAX, Reg.RDI)
    buf.XorRegReg(Reg.RAX, Reg.RSI)
    buf.Emit(X64.movsxd Reg.RAX)
    buf.TestRegReg(Reg.RAX, Reg.RAX)
    buf.Emit([| 0x0Fuy; 0x88uy; 0uy; 0uy; 0uy; 0uy |]) // js rel32 -> float/slow
    recordSlowPatch (buf.Position - 4)
    patchRel32 buf jneNonZero buf.Position
    buf.MovRegReg(Reg.RAX, Reg.RCX)
    emitSmiRangeCheckAndEncode buf recordSlowPatch

/// Smi << Smi: strip both tags, shift by (bv & 31), re-tag. Bail to slow
/// path if the result doesn't fit in the 29-bit Smi range.  Uses RCX as the
/// shift count (required by SHL r/m32, CL).
let private emitSmiSmiShlFastPath (buf: CodeBuffer) (recordSlowPatch: int -> unit) =
    emitSmiSmiTagCheck buf recordSlowPatch
    buf.MovRegReg(Reg.RCX, Reg.RSI)
    buf.Emit(X64.sarImm Reg.RCX 3)
    buf.Emit(andImm32 Reg.RCX 31)
    buf.MovRegReg(Reg.RAX, Reg.RDI)
    buf.Emit(X64.movsxd Reg.RAX)
    buf.Emit(X64.sarImm Reg.RAX 3)
    buf.Emit(shlRegCl32 Reg.RAX)
    buf.Emit(X64.movsxd Reg.RAX)
    emitSmiRangeCheckAndEncode buf recordSlowPatch

/// Smi >> Smi (arithmetic): result always fits since we're losing precision.
let private emitSmiSmiShrFastPath (buf: CodeBuffer) (recordSlowPatch: int -> unit) =
    emitSmiSmiTagCheck buf recordSlowPatch
    buf.MovRegReg(Reg.RCX, Reg.RSI)
    buf.Emit(X64.sarImm Reg.RCX 3)
    buf.Emit(andImm32 Reg.RCX 31)
    buf.MovRegReg(Reg.RAX, Reg.RDI)
    buf.Emit(X64.movsxd Reg.RAX)
    buf.Emit(X64.sarImm Reg.RAX 3)
    buf.Emit(sarRegCl32 Reg.RAX)
    buf.Emit(X64.movsxd Reg.RAX)
    buf.ShlImm(Reg.RAX, 3)
    buf.OrImm32(Reg.RAX, 1)

/// Smi >>> Smi (zero-extending shift): result is uint32, which may exceed
/// 2^28-1.  Bail to slow path on overflow so the slow path can allocate a
/// heap number.
let private emitSmiSmiUShrFastPath (buf: CodeBuffer) (recordSlowPatch: int -> unit) =
    emitSmiSmiTagCheck buf recordSlowPatch
    buf.MovRegReg(Reg.RCX, Reg.RSI)
    buf.Emit(X64.sarImm Reg.RCX 3)
    buf.Emit(andImm32 Reg.RCX 31)
    buf.MovRegReg(Reg.RAX, Reg.RDI)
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
    buf.SubImm32(Reg.R13, 16)
    buf.MovRegMemDisp8(Reg.RDI, Reg.R13, 0y)
    buf.MovRegMemDisp8(Reg.RSI, Reg.R13, 8y)
    let slowPatches = System.Collections.Generic.List<int>()
    emitSmiAndFloatBinaryFastPath emitSmiSmiAddFastPath addsdXmmXmm buf slowPatches.Add
    // Fast-path return: push result, bump R13 by one slot.
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()
    // Slow path stays on the JIT side.  The consumed operands are still live
    // inputs to js_add_slow, so include them in the transient root frame.
    let slowPos = buf.Position
    for p in slowPatches do patchRel32 buf p slowPos
    buf.MovRegMemDisp8(Reg.RDI, Reg.R13, 0y)
    buf.MovRegMemDisp8(Reg.RSI, Reg.R13, 8y)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitRootedRawBuiltinCall buf 16 2 "js_add_slow_runtime"
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()
    writePerfMappedBuffer jit "b4_compileAddWord" buf

let private compileAddCachedWord (jit: JitCompiler) depth =
    let depth = min 2 (max 0 depth)
    let buf = CodeBuffer()
    // TOS/NOS are VM state, not caller-save temporaries.  Materialize cached
    // operands before the fast path so any slow raw call sees walkable homes.
    if depth >= 2 then
        buf.MovMemDisp8Reg(Reg.R13, -16y, Reg.RDX)
        buf.MovMemDisp8Reg(Reg.R13, -8y, Reg.RAX)
    elif depth >= 1 then
        buf.MovMemDisp8Reg(Reg.R13, -8y, Reg.RAX)
    // Set up RDI = a, RSI = b from the cached/memory operands.  RSI is
    // preserved through the Smi+Smi fast path; RDI is clobbered.
    match depth with
    | d when d >= 2 ->
        // Top-2 = RDX (a), Top-1 = RAX (b).
        buf.MovRegReg(Reg.RDI, Reg.RDX)
        buf.MovRegReg(Reg.RSI, Reg.RAX)
    | 1 ->
        // Top-1 = [r13-16] (a, in memory), Top = RAX (b, cached).
        buf.MovRegMemDisp8(Reg.RDI, Reg.R13, -16y)
        buf.MovRegReg(Reg.RSI, Reg.RAX)
    | _ ->
        buf.MovRegMemDisp8(Reg.RDI, Reg.R13, -16y)
        buf.MovRegMemDisp8(Reg.RSI, Reg.R13, -8y)
    let slowPatches = System.Collections.Generic.List<int>()
    emitSmiAndFloatBinaryFastPath emitSmiSmiAddFastPath addsdXmmXmm buf slowPatches.Add
    // Fast path: result already in RAX, pop one stack slot.
    buf.SubImm32(Reg.R13, 8)
    buf.Ret()
    let slowPos = buf.Position
    for p in slowPatches do patchRel32 buf p slowPos
    // Slow path: recover both operands from flushed homes and stay entirely in
    // JIT code.  R13 still points at the old top, so consumedBytes=0 roots the
    // cached operands already materialized on the eval stack.
    buf.MovRegMemDisp8(Reg.RDI, Reg.R13, -16y)
    buf.MovRegMemDisp8(Reg.RSI, Reg.R13, -8y)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitRootedRawBuiltinCall buf 0 2 "js_add_slow_runtime"
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    buf.SubImm32(Reg.R13, 8)
    buf.Ret()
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
    buf.SubImm32(Reg.R13, 16)
    if swapOperands then
        buf.MovRegMemDisp8(Reg.RDI, Reg.R13, 8y)
        buf.MovRegMemDisp8(Reg.RSI, Reg.R13, 0y)
    else
        buf.MovRegMemDisp8(Reg.RDI, Reg.R13, 0y)
        buf.MovRegMemDisp8(Reg.RSI, Reg.R13, 8y)
    let slowPatches = System.Collections.Generic.List<int>()
    emitFastPath buf slowPatches.Add
    if invertBool then
        buf.CmpImm32(Reg.RAX, (int32 (Js.Value.Tagged.mkBool true)))
        buf.MovImm64(Reg.RAX, (uint64 (Js.Value.Tagged.mkBool true)))
        buf.MovImm64(Reg.RDX, (uint64 (Js.Value.Tagged.mkBool false)))
        buf.Emit(X64.cmove Reg.RAX Reg.RDX)
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()
    let slowPos = buf.Position
    for p in slowPatches do patchRel32 buf p slowPos
    if swapOperands then
        buf.MovRegMemDisp8(Reg.RDI, Reg.R13, 8y)
        buf.MovRegMemDisp8(Reg.RSI, Reg.R13, 0y)
    else
        buf.MovRegMemDisp8(Reg.RDI, Reg.R13, 0y)
        buf.MovRegMemDisp8(Reg.RSI, Reg.R13, 8y)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    if builtinCallNeedsRootFrame builtinName then
        emitRootedRawBuiltinCall buf 16 2 builtinName
    else
        buf.Push(Reg.R13)
        buf.Push(Reg.RSI)
        buf.Push(Reg.RDI)
        emitRawCall buf builtinName
        buf.Emit(X64.truncate32 Reg.RAX)
        buf.AddImm32(Reg.RSP, 16)
        buf.Pop(Reg.R13)
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    if invertBool then
        buf.CmpImm32(Reg.RAX, (int32 (Js.Value.Tagged.mkBool true)))
        buf.MovImm64(Reg.RAX, (uint64 (Js.Value.Tagged.mkBool true)))
        buf.MovImm64(Reg.RDX, (uint64 (Js.Value.Tagged.mkBool false)))
        buf.Emit(X64.cmove Reg.RAX Reg.RDX)
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()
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
        buf.MovMemDisp8Reg(Reg.R13, -16y, Reg.RDX)
        buf.MovMemDisp8Reg(Reg.R13, -8y, Reg.RAX)
    elif depth >= 1 then
        buf.MovMemDisp8Reg(Reg.R13, -8y, Reg.RAX)
    // Set up RDI/RSI from memory (matches uncached convention).
    if swapOperands then
        buf.MovRegMemDisp8(Reg.RDI, Reg.R13, -8y)
        buf.MovRegMemDisp8(Reg.RSI, Reg.R13, -16y)
    else
        buf.MovRegMemDisp8(Reg.RDI, Reg.R13, -16y)
        buf.MovRegMemDisp8(Reg.RSI, Reg.R13, -8y)
    let slowPatches = System.Collections.Generic.List<int>()
    emitFastPath buf slowPatches.Add
    if invertBool then
        buf.CmpImm32(Reg.RAX, (int32 (Js.Value.Tagged.mkBool true)))
        buf.MovImm64(Reg.RAX, (uint64 (Js.Value.Tagged.mkBool true)))
        buf.MovImm64(Reg.RDX, (uint64 (Js.Value.Tagged.mkBool false)))
        buf.Emit(X64.cmove Reg.RAX Reg.RDX)
    buf.SubImm32(Reg.R13, 8)
    buf.Ret()
    let slowPos = buf.Position
    for p in slowPatches do patchRel32 buf p slowPos
    // Slow path: reload operands from memory (which we already flushed in the
    // prologue).  This mirrors compileBinaryBuiltinCachedWord's slow path.
    if swapOperands then
        buf.MovRegMemDisp8(Reg.RDI, Reg.R13, -8y)
        buf.MovRegMemDisp8(Reg.RSI, Reg.R13, -16y)
    else
        buf.MovRegMemDisp8(Reg.RDI, Reg.R13, -16y)
        buf.MovRegMemDisp8(Reg.RSI, Reg.R13, -8y)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    if builtinCallNeedsRootFrame builtinName then
        emitRootedRawBuiltinCall buf 0 2 builtinName
    else
        buf.Push(Reg.R13)
        buf.Push(Reg.RSI)
        buf.Push(Reg.RDI)
        emitRawCall buf builtinName
        buf.Emit(X64.truncate32 Reg.RAX)
        buf.AddImm32(Reg.RSP, 16)
        buf.Pop(Reg.R13)
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    if invertBool then
        buf.CmpImm32(Reg.RAX, (int32 (Js.Value.Tagged.mkBool true)))
        buf.MovImm64(Reg.RAX, (uint64 (Js.Value.Tagged.mkBool true)))
        buf.MovImm64(Reg.RDX, (uint64 (Js.Value.Tagged.mkBool false)))
        buf.Emit(X64.cmove Reg.RAX Reg.RDX)
    buf.SubImm32(Reg.R13, 8)
    buf.Ret()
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
    | "js_sub_slow_runtime" -> Some(emitSmiAndFloatBinaryFastPath emitSmiSmiSubFastPath subsdXmmXmm)
    | "js_mul_slow"
    | "js_mul_slow_runtime" -> Some(emitSmiAndFloatBinaryFastPath emitSmiSmiMulFastPath mulsdXmmXmm)
    | "js_div_slow"
    | "js_div_slow_runtime" -> Some(fun buf recSlow -> emitFloatBinaryFastPath buf divsdXmmXmm recSlow)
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

/// Emit the Smi fast path of ToNumber (unary `+`, and so the old value of `x++` / `x--`): a Smi is its
/// own number. Operand in RDI (left intact), result in RAX.
let private emitSmiToNumberFastPath (buf: CodeBuffer) (recordSlowPatch: int -> unit) =
    buf.MovRegReg(Reg.RAX, Reg.RDI)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.CmpImm32(Reg.RAX, 1)
    buf.JneRel32(0); recordSlowPatch (buf.Position - 4)
    buf.MovRegReg(Reg.RAX, Reg.RDI)

let private unaryBuiltinSmiFastPath = function
    | "js_neg_runtime" -> Some emitSmiNegFastPath
    | "to_number" | "to_number_runtime" | "to_numeric" -> Some emitSmiToNumberFastPath
    | "js_increment" -> Some(emitSmiStepFastPath 1)
    | "js_decrement" -> Some(emitSmiStepFastPath -1)
    | _ -> None

let private getUnaryBuiltinWord jit builtinName =
    match unaryWordAddrCache.TryGetValue builtinName with
    | true, addr -> addr
    | _ ->
        let addr = compileUnaryBuiltinWordWith jit builtinName (unaryBuiltinSmiFastPath builtinName)
        unaryWordAddrCache.[builtinName] <- addr
        addr

let private getMultiArgBuiltinWord jit builtinName arity =
    let key = struct (builtinName, arity)
    match multiArgWordAddrCache.TryGetValue key with
    | true, addr -> addr
    | _ ->
        let addr = compileMultiArgBuiltinWord jit builtinName arity
        multiArgWordAddrCache.[key] <- addr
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
        let addr = compileUnaryBuiltinCachedWordWith jit builtinName depth (unaryBuiltinSmiFastPath builtinName)
        unaryCachedWordAddrCache.[key] <- addr
        addr

let private tryGetUnaryBuiltinSpec = function
    | Js.Lang.Ast.Not -> Some "js_not"
    // Updates (JsAstToJsIR): the value operations of `++` / `--`, in the shared runtime.
    | Js.Lang.Ast.PreInc -> Some "js_increment"
    | Js.Lang.Ast.PreDec -> Some "js_decrement"
    | Js.Lang.Ast.ToNumeric -> Some "to_numeric"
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
    buf.SubImm32(Reg.R13, 8)
    buf.MovRegMemDisp8(Reg.RDI, Reg.R13, 0y)
    buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitRootedRawBuiltinCall buf 8 1 "obj_keys_enum_proto"
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    buf.AddImm32(Reg.R13, 8)
    buf.Ret()
    writePerfMappedBuffer jit "b4_compileForInKeysWord" buf

let private getForInKeysWord jit =
    if wordForInKeysAddr = 0L then wordForInKeysAddr <- compileForInKeysWord jit
    wordForInKeysAddr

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

let private getPushGlobalThisCachedWord jit depth =
    getStackCacheWord jit "pushGlobalThis" depth compilePushGlobalThisCachedWord

let private getPushGlobalThisWord jit =
    if wordPushGlobalThisAddr = 0L then wordPushGlobalThisAddr <- compilePushGlobalThisWord jit
    wordPushGlobalThisAddr

let private getLoadEnvSlotWord jit =
    if wordLoadEnvSlotAddr = 0L then wordLoadEnvSlotAddr <- compileLoadEnvSlotWord jit
    wordLoadEnvSlotAddr

let private getDropWord jit =
    if wordDropAddr = 0L then wordDropAddr <- compileDropWord jit
    wordDropAddr

let private getDropPushUndefinedWord jit =
    if wordDropPushUndefinedAddr = 0L then wordDropPushUndefinedAddr <- compileDropPushUndefinedWord jit
    wordDropPushUndefinedAddr

let private getUnsupportedWord jit =
    if wordUnsupportedAddr = 0L then wordUnsupportedAddr <- compileUnsupportedWord jit
    wordUnsupportedAddr

let private getHeapIsFalsyWord jit =
    if wordHeapIsFalsyAddr = 0L then wordHeapIsFalsyAddr <- compileHeapIsFalsyWord jit
    wordHeapIsFalsyAddr

let private getSemanticReadWord jit =
    if wordSemanticReadAddr = 0L then wordSemanticReadAddr <- compilePropertyReadWord jit
    wordSemanticReadAddr

let private getSemanticReadCachedWord jit depth =
    getStackCacheWord jit "computedRead" depth compilePropertyReadWordCore

let private getSemanticWriteWord jit =
    if wordSemanticWriteAddr = 0L then wordSemanticWriteAddr <- compilePropertyWriteWord jit false
    wordSemanticWriteAddr

let private getSemanticWriteICWord jit =
    if wordSemanticWriteICAddr = 0L then wordSemanticWriteICAddr <- compilePropertyWriteICWord jit false
    wordSemanticWriteICAddr

let private getStrictWriteWord jit =
    if wordSemanticWriteStrictAddr = 0L then wordSemanticWriteStrictAddr <- compilePropertyWriteWord jit true
    wordSemanticWriteStrictAddr

let private getStrictWriteICWord jit =
    if wordSemanticWriteICStrictAddr = 0L then wordSemanticWriteICStrictAddr <- compilePropertyWriteICWord jit true
    wordSemanticWriteICStrictAddr

let private getSemanticWriteICWordCached jit (strict: bool) (depth: int) (voidResult: bool) =
    let key =
        match strict, voidResult with
        | false, false -> "computedWriteIC"
        | true, false -> "computedWriteICStrict"
        | false, true -> "computedWriteICVoid"
        | true, true -> "computedWriteICStrictVoid"
    getStackCacheWord jit key depth (fun j d -> compilePropertyWriteWordCore j true strict d voidResult)

let private getSemanticNamedReadICWord jit =
    if wordSemanticNamedReadICAddr = 0L then wordSemanticNamedReadICAddr <- compileNamedReadICWord jit
    wordSemanticNamedReadICAddr

/// Emit a named-property read through the per-site IC: a threaded call to the
/// shared named-read IC word, with the symbol and IC slot address in the call
/// stream.  The receiver sits at [R13-8] and the result replaces it in place.
let private emitNamedReadIC (jit: JitCompiler) (emitter: ThreadedEmitter) (symbolOperand: int32) (icSlotAddr: int64) =
    emitFlushStackCache emitter
    emitter.Buffer.MovImm32(Reg.RAX, (uint32 symbolOperand))
    emitter.Buffer.MovImm64(Reg.R9, uint64 icSlotAddr)
    emitThreadedCallNoLiveCache emitter (getSemanticNamedReadICWord jit)

let private getMethodNamedReadICWord jit =
    if wordMethodNamedReadICAddr = 0L then wordMethodNamedReadICAddr <- compileMethodNamedReadICWord jit
    wordMethodNamedReadICAddr

let private getMethodValueReadWord jit =
    if wordMethodValueReadAddr = 0L then wordMethodValueReadAddr <- compileMethodValueReadWord jit
    wordMethodValueReadAddr

let private getGlobalBindingReadICWord jit =
    if wordGlobalBindingReadICAddr = 0L then wordGlobalBindingReadICAddr <- compileGlobalBindingReadICWord jit
    wordGlobalBindingReadICAddr

let private getGlobalBindingTypeofReadICWord jit =
    if wordGlobalBindingTypeofReadICAddr = 0L then wordGlobalBindingTypeofReadICAddr <- compileGlobalBindingTypeofReadICWord jit
    wordGlobalBindingTypeofReadICAddr

let private getGlobalVarDeclareWord jit =
    if wordGlobalVarDeclareAddr = 0L then wordGlobalVarDeclareAddr <- compileGlobalVarDeclareWord jit
    wordGlobalVarDeclareAddr

let private getGlobalBindingDeleteWord jit =
    if wordGlobalBindingDeleteAddr = 0L then
        wordGlobalBindingDeleteAddr <- compileGlobalBindingDeleteWord jit
    wordGlobalBindingDeleteAddr

let private getGlobalDeclarationWord jit mode =
    if wordGlobalDeclarationAddrs.[mode] = 0L then
        wordGlobalDeclarationAddrs.[mode] <- compileGlobalDeclarationWord jit mode
    wordGlobalDeclarationAddrs.[mode]

let private getGlobalLexicalInitWord jit =
    if wordGlobalLexicalInitAddr = 0L then
        wordGlobalLexicalInitAddr <- compileGlobalLexicalInitWord jit
    wordGlobalLexicalInitAddr

let private getSemanticNamedWriteICWord jit =
    if wordSemanticNamedWriteICAddr = 0L then wordSemanticNamedWriteICAddr <- compileNamedWriteICWord jit false
    wordSemanticNamedWriteICAddr

let private getStrictNamedWriteICWord jit =
    if wordSemanticNamedWriteICStrictAddr = 0L then wordSemanticNamedWriteICStrictAddr <- compileNamedWriteICWord jit true
    wordSemanticNamedWriteICStrictAddr

let private getSemanticGlobalNamedWriteICWord jit =
    if wordSemanticGlobalNamedWriteICAddr = 0L then wordSemanticGlobalNamedWriteICAddr <- compileGlobalNamedWriteICWord jit
    wordSemanticGlobalNamedWriteICAddr

let private getCallFromStackWord jit =
    if wordCallFromStackAddr = 0L then wordCallFromStackAddr <- compileCallFromStackWord jit true
    wordCallFromStackAddr

let private getCallNoThisFromStackWord jit =
    if wordCallNoThisFromStackAddr = 0L then wordCallNoThisFromStackAddr <- compileCallFromStackWord jit false
    wordCallNoThisFromStackAddr

let private getConstructNoThisFromStackWord jit =
    if wordConstructNoThisFromStackAddr = 0L then wordConstructNoThisFromStackAddr <- compileConstructNoThisFromStackWord jit
    wordConstructNoThisFromStackAddr

let private getForceMinorGcWord jit =
    if wordForceMinorGcAddr = 0L then wordForceMinorGcAddr <- compileForceMinorGcWord jit
    wordForceMinorGcAddr

/// The collection word for an inline allocation in `emitter`'s frame: a function
/// frame has a caller-pushed argument area, the top-level program frame has none.
let private getCollectForInlineAllocationWord (emitter: ThreadedEmitter) =
    if emitter.FunctionIndex.IsSome then
        if wordCollectForInlineAllocationAddr = 0L then
            wordCollectForInlineAllocationAddr <- compileCollectForInlineAllocationWord emitter.Jit true
        wordCollectForInlineAllocationAddr
    else
        if wordCollectForProgramAllocationAddr = 0L then
            wordCollectForProgramAllocationAddr <- compileCollectForInlineAllocationWord emitter.Jit false
        wordCollectForProgramAllocationAddr

/// Limit check of an inline bump allocation in a function body whose size is a
/// compile-time constant. No register is live across it.
let private emitInlineAllocationLimitCheck (emitter: ThreadedEmitter) (size: int) =
    let buf = emitter.Buffer
    buf.MovRegReg(Reg.RAX, Reg.R12)
    buf.AddImm32(Reg.RAX, size)
    buf.MovRegMemDisp32(Reg.RCX, Reg.R14, allocEndDisp)
    buf.CmpRegReg(Reg.RAX, Reg.RCX)
    buf.Emit(X64.jleRel32 0)
    let roomPatch = buf.Position - 4
    emitThreadedCallUnchecked emitter (getCollectForInlineAllocationWord emitter)
    patchRel32 buf roomPatch buf.Position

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

let private getSemanticThrowWord jit =
    if wordSemanticThrowAddr = 0L then wordSemanticThrowAddr <- compileThrowWord jit
    wordSemanticThrowAddr

let private emitPushRaxMemoryInline emitter =
    emitter.Buffer.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
    emitter.Buffer.AddImm32(Reg.R13, 8)
    emitter.StackCacheDepth <- 0

let private emitStackCachePushWord emitter word =
    let oldDepth = emitter.StackCacheDepth
    emitThreadedCallStackCacheAware emitter (word emitter.Jit oldDepth)
    emitter.StackCacheDepth <- min 2 (oldDepth + 1)

let private emitMovTaggedImmToRax (emitter: ThreadedEmitter) bits =
    if bits >= 0L && bits <= int64 UInt32.MaxValue then
        emitter.Buffer.MovImm32(Reg.RAX, (uint32 bits))
    else
        emitter.Buffer.MovImm64(Reg.RAX, (uint64 bits))

let private emitPushCachedRaxResult emitter emitValue =
    if stackCacheActive emitter then
        match emitter.StackCacheDepth with
        | depth when depth >= 2 ->
            emitter.Buffer.MovMemDisp8Reg(Reg.R13, -16y, Reg.RDX)
            emitter.Buffer.AddImm32(Reg.R13, 8)
            emitter.Buffer.MovRegReg(Reg.RDX, Reg.RAX)
            emitValue()
            emitter.StackCacheDepth <- 2
        | 1 ->
            emitter.Buffer.AddImm32(Reg.R13, 8)
            emitter.Buffer.MovRegReg(Reg.RDX, Reg.RAX)
            emitValue()
            emitter.StackCacheDepth <- 2
        | _ ->
            emitter.Buffer.AddImm32(Reg.R13, 8)
            emitValue()
            emitter.StackCacheDepth <- 1
    else
        emitValue()
        emitPushRaxMemoryInline emitter

let private emitPushExistingRaxCachedFromK0 emitter =
    if stackCacheActive emitter && emitter.StackCacheDepth = 0 then
        emitter.Buffer.AddImm32(Reg.R13, 8)
        emitter.StackCacheDepth <- 1
    else
        emitFlushStackCache emitter
        emitPushRaxMemoryInline emitter

let private emitPushBits _jit emitter (bits: int64) =
    let bits64 = int64 (int32 bits)
    emitPushCachedRaxResult emitter (fun () -> emitMovTaggedImmToRax emitter bits64)

let private emitPushUndefinedInline emitter =
    emitPushCachedRaxResult emitter (fun () ->
        emitter.Buffer.MovImm32(Reg.RAX, (uint32 Js.Value.Tagged.jsUndefined)))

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
        emitter.Buffer.CmpImm32(Reg.RAX, (int32 bits))
        emitter.Buffer.MovImm32(Reg.RAX, 0u)
        emitter.Buffer.Emit((if invertBool then setne else sete) Reg.RAX)
        emitter.Buffer.OrImm32(Reg.RAX, 4)
    if stackCacheActive emitter && emitter.StackCacheDepth > 0 then
        emitCompareFromRax()
    else
        emitFlushStackCache emitter
        emitter.Buffer.MovRegMemDisp8(Reg.RAX, Reg.R13, -8y)
        emitCompareFromRax()
        emitter.Buffer.MovMemDisp8Reg(Reg.R13, -8y, Reg.RAX)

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
            emitter.Buffer.SubImm32(Reg.R13, 8)
            emitter.Buffer.MovRegReg(Reg.RAX, Reg.RDX)
            emitter.StackCacheDepth <- 1
        | 1 ->
            emitter.Buffer.SubImm32(Reg.R13, 8)
            emitter.StackCacheDepth <- 0
        | _ when not effectCheckEnabledLazy.Value && not stackCheckEnabledLazy.Value ->
            emitter.Buffer.SubImm32(Reg.R13, 8)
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
            emitter.Buffer.MovMemDisp8Reg(Reg.R13, -16y, Reg.RDX)
            emitter.Buffer.AddImm32(Reg.R13, 8)
            emitter.Buffer.MovRegReg(Reg.RDX, Reg.RAX)
            emitter.StackCacheDepth <- 2
        | 1 ->
            emitter.Buffer.AddImm32(Reg.R13, 8)
            emitter.Buffer.MovRegReg(Reg.RDX, Reg.RAX)
            emitter.StackCacheDepth <- 2
        | _ ->
            emitter.Buffer.MovRegMemDisp8(Reg.RAX, Reg.R13, -8y)
            emitter.Buffer.AddImm32(Reg.R13, 8)
            emitter.Buffer.MovRegReg(Reg.RDX, Reg.RAX)
            emitter.StackCacheDepth <- 2
    else
        emitFlushStackCache emitter
        emitter.Buffer.MovRegMemDisp8(Reg.RAX, Reg.R13, -8y)
        emitter.Buffer.MovMemDisp8Reg(Reg.R13, 0y, Reg.RAX)
        emitter.Buffer.AddImm32(Reg.R13, 8)

let private emitResultInline emitter =
    if stackCacheActive emitter && emitter.StackCacheDepth > 0 then
        emitter.Buffer.SubImm32(Reg.R13, 8)
        emitter.StackCacheDepth <- 0
    else
        emitFlushStackCache emitter
        emitter.Buffer.SubImm32(Reg.R13, 8)
        emitter.Buffer.MovRegMemDisp8(Reg.RAX, Reg.R13, 0y)

let private emitPushRaxInline emitter =
    emitFlushStackCache emitter
    emitPushRaxMemoryInline emitter

let private emitStoreRaxToTempInline emitter name =
    let disp = localRootDisp emitter name
    emitter.Buffer.MovMemDisp32Reg(Reg.RBP, disp, Reg.RAX)

/// Displacement of the caller-pushed `this` of a function frame.
let private thisFrameDisp = 16

/// A function that reads `this` re-reads the caller-pushed slot at every use, so
/// the slot has to be a GC root of this frame: nobody else keeps it current (the
/// caller pushed a copy and owes nothing more: the callee owns the rooting of what
/// it was passed - see AllocCtx.ArgsAreaRoot in LowCodeGen.fs). The collector
/// follows its positive displacement in the frame's root table.
let private markThisRooted (emitter: ThreadedEmitter) =
    if emitter.FunctionIndex.IsSome then markLocalRootDisp emitter thisFrameDisp

let private emitLoadCurrentThisInline emitter =
    emitFlushStackCache emitter
    if emitter.FunctionIndex.IsSome then
        markThisRooted emitter
        emitter.Buffer.MovRegMemDisp8(Reg.RAX, Reg.RBP, 16y)
    else
        emitter.Buffer.Mov32RegMemDisp32(Reg.RAX, Reg.R14, globalThisDisp)
        emitBuiltinCall1Rax emitter (getBuiltinAddr "normalize_heap_value")

let private emitReserveStackFrame emitter =
    emitter.Buffer.SubImm32(Reg.RSP, 0)
    emitter.StackSizePatches.Add(emitter.Buffer.Position - 4)

let private emitInitializeRootMetadata emitter =
    emitter.Buffer.MovMemDisp8Reg(Reg.RBP, (int8 valueStackBaseDisp), Reg.RSP)
    emitRspCheckSave emitter.Buffer

    emitter.Buffer.MovImm64(Reg.RAX, 0UL)
    emitter.LocalRootTablePatches.Add(emitter.Buffer.Position - 8)
    emitter.Buffer.MovMemDisp8Reg(Reg.RBP, (int8 localRootTableDisp), Reg.RAX)

    emitter.Buffer.MovImm64(Reg.RAX, 0UL)
    emitter.LocalRootCountPatches.Add(emitter.Buffer.Position - 8)
    emitter.Buffer.MovMemDisp8Reg(Reg.RBP, (int8 localRootCountDisp), Reg.RAX)

    // Every rooted frame slot is visible to the collector at a call-out
    // (and saved in a suspended activation) whether or not the path that
    // reached the call-out wrote it: compiler temps such as the finally completion
    // record are written on some paths only. Give them all a defined value before
    // the first call-out, so the collector never scans a stale stack word.
    // RAX = number of rooted slots in the frame itself, patched together with the
    // table. The table is sorted, so those come first; the caller-pushed slots after
    // them (positive displacements: `this`) hold live values already.
    emitter.Buffer.MovImm64(Reg.RAX, 0UL)
    emitter.LocalRootInitCountPatches.Add(emitter.Buffer.Position - 8)
    emitter.Buffer.MovRegMemDisp8(Reg.R11, Reg.RBP, (int8 localRootTableDisp))
    emitter.Buffer.MovImm64(Reg.RDX, (uint64 Js.Value.Tagged.jsUndefined))
    let initLoopPos = emitter.Buffer.Position
    emitter.Buffer.TestRegReg(Reg.RAX, Reg.RAX)
    emitter.Buffer.JeRel32(0)
    let initDonePatch = emitter.Buffer.Position - 4
    emitter.Buffer.SubImm32(Reg.RAX, 1)
    emitter.Buffer.Emit(movsxdRegMemSibDisp8 Reg.RCX Reg.R11 Reg.RAX 4 0y)
    emitter.Buffer.Emit(movMemSibDisp8Reg Reg.RBP Reg.RCX 1 0y Reg.RDX)
    let initBackPatch = emitter.Buffer.Position
    emitter.Buffer.JmpRel32(0)
    patchRel32 emitter.Buffer (initBackPatch + 1) initLoopPos
    patchRel32 emitter.Buffer initDonePatch emitter.Buffer.Position

let private emitReleaseStackFrame emitter =
    emitter.Buffer.AddImm32(Reg.RSP, 0)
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
    emitter.Buffer.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitReleaseStackFrame emitter
    emitter.Buffer.Pop(Reg.R15)
    emitter.Buffer.Pop(Reg.R14)
    emitter.Buffer.Pop(Reg.R13)
    emitter.Buffer.Pop(Reg.R12)
    emitter.Buffer.Pop(Reg.RBP)
    emitter.Buffer.Ret()

let private bindingRef emitter name =
    match emitter.Layout.Bindings.TryGetValue name with
    | true, binding -> binding
    | false, _ ->
        match emitter.Layout.EnvSlots.TryGetValue name with
        | true, slot -> LocalEnv slot
        | false, _ -> if emitter.Layout.Locals.Contains name then StackLocal else Global

let private emitLoadEnvToRDX emitter depth =
    emitter.Buffer.Mov32RegMemDisp32(Reg.RAX, Reg.RBP, envFrameDisp)
    emitBuiltinCall1Rax emitter (getBuiltinAddr "normalize_heap_value")
    emitter.Buffer.MovMemDisp32Reg32(Reg.RBP, envFrameDisp, Reg.RAX)
    emitter.Buffer.MovRegReg(Reg.RDX, Reg.RAX)
    for _ = 1 to depth do
        emitter.Buffer.AddRegReg(Reg.RDX, Reg.R14)
        emitter.Buffer.Mov32RegMemDisp32(Reg.RAX, Reg.RDX, 4)
        emitBuiltinCall1Rax emitter (getBuiltinAddr "normalize_heap_value")
        emitter.Buffer.MovRegReg(Reg.RDX, Reg.RAX)

/// Canonical frame slot order for a function's locals: JsIR declaration order
/// (self binding, parameters, rest, then bindings as declared). Both tiers agree
/// because the IR — not an alphabetical sort of names — defines the order.
let private declarationOrderedLocalNames (layout: FunctionLayout) (selfBinding: string option) (parameters: string list) (restParameter: string option) (body: Stmt list) =
    if layout.Locals.Count = 0 then []
    else
        let seen = newNameHashSet()
        let ordered = ResizeArray<string>(layout.Locals.Count)
        let add name =
            if layout.Locals.Contains name && seen.Add name then ordered.Add name
        selfBinding |> Option.iter add
        for name in parameters do add name
        restParameter |> Option.iter add
        if layout.HasBodyDecls then
            iterDeclarations false body add
        // Set-preserving safety net: any layout local the IR walk did not surface
        // still gets a slot rather than silently vanishing from the frame.
        for name in layout.Locals do add name
        List.ofSeq ordered

// The register choices and context displacements are fixed at these sites.
let private storeBarrierBytesForBinding = Js.IR.LowCodeGen.storeBarrierBytes Reg.RDX Reg.R15 Reg.R15

let private emitStoreRaxToBinding emitter name =
    match bindingRef emitter name with
    | StackLocal ->
        let disp = localRootDisp emitter name
        emitter.Buffer.MovMemDisp32Reg(Reg.RBP, disp, Reg.RAX)
    | LocalEnv slot ->
        emitter.Buffer.MovRegReg(Reg.R15, Reg.RAX)
        emitLoadEnvToRDX emitter 0
        emitter.Buffer.AddRegReg(Reg.RDX, Reg.R14)
        emitter.Buffer.MovMemDisp32Reg32(Reg.RDX, (8 + slot * 4), Reg.R15)
        emitter.Buffer.AddImm32(Reg.RDX, (8 + slot * 4))
        emitter.Buffer.Emit(storeBarrierBytesForBinding)
    | ParentEnv(depth, slot) ->
        emitter.Buffer.MovRegReg(Reg.R15, Reg.RAX)
        emitLoadEnvToRDX emitter depth
        emitter.Buffer.AddRegReg(Reg.RDX, Reg.R14)
        emitter.Buffer.MovMemDisp32Reg32(Reg.RDX, (8 + slot * 4), Reg.R15)
        emitter.Buffer.AddImm32(Reg.RDX, (8 + slot * 4))
        emitter.Buffer.Emit(storeBarrierBytesForBinding)
    | Global -> ()

let private emitInitLocalUndefinedDispInline (emitter: ThreadedEmitter) (disp: int32) =
    emitter.Buffer.MovImm32(Reg.R11, (uint32 Js.Value.Tagged.jsUndefined))
    emitter.Buffer.MovMemDisp32Reg(Reg.RBP, disp, Reg.R11)

let private emitInitializeStackLocalsInline emitter =
    for name in emitter.SnapshotLocals do
        match bindingRef emitter name with
        | StackLocal ->
            emitInitLocalUndefinedDispInline emitter (localRootDisp emitter name)
        | _ -> ()

let private andR11_7Bytes = andImm32 Reg.R11 7
let private andR11_FFBytes = andImm32 Reg.R11 0xFF
let private cmpR11_7Bytes = X64.cmpImmBest Reg.R11 7
let private andRcx_7Bytes = andImm32 Reg.RCX 7
let private andRcx_FFBytes = andImm32 Reg.RCX 0xFF
let private cmpRcx_7Bytes = X64.cmpImmBest Reg.RCX 7

let private emitLoadEnvSlotInline emitter depth slot =
    let emitSlowCall () =
        emitFlushStackCache emitter
        emitter.Buffer.MovImm32(Reg.R10, (uint32 depth))
        emitter.Buffer.MovImm32(Reg.R9, (uint32 slot))
        emitThreadedCallNoLiveCache emitter (getLoadEnvSlotWord emitter.Jit)
    if depth <= 1 then
        let buf = emitter.Buffer
        let slowPatches = ResizeArray<int>()
        // Walk depth 0 or 1 env frame inline into R11; bail to compileLoadEnvSlotWord if forwarded.
        buf.Mov32RegMemDisp32(Reg.RCX, Reg.RBP, envFrameDisp)
        buf.TestRegReg(Reg.RCX, Reg.RCX)
        buf.JeRel32(0); slowPatches.Add(buf.Position - 4)
        buf.MovRegReg(Reg.R11, Reg.RCX)
        buf.Emit(andR11_7Bytes)
        buf.JneRel32(0); slowPatches.Add(buf.Position - 4)
        buf.AddRegReg(Reg.RCX, Reg.R14)
        buf.Mov32RegMemDisp32(Reg.R11, Reg.RCX, 0)
        buf.Emit(andR11_FFBytes)
        buf.Emit(cmpR11_7Bytes)
        buf.JeRel32(0); slowPatches.Add(buf.Position - 4)
        if depth = 1 then
            buf.Mov32RegMemDisp32(Reg.RCX, Reg.RCX, 4)
            buf.TestRegReg(Reg.RCX, Reg.RCX)
            buf.JeRel32(0); slowPatches.Add(buf.Position - 4)
            buf.MovRegReg(Reg.R11, Reg.RCX)
            buf.Emit(andR11_7Bytes)
            buf.JneRel32(0); slowPatches.Add(buf.Position - 4)
            buf.AddRegReg(Reg.RCX, Reg.R14)
            buf.Mov32RegMemDisp32(Reg.R11, Reg.RCX, 0)
            buf.Emit(andR11_FFBytes)
            buf.Emit(cmpR11_7Bytes)
            buf.JeRel32(0); slowPatches.Add(buf.Position - 4)
        buf.Mov32RegMemDisp32(Reg.R11, Reg.RCX, (8 + slot * 4))
        // Check loaded value isn't a forwarding pointer (heapTag == 7)
        buf.MovRegReg(Reg.RCX, Reg.R11)
        buf.Emit(andRcx_7Bytes)
        buf.JneRel32(0)
        let jneImm = buf.Position - 4
        buf.TestRegReg(Reg.R11, Reg.R11)
        buf.JeRel32(0)
        let jeZero = buf.Position - 4
        buf.MovRegReg(Reg.RCX, Reg.R11)
        buf.AddRegReg(Reg.RCX, Reg.R14)
        buf.Mov32RegMemDisp32(Reg.RCX, Reg.RCX, 0)
        buf.Emit(andRcx_FFBytes)
        buf.Emit(cmpRcx_7Bytes)
        buf.JeRel32(0); slowPatches.Add(buf.Position - 4)
        let immPos = buf.Position
        patchRel32 buf jneImm immPos
        patchRel32 buf jeZero immPos
        // Fast hit: push R11 into stack cache, then jump over slow block
        let oldDepth = emitter.StackCacheDepth
        emitPushCachedRaxResult emitter (fun () -> buf.MovRegReg(Reg.RAX, Reg.R11))
        buf.JmpRel32(0)
        let jmpDone = buf.Position - 4
        // Slow fallback: restore pre-push StackCacheDepth, flush, call slow word, then restore expected depth!
        let slowPos = buf.Position
        for p in slowPatches do patchRel32 buf p slowPos
        let savedDepth = emitter.StackCacheDepth
        emitter.StackCacheDepth <- oldDepth
        emitSlowCall ()
        if savedDepth >= 1 then
            buf.MovRegMemDisp8(Reg.RAX, Reg.R13, -8y)
        if savedDepth >= 2 then
            buf.MovRegMemDisp8(Reg.RDX, Reg.R13, -16y)
        emitter.StackCacheDepth <- savedDepth
        patchRel32 buf jmpDone buf.Position
    else
        emitSlowCall ()

let private emitGlobalBindingReadInline jit emitter name =
    // Global reads are a single-value push. The optional effect check catches
    // rare JIT-word paths that fail to materialize that push before a later
    // call observes an under-depth stack.
    let icSlotAddr = getOrAllocGlobalICSlot name
    emitThreadedCallWithValueStackEffect emitter (getGlobalBindingReadICWord jit) 8 (fun () ->
        emitter.Buffer.MovImm32(Reg.RAX, (uint32 (getNameSymbol name)))
        emitter.Buffer.MovImm64(Reg.R9, uint64 icSlotAddr))

let private emitLoadNameInline jit emitter name =
    match bindingRef emitter name with
    | StackLocal ->
        let disp = localRootDisp emitter name
        emitPushCachedRaxResult emitter (fun () ->
            emitter.Buffer.MovRegMemDisp32(Reg.RAX, Reg.RBP, disp))
    | LocalEnv slot ->
        emitLoadEnvSlotInline emitter 0 slot
    | ParentEnv(depth, slot) ->
        emitLoadEnvSlotInline emitter depth slot
    | Global ->
        emitGlobalBindingReadInline jit emitter name

let private emitPushGlobalThisInline emitter =
    if stackCacheActive emitter then
        emitStackCachePushWord emitter getPushGlobalThisCachedWord
    else
        emitThreadedCall emitter (getPushGlobalThisWord emitter.Jit)

let private emitPushThisInline emitter =
    markThisRooted emitter
    if emitter.FunctionIndex.IsSome then
        emitPushCachedRaxResult emitter (fun () ->
            emitter.Buffer.MovRegMemDisp8(Reg.RAX, Reg.RBP, 16y))
    else
        emitLoadCurrentThisInline emitter
        emitPushExistingRaxCachedFromK0 emitter

let private emitCreateArrayFromStackInline emitter count =
    emitFlushStackCache emitter
    emitter.Buffer.MovImm32(Reg.R8, (uint32 count))
    emitThreadedCallNoLiveCache emitter (getArrayFromStackWord emitter.Jit)

let private emitCountedCallInline emitter count fixedSlots word =
    if count > maxCallArgumentCount then
        // The target, receiver, and all argument expressions have already run.
        // Do not truncate the count, allocate a malformed array, or enter the callee.
        emitFlushStackCache emitter
        emitter.Buffer.SubImm32(Reg.R13, ((count + fixedSlots) * 8))
        emitNullaryBuiltinInline emitter "js_throw_range_error"
    else
        emitThreadedCallWithValueStackEffect emitter word (-((count + fixedSlots - 1) * 8)) (fun () ->
            emitter.Buffer.MovImm32(Reg.R8, (uint32 count)))

let private emitCallFromStackInline emitter count =
    emitCountedCallInline emitter count 2 (getCallFromStackWord emitter.Jit)

let private emitCallNoThisFromStackInline emitter count kind =
    let word =
        match kind with
        | Construct -> getConstructNoThisFromStackWord emitter.Jit
        | _ -> getCallNoThisFromStackWord emitter.Jit
    emitCountedCallInline emitter count 1 word

let private emitObjectLiteralStaticInline emitter descriptorAddr =
    emitFlushStackCache emitter
    emitter.Buffer.MovImm64(Reg.R8, uint64 descriptorAddr)
    emitThreadedCallNoLiveCache emitter (getObjectLiteralStaticWord emitter.Jit)

let private emitMethodNamedReadICInline emitter nameSymbol (icSlotAddr: int64) =
    emitFlushStackCache emitter
    emitter.Buffer.MovImm32(Reg.RAX, (uint32 nameSymbol))
    emitter.Buffer.MovImm64(Reg.R9, uint64 icSlotAddr)
    emitThreadedCallNoLiveCache emitter (getMethodNamedReadICWord emitter.Jit)

let private emitMethodValueReadInline emitter =
    emitThreadedCall emitter (getMethodValueReadWord emitter.Jit)

let private emitComputedWriteInlineStrictness jit emitter key strict =
    let icSlotAddr = allocDynamicWriteICSlot()
    if stackCacheActive emitter && emitter.StackCacheDepth > 0 && not effectCheckEnabledLazy.Value then
        let depth = min 2 emitter.StackCacheDepth
        emitter.Buffer.MovImm64(Reg.R9, uint64 icSlotAddr)
        emitThreadedCallStackCacheAware emitter (getSemanticWriteICWordCached jit strict depth false)
        emitter.StackCacheDepth <- 1
    else
        emitFlushStackCache emitter
        emitter.Buffer.MovImm32(Reg.RAX, (uint32 (propertyKeyOperand key)))
        emitter.Buffer.MovImm64(Reg.R9, uint64 icSlotAddr)
        emitThreadedCallNoLiveCache emitter (if strict then getStrictWriteICWord jit else getSemanticWriteICWord jit)

let private emitComputedWriteVoidInlineStrictness jit emitter strict =
    let icSlotAddr = allocDynamicWriteICSlot()
    let depth =
        if stackCacheActive emitter then min 2 emitter.StackCacheDepth
        else 0
    emitter.Buffer.MovImm64(Reg.R9, uint64 icSlotAddr)
    if depth > 0 then
        emitThreadedCallStackCacheAware emitter (getSemanticWriteICWordCached jit strict depth true)
    else
        emitThreadedCallNoLiveCache emitter (getSemanticWriteICWordCached jit strict 0 true)
    emitter.StackCacheDepth <- 0

let private emitComputedWriteInline jit emitter key =
    emitComputedWriteInlineStrictness jit emitter key false

let private emitComputedReadInline jit emitter key =
    let icSlotAddr = allocDynamicReadICSlot()
    if stackCacheActive emitter && emitter.StackCacheDepth > 0 && not effectCheckEnabledLazy.Value then
        let depth = min 2 emitter.StackCacheDepth
        emitter.Buffer.MovImm64(Reg.R9, uint64 icSlotAddr)
        emitThreadedCallStackCacheAware emitter (getSemanticReadCachedWord jit depth)
        emitter.StackCacheDepth <- 1
    else
        emitFlushStackCache emitter
        emitter.Buffer.MovImm32(Reg.RAX, (uint32 (propertyKeyOperand key)))
        emitter.Buffer.MovImm64(Reg.RDX, uint64 icSlotAddr)
        emitThreadedCallNoLiveCache emitter (getSemanticReadWord jit)

let private emitPushFunctionObjectInline emitter funcIdx nameBits =
    let funcIdxSmiBits = int64 ((funcIdx <<< 3) ||| 1)
    // Function layout is shared with the runtime:
    // [header][funcIdx][companion object][name][B4 env]
    emitFlushStackCache emitter
    emitter.Buffer.MovImm32(Reg.R10, (uint32 (int32 funcIdxSmiBits)))
    emitter.Buffer.MovImm32(Reg.R9, (uint32 (int32 nameBits)))
    emitThreadedCallNoLiveCache emitter (getFunctionObjectWord emitter.Jit)

let private emitStoreLocalInline emitter name =
    match bindingRef emitter name with
    | StackLocal when stackCacheActive emitter && emitter.StackCacheDepth > 0 ->
        emitter.Buffer.MovMemDisp32Reg(Reg.RBP, (localRootDisp emitter name), Reg.RAX)
    | StackLocal ->
        emitFlushStackCache emitter
        emitter.Buffer.MovRegMemDisp8(Reg.RAX, Reg.R13, -8y)
        emitter.Buffer.MovMemDisp32Reg(Reg.RBP, (localRootDisp emitter name), Reg.RAX)
    | _ ->
        emitFlushStackCache emitter
        emitter.Buffer.MovRegMemDisp8(Reg.RAX, Reg.R13, -8y)
        emitStoreRaxToBinding emitter name

let private emitStoreTopToTempInline emitter name =
    if stackCacheActive emitter && emitter.StackCacheDepth > 0 then
        ()
    else
        emitFlushStackCache emitter
        emitter.Buffer.MovRegMemDisp8(Reg.RAX, Reg.R13, -8y)
    let disp = localRootDisp emitter name
    emitter.Buffer.MovMemDisp32Reg(Reg.RBP, disp, Reg.RAX)
    emitDropInline emitter

let private emitPushTempInline emitter name =
    let disp = localRootDisp emitter name
    if stackCacheActive emitter then
        emitPushCachedRaxResult emitter (fun () ->
            emitter.Buffer.MovRegMemDisp32(Reg.RAX, Reg.RBP, disp))
    else
        emitter.Buffer.MovRegMemDisp32(Reg.RAX, Reg.RBP, disp)
        emitPushRaxMemoryInline emitter

let private emitStoreRawToTempInline emitter name reg =
    let disp = localDisp emitter name
    emitter.Buffer.MovMemDisp32Reg(Reg.RBP, disp, reg)

let private emitStoreTaggedRegToTempInline emitter name reg =
    let disp = localRootDisp emitter name
    emitter.Buffer.MovMemDisp32Reg(Reg.RBP, disp, reg)

let private emitLoadTempToRegInline emitter name reg =
    let disp = localDisp emitter name
    emitter.Buffer.MovRegMemDisp32(reg, Reg.RBP, disp)

let private emitArrayLenSmiToTempInline emitter iterTemp lenTemp =
    emitFlushStackCache emitter
    emitLoadTempToRegInline emitter iterTemp Reg.RAX
    emitter.Buffer.AddRegReg(Reg.RAX, Reg.R14)
    emitter.Buffer.Mov32RegMemDisp32(Reg.RCX, Reg.RAX, 0)
    emitter.Buffer.ShrImm(Reg.RCX, 16)
    emitter.Buffer.ShlImm(Reg.RCX, 3)
    emitter.Buffer.OrImm32(Reg.RCX, 1)
    emitStoreRawToTempInline emitter lenTemp Reg.RCX

let private emitArrayGetToStackInline emitter iterTemp idxTemp =
    emitFlushStackCache emitter
    emitLoadTempToRegInline emitter iterTemp Reg.RDX
    emitter.Buffer.AddRegReg(Reg.RDX, Reg.R14)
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
        emitInlineAllocationLimitCheck emitter objectSize
        emitter.Buffer.MovRegReg(Reg.RAX, Reg.R12)
        emitter.Buffer.Emit(subRegReg Reg.RAX Reg.R14)
        emitter.Buffer.MovImm64(Reg.RCX, (uint64 (b4EnvHeaderBits objectSlots)))
        emitter.Buffer.MovMemDisp32Reg32(Reg.R12, 0, Reg.RCX)  // gc-store: fresh
        emitter.Buffer.MovRegMemDisp32(Reg.RCX, Reg.RBP, envFrameDisp)
        emitter.Buffer.MovMemDisp32Reg32(Reg.R12, 4, Reg.RCX)  // gc-store: fresh
        for i = 0 to slotCount - 1 do
            emitter.Buffer.MovImm64(Reg.RCX, (uint64 Js.Value.Tagged.jsUndefined))
            emitter.Buffer.MovMemDisp32Reg32(Reg.R12, (8 + i * 4), Reg.RCX)  // gc-store: fresh
        emitter.Buffer.AddImm32(Reg.R12, objectSize)
        emitter.Buffer.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
        emitter.Buffer.MovMemDisp32Reg(Reg.RBP, envFrameDisp, Reg.RAX)

let private emitCloneEnvInline emitter =
    let slotCount = emitter.Layout.EnvSlots.Count
    if slotCount > 0 then
        let objectSlots = 1 + slotCount
        let objectSize = align8 (8 + slotCount * 4)
        emitInlineAllocationLimitCheck emitter objectSize
        emitter.Buffer.Mov32RegMemDisp32(Reg.RAX, Reg.RBP, envFrameDisp)
        emitBuiltinCall1Rax emitter (getBuiltinAddr "normalize_heap_value")
        emitter.Buffer.MovMemDisp32Reg32(Reg.RBP, envFrameDisp, Reg.RAX)
        emitter.Buffer.MovRegReg(Reg.R11, Reg.RAX)
        emitter.Buffer.AddRegReg(Reg.R11, Reg.R14)
        emitter.Buffer.MovRegReg(Reg.RAX, Reg.R12)
        emitter.Buffer.Emit(subRegReg Reg.RAX Reg.R14)
        emitter.Buffer.MovImm64(Reg.RCX, (uint64 (b4EnvHeaderBits objectSlots)))
        emitter.Buffer.MovMemDisp32Reg32(Reg.R12, 0, Reg.RCX)  // gc-store: fresh
        emitter.Buffer.Mov32RegMemDisp32(Reg.RCX, Reg.R11, 4)
        emitter.Buffer.MovMemDisp32Reg32(Reg.R12, 4, Reg.RCX)  // gc-store: fresh
        for i = 0 to slotCount - 1 do
            emitter.Buffer.Mov32RegMemDisp32(Reg.RCX, Reg.R11, (8 + i * 4))
            emitter.Buffer.MovMemDisp32Reg32(Reg.R12, (8 + i * 4), Reg.RCX)  // gc-store: fresh
        emitter.Buffer.AddImm32(Reg.R12, objectSize)
        emitter.Buffer.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
        emitter.Buffer.MovMemDisp32Reg(Reg.RBP, envFrameDisp, Reg.RAX)

let private emitInitializeRestParameterInline emitter fixedArgCount restName =
    emitter.Buffer.MovRegMemDisp8(Reg.R8, Reg.RBP, 24y)
    emitter.Buffer.SubImm32(Reg.R8, (fixedArgCount + 1))
    emitter.Buffer.XorRegReg(Reg.R9, Reg.R9)
    emitter.Buffer.CmpRegReg(Reg.R8, Reg.R9)
    emitter.Buffer.Emit(X64.cmovl Reg.R8 Reg.R9)

    // Room for the rest array (8 + 4 * count, rounded up)? The arguments it copies
    // are still in the caller-pushed area; the collection word covers that area.
    emitter.Buffer.MovRegReg(Reg.RAX, Reg.R8)
    emitter.Buffer.ShlImm(Reg.RAX, 2)
    emitter.Buffer.AddImm32(Reg.RAX, 15)
    emitter.Buffer.Emit(andImm32 Reg.RAX -8)
    emitter.Buffer.AddRegReg(Reg.RAX, Reg.R12)
    emitter.Buffer.MovRegMemDisp32(Reg.RCX, Reg.R14, allocEndDisp)
    emitter.Buffer.CmpRegReg(Reg.RAX, Reg.RCX)
    emitter.Buffer.Emit(X64.jleRel32 0)
    let restRoomPatch = emitter.Buffer.Position - 4
    emitter.Buffer.Push(Reg.R8)
    emitter.Buffer.SubImm32(Reg.RSP, 8)
    emitter.Buffer.MovImm64(Reg.RAX, (uint64 (getCollectForInlineAllocationWord emitter)))
    emitter.Buffer.Emit(X64.callReg Reg.RAX)
    emitter.Buffer.AddImm32(Reg.RSP, 8)
    emitter.Buffer.Pop(Reg.R8)
    emitter.Buffer.MovRegReg(Reg.R9, Reg.R8)
    emitter.Buffer.ShlImm(Reg.R9, 2)
    emitter.Buffer.AddImm32(Reg.R9, 15)
    emitter.Buffer.Emit(andImm32 Reg.R9 -8)
    emitAllocationHardLimitCheck emitter.Buffer Reg.R9 0
    patchRel32 emitter.Buffer restRoomPatch emitter.Buffer.Position

    emitter.Buffer.MovRegReg(Reg.RDX, Reg.R12)
    emitter.Buffer.MovRegReg(Reg.RAX, Reg.R8)
    emitter.Buffer.ShlImm(Reg.RAX, 16)
    emitter.Buffer.MovImm64(Reg.R9, 0x4204UL)
    emitter.Buffer.Emit(orRegReg Reg.RAX Reg.R9)
    emitter.Buffer.MovMemDisp32Reg32(Reg.RDX, 0, Reg.RAX)  // gc-store: fresh
    emitter.Buffer.MovRegReg(Reg.RAX, Reg.R8)
    emitter.Buffer.ShlImm(Reg.RAX, 3)
    emitter.Buffer.MovImm64(Reg.R9, 1UL)
    emitter.Buffer.Emit(orRegReg Reg.RAX Reg.R9)
    emitter.Buffer.MovMemDisp32Reg32(Reg.RDX, 4, Reg.RAX)  // gc-store: fresh

    emitter.Buffer.XorRegReg(Reg.RCX, Reg.RCX)
    let loopPos = emitter.Buffer.Position
    emitter.Buffer.CmpRegReg(Reg.R8, Reg.RCX)
    emitter.Buffer.Emit(X64.jleRel32 0)
    let donePatch = emitter.Buffer.Position - 4
    emitter.Buffer.MovRegReg(Reg.R9, Reg.RCX)
    emitter.Buffer.AddImm32(Reg.R9, fixedArgCount)
    emitter.Buffer.ShlImm(Reg.R9, 3)
    emitter.Buffer.AddRegReg(Reg.R9, Reg.RBP)
    emitter.Buffer.AddImm32(Reg.R9, 40)
    emitter.Buffer.Emit(movRegMem Reg.RSI Reg.R9)
    emitter.Buffer.Emit(movMemSibDisp8Reg32 Reg.RDX Reg.RCX 4 8y Reg.RSI)  // gc-store: fresh
    emitter.Buffer.AddImm32(Reg.RCX, 1)
    let backPatch = emitter.Buffer.Position
    emitter.Buffer.JmpRel32(0)
    patchRel32FromAfterOperand emitter (backPatch + 1) loopPos
    patchRel32 emitter.Buffer donePatch emitter.Buffer.Position

    emitter.Buffer.MovRegReg(Reg.RAX, Reg.RDX)
    emitter.Buffer.Emit(subRegReg Reg.RAX Reg.R14)
    emitter.Buffer.MovRegReg(Reg.R10, Reg.RAX)
    emitter.Buffer.MovRegReg(Reg.R9, Reg.R8)
    emitter.Buffer.ShlImm(Reg.R9, 2)
    emitter.Buffer.AddImm32(Reg.R9, 15)
    emitter.Buffer.Emit(andImm32 Reg.R9 -8)
    emitter.Buffer.AddRegReg(Reg.R12, Reg.R9)
    emitter.Buffer.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitter.Buffer.MovRegReg(Reg.RAX, Reg.R10)
    emitStoreRaxToBinding emitter restName

let private emitRestFrameLengthToRaxInline emitter =
    emitter.Buffer.MovRegMemDisp8(Reg.RAX, Reg.RBP, 24y)
    emitter.Buffer.SubImm32(Reg.RAX, (emitter.Parameters.Length + 1))
    emitter.Buffer.XorRegReg(Reg.R8, Reg.R8)
    emitter.Buffer.CmpRegReg(Reg.RAX, Reg.R8)
    emitter.Buffer.Emit(X64.cmovl Reg.RAX Reg.R8)
    emitter.Buffer.ShlImm(Reg.RAX, 3)
    emitter.Buffer.OrImm32(Reg.RAX, 1)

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
    emitter.Buffer.MovRegMemDisp32(Reg.RAX, Reg.RBP, disp)

/// Prologue half of the constant-index rest reads: a jump to the copy stub, which
/// can only be emitted after the body (the set of indices is known then).
let private emitRestFrameCopyJump emitter =
    if not (Set.isEmpty emitter.RestFrameReadNames) then
        emitFlushStackCache emitter
        emitter.Buffer.JmpRel32(0)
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
            emitter.Buffer.MovRegMemDisp8(Reg.RAX, Reg.RBP, 24y)
            emitter.Buffer.CmpImm32(Reg.RAX, (argIndex + 2))
            emitter.Buffer.Emit(X64.jlRel32 0)
            donePatches.Add(emitter.Buffer.Position - 4)
            emitter.Buffer.MovRegMemDisp32(Reg.RAX, Reg.RBP, (40 + argIndex * 8))
            emitter.Buffer.MovMemDisp32Reg(Reg.RBP, kv.Value, Reg.RAX)
        for patch in donePatches do
            patchRel32 emitter.Buffer patch emitter.Buffer.Position
        emitter.Buffer.JmpRel32(0)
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
    buf.MovRegMemDisp8(Reg.RDX, Reg.RSP, 24y)
    buf.MovMemDisp32Reg(Reg.R14, gcRootSpillBaseDisp, Reg.RDX)
    buf.TestRegReg(Reg.RDX, Reg.RDX)
    let jeNoRootFramePatch = buf.Position
    buf.JeRel32(0)
    buf.MovRegMemDisp8(Reg.R9, Reg.RDX, 8y)
    let jmpRootCountDonePatch = buf.Position
    buf.JmpRel32(0)
    let noRootFramePos = buf.Position
    patchRel32 buf (jeNoRootFramePatch + 2) noRootFramePos
    buf.XorRegReg(Reg.R9, Reg.R9)
    let rootCountDonePos = buf.Position
    patchRel32 buf (jmpRootCountDonePatch + 1) rootCountDonePos
    buf.MovMemDisp32Reg(Reg.R14, gcRootSpillCountDisp, Reg.R9)
    buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
    buf.MovRegMemDisp8(Reg.RBP, Reg.RSP, 16y)
    buf.MovRegMemDisp8(Reg.R13, Reg.RSP, 32y)
    buf.MovRegMemDisp8(Reg.R14, Reg.RSP, 40y)
    buf.MovRegMemDisp8(Reg.R15, Reg.RSP, 48y)
    buf.MovRegMemDisp8(Reg.R8, Reg.RSP, 56y)
    buf.XorRegReg(Reg.RDX, Reg.RDX)
    buf.MovMemDisp32Reg(Reg.R14, exceptionValueDisp, Reg.RDX)
    buf.Emit(jmpReg Reg.R8)

let private emitPushExceptionHandlerInline emitter =
    emitter.Buffer.MovRegMemDisp32(Reg.RDX, Reg.R14, exceptionHandlerChainDisp)
    // Allocate 64 bytes (was 56).  Frame uses offsets 0..48 (7 qwords); the
    // 8-byte tail at [rsp+56] is unused padding to keep RSP 16-byte aligned
    // for downstream threaded calls.  56 = 8 mod 16 would shift body-RSP off
    // SysV pre-CALL alignment for every threaded call inside a try block.
    emitter.Buffer.SubImm32(Reg.RSP, 64)
    emitter.Buffer.Emit(movMemReg Reg.RSP Reg.RDX)
    let restoreStubPatch = emitLeaRipRel32Placeholder emitter.Buffer Reg.RDX
    emitter.Buffer.MovMemDisp8Reg(Reg.RSP, 8y, Reg.RDX)
    emitter.Buffer.MovMemDisp8Reg(Reg.RSP, 16y, Reg.RBP)
    emitter.Buffer.MovRegMemDisp32(Reg.RDX, Reg.R14, gcRootSpillBaseDisp)
    emitter.Buffer.MovMemDisp8Reg(Reg.RSP, 24y, Reg.RDX)
    emitter.Buffer.MovMemDisp8Reg(Reg.RSP, 32y, Reg.R13)
    emitter.Buffer.MovMemDisp8Reg(Reg.RSP, 40y, Reg.R14)
    emitter.Buffer.MovMemDisp8Reg(Reg.RSP, 48y, Reg.R15)
    let catchTargetPatch = emitLeaRipRel32Placeholder emitter.Buffer Reg.RDX
    emitter.Buffer.MovMemDisp8Reg(Reg.RSP, 56y, Reg.RDX)
    emitter.Buffer.MovMemDisp32Reg(Reg.R14, exceptionHandlerChainDisp, Reg.RSP)
    emitRspCheckSave emitter.Buffer
    restoreStubPatch, catchTargetPatch

let private emitPopExceptionHandlerInline emitter =
    emitter.Buffer.Emit(movRegMem Reg.RDX Reg.RSP)
    emitter.Buffer.MovMemDisp32Reg(Reg.R14, exceptionHandlerChainDisp, Reg.RDX)
    emitter.Buffer.AddImm32(Reg.RSP, 64)
    emitRspCheckSave emitter.Buffer

let private emitPopActiveExceptionHandlersInline emitter =
    for _ = 1 to emitter.ActiveExceptionHandlers do
        emitPopExceptionHandlerInline emitter

let private emitGlobalNamedStore jit emitter name =
    let icSlotAddr = getOrAllocGlobalICSlot name
    emitFlushStackCache emitter
    emitter.Buffer.MovImm32(Reg.RAX, (uint32 (getNameSymbol name)))
    emitter.Buffer.MovImm64(Reg.R9, uint64 icSlotAddr)
    emitThreadedCallNoLiveCache emitter (getSemanticGlobalNamedWriteICWord jit)

let private emitGlobalVarDeclare jit emitter name =
    emitFlushStackCache emitter
    emitter.Buffer.MovImm32(Reg.RAX, (uint32 (getNameSymbol name)))
    emitThreadedCallNoLiveCache emitter (getGlobalVarDeclareWord jit)

let private emitGlobalDeclaration jit emitter mode name =
    emitFlushStackCache emitter
    emitter.Buffer.MovImm32(Reg.RAX, (uint32 (getNameSymbol name)))
    emitThreadedCallNoLiveCache emitter (getGlobalDeclarationWord jit mode)

let private emitGlobalLexicalInit jit emitter name =
    emitFlushStackCache emitter
    emitter.Buffer.MovImm32(Reg.RAX, (uint32 (getNameSymbol name)))
    emitThreadedCallNoLiveCache emitter (getGlobalLexicalInitWord jit)
    emitDropInline emitter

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
        emitter.Buffer.MovMemDisp32Reg(Reg.RBP, (localRootDisp emitter name), Reg.RAX)
        emitDropInline emitter
    | StackLocal ->
        emitFlushStackCache emitter
        emitter.Buffer.SubImm32(Reg.R13, 8)
        emitter.Buffer.MovRegMemDisp8(Reg.RAX, Reg.R13, 0y)
        emitter.Buffer.MovMemDisp32Reg(Reg.RBP, (localRootDisp emitter name), Reg.RAX)
    | _ ->
        emitStoreLocalInline emitter name
        emitGlobalNamedStoreIfNeeded jit emitter name
        emitDropInline emitter

let private emitInitializeUndefinedAndDropInline jit emitter name =
    match bindingRef emitter name with
    | StackLocal ->
        emitInitLocalUndefinedDispInline emitter (localRootDisp emitter name)
    | _ ->
        emitPushUndefinedInline emitter
        emitStoreLocalAndDropInline jit emitter name

let private emitJumpInline emitter =
    emitFlushStackCache emitter
    let pos = emitter.Buffer.Position
    emitter.Buffer.JmpRel32(0)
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
    emitter.Buffer.MovImm64(Reg.RDX, (uint64 (Js.Value.Tagged.mkSmi kind)))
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
        emitter.Buffer.SubImm32(Reg.R13, 8)
        emitter.StackCacheDepth <- 0
    else
        emitFlushStackCache emitter
        emitter.Buffer.SubImm32(Reg.R13, 8)
        emitter.Buffer.MovRegMemDisp8(Reg.RAX, Reg.R13, 0y)
    emitter.Buffer.CmpImm32(Reg.RAX, (int32 (Js.Value.Tagged.mkBool true)))
    emitter.Buffer.JeRel32(0)
    emitter.Buffer.Position - 4

let private patchRel32Operands emitter patches targetPos =
    for patch in patches do
        patchRel32FromAfterOperand emitter patch targetPos

let private emitTestRaxFalsyPatches (emitter: ThreadedEmitter) =
    let buf = emitter.Buffer
    buf.MovRegReg(Reg.RCX, Reg.RAX)
    buf.Emit(X64.truncate32 Reg.RCX)
    // Immediate falsy: 0 (raw), 1 (Smi 0), 2 (null), 3 (undefined), 4 (false).
    buf.Emit(X64.cmpImmBest Reg.RCX 4)
    buf.Emit([| 0x0Fuy; 0x86uy; 0uy; 0uy; 0uy; 0uy |])  // jbe rel32 falsy
    let jbeFalsy = buf.Position - 4
    // Non-heap tags > 4 (true, non-zero Smi, Symbol) are always truthy.
    buf.Emit(andImm32 Reg.RCX 7)
    buf.JneRel32(0)
    let jneTruthy = buf.Position - 4
    // Heap pointer: out-of-line check preserves RAX/RDX/R13 and returns ECX=1 iff falsy.
    buf.MovImm64(Reg.R11, uint64 (getHeapIsFalsyWord emitter.Jit))
    buf.Emit(callThreadedWord)
    buf.TestRegReg(Reg.RCX, Reg.RCX)
    buf.JneRel32(0)
    let jnzHeapFalsy = buf.Position - 4
    patchRel32 buf jneTruthy buf.Position
    [ jbeFalsy; jnzHeapFalsy ]

let private emitJumpIfFalseInline emitter =
    if stackCacheActive emitter && emitter.StackCacheDepth >= 1 then
        if emitter.StackCacheDepth >= 2 then
            emitter.Buffer.MovMemDisp8Reg(Reg.R13, -16y, Reg.RDX)
        emitter.Buffer.SubImm32(Reg.R13, 8)
        emitter.StackCacheDepth <- 0
    else
        emitFlushStackCache emitter
        emitter.Buffer.SubImm32(Reg.R13, 8)
        emitter.Buffer.MovRegMemDisp8(Reg.RAX, Reg.R13, 0y)
    emitTestRaxFalsyPatches emitter

let private emitAndKeepFalseInline emitter =
    emitFlushStackCache emitter
    emitter.Buffer.MovRegMemDisp8(Reg.RAX, Reg.R13, -8y)
    let falsePatches = emitTestRaxFalsyPatches emitter
    emitter.Buffer.SubImm32(Reg.R13, 8)
    falsePatches

let private emitOrKeepTrueInline emitter =
    emitFlushStackCache emitter
    emitter.Buffer.MovRegMemDisp8(Reg.RAX, Reg.R13, -8y)
    let falsePatches = emitTestRaxFalsyPatches emitter
    let keepLeftPatch = emitJumpInline emitter
    patchRel32Operands emitter falsePatches emitter.Buffer.Position
    emitter.Buffer.SubImm32(Reg.R13, 8)
    keepLeftPatch

let private emitNullishKeepInline emitter =
    emitFlushStackCache emitter
    emitter.Buffer.MovRegMemDisp8(Reg.RAX, Reg.R13, -8y)
    emitter.Buffer.MovRegReg(Reg.RCX, Reg.RAX)
    emitter.Buffer.Emit(X64.truncate32 Reg.RCX)
    emitter.Buffer.CmpImm32(Reg.RCX, (int32 Js.Value.Tagged.jsUndefined))
    emitter.Buffer.JeRel32(0)
    let jeUndefined = emitter.Buffer.Position - 4
    emitter.Buffer.CmpImm32(Reg.RCX, (int32 Js.Value.Tagged.jsNull))
    emitter.Buffer.JeRel32(0)
    let jeNull = emitter.Buffer.Position - 4
    let keepLeftPatch = emitJumpInline emitter
    let nullishPos = emitter.Buffer.Position
    patchRel32 emitter.Buffer jeUndefined nullishPos
    patchRel32 emitter.Buffer jeNull nullishPos
    emitter.Buffer.SubImm32(Reg.R13, 8)
    keepLeftPatch

let private emitUnsupported jit emitter =
    emitter.UnsupportedCount <- emitter.UnsupportedCount + 1
    emitThreadedCall emitter (getUnsupportedWord jit)

let private forLoopTargetName = function
    | Some(SVarDecl [{ Name = name }]) -> Some name
    | Some(SExpr(EVar name)) -> Some name
    | _ -> None

let private loopNeedsCapturedLexicalClone emitter init =
    match init with
    | None -> false
    | Some stmt ->
        not (Walk.run (Walk.single (Walk.Statement stmt)) (fun push node ->
            match node with
            | Walk.Statement(SBlock body) -> Walk.body body push; true
            | Walk.Statement(SVarDecl decls) ->
                decls |> List.forall (fun decl ->
                    match decl.Kind, bindingRef emitter decl.Name with
                    | (Let | Const), LocalEnv _ -> false
                    | _ -> true)
            | _ -> true))

/// At this point the iteration's step (for) or test (do/while) has already
/// executed. There is no operand stack to translate. The canonical side entry
/// receives the current bindings as JS arguments and owns the *rest of the
/// function*, including the statements after the loop. Nothing returns to its
/// baseline loop header on the promoted path.
let private emitBackedgeProbe (emitter: ThreadedEmitter) siteId loop =
    match emitter.Tiering, emitter.Layout.Function, emitter.FunctionIndex with
    | Some options, Some fn, Some ftIdx when options.BackedgeThreshold > 0 ->
        let reason =
            if fn.Kind <> Ordinary || fn.RestParameter.IsSome then Some "suspendable or rest-parameter frame"
            elif emitter.ActiveExceptionHandlers <> 0 || not emitter.FinallyStack.IsEmpty then Some "live handler"
            elif emitter.Layout.NeedsEnv ||
                 (emitter.Layout.Bindings.Values |> Seq.exists (function ParentEnv _ -> true | _ -> false)) then
                Some "captured or parent environment"
            elif not (fn.Body |> List.exists (function SLoop(id, _, _, _, _, _) -> id = siteId | _ -> false)) then
                Some "not a direct function-body loop"
            else None
        match reason with
        | Some why ->
            if options.Trace then
                eprintfn "[tier-skip] backedge FuncId=%d siteId=%d: %s" fn.FuncId siteId why
        | None ->
            let names = emitter.SnapshotLocals
            let site =
                registerTierSite options.BackedgeThreshold fn.FuncId ftIdx (Some siteId) options.Trace
                    (options.CompileLoop fn loop names) ignore
            let buf = emitter.Buffer
            emitFlushStackCache emitter
            emitValueStackAtBaseCheck buf
            // Both caller-pushed values are live at the transfer, including
            // across any collecting call made earlier in the baseline body.
            markThisRooted emitter
            markLocalRootDisp emitter 32
            buf.MovImm64(Reg.R11, (uint64 (tierCellAddress site)))
            buf.MovRegMemDisp8(Reg.RAX, Reg.R11, 8y)
            buf.TestRegReg(Reg.RAX, Reg.RAX)
            buf.JneRel32(0)
            let alreadyCompiled = buf.Position - 4
            buf.Emit(movRegMem Reg.RCX Reg.R11)
            buf.CmpImm32(Reg.RCX, 0)
            buf.Emit(X64.jleRel32 0)
            let disabled = buf.Position - 4
            buf.SubImm32(Reg.RCX, 1)
            buf.Emit(movMemReg Reg.R11 Reg.RCX)
            buf.JneRel32(0)
            let cold = buf.Position - 4

            // Compilation may allocate. Re-read the receiver, callee and
            // every binding from the rewritten frame, not from old registers.
            emitPushValueStackRootFrame buf 0
            emitTierCompileCall buf site
            emitPopRootDescriptor buf
            buf.TestRegReg(Reg.RAX, Reg.RAX)
            buf.JeRel32(0)
            let declined = buf.Position - 4
            patchRel32 buf alreadyCompiled buf.Position

            // JS-call entry: receiver, count (including the closure), closure,
            // then the canonical locals. No JS heap allocation or safepoint
            // occurs while building this area. Past the call, the baseline
            // activation needs only its native return metadata; the optimized
            // frame owns and traces the live JS values.
            let pushed = names.Length + 3
            let aligned = (pushed + 1) &&& ~~~1
            if aligned <> pushed then buf.SubImm32(Reg.RSP, 8)
            for name in List.rev names do
                buf.Mov32RegMemDisp32(Reg.RCX, Reg.RBP, (localRootDisp emitter name))
                buf.Emit(X64.movsxd Reg.RCX)
                buf.Push(Reg.RCX)
            buf.Mov32RegMemDisp32(Reg.RCX, Reg.RBP, 32)
            buf.Push(Reg.RCX)
            buf.MovImm64(Reg.RCX, (uint64 (names.Length + 1)))
            buf.Push(Reg.RCX)
            buf.Mov32RegMemDisp32(Reg.RCX, Reg.RBP, thisFrameDisp)
            buf.Push(Reg.RCX)
            buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
            buf.MovRegReg(Reg.R13, Reg.R14)
            buf.SubImm32(Reg.R13, contextSize)
            buf.Emit(X64.callReg Reg.RAX)
            buf.AddImm32(Reg.RSP, (aligned * 8))
            buf.Emit(X64.truncate32 Reg.RAX)
            emitReturnRaxWithEpilogue emitter
            for patch in [disabled; cold; declined] do patchRel32 buf patch buf.Position
    | _ -> ()

// ---------------------------------------------------------------------------
// Suspension (docs/SUSPENSION-DESIGN.md, stage S2)
// ---------------------------------------------------------------------------

module CoroLayout = Js.QuoteLang.CoroutineLayout

/// The activation of the running frame. A rooted frame temp, so every saved frame
/// carries it and a resumed frame gets it back with the rest of the locals.
let private coroActTemp = "$b4$coro_act"
/// The callee, captured at the top of the normal entry: the caller-pushed copy at
/// [rbp+32] is not a GC root, this temp is. (`this` needs no temp: [rbp+16] is in the
/// root table of every function that reads it, and a resumed frame is called with
/// the activation's `this` - coroCreate stores it, generator / async resume pass it.)
let private coroCalleeTemp = "$b4$coro_callee"
let private coroFunctionTemp = "$b4$coro_fn"

/// JS_B4_SUSPEND_GC_STRESS=1: force a minor collection at every suspend (after the
/// frame is saved, before the frame is left) and at every resume (after the frame
/// is restored, before the resume request is delivered).
let private suspendGcStressLazy =
    lazy (System.Environment.GetEnvironmentVariable("JS_B4_SUSPEND_GC_STRESS") = "1")

let private runtimeContextSlotDisp (slot: int64) =
    int32 (Js.IR.RuntimeContextLayout.RuntimeContextHeapSlotsBase + slot * 8L - int64 contextSize)

/// Push an intrinsic kept in a runtime-context heap slot. The slot is a GC root and
/// is not reachable from page code, so this is not a name lookup.
let private emitPushRuntimeContextSlotInline (emitter: ThreadedEmitter) (slot: int64) =
    emitFlushStackCache emitter
    emitter.Buffer.Mov32RegMemDisp32(Reg.RAX, Reg.R14, (runtimeContextSlotDisp slot))
    emitPushRaxMemoryInline emitter

let private emitPushRealmIntrinsicInline (emitter: ThreadedEmitter) (index: int64) =
    emitFlushStackCache emitter
    emitter.Buffer.Mov32RegMemDisp32(Reg.RAX, Reg.R14, (runtimeContextSlotDisp Js.QuoteLang.JsHeap.RuntimeContextSlot.iteratorIntrinsics))
    emitter.Buffer.AddRegReg(Reg.RAX, Reg.R14)
    emitter.Buffer.Mov32RegMemDisp32(Reg.RAX, Reg.RAX, (coroSlotDisp index))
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
        emitter.Buffer.MovRegReg(Reg.R11, Reg.RSP)
        emitter.Buffer.AddImm32(Reg.R11, (64 * emitter.ActiveExceptionHandlers))
        emitter.Buffer.MovRegMemDisp8(Reg.R9, Reg.RBP, (int8 valueStackBaseDisp))
        emitter.Buffer.CmpRegReg(Reg.R11, Reg.R9)
        emitter.Buffer.Emit([| 0x74uy; 0x02uy |])  // je +2
        emitter.Buffer.Emit([| 0x0Fuy; 0x0Buy |])  // ud2

/// A JS function entered with RSP below Context.StackLimit throws RangeError "Maximum call
/// stack size exceeded" (the pre-built one: no allocation). The frame is complete here, so the
/// throw unwinds like any other from the body. A limit of 0 (no entry set one) never fires.
let private emitStackLimitCheck (emitter: ThreadedEmitter) =
    let buf = emitter.Buffer
    buf.MovRegMemDisp32(Reg.R11, Reg.R14, stackLimitDisp)
    buf.CmpRegReg(Reg.RSP, Reg.R11)
    let jaePatch = buf.Position
    buf.Emit(X64.jaeRel32 0)
    emitNullaryBuiltinInline emitter "js_throw_stack_overflow"
    patchRel32 buf (jaePatch + 2) buf.Position

/// The frame prologue shared by the normal entry and the resume entry.
let private emitFramePrologue (emitter: ThreadedEmitter) (funcIdx: int) =
    emitter.Buffer.Push(Reg.RBP)
    emitter.Buffer.MovRegReg(Reg.RBP, Reg.RSP)
    emitter.Buffer.Push(Reg.R12)
    emitter.Buffer.Push(Reg.R13)
    emitter.Buffer.Push(Reg.R14)
    emitter.Buffer.Push(Reg.R15)
    emitReserveStackFrame emitter
    emitEnterCurrentBaselineFtIdxInline emitter funcIdx
    emitInitializeRootMetadata emitter
    emitter.Buffer.MovRegReg(Reg.R13, Reg.RSP)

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
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.RBP, 40)
    buf.AddRegReg(Reg.RAX, Reg.R14)
    buf.Mov32RegMemDisp32(Reg.RCX, Reg.RAX, (coroSlotDisp CoroLayout.state))
    // I4: state must be a smi k with 0 <= k < siteCount.
    buf.MovRegReg(Reg.RDX, Reg.RCX)
    buf.Emit(andImm32 Reg.RDX 7)
    buf.CmpImm32(Reg.RDX, 1)
    buf.Emit([| 0x74uy; 0x02uy |])  // je +2
    buf.Emit([| 0x0Fuy; 0x0Buy |])  // ud2
    buf.ShrImm(Reg.RCX, 3)
    buf.CmpImm32(Reg.RCX, suspend.Sites.Count)
    buf.Emit([| 0x72uy; 0x02uy |])  // jb +2
    buf.Emit([| 0x0Fuy; 0x0Buy |])  // ud2
    buf.MovImm64(Reg.RDX, (uint64 (uint32 (Js.Value.Tagged.mkSmi (int CoroLayout.stateExecuting)))))
    buf.MovMemDisp32Reg32(Reg.RAX, (coroSlotDisp CoroLayout.state), Reg.RDX)  // gc-store: smi
    let tablePatch = emitLeaRipRel32Placeholder buf Reg.R11
    buf.Emit(movsxdRegMemSibDisp8 Reg.RCX Reg.R11 Reg.RCX 4 0y)
    buf.AddRegReg(Reg.R11, Reg.RCX)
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
            buf.Mov32RegMemDisp32(Reg.RAX, Reg.RBP, 40)
            buf.AddRegReg(Reg.RAX, Reg.R14)
            buf.Mov32RegMemDisp32(Reg.RAX, Reg.RAX, (coroSlotDisp CoroLayout.frame))
            emitThreadedCallUnchecked emitter (getRestoreSuspendFrameWord jit)
            if stackCheckEnabledLazy.Value then
                // I5: the handler chain head is the innermost record just pushed
                // (with none, it is the driver's protected-call record, outside
                // this frame), and the native stack holds exactly the re-pushed
                // records.
                if not site.Handlers.IsEmpty then
                    buf.MovRegMemDisp32(Reg.R11, Reg.R14, exceptionHandlerChainDisp)
                    buf.CmpRegReg(Reg.R11, Reg.RSP)
                    buf.Emit([| 0x74uy; 0x02uy |])  // je +2
                    buf.Emit([| 0x0Fuy; 0x0Buy |])  // ud2
                buf.MovRegReg(Reg.R11, Reg.RSP)
                buf.AddImm32(Reg.R11, (64 * site.Handlers.Length))
                buf.MovRegMemDisp8(Reg.R9, Reg.RBP, (int8 valueStackBaseDisp))
                buf.CmpRegReg(Reg.R11, Reg.R9)
                buf.Emit([| 0x74uy; 0x02uy |])  // je +2
                buf.Emit([| 0x0Fuy; 0x0Buy |])  // ud2
            buf.JmpRel32(0)
            patchRel32 buf (buf.Position - 4) site.ResumePos
            stubPos)
        |> Seq.toArray

    // -- dispatch table: rel32 from the table to each stub
    let tablePos = buf.Position
    patchRel32 buf tablePatch tablePos
    for stubPos in stubPositions do
        buf.Emit(BitConverter.GetBytes(int32 (stubPos - tablePos)))
    resumeEntryPos

/// Parent emitters resume immediately after their child's last byte.
[<Struct>]
type private EmitAction =
    | ResumeEmit of (unit -> EmitAction)
    | FinishEmit

[<Struct>]
type private EmitTask =
    | EmitDone
    | EmitDeferred of resume: ((unit -> EmitAction) -> EmitAction)

let private resumeEmitNext (next: unit -> EmitTask) (continuation: unit -> EmitAction) =
    ResumeEmit(fun () ->
        match next () with
        | EmitDone -> continuation ()
        | EmitDeferred resume -> resume continuation)

let private deferEmit (body: unit -> EmitTask) =
    EmitDeferred(fun continuation -> resumeEmitNext body continuation)

let private runEmitTask (task: EmitTask) =
    match task with
    | EmitDone -> ()
    | EmitDeferred resume ->
        let mutable finished = false
        let mutable action = resume (fun () ->
            finished <- true
            FinishEmit)
        while not finished do
            match action with
            | ResumeEmit step -> action <- step ()
            | FinishEmit -> finished <- true

[<Literal>]
let private maxEmissionDepth = 64

[<AbstractClass; Sealed>]
type private EmitDepth =
    [<ThreadStatic; DefaultValue>]
    static val mutable private depth: int
    static member Depth
        with get () = EmitDepth.depth
        and set value = EmitDepth.depth <- value

type private EmitBuilder() =
    member _.Zero() : EmitTask = EmitDone
    member _.Yield(task: EmitTask) : EmitTask = task
    member _.Delay(body: unit -> EmitTask) = body
    member _.Combine(first: EmitTask, second: unit -> EmitTask) : EmitTask =
        match first with
        | EmitDone -> second ()
        | EmitDeferred start ->
            EmitDeferred(fun continuation -> start (fun () -> resumeEmitNext second continuation))
    member _.While(guard: unit -> bool, body: unit -> EmitTask) : EmitTask =
        let syncLoop () =
            let mutable running = true
            let mutable deferred = ValueNone
            while running && guard () do
                match body () with
                | EmitDone -> ()
                | EmitDeferred resume ->
                    running <- false
                    deferred <- ValueSome resume
            deferred
        match syncLoop () with
        | ValueNone -> EmitDone
        | ValueSome firstResume ->
            EmitDeferred(fun continuation ->
                let rec continueLoop () =
                    match syncLoop () with
                    | ValueNone -> continuation ()
                    | ValueSome nextResume -> ResumeEmit(fun () -> nextResume continueLoop)
                ResumeEmit(fun () -> firstResume continueLoop))
    member _.For(items: seq<'T>, body: 'T -> EmitTask) : EmitTask =
        let cursor = items.GetEnumerator()
        let syncLoop () =
            let mutable deferred = ValueNone
            try
                let mutable running = true
                while running && cursor.MoveNext() do
                    match body cursor.Current with
                    | EmitDone -> ()
                    | EmitDeferred resume ->
                        running <- false
                        deferred <- ValueSome resume
            with _ ->
                cursor.Dispose()
                reraise()
            if deferred.IsNone then cursor.Dispose()
            deferred
        match syncLoop () with
        | ValueNone -> EmitDone
        | ValueSome firstResume ->
            EmitDeferred(fun continuation ->
                let rec continueLoop () =
                    match syncLoop () with
                    | ValueNone -> continuation ()
                    | ValueSome nextResume -> ResumeEmit(fun () -> nextResume continueLoop)
                ResumeEmit(fun () -> firstResume continueLoop))
    member _.Run(body: unit -> EmitTask) : EmitTask =
        if EmitDepth.Depth >= maxEmissionDepth then
            deferEmit body
        else
            EmitDepth.Depth <- EmitDepth.Depth + 1
            try
                match body () with
                | EmitDone -> EmitDone
                | pending ->
                    runEmitTask pending
                    EmitDone
            finally
                EmitDepth.Depth <- EmitDepth.Depth - 1

let private emitTask = EmitBuilder()

let private emitLeaf (emitter: ThreadedEmitter) expr =
    let jit = emitter.Jit
    match expr with
    | ELiteral lit ->
        match lit, taggedLiteralBits lit with
        | LUndefined, _ -> emitPushUndefinedInline emitter
        | _, Some bits -> emitPushBits jit emitter bits
        | LString s, None -> emitPushBits jit emitter (getInternedStringBits s)
        | LNumber n, None ->
            emitFlushStackCache emitter
            emitter.Buffer.MovImm64(Reg.RDI, uint64 (BitConverter.DoubleToInt64Bits n))
            emitThreadedCallNoLiveCache emitter (getPushNumberWord jit)
        | _, None ->
            emitPushUndefinedInline emitter
    | EVar name -> emitLoadNameInline jit emitter name
    | EThis -> emitPushThisInline emitter
    | EGlobalThis -> emitPushGlobalThisInline emitter
    | EIntrinsic intrinsic -> emitPushRuntimeContextSlotInline emitter (intrinsicSlot intrinsic)
    | _ -> invalidOp "Non-leaf expression in baseline leaf emission"

/// `await` outside an async function. In practice this is top-level await: the
/// program body is not a suspendable function (no activation, no resume entry), so
/// it cannot suspend. Synchronous peek instead: a fulfilled operand yields its value,
/// a rejected one throws its reason, and a pending one ends the script there,
/// returning undefined - the rest of the script never runs. A proper implementation
/// compiles the program body as a suspendable function driven like an async function
/// (docs/SUSPENSION-DESIGN.md, Q8).
type private InlineSmiCmpKind = CmpLt | CmpLe | CmpGt | CmpGe | CmpEq | CmpNe

type private InlineSmiOp =
    | SmiAdd
    | SmiSub
    | SmiBitAnd
    | SmiBitOr
    | SmiBitXor
    | SmiCmp of InlineSmiCmpKind

let private trySmiLiteralBits = function
    | ELiteral lit ->
        match taggedLiteralBits lit with
        | Some bits when (bits &&& 7L) = 1L -> Some(int32 bits)
        | _ -> None
    | _ -> None

let private tryInlineSmiOp = function
    | Js.Lang.Ast.Add -> Some SmiAdd
    | Js.Lang.Ast.Sub -> Some SmiSub
    | Js.Lang.Ast.BitAnd -> Some SmiBitAnd
    | Js.Lang.Ast.BitOr -> Some SmiBitOr
    | Js.Lang.Ast.BitXor -> Some SmiBitXor
    | Js.Lang.Ast.Lt -> Some(SmiCmp CmpLt)
    | Js.Lang.Ast.Le -> Some(SmiCmp CmpLe)
    | Js.Lang.Ast.Gt -> Some(SmiCmp CmpGt)
    | Js.Lang.Ast.Ge -> Some(SmiCmp CmpGe)
    | Js.Lang.Ast.StrictEq | Js.Lang.Ast.Eq -> Some(SmiCmp CmpEq)
    | Js.Lang.Ast.StrictNe | Js.Lang.Ast.Ne -> Some(SmiCmp CmpNe)
    | _ -> None

let private slowBinaryWordForOp jit = function
    | Js.Lang.Ast.Add -> getAddWord jit
    | op ->
        match tryGetBinaryBuiltinSpec op with
        | Some(builtinName, invertBool, swapOperands) ->
            if swapOperands then getBinaryBuiltinWordSwapped jit builtinName invertBool
            else getBinaryBuiltinWord jit builtinName invertBool
        | None -> failwithf "unexpected binary op %A" op

let private cmpSetcc = function
    | CmpLt -> setl
    | CmpLe -> setle
    | CmpGt -> setg
    | CmpGe -> setge
    | CmpEq -> sete
    | CmpNe -> setne

let private cmpBranchJcc (branchOnTrue: bool) (cmp: InlineSmiCmpKind) : byte[] =
    let opcode =
        match branchOnTrue, cmp with
        | true, CmpLt  | false, CmpGe -> 0x8Cuy // jl
        | true, CmpLe  | false, CmpGt -> 0x8Euy // jle
        | true, CmpGt  | false, CmpLe -> 0x8Fuy // jg
        | true, CmpGe  | false, CmpLt -> 0x8Duy // jge
        | true, CmpEq  | false, CmpNe -> 0x84uy // je
        | true, CmpNe  | false, CmpEq -> 0x85uy // jne
    [| 0x0Fuy; opcode; 0uy; 0uy; 0uy; 0uy |]

/// Emit stack-cache-aware inline binary op on `(Smi, SmiConst)` after `a` has been emitted.
let private emitSmiBinaryConstRhs (jit: JitCompiler) (emitter: ThreadedEmitter) (rawOp: Js.Lang.Ast.BinOp) (op: InlineSmiOp) (rhsSmi: int32) =
    let buf = emitter.Buffer
    let depth = emitter.StackCacheDepth
    let slowPatches = ResizeArray<int>()
    if depth = 0 then
        buf.MovRegMemDisp8(Reg.RAX, Reg.R13, -8y)
    // Smi tag check on RAX (leaves RAX intact)
    buf.MovRegReg(Reg.RCX, Reg.RAX)
    buf.Emit(X64.subImmBest Reg.RCX 1)
    buf.Emit(andImm32 Reg.RCX 7)
    buf.JneRel32(0); slowPatches.Add(buf.Position - 4)
    match op with
    | SmiAdd ->
        buf.MovRegReg(Reg.RCX, Reg.RAX)
        buf.Emit(X64.addImm32_32 Reg.RCX (rhsSmi - 1))
        buf.Emit(X64.joRel32 0); slowPatches.Add(buf.Position - 4)
        buf.MovRegReg(Reg.RAX, Reg.RCX)
        buf.Emit(X64.movsxd Reg.RAX)
    | SmiSub ->
        buf.MovRegReg(Reg.RCX, Reg.RAX)
        buf.Emit(X64.addImm32_32 Reg.RCX (-(rhsSmi - 1)))
        buf.Emit(X64.joRel32 0); slowPatches.Add(buf.Position - 4)
        buf.MovRegReg(Reg.RAX, Reg.RCX)
        buf.Emit(X64.movsxd Reg.RAX)
    | SmiBitAnd ->
        buf.Emit(andImm32 Reg.RAX rhsSmi)
        buf.Emit(X64.movsxd Reg.RAX)
    | SmiBitOr ->
        if rhsSmi <> 1 then
            buf.Emit(X64.orImmBest Reg.RAX rhsSmi)
        buf.Emit(X64.movsxd Reg.RAX)
    | SmiBitXor ->
        buf.MovImm32(Reg.RCX, (uint32 rhsSmi))
        buf.XorRegReg(Reg.RAX, Reg.RCX)
        buf.Emit(X64.orImmBest Reg.RAX 1)
        buf.Emit(X64.movsxd Reg.RAX)
    | SmiCmp cmp ->
        buf.Emit(X64.movsxd Reg.RAX)
        buf.XorRegReg(Reg.RCX, Reg.RCX)
        buf.Emit(X64.cmpImmBest Reg.RAX rhsSmi)
        buf.Emit((cmpSetcc cmp) Reg.RCX)
        buf.Emit(X64.addImmBest Reg.RCX 4)
        buf.MovRegReg(Reg.RAX, Reg.RCX)
    if depth = 0 then
        buf.MovMemDisp8Reg(Reg.R13, -8y, Reg.RAX)
    buf.JmpRel32(0)
    let jmpDone = buf.Position - 4
    let slowPos = buf.Position
    for p in slowPatches do patchRel32 buf p slowPos
    if depth >= 1 then
        buf.MovMemDisp8Reg(Reg.R13, -8y, Reg.RAX)
    buf.MovImm64(Reg.RCX, (uint64 (int64 rhsSmi)))
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RCX)
    buf.AddImm32(Reg.R13, 8)
    let savedDepth = emitter.StackCacheDepth
    emitter.StackCacheDepth <- 0
    if savedDepth >= 2 then
        buf.MovMemDisp8Reg(Reg.R13, -24y, Reg.RDX)
    emitThreadedCallUnchecked emitter (slowBinaryWordForOp jit rawOp)
    if savedDepth >= 1 then
        buf.MovRegMemDisp8(Reg.RAX, Reg.R13, -8y)
    if savedDepth >= 2 then
        buf.MovRegMemDisp8(Reg.RDX, Reg.R13, -16y)
    emitter.StackCacheDepth <- savedDepth
    patchRel32 buf jmpDone buf.Position

/// Stack-cache-aware fused `(a +/- constSmi) | 0` after `a` is evaluated.
/// Fast path checks `a` is Smi and `a +/- rhsSmi` fits in Smi (already int32).
let private emitSmiAddSubOrZeroConstRhs (jit: JitCompiler) (emitter: ThreadedEmitter) (innerOp: Js.Lang.Ast.BinOp) (op: InlineSmiOp) (rhsSmi: int32) =
    let buf = emitter.Buffer
    let depth = emitter.StackCacheDepth
    let slowPatches = ResizeArray<int>()
    if depth = 0 then
        buf.MovRegMemDisp8(Reg.RAX, Reg.R13, -8y)
    buf.MovRegReg(Reg.RCX, Reg.RAX)
    buf.Emit(X64.subImmBest Reg.RCX 1)
    buf.Emit(andImm32 Reg.RCX 7)
    buf.JneRel32(0); slowPatches.Add(buf.Position - 4)
    let delta = if op = SmiAdd then rhsSmi - 1 else -(rhsSmi - 1)
    buf.MovRegReg(Reg.RCX, Reg.RAX)
    buf.Emit(X64.addImm32_32 Reg.RCX delta)
    buf.Emit(X64.joRel32 0); slowPatches.Add(buf.Position - 4)
    buf.MovRegReg(Reg.RAX, Reg.RCX)
    buf.Emit(X64.movsxd Reg.RAX)
    if depth = 0 then
        buf.MovMemDisp8Reg(Reg.R13, -8y, Reg.RAX)
    buf.JmpRel32(0)
    let jmpDone = buf.Position - 4
    let slowPos = buf.Position
    for p in slowPatches do patchRel32 buf p slowPos
    if depth >= 1 then
        buf.MovMemDisp8Reg(Reg.R13, -8y, Reg.RAX)
    buf.MovImm64(Reg.RCX, (uint64 (int64 rhsSmi)))
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RCX)
    buf.AddImm32(Reg.R13, 8)
    let savedDepth = emitter.StackCacheDepth
    emitter.StackCacheDepth <- 0
    if savedDepth >= 2 then
        buf.MovMemDisp8Reg(Reg.R13, -24y, Reg.RDX)
    emitThreadedCallUnchecked emitter (slowBinaryWordForOp jit innerOp)
    buf.MovImm64(Reg.RCX, 1UL)
    buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RCX)
    buf.AddImm32(Reg.R13, 8)
    emitThreadedCallUnchecked emitter (slowBinaryWordForOp jit Js.Lang.Ast.BitOr)
    if savedDepth >= 1 then
        buf.MovRegMemDisp8(Reg.RAX, Reg.R13, -8y)
    if savedDepth >= 2 then
        buf.MovRegMemDisp8(Reg.RDX, Reg.R13, -16y)
    emitter.StackCacheDepth <- savedDepth
    patchRel32 buf jmpDone buf.Position

/// Emit stack-cache-aware inline binary Smi fast path after BOTH `a` and `b` are evaluated.
let private emitSmiBinary2Arg (jit: JitCompiler) (emitter: ThreadedEmitter) (rawOp: Js.Lang.Ast.BinOp) (op: InlineSmiOp) =
    let buf = emitter.Buffer
    let depth = emitter.StackCacheDepth
    let slowPatches = ResizeArray<int>()
    if depth = 1 then
        buf.MovRegMemDisp8(Reg.RDX, Reg.R13, -16y)
    elif depth = 0 then
        buf.MovRegMemDisp8(Reg.RDX, Reg.R13, -16y)
        buf.MovRegMemDisp8(Reg.RAX, Reg.R13, -8y)
    buf.MovRegReg(Reg.RCX, Reg.RDX)
    buf.Emit(X64.subImmBest Reg.RCX 1)
    buf.MovRegReg(Reg.R11, Reg.RAX)
    buf.Emit(X64.subImmBest Reg.R11 1)
    buf.Emit(orRegReg Reg.RCX Reg.R11)
    buf.Emit(andImm32 Reg.RCX 7)
    buf.JneRel32(0); slowPatches.Add(buf.Position - 4)
    match op with
    | SmiAdd ->
        buf.MovRegReg(Reg.RCX, Reg.RDX)
        buf.Emit(X64.subImmBest Reg.RCX 1)
        buf.Emit(X64.addRegReg32 Reg.RCX Reg.RAX)
        buf.Emit(X64.joRel32 0); slowPatches.Add(buf.Position - 4)
        buf.MovRegReg(Reg.RAX, Reg.RCX)
        buf.Emit(X64.movsxd Reg.RAX)
    | SmiSub ->
        buf.MovRegReg(Reg.RCX, Reg.RDX)
        buf.Emit(subRegReg32 Reg.RCX Reg.RAX)
        buf.Emit(X64.joRel32 0); slowPatches.Add(buf.Position - 4)
        buf.Emit(X64.orImmBest Reg.RCX 1)
        buf.MovRegReg(Reg.RAX, Reg.RCX)
        buf.Emit(X64.movsxd Reg.RAX)
    | SmiBitAnd ->
        buf.Emit(andRegReg Reg.RAX Reg.RDX)
        buf.Emit(X64.movsxd Reg.RAX)
    | SmiBitOr ->
        buf.Emit(orRegReg Reg.RAX Reg.RDX)
        buf.Emit(X64.movsxd Reg.RAX)
    | SmiBitXor ->
        buf.XorRegReg(Reg.RAX, Reg.RDX)
        buf.Emit(X64.orImmBest Reg.RAX 1)
        buf.Emit(X64.movsxd Reg.RAX)
    | SmiCmp cmp ->
        buf.XorRegReg(Reg.RCX, Reg.RCX)
        buf.Emit(X64.cmpRegReg32 Reg.RDX Reg.RAX)
        buf.Emit((cmpSetcc cmp) Reg.RCX)
        buf.Emit(X64.addImmBest Reg.RCX 4)
        buf.MovRegReg(Reg.RAX, Reg.RCX)
    buf.SubImm32(Reg.R13, 8)
    let outDepth = if depth >= 1 then 1 else 0
    if outDepth = 0 then
        buf.MovMemDisp8Reg(Reg.R13, -8y, Reg.RAX)
    buf.JmpRel32(0)
    let jmpDone = buf.Position - 4
    let slowPos = buf.Position
    for p in slowPatches do patchRel32 buf p slowPos
    if depth >= 2 then
        buf.MovMemDisp8Reg(Reg.R13, -16y, Reg.RDX)
        buf.MovMemDisp8Reg(Reg.R13, -8y, Reg.RAX)
    elif depth = 1 then
        buf.MovMemDisp8Reg(Reg.R13, -8y, Reg.RAX)
    emitter.StackCacheDepth <- 0
    emitThreadedCallUnchecked emitter (slowBinaryWordForOp jit rawOp)
    if outDepth = 1 then
        buf.MovRegMemDisp8(Reg.RAX, Reg.R13, -8y)
    emitter.StackCacheDepth <- outDepth
    patchRel32 buf jmpDone buf.Position

let private emitJumpIfTruthyInline emitter =
    if stackCacheActive emitter && emitter.StackCacheDepth >= 1 then
        if emitter.StackCacheDepth >= 2 then
            emitter.Buffer.MovMemDisp8Reg(Reg.R13, -16y, Reg.RDX)
        emitter.Buffer.SubImm32(Reg.R13, 8)
        emitter.StackCacheDepth <- 0
    else
        emitFlushStackCache emitter
        emitter.Buffer.SubImm32(Reg.R13, 8)
        emitter.Buffer.MovRegMemDisp8(Reg.RAX, Reg.R13, 0y)
    let falsePatches = emitTestRaxFalsyPatches emitter
    let truthyPatch = emitJumpInline emitter
    patchRel32Operands emitter falsePatches emitter.Buffer.Position
    [ truthyPatch ]

let rec private emitTopLevelAwaitSyncPeekInline jit emitter awaited = emitTask {
    let awaitedTemp = "$b4$awaited"
    yield emitExpr jit emitter awaited
    emitStoreTopToTempInline emitter awaitedTemp

    emitLoadTempToRegInline emitter awaitedTemp Reg.RAX
    emitBuiltinCall1Rax emitter (getBuiltinAddr "promise_get_state_any")
    emitter.Buffer.CmpImm32(Reg.RAX, Js.Runtime.Promise.StateResolved)
    emitter.Buffer.JeRel32(0)
    let resolvedPatch = emitter.Buffer.Position - 4
    emitter.Buffer.CmpImm32(Reg.RAX, Js.Runtime.Promise.StatePending)
    emitter.Buffer.JeRel32(0)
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
    emitter.Buffer.MovImm64(Reg.RAX, (uint64 Js.Value.Tagged.jsUndefined))
    emitReturnRaxWithEpilogue emitter

    let donePos = emitter.Buffer.Position
    patchRel32FromAfterOperand emitter throwDonePatch donePos
    patchRel32FromAfterOperand emitter resolvedDonePatch donePos
}

and private childLayoutForFunction (emitter: ThreadedEmitter) (fn: FuncDef) fallbackIndex =
    match emitter.Layout.ChildByFunction.TryGetValue fn with
    | true, childLayout -> childLayout
    | false, _ ->
        let childName = fn.Name |> Option.defaultValue "<anonymous>"
        failwithf
            "B4 child layout missing in %s: child=%s index=%d children=%d"
            emitter.FunctionName
            childName
            fallbackIndex
            emitter.Layout.Children.Length

and private registerDeferredFunctionBody
    (jit: JitCompiler)
    (shapeRegistry: Js.Object.Shape.ShapeRegistry option)
    (syncShapeTable: (Js.Object.Shape.ShapeRegistry -> unit) option)
    (lazyStubBatch: ResizeArray<string * int> option)
    (deferFunctionBodies: bool)
    (funcIdx: int)
    (fn: FuncDef)
    (layout: FunctionLayout) =
    let functionName = fn.Name |> Option.defaultValue (sprintf "<b4-lazy-%d>" fn.FuncId)
    pendingLazyFunctions.[funcIdx] <- {
        LazyJit = jit
        Fn = fn
        LazyLayout = layout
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

and private writePooledCodeAndDispose (jit: JitCompiler) (emitter: ThreadedEmitter) =
    let codeLen = emitter.Buffer.Position
    let rawBuf = emitter.Buffer.RawBuffer
    let allPatches =
        ResizeArray<Js.Asm.StructuredAsm.AddrPatch>(
            emitter.Patches.Count
            + emitter.Buffer.RawAddressPatches.Count
            + emitter.Buffer.RawMovAddressPatches.Count)
    allPatches.AddRange(emitter.Patches)
    for (offset, target) in emitter.Buffer.RawAddressPatches do
        allPatches.Add({ Offset = offset; Target = target; Kind = Js.Asm.StructuredAsm.Rel32Operand })
    for (offset, target, reg) in emitter.Buffer.RawMovAddressPatches do
        allPatches.Add({ Offset = offset; Target = target; Kind = Js.Asm.StructuredAsm.MovRegSlot reg })
    try
        int64 (jit.WriteCodeSliceWithPatches(rawBuf, codeLen, allPatches))
    finally
        emitter.Buffer.Dispose()

and private compileFunctionBodyIntoSlot
    (jit: JitCompiler)
    (profile: CompileProfileAccumulator option)
    (lazyProfile: LazyBodyProfile option)
    (shapeRegistry: Js.Object.Shape.ShapeRegistry option)
    (syncShapeTable: (Js.Object.Shape.ShapeRegistry -> unit) option)
    (lazyStubBatch: ResizeArray<string * int> option)
    (deferFunctionBodies: bool)
    (funcIdx: int)
    (fn: FuncDef)
    (layout: FunctionLayout)
    (activationLazy: bool) = emitTask {
    // First use discovers this frame's locals, suspension sites and child
    // functions. The installed parent chain cannot change: the summary already
    // reserved every outward capture there.
    let concrete = materializeFunction fn
    let layout =
        if obj.ReferenceEquals(concrete,fn) then layout
        else
            analyzeFunctionTree (Some concrete) layout.Locals concrete.Body
            |> buildFunctionLayouts layout.Tiering layout.ParentEnvs
    let fn = concrete
    let profileEnabled = profile.IsSome
    let valueStackSlots, _ = measureTicks profileEnabled (fun () -> stmtListValueStackSlots fn.Body)
    // A generator is suspendable: one code blob, a normal entry and a resume entry
    // (its own FuncTable slot), a frame that can be saved into an activation.
    let suspend =
        if fn.Kind <> Ordinary then
            Some { ResumeFuncIdx = Js.Runtime.FuncTable.allocSlot(); Sites = ResizeArray(); HandlerStack = []; Kind = fn.Kind }
        else
            None
    // The start site and the generator-function wiring use a few eval slots themselves.
    // A binding error temporarily roots the newly-created exception above the
    // current value stack, including when it interrupts a full expression.
    let valueStackSlots = (if suspend.IsSome then max 8 valueStackSlots else valueStackSlots) + 1
    // I6: a resumed frame has no caller-pushed arguments, so a suspendable function
    // never reads the rest parameter from the frame; it is always materialised.
    // A nested function can read or mutate the rest array. In that case the
    // parent must read the same array, not slots from the frame-copy fast path.
    let restFrameReadNames =
        if suspend.IsSome then Set.empty
        else
            let names = computeRestFrameReadNames fn
            if not names.IsEmpty && childFunctionReferencesAny names fn.Body then Set.empty else names
    let plainArgumentsNames =
        if suspend.IsSome then Set.empty
        else
            let names = computePlainArgumentsNames fn restFrameReadNames
            if not names.IsEmpty && childFunctionReferencesAny names fn.Body then Set.empty else names
    let emitter = {
        Jit = jit
        Buffer = new CodeBuffer(1024, pooled = true)
        Patches = ResizeArray()
        Locals = System.Collections.Generic.Dictionary<string, int32>()
        Layout = layout
        FunctionName = Js.Compile.JsIR.canonicalFunctionName fn
        FunctionIndex = Some funcIdx
        GlobalLexicals = Set.empty
        Parameters = fn.Parameters
        SnapshotLocals = declarationOrderedLocalNames layout fn.SelfBinding fn.Parameters fn.RestParameter fn.Body
        RestFrameReadNames = restFrameReadNames
        PlainArgumentsNames = plainArgumentsNames
        Suspend = suspend
        ShapeRegistry = shapeRegistry
        SyncShapeTable = syncShapeTable
        DeferFunctionBodies = deferFunctionBodies
        LazyStubBatch = lazyStubBatch
        StackBytes = 0
        StackSizePatches = ResizeArray()
        LocalRootTablePatches = ResizeArray()
        LocalRootCountPatches = ResizeArray()
        LocalRootInitCountPatches = ResizeArray()
        LocalRootDisps = HashSet()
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
        Profile = profile
        PendingLabel = None
        LoopStack = []
        BreakStack = []
        FinallyStack = []
        StackCacheEnabled = baselineV4StackCacheEnabled()
        StackCacheDepth = 0
        Positions = ResizeArray()
    }
    match lazyProfile with Some p -> p.Prepared <- Stopwatch.GetTimestamp() | None -> ()
    emitFramePrologue emitter funcIdx
    emitStackLimitCheck emitter

    if not fn.IsStrict then
        emitter.Buffer.MovRegMemDisp8(Reg.RAX, Reg.RBP, 16y)
        emitter.Buffer.CmpImm32(Reg.RAX, (int32 Js.Value.Tagged.jsUndefined))
        let jeUndefinedThisPatch = emitter.Buffer.Position
        emitter.Buffer.JeRel32(0)
        emitter.Buffer.CmpImm32(Reg.RAX, (int32 Js.Value.Tagged.jsNull))
        let jeNullThisPatch = emitter.Buffer.Position
        emitter.Buffer.JeRel32(0)
        let keepThisPatch = emitJumpInline emitter
        let substituteThisPos = emitter.Buffer.Position
        patchRel32 emitter.Buffer (jeUndefinedThisPatch + 2) substituteThisPos
        patchRel32 emitter.Buffer (jeNullThisPatch + 2) substituteThisPos
        emitter.Buffer.Mov32RegMemDisp32(Reg.RAX, Reg.R14, globalThisDisp)
        emitter.Buffer.MovMemDisp8Reg(Reg.RBP, 16y, Reg.RAX)
        patchRel32FromAfterOperand emitter keepThisPatch emitter.Buffer.Position

    if suspend.IsSome then
        // Nothing has allocated yet: the caller-pushed callee is current.
        emitter.Buffer.Mov32RegMemDisp32(Reg.RAX, Reg.RBP, 32)
        emitStoreRaxToTempInline emitter coroCalleeTemp

    emitter.Buffer.MovRegMemDisp8(Reg.RAX, Reg.RBP, 32y)
    emitter.Buffer.AddRegReg(Reg.RAX, Reg.R14)
    emitter.Buffer.Mov32RegMemDisp32(Reg.RAX, Reg.RAX, 16)
    emitter.Buffer.MovMemDisp32Reg(Reg.RBP, envFrameDisp, Reg.RAX)
    emitAllocateEnvInline emitter
    emitInitializeStackLocalsInline emitter

    fn.SelfBinding
    |> Option.iter (fun name ->
        emitter.Buffer.MovRegMemDisp8(Reg.RAX, Reg.RBP, 32y)
        emitStoreRaxToBinding emitter name)
    fn.CalleeBinding
    |> Option.iter (fun name ->
        emitter.Buffer.MovRegMemDisp8(Reg.RAX, Reg.RBP, 32y)
        emitStoreRaxToBinding emitter name)

    fn.Parameters
    |> List.iteri (fun i name ->
        emitter.Buffer.MovRegMemDisp8(Reg.RAX, Reg.RBP, 24y)
        emitter.Buffer.CmpImm32(Reg.RAX, (i + 2))
        let hasArgPos = emitter.Buffer.Position
        emitter.Buffer.Emit([| 0x0Fuy; 0x8Duy; 0uy; 0uy; 0uy; 0uy |])
        emitter.Buffer.MovImm64(Reg.RAX, (uint64 Js.Value.Tagged.jsUndefined))
        let endPatch = emitJumpInline emitter
        let loadPos = emitter.Buffer.Position
        emitter.Buffer.PatchInt32(hasArgPos + 2, loadPos - (hasArgPos + 6))
        emitter.Buffer.MovRegMemDisp32(Reg.RAX, Reg.RBP, (40 + i * 8))
        patchRel32FromAfterOperand emitter endPatch emitter.Buffer.Position
        emitStoreRaxToBinding emitter name)

    // OrdinaryCallBindThis, the rest of it: a sloppy-mode function boxes a primitive
    // receiver (js_sloppy_this; undefined and null became the global object above). An
    // object (heap tag 2, 3, 4 or 6) is kept inline; the frame is complete here, so the
    // builtin may allocate.
    if not fn.IsStrict && not fn.IsArrow then
        emitFlushStackCache emitter
        markThisRooted emitter
        let buf = emitter.Buffer
        buf.MovRegMemDisp8(Reg.RAX, Reg.RBP, 16y)
        buf.MovRegReg(Reg.RCX, Reg.RAX)
        buf.Emit(andImm32 Reg.RCX 7)
        buf.CmpImm32(Reg.RCX, 0)
        buf.JneRel32(0)
        let primitivePatch = buf.Position - 4
        buf.MovRegReg(Reg.RCX, Reg.RAX)
        buf.AddRegReg(Reg.RCX, Reg.R14)
        buf.Mov32RegMemDisp32(Reg.RCX, Reg.RCX, 0)
        buf.Emit(andImm32 Reg.RCX 0xFF)
        let keepPatches = ResizeArray<int>()
        for objectTag in [ 2; 3; 4; 6 ] do
            buf.CmpImm32(Reg.RCX, objectTag)
            buf.JeRel32(0)
            keepPatches.Add(buf.Position - 4)
        patchRel32 buf primitivePatch buf.Position
        emitPushThisInline emitter
        emitUnaryBuiltinInline emitter "js_sloppy_this"
        emitFlushStackCache emitter
        buf.SubImm32(Reg.R13, 8)
        buf.MovRegMemDisp8(Reg.RAX, Reg.R13, 0y)
        buf.MovMemDisp8Reg(Reg.RBP, 16y, Reg.RAX)
        for patch in keepPatches do patchRel32 buf patch buf.Position

    match fn.RestParameter with
    | Some name when restFrameReadNames.IsEmpty ->
        emitInitializeRestParameterInline emitter fn.Parameters.Length name
    | Some _ -> emitRestFrameCopyJump emitter
    | None -> ()

    let hoistedDecls =
        if emitter.Layout.Children.Length = 0 then [] else hoistedFunctionDecls fn.Body
    if not (List.isEmpty hoistedDecls) then
        let escapingFunctionRefs =
            if emitter.DeferFunctionBodies then Set.empty
            else collectEscapingFunctionRefs fn.Body
        for name, hoistedFn, childIndex in hoistedDecls do
            yield emitFunctionObjectWithLayout
                jit
                emitter
                hoistedFn
                (childLayoutForFunction emitter hoistedFn childIndex)
                (emitter.DeferFunctionBodies || Set.contains name escapingFunctionRefs)
            emitStoreLocalAndDropInline jit emitter name

    // Suspendable: the normal entry ends at site 0. From here on the code runs only
    // in frames entered through the resume entry.
    // A generator binds its parameters (defaults, destructuring: the first
    // PrologueLength statements) in the normal entry, i.e. when it is called.
    let prologue, body =
        if suspend.IsSome && fn.PrologueLength > 0 then List.splitAt fn.PrologueLength fn.Body
        else [], fn.Body
    for stmt in prologue do
        yield emitStmt jit emitter stmt
    suspend |> Option.iter (fun state -> emitSuspendStartSite jit emitter state)

    for stmt in body do
        yield emitStmt jit emitter stmt
    emitPushUndefinedInline emitter
    emitFlushStackCache emitter
    let epiloguePos = emitter.Buffer.Position
    for patch in emitter.ReturnPatches do
        patchRel32FromAfterOperand emitter patch epiloguePos
    emitResultInline emitter
    emitRestoreCurrentBaselineFtIdxInline emitter
    emitter.Buffer.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
    emitReleaseStackFrame emitter
    emitter.Buffer.Pop(Reg.R15)
    emitter.Buffer.Pop(Reg.R14)
    emitter.Buffer.Pop(Reg.R13)
    emitter.Buffer.Pop(Reg.R12)
    emitter.Buffer.Pop(Reg.RBP)
    emitter.Buffer.Ret()
    let resumeEntryPos =
        suspend |> Option.map (fun state -> emitSuspendTail jit emitter state funcIdx)
    emitRestFrameCopyStub emitter
    patchStackFrameSize emitter
    let codeLen = emitter.Buffer.Position
    match lazyProfile with Some p -> p.Emitted <- Stopwatch.GetTimestamp(); p.CodeBytes <- codeLen | None -> ()
    let addr, writeTicks =
        measureTicks profileEnabled (fun () -> writePooledCodeAndDispose jit emitter)
    match recordCodeBlockForPerfMap with
    | Some sink -> sink addr codeLen (Map.ofList [ perfMapFunctionLabel funcIdx emitter.FunctionName, 0 ])
    | None -> ()
    Js.Runtime.FuncTable.registerCodePositions
        addr codeLen (Js.Compile.JsIR.jsVisibleName fn |> Option.defaultValue "") emitter.Positions
    profile
    |> Option.iter (fun p ->
        p.NestedFunctionCount <- p.NestedFunctionCount + 1
        p.NestedFunctionBytes <- p.NestedFunctionBytes + codeLen
        p.NestedFunctionWriteTicks <- p.NestedFunctionWriteTicks + writeTicks)
    match suspend, resumeEntryPos with
    | Some state, Some pos -> Js.Runtime.FuncTable.patch state.ResumeFuncIdx (addr + int64 pos)
    | _ -> ()
    let addr =
        match layout.Tiering with
        | Some tier when tier.CallThreshold > 0 && suspend.IsNone ->
            let site =
                registerTierSite tier.CallThreshold fn.FuncId funcIdx None tier.Trace
                    (tier.CompileFunction fn)
                    (Js.Runtime.FuncTable.patch funcIdx)
            compileTierEntryStub jit site addr
        | _ -> addr
    if activationLazy && baselineV4ActivationStubsEnabled() then
        let stubAddr = compileActivationStub jit funcIdx addr
        Js.Runtime.FuncTable.patch funcIdx stubAddr
    else
        Js.Runtime.FuncTable.patch funcIdx addr
}

and private emitFunctionObjectWithLayout (jit: JitCompiler) (emitter: ThreadedEmitter) (fn: FuncDef) (childLayout: FunctionLayout) (activationLazy: bool) = emitTask {
    let funcIdx = Js.Runtime.FuncTable.allocSlot()
    // length, own-property bits and source span: the same record the HL tier writes.
    Js.Compile.JsIR.setFunctionMeta funcIdx (Js.Compile.JsIR.functionMeta fn)
    if emitter.DeferFunctionBodies && activationLazy then
        registerDeferredFunctionBody jit emitter.ShapeRegistry emitter.SyncShapeTable emitter.LazyStubBatch emitter.DeferFunctionBodies funcIdx fn childLayout
    else
        yield compileFunctionBodyIntoSlot jit emitter.Profile None emitter.ShapeRegistry emitter.SyncShapeTable emitter.LazyStubBatch emitter.DeferFunctionBodies funcIdx fn childLayout activationLazy
    // `fn.name`: the source name, or the NamedEvaluation name the front-end inferred
    // from the binding context. Both ride on the FuncDef node — the label the
    // function is compiled under (canonicalFunctionName) is a separate question and
    // stays separate.
    let nameBits =
        Js.Compile.JsIR.jsVisibleName fn
        |> Option.map getInternedStringBits
        |> Option.defaultValue (int64 Js.Value.Tagged.jsUndefined)
    emitPushFunctionObjectInline emitter funcIdx nameBits
    if fn.Kind = Generator || fn.Kind = AsyncGenerator then
        // coroInitFunction(fn) returns fn with [[Prototype]] %GeneratorFunction.prototype%
        // and a fresh `prototype` object inheriting from %GeneratorPrototype%.
        emitStoreTopToTempInline emitter coroFunctionTemp
        if fn.Kind = AsyncGenerator then
            emitPushRealmIntrinsicInline emitter Js.QuoteLang.JsHeap.IteratorIntrinsic.asyncGeneratorInitFunction
        else
            emitPushRuntimeContextSlotInline emitter CoroLayout.ContextSlot.coroInitFunction
        emitPushUndefinedInline emitter
        emitPushTempInline emitter coroFunctionTemp
        emitCallFromStackInline emitter 1
}

and private emitFunctionExpressionObject (jit: JitCompiler) (emitter: ThreadedEmitter) (fn: FuncDef) (activationLazy: bool) = emitTask {
    let childLayout = childLayoutForFunction emitter fn emitter.NextChildIndex
    emitter.NextChildIndex <- emitter.NextChildIndex + 1
    yield emitFunctionObjectWithLayout jit emitter fn childLayout activationLazy
}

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
    emitPushThisInline emitter
    emitPushTempInline emitter coroCalleeTemp
    emitPushFunctionObjectInline emitter suspend.ResumeFuncIdx (int64 Js.Value.Tagged.jsUndefined)
    emitCallFromStackInline emitter 3
    emitStoreTopToTempInline emitter coroActTemp
    emitFlushStackCache emitter
    emitLoadTempToRegInline emitter coroActTemp Reg.RDI
    emitter.Buffer.MovImm64(Reg.RSI, (uint64 (Js.Value.Tagged.mkSmi 0)))
    emitter.Buffer.MovImm64(Reg.RDX, (uint64 Js.Value.Tagged.jsUndefined))
    emitBuiltinCall3RdiRsiRdx emitter (getBuiltinAddr "coro_save_frame")
    match suspend.Kind with
    | Async -> emitPushRuntimeContextSlotInline emitter CoroLayout.ContextSlot.asyncStart
    | AsyncGenerator -> emitPushRealmIntrinsicInline emitter Js.QuoteLang.JsHeap.IteratorIntrinsic.asyncGeneratorStart
    | _ -> emitPushRuntimeContextSlotInline emitter CoroLayout.ContextSlot.coroStart
    emitPushUndefinedInline emitter
    emitPushTempInline emitter coroActTemp
    emitCallFromStackInline emitter 1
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
    emitter.Buffer.SubImm32(Reg.R13, 8)
    emitter.Buffer.MovRegMemDisp8(Reg.RDX, Reg.R13, 0y)
    emitLoadTempToRegInline emitter coroActTemp Reg.RDI
    emitter.Buffer.MovImm64(Reg.RSI, (uint64 (Js.Value.Tagged.mkSmi siteIndex)))
    emitBuiltinCall3RdiRsiRdx emitter (getBuiltinAddr "coro_save_frame")
    emitPushRaxMemoryInline emitter
    if kind <> CoroLayout.kindYield then
        // coro_save_frame recorded an ordinary yield; a smi store needs no barrier.
        emitLoadTempToRegInline emitter coroActTemp Reg.RCX
        emitter.Buffer.AddRegReg(Reg.RCX, Reg.R14)
        emitter.Buffer.MovImm64(Reg.RDX, (uint64 (uint32 (Js.Value.Tagged.mkSmi (int kind)))))
        emitter.Buffer.MovMemDisp32Reg32(Reg.RCX, (coroSlotDisp CoroLayout.suspendKind), Reg.RDX)  // gc-store: smi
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
    emitter.Buffer.MovRegMemDisp8(Reg.RAX, Reg.R13, -8y)
    emitter.Buffer.MovRegMemDisp8(Reg.R13, Reg.RBP, (int8 valueStackBaseDisp))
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
    emitter.Buffer.AddRegReg(Reg.RAX, Reg.R14)
    emitter.Buffer.Mov32RegMemDisp32(Reg.RCX, Reg.RAX, (coroSlotDisp CoroLayout.resumeMode))
    emitter.Buffer.Mov32RegMemDisp32(Reg.RAX, Reg.RAX, (coroSlotDisp CoroLayout.resumeValue))
    emitPushRaxMemoryInline emitter
    // Next: the sent value is the value of the yield expression.
    emitter.Buffer.CmpImm32(Reg.RCX, (int32 (Js.Value.Tagged.mkSmi (int CoroLayout.modeNext))))
    emitter.Buffer.JeRel32(0)
    let nextPatch = emitter.Buffer.Position - 4
    emitter.Buffer.CmpImm32(Reg.RCX, (int32 (Js.Value.Tagged.mkSmi (int CoroLayout.modeThrow))))
    emitter.Buffer.JneRel32(0)
    let returnPatch = emitter.Buffer.Position - 4
    // Throw: raise it here, so the re-pushed handlers run the generator's own
    // catch/finally. The frame was entered through the driver's protected call,
    // whose handler record is below all of these, so this does not return.
    emitThreadedCall emitter (getSemanticThrowWord jit)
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
    let isAsync = suspend.Kind = AsyncGenerator
    let recordTemp = sprintf "$b4$delegate%d" emitter.Buffer.Position
    let argTemp = sprintf "$b4$delegateArg%d" emitter.Buffer.Position
    emitStoreTopToTempInline emitter argTemp
    if isAsync then emitPushRealmIntrinsicInline emitter Js.QuoteLang.JsHeap.IteratorIntrinsic.asyncDelegateBegin
    else emitPushRuntimeContextSlotInline emitter CoroLayout.ContextSlot.delegateBegin
    emitPushUndefinedInline emitter
    emitPushTempInline emitter argTemp
    emitCallFromStackInline emitter 1
    emitStoreTopToTempInline emitter recordTemp
    emitFlushStackCache emitter
    let loopPos = emitter.Buffer.Position
    if isAsync then emitPushRealmIntrinsicInline emitter Js.QuoteLang.JsHeap.IteratorIntrinsic.asyncDelegateStep
    else emitPushRuntimeContextSlotInline emitter CoroLayout.ContextSlot.delegateStep
    emitPushUndefinedInline emitter
    emitPushTempInline emitter recordTemp
    emitPushTempInline emitter coroActTemp
    emitCallFromStackInline emitter 2
    if isAsync then
        emitSuspendYield jit emitter CoroLayout.kindAwait suspend
        emitStoreTopToTempInline emitter argTemp
        emitPushRealmIntrinsicInline emitter Js.QuoteLang.JsHeap.IteratorIntrinsic.asyncDelegateFinish
        emitPushUndefinedInline emitter
        emitPushTempInline emitter recordTemp
        emitPushTempInline emitter argTemp
        emitCallFromStackInline emitter 2
    emitFlushStackCache emitter
    let emitLoadStatusToRcx () =
        emitLoadTempToRegInline emitter recordTemp Reg.RCX
        emitter.Buffer.AddRegReg(Reg.RCX, Reg.R14)
        emitter.Buffer.Mov32RegMemDisp32(Reg.RCX, Reg.RCX, (coroSlotDisp CoroLayout.Delegate.status))
    emitLoadStatusToRcx ()
    emitter.Buffer.CmpImm32(Reg.RCX, (int32 (Js.Value.Tagged.mkSmi (int CoroLayout.Delegate.statusYield))))
    emitter.Buffer.JneRel32(0)
    let finishedPatch = emitter.Buffer.Position - 4
    emitSuspendSave jit emitter suspend CoroLayout.kindYieldDelegate
    let backPatch = emitJumpInline emitter
    patchRel32FromAfterOperand emitter backPatch loopPos
    patchRel32 emitter.Buffer finishedPatch emitter.Buffer.Position
    emitter.StackCacheDepth <- 0
    emitter.Buffer.CmpImm32(Reg.RCX, (int32 (Js.Value.Tagged.mkSmi (int CoroLayout.Delegate.statusReturn))))
    emitter.Buffer.JneRel32(0)
    let donePatch = emitter.Buffer.Position - 4
    emitReturnTopValueAbandoningEvalStack jit emitter
    patchRel32 emitter.Buffer donePatch emitter.Buffer.Position

and private emitTypeofOperandValue (jit: JitCompiler) (emitter: ThreadedEmitter) (inner: Expr) = emitTask {
    match inner with
    | EVar name ->
        match bindingRef emitter name with
        | Global ->
            let icSlotAddr = getOrAllocGlobalICSlot name
            emitFlushStackCache emitter
            emitter.Buffer.MovImm32(Reg.RAX, (uint32 (getNameSymbol name)))
            emitter.Buffer.MovImm64(Reg.R9, uint64 icSlotAddr)
            emitThreadedCallNoLiveCache emitter (getGlobalBindingTypeofReadICWord jit)
        | _ ->
            yield emitExpr jit emitter inner
    | _ ->
        yield emitExpr jit emitter inner
}

and private tryEmitLocalStepExpr (jit: JitCompiler) (emitter: ThreadedEmitter) (expr: Expr) : EmitTask option =
    let emitDelta (name: string) (immDelta: int32) =
        let disp = localRootDisp emitter name
        Some (emitTask {
            emitFlushStackCache emitter
            let buf = emitter.Buffer
            buf.Mov32RegMemDisp32(Reg.RAX, Reg.RBP, disp)
            buf.MovRegReg(Reg.RCX, Reg.RAX)
            buf.Emit(X64.subImmBest Reg.RCX 1)
            buf.Emit(andImm32 Reg.RCX 7)
            buf.JneRel32(0)
            let jneSlow = buf.Position - 4
            buf.Emit(X64.addImm32_32 Reg.RAX immDelta)
            buf.Emit(X64.joRel32 0)
            let joSlow = buf.Position - 4
            buf.Emit(X64.movsxd Reg.RAX)
            buf.MovMemDisp32Reg(Reg.RBP, disp, Reg.RAX)
            buf.JmpRel32(0)
            let jmpDone = buf.Position - 4
            let slowPos = buf.Position
            patchRel32 buf jneSlow slowPos
            patchRel32 buf joSlow slowPos
            yield emitExpr jit emitter expr
            emitDropInline emitter
            emitFlushStackCache emitter
            patchRel32 buf jmpDone buf.Position
        })
    match expr with
    | EAssign(EVar name, EUnary((Js.Lang.Ast.PreInc | Js.Lang.Ast.PreDec) as op, EVar name2))
        when name = name2 && bindingRef emitter name = StackLocal ->
        emitDelta name (if op = Js.Lang.Ast.PreInc then 8 else -8)
    | ESequence [ EAssign(EVar old1, EUnary(Js.Lang.Ast.ToNumeric, EVar name))
                  EAssign(EVar name2, EUnary((Js.Lang.Ast.PreInc | Js.Lang.Ast.PreDec) as op, EVar old2))
                  EVar old3 ]
        when name = name2 && old1 = old2 && old2 = old3 && bindingRef emitter name = StackLocal ->
        emitDelta name (if op = Js.Lang.Ast.PreInc then 8 else -8)
    | EAssign(EVar name, EBinary((Js.Lang.Ast.Add | Js.Lang.Ast.Sub) as op, EVar name2, rhs))
        when name = name2 && bindingRef emitter name = StackLocal ->
        match trySmiLiteralBits rhs with
        | Some rhsSmi when (op = Js.Lang.Ast.Add || rhsSmi <> Int32.MinValue + 1) ->
            let delta = if op = Js.Lang.Ast.Add then rhsSmi - 1 else -(rhsSmi - 1)
            emitDelta name delta
        | _ -> None
    | EAssign(EVar name, EBinary(Js.Lang.Ast.BitOr, EBinary((Js.Lang.Ast.Add | Js.Lang.Ast.Sub) as op, EVar name2, rhs), rhsZero))
        when name = name2 && bindingRef emitter name = StackLocal && trySmiLiteralBits rhsZero = Some 1 ->
        match trySmiLiteralBits rhs with
        | Some rhsSmi when (op = Js.Lang.Ast.Add || rhsSmi <> Int32.MinValue + 1) ->
            let delta = if op = Js.Lang.Ast.Add then rhsSmi - 1 else -(rhsSmi - 1)
            emitDelta name delta
        | _ -> None
    | EAssign(EVar name, EBinary(Js.Lang.Ast.Add, EVar name2, EVar rhsName))
        when name = name2 && name <> rhsName && bindingRef emitter name = StackLocal && bindingRef emitter rhsName = StackLocal ->
        let lhsDisp = localRootDisp emitter name
        let rhsDisp = localRootDisp emitter rhsName
        Some (emitTask {
            emitFlushStackCache emitter
            let buf = emitter.Buffer
            buf.Mov32RegMemDisp32(Reg.RAX, Reg.RBP, lhsDisp)
            buf.Mov32RegMemDisp32(Reg.RDX, Reg.RBP, rhsDisp)
            buf.MovRegReg(Reg.RCX, Reg.RAX)
            buf.Emit(X64.subImmBest Reg.RCX 1)
            buf.MovRegReg(Reg.R11, Reg.RDX)
            buf.Emit(X64.subImmBest Reg.R11 1)
            buf.Emit(orRegReg Reg.RCX Reg.R11)
            buf.Emit(andImm32 Reg.RCX 7)
            buf.JneRel32(0)
            let jneSlow = buf.Position - 4
            buf.Emit(X64.subImmBest Reg.RAX 1)
            buf.Emit(X64.addRegReg32 Reg.RAX Reg.RDX)
            buf.Emit(X64.joRel32 0)
            let joSlow = buf.Position - 4
            buf.Emit(X64.movsxd Reg.RAX)
            buf.MovMemDisp32Reg(Reg.RBP, lhsDisp, Reg.RAX)
            buf.JmpRel32(0)
            let jmpDone = buf.Position - 4
            let slowPos = buf.Position
            patchRel32 buf jneSlow slowPos
            patchRel32 buf joSlow slowPos
            yield emitExpr jit emitter expr
            emitDropInline emitter
            emitFlushStackCache emitter
            patchRel32 buf jmpDone buf.Position
        })
    | _ -> None

and private emitBranchOnCond
    (jit: JitCompiler)
    (emitter: ThreadedEmitter)
    (branchOnFalse: bool)
    (cond: Expr)
    (patchesOut: ResizeArray<int>) =
    emitTask {
        let buf = emitter.Buffer
        match cond with
        | EUnary(Js.Lang.Ast.Not, inner) ->
            yield emitBranchOnCond jit emitter (not branchOnFalse) inner patchesOut
        | EBinary(Js.Lang.Ast.And, a, b) when branchOnFalse ->
            yield emitBranchOnCond jit emitter true a patchesOut
            yield emitBranchOnCond jit emitter true b patchesOut
        | EBinary(Js.Lang.Ast.Or, a, b) when not branchOnFalse ->
            yield emitBranchOnCond jit emitter false a patchesOut
            yield emitBranchOnCond jit emitter false b patchesOut
        | TypeofLiteralCompare(inner, expectedCode, invertBool) ->
            yield emitTypeofOperandValue jit emitter inner
            emitTypeofCompareInline emitter expectedCode invertBool
            if stackCacheActive emitter && emitter.StackCacheDepth >= 1 then
                if emitter.StackCacheDepth >= 2 then
                    buf.MovMemDisp8Reg(Reg.R13, -16y, Reg.RDX)
                buf.SubImm32(Reg.R13, 8)
                emitter.StackCacheDepth <- 0
            else
                emitFlushStackCache emitter
                buf.SubImm32(Reg.R13, 8)
                buf.MovRegMemDisp8(Reg.RAX, Reg.R13, 0y)
            buf.CmpImm32(Reg.RAX, (if branchOnFalse then int32 Js.Value.Tagged.jsFalse else int32 Js.Value.Tagged.jsTrue))
            buf.JeRel32(0)
            patchesOut.Add(buf.Position - 4)
        | StrictImmediateCompare(inner, bits, invertBool) ->
            yield emitExpr jit emitter inner
            if stackCacheActive emitter && emitter.StackCacheDepth >= 1 then
                if emitter.StackCacheDepth >= 2 then
                    buf.MovMemDisp8Reg(Reg.R13, -16y, Reg.RDX)
                buf.SubImm32(Reg.R13, 8)
                emitter.StackCacheDepth <- 0
            else
                emitFlushStackCache emitter
                buf.SubImm32(Reg.R13, 8)
                buf.MovRegMemDisp8(Reg.RAX, Reg.R13, 0y)
            buf.Emit(X64.truncate32 Reg.RAX)
            buf.CmpImm32(Reg.RAX, (int32 bits))
            // Target branch if expression is false (= !(expr == bits ^ invertBool))
            let jumpIfEqual = branchOnFalse = invertBool
            buf.Emit(if jumpIfEqual then X64.jeRel32 0 else X64.jneRel32 0)
            patchesOut.Add(buf.Position - 4)
        | EBinary(rawOp, a, b) ->
            match tryInlineSmiOp rawOp, trySmiLiteralBits b with
            | Some(SmiCmp cmp), Some rhsSmi ->
                yield emitExpr jit emitter a
                let depth = emitter.StackCacheDepth
                if depth >= 2 then
                    buf.MovMemDisp8Reg(Reg.R13, -16y, Reg.RDX)
                if depth = 0 then
                    buf.MovRegMemDisp8(Reg.RAX, Reg.R13, -8y)
                buf.MovRegReg(Reg.RCX, Reg.RAX)
                buf.Emit(X64.subImmBest Reg.RCX 1)
                buf.Emit(andImm32 Reg.RCX 7)
                buf.JneRel32(0)
                let jneSlow = buf.Position - 4
                buf.SubImm32(Reg.R13, 8)
                buf.Emit(X64.movsxd Reg.RAX)
                buf.Emit(X64.cmpImmBest Reg.RAX rhsSmi)
                buf.Emit(cmpBranchJcc (not branchOnFalse) cmp)
                patchesOut.Add(buf.Position - 4)
                buf.JmpRel32(0)
                let jmpFallthrough = buf.Position - 4
                patchRel32 buf jneSlow buf.Position
                if depth >= 1 then
                    buf.MovMemDisp8Reg(Reg.R13, -8y, Reg.RAX)
                buf.MovImm64(Reg.RCX, (uint64 (int64 rhsSmi)))
                buf.MovMemDisp8Reg(Reg.R13, 0y, Reg.RCX)
                buf.AddImm32(Reg.R13, 8)
                emitter.StackCacheDepth <- 0
                emitThreadedCallUnchecked emitter (slowBinaryWordForOp jit rawOp)
                buf.SubImm32(Reg.R13, 8)
                buf.MovRegMemDisp8(Reg.RAX, Reg.R13, 0y)
                buf.CmpImm32(Reg.RAX, (if branchOnFalse then int32 Js.Value.Tagged.jsFalse else int32 Js.Value.Tagged.jsTrue))
                buf.JeRel32(0)
                patchesOut.Add(buf.Position - 4)
                patchRel32 buf jmpFallthrough buf.Position
            | Some(SmiCmp cmp), None ->
                yield emitExpr jit emitter a
                yield emitExpr jit emitter b
                let depth = emitter.StackCacheDepth
                if depth = 1 then
                    buf.MovRegMemDisp8(Reg.RDX, Reg.R13, -16y)
                elif depth = 0 then
                    buf.MovRegMemDisp8(Reg.RDX, Reg.R13, -16y)
                    buf.MovRegMemDisp8(Reg.RAX, Reg.R13, -8y)
                buf.MovRegReg(Reg.RCX, Reg.RDX)
                buf.Emit(X64.subImmBest Reg.RCX 1)
                buf.MovRegReg(Reg.R11, Reg.RAX)
                buf.Emit(X64.subImmBest Reg.R11 1)
                buf.Emit(orRegReg Reg.RCX Reg.R11)
                buf.Emit(andImm32 Reg.RCX 7)
                buf.JneRel32(0)
                let jneSlow = buf.Position - 4
                buf.SubImm32(Reg.R13, 16)
                buf.Emit(X64.cmpRegReg32 Reg.RDX Reg.RAX)
                buf.Emit(cmpBranchJcc (not branchOnFalse) cmp)
                patchesOut.Add(buf.Position - 4)
                buf.JmpRel32(0)
                let jmpFallthrough = buf.Position - 4
                patchRel32 buf jneSlow buf.Position
                if depth >= 2 then
                    buf.MovMemDisp8Reg(Reg.R13, -16y, Reg.RDX)
                    buf.MovMemDisp8Reg(Reg.R13, -8y, Reg.RAX)
                elif depth = 1 then
                    buf.MovMemDisp8Reg(Reg.R13, -8y, Reg.RAX)
                emitter.StackCacheDepth <- 0
                emitThreadedCallUnchecked emitter (slowBinaryWordForOp jit rawOp)
                buf.SubImm32(Reg.R13, 8)
                buf.MovRegMemDisp8(Reg.RAX, Reg.R13, 0y)
                buf.CmpImm32(Reg.RAX, (if branchOnFalse then int32 Js.Value.Tagged.jsFalse else int32 Js.Value.Tagged.jsTrue))
                buf.JeRel32(0)
                patchesOut.Add(buf.Position - 4)
                patchRel32 buf jmpFallthrough buf.Position
            | _ ->
                yield emitExpr jit emitter cond
                let ps = if branchOnFalse then emitJumpIfFalseInline emitter else emitJumpIfTruthyInline emitter
                for p in ps do patchesOut.Add p
        | _ ->
            yield emitExpr jit emitter cond
            let ps = if branchOnFalse then emitJumpIfFalseInline emitter else emitJumpIfTruthyInline emitter
            for p in ps do patchesOut.Add p
    }

and private emitObjectLiteral jit (emitter: ThreadedEmitter) props =
    emitTask {
        let staticDescriptor =
            tryCreateStaticObjectLiteralDescriptor emitter.ShapeRegistry props
        match staticDescriptor with
        | Some descriptorAddr ->
            for _, value in props do
                yield emitExpr jit emitter value
            emitObjectLiteralStaticInline emitter descriptorAddr
        | None ->
            emitThreadedCall emitter (getSemanticObjectWord jit)
            for (key, value) in props do
                emitDupInline emitter
                match key with
                | Named name ->
                    // A literal's member is defined, never set (no setter or read-only
                    // property up the prototype chain is consulted).
                    yield emitExpr jit emitter (ELiteral(LString name))
                    yield emitExpr jit emitter value
                    emitFlushStackCache emitter
                    emitThreadedCall emitter (getMultiArgBuiltinWord jit "obj_define_own_data_by_name" 3)
                | Computed((ELiteral(LString _)) as keyExpr) ->
                    yield emitExpr jit emitter keyExpr
                    yield emitExpr jit emitter value
                    emitComputedWriteInline jit emitter key
                | Computed keyExpr ->
                    yield emitExpr jit emitter keyExpr
                    yield emitExpr jit emitter value
                    emitComputedWriteInline jit emitter key
                | _ ->
                    emitPushBits jit emitter (propertyKeyBits key)
                    yield emitExpr jit emitter value
                    emitFlushStackCache emitter
                    emitter.Buffer.MovImm32(Reg.RAX, (uint32 (propertyKeyOperand key)))
                    emitThreadedCallNoLiveCache emitter (getSemanticWriteWord jit)
                emitDropInline emitter
    }

and private emitExpr (jit: JitCompiler) (emitter: ThreadedEmitter) (expr: Expr) =
    match expr with
    | ELiteral _ | EVar _ | EThis | EGlobalThis | EIntrinsic _ ->
        emitLeaf emitter expr
        EmitDone
    | _ -> emitTask {
    match expr with
    | ESequence items ->
        let mutable remaining = items
        if remaining.IsEmpty then emitPushUndefinedInline emitter
        while not remaining.IsEmpty do
            yield emitExpr jit emitter remaining.Head
            remaining <- remaining.Tail
            if not remaining.IsEmpty then emitDropInline emitter
    | EThis | EGlobalThis | EIntrinsic _ | ELiteral _ | EVar _ ->
        invalidOp "Leaf expression reached baseline sequence emission"
    | EObject props ->
        yield emitObjectLiteral jit emitter props
    | EArray items ->
        for item in items do
            yield emitExpr jit emitter item
        emitCreateArrayFromStackInline emitter items.Length
    | EFunction fn ->
        yield emitFunctionExpressionObject jit emitter fn true
    | ERead(baseExpr, key, isOptional) ->
        if (not isOptional) && tryEmitRestFrameReadInline emitter baseExpr key then
            ()
        else
            yield emitExpr jit emitter baseExpr
            match key with
            | Named name ->
                let icSlotAddr = allocNamedReadICSlot name
                emitNamedReadIC jit emitter (propertyKeyOperand key) icSlotAddr
            | Computed(ELiteral(LString name)) ->
                let icSlotAddr = allocNamedReadICSlot name
                emitNamedReadIC jit emitter (getNameSymbol name) icSlotAddr
            | Computed keyExpr ->
                yield emitExpr jit emitter keyExpr
                emitComputedReadInline jit emitter key
            | _ ->
                emitPushBits jit emitter (propertyKeyBits key)
                emitComputedReadInline jit emitter key
    | EWrite(baseExpr, key, value, isStrict) ->
        yield emitExpr jit emitter baseExpr
        match key with
        | Computed((ELiteral(LString _)) as keyExpr) -> yield emitExpr jit emitter keyExpr
        | Computed keyExpr -> yield emitExpr jit emitter keyExpr
        | Named _ -> ()
        | _ -> emitPushBits jit emitter (propertyKeyBits key)
        yield emitExpr jit emitter value
        // Strict code: a store OrdinarySet refuses throws (the strict words' slow paths).
        match key with
        | Computed _ ->
            emitComputedWriteInlineStrictness jit emitter key isStrict
        | Named name ->
            let icSlotAddr = allocNamedWriteICSlot name
            emitFlushStackCache emitter
            emitter.Buffer.MovImm32(Reg.RAX, (uint32 (propertyKeyOperand key)))
            emitter.Buffer.MovImm64(Reg.R9, uint64 icSlotAddr)
            emitThreadedCallNoLiveCache emitter (if isStrict then getStrictNamedWriteICWord jit else getSemanticNamedWriteICWord jit)
        | _ ->
            emitFlushStackCache emitter
            emitter.Buffer.MovImm32(Reg.RAX, (uint32 (propertyKeyOperand key)))
            emitThreadedCallNoLiveCache emitter (if isStrict then getStrictWriteWord jit else getSemanticWriteWord jit)
    | EDelete(baseExpr, key) ->
        yield emitExpr jit emitter baseExpr
        match key with
        | Computed keyExpr -> yield emitExpr jit emitter keyExpr
        | _ -> emitPushBits jit emitter (propertyKeyBits key)
        emitThreadedCall emitter (getPropertyDeleteKeyWord jit)
    | ECall(ERead(baseExpr, key, false), Some _, args, Method, _isOptional) ->
        yield emitExpr jit emitter baseExpr
        match key with
        | Named name ->
            let icSlotAddr = allocNamedReadICSlot name
            emitMethodNamedReadICInline emitter (propertyKeyOperand key) icSlotAddr
        | Computed(ELiteral(LString name)) ->
            let icSlotAddr = allocNamedReadICSlot name
            emitMethodNamedReadICInline emitter (getNameSymbol name) icSlotAddr
        | Computed keyExpr ->
            yield emitExpr jit emitter keyExpr
            emitMethodValueReadInline emitter
        | _ ->
            emitPushBits jit emitter (propertyKeyBits key)
            emitMethodValueReadInline emitter
        for arg in args do
            yield emitExpr jit emitter arg
        emitCallFromStackInline emitter args.Length
    | ECall(target, thisArg, args, kind, _isOptional) ->
        match target with
        | EFunction fn ->
            yield emitFunctionExpressionObject jit emitter fn false
        | ERead(EGlobalThis, Named name, false) ->
            emitGlobalBindingReadInline jit emitter name
        | _ -> yield emitExpr jit emitter target
        match thisArg with
        | Some thisExpr ->
            yield emitExpr jit emitter thisExpr
            for arg in args do
                yield emitExpr jit emitter arg
            emitCallFromStackInline emitter args.Length
        | None ->
            for arg in args do
                yield emitExpr jit emitter arg
            emitCallNoThisFromStackInline emitter args.Length kind
    | EBuiltinCall(name, args) ->
        match args with
        | [] ->
            emitNullaryBuiltinInline emitter name
        | [arg] ->
            yield emitExpr jit emitter arg
            emitUnaryBuiltinInline emitter name
        | [left; right] ->
            yield emitExpr jit emitter left
            yield emitExpr jit emitter right
            emitBinaryBuiltinInline emitter name false false
        | [_; _; _] | [_; _; _; _] ->
            for arg in args do
                yield emitExpr jit emitter arg
            emitFlushStackCache emitter
            emitThreadedCall emitter (getMultiArgBuiltinWord jit name args.Length)
        | _ ->
            failwithf "BaselineV4: builtin access supports up to 4 arguments for '%s' (%d provided)" name args.Length
    | EUnary(Js.Lang.Ast.Delete, EVar name) ->
        match bindingRef emitter name with
        | Global ->
            emitThreadedCallWithValueStackEffect emitter (getGlobalBindingDeleteWord jit) 8 (fun () ->
                emitter.Buffer.MovImm32(Reg.RAX, (uint32 (getNameSymbol name))))
        | _ -> emitPushBits jit emitter (int64 Js.Value.Tagged.jsFalse)
    | EUnary(Js.Lang.Ast.Neg, inner) ->
        // Not `0 - x`: that is +0 for x = 0. A Smi other than 0 and the smallest one is
        // negated inline; the rest (-0, heap numbers, values to convert) is js_neg_runtime.
        yield emitExpr jit emitter inner
        emitUnaryBuiltinInline emitter "js_neg_runtime"
    | EUnary(Js.Lang.Ast.Pos, inner) ->
        yield emitExpr jit emitter inner
        emitUnaryBuiltinInline emitter "to_number_runtime"
    | EUnary(Js.Lang.Ast.Void, inner) ->
        yield emitExpr jit emitter inner
        emitDropPushUndefinedInline emitter
    | EUnary(Js.Lang.Ast.TypeOf, inner) ->
        yield emitTypeofOperandValue jit emitter inner
        emitThreadedCall emitter (getTypeofWord jit)
    | EUnary(op, inner) ->
        match tryGetUnaryBuiltinSpec op with
        | Some builtinName ->
            yield emitExpr jit emitter inner
            emitUnaryBuiltinInline emitter builtinName
        | None ->
            yield emitExpr jit emitter inner
            match tryGetUnaryWordForOp jit op with
            | Some word -> emitThreadedCall emitter word
            | None ->
                emitFlushStackCache emitter
                emitter.Buffer.SubImm32(Reg.R13, 8)
                emitPushUndefinedInline emitter
    | EBinary(Js.Lang.Ast.And, a, b) ->
        yield emitExpr jit emitter a
        let falsePatches = emitAndKeepFalseInline emitter
        yield emitExpr jit emitter b
        emitFlushStackCache emitter
        patchRel32Operands emitter falsePatches emitter.Buffer.Position
    | EBinary(Js.Lang.Ast.Or, a, b) ->
        yield emitExpr jit emitter a
        let keepLeftPatch = emitOrKeepTrueInline emitter
        yield emitExpr jit emitter b
        emitFlushStackCache emitter
        patchRel32FromAfterOperand emitter keepLeftPatch emitter.Buffer.Position
    | EBinary(Js.Lang.Ast.NullCoalesce, a, b) ->
        yield emitExpr jit emitter a
        let keepLeftPatch = emitNullishKeepInline emitter
        yield emitExpr jit emitter b
        emitFlushStackCache emitter
        patchRel32FromAfterOperand emitter keepLeftPatch emitter.Buffer.Position
    | TypeofLiteralCompare(inner, expectedCode, invertBool) ->
        yield emitTypeofOperandValue jit emitter inner
        emitTypeofCompareInline emitter expectedCode invertBool
    | StrictImmediateCompare(inner, bits, invertBool) ->
        yield emitExpr jit emitter inner
        emitStrictImmediateCompareInline emitter bits invertBool
    | EBinary(Js.Lang.Ast.BitOr, EBinary((Js.Lang.Ast.Add | Js.Lang.Ast.Sub) as innerOp, a, b), rhsZero)
        when (not effectCheckEnabledLazy.Value) && trySmiLiteralBits rhsZero = Some 1 ->
        match trySmiLiteralBits b with
        | Some rhsSmi when (innerOp = Js.Lang.Ast.Add || rhsSmi <> Int32.MinValue + 1) ->
            yield emitExpr jit emitter a
            emitSmiAddSubOrZeroConstRhs jit emitter innerOp (if innerOp = Js.Lang.Ast.Add then SmiAdd else SmiSub) rhsSmi
        | _ ->
            yield emitExpr jit emitter (EBinary(innerOp, a, b))
            emitSmiBinaryConstRhs jit emitter Js.Lang.Ast.BitOr SmiBitOr 1
    | EBinary(rawOp, a, b) ->
        match tryInlineSmiOp rawOp, trySmiLiteralBits b with
        | Some smiOp, Some rhsSmi when (smiOp <> SmiSub || rhsSmi <> Int32.MinValue + 1) && (not effectCheckEnabledLazy.Value) ->
            yield emitExpr jit emitter a
            emitSmiBinaryConstRhs jit emitter rawOp smiOp rhsSmi
        | Some smiOp, _ when not effectCheckEnabledLazy.Value ->
            yield emitExpr jit emitter a
            yield emitExpr jit emitter b
            emitSmiBinary2Arg jit emitter rawOp smiOp
        | _ when rawOp = Js.Lang.Ast.Add ->
            yield emitExpr jit emitter a
            yield emitExpr jit emitter b
            emitAddInline emitter
        | _ ->
            match tryGetBinaryBuiltinSpec rawOp with
            | Some(builtinName, invertBool, swapOperands) ->
                yield emitExpr jit emitter a
                yield emitExpr jit emitter b
                emitBinaryBuiltinInline emitter builtinName invertBool swapOperands
            | None ->
                yield emitExpr jit emitter a
                yield emitExpr jit emitter b
                match tryGetBinaryWordForOp jit rawOp with
                | Some word -> emitThreadedCall emitter word
                | None ->
                    emitFlushStackCache emitter
                    emitter.Buffer.SubImm32(Reg.R13, 16)
                    emitPushUndefinedInline emitter
    | EConditional(cond, thn, els) ->
        let elsePatches = ResizeArray<int>()
        yield emitBranchOnCond jit emitter true cond elsePatches
        yield emitExpr jit emitter thn
        let endPatch = emitJumpInline emitter
        let elsePos = emitter.Buffer.Position
        patchRel32Operands emitter elsePatches elsePos
        yield emitExpr jit emitter els
        emitFlushStackCache emitter
        patchRel32FromAfterOperand emitter endPatch emitter.Buffer.Position
    | EAssign(EVar name, value) ->
        yield emitExpr jit emitter value
        emitStoreLocalInline emitter name
        emitGlobalNamedStoreIfNeeded jit emitter name
    | EAssign(ERead(baseExpr, key, _), value) ->
        yield emitExpr jit emitter baseExpr
        match key with
        | Computed((ELiteral(LString _)) as keyExpr) -> yield emitExpr jit emitter keyExpr
        | Computed keyExpr -> yield emitExpr jit emitter keyExpr
        | Named _ -> ()
        | _ -> emitPushBits jit emitter (propertyKeyBits key)
        yield emitExpr jit emitter value
        match key with
        | Computed _ ->
            emitComputedWriteInline jit emitter key
        | Named name ->
            let icSlotAddr = allocNamedWriteICSlot name
            emitFlushStackCache emitter
            emitter.Buffer.MovImm32(Reg.RAX, (uint32 (propertyKeyOperand key)))
            emitter.Buffer.MovImm64(Reg.R9, uint64 icSlotAddr)
            emitThreadedCallNoLiveCache emitter (getSemanticNamedWriteICWord jit)
        | _ ->
            emitFlushStackCache emitter
            emitter.Buffer.MovImm32(Reg.RAX, (uint32 (propertyKeyOperand key)))
            emitThreadedCallNoLiveCache emitter (getSemanticWriteWord jit)
    | EAssign(lhs, value) ->
        yield emitExpr jit emitter lhs
        yield emitExpr jit emitter value
        emitFlushStackCache emitter
        emitter.Buffer.XorRegReg(Reg.RAX, Reg.RAX)
        emitThreadedCallNoLiveCache emitter (getSemanticWriteWord jit)
    | EAwait(_, inner) ->
        match emitter.Suspend with
        | Some suspend when suspend.Kind = Async || suspend.Kind = AsyncGenerator ->
            yield emitExpr jit emitter inner
            emitSuspendYield jit emitter CoroLayout.kindAwait suspend
        | _ ->
            yield emitTopLevelAwaitSyncPeekInline jit emitter inner
    | EYield(_, operand) ->
        match operand with
        | Some inner -> yield emitExpr jit emitter inner
        | None -> emitPushUndefinedInline emitter
        // Outside a suspendable function (which the parser does not produce) a
        // yield is just its operand, as before.
        match emitter.Suspend with
        | Some suspend ->
            if suspend.Kind = AsyncGenerator then emitSuspendYield jit emitter CoroLayout.kindAwait suspend
            emitSuspendYield jit emitter CoroLayout.kindYield suspend
        | None -> ()
    | EYieldStar(_, inner) ->
        yield emitExpr jit emitter inner
        // Outside a suspendable function (which the parser does not produce) there
        // is nothing to delegate from; the operand is the value, like a bare yield.
        emitter.Suspend |> Option.iter (emitYieldDelegate jit emitter)
}

/// After a finally body (or a for-of close): continue the completion recorded in
/// `s`. Emitted outside the scope of `s`, so each re-issued exit passes through the
/// next enclosing finally in turn. Every non-normal arm ends in a jump or a throw,
/// so RAX still holds the kind on each fall-through.
and private emitFinallyDispatch (jit: JitCompiler) (emitter: ThreadedEmitter) (s: FinallyScope) =
    emitFlushStackCache emitter
    emitLoadTempToRegInline emitter s.KindTemp Reg.RAX
    let emitArm kind (emitBody: unit -> unit) =
        emitter.Buffer.CmpImm32(Reg.RAX, (int32 (Js.Value.Tagged.mkSmi kind)))
        emitter.Buffer.JneRel32(0)
        let skipPatch = emitter.Buffer.Position - 4
        emitBody ()
        emitFlushStackCache emitter
        patchRel32 emitter.Buffer skipPatch emitter.Buffer.Position
    emitter.Buffer.CmpImm32(Reg.RAX, (int32 (Js.Value.Tagged.mkSmi finallyKindNormal)))
    emitter.Buffer.JeRel32(0)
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
    (body: Stmt list) = emitTask {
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

    yield emitExpr jit emitter source
    emitStoreTopToTempInline emitter sourceTemp
    emitPushRuntimeContextSlotInline emitter CoroLayout.ContextSlot.forofOpen
    emitPushUndefinedInline emitter
    emitPushTempInline emitter sourceTemp
    emitCallFromStackInline emitter 1
    emitStoreTopToTempInline emitter iterTemp
    emitFlushStackCache emitter
    buf.MovImm64(Reg.RAX, (uint64 (Js.Value.Tagged.mkSmi 0)))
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
    emitFlushStackCache emitter
    let iterDisp = localRootDisp emitter iterTemp
    buf.Mov32RegMemDisp32(Reg.RSI, Reg.RBP, iterDisp)
    buf.AddRegReg(Reg.RSI, Reg.R14)
    buf.Mov32RegMemDisp32(Reg.RCX, Reg.RSI, 0)                 // header
    buf.MovRegReg(Reg.RDX, Reg.RCX)
    buf.Emit(andImm32 Reg.RDX 0xFF)
    buf.CmpImm32(Reg.RDX, (int32 Js.Value.Tagged.HeapTag.Array))
    buf.JeRel32(0)
    let isArrayPatch = buf.Position - 4
    // An array that outgrew its storage leaves a forwarding header (tag 7, new
    // reference at +4) behind, and references to the old place stay valid. Follow it
    // once and keep the new reference, so the loop indexes the live array.
    buf.CmpImm32(Reg.RDX, 7)
    buf.JneRel32(0)
    let notArrayPatch = buf.Position - 4
    buf.Mov32RegMemDisp32(Reg.RAX, Reg.RSI, 4)
    buf.MovMemDisp32Reg(Reg.RBP, iterDisp, Reg.RAX)
    buf.JmpRel32(0)
    patchRel32 buf (buf.Position - 4) loopPos
    patchRel32 buf isArrayPatch buf.Position
    buf.ShrImm(Reg.RCX, 16)                               // small length, or the large sentinel
    buf.CmpImm32(Reg.RCX, (int32 Js.QuoteLang.TypedPtr.Offsets.LargeArrayLengthSentinel))
    buf.JeRel32(0)
    let largePatch = buf.Position - 4
    buf.AddImm32(Reg.RSI, (int32 Js.QuoteLang.TypedPtr.Offsets.ArrayData))
    buf.JmpRel32(0)
    let haveLengthPatch = buf.Position - 4
    patchRel32 buf largePatch buf.Position
    buf.Mov32RegMemDisp32(Reg.RCX, Reg.RSI, (int32 Js.QuoteLang.TypedPtr.Offsets.LargeArrayLength))
    buf.AddImm32(Reg.RSI, (int32 Js.QuoteLang.TypedPtr.Offsets.LargeArrayData))
    patchRel32 buf haveLengthPatch buf.Position
    // RCX = length, RSI = address of element 0.
    emitLoadTempToRegInline emitter idxTemp Reg.RAX
    buf.Emit(X64.sarImm Reg.RAX 3)
    buf.CmpRegReg(Reg.RCX, Reg.RAX)
    buf.Emit(X64.jleRel32 0)
    let arrayDonePatch = buf.Position - 4
    buf.Emit(movReg32MemSibDisp8 Reg.RAX Reg.RSI Reg.RAX 4 0y)
    buf.CmpImm32(Reg.RAX, 7)                              // hole
    buf.JeRel32(0)
    let holePatch = buf.Position - 4
    emitPushRaxMemoryInline emitter
    buf.JmpRel32(0)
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
    emitCallFromStackInline emitter 2
    emitFlushStackCache emitter
    buf.Emit(movReg32MemDisp8 Reg.RAX Reg.R13 -8y)
    buf.Mov32RegMemDisp32(Reg.RCX, Reg.R14, (runtimeContextSlotDisp CoroLayout.ContextSlot.forofDone))
    buf.CmpRegReg(Reg.RAX, Reg.RCX)
    buf.JneRel32(0)
    let slowValuePatch = buf.Position - 4
    buf.SubImm32(Reg.R13, 8)
    patchRel32 buf arrayDonePatch buf.Position
    // Exhausted: a normal completion; nothing to close.
    emitter.StackCacheDepth <- 0
    emitEnterFinallyInline emitter scope finallyKindNormal
    // The value is on the eval stack (in memory).
    patchRel32 buf haveValuePatch buf.Position
    patchRel32 buf slowValuePatch buf.Position
    emitter.StackCacheDepth <- 0
    emitLoadTempToRegInline emitter idxTemp Reg.RAX
    buf.AddImm32(Reg.RAX, 8)
    emitStoreRawToTempInline emitter idxTemp Reg.RAX
    emitStoreLocalAndDropInline jit emitter targetName

    for stmt in body do yield emitStmt jit emitter stmt
    let continuePos = buf.Position
    patchJumpTarget emitter loopCtrl.ContinueTarget continuePos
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
    buf.AddImm32(Reg.RSP, 64)
    emitRspCheckSave buf
    emitValueStackAtBaseCheck buf
    emitter.StackCacheDepth <- 0
    emitStoreTaggedRegToTempInline emitter scope.ValueTemp Reg.RAX
    buf.MovImm64(Reg.RDX, (uint64 (Js.Value.Tagged.mkSmi finallyKindThrow)))
    emitStoreTaggedRegToTempInline emitter scope.KindTemp Reg.RDX

    // -- the close, entered by every completion of the loop.
    emitFlushStackCache emitter
    patchRel32Operands emitter (List.ofSeq scope.EntryPatches) buf.Position
    emitValueStackAtBaseCheck buf
    emitLoadTempToRegInline emitter scope.KindTemp Reg.RAX
    buf.CmpImm32(Reg.RAX, (int32 (Js.Value.Tagged.mkSmi finallyKindNormal)))
    buf.JeRel32(0)
    let nothingToClosePatch = buf.Position - 4
    // An array that is still in place has no iterator to close.
    buf.Mov32RegMemDisp32(Reg.RSI, Reg.RBP, iterDisp)
    buf.AddRegReg(Reg.RSI, Reg.R14)
    buf.Mov32RegMemDisp32(Reg.RCX, Reg.RSI, 0)
    buf.Emit(andImm32 Reg.RCX 0xFF)
    buf.CmpImm32(Reg.RCX, (int32 Js.Value.Tagged.HeapTag.Array))
    buf.JeRel32(0)
    let arrayNoClosePatch = buf.Position - 4
    let emitCloseCall (isThrow: bool) =
        emitPushRuntimeContextSlotInline emitter CoroLayout.ContextSlot.forofClose
        emitPushUndefinedInline emitter
        emitPushTempInline emitter iterTemp
        emitPushBits jit emitter (int64 (Js.Value.Tagged.mkBool isThrow))
        emitCallFromStackInline emitter 2
        emitDropInline emitter
        emitFlushStackCache emitter
    buf.CmpImm32(Reg.RAX, (int32 (Js.Value.Tagged.mkSmi finallyKindThrow)))
    buf.JeRel32(0)
    let throwClosePatch = buf.Position - 4
    // break / return / continue-outer: an exception from `return()` replaces the
    // completion and propagates from here, outside the loop's own handler.
    emitCloseCall false
    buf.JmpRel32(0)
    let closedPatch = buf.Position - 4
    // throw: close under a handler of its own and discard whatever it throws.
    patchRel32 buf throwClosePatch buf.Position
    emitter.StackCacheDepth <- 0
    let closeStubPatch, closeTargetPatch = emitPushExceptionHandlerInline emitter
    emitter.ActiveExceptionHandlers <- outerDepth + 1
    emitCloseCall true
    emitPopExceptionHandlerInline emitter
    emitter.ActiveExceptionHandlers <- outerDepth
    buf.JmpRel32(0)
    let closedAfterThrowPatch = buf.Position - 4
    patchRel32 buf closeStubPatch buf.Position
    emitB4CatchRestoreStub buf
    patchRel32 buf closeTargetPatch buf.Position
    buf.AddImm32(Reg.RSP, 64)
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
}

and private emitTryStatement jit emitter body catchClause finallyBody =
    emitTask {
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
        for stmt in body do yield emitStmt jit emitter stmt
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
            emitter.Buffer.AddImm32(Reg.RSP, 64)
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
            emitter.Buffer.MovImm64(Reg.RDX, (uint64 (Js.Value.Tagged.mkSmi finallyKindThrow)))
            emitStoreTaggedRegToTempInline emitter s.KindTemp Reg.RDX
        emitHandlerLanding tryHandlerInfo catchTargetPatch
        match catchClause, scope with
        | Some c, None ->
            emitBindCatchParameter c
            for stmt in c.Body do yield emitStmt jit emitter stmt
        | Some c, Some s ->
            emitBindCatchParameter c
            // The catch body is part of the region the finally protects: give it a
            // handler of its own that lands on the throw completion, so a throw,
            // return, break or continue inside catch still runs the finally body.
            let catchStubPatch, catchThrowPatch = emitPushExceptionHandlerInline emitter
            patchRel32 emitter.Buffer catchStubPatch restoreStubPos
            emitter.ActiveExceptionHandlers <- outerDepth + 1
            setLiveHandlers [ catchHandlerInfo ]
            for stmt in c.Body do yield emitStmt jit emitter stmt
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
            emitDropInline emitter
        emitter.FinallyStack <- outerFinallyStack
        match scope, finallyBody with
        | Some s, Some finallyStmts ->
            // The one copy of the finally body. It is outside its own scope: a
            // return/throw/break of its own simply replaces the recorded completion.
            emitFlushStackCache emitter
            patchRel32Operands emitter (List.ofSeq s.EntryPatches) emitter.Buffer.Position
            emitValueStackAtBaseCheck emitter.Buffer
            for stmt in finallyStmts do yield emitStmt jit emitter stmt
            emitFinallyDispatch jit emitter s
        | _ ->
            noExceptionPatch
            |> Option.iter (fun patch -> patchRel32FromAfterOperand emitter patch emitter.Buffer.Position)
    }

and private emitSwitchStatement jit emitter expr cases =
    emitTask {
        let switchBreakTarget: JumpTarget = makeJumpTarget emitter
        let restoreLabel = bindPendingLabel emitter switchBreakTarget None
        emitter.BreakStack <- switchBreakTarget :: emitter.BreakStack
        let switchTemp = sprintf "$b4$switch%d" emitter.Buffer.Position
        yield emitExpr jit emitter expr
        emitStoreTopToTempInline emitter switchTemp
        let switchDisp = localRootDisp emitter switchTemp
        let caseEntries = ResizeArray<SwitchCase * int option>()
        for case in cases do
            match case.Test with
            | Some test ->
                yield emitExpr jit emitter test
                emitPushCachedRaxResult emitter (fun () ->
                    emitter.Buffer.MovRegMemDisp32(Reg.RAX, Reg.RBP, switchDisp))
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
            for stmt in case.Body do yield emitStmt jit emitter stmt
        let donePos = emitter.Buffer.Position
        let noMatchTarget = defaultCasePos |> Option.defaultValue donePos
        patchRel32FromAfterOperand emitter noMatchPatch noMatchTarget
        patchJumpTarget emitter switchBreakTarget donePos
        emitter.BreakStack <- List.tail emitter.BreakStack
        restoreLabel ()
    }

and private emitStmt (jit: JitCompiler) (emitter: ThreadedEmitter) (stmt: Stmt) = emitTask {
    notePosition emitter stmt
    emitValueStackAtBaseCheck emitter.Buffer
    match stmt with
    | SExpr(RealmIntrinsicCall Js.Lang.Ast.MakeArguments (EVar name :: _))
        when Set.contains name emitter.RestFrameReadNames || Set.contains name emitter.PlainArgumentsNames ->
        // The rest array only sees `.length` / numeric-index reads, or is never
        // made at all: skip turning it into a spec Arguments object.
        ()
    | SExpr expr ->
        match tryEmitLocalStepExpr jit emitter expr with
        | Some fastEmission -> yield fastEmission
        | None ->
            match expr with
            | EWrite(baseExpr, Computed keyExpr, value, isStrict) when not effectCheckEnabledLazy.Value ->
                yield emitExpr jit emitter baseExpr
                yield emitExpr jit emitter keyExpr
                yield emitExpr jit emitter value
                emitComputedWriteVoidInlineStrictness jit emitter isStrict
            | EAssign(ERead(baseExpr, Computed keyExpr, _), value) when not effectCheckEnabledLazy.Value ->
                yield emitExpr jit emitter baseExpr
                yield emitExpr jit emitter keyExpr
                yield emitExpr jit emitter value
                emitComputedWriteVoidInlineStrictness jit emitter false
            | _ ->
                yield emitExpr jit emitter expr
                emitDropInline emitter
    | SBlock body ->
        for stmt in body do yield emitStmt jit emitter stmt
    | SVarDecl decls ->
        for decl in decls do
            if decl.Kind <> Var && Set.contains decl.Name emitter.GlobalLexicals then
                match decl.Value with
                | Some value -> yield emitExpr jit emitter value
                | None -> emitPushUndefinedInline emitter
                emitGlobalLexicalInit jit emitter decl.Name
            else
                match decl.Value with
                | Some value ->
                    yield emitExpr jit emitter value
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
        | Some expr ->
            yield emitExpr jit emitter expr
            match emitter.Suspend with
            | Some suspend when suspend.Kind = AsyncGenerator -> emitSuspendYield jit emitter CoroLayout.kindAwait suspend
            | _ -> ()
        | None -> emitPushUndefinedInline emitter
        emitReturnTopValue jit emitter
    | SDeferredBody _ -> invalidOp "deferred body reached baseline emission"
    | SThrow expr ->
        yield emitExpr jit emitter expr
        emitThreadedCall emitter (getSemanticThrowWord jit)
        emitDropInline emitter
    | SIf(cond, thn, els) ->
        let elsePatches = ResizeArray<int>()
        yield emitBranchOnCond jit emitter true cond elsePatches
        for stmt in thn do yield emitStmt jit emitter stmt
        let endPatch = emitJumpInline emitter
        let elsePos = emitter.Buffer.Position
        patchRel32Operands emitter elsePatches elsePos
        match els with
        | Some body -> for stmt in body do yield emitStmt jit emitter stmt
        | None -> ()
        emitFlushStackCache emitter
        patchRel32FromAfterOperand emitter endPatch emitter.Buffer.Position
    | SLoop(_, ForIn, init, Some source, None, body) ->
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
            let sourceTemp = sprintf "$b4$iterSource%d" suffix
            yield emitExpr jit emitter source
            emitDupInline emitter
            emitStoreTopToTempInline emitter sourceTemp
            emitThreadedCall emitter (getForInKeysWord jit)
            emitStoreTopToTempInline emitter iterTemp
            emitArrayLenSmiToTempInline emitter iterTemp lenTemp
            emitter.Buffer.MovImm64(Reg.RAX, (uint64 (Js.Value.Tagged.mkSmi 0)))
            emitStoreRawToTempInline emitter idxTemp Reg.RAX
            emitter.LoopStack <- loopCtrl :: emitter.LoopStack
            emitter.BreakStack <- loopCtrl.BreakTarget :: emitter.BreakStack
            emitFlushStackCache emitter
            let loopPos = emitter.Buffer.Position
            emitLoadTempToRegInline emitter idxTemp Reg.RAX
            emitLoadTempToRegInline emitter lenTemp Reg.RCX
            emitter.Buffer.CmpRegReg(Reg.RCX, Reg.RAX)
            emitter.Buffer.Emit(X64.jleRel32 0)
            let donePatch = emitter.Buffer.Position - 4
            // A key deleted before it is reached is not visited ([[HasProperty]]).
            emitArrayGetToStackInline emitter iterTemp idxTemp
            emitPushTempInline emitter sourceTemp
            emitBinaryBuiltinInline emitter "js_in" false false
            let skipPatches = emitJumpIfFalseInline emitter
            emitArrayGetToStackInline emitter iterTemp idxTemp
            emitStoreLocalAndDropInline jit emitter targetName
            for stmt in body do yield emitStmt jit emitter stmt
            emitFlushStackCache emitter
            let continuePos = emitter.Buffer.Position
            patchRel32Operands emitter skipPatches continuePos
            patchJumpTarget emitter loopCtrl.ContinueTarget continuePos
            if loopNeedsCapturedLexicalClone emitter init then
                emitCloneEnvInline emitter
            emitLoadTempToRegInline emitter idxTemp Reg.RAX
            emitter.Buffer.AddImm32(Reg.RAX, 8)
            emitStoreRawToTempInline emitter idxTemp Reg.RAX
            let backPatch = emitJumpInline emitter
            patchRel32FromAfterOperand emitter backPatch loopPos
            let donePos = emitter.Buffer.Position
            patchRel32 emitter.Buffer donePatch donePos
            patchJumpTarget emitter loopCtrl.BreakTarget donePos
            emitter.LoopStack <- List.tail emitter.LoopStack
            emitter.BreakStack <- List.tail emitter.BreakStack
            restoreLabel ()
    | SLoop(_, ForOf, init, Some source, None, body) ->
        match forLoopTargetName init with
        | None ->
            emitUnsupported jit emitter
            emitDropInline emitter
        | Some targetName ->
            yield emitForOf jit emitter init targetName source body
    | SLoop(siteId, kind, init, cond, step, body) ->
        let loopCtrl: LoopControl = { BreakTarget = makeJumpTarget emitter; ContinueTarget = makeJumpTarget emitter }
        let restoreLabel = bindPendingLabel emitter loopCtrl.BreakTarget (Some loopCtrl.ContinueTarget)
        match init with Some s -> yield emitStmt jit emitter s | None -> ()
        emitter.LoopStack <- loopCtrl :: emitter.LoopStack
        emitter.BreakStack <- loopCtrl.BreakTarget :: emitter.BreakStack
        emitFlushStackCache emitter
        let loopPos = emitter.Buffer.Position
        let exitPatches = ResizeArray<int>()
        match cond with
        | Some condExpr when kind <> DoWhile ->
            yield emitBranchOnCond jit emitter true condExpr exitPatches
        | _ -> ()
        for stmt in body do yield emitStmt jit emitter stmt
        let continuePos = emitter.Buffer.Position
        patchJumpTarget emitter loopCtrl.ContinueTarget continuePos
        if loopNeedsCapturedLexicalClone emitter init then
            emitCloneEnvInline emitter
        match kind, cond with
        | DoWhile, Some condExpr ->
            let donePatches = ResizeArray<int>()
            yield emitBranchOnCond jit emitter true condExpr donePatches
            emitBackedgeProbe emitter siteId stmt
            let backPatch = emitJumpInline emitter
            patchRel32FromAfterOperand emitter backPatch loopPos
            patchRel32Operands emitter donePatches emitter.Buffer.Position
        | _ ->
            match step with
            | Some e ->
                match tryEmitLocalStepExpr jit emitter e with
                | Some fastEmission -> yield fastEmission
                | None ->
                    yield emitExpr jit emitter e
                    emitDropInline emitter
            | None -> ()
            emitBackedgeProbe emitter siteId stmt
            let backPatch = emitJumpInline emitter
            patchRel32FromAfterOperand emitter backPatch loopPos
            patchRel32Operands emitter exitPatches emitter.Buffer.Position
        let donePos = emitter.Buffer.Position
        patchJumpTarget emitter loopCtrl.BreakTarget donePos
        emitter.LoopStack <- List.tail emitter.LoopStack
        emitter.BreakStack <- List.tail emitter.BreakStack
        restoreLabel ()
    | STry(body, catchClause, finallyBody) ->
        yield emitTryStatement jit emitter body catchClause finallyBody
    | SSwitch(expr, cases) ->
        yield emitSwitchStatement jit emitter expr cases
    | SWith(expr, body) ->
        yield emitExpr jit emitter expr
        emitDropInline emitter
        for stmt in body do yield emitStmt jit emitter stmt
    | SLabel(label, body) ->
        match body with
        | [single] ->
            match single with
            | SLoop _
            | SSwitch _ ->
                emitter.PendingLabel <- Some label
                yield emitStmt jit emitter single
            | _ ->
                let breakTarget: JumpTarget = makeJumpTarget emitter
                let hadOld, oldTarget = emitter.Labels.TryGetValue label
                emitter.Labels.[label] <- { BreakTarget = breakTarget; ContinueTarget = None }
                for stmt in body do yield emitStmt jit emitter stmt
                let donePos = emitter.Buffer.Position
                patchJumpTarget emitter breakTarget donePos
                if hadOld then emitter.Labels.[label] <- oldTarget
                else ignore (emitter.Labels.Remove label)
        | _ ->
            let breakTarget: JumpTarget = makeJumpTarget emitter
            let hadOld, oldTarget = emitter.Labels.TryGetValue label
            emitter.Labels.[label] <- { BreakTarget = breakTarget; ContinueTarget = None }
            for stmt in body do yield emitStmt jit emitter stmt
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
        yield emitExpr jit emitter expr
        emitDropInline emitter
}

let compileProgramWithOptions
    (jit: JitCompiler)
    (options: CompileOptions)
    (program: Program)
    : CompileResult =
    let profileEnabled = baselineV4ProfileEnabled()
    let profileAcc =
        if profileEnabled then
            Some {
                NestedFunctionCount = 0
                NestedFunctionBytes = 0
                NestedFunctionWriteTicks = 0L
            }
        else
            None
    let lazyStubBatch = ResizeArray<string * int>()
    let globalLexicalDecls = program.ScriptLexicalDecls
    let layout, analyzeTicks = measureTicks profileEnabled (fun () -> analyzeProgram options.Tiering program)
    let valueStackSlots, stackSlotsTicks =
        measureTicks profileEnabled (fun () -> stmtListValueStackSlots program.Body)
    let emitter = {
        Jit = jit
        Buffer = CodeBuffer(4096)
        Patches = ResizeArray()
        Locals = System.Collections.Generic.Dictionary<string, int32>()
        Layout = layout
        FunctionName = Js.Compile.JsIR.ScriptFunctionName
        FunctionIndex = None
        GlobalLexicals = globalLexicalDecls |> Seq.map fst |> Set.ofSeq
        Parameters = []
        SnapshotLocals = declarationOrderedLocalNames layout None [] None program.Body
        RestFrameReadNames = Set.empty
        PlainArgumentsNames = Set.empty
        Suspend = None
        ShapeRegistry = options.ShapeRegistry
        SyncShapeTable = options.SyncShapeTable
        DeferFunctionBodies = options.DeferFunctionBodies
        LazyStubBatch = Some lazyStubBatch
        StackBytes = 0
        StackSizePatches = ResizeArray()
        LocalRootTablePatches = ResizeArray()
        LocalRootCountPatches = ResizeArray()
        LocalRootInitCountPatches = ResizeArray()
        LocalRootDisps = HashSet()
        RestFrameReads = System.Collections.Generic.SortedDictionary<int, int32>()
        RestFrameCopyJump = None
        ValueStackSlots = valueStackSlots + 1
        ReturnPatches = ResizeArray()
        Labels = System.Collections.Generic.Dictionary<string, LabelTarget>(StringComparer.Ordinal)
        WordCount = 0
        UnsupportedCount = 0
        NextLocalDisp = initialInternalLocalBytes ()
        ActiveExceptionHandlers = 0
        NextChildIndex = 0
        Profile = profileAcc
        PendingLabel = None
        LoopStack = []
        BreakStack = []
        FinallyStack = []
        StackCacheEnabled = baselineV4StackCacheEnabled()
        StackCacheDepth = 0
        Positions = ResizeArray()
    }
    let initTicks =
        measureUnitTicks profileEnabled (fun () ->
            emitter.Buffer.Push(Reg.RBP)
            emitter.Buffer.MovRegReg(Reg.RBP, Reg.RSP)
            emitter.Buffer.Push(Reg.R12)
            emitter.Buffer.Push(Reg.R13)
            emitter.Buffer.Push(Reg.R14)
            emitter.Buffer.Push(Reg.R15)
            emitter.Buffer.MovRegMemDisp8(Reg.R14, Reg.RDI, 48y)
            emitter.Buffer.MovRegMemDisp8(Reg.R12, Reg.RDI, 0y)
            emitter.Buffer.MovRegMemDisp32(Reg.RAX, Reg.R14, entryRBPDisp)
            emitter.Buffer.CmpImm32(Reg.RAX, 0)
            emitter.Buffer.Emit(X64.cmove Reg.RAX Reg.RBP)
            emitter.Buffer.MovMemDisp32Reg(Reg.R14, entryRBPDisp, Reg.RAX)
            emitReserveStackFrame emitter
            emitEnterCurrentBaselineFtIdxInline emitter -1
            emitInitializeRootMetadata emitter
            emitter.Buffer.MovRegReg(Reg.R13, Reg.RSP)
            emitter.Buffer.MovImm64(Reg.RAX, (uint64 Js.Value.Tagged.jsUndefined))
            emitter.Buffer.MovMemDisp32Reg(Reg.RBP, envFrameDisp, Reg.RAX)
            emitAllocateEnvInline emitter
            emitInitializeStackLocalsInline emitter)

    let hoistTicks =
        measureUnitTicks profileEnabled (fun () ->
            let hoistedDecls =
                if emitter.Layout.Children.Length = 0 then [] else hoistedFunctionDecls program.Body
            if program.Kind = Script then
                let syntheticLocals = Set.ofList program.SyntheticLocals
                let vars =
                    Seq.append
                        (let vars = ResizeArray<string>()
                         iterDeclarations true program.Body vars.Add
                         vars :> seq<string>)
                        (hoistedDecls |> Seq.map (fun (name, _, _) -> name))
                    |> Seq.filter (fun name -> not (Set.contains name syntheticLocals))
                    |> Seq.distinct
                    |> Seq.toList
                let varSet = Set.ofList vars
                let seen = newNameHashSet()
                let conflict =
                    globalLexicalDecls
                    |> List.tryPick (fun (name, _) ->
                        if not (seen.Add name) || Set.contains name varSet then Some name
                        else None)
                match conflict with
                | Some name -> emitGlobalDeclaration jit emitter 5 name
                | None -> ()
                // Validate the entire declaration set before installing any
                // binding or running a hoisted function initializer.
                for name, _ in globalLexicalDecls do
                    emitGlobalDeclaration jit emitter 1 name
                for name in vars do
                    emitGlobalDeclaration jit emitter 0 name
                for name, kind in globalLexicalDecls do
                    emitGlobalDeclaration jit emitter (if kind = Const then 4 else 3) name
                for name in vars do
                    emitGlobalDeclaration jit emitter 2 name
                    emitGlobalVarDeclare jit emitter name
            if not (List.isEmpty hoistedDecls) then
                let escapingFunctionRefs =
                    if emitter.DeferFunctionBodies then Set.empty
                    else collectEscapingFunctionRefs program.Body
                for name, hoistedFn, childIndex in hoistedDecls do
                    emitFunctionObjectWithLayout
                        jit
                        emitter
                        hoistedFn
                        (childLayoutForFunction emitter hoistedFn childIndex)
                        (emitter.DeferFunctionBodies || Set.contains name escapingFunctionRefs)
                    |> runEmitTask
                    emitStoreLocalInline emitter name
                    if program.Kind = Script then emitGlobalNamedStore jit emitter name
                    else emitGlobalNamedStoreIfNeeded jit emitter name
                    emitDropInline emitter)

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
                    emitStmt jit emitter stmt |> runEmitTask
                match lastStmt with
                | SExpr expr ->
                    notePosition emitter lastStmt
                    emitExpr jit emitter expr |> runEmitTask
                | stmt ->
                    emitStmt jit emitter stmt |> runEmitTask
                    emitPushUndefinedInline emitter)

    let (code, patches), finishTicks =
        measureTicks profileEnabled (fun () ->
            if emitter.ReturnPatches.Count > 0 then
                emitFlushStackCache emitter
                let epiloguePos = emitter.Buffer.Position
                for patch in emitter.ReturnPatches do
                    patchRel32FromAfterOperand emitter patch epiloguePos
            emitResultInline emitter
            emitRestoreCurrentBaselineFtIdxInline emitter

            emitter.Buffer.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
            emitReleaseStackFrame emitter
            emitter.Buffer.Pop(Reg.R15)
            emitter.Buffer.Pop(Reg.R14)
            emitter.Buffer.Pop(Reg.R13)
            emitter.Buffer.Pop(Reg.R12)
            emitter.Buffer.Pop(Reg.RBP)
            emitter.Buffer.Ret()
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
            }
        | None -> emptyCompileProfile
    installLazyStubsImpl jit lazyStubBatch
    {
        Code = code
        AddrPatches = patches
        WordCount = emitter.WordCount
        UnsupportedCount = emitter.UnsupportedCount
        Profile = profile
        Positions = List.ofSeq emitter.Positions
    }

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

let private baselineV4LazyCompile (ftIdx: int32) =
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
            let detail = if profileLazyBodies then Some { Prepared = 0L; Emitted = 0L; CodeBytes = 0 } else None
            let started = if profileLazyBodies then Stopwatch.GetTimestamp() else 0L
            compileFunctionBodyIntoSlot
                pending.LazyJit
                None
                detail
                pending.LazyShapeRegistry
                pending.LazySyncShapeTable
                (Some childLazyStubs)
                pending.LazyDeferFunctionBodies
                idx
                pending.Fn
                pending.LazyLayout
                false
            |> runEmitTask
            let published = if profileLazyBodies then Stopwatch.GetTimestamp() else 0L

            match pending.LazyShapeRegistry, pending.LazySyncShapeTable, startShapeCounter with
            | Some registry, Some sync, Some start when registry.NextCounter <> start -> sync registry
            | _ -> ()
            let shapeCountAfter =
                Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.ShapeCount)
            let shapeTransitionAfter =
                Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.ShapeTransitionCount)
            let stubs = if profileLazyBodies then Stopwatch.GetTimestamp() else 0L
            installLazyStubsImpl pending.LazyJit childLazyStubs
            pendingLazyFunctions.Remove idx |> ignore
            let activationCounterAddr = Js.Runtime.FuncTable.activationCountAddress()
            Marshal.WriteInt64(activationCounterAddr, Marshal.ReadInt64(activationCounterAddr) + 1L)
            let newAllocPtr = Js.Runtime.Heap.get().FreePtr()
            Js.Runtime.Context.writeCtx (int Js.Runtime.Context.ContextOffsets.AllocPtr) newAllocPtr
            forceMinorGcInLazyCallbackForTesting ()
            System.Threading.Interlocked.Increment(&baselineV4LazyCompileCount) |> ignore
            System.Threading.Interlocked.Add(&baselineV4LazyCompileTicks, sw.ElapsedTicks) |> ignore
            System.Threading.Interlocked.Add(&baselineV4LazyShapeCountDelta, shapeCountAfter - shapeCountBefore) |> ignore
            System.Threading.Interlocked.Add(&baselineV4LazyShapeTransitionDelta, shapeTransitionAfter - shapeTransitionBefore) |> ignore
            match detail with
            | Some p ->
                let finished = Stopwatch.GetTimestamp()
                eprintfn "[lazy-body] at=%d ft=%d span=%d bytes=%d children=%d prepare=%d emit=%d publish=%d sync=%d installAndFinish=%d"
                    started idx (pending.Fn.SourceEnd - pending.Fn.SourceStart) p.CodeBytes childLazyStubs.Count
                    (p.Prepared - started) (p.Emitted - p.Prepared) (published - p.Emitted) (stubs - published) (finished - stubs)
            | None -> ()
    with ex ->
        eprintfn "[baseline-v4-lazy] fatal ftIdx=%d: %s" idx (ex.ToString())
        System.Environment.FailFast(sprintf "BaselineV4 lazy compile failed for ftIdx=%d" idx, ex)

let private ensureBaselineV4LazyCompileDelegate () =
    if obj.ReferenceEquals(baselineV4LazyCompileDelegate, null) then
        baselineV4LazyCompileDelegate <- BaselineV4LazyCompileDelegate(baselineV4LazyCompile)
        baselineV4LazyCompileHandle <-
            Some(System.Runtime.InteropServices.GCHandle.Alloc(baselineV4LazyCompileDelegate))
    baselineV4LazyCompileDelegate

/// Import slot of the lazy-compile callback (Js.Asm.Memory.ImportSlots).
let baselineLazyCompileImportKey = "baseline:lazy_compile"

/// This process's entry point of the lazy-compile callback.
let baselineLazyCompileCallbackPtr () : int64 =
    int64 (Marshal.GetFunctionPointerForDelegate(ensureBaselineV4LazyCompileDelegate()))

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
            buf.JmpRel32(0)

        let sharedBodyPos = buf.Position
        for _, ftIdx in entries do
            let stubJmpPos = stubPositions.[ftIdx] + 5
            let rel = sharedBodyPos - (stubJmpPos + 5)
            buf.PatchInt32(stubJmpPos + 1, int32 rel)

        buf.Push(Reg.RBP)
        buf.MovRegReg(Reg.RBP, Reg.RSP)
        buf.Push(Reg.RBX)
        buf.Push(Reg.R12)
        buf.Push(Reg.R13)
        buf.Push(Reg.R14)
        buf.Push(Reg.R15)
        // The compile callback is a call that can collect (and it allocates): the
        // allocation pointer goes to the context before it and is read back after
        // it. Restoring the saved R12 instead left the first-called function
        // allocating at the pre-collection address, in the evacuated semispace.
        buf.MovMemDisp32Reg(Reg.R14, allocPtrDisp, Reg.R12)
        emitPushJsArgsRootFrame buf
        buf.MovRegReg(Reg.RBX, Reg.RSP)
        buf.Emit([| 0x41uy; 0x89uy; modrm 0b11 (Reg.low3 Reg.RDI) (Reg.low3 Reg.R15) |])
        buf.MovRegReg(Reg.RAX, Reg.RSP)
        buf.Emit(andImm32 Reg.RAX 15)
        buf.Emit(subRegReg Reg.RSP Reg.RAX)
        buf.Emit(Js.Asm.Memory.ImportSlots.movRaxFromBoundSlot baselineLazyCompileImportKey (baselineLazyCompileCallbackPtr ()))
        buf.Emit(X64.callReg Reg.RAX)
        buf.MovRegReg(Reg.RSP, Reg.RBX)
        emitPopRootDescriptor buf
        buf.Emit([| 0x44uy; 0x89uy; modrm 0b11 (Reg.low3 Reg.R15) (Reg.low3 Reg.RAX) |])
        buf.Pop(Reg.R15)
        buf.Pop(Reg.R14)
        buf.Pop(Reg.R13)
        buf.Pop(Reg.R12)
        buf.MovRegMemDisp32(Reg.R12, Reg.R14, allocPtrDisp)
        buf.Pop(Reg.RBX)
        buf.Pop(Reg.RBP)
        buf.ShlImm(Reg.RAX, 3)
        buf.MovImm64(Reg.RCX, (uint64 (Js.Runtime.FuncTable.baseAddress())))
        buf.AddRegReg(Reg.RAX, Reg.RCX)
        buf.Emit(movRegMem Reg.RAX Reg.RAX)
        // Guard the runtime-loaded jump target: an unpopulated/garbage func-table
        // entry must die HERE (ud2 at a perf-mapped address) rather than as an
        // anonymous jump to 0/3. Real code addresses are far above 64KB.
        buf.CmpImm32(Reg.RAX, 0x10000)
        buf.Emit([| 0x73uy; 0x02uy |])                 // jae +2 (skip ud2)
        buf.Emit([| 0x0Fuy; 0x0Buy |])                 // ud2
        buf.Emit(jmpReg Reg.RAX)

        let code = buf.ToArray()
        let codeBase = jit.WriteCode(code)
        match recordCodeBlockForPerfMap with
        | Some sink ->
            let perfLabels =
                [ yield "b4_lazy_stub_shared", sharedBodyPos
                  for KeyValue(ftIdx, stubPos) in stubPositions do
                      yield sprintf "b4_lazy_stub_ft%d" ftIdx, stubPos ]
                |> Map.ofList
            sink (int64 codeBase) code.Length perfLabels
        | None -> ()
        for _, ftIdx in entries do
            let stubAddr = int64 codeBase + int64 stubPositions.[ftIdx]
            Js.Runtime.FuncTable.patch ftIdx stubAddr

do installLazyStubsImpl <- compileBaselineV4LazyStubs

let compileProgram (jit: JitCompiler) (program: Program) : CompileResult =
    compileProgramWithOptions jit defaultCompileOptions program
