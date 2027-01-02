/// Lower Linear CPS (LExpr) to Low IR
/// This pass:
/// - Converts string variables to virtual registers (VReg)
/// - Lowers boxes to heap allocations
/// - Lowers closures to heap objects
/// - Lowers Try/Throw to stack-based EH
module Js.IR.LowerToLowIR

open Js.IR.Types
open Js.IR.Linearity
open Js.IR.Ident

module Low = Js.IR.LowIR

let private smi (n: int64) =
    (n <<< 3) ||| 1L

// ============================================================================
// Heap layout constants
// ============================================================================

/// Box layout: [value:8]
/// A box is just a heap cell containing a single value
module BoxLayout =
    let Size = 8L
    let HeaderOffset = 0L
    let ValueOffset = 4L
    // Box header: tag=5, magic=0x42, slotCount=1 (one 32-bit slot holding the boxed value)
    let Header = 5L ||| (0x42L <<< 8) ||| (1L <<< 16)  // 0x00014205
    let AliasSize = 8L
    let AliasTargetOffset = 4L
    // Alias header: tag=5, magic=0x43, slotCount=1 (one 32-bit heap-relative target cell)
    let AliasHeader = 5L ||| (0x43L <<< 8) ||| (1L <<< 16)

/// Closure layout: [header:4][funcIdx:4][companion:4][name:4][callMeta:4][capture0:4][capture1:4]...
/// header = tag=3 | (slotCount << 16)
/// Modern call-metadata closures use header magic 0x43. Legacy/B4 closures keep
/// magic 0x42 and treat offset 16 as the first capture/env slot.
/// funcIdx = Smi-encoded FuncTable index
/// companion = heap-relative offset of companion object for properties (or 3=undefined)
/// name = function.name string value (or 3=undefined)
/// callMeta = negative Smi encoding function.length and whether the callee expects an env arg
/// captures = captured variable values
module ClosureLayout =
    let HeaderMagic = 0x43L
    /// Uniform header at offset 0 (tag=3 Closure, slotCount=4+numCaptures)
    let HeaderOffset = 0L
    let header slotCount =
        if slotCount > 0xFFFF then failwithf "closure has too many slots for its header: %d" slotCount
        3L ||| (HeaderMagic <<< 8) ||| (int64 slotCount <<< 16)
    /// FuncTable Smi index at offset 4
    let FuncIdxOffset = 4L
    /// Companion object pointer at offset 8 (heap-relative, or 3=undefined)
    let CompanionOffset = 8L
    /// Function name string offset at offset 12 (heap-relative, or 3=undefined)
    let NameOffset = 12L
    /// Call metadata at offset 16 (negative Smi)
    let CallMetaOffset = 16L
    /// Captures start at offset 20
    let CapturesOffset = 20L
    let captureOffset (i: int) = CapturesOffset + (int64 i * 4L)
    let size (numCaptures: int) =
        let raw = 20L + (int64 numCaptures * 4L)
        (raw + 7L) &&& ~~~7L  // align to 8

/// FuncTable callbacks (set by js/Compile before lowering)
let mutable funcTableBaseAddr: int64 = 0L
/// When set, closure calls address the function table through this link-time symbol
/// (`Intrinsic.SymbolAddress`) instead of the absolute `funcTableBaseAddr`: relocatable
/// (AOT) code, where the table's address is only known when the image is linked.
let mutable funcTableSymbol: string option = None
/// When set, closure allocation adds `*(int64*)(SymbolAddress sym)` (loader-patched `baseSlot <<< 3`)
/// to each local function-table Smi index before storing ClosureLayout.FuncIdxOffset.
let mutable dynamicFuncBaseSymbol: string option = None
let mutable funcTableRegister: (int64 -> int) = fun _ -> 0
let mutable funcTablePatch: (int -> int64 -> unit) = fun _ _ -> ()
/// The front-end's hook for a function definition whose identifier states metadata words
/// (Ident.FunctionMeta): called with the function's table slot and the words when a
/// closure of it is lowered. The words are opaque here.
let mutable funcTableSetMeta: (int -> int64[] -> unit) = fun _ _ -> ()

/// Heap base address (set by js/Compile before lowering)
/// Linearity closures use heap-relative offsets (32-bit) for GC safety.
let mutable heapBaseAddr: int64 = 0L

/// Runtime-context byte offsets of the pre-built TypeError singletons used for
/// RequireObjectCoercible on a nullish property read. Set once by js/Compile from
/// Js.Runtime.Context.ContextOffsets (the compiler project cannot reference the
/// runtime, so the values are injected). A property read on null/undefined loads
/// the matching singleton (via [R14 + offset]) and throws it, so the HL/CPS tier
/// throws the same catchable TypeError the baseline read words do.
let mutable typeErrorNullValueOffset: int64 = 0L
let mutable typeErrorUndefinedValueOffset: int64 = 0L

/// Optional named-write IC slot allocators (set by js/Compile for JS tiers).
let mutable allocNamedWriteICSlot: (string -> int64 * int64) option = None
let mutable allocNamedWriteICSlotByOffset: (int64 -> (int64 * int64) option) option = None

/// Track funcTable indices for Linearity continuation functions: those of the last lowering
/// in the process (the caller reads them with getLinearityFuncTableIndices), or, inside
/// `isolatedProgramTables`, of the last lowering on this thread.
let mutable private sharedLinearityFuncTableIndices = System.Collections.Generic.Dictionary<string, int>()

/// The tables of the program being lowered. funcUserParamCounts and funcJsNames live only
/// for one lowering on one thread; each thread has its own, so independent programs can be
/// lowered at once.
[<AbstractClass; Sealed>]
type private LoweringThread =
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private isolatedLinearityFuncTableIndices: System.Collections.Generic.Dictionary<string, int>
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private isolating: bool
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private funcUserParamCounts: System.Collections.Generic.Dictionary<Ident, int>
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private funcJsNames: System.Collections.Generic.Dictionary<Ident, string>
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private funcMetas: System.Collections.Generic.Dictionary<Ident, int64[]>
    static member Isolating with get () = LoweringThread.isolating and set v = LoweringThread.isolating <- v
    static member IsolatedLinearityFuncTableIndices
        with get () = LoweringThread.isolatedLinearityFuncTableIndices
        and set v = LoweringThread.isolatedLinearityFuncTableIndices <- v
    static member LinearityFuncTableIndices
        with get () =
            if LoweringThread.isolating then LoweringThread.isolatedLinearityFuncTableIndices
            else sharedLinearityFuncTableIndices
        and set value =
            if LoweringThread.isolating then LoweringThread.isolatedLinearityFuncTableIndices <- value
            else sharedLinearityFuncTableIndices <- value
    static member FuncUserParamCounts
        with get () =
            if isNull LoweringThread.funcUserParamCounts then
                LoweringThread.funcUserParamCounts <- System.Collections.Generic.Dictionary<Ident, int>()
            LoweringThread.funcUserParamCounts
        and set value = LoweringThread.funcUserParamCounts <- value
    static member FuncJsNames
        with get () =
            if isNull LoweringThread.funcJsNames then
                LoweringThread.funcJsNames <- System.Collections.Generic.Dictionary<Ident, string>()
            LoweringThread.funcJsNames
        and set value = LoweringThread.funcJsNames <- value
    static member FuncMetas
        with get () =
            if isNull LoweringThread.funcMetas then
                LoweringThread.funcMetas <- System.Collections.Generic.Dictionary<Ident, int64[]>()
            LoweringThread.funcMetas
        and set value = LoweringThread.funcMetas <- value

/// Run `body` - converting and lowering programs on this thread, start to end - with the
/// tables that otherwise belong to the process (CoreToCFG's capture counts, the Linearity
/// funcTable indices) private to this thread. Programs compiled this way on several threads
/// at once neither see nor replace each other's tables or the process's. getLinearityFuncTableIndices
/// called inside reads this thread's.
let isolatedProgramTables (body: unit -> 'T) : 'T =
    if LoweringThread.Isolating then body ()
    else
        LoweringThread.Isolating <- true
        LoweringThread.IsolatedLinearityFuncTableIndices <- System.Collections.Generic.Dictionary<string, int>()
        try CoreToCFG.CaptureParamCounts.Isolated body
        finally
            LoweringThread.IsolatedLinearityFuncTableIndices <- null
            LoweringThread.Isolating <- false

/// Function JS names to pre-seed before lowering. QuoteLang runtime builders use
/// this to keep object-definition code declarative while closure allocation still
/// writes the normal function metadata at creation time.
let mutable preseedFunctionNames: (string * string) list = []

/// Callback to allocate a permanent string on the heap (set by js/Compile before lowering)
let mutable allocPermanentString: (string -> int64) = fun _ -> 3L

/// Get all Linearity funcTable indices for patching after compilation
let getLinearityFuncTableIndices() =
    LoweringThread.LinearityFuncTableIndices |> Seq.map (|KeyValue|) |> Map.ofSeq


/// Reserve a funcTable slot for a Linearity function and return the Smi-encoded index
let private reserveFuncTableSlot (funcName: string) : int64 =
    match LoweringThread.LinearityFuncTableIndices.TryGetValue(funcName) with
    | true, idx -> (int64 idx <<< 3) ||| 1L  // already reserved, return Smi
    | false, _ ->
        let idx = funcTableRegister 0L  // reserve slot with dummy address
        LoweringThread.LinearityFuncTableIndices.[funcName] <- idx
        (int64 idx <<< 3) ||| 1L  // Smi-encode

// ============================================================================
// Lowering context
// ============================================================================

type LowerCtx = {
    /// Name of current function (for diagnostics)
    FuncName: string
    /// Map from Ident variable names to virtual registers
    Vars: System.Collections.Generic.Dictionary<Ident, Low.VReg>
    /// Next available virtual register
    mutable NextVReg: int
    /// Pending continuations (for inlining)
    PendingConts: System.Collections.Generic.Dictionary<Ident, Ident list * LExpr>
    /// Loop continuations (use Label/Goto instead of inlining)
    /// Maps cont name -> (label name, param vregs)
    LoopConts: System.Collections.Generic.Dictionary<Ident, string * Low.VReg list>
    /// Reverse lookup: Ident.toLabel string -> (label name, param vregs) for catch pushes
    LoopContsByLabel: System.Collections.Generic.Dictionary<string, string * Low.VReg list>
    /// Lifted continuations (Escaping) that become functions
    /// These will be added to the program's function list
    LiftedConts: ResizeArray<Low.FunDef>
    /// Closure-converted continuations: these have a closure value bound
    /// and should be called via LInternalClosureCall, not inlined
    /// Maps continuation name -> number of parameters (excluding env)
    ClosureConts: System.Collections.Generic.Dictionary<Ident, int>
    /// When true, explicit JS call nodes use JsCall/JsCallIndirect convention.
    JsCallConvention: bool
    /// Direct-call target this-param metadata. In JsCall convention, helpers
    /// without an explicit this parameter still need a dummy this slot so their
    /// first real argument is not consumed as `this`.
    FuncThisParams: System.Collections.Generic.Dictionary<Ident, bool>
    /// What calls of each function of the program return, as its definition states (the kind
    /// its name carries).
    FuncResultKinds: System.Collections.Generic.Dictionary<Ident, ValueKind>
    /// What the function being lowered returns (its name's kind), when stated.
    ResultKind: ValueKind voption
    /// Direct-call target env-param metadata. Runtime closure values encode this
    /// bit so generic fn_apply can decide whether the closure itself is an env arg.
    FuncEnvParams: System.Collections.Generic.Dictionary<Ident, bool>
    /// Functions that can use the cheaper internal direct-call ABI even when the
    /// enclosing module uses JS-call convention at public/closure boundaries.
    DirectCallFuncs: System.Collections.Generic.HashSet<Ident>
    /// True when whole-program closed-world assumptions apply (allows devirtualizing
    /// known internal closure calls to direct `Low.Call`).
    WholeProgram: bool
    /// Linear-scope mapping of closure Ident -> target funcName Ident from
    /// LLetMakeClosure / LLetVal aliases. Scoped across branches/continuations/handlers.
    mutable KnownClosures: System.Collections.Generic.Dictionary<Ident, Ident>
    /// When true, current function has env param (closure-converted).
    /// js_arg_count/js_args_base must adjust to exclude the env slot.
    mutable HasEnvParam: bool
    /// Number of lambda-lifted capture params appended after regular params.
    /// js_arg_count/js_args_base must adjust to exclude these.
    mutable CaptureParamCount: int
    /// VRegs allocated as fallback for undefined variables (need initialization)
    UninitVRegs: ResizeArray<Low.VReg>
    /// Continuation names that are catch handlers (force to MultiLabel)
    CatchHandlerConts: System.Collections.Generic.HashSet<string>
    /// When true, lower one-shot continuations as labels/gotos (no inlining).
    ForceOneShotLabels: bool
    /// Decisions for original continuation nodes, shared by relocated and
    /// lifted continuation bodies.
    OneShotCanInline: System.Collections.Generic.Dictionary<LExpr, bool>
    /// Wave 3: LocalNonEscaping read-only boxes whose initial atom is forwarded directly
    /// (zero heap allocation, GC-moving-safe).
    ReadOnlyBoxes: System.Collections.Generic.HashSet<Ident>
    ReadOnlyBoxValues: System.Collections.Generic.Dictionary<Ident, Low.Atom>
    /// Wave 3: LocalNonEscaping mutable non-root boxes lowered to `Low.LetStackAlloc(8)`.
    StackBoxes: System.Collections.Generic.HashSet<Ident>
    /// Wave 31H: LocalNonEscaping gc=0 RecordSlots small aggregates lowered to `Low.LetStackAlloc(n*8)`.
    StackAggregates: System.Collections.Generic.Dictionary<Ident, int>
    /// Cold guard-failure transfer stubs sunk out of hot loops to the tail of the function.
    ColdGuardBlocks: ResizeArray<string * Low.VReg list * Low.Expr>
}

type private LinearPrimCseKey = {
    Prim: Low.Primop
    Args: Low.Atom list
}

type private LinearPrimCse = System.Collections.Generic.Dictionary<LinearPrimCseKey, Low.VReg>

type private LowerWorkItem =
    | LowerExpr of LowerCtx * LinearPrimCse * System.Collections.Generic.Dictionary<Ident, Ident> * LExpr * (Low.Expr -> unit)
    | DeliverResult of (Low.Expr -> unit) * Low.Expr

let private linearPrimCseEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_LINEAR_CPS_CSE") with
    | "1" | "true" | "TRUE" -> true
    | _ -> false

let private newLinearPrimCse () : LinearPrimCse =
    System.Collections.Generic.Dictionary<LinearPrimCseKey, Low.VReg>()

let private copyLinearPrimCse (cse: LinearPrimCse) : LinearPrimCse =
    System.Collections.Generic.Dictionary<LinearPrimCseKey, Low.VReg>(cse)

let private clearLinearPrimCse (cse: LinearPrimCse) =
    if cse.Count <> 0 then cse.Clear()

let private copyKnownClosures (known: System.Collections.Generic.Dictionary<Ident, Ident>) =
    System.Collections.Generic.Dictionary<Ident, Ident>(known)

let private pureLinearCseBuiltin (name: string) =
    BuiltinMetadata.isLinearCseBuiltinName name

let private pureLinearCsePrim =
    function
    | Low.LowOp _
    | Low.LowIntrinsic _
    | Low.LowJsOp _ -> false
    | prim ->
        match Low.primopBuiltinName prim with
        | Some name -> pureLinearCseBuiltin name
        | None -> false


[<Struct>]
type private ContSite = { Position: int; Owner: int }

type private OneShotCandidate = {
    Node: LExpr
    Name: Ident
    Owner: int
    mutable ContStart: int
    mutable ContEnd: int
    mutable BodyStart: int
    mutable BodyEnd: int
}

type private ContIndexWork =
    | VisitContNode of LExpr * int
    | StartContPart of OneShotCandidate * LExpr * int * bool
    | EndContPart of OneShotCandidate * bool

/// Pre-index each application once. A continuation body starts a new owner;
/// its enclosing continuation's ordinary body retains the old owner. DFS
/// intervals then answer both the total-use and current-continuation-use tests
/// without rescanning the subtree for every enclosing continuation.
let private indexOneShotContinuationUses (root: LExpr) =
    let decisions = System.Collections.Generic.Dictionary<LExpr, bool>(HashIdentity.Reference)
    let sites = System.Collections.Generic.Dictionary<Ident, ResizeArray<ContSite>>()
    let candidates = ResizeArray<OneShotCandidate>()
    let work = System.Collections.Generic.Stack<ContIndexWork>()
    let mutable position = 0
    let mutable nextOwner = 0
    work.Push(VisitContNode(root, 0))
    while work.Count <> 0 do
        match work.Pop() with
        | StartContPart(candidate, body, owner, isContBody) ->
            if isContBody then candidate.ContStart <- position
            else candidate.BodyStart <- position
            work.Push(EndContPart(candidate, isContBody))
            work.Push(VisitContNode(body, owner))
        | EndContPart(candidate, isContBody) ->
            if isContBody then candidate.ContEnd <- position
            else candidate.BodyEnd <- position
        | VisitContNode(expr, owner) ->
            let here = position
            position <- position + 1
            match expr with
            | LAppCont(name, _) ->
                match sites.TryGetValue name with
                | true, occurrences -> occurrences.Add({ Position = here; Owner = owner })
                | false, _ ->
                    let occurrences = ResizeArray<ContSite>()
                    occurrences.Add({ Position = here; Owner = owner })
                    sites.[name] <- occurrences
            | LLetCont(name, _, kind, contBody, body) ->
                nextOwner <- nextOwner + 1
                let contOwner = nextOwner
                match kind with
                | OneShot ->
                    let candidate = {
                        Node = expr; Name = name; Owner = owner
                        ContStart = 0; ContEnd = 0; BodyStart = 0; BodyEnd = 0 }
                    candidates.Add candidate
                    work.Push(StartContPart(candidate, body, owner, false))
                    work.Push(StartContPart(candidate, contBody, contOwner, true))
                | Escaping _ ->
                    work.Push(VisitContNode(body, owner))
                    work.Push(VisitContNode(contBody, contOwner))
            | LLetVal(_, _, body) | LLetPrim(_, _, _, body)
            | LLetLoad(_, _, _, _, body) | LStore(_, _, _, body)
            | LLetAllocBox(_, _, body) | LLetLoadBox(_, _, body) | LStoreBox(_, _, body)
            | LLetMakeClosure(_, _, _, body) | LLetEnvGet(_, _, _, body)
            | LLetJsPropGet(_, _, _, body) | LJsPropSet(_, _, _, body)
            | LLetJsPropGetDyn(_, _, _, body) | LJsPropSetDyn(_, _, _, body)
            | LLetJsNewArray(_, _, body)
            | LLetFuncAddr(_, _, body) | LLetICGet(_, _, _, _, body)
            | LPushCatch(_, body) | LPopCatch body
            | LGuard(_, _, _, body)
            | LCall(_, _, _, body) | LCallIndirect(_, _, _, body)
            | LJsCall(_, _, _, body) | LJsCallIndirect(_, _, _, body)
            | LJsClosureCall(_, _, _, body)
            | LInternalClosureCall(_, _, _, body) ->
                work.Push(VisitContNode(body, owner))
            | LIfTaggedBool(_, thn, els)
            | LIfRawBool(_, thn, els) ->
                work.Push(VisitContNode(els, owner))
                work.Push(VisitContNode(thn, owner))
            | LTry(body, catches, catchAll) ->
                match catchAll with Some h -> work.Push(VisitContNode(h, owner)) | None -> ()
                for (_, _, h) in catches do work.Push(VisitContNode(h, owner))
                work.Push(VisitContNode(body, owner))
            | LThrow _ | LTransfer _ | LHalt _ -> ()

    let lowerBound (occurrences: ResizeArray<ContSite>) bound =
        let mutable lo = 0
        let mutable hi = occurrences.Count
        while lo < hi do
            let mid = lo + (hi - lo) / 2
            let at = occurrences.[mid].Position
            if at < bound then lo <- mid + 1 else hi <- mid
        lo
    for candidate in candidates do
        let valid =
            match sites.TryGetValue candidate.Name with
            | false, _ -> false
            | true, occurrences ->
                let start = lowerBound occurrences candidate.BodyStart
                let finish = lowerBound occurrences candidate.BodyEnd
                let contStart = lowerBound occurrences candidate.ContStart
                let contEnd = lowerBound occurrences candidate.ContEnd
                if finish <> start + 1 || contStart <> contEnd then false
                else
                    let owner = occurrences.[start].Owner
                    owner = candidate.Owner
        decisions.[candidate.Node] <- valid
    decisions

/// Pre-scan LExpr to find handler continuation names from structured catch pushes.
let scanCatchHandlers (e: LExpr) : System.Collections.Generic.HashSet<string> =
    let handlers = System.Collections.Generic.HashSet<string>()
    iterLExpr (function
        | LPushCatch(handler, _) -> handlers.Add(Ident.toLabel handler) |> ignore
        | _ -> ()) e
    handlers

/// Pre-register handler continuation labels in LoopConts.
/// Called before lower() to ensure structured catch pushes can find handler labels.
/// Handler LetConts appear after catch pushes in the CPS tree (stmts wrap children),
/// so we must pre-allocate their VRegs and labels before lowering starts.
let private preRegisterHandlerConts (ctx: LowerCtx) (e: LExpr) =
    let register = function
        | LLetCont(name, pars, _, _, _) ->
            if ctx.CatchHandlerConts.Contains(Ident.toLabel name) && not (ctx.LoopConts.ContainsKey(name)) then
                let labelName = (+) "join_" (Ident.toLabel name)
                // A handler's parameter receives the thrown value.
                let paramVregs = pars |> List.map (fun p ->
                    let id = ctx.NextVReg
                    ctx.NextVReg <- ctx.NextVReg + 1
                    let v =
                        match Ident.kind p with
                        | ValueSome kind -> Low.VReg.stated id kind
                        | ValueNone -> Low.VReg.stated id ValueKind.Value
                    ctx.Vars.[p] <- v
                    ctx.KnownClosures.Remove(p) |> ignore
                    v)
                ctx.LoopConts.[name] <- (labelName, paramVregs)
                ctx.LoopContsByLabel.[Ident.toLabel name] <- (labelName, paramVregs)
        | _ -> ()
    if ctx.CatchHandlerConts.Count <> 0 then iterLExpr register e

/// The next register number (also used for unique label names).
let freshNumber (ctx: LowerCtx) : int =
    let v = ctx.NextVReg
    ctx.NextVReg <- ctx.NextVReg + 1
    v

/// A register the program states no kind for: an error. Every front-end and pass states the kind
/// of what it creates (on the binder, or by the form of the node), and a guess would make an
/// integer a root or leave a reference unrooted.
let unstated (ctx: LowerCtx) (what: string) (_id: int) : Low.VReg =
    failwithf "LowerToLowIR: %s in %s has no stated kind" what ctx.FuncName

/// A fresh register; `make` gives it its kind (Low.VReg.stated / pending, Low.primResult).
let fresh (ctx: LowerCtx) (make: int -> Low.VReg) : Low.VReg =
    make (freshNumber ctx)

/// The kind of a copy of `atom`: its source's (a literal: a stated integer).

/// `entryAddrReg := table base + idxReg` (idxReg = funcIdx * 8), then `body`. The table base
/// is `funcTableBaseAddr` as an immediate, or the address of `funcTableSymbol` when set.
let funcTableEntryAddr (ctx: LowerCtx) (entryAddrReg: Low.VReg) (idxReg: Low.VReg) (body: Low.Expr) : Low.Expr =
    match funcTableSymbol with
    | None ->
        Low.LetPrim(entryAddrReg, Low.LowOp(IAdd W64), [Low.Lit funcTableBaseAddr; Low.Vreg idxReg], body)
    | Some sym ->
        let baseReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.RawAddr)
        Low.LetPrim(baseReg, Low.LowIntrinsic(SymbolAddress sym), [],
            Low.LetPrim(entryAddrReg, Low.LowOp(IAdd W64), [Low.Vreg baseReg; Low.Vreg idxReg], body))

let copyOf (atom: Low.Atom) : int -> Low.VReg =
    match atom with
    | Low.Vreg source -> fun id -> Low.VReg.like id source
    | Low.Lit _ -> fun id -> Low.VReg.stated id ValueKind.Int

let getVar (ctx: LowerCtx) (name: Ident) : Low.VReg =
    match ctx.Vars.TryGetValue(name) with
    | true, v -> v
    | false, _ ->
        let nearVars =
            ctx.Vars.Keys
            |> Seq.map Ident.toLabel
            |> Seq.filter (fun v -> v.StartsWith(Ident.name name))
            |> Seq.sort
            |> Seq.truncate 10
            |> Seq.toList
        if nearVars.IsEmpty then
            failwithf
                "Variable '%s' used but not defined in func '%s' (ident=(%s,%d))"
                (Ident.toLabel name)
                ctx.FuncName
                (Ident.name name)
                (Ident.ns name)
        else
            failwithf
                "Variable '%s' used but not defined in func '%s' (ident=(%s,%d)); similar vars in scope: %A"
                (Ident.toLabel name)
                ctx.FuncName
                (Ident.name name)
                (Ident.ns name)
                nearVars

/// A fresh register for `name`: of the kind the front-end stated for the identifier
/// (the kind the binder carries), else of the kind `make` gives it.
let bindVar (ctx: LowerCtx) (name: Ident) (make: int -> Low.VReg) : Low.VReg =
    let id = freshNumber ctx
    let v =
        match Ident.kind name with
        | ValueSome kind -> Low.VReg.stated id kind
        | ValueNone -> make id
    ctx.Vars.[name] <- v
    ctx.KnownClosures.Remove(name) |> ignore
    v

// ============================================================================
// Value conversion
// ============================================================================

let lowerValue (ctx: LowerCtx) (v: LValue) : Low.Atom =
    match v with
    | LConst n -> Low.Lit n
    | LVar x -> Low.Vreg (getVar ctx x)

let lowerValues (ctx: LowerCtx) (vs: LValue list) : Low.Atom list =
    vs |> List.map (lowerValue ctx)

/// RequireObjectCoercible for a property read (`obj.p`, `obj[k]`, `obj.#p`).
/// Per spec a read on a null/undefined receiver throws a TypeError; the baseline
/// read words already do, but the HL/CPS lowering fed every read to a plain get
/// that returns `undefined`, so the tiers disagreed. This wraps the ordinary get with the
/// coercible check: when `objAtom` is null (tag 2) or undefined (tag 3) it loads
/// the pre-built context TypeError singleton (null vs undefined chosen by tag)
/// and throws it via ThrowWithUnwind — the same singleton the baseline throws —
/// so the surrounding handler observes a catchable TypeError. Otherwise it runs
/// `getThenBody`, the caller's real get bound to the result vreg and threaded to
/// the continuation. No new runtime builtin is introduced (only obj_get_by_val /
/// the IC, both already present in every compile path and snapshot). Optional
/// (`?.`) chains are desugared to an explicit
/// nullish guard before the read reaches here, so they never throw.
///
/// The scratch vregs are allocated eagerly (call time, matching the other
/// linear lowerings) and captured by the returned wrapper, which the frame
/// machinery invokes with the fully-lowered continuation.
let private coercibleReadWrapper (ctx: LowerCtx) (objAtom: Low.Atom) : (Low.Expr -> Low.Expr) =
    let maskedReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.Int)
    let isNullishReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.Int)
    let lowBit = fresh ctx (fun id -> Low.VReg.stated id ValueKind.Int)
    let errNullReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.Value)
    let errUndefReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.Value)
    // The runtime context lives just below the heap base: field f is at
    // [R14 + (f - ContextSize)] (R14 = heapBase), exactly as Context.loadField and
    // the baseline TypeError trampoline address it. LetHeapLoad(_, _, Lit 0L, d)
    // emits [R14 + d], so d is the field offset minus ContextSize.
    let ctxDisp (fieldOffset: int64) = fieldOffset - int64 RuntimeContextLayout.ContextSize
    fun getThenBody ->
        // Bits 1..2 identify the nullish pair. Inspect bit 0 only on the
        // throwing edge, so no separate tag has to survive the branch.
        let throwBranch =
            Low.LetPrim(lowBit, Low.LowOp(IAnd W64), [objAtom; Low.Lit 1L],
                Low.CaseRawBool(Low.Vreg lowBit,
                    Low.LetHeapLoad(errUndefReg, W64, Low.Lit 0L, ctxDisp typeErrorUndefinedValueOffset,
                        Low.ThrowWithUnwind(Low.Lit 0L, Low.Vreg errUndefReg)),
                    Low.LetHeapLoad(errNullReg, W64, Low.Lit 0L, ctxDisp typeErrorNullValueOffset,
                        Low.ThrowWithUnwind(Low.Lit 0L, Low.Vreg errNullReg))))
        Low.LetPrim(maskedReg, Low.LowOp(IAnd W64), [objAtom; Low.Lit 6L],
            Low.LetPrim(isNullishReg, Low.LowOp(ICmp(W64, Eq)), [Low.Vreg maskedReg; Low.Lit Tag.Null],
                Low.CaseRawBool(Low.Vreg isNullishReg, throwBranch, getThenBody)))

let private bindContArgsAsLets (pars: Ident list) (args: LValue list) (body: LExpr) : LExpr =
    if pars.Length <> args.Length then
        failwithf "Continuation argument count mismatch: params=%d args=%d" pars.Length args.Length
    (List.zip pars args, body)
    ||> List.foldBack (fun (p, arg) acc -> LLetVal(p, arg, acc))

// ============================================================================
// Primitive conversion
// ============================================================================

let lowerPrim (p: LPrim) : Low.Primop =
    let p = Linearity.requireLPrimSemanticDomain "lowerPrim" p
    match p with
    | LOp op -> Low.LowOp op
    | LJsOp op -> Low.LowJsOp op
    | LBuiltin name ->
        failwithf "LowerToLowIR requires explicit LSemanticBuiltin nodes; found legacy builtin '%s'" name
    | LSemanticBuiltin builtin -> Low.LowSemanticBuiltin builtin
    | LIntrinsic intr -> Low.LowIntrinsic intr

let private (|LinearBuiltinName|_|) prim =
    Linearity.lprimBuiltinName prim

let private tryBindLinearPrimCse (ctx: LowerCtx) (cse: LinearPrimCse) (var: Ident) (prim: Low.Primop) (args: Low.Atom list) =
    // The only caller has checked linearPrimCseEnabled for this lowering.
    if not (pureLinearCsePrim prim) then
        None
    else
        let key = { Prim = prim; Args = args }
        match cse.TryGetValue key with
        | true, existing ->
            ctx.Vars.[var] <- existing
            Some existing
        | false, _ ->
            let vreg = bindVar ctx var (fun id -> Low.primResult id prim)
            cse.[key] <- vreg
            None

// ============================================================================
// Main lowering
// ============================================================================

/// Wrap body with LetAtom initializations for undefined variables.
/// Uses tagged undefined value (0b011 = 3) so unresolved vars are safely undefined.
let prependUninitInits (ctx: LowerCtx) (body: Low.Expr) : Low.Expr =
    ctx.UninitVRegs |> Seq.fold (fun acc vreg ->
        Low.LetAtom(vreg, Low.Lit 3L, acc)) body

let private containsEnvGetL (expr: LExpr) : bool =
    existsLExpr true (function LLetEnvGet _ -> true | _ -> false) expr

let private inlineSingleUseOneShotContsEnabled () =
    System.Environment.GetEnvironmentVariable("JS_LOWIR_INLINE_ONESHOT") <> "0"

let private collectAddressTakenFunctions (prog: LProgram) =
    let taken = System.Collections.Generic.HashSet<Ident>()
    let walk = iterLExpr (function
        | LLetMakeClosure(_, funcName, _, _)
        | LLetFuncAddr(_, funcName, _) -> taken.Add(funcName) |> ignore
        | _ -> ())
    prog.Functions |> List.iter (fun f -> walk f.Body)
    walk prog.Main
    taken

let private collectDirectCallArgCounts (prog: LProgram) =
    let counts = System.Collections.Generic.Dictionary<Ident, ResizeArray<int>>()
    let add func argCount =
        match counts.TryGetValue(func) with
        | true, values -> values.Add(argCount)
        | false, _ ->
            let values = ResizeArray<int>()
            values.Add(argCount)
            counts.[func] <- values
    let walk = iterLExpr (function
        | LCall(_, funcName, args, _) -> add funcName args.Length
        | _ -> ())
    prog.Functions |> List.iter (fun f -> walk f.Body)
    walk prog.Main
    counts

let private containsArgsAreaBuiltin (expr: LExpr) =
    existsLExpr true (function
        | LLetPrim(_, LinearBuiltinName "js_arg_count", [], _)
        | LLetPrim(_, LinearBuiltinName "js_args_base", [], _) -> true
        | _ -> false) expr

let private computeDirectCallAbiCandidates (prog: LProgram) =
    let result = System.Collections.Generic.HashSet<Ident>()
    let addressTaken = collectAddressTakenFunctions prog
    let directCalls = collectDirectCallArgCounts prog
    for f in prog.Functions do
        if not f.Conv.HasThis && not f.Conv.HasEnv && not (addressTaken.Contains f.Name) && not (containsArgsAreaBuiltin f.Body) then
            match directCalls.TryGetValue(f.Name) with
            | true, counts when counts |> Seq.forall (fun count -> count = f.Params.Length) ->
                result.Add(f.Name) |> ignore
            | _ -> ()
    result

let private stackBoxesEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_LOWIR_STACK_BOXES") with
    | "0" | "false" | "FALSE" -> false
    | _ -> true

let private analyzeNonEscapingBoxes (pars: Ident list) (expr: LExpr) : System.Collections.Generic.HashSet<Ident> * System.Collections.Generic.HashSet<Ident> =
    let roBoxes = System.Collections.Generic.HashSet<Ident>()
    let stackBoxes = System.Collections.Generic.HashSet<Ident>()
    let hasBox = existsLExpr true (function LLetAllocBox _ -> true | _ -> false) expr
    let touchesAllocPtr =
        hasBox && existsLExpr true (function
            | LLetPrim(_, LBuiltin "AllocPtr", _, _) -> true
            | LLetPrim(_, LSemanticBuiltin sb, _, _) when sb.Name = "AllocPtr" -> true
            | _ -> false) expr
    if not hasBox || touchesAllocPtr then roBoxes, stackBoxes
    else
        let analysis = Linearity.analyzeExpr pars expr
        let isRawKind = function
            | ValueSome (ValueKind.Int | ValueKind.Float | ValueKind.RawAddr) -> true
            | _ -> false
        let isRawValue = function
            | LVar x -> isRawKind (Ident.kind x)
            | LConst _ -> false
        let isNonRootValue = function
            | LConst c -> c = 0L || (c &&& 7L) <> 0L
            | LVar x -> isRawKind (Ident.kind x)
        let aliased = System.Collections.Generic.HashSet<Ident>()
        let hasRootStore = System.Collections.Generic.HashSet<Ident>()
        let hasRawStore = System.Collections.Generic.HashSet<Ident>()
        let hasNonRawLoad = System.Collections.Generic.HashSet<Ident>()
        let initByBox = System.Collections.Generic.Dictionary<Ident, LValue>()
        iterLExpr (fun node ->
            match node with
            | LLetAllocBox(v, init, _) ->
                initByBox.[v] <- init
                if not (isNonRootValue init) then hasRootStore.Add v |> ignore
                if isRawValue init then hasRawStore.Add v |> ignore
            | LLetVal(_, LVar src, _) ->
                aliased.Add src |> ignore
            | LStoreBox(LVar bx, v, _) ->
                if not (isNonRootValue v) then hasRootStore.Add bx |> ignore
                if isRawValue v then hasRawStore.Add bx |> ignore
            | LLetLoadBox(var, LVar bx, _) ->
                if not (isRawKind (Ident.kind var)) then hasNonRawLoad.Add bx |> ignore
            | _ -> ()) expr
        let allowStackBoxes = stackBoxesEnabled ()
        for kv in initByBox do
            let bx = kv.Key
            let initVal = kv.Value
            if not (aliased.Contains bx) && not (analysis.DuplicateBinders.Contains bx) then
                match analysis.Bindings.TryGetValue bx with
                | true, info when info.Escape = EscapeState.LocalNonEscaping ->
                    let initSafe =
                        match initVal with
                        | LConst _ -> true
                        | LVar iv -> not (analysis.DuplicateBinders.Contains iv)
                    if info.IsReadOnly && initSafe then
                        roBoxes.Add bx |> ignore
                    elif allowStackBoxes
                         && not (hasRootStore.Contains bx)
                         && not (hasRawStore.Contains bx && hasNonRawLoad.Contains bx) then
                        stackBoxes.Add bx |> ignore
                | _ -> ()
        roBoxes, stackBoxes

let private stackAggregatesEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_LINEAR_STACK_AGG") with
    | "0" | "false" | "FALSE" -> false
    | _ -> true

let private isStackAggSignedGet = function
    | "fsharp_compact_field_get_smi"
    | "fsharp_private_field_get_smi"
    | "fsharp_private_immutable_field_get_smi"
    | "fsharp_private_field_get_smi_unchecked" -> true
    | _ -> false

let private isStackAggUnsignedGet = function
    | "fsharp_compact_field_get"
    | "fsharp_private_immutable_field_get"
    | "fsharp_private_immutable_field_get_raw"
    | "fsharp_private_immutable_field_get_unchecked" -> true
    | _ -> false

let private isStackAggUnionTag = function
    | "fsharp_union_tag"
    | "fsharp_private_union_tag" -> true
    | _ -> false

let private isStackAggSet = function
    | "fsharp_compact_field_set_smi"
    | "fsharp_private_field_set_smi"
    | "fsharp_private_field_set_smi_unchecked"
    | "fsharp_private_field_set_unchecked" -> true
    | _ -> false

let private isStackAggCtor (name: string) (slotCount: int) : bool =
    slotCount >= 1
    && slotCount <= 8
    && Low.isHeapRecordConstructorName name
    && (let recInfo = Low.heapRecord name
        recInfo.Kind = BuiltinMetadata.RecordSlots && recInfo.RootMask = Some 0L)

let private analyzeNonEscapingStackAggregates (pars: Ident list) (expr: LExpr) : System.Collections.Generic.Dictionary<Ident, int> =
    let result = System.Collections.Generic.Dictionary<Ident, int>()
    if not (stackAggregatesEnabled ()) then result
    else
        let hasCandidateCtor =
            existsLExpr true (function
                | LLetPrim(_, LinearBuiltinName name, args, _) -> isStackAggCtor name args.Length
                | _ -> false) expr
        if not hasCandidateCtor then result
        else
            let analysis = Linearity.analyzeExpr pars expr
            let candidates = System.Collections.Generic.Dictionary<Ident, int>()
            // Pass 1: find candidate gc=0 RecordSlots constructors outside any LLetCont body.
            let scanWork = System.Collections.Generic.Stack<struct (LExpr * bool)>()
            scanWork.Push(struct (expr, false))
            while scanWork.Count > 0 do
                let struct (node, inCont) = scanWork.Pop()
                match node with
                | LLetPrim(v, LinearBuiltinName name, args, body) ->
                    if not inCont
                       && isStackAggCtor name args.Length
                       && not (analysis.DuplicateBinders.Contains v) then
                        match analysis.Bindings.TryGetValue v with
                        | true, info when info.Escape = EscapeState.LocalNonEscaping ->
                            candidates.[v] <- args.Length
                        | _ -> ()
                    scanWork.Push(struct (body, inCont))
                | LLetCont(_, _, _, contBody, body) ->
                    scanWork.Push(struct (body, inCont))
                    scanWork.Push(struct (contBody, true))
                | LLetVal(_, _, b) | LLetPrim(_, _, _, b) | LLetLoad(_, _, _, _, b)
                | LStore(_, _, _, b) | LLetAllocBox(_, _, b) | LLetLoadBox(_, _, b)
                | LStoreBox(_, _, b) | LLetMakeClosure(_, _, _, b) | LLetEnvGet(_, _, _, b)
                | LLetJsPropGet(_, _, _, b) | LJsPropSet(_, _, _, b)
                | LLetJsPropGetDyn(_, _, _, b) | LJsPropSetDyn(_, _, _, b)
                | LLetJsNewArray(_, _, b) | LLetFuncAddr(_, _, b) | LLetICGet(_, _, _, _, b)
                | LCall(_, _, _, b) | LCallIndirect(_, _, _, b) | LJsCall(_, _, _, b)
                | LJsCallIndirect(_, _, _, b) | LJsClosureCall(_, _, _, b)
                | LInternalClosureCall(_, _, _, b) | LPushCatch(_, b) | LPopCatch b
                | LGuard(_, _, _, b) ->
                    scanWork.Push(struct (b, inCont))
                | LIfTaggedBool(_, t, f) | LIfRawBool(_, t, f) ->
                    scanWork.Push(struct (f, inCont))
                    scanWork.Push(struct (t, inCont))
                | LTry(b, catches, catchAll) ->
                    catchAll |> Option.iter (fun ca -> scanWork.Push(struct (ca, inCont)))
                    for _, _, h in catches do scanWork.Push(struct (h, inCont))
                    scanWork.Push(struct (b, inCont))
                | LAppCont _ | LThrow _ | LTransfer _ | LHalt _ -> ()
            if candidates.Count = 0 then result
            else
                // Pass 2: reject any candidate used outside supported fixed-slot builtins.
                let rejected = System.Collections.Generic.HashSet<Ident>()
                let rejectVal = function
                    | LVar v when candidates.ContainsKey v -> rejected.Add v |> ignore
                    | _ -> ()
                let rejectVals vals = for a in vals do rejectVal a
                let checkSlot agg slot =
                    match candidates.TryGetValue agg with
                    | true, nSlots ->
                        if slot < 0L || slot >= int64 nSlots then
                            rejected.Add agg |> ignore
                    | false, _ -> ()
                let useWork = System.Collections.Generic.Stack<LExpr>()
                useWork.Push expr
                while useWork.Count > 0 do
                    match useWork.Pop() with
                    | LLetPrim(_, LinearBuiltinName bname, args, body)
                        when (isStackAggSignedGet bname || isStackAggUnsignedGet bname) ->
                        match args with
                        | [LVar agg; LConst slot] -> checkSlot agg slot
                        | _ -> rejectVals args
                        useWork.Push body
                    | LLetPrim(_, LinearBuiltinName bname, args, body) when isStackAggUnionTag bname ->
                        match args with
                        | [LVar agg] -> checkSlot agg 0L
                        | _ -> rejectVals args
                        useWork.Push body
                    | LLetPrim(_, LinearBuiltinName bname, args, body) when isStackAggSet bname ->
                        match args with
                        | [LVar agg; LConst slot; newVal] ->
                            checkSlot agg slot
                            rejectVal newVal
                        | _ -> rejectVals args
                        useWork.Push body
                    | LLetVal(_, v, b) -> rejectVal v; useWork.Push b
                    | LLetPrim(_, _, args, b) -> rejectVals args; useWork.Push b
                    | LLetLoad(_, _, _, ptr, b) -> rejectVal ptr; useWork.Push b
                    | LStore(_, ptr, v, b) -> rejectVal ptr; rejectVal v; useWork.Push b
                    | LLetAllocBox(_, init, b) -> rejectVal init; useWork.Push b
                    | LLetLoadBox(_, bx, b) -> rejectVal bx; useWork.Push b
                    | LStoreBox(bx, v, b) -> rejectVal bx; rejectVal v; useWork.Push b
                    | LLetMakeClosure(_, _, caps, b) -> rejectVals caps; useWork.Push b
                    | LLetEnvGet(_, env, _, b) ->
                        if candidates.ContainsKey env then rejected.Add env |> ignore
                        useWork.Push b
                    | LLetJsPropGet(_, obj, _, b) -> rejectVal obj; useWork.Push b
                    | LJsPropSet(obj, _, v, b) -> rejectVal obj; rejectVal v; useWork.Push b
                    | LLetJsPropGetDyn(_, obj, k, b) -> rejectVal obj; rejectVal k; useWork.Push b
                    | LJsPropSetDyn(obj, k, v, b) -> rejectVal obj; rejectVal k; rejectVal v; useWork.Push b
                    | LLetJsNewArray(_, elems, b) -> rejectVals elems; useWork.Push b
                    | LLetFuncAddr(_, _, b) -> useWork.Push b
                    | LLetICGet(_, obj, _, _, b) -> rejectVal obj; useWork.Push b
                    | LLetCont(_, _, _, cb, b) -> useWork.Push b; useWork.Push cb
                    | LAppCont(_, args) -> rejectVals args
                    | LIfTaggedBool(c, t, f) | LIfRawBool(c, t, f) -> rejectVal c; useWork.Push f; useWork.Push t
                    | LCall(_, _, args, b) | LJsCall(_, _, args, b) -> rejectVals args; useWork.Push b
                    | LCallIndirect(_, addr, args, b) | LJsCallIndirect(_, addr, args, b) ->
                        rejectVal addr; rejectVals args; useWork.Push b
                    | LJsClosureCall(_, cl, args, b) | LInternalClosureCall(_, cl, args, b) ->
                        rejectVal cl; rejectVals args; useWork.Push b
                    | LPushCatch(_, b) | LPopCatch b -> useWork.Push b
                    | LTry(b, catches, catchAll) ->
                        catchAll |> Option.iter useWork.Push
                        for _, _, h in catches do useWork.Push h
                        useWork.Push b
                    | LThrow(_, payload) -> rejectVals payload
                    | LGuard(c, _, liveArgs, b) -> rejectVal c; rejectVals liveArgs; useWork.Push b
                    | LTransfer(_, liveArgs) -> rejectVals liveArgs
                    | LHalt v -> rejectVal v
                for kv in candidates do
                    if not (rejected.Contains kv.Key) then
                        result.[kv.Key] <- kv.Value
                result

let rec lower (ctx: LowerCtx) (e: LExpr) : Low.Expr =
    let linearCse = linearPrimCseEnabled()
    let inlineOneShot = inlineSingleUseOneShotContsEnabled()
    // Copies can inherit Pending, but only a label parameter introduces it.
    // Once one is in scope, keep using the existing resolver. Until then even
    // a deeply nested join tree has nothing for that pass to rewrite.
    let mutable mayHavePending = ctx.Vars.Values |> Seq.exists Low.VReg.isPending
    let applyFrames (result: Low.Expr) (frames: ResizeArray<Low.Expr -> Low.Expr>) =
        let mutable r = result
        for i = frames.Count - 1 downto 0 do
            r <- frames.[i] r
        r

    let work = System.Collections.Generic.Stack<LowerWorkItem>()
    let mutable result : Low.Expr option = None
    let pushWithClosures ctx knownClosures expr cont =
        work.Push(LowerExpr(ctx, newLinearPrimCse(), knownClosures, expr, cont))
    let push ctx expr cont =
        pushWithClosures ctx (System.Collections.Generic.Dictionary<Ident, Ident>()) expr cont
    let pushWithCse ctx cse knownClosures expr cont =
        work.Push(LowerExpr(ctx, copyLinearPrimCse cse, knownClosures, expr, cont))
    let deliver cont expr = work.Push(DeliverResult(cont, expr))

    let bindParamsIter (ctx: LowerCtx) (pars: Ident list) (args: LValue list) (tail: Low.Expr) : Low.Expr =
        let pairs = List.zip pars args
        let argAtoms = pairs |> List.map (fun (_, a) -> lowerValue ctx a)
        let mutable res = tail
        for i = pairs.Length - 1 downto 0 do
            let (p, _) = pairs.[i]
            let vreg = bindVar ctx p (copyOf argAtoms.[i])
            let atom = argAtoms.[i]
            res <- Low.LetAtom(vreg, atom, res)
        res

    let assignParamsIter (ctx: LowerCtx) (labelName: string) (paramVregs: Low.VReg list) (args: LValue list) : Low.Expr =
        let pairs = List.zip paramVregs args
        let argAtoms = pairs |> List.map (fun (_, a) -> lowerValue ctx a)
        if List.isEmpty pairs then
            Low.Goto labelName
        else
            Low.GotoArgs(labelName, argAtoms)

    let lowerTransferStubAtoms (ctx: LowerCtx) (siteId: int) (argAtoms: Low.Atom list) : Low.Expr =
        let pktAddr = TierTransferCore.packetBufferAddress ()
        let trampAddr = TierTransferCore.trampolineAddress ()
        let ctxReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.RawAddr)
        let allocReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.RawAddr)
        let targetAddrReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.Int)
        let ctxReg2 = fresh ctx (fun id -> Low.VReg.stated id ValueKind.RawAddr)
        let newAllocReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.RawAddr)
        let tail =
            Low.LetPrim(ctxReg, Low.LowBuiltin "CtxPtr", [],
                Low.LetAllocPtr(allocReg,
                    Low.Store(W64, Low.Vreg ctxReg, Low.Vreg allocReg,
                        Low.CallDirect(targetAddrReg, trampAddr, [Low.Lit (int64 siteId); Low.Lit pktAddr],
                            Low.LetPrim(ctxReg2, Low.LowBuiltin "CtxPtr", [],
                                Low.LetLoad(newAllocReg, W64, Low.Vreg ctxReg2,
                                    Low.SetAllocPtr(Low.Vreg newAllocReg,
                                        Low.TailJump(Low.Vreg targetAddrReg))))))))
        let arr = List.toArray argAtoms
        let mutable acc = tail
        for i = arr.Length - 1 downto 0 do
            acc <- Low.Store(W64, Low.Lit (pktAddr + int64 (i * 8)), arr.[i], acc)
        acc

    let lowerTransferStub (ctx: LowerCtx) (siteId: int) (liveArgs: LValue list) : Low.Expr =
        lowerTransferStubAtoms ctx siteId (liveArgs |> List.map (lowerValue ctx))

    pushWithClosures ctx (copyKnownClosures ctx.KnownClosures) e (fun low -> result <- Some low)

    while work.Count > 0 do
        match work.Pop() with
        | DeliverResult(cont, expr) ->
            cont expr
        | LowerExpr(ctx, cse, knownClosures, expr, itemCont) ->
            ctx.KnownClosures <- knownClosures
            let frames = ResizeArray<Low.Expr -> Low.Expr>()
            let mutable cur = expr
            let mutable keepGoing = true
            while keepGoing do
                match cur with
                | LLetVal(var, LVar source, body) ->
                    // An alias shares its source's register - unless the front-end states the
                    // alias a kind the source's register does not have (a typed binding of an
                    // untyped temporary): then it is a register of its own, of the stated kind.
                    let knownTarget =
                        match ctx.KnownClosures.TryGetValue(source) with
                        | true, target -> ValueSome target
                        | false, _ -> ValueNone
                    let src = getVar ctx source
                    match Ident.kind var with
                    | ValueSome kind when kind <> src.Kind || src.Source <> KindSource.Stated ->
                        let vreg = bindVar ctx var (fun id -> Low.VReg.stated id kind)
                        frames.Add(fun b -> Low.LetAtom(vreg, Low.Vreg src, b))
                    | _ -> ctx.Vars.[var] <- src
                    match knownTarget with
                    | ValueSome target -> ctx.KnownClosures.[var] <- target
                    | ValueNone -> ctx.KnownClosures.Remove(var) |> ignore
                    cur <- body
                | LLetVal(var, value, body) ->
                    let vreg = bindVar ctx var (fun id -> Low.VReg.stated id ValueKind.Int)
                    let atom = lowerValue ctx value
                    frames.Add(fun b -> Low.LetAtom(vreg, atom, b)); cur <- body
                | LLetPrim(var, LinearBuiltinName "js_arg_count", [], body) ->
                    let vreg = bindVar ctx var (fun id -> Low.VReg.stated id ValueKind.Int)
                    let envAdj = if ctx.HasEnvParam then 1 else 0
                    let totalAdj = envAdj + ctx.CaptureParamCount
                    if totalAdj > 0 then
                        let rawReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.Int)
                        frames.Add(fun b -> Low.LetArgCount(rawReg, Low.LetPrim(vreg, Low.LowOp(ISub W64), [Low.Vreg rawReg; Low.Lit (int64 totalAdj)], b)))
                    else
                        frames.Add(fun b -> Low.LetArgCount(vreg, b))
                    cur <- body
                | LLetPrim(var, LinearBuiltinName "js_args_base", [], body) ->
                    let vreg = bindVar ctx var (fun id -> Low.VReg.stated id ValueKind.RawAddr)
                    let envAdj = if ctx.HasEnvParam then 8 else 0
                    let captureAdj = ctx.CaptureParamCount * 8
                    let totalBaseAdj = envAdj + captureAdj
                    if totalBaseAdj > 0 then
                        let rawReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.RawAddr)
                        frames.Add(fun b -> Low.LetArgsBase(rawReg, Low.LetPrim(vreg, Low.LowOp(IAdd W64), [Low.Vreg rawReg; Low.Lit (int64 totalBaseAdj)], b)))
                    else
                        frames.Add(fun b -> Low.LetArgsBase(vreg, b))
                    cur <- body
                | LPushCatch(handler, body) ->
                    clearLinearPrimCse cse
                    let contLabel = Ident.toLabel handler
                    match ctx.LoopContsByLabel.TryGetValue(contLabel) with
                    | true, (handlerLabel, _) -> frames.Add(fun b -> Low.PushCatch(handlerLabel, b))
                    | false, _ -> failwithf "push_catch references unknown handler continuation: %s" contLabel
                    cur <- body
                | LPopCatch body ->
                    clearLinearPrimCse cse
                    frames.Add(fun b -> Low.PopCatch(b))
                    cur <- body
                | LLetPrim(var, LinearBuiltinName "AllocPtr", [], body) ->
                    clearLinearPrimCse cse
                    let vreg = bindVar ctx var (fun id -> Low.VReg.stated id ValueKind.RawAddr)
                    frames.Add(fun b -> Low.LetAllocPtr(vreg, b))
                    cur <- body
                | LLetPrim(var, LinearBuiltinName "fsharp_resize_array_new", [], body) ->
                    clearLinearPrimCse cse
                    let vreg = bindVar ctx var (fun id -> Low.VReg.stated id ValueKind.Ref)
                    // An empty array is the inline allocation of the array literal `[]` (room for
                    // four elements), not a runtime call per ResizeArray.
                    frames.Add(fun b -> Low.LetJsNewArray(vreg, [], b))
                    cur <- body
                | LLetPrim(var, LinearBuiltinName name, args, body) when ctx.StackAggregates.ContainsKey var && isStackAggCtor name args.Length ->
                    clearLinearPrimCse cse
                    let vreg = bindVar ctx var (fun id -> Low.VReg.stated id ValueKind.RawAddr)
                    let elemAtoms = lowerValues ctx args
                    let nBytes = args.Length * 8
                    let buildStores (tail: Low.Expr) : Low.Expr =
                        let arr = List.toArray elemAtoms
                        let mutable acc = tail
                        for i = arr.Length - 1 downto 0 do
                            if i = 0 then
                                acc <- Low.Store(W32, Low.Vreg vreg, arr.[0], acc)
                            else
                                let ptrReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.RawAddr)
                                acc <- Low.LetPtrAdd(ptrReg, Low.Vreg vreg, Low.Lit (int64 i * 8L),
                                           Low.Store(W32, Low.Vreg ptrReg, arr.[i], acc))
                        acc
                    frames.Add(fun b -> Low.LetStackAlloc(vreg, nBytes, buildStores b))
                    cur <- body
                | LLetPrim(var, (LinearBuiltinName bname as prim), [LVar agg; LConst slot], body)
                    when ctx.StackAggregates.ContainsKey agg && (isStackAggSignedGet bname || isStackAggUnsignedGet bname) ->
                    let aggReg = lowerValue ctx (LVar agg)
                    let vreg =
                        bindVar ctx var (fun id ->
                            match Ident.kind var with
                            | ValueSome k -> Low.VReg.stated id k
                            | ValueNone -> Low.primResult id (lowerPrim prim))
                    let wrapSlotPtr (build: Low.Atom -> Low.Expr) (b: Low.Expr) =
                        if slot = 0L then build aggReg
                        else
                            let ptrReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.RawAddr)
                            Low.LetPtrAdd(ptrReg, aggReg, Low.Lit (slot * 8L), build (Low.Vreg ptrReg))
                    if isStackAggSignedGet bname then
                        let tmpRaw = fresh ctx (fun id -> Low.VReg.stated id ValueKind.Int)
                        let tmpShl = fresh ctx (fun id -> Low.VReg.stated id ValueKind.Int)
                        frames.Add(fun b ->
                            wrapSlotPtr (fun slotPtr ->
                                Low.LetLoad(tmpRaw, W32, slotPtr,
                                    Low.LetPrim(tmpShl, Low.LowOp(IShl W64), [Low.Vreg tmpRaw; Low.Lit 32L],
                                        Low.LetPrim(vreg, Low.LowOp(IShr W64), [Low.Vreg tmpShl; Low.Lit 32L], b)))) b)
                    else
                        frames.Add(fun b ->
                            wrapSlotPtr (fun slotPtr -> Low.LetLoad(vreg, W32, slotPtr, b)) b)
                    cur <- body
                | LLetPrim(var, (LinearBuiltinName bname as prim), [LVar agg], body)
                    when ctx.StackAggregates.ContainsKey agg && isStackAggUnionTag bname ->
                    let aggReg = lowerValue ctx (LVar agg)
                    let vreg =
                        bindVar ctx var (fun id ->
                            match Ident.kind var with
                            | ValueSome k -> Low.VReg.stated id k
                            | ValueNone -> Low.primResult id (lowerPrim prim))
                    frames.Add(fun b -> Low.LetLoad(vreg, W32, aggReg, b))
                    cur <- body
                | LLetPrim(var, LinearBuiltinName bname, [LVar agg; LConst slot; newVal], body)
                    when ctx.StackAggregates.ContainsKey agg && isStackAggSet bname ->
                    clearLinearPrimCse cse
                    let aggReg = lowerValue ctx (LVar agg)
                    let valAtom = lowerValue ctx newVal
                    let vreg = bindVar ctx var (fun id -> Low.VReg.stated id ValueKind.Value)
                    let wrapSlotPtr (build: Low.Atom -> Low.Expr) =
                        if slot = 0L then build aggReg
                        else
                            let ptrReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.RawAddr)
                            Low.LetPtrAdd(ptrReg, aggReg, Low.Lit (slot * 8L), build (Low.Vreg ptrReg))
                    frames.Add(fun b ->
                        wrapSlotPtr (fun slotPtr ->
                            Low.Store(W32, slotPtr, valAtom, Low.LetAtom(vreg, Low.Lit 3L, b))))
                    cur <- body
                | LLetPrim(var, LinearBuiltinName name, args, body) when Low.isHeapRecordConstructorName name ->
                    clearLinearPrimCse cse
                    let vreg = bindVar ctx var (fun id -> Low.VReg.stated id ValueKind.Ref)
                    let elemAtoms = lowerValues ctx args
                    frames.Add(fun b -> Low.LetHeapRecord(vreg, Low.heapRecord name, elemAtoms, b))
                    cur <- body
                | LLetPrim(var, LinearBuiltinName "baseline_named_set_strict", [obj; LConst keyOff; value], body)
                    when (match allocNamedWriteICSlotByOffset with Some tryAlloc -> (tryAlloc keyOff).IsSome | None -> false) ->
                    clearLinearPrimCse cse
                    let propHash, icDataAddr = (allocNamedWriteICSlotByOffset.Value keyOff).Value
                    let vreg = bindVar ctx var (fun id -> Low.VReg.stated id ValueKind.Value)
                    let objAtom = lowerValue ctx obj
                    let valAtom = lowerValue ctx value
                    frames.Add(fun b -> Low.LetICSet(vreg, objAtom, Low.Lit keyOff, valAtom, propHash, icDataAddr, true, b)); cur <- body
                | LLetPrim(var, LinearBuiltinName "obj_set_by_val_strict", [obj; key; value], body) ->
                    clearLinearPrimCse cse
                    let setPrim = Low.javaScriptLowBuiltin "obj_set_by_val_strict"
                    let vreg = bindVar ctx var (fun id -> Low.primResult id setPrim)
                    let objAtom = lowerValue ctx obj
                    let keyAtom = lowerValue ctx key
                    let valAtom = lowerValue ctx value
                    let coercible = coercibleReadWrapper ctx objAtom
                    frames.Add(fun b -> coercible (Low.LetPrim(vreg, setPrim, [objAtom; keyAtom; valAtom], b))); cur <- body
                | LLetPrim(var, LinearBuiltinName "__stack_alloc_bytes", [LConst nBytes], body)
                    when nBytes > 0L && nBytes <= 4096L ->
                    clearLinearPrimCse cse
                    let vreg = bindVar ctx var (fun id -> Low.VReg.stated id ValueKind.RawAddr)
                    frames.Add(fun b -> Low.LetStackAlloc(vreg, int nBytes, b))
                    cur <- body
                | LLetPrim(var, prim, args, body) ->
                    let prim' = lowerPrim prim
                    let largs = lowerValues ctx args
                    if linearCse && pureLinearCsePrim prim' then
                        match tryBindLinearPrimCse ctx cse var prim' largs with
                        | Some _ ->
                            cur <- body
                        | None ->
                            let vreg = getVar ctx var
                            frames.Add(fun b -> Low.LetPrim(vreg, prim', largs, b))
                            cur <- body
                    else
                        clearLinearPrimCse cse
                        let vreg = bindVar ctx var (fun id -> Low.primResult id prim')
                        frames.Add(fun b -> Low.LetPrim(vreg, prim', largs, b))
                        cur <- body
                | LLetLoad(var, width, LoadKind kind, ptr, body) ->
                    // The kind the load's creator stated.
                    let vreg = bindVar ctx var (fun id -> Low.VReg.stated id kind)
                    let ptrAtom = lowerValue ctx ptr
                    frames.Add(fun b -> Low.LetLoad(vreg, width, ptrAtom, b)); cur <- body
                | LStore(width, ptr, value, body) ->
                    clearLinearPrimCse cse
                    let ptrAtom = lowerValue ctx ptr
                    let valAtom = lowerValue ctx value
                    frames.Add(fun b -> Low.Store(width, ptrAtom, valAtom, b)); cur <- body
                | LLetAllocBox(var, initial, body) ->
                    let initAtom = lowerValue ctx initial
                    if ctx.ReadOnlyBoxes.Contains var then
                        ctx.ReadOnlyBoxValues.[var] <- initAtom
                        cur <- body
                    elif ctx.StackBoxes.Contains var then
                        clearLinearPrimCse cse
                        let vreg = bindVar ctx var (fun id -> Low.VReg.stated id ValueKind.RawAddr)
                        frames.Add(fun b ->
                            Low.LetStackAlloc(vreg, 8, Low.Store(W64, Low.Vreg vreg, initAtom, b)))
                        cur <- body
                    else
                        clearLinearPrimCse cse
                        let vreg = bindVar ctx var (fun id -> Low.VReg.stated id ValueKind.Ref)
                        let allocPtrReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.RawAddr)
                        let newAllocPtrReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.RawAddr)
                        frames.Add(fun b ->
                            Low.LetAllocPtr(allocPtrReg,
                                Low.LetPrim(vreg, Low.runtimeLowBuiltin "heap_ref_from_abs_ptr", [Low.Vreg allocPtrReg],
                                    Low.LetPtrAdd(newAllocPtrReg, Low.Vreg allocPtrReg, Low.Lit BoxLayout.Size,
                                        Low.SetAllocPtr(Low.Vreg newAllocPtrReg,
                                            Low.HeapStore(W32, Low.Vreg vreg, BoxLayout.HeaderOffset, Low.Lit BoxLayout.Header,
                                                Low.HeapStore(W32, Low.Vreg vreg, BoxLayout.ValueOffset, initAtom, b)))))))
                        cur <- body
                | LLetLoadBox(var, box, body) ->
                    match box with
                    | LVar bx when ctx.ReadOnlyBoxValues.ContainsKey bx ->
                        let vreg = bindVar ctx var (fun id -> Low.VReg.stated id ValueKind.Value)
                        let initAtom = ctx.ReadOnlyBoxValues.[bx]
                        frames.Add(fun b -> Low.LetAtom(vreg, initAtom, b))
                        cur <- body
                    | LVar bx when ctx.StackBoxes.Contains bx ->
                        let vreg =
                            bindVar ctx var (fun id ->
                                match Ident.kind var with
                                | ValueSome k -> Low.VReg.stated id k
                                | ValueNone -> Low.VReg.stated id ValueKind.Value)
                        let boxAtom = lowerValue ctx box
                        frames.Add(fun b -> Low.LetLoad(vreg, W64, boxAtom, b))
                        cur <- body
                    | _ ->
                        let vreg = bindVar ctx var (fun id -> Low.VReg.stated id ValueKind.Value)
                        let boxAtom = lowerValue ctx box
                        frames.Add(fun b -> Low.LetHeapLoad(vreg, W32, boxAtom, BoxLayout.ValueOffset, b))
                        cur <- body
                | LStoreBox(box, value, body) ->
                    clearLinearPrimCse cse
                    let boxAtom = lowerValue ctx box
                    let valAtom = lowerValue ctx value
                    match box with
                    | LVar bx when ctx.StackBoxes.Contains bx ->
                        frames.Add(fun b -> Low.Store(W64, boxAtom, valAtom, b))
                        cur <- body
                    | _ ->
                        frames.Add(fun b -> Low.HeapStore(W32, boxAtom, BoxLayout.ValueOffset, valAtom, b))
                        cur <- body
                | LLetMakeClosure(var, funcName, captures, body) ->
                    clearLinearPrimCse cse
                    let vreg = bindVar ctx var (fun id -> Low.VReg.stated id ValueKind.Ref)
                    let funcLabel = Ident.toLabel funcName
                    let captureCount = List.length captures
                    let closureSize = ClosureLayout.size captureCount
                    let smiIdx = reserveFuncTableSlot funcLabel
                    match LoweringThread.FuncMetas.TryGetValue(funcName) with
                    | true, meta -> funcTableSetMeta (int (smiIdx >>> 3)) meta
                    | false, _ -> ()
                    let callMetaVal =
                        match LoweringThread.FuncUserParamCounts.TryGetValue(funcName) with
                        | true, pc ->
                            let hasEnv =
                                match ctx.FuncEnvParams.TryGetValue(funcName) with
                                | true, value -> value
                                | false, _ -> false
                            let payload = (int64 pc <<< 1) ||| (if hasEnv then 1L else 0L)
                            ((-(payload + 1L)) <<< 3) ||| 1L
                        | false, _ -> 3L
                    let nameVal =
                        match LoweringThread.FuncJsNames.TryGetValue(funcName) with
                        | true, "" -> 3L
                        | true, jsName -> allocPermanentString jsName
                        | false, _ -> 3L
                    let captureAtoms =
                        captures
                        |> List.mapi (fun idx cap ->
                            try
                                lowerValue ctx cap
                            with ex ->
                                failwithf
                                    "Closure '%s' capture #%d '%s' could not be lowered in func '%s': %s"
                                    funcLabel
                                    idx
                                    (prettyValue cap)
                                    ctx.FuncName
                                    ex.Message)
                    let slots = Low.Lit 3L :: Low.Lit nameVal :: Low.Lit callMetaVal :: captureAtoms
                    let patchDynamicFuncIdx (tail: Low.Expr) =
                        match dynamicFuncBaseSymbol with
                        | None -> tail
                        | Some sym ->
                            let basePtr = fresh ctx (fun id -> Low.VReg.stated id ValueKind.RawAddr)
                            let baseVal = fresh ctx (fun id -> Low.VReg.stated id ValueKind.Int)
                            let dynIdx = fresh ctx (fun id -> Low.VReg.stated id ValueKind.Int)
                            Low.LetPrim(basePtr, Low.LowIntrinsic(SymbolAddress sym), [],
                                Low.LetLoad(baseVal, W64, Low.Vreg basePtr,
                                    Low.LetPrim(dynIdx, Low.LowOp(IAdd W64), [ Low.Vreg baseVal; Low.Lit smiIdx ],
                                        Low.HeapStore(W32, Low.Vreg vreg, ClosureLayout.FuncIdxOffset, Low.Vreg dynIdx, tail))))
                    if closureSize <= int64 Low.nurseryPostCollectionFitBytes then
                        let record : Low.HeapRecord =
                            { Ctor = funcLabel; Kind = BuiltinMetadata.ClosureSlots smiIdx; RootMask = None }
                        frames.Add(fun b -> Low.LetHeapRecord(vreg, record, slots, patchDynamicFuncIdx b))
                    else
                        // A fresh allocation need not be young. AllocBytes checks the size and
                        // can go straight to old space; its slots need ordinary write barriers.
                        let addr = fresh ctx (fun id -> Low.VReg.stated id ValueKind.RawAddr)
                        let header = ClosureLayout.header (4 + captureCount)
                        frames.Add(fun b ->
                            let mutable init = patchDynamicFuncIdx b
                            let mutable offset = ClosureLayout.captureOffset captureCount
                            for slot in List.rev slots do
                                offset <- offset - 4L
                                init <- Low.HeapStore(W32, Low.Vreg vreg, offset, slot, init)
                            let fields =
                                Low.HeapStore(W32, Low.Vreg vreg, ClosureLayout.HeaderOffset, Low.Lit header,
                                    Low.HeapStore(W32, Low.Vreg vreg, ClosureLayout.FuncIdxOffset, Low.Lit smiIdx, init))
                            Low.LetPrim(addr, Low.runtimeLowBuiltin "AllocBytes", [Low.Lit closureSize],
                                Low.LetPrim(vreg, Low.runtimeLowBuiltin "heap_ref_from_abs_ptr", [Low.Vreg addr], fields)))
                    ctx.KnownClosures.[var] <- funcName
                    cur <- body
                | LLetEnvGet(var, env, slot, body) ->
                    let vreg = bindVar ctx var (fun id -> Low.VReg.stated id ValueKind.Value)
                    let envReg = getVar ctx env
                    frames.Add(fun b -> Low.LetHeapLoad(vreg, W32, Low.Vreg envReg, ClosureLayout.captureOffset slot, b))
                    cur <- body
                | LLetJsPropGet(var, obj, prop, body) ->
                    clearLinearPrimCse cse
                    let getPrim = Low.javaScriptLowBuiltin "baseline_named_get"
                    let vreg = bindVar ctx var (fun id -> Low.primResult id getPrim)
                    let objAtom = lowerValue ctx obj
                    let keyAtom = Low.Lit(allocPermanentString prop)
                    let coercible = coercibleReadWrapper ctx objAtom
                    // A named read is the runtime's Get: it dispatches a proxy trap and
                    // invokes a getter. (The by-value read used here before answers an
                    // accessor property with the accessor sentinel and leaves the call to
                    // its caller, so on this tier `o.x` of a getter was the sentinel.)
                    frames.Add(fun b -> coercible (Low.LetPrim(vreg, getPrim, [objAtom; keyAtom], b))); cur <- body
                | LJsPropSet(obj, prop, value, body) ->
                    clearLinearPrimCse cse
                    let objAtom = lowerValue ctx obj
                    let keyAtom = Low.Lit(allocPermanentString prop)
                    let valAtom = lowerValue ctx value
                    let resReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.Value)
                    match allocNamedWriteICSlot with
                    | Some allocSlot ->
                        let propHash, icDataAddr = allocSlot prop
                        frames.Add(fun b -> Low.LetICSet(resReg, objAtom, keyAtom, valAtom, propHash, icDataAddr, false, b)); cur <- body
                    | None ->
                        // The runtime's Set: a nullish receiver throws, a proxy trap is dispatched
                        // and a setter is invoked (obj_set_by_val answers an accessor with the
                        // accessor sentinel and leaves the call to its caller).
                        let setPrim = Low.javaScriptLowBuiltin "baseline_named_set"
                        // The set returns the value written (a JS value), which nothing reads.
                        frames.Add(fun b -> Low.LetPrim(resReg, setPrim, [objAtom; keyAtom; valAtom], b)); cur <- body
                | LLetJsPropGetDyn(var, obj, key, body) ->
                    clearLinearPrimCse cse
                    let getPrim = Low.javaScriptLowBuiltin "js_get_by_val"
                    let vreg = bindVar ctx var (fun id -> Low.primResult id getPrim)
                    let objAtom = lowerValue ctx obj
                    let keyAtom = lowerValue ctx key
                    let coercible = coercibleReadWrapper ctx objAtom
                    frames.Add(fun b -> coercible (Low.LetPrim(vreg, getPrim, [objAtom; keyAtom], b))); cur <- body
                | LJsPropSetDyn(obj, key, value, body) ->
                    clearLinearPrimCse cse
                    let objAtom = lowerValue ctx obj
                    let keyAtom = lowerValue ctx key
                    let valAtom = lowerValue ctx value
                    let setPrim = Low.javaScriptLowBuiltin "js_set_by_val"
                    // A nullish receiver throws (PutValue's ToObject), as for a read.
                    let coercible = coercibleReadWrapper ctx objAtom
                    // The set returns the value written (a JS value), which nothing reads.
                    frames.Add(fun b -> coercible (Low.LetPrim(fresh ctx (fun id -> Low.VReg.stated id ValueKind.Value), setPrim, [objAtom; keyAtom; valAtom], b))); cur <- body
                | LLetJsNewArray(var, elems, body) ->
                    clearLinearPrimCse cse
                    let vreg = bindVar ctx var (fun id -> Low.VReg.stated id ValueKind.Ref)
                    let elemAtoms = lowerValues ctx elems
                    frames.Add(fun b -> Low.LetJsNewArray(vreg, elemAtoms, b)); cur <- body
                | LLetFuncAddr(var, funcName, body) ->
                    let vreg = bindVar ctx var (fun id -> Low.VReg.stated id ValueKind.RawAddr)
                    frames.Add(fun b -> Low.LetFuncAddr(vreg, Ident.toLabel funcName, b)); cur <- body
                | LLetICGet(var, obj, propHash, icDataAddr, body) ->
                    clearLinearPrimCse cse
                    let vreg = bindVar ctx var (fun id -> Low.VReg.stated id ValueKind.Value)
                    let objAtom = lowerValue ctx obj
                    // Same RequireObjectCoercible guard as the plain reads: HlIcSeed
                    // rewrites an in-loop named read to this IC node, so a nullish
                    // receiver must still throw (never probe the IC with a non-object).
                    let coercible = coercibleReadWrapper ctx objAtom
                    frames.Add(fun b -> coercible (Low.LetICGet(vreg, objAtom, propHash, icDataAddr, b))); cur <- body
                | LCall(var, func, args, body) ->
                    clearLinearPrimCse cse
                    // The callee's result kind: what its definition's name states (a function of
                    // this program, or one of another unit named by its defining identifier).
                    let vreg =
                        bindVar ctx var (fun id ->
                            match ctx.FuncResultKinds.TryGetValue func, Ident.kind func with
                            | (true, kind), _ | (false, _), ValueSome kind -> Low.VReg.stated id kind
                            | (false, _), ValueNone -> unstated ctx (sprintf "the result of the call of %s bound to %s" (Ident.toLabel func) (Ident.toLabel var)) id)
                    let argAtoms = lowerValues ctx args
                    let funcLabel = Ident.toLabel func
                    let calleeHasThis =
                        match ctx.FuncThisParams.TryGetValue(func) with
                        | true, value -> value
                        | false, _ -> false
                    let calleeHasEnv =
                        match ctx.FuncEnvParams.TryGetValue(func) with
                        | true, value -> value
                        | false, _ -> false
                    let directCallAbi =
                        (ctx.DirectCallFuncs.Contains(func)
                            || (calleeHasEnv && not calleeHasThis))
                    if directCallAbi then
                        frames.Add(fun b -> Low.Call(vreg, funcLabel, argAtoms, b))
                    elif ctx.JsCallConvention then
                        if calleeHasThis then
                            match argAtoms with
                            | thisAtom :: restArgAtoms -> frames.Add(fun b -> Low.JsCall(vreg, funcLabel, thisAtom, restArgAtoms, b))
                            | [] -> frames.Add(fun b -> Low.JsCall(vreg, funcLabel, Low.Lit 3L, [], b))
                        else
                            frames.Add(fun b -> Low.JsCall(vreg, funcLabel, Low.Lit 3L, argAtoms, b))
                    else
                        frames.Add(fun b -> Low.Call(vreg, funcLabel, argAtoms, b))
                    clearLinearPrimCse cse
                    cur <- body
                | LCallIndirect(var, addr, args, body) ->
                    clearLinearPrimCse cse
                    let callConvention = ctx.JsCallConvention
                    // A callee of the JS call convention returns a JS value; any other's result the
                    // binder states.
                    let vreg =
                        bindVar ctx var (fun id ->
                            if callConvention then Low.VReg.stated id ValueKind.Value
                            else unstated ctx (sprintf "the result of an indirect call bound to %s" (Ident.toLabel var)) id)
                    let addrAtom = lowerValue ctx addr
                    let argAtoms = lowerValues ctx args
                    if callConvention then
                        match argAtoms with
                        | thisAtom :: restArgAtoms -> frames.Add(fun b -> Low.JsCallIndirect(vreg, addrAtom, thisAtom, restArgAtoms, b))
                        | [] -> frames.Add(fun b -> Low.CallIndirect(vreg, addrAtom, argAtoms, b))
                    else
                        frames.Add(fun b -> Low.CallIndirect(vreg, addrAtom, argAtoms, b))
                    clearLinearPrimCse cse
                    cur <- body
                | LJsCall(var, func, args, body) ->
                    clearLinearPrimCse cse
                    let vreg = bindVar ctx var (fun id -> Low.VReg.stated id ValueKind.Value)
                    let argAtoms = lowerValues ctx args
                    let funcLabel = Ident.toLabel func
                    let thisArg, restArgAtoms =
                        match argAtoms with
                        | thisAtom :: restArgAtoms -> thisAtom, restArgAtoms
                        | [] -> Low.Lit 3L, []
                    frames.Add(fun b -> Low.JsCall(vreg, funcLabel, thisArg, restArgAtoms, b))
                    clearLinearPrimCse cse
                    cur <- body
                | LJsCallIndirect(var, addr, args, body) ->
                    clearLinearPrimCse cse
                    let vreg = bindVar ctx var (fun id -> Low.VReg.stated id ValueKind.Value)
                    let addrAtom = lowerValue ctx addr
                    let argAtoms = lowerValues ctx args
                    let thisArg, restArgAtoms =
                        match argAtoms with
                        | thisAtom :: restArgAtoms -> thisAtom, restArgAtoms
                        | [] -> Low.Lit 3L, []
                    frames.Add(fun b -> Low.JsCallIndirect(vreg, addrAtom, thisArg, restArgAtoms, b))
                    clearLinearPrimCse cse
                    cur <- body
                | LJsClosureCall(var, closure, args, body) ->
                    clearLinearPrimCse cse
                    let vreg = bindVar ctx var (fun id -> Low.VReg.stated id ValueKind.Value)
                    let closureAtom = lowerValue ctx closure
                    let argAtoms = lowerValues ctx args
                    let fIdxReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.Int)
                    let idxReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.Int)
                    let entryAddrReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.RawAddr)
                    let funcPtrReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.RawAddr)
                    let tableEntry = funcTableEntryAddr ctx
                    let thisArg, restArgs =
                        match argAtoms with
                        | h :: t -> h, t
                        | [] -> Low.Lit 3L, []
                    frames.Add(fun b ->
                        Low.LetHeapLoad(fIdxReg, W32, closureAtom, ClosureLayout.FuncIdxOffset,
                            Low.LetPrim(idxReg, Low.LowOp(IAnd W64), [Low.Vreg fIdxReg; Low.Lit ~~~7L],
                                tableEntry entryAddrReg idxReg (
                                    Low.LetLoad(funcPtrReg, W64, Low.Vreg entryAddrReg,
                                        Low.JsCallIndirect(vreg, Low.Vreg funcPtrReg, thisArg, closureAtom :: restArgs, b))))))
                    clearLinearPrimCse cse
                    cur <- body
                | LInternalClosureCall(var, closure, args, body) ->
                    clearLinearPrimCse cse
                    let knownTarget =
                        if ctx.WholeProgram then
                            match closure with
                            | LVar clos ->
                                match ctx.KnownClosures.TryGetValue(clos) with
                                | true, funcName ->
                                    let funcLabel = Ident.toLabel funcName
                                    let hasEnv =
                                        match ctx.FuncEnvParams.TryGetValue(funcName) with
                                        | true, value -> value
                                        | false, _ -> false
                                    let hasThis =
                                        match ctx.FuncThisParams.TryGetValue(funcName) with
                                        | true, value -> value
                                        | false, _ -> false
                                    let captureCount =
                                        match CoreToCFG.CaptureParamCounts.Current.TryGetValue(funcLabel) with
                                        | true, c -> c
                                        | false, _ -> 0
                                    match LoweringThread.FuncUserParamCounts.TryGetValue(funcName) with
                                    | true, expectedParams when hasEnv && not hasThis && captureCount = 0 && args.Length = expectedParams ->
                                        ValueSome funcName
                                    | _ -> ValueNone
                                | false, _ -> ValueNone
                            | _ -> ValueNone
                        else ValueNone
                    let closureAtom = lowerValue ctx closure
                    let argAtoms = lowerValues ctx args
                    match knownTarget with
                    | ValueSome funcName ->
                        let vreg =
                            bindVar ctx var (fun id ->
                                match ctx.FuncResultKinds.TryGetValue funcName, Ident.kind funcName with
                                | (true, kind), _ | (false, _), ValueSome kind -> Low.VReg.stated id kind
                                | (false, _), ValueNone ->
                                    unstated ctx (sprintf "the result of the call of %s bound to %s" (Ident.toLabel funcName) (Ident.toLabel var)) id)
                        let funcLabel = Ident.toLabel funcName
                        frames.Add(fun b -> Low.Call(vreg, funcLabel, closureAtom :: argAtoms, b))
                    | ValueNone ->
                        // The call result's binder states what the closure's function returns (closure
                        // conversion carries the called function's kind onto the call).
                        let vreg =
                            bindVar ctx var (fun id ->
                                let calleeName = match closure with LVar c -> Ident.toLabel c | LConst n -> string n
                                unstated ctx (sprintf "the result of a call of closure %s bound to %s" calleeName (Ident.toLabel var)) id)
                        let fIdxReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.Int)
                        let idxReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.Int)
                        let entryAddrReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.RawAddr)
                        let funcPtrReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.RawAddr)
                        let tableEntry = funcTableEntryAddr ctx
                        let callBody b =
                            Low.CallIndirect(vreg, Low.Vreg funcPtrReg, closureAtom :: argAtoms, b)
                        frames.Add(fun b ->
                            Low.LetHeapLoad(fIdxReg, W32, closureAtom, ClosureLayout.FuncIdxOffset,
                                Low.LetPrim(idxReg, Low.LowOp(IAnd W64), [Low.Vreg fIdxReg; Low.Lit ~~~7L],
                                    tableEntry entryAddrReg idxReg (
                                        Low.LetLoad(funcPtrReg, W64, Low.Vreg entryAddrReg,
                                            callBody b)))))
                    clearLinearPrimCse cse
                    cur <- body
                | LIfTaggedBool _ | LIfRawBool _ | LHalt _ ->
                    keepGoing <- false
                | LLetCont _ | LAppCont _ | LTry _ | LThrow _ | LGuard _ | LTransfer _ ->
                    clearLinearPrimCse cse
                    keepGoing <- false

            match cur with
            | LLetCont(name, pars, kind, contBody, body) ->
                let nameLabel = Ident.toLabel name
                match kind with
                | Linearity.OneShot ->
                    let canInline =
                        inlineOneShot
                        && not ctx.ForceOneShotLabels
                        && not (ctx.CatchHandlerConts.Contains(nameLabel))
                        && (match ctx.OneShotCanInline.TryGetValue cur with
                            | true, singleUse -> singleUse
                            | false, _ -> failwithf "Missing one-shot use index for %s" nameLabel)
                    if canInline then
                        ctx.PendingConts.[name] <- (pars, contBody)
                        pushWithClosures ctx (copyKnownClosures ctx.KnownClosures) body (fun lowBody ->
                            ctx.PendingConts.Remove(name) |> ignore
                            deliver itemCont (applyFrames lowBody frames))
                    else
                        let ensureLoopCont () =
                            if ctx.ForceOneShotLabels then
                                match ctx.LoopConts.TryGetValue(name) with
                                | true, (existingLabel, regs) -> existingLabel, regs
                                | _ ->
                                    let labelName = "join_" + nameLabel
                                    let regs = pars |> List.map (fun p -> bindVar ctx p Low.VReg.pending)
                                    ctx.LoopConts.[name] <- (labelName, regs)
                                    ctx.LoopContsByLabel.[Ident.toLabel name] <- (labelName, regs)
                                    labelName, regs
                            elif ctx.CatchHandlerConts.Contains(nameLabel) then
                                if not (ctx.LoopConts.ContainsKey(name)) then
                                    let labelName = "join_" + nameLabel
                                    let regs = pars |> List.map (fun p -> bindVar ctx p (fun id -> Low.VReg.stated id ValueKind.Value))
                                    ctx.LoopConts.[name] <- (labelName, regs)
                                    ctx.LoopContsByLabel.[nameLabel] <- (labelName, regs)
                                ctx.LoopConts.[name]
                            else
                                let labelName = "join_" + nameLabel
                                let regs = pars |> List.map (fun p -> bindVar ctx p Low.VReg.pending)
                                ctx.LoopConts.[name] <- (labelName, regs)
                                ctx.LoopContsByLabel.[nameLabel] <- (labelName, regs)
                                labelName, regs
                        let (labelName, paramVregs) = ensureLoopCont()
                        if not mayHavePending then
                            mayHavePending <- List.exists Low.VReg.isPending paramVregs
                        let savedClosures = copyKnownClosures ctx.KnownClosures
                        let contClosures = copyKnownClosures savedClosures
                        for p in pars do contClosures.Remove(p) |> ignore
                        pushWithClosures ctx contClosures contBody (fun lowContBody ->
                            pushWithClosures ctx (copyKnownClosures savedClosures) body (fun lowBody ->
                                let join = Low.MultiLabel [("__body_" + nameLabel, [], lowBody); (labelName, paramVregs, lowContBody)]
                                let resolved = if mayHavePending then Low.resolvePendingKinds join else join
                                deliver itemCont (applyFrames resolved frames)))
                | Linearity.Escaping contHasEnvParam ->
                    let contUserParamCount = List.length pars - (if contHasEnvParam then 1 else 0)
                    ctx.FuncThisParams.[name] <- false
                    ctx.FuncEnvParams.[name] <- contHasEnvParam
                    LoweringThread.FuncUserParamCounts.[name] <- max 0 contUserParamCount
                    LoweringThread.FuncJsNames.[name] <- ""
                    let contCtx = {
                        FuncName = ctx.FuncName + "/" + nameLabel
                        Vars = System.Collections.Generic.Dictionary<Ident, Low.VReg>()
                        NextVReg = 0
                        PendingConts = System.Collections.Generic.Dictionary<Ident, Ident list * LExpr>()
                        LoopConts = System.Collections.Generic.Dictionary<Ident, string * Low.VReg list>()
                        LoopContsByLabel = System.Collections.Generic.Dictionary<string, string * Low.VReg list>()
                        LiftedConts = ctx.LiftedConts
                        ClosureConts = System.Collections.Generic.Dictionary<Ident, int>()
                        JsCallConvention = ctx.JsCallConvention
                        FuncThisParams = ctx.FuncThisParams
                        FuncResultKinds = ctx.FuncResultKinds
                        ResultKind = ctx.ResultKind
                        FuncEnvParams = ctx.FuncEnvParams
                        DirectCallFuncs = ctx.DirectCallFuncs
                        WholeProgram = ctx.WholeProgram
                        KnownClosures = System.Collections.Generic.Dictionary<Ident, Ident>()
                        HasEnvParam = contHasEnvParam
                        CaptureParamCount = 0
                        UninitVRegs = ResizeArray<Low.VReg>()
                        // A lifted continuation is lowered as its own function (below), so it
                        // needs the same catch-handler pre-pass a function gets. Without it the
                        // continuation's own handler conts are invisible to its ctx: they get
                        // inlined away as ordinary one-shots, and a handler defined after its
                        // push is never pre-registered — either way `push_catch` in a resume
                        // continuation cannot find its handler label.
                        CatchHandlerConts = scanCatchHandlers contBody
                        ForceOneShotLabels = ctx.ForceOneShotLabels
                        OneShotCanInline = ctx.OneShotCanInline
                        ReadOnlyBoxes = System.Collections.Generic.HashSet<Ident>()
                        ReadOnlyBoxValues = System.Collections.Generic.Dictionary<Ident, Low.Atom>()
                        StackBoxes = System.Collections.Generic.HashSet<Ident>()
                        StackAggregates = System.Collections.Generic.Dictionary<Ident, int>()
                        ColdGuardBlocks = ResizeArray<string * Low.VReg list * Low.Expr>()
                    }
                    // The closure env of an escaping continuation is its closure; the others
                    // receive what the continuation is applied to.
                    let contParams =
                        pars |> List.mapi (fun i p ->
                            let v =
                                match Ident.kind p with
                                | ValueSome kind -> Low.VReg.stated i kind
                                | ValueNone when contHasEnvParam && i = 0 -> Low.VReg.stated i ValueKind.Ref
                                | ValueNone -> unstated ctx (sprintf "parameter %s of continuation %s" (Ident.toLabel p) nameLabel) i
                            contCtx.Vars.[p] <- v
                            v)
                    contCtx.NextVReg <- List.length pars
                    preRegisterHandlerConts contCtx contBody
                    let savedClosures = copyKnownClosures ctx.KnownClosures
                    push contCtx contBody (fun lowContBody ->
                        let contFun: Low.FunDef = {
                            Name = nameLabel
                            Params = contParams
                            ThisParam = false
                            EnvParam = contHasEnvParam
                            // An Escaping continuation is applied by lowered code
                            // (LAppCont -> CallIndirect), which uses the direct-call
                            // ABI.
                            DirectCallAbi = true
                            Body =
                                let wrapped =
                                    if contCtx.ColdGuardBlocks.Count = 0 then lowContBody
                                    else Low.MultiLabel (("__guard_entry", [], lowContBody) :: Seq.toList contCtx.ColdGuardBlocks)
                                prependUninitInits contCtx wrapped
                        }
                        ctx.LiftedConts.Add(contFun)
                        ctx.ClosureConts.[name] <- max 0 contUserParamCount
                        ctx.PendingConts.[name] <- (pars, contBody)
                        pushWithClosures ctx savedClosures body (fun lowBody -> deliver itemCont (applyFrames lowBody frames)))
            | LAppCont(cont, args) ->
                match ctx.LoopConts.TryGetValue(cont) with
                | true, (labelName, paramVregs) ->
                    let low = assignParamsIter ctx labelName paramVregs args
                    deliver itemCont (applyFrames low frames)
                | false, _ ->
                    match ctx.ClosureConts.TryGetValue(cont) with
                    | true, _ ->
                        let closureAtom = lowerValue ctx (LVar cont)
                        let argAtoms = args |> List.map (lowerValue ctx)
                        // Returned at once: what the function returns.
                        let resultReg =
                            fresh ctx (fun id ->
                                match ctx.ResultKind with
                                | ValueSome kind -> Low.VReg.stated id kind
                                | ValueNone -> unstated ctx (sprintf "the result of continuation %s" (Ident.toLabel cont)) id)
                        let fIdxReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.Int)
                        let idxReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.Int)
                        let entryAddrReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.RawAddr)
                        let funcPtrReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.RawAddr)
                        let tableEntry = funcTableEntryAddr ctx
                        let callBody =
                            Low.CallIndirect(resultReg, Low.Vreg funcPtrReg, closureAtom :: argAtoms, Low.Return(Low.Vreg resultReg))
                        let low =
                            Low.LetHeapLoad(fIdxReg, W32, closureAtom, ClosureLayout.FuncIdxOffset,
                                Low.LetPrim(idxReg, Low.LowOp(IAnd W64), [Low.Vreg fIdxReg; Low.Lit ~~~7L],
                                    tableEntry entryAddrReg idxReg (
                                        Low.LetLoad(funcPtrReg, W64, Low.Vreg entryAddrReg,
                                            callBody))))
                        deliver itemCont (applyFrames low frames)
                    | false, _ ->
                        match ctx.PendingConts.TryGetValue(cont) with
                        | true, (pars, contBody) ->
                            let inlineBody = bindContArgsAsLets pars args contBody
                            pushWithClosures ctx (copyKnownClosures ctx.KnownClosures) inlineBody (fun lowBody ->
                                deliver itemCont (applyFrames lowBody frames))
                        | false, _ ->
                            failwithf "Unknown continuation: %s" (Ident.toLabel cont)
            | LIfTaggedBool(cond, thn, els) ->
                let condAtom = lowerValue ctx cond
                let branchClosures = copyKnownClosures ctx.KnownClosures
                pushWithCse ctx cse (copyKnownClosures branchClosures) thn (fun lowThn ->
                    pushWithCse ctx cse (copyKnownClosures branchClosures) els (fun lowEls ->
                        deliver itemCont (
                            applyFrames
                                (Low.CaseTaggedBool(condAtom, lowThn, lowEls))
                                frames)))
            | LIfRawBool(cond, thn, els) ->
                let condAtom = lowerValue ctx cond
                let branchClosures = copyKnownClosures ctx.KnownClosures
                pushWithCse ctx cse (copyKnownClosures branchClosures) thn (fun lowThn ->
                    pushWithCse ctx cse (copyKnownClosures branchClosures) els (fun lowEls ->
                        deliver itemCont (
                            applyFrames
                                (Low.CaseRawBool(condAtom, lowThn, lowEls))
                                frames)))
            | LTry(body, catches, catchAll) ->
                let handlerLabel = "catch_" + string (freshNumber ctx)
                let tryClosures = copyKnownClosures ctx.KnownClosures
                let scheduleHandler finish =
                    match catchAll with
                    | Some h -> pushWithClosures ctx (copyKnownClosures tryClosures) h finish
                    | None ->
                        match catches with
                        | (_, pars, h) :: _ ->
                            let handlerClosures = copyKnownClosures tryClosures
                            if not (List.isEmpty pars) then
                                let p = List.head pars
                                let exnReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.Value)
                                ctx.Vars.[p] <- exnReg
                                handlerClosures.Remove(p) |> ignore
                            pushWithClosures ctx handlerClosures h finish
                        | [] -> finish (Low.Return(Low.Lit 0L))
                scheduleHandler (fun handlerBody ->
                    pushWithClosures ctx (copyKnownClosures tryClosures) body (fun lowBody ->
                        deliver itemCont (applyFrames (Low.PushCatchFrame(Low.Lit 0L, handlerLabel, lowBody, handlerBody)) frames)))
            | LThrow(_, payload) ->
                let payloadAtom =
                    match payload with
                    | v :: _ -> lowerValue ctx v
                    | [] -> Low.Lit 0L
                deliver itemCont (applyFrames (Low.ThrowWithUnwind(Low.Lit 0L, payloadAtom)) frames)
            | LTransfer(siteId, liveArgs) ->
                let stub = lowerTransferStub ctx siteId liveArgs
                deliver itemCont (applyFrames stub frames)
            | LGuard(cond, siteId, liveArgs, body) ->
                let condAtom = lowerValue ctx cond
                let argAtoms = liveArgs |> List.map (lowerValue ctx)
                // Pass live Vreg args explicitly as MultiLabel block parameters so LowIROptimize
                // sees their uses across the cold jump and never DCEs them! Keep Lit atoms inline.
                let coldParams = ResizeArray<Low.VReg>()
                let passAtoms = ResizeArray<Low.Atom>()
                let stubAtoms =
                    argAtoms |> List.map (function
                        | Low.Vreg vr ->
                            let p = fresh ctx (fun id -> Low.VReg.stated id vr.Kind)
                            coldParams.Add p
                            passAtoms.Add(Low.Vreg vr)
                            Low.Vreg p
                        | lit -> lit)
                let stub = lowerTransferStubAtoms ctx siteId stubAtoms
                let coldLabel = sprintf "__guard_fail_cold_%d" ctx.ColdGuardBlocks.Count
                ctx.ColdGuardBlocks.Add(coldLabel, Seq.toList coldParams, stub)
                let failJump =
                    if passAtoms.Count = 0 then Low.Goto coldLabel
                    else Low.GotoArgs(coldLabel, Seq.toList passAtoms)
                let branchClosures = copyKnownClosures ctx.KnownClosures
                pushWithCse ctx cse branchClosures body (fun lowBody ->
                    deliver itemCont (
                        applyFrames
                            (Low.CaseRawBool(condAtom, lowBody, failJump))
                            frames))
            | LHalt v ->
                let atom = lowerValue ctx v
                deliver itemCont (applyFrames (Low.Return(atom)) frames)
            | other ->
                failwithf "Unexpected node in lower: %A" (other.GetType().Name)

    match result with
    | Some low -> low
    | None -> failwith "lower produced no result"

and lowerNonLinear (_ctx: LowerCtx) (_e: LExpr) : Low.Expr =
    failwith "lowerNonLinear is obsolete; use lower"

// ============================================================================
// Entry points
// ============================================================================

/// FuncTable indices to pre-seed before lowering (set before calling lowerProgram)
let mutable preseedIndices: (string * int) list = []

let resetProcessLocalStateForTesting () =
    funcTableBaseAddr <- 0L
    funcTableSymbol <- None
    dynamicFuncBaseSymbol <- None
    funcTableRegister <- fun _ -> 0
    funcTablePatch <- fun _ _ -> ()
    funcTableSetMeta <- fun _ _ -> ()
    heapBaseAddr <- 0L
    LoweringThread.LinearityFuncTableIndices <- System.Collections.Generic.Dictionary<string, int>()
    LoweringThread.FuncUserParamCounts <- System.Collections.Generic.Dictionary<Ident, int>()
    LoweringThread.FuncJsNames <- System.Collections.Generic.Dictionary<Ident, string>()
    LoweringThread.FuncMetas <- System.Collections.Generic.Dictionary<Ident, int64[]>()
    preseedFunctionNames <- []
    allocPermanentString <- fun _ -> 3L
    preseedIndices <- []

/// Lower a linear program to LowIR
let lowerProgramWithBudget
    (budget: LowIROptimize.OptimizationBudget)
    (optimizationContract: ProgramOptimizationContract)
    (prog: LProgram)
    (jsCallConvention: bool)
    (forceOneShotLabels: bool)
    : Low.Program =
    // Reset Linearity funcTable tracking for fresh compilation
    LoweringThread.LinearityFuncTableIndices <- System.Collections.Generic.Dictionary<string, int>()
    // Apply pre-seeded FuncTable indices (for lazy compilation — reuse JsToIR indices)
    // Consumed by the lowering that follows the caller's assignment. Lowerings that
    // were given none (several may run at once on different threads) do not write it.
    let preseed = preseedIndices
    if not preseed.IsEmpty then
        for (name, idx) in preseed do
            LoweringThread.LinearityFuncTableIndices.[name] <- idx
        preseedIndices <- []
    // Build function param count map for function.length support
    LoweringThread.FuncUserParamCounts <- System.Collections.Generic.Dictionary<Ident, int>()
    // Build function name map for function.name support
    LoweringThread.FuncJsNames <- System.Collections.Generic.Dictionary<Ident, string>()
    LoweringThread.FuncMetas <- System.Collections.Generic.Dictionary<Ident, int64[]>()
    let funcThisParams = System.Collections.Generic.Dictionary<Ident, bool>()
    let funcResultKinds = System.Collections.Generic.Dictionary<Ident, ValueKind>()
    let funcEnvParams = System.Collections.Generic.Dictionary<Ident, bool>()
    let directCallFuncs =
        if jsCallConvention then computeDirectCallAbiCandidates prog
        else System.Collections.Generic.HashSet<Ident>()
    let inlineOneShotConts = inlineSingleUseOneShotContsEnabled()
    let explicitFunctionNames = System.Collections.Generic.Dictionary<string, string>()
    let preseedNames = preseedFunctionNames
    if not preseedNames.IsEmpty then
        for (funcLabel, jsName) in preseedNames do
            explicitFunctionNames.[funcLabel] <- jsName
        preseedFunctionNames <- []
    for f in prog.Functions do
        let hasThis, hasEnv = f.Conv.HasThis, f.Conv.HasEnv
        funcThisParams.[f.Name] <- hasThis
        match Ident.kind f.Name with
        | ValueSome kind -> funcResultKinds.[f.Name] <- kind
        | ValueNone -> ()
        funcEnvParams.[f.Name] <- hasEnv
        if containsEnvGetL f.Body && not hasEnv then
            let msg =
                sprintf "[lower-diag] envget-without-env func=%s params=%A hasThis=%b hasEnv=%b"
                    (Ident.toLabel f.Name) (f.Params |> List.map Ident.toLabel) hasThis hasEnv
            if System.Environment.GetEnvironmentVariable("JS_FAIL_ENVGET_WITHOUT_ENV") = "1" then
                failwith msg
            else
                eprintfn "%s" msg
        let fLabel = Ident.toLabel f.Name
        let captureCount =
            match CoreToCFG.CaptureParamCounts.Current.TryGetValue(fLabel) with true, c -> c | _ -> 0
        let userParams = f.Params.Length - (if hasThis then 1 else 0) - (if hasEnv then 1 else 0) - captureCount
        LoweringThread.FuncUserParamCounts.[f.Name] <- userParams
        // Extract JS-visible name: the one the front-end stated on the function's
        // identifier (it survives renaming); otherwise source names keep their name and
        // generated names (compiler-minted idents) have no JS-visible name.
        let jsName =
            match explicitFunctionNames.TryGetValue(fLabel) with
            | true, n -> n
            | false, _ ->
                match Ident.functionName f.Name with
                | ValueSome n -> n
                | ValueNone -> if Ident.isSource f.Name then Ident.name f.Name else ""
        LoweringThread.FuncJsNames.[f.Name] <- jsName
        match Ident.functionMeta f.Name with
        | ValueSome meta -> LoweringThread.FuncMetas.[f.Name] <- meta
        | ValueNone -> ()
    // Shared collection for lifted continuations across all functions
    let liftedConts = ResizeArray<Low.FunDef>()

    let appendColdGuardBlocks (ctx: LowerCtx) (body: Low.Expr) : Low.Expr =
        if ctx.ColdGuardBlocks.Count = 0 then body
        else
            let blocks = ("__guard_entry", [], body) :: Seq.toList ctx.ColdGuardBlocks
            Low.MultiLabel blocks

    let lowerFun (f: LFunDef) : Low.FunDef =
        let fNameLabel = Ident.toLabel f.Name
        let roBoxes, stackBoxes = analyzeNonEscapingBoxes f.Params f.Body
        let stackAggregates = analyzeNonEscapingStackAggregates f.Params f.Body
        let ctx = {
            FuncName = fNameLabel
            Vars = System.Collections.Generic.Dictionary<Ident, Low.VReg>()
            NextVReg = 0
            PendingConts = System.Collections.Generic.Dictionary<Ident, Ident list * LExpr>()
            LoopConts = System.Collections.Generic.Dictionary<Ident, string * Low.VReg list>()
            LoopContsByLabel = System.Collections.Generic.Dictionary<string, string * Low.VReg list>()
            LiftedConts = liftedConts
            ClosureConts = System.Collections.Generic.Dictionary<Ident, int>()
            JsCallConvention = jsCallConvention
            FuncThisParams = funcThisParams
            FuncResultKinds = funcResultKinds
            ResultKind = Ident.kind f.Name
            FuncEnvParams = funcEnvParams
            DirectCallFuncs = directCallFuncs
            WholeProgram = optimizationContract.WholeProgram
            KnownClosures = System.Collections.Generic.Dictionary<Ident, Ident>()
            HasEnvParam = false
            CaptureParamCount = 0
            UninitVRegs = ResizeArray<Low.VReg>()
            CatchHandlerConts = scanCatchHandlers f.Body
            ForceOneShotLabels = forceOneShotLabels
            OneShotCanInline =
                if not forceOneShotLabels && inlineOneShotConts then indexOneShotContinuationUses f.Body
                else System.Collections.Generic.Dictionary<LExpr, bool>(HashIdentity.Reference)
            ReadOnlyBoxes = roBoxes
            ReadOnlyBoxValues = System.Collections.Generic.Dictionary<Ident, Low.Atom>()
            StackBoxes = stackBoxes
            StackAggregates = stackAggregates
            ColdGuardBlocks = ResizeArray<string * Low.VReg list * Low.Expr>()
        }
        let callConvention = ctx.JsCallConvention
        let hasThisParam = callConvention && f.Conv.HasThis
        let hasEnvParam = callConvention && f.Conv.HasEnv
        ctx.HasEnvParam <- hasEnvParam
        let captureCount =
            match CoreToCFG.CaptureParamCounts.Current.TryGetValue(fNameLabel) with
            | true, c -> c
            | false, _ -> 0
        ctx.CaptureParamCount <- captureCount
        // Parameter i is register i (the receiver, when there is one, is register 0: the codegen
        // prologue loads it from [RBP+16], the others from [RBP+32+]). A JS-convention function's
        // parameters are tagged values and the env of a closure-converted one is its closure; the
        // front-end states the others (on the parameter's identifier) or nothing is known.
        let directCallAbi =
            (directCallFuncs.Contains(f.Name)
                || (hasEnvParam && not hasThisParam))
        let paramRegs =
            f.Params |> List.mapi (fun i p ->
                let v =
                    match Ident.kind p with
                    | ValueSome kind -> Low.VReg.stated i kind
                    | ValueNone when f.Conv.HasEnv && i = FunConv.envIndex f.Conv -> Low.VReg.stated i ValueKind.Ref
                    | ValueNone when callConvention && not directCallAbi -> Low.VReg.stated i ValueKind.Value
                    | ValueNone -> unstated ctx (sprintf "parameter %s" (Ident.toLabel p)) i
                ctx.Vars.[p] <- v
                v)
        ctx.NextVReg <- List.length f.Params
        preRegisterHandlerConts ctx f.Body
        let body = lower ctx f.Body
        if Low.recordRegisterNames then
            Low.recordDiagnosticRegisterNames fNameLabel [ for kv in ctx.Vars -> kv.Value.Id, Ident.toLabel kv.Key ]
        { Low.Name = fNameLabel
          Low.Params = paramRegs
          Low.ThisParam = hasThisParam
          Low.EnvParam = hasEnvParam
          Low.DirectCallAbi = directCallAbi
          Low.Body = appendColdGuardBlocks ctx body |> prependUninitInits ctx }

    let mainRoBoxes, mainStackBoxes = analyzeNonEscapingBoxes [] prog.Main
    let mainStackAggregates = analyzeNonEscapingStackAggregates [] prog.Main
    let mainCtx = {
        FuncName = "<main>"
        Vars = System.Collections.Generic.Dictionary<Ident, Low.VReg>()
        NextVReg = 0
        PendingConts = System.Collections.Generic.Dictionary<Ident, Ident list * LExpr>()
        LoopConts = System.Collections.Generic.Dictionary<Ident, string * Low.VReg list>()
        LoopContsByLabel = System.Collections.Generic.Dictionary<string, string * Low.VReg list>()
        LiftedConts = liftedConts
        ClosureConts = System.Collections.Generic.Dictionary<Ident, int>()
        JsCallConvention = jsCallConvention
        FuncThisParams = funcThisParams
        FuncResultKinds = funcResultKinds
        ResultKind = ValueNone
        FuncEnvParams = funcEnvParams
        DirectCallFuncs = directCallFuncs
        WholeProgram = optimizationContract.WholeProgram
        KnownClosures = System.Collections.Generic.Dictionary<Ident, Ident>()
        HasEnvParam = false
        CaptureParamCount = 0
        UninitVRegs = ResizeArray<Low.VReg>()
        CatchHandlerConts = scanCatchHandlers prog.Main
        ForceOneShotLabels = forceOneShotLabels
        OneShotCanInline =
            if not forceOneShotLabels && inlineOneShotConts then indexOneShotContinuationUses prog.Main
            else System.Collections.Generic.Dictionary<LExpr, bool>(HashIdentity.Reference)
        ReadOnlyBoxes = mainRoBoxes
        ReadOnlyBoxValues = System.Collections.Generic.Dictionary<Ident, Low.Atom>()
        StackBoxes = mainStackBoxes
        StackAggregates = mainStackAggregates
        ColdGuardBlocks = ResizeArray<string * Low.VReg list * Low.Expr>()
    }

    let loweredFunctions =
        let totalFuncs = prog.Functions.Length
        if totalFuncs > 200 then
            eprintfn "[lower] lowering %d functions..." totalFuncs
        let sw = System.Diagnostics.Stopwatch.StartNew()
        prog.Functions
        |> List.mapi (fun i f ->
            if totalFuncs > 200 && i > 0 && i % 100 = 0 then
                System.Console.Error.WriteLine("[lower] funcs " + string i + "/" + string totalFuncs + " ("
                    + string sw.ElapsedMilliseconds + "ms)")
            let sfn = System.Diagnostics.Stopwatch.StartNew()
            let result = lowerFun f
            let tfn = sfn.ElapsedMilliseconds
            if tfn > 200L then
                System.Console.Error.WriteLine("[lower-func] '" + (Ident.toLabel f.Name) + "' lowered in "
                    + string tfn + "ms")
            result)
    preRegisterHandlerConts mainCtx prog.Main
    if prog.Functions.Length > 200 then
        // Count main expression size
        let mutable mainSize = 0
        let countStack = System.Collections.Generic.Stack<Linearity.LExpr>()
        countStack.Push(prog.Main)
        while countStack.Count > 0 do
            mainSize <- mainSize + 1
            match countStack.Pop() with
            | Linearity.LLetVal(_, _, body) | Linearity.LLetPrim(_, _, _, body)
            | Linearity.LLetLoad(_, _, _, _, body) | Linearity.LStore(_, _, _, body)
            | Linearity.LLetAllocBox(_, _, body) | Linearity.LLetLoadBox(_, _, body) | Linearity.LStoreBox(_, _, body)
            | Linearity.LLetMakeClosure(_, _, _, body) | Linearity.LLetEnvGet(_, _, _, body)
            | Linearity.LLetJsPropGet(_, _, _, body) | Linearity.LJsPropSet(_, _, _, body)
            | Linearity.LLetJsPropGetDyn(_, _, _, body) | Linearity.LJsPropSetDyn(_, _, _, body)
            | Linearity.LLetJsNewArray(_, _, body)
            | Linearity.LLetFuncAddr(_, _, body) | Linearity.LLetICGet(_, _, _, _, body)
            | Linearity.LGuard(_, _, _, body)
            | Linearity.LCall(_, _, _, body) | Linearity.LCallIndirect(_, _, _, body)
            | Linearity.LJsCall(_, _, _, body) | Linearity.LJsCallIndirect(_, _, _, body)
            | Linearity.LJsClosureCall(_, _, _, body)
            | Linearity.LInternalClosureCall(_, _, _, body) -> countStack.Push(body)
            | Linearity.LLetCont(_, _, _, contBody, body) -> countStack.Push(body); countStack.Push(contBody)
            | Linearity.LIfTaggedBool(_, thn, els)
            | Linearity.LIfRawBool(_, thn, els) -> countStack.Push(thn); countStack.Push(els)
            | Linearity.LTry(body, catches, catchAll) ->
                countStack.Push(body)
                for (_, _, h) in catches do countStack.Push(h)
                match catchAll with Some h -> countStack.Push(h) | None -> ()
            | _ -> ()
        eprintfn "[lower] lowering main (%d nodes, %d lifted conts so far)..." mainSize liftedConts.Count
    let loweredMain = lower mainCtx prog.Main |> appendColdGuardBlocks mainCtx |> prependUninitInits mainCtx

    let allFuncs = loweredFunctions @ (liftedConts |> Seq.toList)
    // Combine original functions with lifted continuations
    let program =
        { Low.Functions = allFuncs
          Low.Main = loweredMain }

    if LowIROptimize.optionsEnabled() then
        let optimized, stats = LowIROptimize.optimizeWithBudget budget optimizationContract program
        if LowIROptimize.traceEnabled() then
            eprintfn "%s" (
                $"[lowir-opt] letAtom={stats.LetAtomsRemoved} litAtom={stats.LiteralBindingsForwarded} alias={stats.AliasBindingsForwarded} "
                + $"prim={stats.PrimitiveBindingsRemoved} cse={stats.PrimitiveCseReuses} ptr={stats.PointerBindingsRemoved} funcAddr={stats.FuncAddrBindingsRemoved} "
                + $"branch={stats.BranchesFolded} cmpBranch={stats.CompareBranchesExposed} labelParams={stats.MultiLabelParamsRemoved} "
                + $"constLabelParams={stats.LabelConstParamsSpecialized} boolLabelParams={stats.LabelBoolParamsSpecialized} "
                + $"jumpLabels={stats.JumpLabelsRemoved} retargetGotos={stats.GotosRetargeted} inlineCalls={stats.DirectCallsInlined} removedFuncs={stats.DirectFunctionsRemoved} "
                + $"smiFieldUpdates={stats.SmiFieldUpdatesFolded} fsharpAggFields={stats.FSharpAggregateFieldsForwarded} fsharpAggLens={stats.FSharpAggregateLengthsForwarded} "
                + $"fsharpArrayUnchecked={stats.FSharpArrayReadsUnchecked} fsharpArrayKnownLen={stats.FSharpArrayReadsKnownLength} deadFsharpAggs={stats.DeadFSharpAggregatesRemoved}")
        optimized
    else
        program

let lowerProgramWithOptimizationContract contract prog jsCallConvention forceOneShotLabels =
    lowerProgramWithBudget LowIROptimize.Full contract prog jsCallConvention forceOneShotLabels

let lowerProgram (prog: LProgram) (jsCallConvention: bool) (forceOneShotLabels: bool) : Low.Program =
    lowerProgramWithOptimizationContract ProgramOptimizationContract.openWorld prog jsCallConvention forceOneShotLabels
