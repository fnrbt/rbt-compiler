module Js.Compile.JsIRToHL

open Js.Compile.JsIR
open Js.IR.Ident
module HL = Js.IR.HighLang

module IterationSlots = Js.QuoteLang.CoroutineLayout.ContextSlot

exception UnsupportedJsIrToHl of string

/// Worker-owned IR is keyed by the function table, not per-script FuncIds.
module internal Feedback =
    open System.Collections.Generic
    let private mode = System.Environment.GetEnvironmentVariable "JS_TIER_INLINE"
    let shareFields = mode = "fields"
    let trace = System.Environment.GetEnvironmentVariable "JS_TIER_TRACE" = "1"
    let mutable enabled = false
    let targets = Dictionary<int,FuncDef>()
    let fields = Dictionary<Expr,int64>(HashIdentity.Reference)
    let captures = Dictionary<Expr,struct (int * int)>(HashIdentity.Reference)
    let sites = Dictionary<Expr,int>(HashIdentity.Reference)
    let snapshot = Dictionary<int,int>()
    type internal ReadIcSlotInfo(addr: int64, hash: int64) =
        member _.Addr = addr
        member _.Hash = hash

    // Thread-safe & leak-free slot sharing for both in-process and worker BaselineV4 -> Tier 2.
    let readSlots = System.Runtime.CompilerServices.ConditionalWeakTable<Expr, ReadIcSlotInfo>()
    let recordReadSlot (expr: Expr) (addr: int64) (hash: int64) =
        readSlots.AddOrUpdate(expr, ReadIcSlotInfo(addr, hash))
    let tryGetReadSlot (expr: Expr) =
        match readSlots.TryGetValue expr with
        | true, info -> ValueSome struct (info.Addr, info.Hash)
        | false, _ -> ValueNone

    let writeSlots = System.Runtime.CompilerServices.ConditionalWeakTable<Expr, ReadIcSlotInfo>()
    let recordWriteSlot (expr: Expr) (addr: int64) (hash: int64) =
        writeSlots.AddOrUpdate(expr, ReadIcSlotInfo(addr, hash))
    let tryGetWriteSlot (expr: Expr) =
        match writeSlots.TryGetValue expr with
        | true, info -> ValueSome struct (info.Addr, info.Hash)
        | false, _ -> ValueNone

    // Compact unmanaged feedback slab for BaselineV4 value-type, array-kind, and call-target profiling.
    [<Literal>]
    let TypeBitSmi = 1uy
    [<Literal>]
    let TypeBitFloat = 2uy
    [<Literal>]
    let TypeBitString = 4uy
    [<Literal>]
    let TypeBitOther = 8uy
    [<Literal>]
    let ArrBitDenseSmall = 1uy
    [<Literal>]
    let ArrBitNonDense = 2uy
    [<Literal>]
    let ArrBitHoleOrUndef = 4uy

    let private feedbackSlabSize = 131072
    let private feedbackSlabLock = obj ()
    let private feedbackSlabPtr = System.Runtime.InteropServices.Marshal.AllocHGlobal(feedbackSlabSize)
    let mutable private feedbackSlabOffset = 0
    do
        System.Span<byte>(feedbackSlabPtr.ToPointer(), feedbackSlabSize).Clear()

    let private clearFeedbackSlab () =
        lock feedbackSlabLock (fun () ->
            if feedbackSlabOffset > 0 then
                System.Span<byte>(feedbackSlabPtr.ToPointer(), min feedbackSlabOffset feedbackSlabSize).Clear()
                feedbackSlabOffset <- 0)

    let allocByteSlot () : int64 =
        lock feedbackSlabLock (fun () ->
            if feedbackSlabOffset + 1 > feedbackSlabSize then 0L
            else
                let addr = int64 (feedbackSlabPtr + nativeint feedbackSlabOffset)
                System.Runtime.InteropServices.Marshal.WriteByte(nativeint addr, 0uy)
                feedbackSlabOffset <- feedbackSlabOffset + 1
                addr)

    let allocInt64Slot () : int64 =
        lock feedbackSlabLock (fun () ->
            let aligned = (feedbackSlabOffset + 7) &&& ~~~7
            if aligned + 8 > feedbackSlabSize then 0L
            else
                let addr = int64 (feedbackSlabPtr + nativeint aligned)
                System.Runtime.InteropServices.Marshal.WriteInt64(nativeint addr, 0L)
                feedbackSlabOffset <- aligned + 8
                addr)

    type private CellAddrBox(addr: int64) =
        member _.Addr = addr

    let private typeSlots = System.Runtime.CompilerServices.ConditionalWeakTable<Expr, CellAddrBox>()
    let private arraySlots = System.Runtime.CompilerServices.ConditionalWeakTable<Expr, CellAddrBox>()
    let private callTargetSlots = System.Runtime.CompilerServices.ConditionalWeakTable<Expr, CellAddrBox>()

    let recordTypeSlot (expr: Expr) (addr: int64) =
        if addr <> 0L then typeSlots.AddOrUpdate(expr, CellAddrBox(addr))
    let tryGetTypeSlot (expr: Expr) : int64 voption =
        match typeSlots.TryGetValue expr with
        | true, box -> ValueSome box.Addr
        | false, _ -> ValueNone

    let recordArraySlot (expr: Expr) (addr: int64) =
        if addr <> 0L then arraySlots.AddOrUpdate(expr, CellAddrBox(addr))
    let tryGetArraySlot (expr: Expr) : int64 voption =
        match arraySlots.TryGetValue expr with
        | true, box -> ValueSome box.Addr
        | false, _ -> ValueNone

    let recordCallTargetSlot (target: Expr) (addr: int64) =
        if addr <> 0L then callTargetSlots.AddOrUpdate(target, CellAddrBox(addr))
    let tryGetCallTarget (target: Expr) : (int * FuncDef) option =
        match callTargetSlots.TryGetValue target with
        | false, _ -> None
        | true, box ->
            let ftIdx = System.Runtime.InteropServices.Marshal.ReadInt64(nativeint box.Addr)
            if ftIdx > 0L then
                match targets.TryGetValue(int ftIdx) with
                | true, fn -> Some (int ftIdx, fn)
                | false, _ -> None
            else None

    let clearReadSlots () =
        readSlots.Clear()
        typeSlots.Clear()
        arraySlots.Clear()
        callTargetSlots.Clear()
        clearFeedbackSlab ()
    let reset supported =
        enabled <- supported && (mode = "calls" || shareFields)
        targets.Clear()
        fields.Clear()
        readSlots.Clear()
        typeSlots.Clear()
        arraySlots.Clear()
        callTargetSlots.Clear()
        clearFeedbackSlab ()
        captures.Clear()
        sites.Clear()
        snapshot.Clear()
    let lookup target =
        match sites.TryGetValue target with
        | true,cell ->
            match snapshot.TryGetValue cell with
            | true,index ->
                match targets.TryGetValue index with
                | true,fn -> Some(index,fn)
                | _ -> None
            | _ -> None
        | _ -> None

let private unsupported fmt =
    Printf.ksprintf (UnsupportedJsIrToHl >> raise) fmt

let private requireJavaScriptHighLang context expr =
    HL.requireJavaScriptSemantics context expr

let private requireJavaScriptHighLangModule context (module': HL.Module) =
    { module' with Main = requireJavaScriptHighLang context module'.Main }

/// A recorded completion of a protected region (`try ... finally`, or the body of a
/// `for...of`): two mutable temps and the list of jumps that leave the region.
/// Kind 0 is a normal completion, 1 a throw, 2 a return, 3+i the i-th recorded jump.
type private CompletionScope = {
    KindVar: Ident
    ValueVar: Ident
    /// Jump statements (`SBreak` / `SContinue`) that leave the region, in the order
    /// first recorded. The dispatch after the finalizer re-issues each from outside.
    Jumps: ResizeArray<Stmt>
    mutable HasReturn: bool
}

/// One entry per HL.Block / HL.Loop enclosing the statement being lowered, innermost
/// first. The position of a frame in the list IS the HL break depth that leaves it,
/// so a break depth is never computed by hand.
type private Frame =
    /// `break` leaves this frame: an unlabeled one when `unlabeled` (loops, switch),
    /// a labeled one when it names one of `labels`.
    | BreakFrame of labels: string list * unlabeled: bool
    /// `continue` leaves this frame: it wraps exactly one iteration's body.
    | ContinueFrame of labels: string list
    /// The block around the protected region of a completion scope. Every exit that
    /// would cross it is recorded in the scope and becomes a break to this frame.
    | GateFrame of CompletionScope

/// A non-throwing way out of the current statement.
type private Exit =
    | ExitReturn of HL.Expr
    | ExitJump of Stmt

// A rewritten JsIR may contain equal but separate receiver DAGs. Cache
// comparisons for this lowering only; never hash/equal an expression by value.
type private ReceiverPair = System.ValueTuple<Expr,Expr>
let private receiverPairs =
    { new System.Collections.Generic.IEqualityComparer<ReceiverPair> with
        member _.Equals(struct (a,b), struct (x,y)) = obj.ReferenceEquals(a,x) && obj.ReferenceEquals(b,y)
        member _.GetHashCode(struct (a,b)) =
            System.HashCode.Combine(System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode a,
                                    System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode b) }

type private LowerCtx = {
    FunctionMentions: System.Collections.Generic.Dictionary<FuncDef,Set<string>>
    ReceiverEquality: System.Collections.Generic.Dictionary<ReceiverPair,bool>
    ScopeNames: Set<string>
    WithScopes: Ident list
    Frames: Frame list
    /// Only an OSR entry can begin partway through enclosing iterations. These
    /// initializer blocks (by identity) run inside their loop's jump targets.
    ResumedIterations: Stmt list
    /// Lexical names of the enclosing functions that are held in a heap cell (see
    /// `capturedNames`): the binding is the cell, the value is its element 0.
    CellNames: Set<string>
    /// Captured BaselineV4 own local environment bindings: name -> (slot, isConst).
    LocalEnvs: Map<string, int * bool>
    /// Captured BaselineV4 parent environment bindings: name -> (depth, slot, isConst).
    ParentEnvs: Map<string, int * int * bool>
    /// Rooted HL local/parameter holding the active BaselineV4 `b4Env` record when LocalEnvs is in scope.
    B4EnvVar: Ident option
    /// Lowering the body of a loop: a `let`/`const` declared here is a fresh binding
    /// on every iteration.
    InLoopBody: bool
    /// At an entry from BaselineV4, a plain JS call passes undefined. A sloppy
    /// callee substitutes the global receiver in its own prologue.
    FromBaseline: bool
    IsStrict: bool
}

type CompileOptions = {
    AllowGlobalConstFold: bool
    PreferBuiltinNamedGet: bool
}

let defaultCompileOptions = {
    AllowGlobalConstFold = true
    PreferBuiltinNamedGet = false
}

let private emptyCtx () = {
    FunctionMentions = System.Collections.Generic.Dictionary<FuncDef,Set<string>>(HashIdentity.Reference)
    ReceiverEquality = System.Collections.Generic.Dictionary<ReceiverPair,bool>(receiverPairs)
    ScopeNames = Set.empty
    WithScopes = []
    Frames = []
    ResumedIterations = []
    CellNames = Set.empty
    LocalEnvs = Map.empty
    ParentEnvs = Map.empty
    B4EnvVar = None
    InLoopBody = false
    FromBaseline = false
    IsStrict = false
}

/// Every identifier of this front-end binds a JS value (a source variable, a temporary, a
/// completion kind or index - small tagged integers -, a function returning one).
let private id name = Ident(name, Source, ValueSome Js.IR.Types.ValueKind.Value)

// Ident.gen does NOT mint fresh idents — it only tags (name, Gen). Two temps
// minted with the same prefix are the SAME ident, and sibling lets of one ident
// alias after linearization (e.g. [ {q:7}, {q:8} ] both reading the second
// object). Every temp in this module must go through `fresh`.
type private ThreadTmpCounter =
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private counter : int
    static member Next () =
        ThreadTmpCounter.counter <- ThreadTmpCounter.counter + 1
        ThreadTmpCounter.counter
    static member Reset () =
        ThreadTmpCounter.counter <- 0

let private fresh prefix =
    genStated (sprintf "%s%d" prefix (ThreadTmpCounter.Next ())) Js.IR.Types.ValueKind.Value

let private freshRawAddr prefix =
    genStated (sprintf "%s%d" prefix (ThreadTmpCounter.Next ())) Js.IR.Types.ValueKind.RawAddr

let private isLexical (ctx: LowerCtx) name = Set.contains name ctx.ScopeNames
let private isLocalEnv (ctx: LowerCtx) name = Map.containsKey name ctx.LocalEnvs
let private isParentEnv (ctx: LowerCtx) name = Map.containsKey name ctx.ParentEnvs
let private isEnvBinding (ctx: LowerCtx) name = isLocalEnv ctx name || isParentEnv ctx name

let private tierEnvBuiltinFactsGate = obj()
let private tierEnvBuiltinFacts =
    [ "baseline_env_slot_get",
      { Js.IR.BuiltinMetadata.packBuiltinFactsOf Js.IR.SemanticDomains.JavaScriptSemantics with
          RootArgs = Js.IR.BuiltinMetadata.RootArgsAt [ 0 ]
          Result = Js.IR.BuiltinMetadata.ResultIsRoot }
      "baseline_env_slot_set",
      { Js.IR.BuiltinMetadata.packBuiltinFactsOf Js.IR.SemanticDomains.JavaScriptSemantics with
          RootArgs = Js.IR.BuiltinMetadata.RootArgsAt [ 0; 3 ]
          Result = Js.IR.BuiltinMetadata.ResultIsRoot }
      "baseline_closure_env",
      { Js.IR.BuiltinMetadata.packBuiltinFactsOf Js.IR.SemanticDomains.JavaScriptSemantics with
          RootArgs = Js.IR.BuiltinMetadata.RootArgsAt []
          Result = Js.IR.BuiltinMetadata.ResultIsRoot }
      "js_object_assign",
      { Js.IR.BuiltinMetadata.packBuiltinFactsOf Js.IR.SemanticDomains.JavaScriptSemantics with
          RootArgs = Js.IR.BuiltinMetadata.RootArgsAt [ 0; 1 ]
          Result = Js.IR.BuiltinMetadata.ResultIsRoot }
      "js_object_get_prototype_static",
      { Js.IR.BuiltinMetadata.packBuiltinFactsOf Js.IR.SemanticDomains.JavaScriptSemantics with
          RootArgs = Js.IR.BuiltinMetadata.RootArgsAt [ 0 ]
          Result = Js.IR.BuiltinMetadata.ResultIsRoot }
      "js_object_set_prototype_static",
      { Js.IR.BuiltinMetadata.packBuiltinFactsOf Js.IR.SemanticDomains.JavaScriptSemantics with
          RootArgs = Js.IR.BuiltinMetadata.RootArgsAt [ 0; 1 ]
          Result = Js.IR.BuiltinMetadata.ResultIsRoot }
      "fn_is_page_function",
      { Js.IR.BuiltinMetadata.packBuiltinFactsOf Js.IR.SemanticDomains.JavaScriptSemantics with
          RootArgs = Js.IR.BuiltinMetadata.RootArgsAt [ 0 ]
          Result = Js.IR.BuiltinMetadata.ResultIsRoot }
      "objGetFunctionByName",
      { Js.IR.BuiltinMetadata.packBuiltinFactsOf Js.IR.SemanticDomains.JavaScriptSemantics with
          RootArgs = Js.IR.BuiltinMetadata.RootArgsAt [ 0; 1 ]
          Result = Js.IR.BuiltinMetadata.ResultIsRoot } ]

let private needsTierBuiltinFacts () =
    Js.IR.BuiltinMetadata.semanticDomain "baseline_env_slot_get" = Js.IR.SemanticDomains.UnknownSemantics
    || Js.IR.BuiltinMetadata.semanticDomain "baseline_env_slot_set" = Js.IR.SemanticDomains.UnknownSemantics
    || Js.IR.BuiltinMetadata.semanticDomain "baseline_closure_env" = Js.IR.SemanticDomains.UnknownSemantics
    || Js.IR.BuiltinMetadata.resultRootKind "js_object_assign" = Js.IR.BuiltinMetadata.ResultRootUnknown
    || Js.IR.BuiltinMetadata.resultRootKind "js_object_get_prototype_static" = Js.IR.BuiltinMetadata.ResultRootUnknown
    || Js.IR.BuiltinMetadata.resultRootKind "js_object_set_prototype_static" = Js.IR.BuiltinMetadata.ResultRootUnknown
    || Js.IR.BuiltinMetadata.resultRootKind "fn_is_page_function" = Js.IR.BuiltinMetadata.ResultRootUnknown
    || Js.IR.BuiltinMetadata.resultRootKind "objGetFunctionByName" = Js.IR.BuiltinMetadata.ResultRootUnknown

/// Ensure BuiltinMetadata classifies baseline_env_slot_get/set, baseline_closure_env,
/// and tiered JS builtins (including when standalone tests invoke JsIRToHL without Js.Program.ensureJitInitialized).
let ensureTierEnvBuiltinFacts () =
    if needsTierBuiltinFacts () then
        lock tierEnvBuiltinFactsGate (fun () ->
            if needsTierBuiltinFacts () then
                let existing = (Js.IR.Backend.current()).BuiltinFacts
                Js.IR.BuiltinMetadata.setPackBuiltinFacts (existing @ tierEnvBuiltinFacts))

/// `call`, a call of a builtin, bound to an identifier stating that it returns a JS value (every
/// builtin this front-end calls does).
let private jsResult (call: HL.Expr) =
    let r = fresh "result"
    HL.Let([r], call, HL.Var r)

let private namedPropGet (ctx: LowerCtx) (node: Expr) (obj: HL.Expr) (name: string) =
    if ctx.FromBaseline then
        match Feedback.tryGetReadSlot node with
        | ValueSome struct (addr, hash) -> HL.ICGet(obj, hash, addr)
        | ValueNone -> HL.JsPropGet(obj, name)
    else
        HL.JsPropGet(obj, name)

let private builtin name args =
    jsResult (HL.javaScriptFrontendBuiltin name args)

/// Comparisons and logical negation already produce a tagged boolean. Keep the
/// test adjacent to its branch so the backend can fuse them.
let rec private producesBoolean = function
    // Saving an operand before an effectful RHS does not change the
    // representation of the result. Keep the binding and its effects.
    | HL.Let(_, _, result) | HL.Seq(_, result) -> producesBoolean result
    | HL.Lit(HL.LBool _) -> true
    | HL.JsOp((Js.IR.Types.JsLt | Js.IR.Types.JsLe | Js.IR.Types.JsGt | Js.IR.Types.JsGe
              | Js.IR.Types.JsEq | Js.IR.Types.JsNe | Js.IR.Types.JsStrictEq | Js.IR.Types.JsStrictNe
              | Js.IR.Types.JsNot), _) -> true
    | _ -> false

let private truthyIf (cond: HL.Expr, thn: HL.Expr, els: HL.Expr) =
    if producesBoolean cond then HL.IfTaggedBool(cond, thn, els)
    else
        // Negation produces a tagged boolean. Swap the edges instead of
        // computing a second negation just to restore polarity.
        HL.IfTaggedBool(jsResult (HL.javaScriptBuiltin "js_not" [cond]), els, thn)

let private globalThis () =
    builtin "load_global_this" []

let private globalRead name = HL.JsPropGet(globalThis (), name)

/// Most method calls already supply an ordinary object. Avoid both abstract
/// equality and the boxing call on that path. The runtime handles every other
/// receiver, including nullish values, forwarded objects and primitives.
///
/// The tag is read without following a forwarding pointer: a forwarding tag fails
/// the test and takes the runtime path. As in the baseline prologue, the low bits
/// alone admit the read, since no JS value is the null reference.
let private sloppyReceiver incoming =
    let raw = HL.Var incoming
    let heapRef =
        HL.Op(Js.IR.Types.ICmp(Js.IR.Types.W32, Js.IR.Types.Eq),
              [HL.Op(Js.IR.Types.IAnd Js.IR.Types.W32, [raw; HL.Const 7L]); HL.Const 0L])
    // The low three bits are zero here, so the mask only clears the high word.
    // It fits a sign-extended byte; a W64 mask of the low word needs a register.
    let offset = HL.Op(Js.IR.Types.IAnd Js.IR.Types.W32, [raw; HL.Const -8L])
    let tag = HL.Load(Js.IR.Types.W8, Js.IR.Types.LoadKind Js.IR.Types.ValueKind.Int,
                      HL.Op(Js.IR.Types.IAdd Js.IR.Types.W64, [offset; HL.HeapBase]))
    let isObject =
        HL.Op(Js.IR.Types.ICmp(Js.IR.Types.W32, Js.IR.Types.Eq),
              [tag; HL.Const Js.IR.Types.HeapTag.Object])
    HL.IfRawBool(
        HL.IfRawBool(heapRef, isObject, HL.Const 0L),
        raw,
        builtin "js_sloppy_this" [raw])

/// A value held in a runtime-context heap slot (the engine's internal intrinsics live
/// there; nothing in a slot is reachable through a page-visible binding). The load is
/// W32, as in QuoteLang's `runtimeContextGet`: the width is what makes the backend
/// treat the result as a GC root (a W64 load is raw bits), and the slot holds the value
/// zero-extended.
let private runtimeContextSlotValue (slot: int64) =
    HL.Load(
        Js.IR.Types.W32,
        Js.IR.Types.LoadKind Js.IR.Types.ValueKind.Value,
        HL.Op(
            Js.IR.Types.IAdd Js.IR.Types.W64,
            [ HL.CtxPtr
              HL.Const(Js.IR.RuntimeContextLayout.RuntimeContextHeapSlotsBase + slot * 8L) ]))

let private throwMissingGlobalReferenceError name =
    builtin "js_throw_missing_global" [HL.Lit(HL.LString(sprintf "%s is not defined" name))]

/// Read a non-lexical global outside `typeof`. Emits a plain `JsPropGet` (seeded
/// to `ICGet` by `HlIcSeed`) and only falls back to `js_in` + `ReferenceError`
/// when the result is `undefined`, so defined globals pay zero extra checks.
let private globalReadChecked name =
    let gId = fresh "globalObj"
    let valId = fresh "globalVal"
    HL.Let(
        [gId],
        globalThis (),
        HL.Let(
            [valId],
            HL.JsPropGet(HL.Var gId, name),
            // Undefined has a unique immediate encoding. Keep the binding
            // live, but don't emit a general string/number equality pipeline.
            HL.IfRawBool(
                HL.Op(Js.IR.Types.ICmp(Js.IR.Types.W32, Js.IR.Types.Eq), [HL.Var valId; HL.Lit HL.LUndefined]),
                HL.IfTaggedBool(
                    builtin "js_in" [HL.Lit(HL.LString name); HL.Var gId],
                    HL.Var valId,
                    throwMissingGlobalReferenceError name),
                HL.Var valId)))

let private withHasName withObj name =
    builtin "js_in" [HL.Lit(HL.LString name); HL.Var withObj]

/// Variables shared with a nested function live in a one-element heap cell.
///
/// The binding of such a name is immutable (it is the cell, made once where the name
/// is bound), every function that mentions the name captures that same cell, and
/// reads and writes go through element 0. A name no nested function mentions is a
/// plain local. So no variable is ever both captured and assigned, and whether a
/// closure sees a later assignment never depends on where the closure was created.
let private cellSlot = HL.Const((0L <<< 3) ||| 1L)
let private isCell (ctx: LowerCtx) name = Set.contains name ctx.CellNames
let private newCell (value: HL.Expr) = HL.JsNewArray [value]

/// Read / assign / bind a lexical name of the current scope chain.
let private readLocal (ctx: LowerCtx) name =
    if isCell ctx name then HL.JsPropGetDyn(HL.Var(id name), cellSlot)
    else HL.Var(id name)

let private writeLocal (ctx: LowerCtx) name (valueExpr: HL.Expr) =
    if isCell ctx name then HL.JsPropSetDyn(HL.Var(id name), cellSlot, valueExpr)
    else HL.Set(id name, valueExpr)

let private bindLocal (ctx: LowerCtx) name (valueExpr: HL.Expr) (body: HL.Expr) =
    HL.Let([id name], (if isCell ctx name then newCell valueExpr else valueExpr), body)

/// Construct tests in lookup order, then surround the fallback from outside
/// in. Both phases create fresh identifiers; a single foldBack would number
/// the probes and the truthiness conversions differently.
let private chooseWith scopes name success fallback =
    let mutable probes = []
    for obj in scopes do
        probes <- (withHasName obj name, success obj) :: probes
    (fallback (), probes)
    ||> List.fold (fun rest (test, found) -> truthyIf(test, found, rest))

/// Compute the absolute address of slot `slot` at `depth` links from `envExpr`
/// (chasing forwarding pointers along each link without allocating or safepointing).
let private b4EnvSlotAddr (envExpr: HL.Expr) (depth: int) (slot: int) : HL.Expr =
    let rec walk d addrExpr =
        if d <= 0 then addrExpr
        else
            let nextEnv =
                HL.Load(
                    Js.IR.Types.W32,
                    Js.IR.Types.LoadKind Js.IR.Types.ValueKind.Value,
                    HL.Op(Js.IR.Types.IAdd Js.IR.Types.W64, [addrExpr; HL.Lit(HL.LInt 4L)]))
            let nextAbs = HL.runtimeBuiltin "heap_abs_from_ref" [nextEnv]
            walk (d - 1) nextAbs
    let rootAbs = HL.runtimeBuiltin "heap_abs_from_ref" [envExpr]
    let targetAbs = walk depth rootAbs
    HL.Op(Js.IR.Types.IAdd Js.IR.Types.W64, [targetAbs; HL.Lit(HL.LInt(8L + int64 slot * 4L))])

/// Read a slot from the rooted `b4Env` heap record with `LoadKind.stated ValueKind.Value`
/// and forwarding chase on any non-null heap reference.
let private readB4EnvSlot (b4EnvVar: Ident) (depth: int) (slot: int) : HL.Expr =
    let valId = fresh "envVal"
    let slotLoad =
        HL.Load(
            Js.IR.Types.W32,
            Js.IR.Types.LoadKind Js.IR.Types.ValueKind.Value,
            b4EnvSlotAddr (HL.Var b4EnvVar) depth slot)
    let isHeapRef =
        HL.Op(
            Js.IR.Types.IAnd Js.IR.Types.W64,
            [ HL.Op(Js.IR.Types.ICmp(Js.IR.Types.W64, Js.IR.Types.Eq),
                  [ HL.Op(Js.IR.Types.IAnd Js.IR.Types.W64, [HL.Var valId; HL.Lit(HL.LInt 7L)]); HL.Lit(HL.LInt 0L) ])
              HL.Op(Js.IR.Types.ICmp(Js.IR.Types.W64, Js.IR.Types.Ne),
                  [ HL.Op(Js.IR.Types.IAnd Js.IR.Types.W64, [HL.Var valId; HL.Lit(HL.LInt 0xFFFFFFFFL)]); HL.Lit(HL.LInt 0L) ]) ])
    let chaseForwarded =
        HL.IfRawBool(
            isHeapRef,
            HL.Set(
                valId,
                HL.runtimeBuiltin "heap_ref_from_abs_ptr" [HL.runtimeBuiltin "heap_abs_from_ref" [HL.Var valId]]),
            HL.Lit HL.LUndefined)
    HL.Let([valId], slotLoad, HL.Seq(chaseForwarded, HL.Var valId))

/// Write `valueExpr` to a slot in the rooted `b4Env` heap record (`Store(W32, ...)`
/// emits the card-marking GC write barrier in LowCodeGen) and return the written value.
let private writeB4EnvSlot (b4EnvVar: Ident) (depth: int) (slot: int) (valueExpr: HL.Expr) : HL.Expr =
    let valId = fresh "envWriteVal"
    let addr = b4EnvSlotAddr (HL.Var b4EnvVar) depth slot
    HL.Let([valId], valueExpr, HL.Seq(HL.Store(Js.IR.Types.W32, addr, HL.Var valId), HL.Var valId))

let private closureParent calleeId =
    let calleeAbs = HL.runtimeBuiltin "heap_abs_from_ref" [HL.Var calleeId]
    HL.Load(
        Js.IR.Types.W32,
        Js.IR.Types.LoadKind Js.IR.Types.ValueKind.Value,
        HL.Op(Js.IR.Types.IAdd Js.IR.Types.W64, [calleeAbs; HL.Lit(HL.LInt 16L)]))

/// Allocate a BaselineV4 `b4Env` heap record `[header][parentEnv][slot 0..slotCount-1]`
/// on call entry and bind it to `b4EnvId` (a rooted `ValueKind.Value` identifier).
let private allocateB4Env (calleeFnExpr: HL.Expr) (slotCount: int) (b4EnvId: Ident) (body: HL.Expr) : HL.Expr =
    let calleeId = fresh "calleeFn"
    let parentEnvId = fresh "parentEnv"
    let addrId = freshRawAddr "b4EnvAddr"
    let objectSlots = 1 + slotCount
    let objectSize = (8 + slotCount * 4 + 7) &&& ~~~7
    let headerBits = 2L ||| (0x43L <<< 8) ||| (int64 objectSlots <<< 16)
    let parentLoad = closureParent calleeId
    let initStores =
        [ yield HL.Store(Js.IR.Types.W32, HL.Var addrId, HL.Lit(HL.LInt headerBits))
          yield HL.Store(
              Js.IR.Types.W32,
              HL.Op(Js.IR.Types.IAdd Js.IR.Types.W64, [HL.Var addrId; HL.Lit(HL.LInt 4L)]),
              HL.Var parentEnvId)
          for i = 0 to slotCount - 1 do
              yield HL.Store(
                  Js.IR.Types.W32,
                  HL.Op(Js.IR.Types.IAdd Js.IR.Types.W64, [HL.Var addrId; HL.Lit(HL.LInt(8L + int64 i * 4L))]),
                  HL.Lit HL.LUndefined) ]
    let makeRef =
        HL.Let(
            [b4EnvId],
            HL.runtimeBuiltin "heap_ref_from_abs_ptr" [HL.Var addrId],
            body)
    HL.Let(
        [calleeId],
        calleeFnExpr,
        HL.Let(
            [parentEnvId],
            parentLoad,
            HL.Let(
                [addrId],
                HL.runtimeBuiltin "AllocBytes" [HL.Lit(HL.LInt(int64 objectSize))],
                HL.seqList (initStores @ [makeRef]))))

let private lowerNameRead (ctx: LowerCtx) name =
    if isLexical ctx name then
        readLocal ctx name
    else
        match Map.tryFind name ctx.LocalEnvs, ctx.B4EnvVar with
        | Some (slot, _), Some b4EnvId ->
            readB4EnvSlot b4EnvId 0 slot
        | Some _, None ->
            unsupported "missing b4Env binding for local env read: %s" name
        | None, _ ->
            match Map.tryFind name ctx.ParentEnvs, ctx.B4EnvVar with
            | Some (depth, slot, _), Some b4EnvId ->
                readB4EnvSlot b4EnvId depth slot
            | Some (depth, slot, _), None ->
                ensureTierEnvBuiltinFacts ()
                builtin "baseline_env_slot_get" [HL.Lit(HL.LInt 0L); HL.Lit(HL.LInt(int64 depth)); HL.Lit(HL.LInt(int64 slot))]
            | None, _ ->
                chooseWith ctx.WithScopes name (fun obj -> HL.JsPropGet(HL.Var obj, name)) (fun () ->
                    if ctx.FromBaseline then globalReadChecked name else globalRead name)

let private lowerNameWriteValue (ctx: LowerCtx) name valueExpr =
    if isLexical ctx name then
        writeLocal ctx name valueExpr
    else
        match Map.tryFind name ctx.LocalEnvs, ctx.B4EnvVar with
        | Some (_, true), _ ->
            unsupported "write to const local binding: %s" name
        | Some (slot, false), Some b4EnvId ->
            writeB4EnvSlot b4EnvId 0 slot valueExpr
        | Some (_, false), None ->
            unsupported "missing b4Env binding for local env write: %s" name
        | None, _ ->
            match Map.tryFind name ctx.ParentEnvs, ctx.B4EnvVar with
            | Some (_, _, true), _ ->
                unsupported "write to const parent binding: %s" name
            | Some (depth, slot, false), Some b4EnvId ->
                writeB4EnvSlot b4EnvId depth slot valueExpr
            | Some (depth, slot, false), None ->
                ensureTierEnvBuiltinFacts ()
                builtin "baseline_env_slot_set" [HL.Lit(HL.LInt 0L); HL.Lit(HL.LInt(int64 depth)); HL.Lit(HL.LInt(int64 slot)); valueExpr]
            | None, _ ->
                chooseWith ctx.WithScopes name (fun obj -> HL.JsPropSet(HL.Var obj, name, valueExpr))
                    (fun () ->
                        if ctx.FromBaseline && ctx.IsStrict then
                            let gId = fresh "globalObj"
                            let valId = fresh "assignVal"
                            HL.Let(
                                [gId],
                                globalThis (),
                                HL.Let(
                                    [valId],
                                    valueExpr,
                                    HL.IfTaggedBool(
                                        builtin "js_in" [HL.Lit(HL.LString name); HL.Var gId],
                                        builtin "baseline_named_set_strict" [HL.Var gId; HL.Lit(HL.LString name); HL.Var valId],
                                        throwMissingGlobalReferenceError name)))
                        else
                            HL.JsPropSet(globalThis (), name, valueExpr))

let private completionNormal = 0
let private completionThrow = 1
let private completionReturn = 2
let private completionJumpBase = 3

/// Completion kinds are stored as small tagged integers, so the temp holding one is
/// an ordinary JS value wherever it lives (register, box, closure).
let private completionKindConst (kind: int) = HL.Const((int64 kind <<< 3) ||| 1L)

let private completionKindIs (scope: CompletionScope) (kind: int) =
    HL.Op(Js.IR.Types.ICmp(Js.IR.Types.W64, Js.IR.Types.Eq), [HL.Var scope.KindVar; completionKindConst kind])

/// The frame a jump statement targets: its index in `frames` (= HL break depth).
let private jumpTargetIndex (frames: Frame list) (jump: Stmt) =
    let find pred = frames |> List.tryFindIndex pred
    match jump with
    | SBreak None -> find (function BreakFrame(_, true) -> true | _ -> false)
    | SBreak(Some label) -> find (function BreakFrame(labels, _) -> List.contains label labels | _ -> false)
    | SContinue None -> find (function ContinueFrame _ -> true | _ -> false)
    | SContinue(Some label) -> find (function ContinueFrame labels -> List.contains label labels | _ -> false)
    | other -> failwithf "jumpTargetIndex: not a jump statement: %A" other

/// A rest parameter: a new array of the arguments the caller passed after the first
/// `fixedCount`, read from the caller-pushed argument area (`js_arg_count` /
/// `js_args_base` count and address the JS arguments only: the receiver and the closure
/// environment are not among them). The area is re-read on every iteration: the backend
/// roots it at every safepoint of a function that reads it, and the array store below can
/// collect. The count and the index are raw integers, the base a raw (stack) address.
let private restParameterArray (fixedCount: int) =
    let n = ThreadTmpCounter.Next ()
    let argc = genStated (sprintf "restArgc%d" n) Js.IR.Types.ValueKind.Int
    let index = genStated (sprintf "restIndex%d" n) Js.IR.Types.ValueKind.Int
    let argsBase = genStated (sprintf "restArgsBase%d" n) Js.IR.Types.ValueKind.RawAddr
    let element = fresh "restElement"
    let array = fresh "restArray"
    let w64 = Js.IR.Types.W64
    let smiOf (raw: HL.Expr) =
        jsResult (HL.Op(Js.IR.Types.IOr w64, [HL.Op(Js.IR.Types.IShl w64, [raw; HL.Const 3L]); HL.Const 1L]))
    let readArgument =
        HL.Let(
            [argsBase],
            HL.javaScriptFrontendBuiltin "js_args_base" [],
            // W32: an argument is a JS value, so what it is bound to is a GC root.
            HL.Load(
                Js.IR.Types.W32,
                Js.IR.Types.LoadKind Js.IR.Types.ValueKind.Value,
                HL.Op(Js.IR.Types.IAdd w64, [HL.Var argsBase; HL.Op(Js.IR.Types.IMul w64, [HL.Var index; HL.Const 8L])])))
    let loop =
        HL.Loop(
            HL.IfRawBool(
                HL.Op(Js.IR.Types.ICmp(w64, Js.IR.Types.Lt), [HL.Var index; HL.Var argc]),
                HL.seqList [
                    HL.Let(
                        [element],
                        readArgument,
                        HL.JsPropSetDyn(
                            HL.Var array,
                            smiOf (HL.Op(Js.IR.Types.ISub w64, [HL.Var index; HL.Const(int64 fixedCount)])),
                            HL.Var element))
                    HL.Set(index, HL.Op(Js.IR.Types.IAdd w64, [HL.Var index; HL.Const 1L]))
                    HL.Continue 0 ],
                HL.Break(0, [])))
    HL.Let(
        [array],
        HL.JsNewArray [],
        HL.Let(
            [argc],
            HL.javaScriptFrontendBuiltin "js_arg_count" [],
            HL.Let([index], HL.Const(int64 fixedCount), HL.seqList [ loop; HL.Var array ])))

let resetProcessLocalStateForTesting () =
    ThreadTmpCounter.Reset ()

/// Suspension (generators, async functions, await) exists on the baseline tier only;
/// this front-end refuses a suspendable function instead of approximating one.
let private unsupportedSuspension (what: string) =
    unsupported "suspendable function on HL tier: unsupported (%s); suspension is baseline-only" what

let private lowerLiteral = function
    | LUndefined -> HL.Lit HL.LUndefined
    | LNull -> HL.Lit HL.LNull
    | LBool true -> HL.Lit(HL.LInt Js.Value.Tagged.Tag.True)
    | LBool false -> HL.Lit(HL.LInt Js.Value.Tagged.Tag.False)
    | LNumber n -> HL.Lit(HL.LFloat n)
    | LString s -> HL.Lit(HL.LString s)
    // The array hole marker (the element value 7).
    | LHole -> HL.Lit(HL.LInt 7L)

let private callThisArg = globalThis ()

/// Keep the value, not an expression that the HL flattener can evaluate after
/// subsequent operands' statements (e.g. `x + (x = 3)`, a computed setter, or the
/// read of `o.x += f()`, which throws for a nullish `o` before `f` runs).
let private withOperand (_ctx: LowerCtx) value next =
    match value with
    | HL.Lit _ -> next value
    | _ ->
        let saved = fresh "operand"
        HL.Let([saved], value, next (HL.Var saved))

let private bindOperands ctx items build =
    if not ctx.FromBaseline then build items else
    let mutable bindings = []
    let operands =
        items |> List.map (function
            | HL.Lit _ as literal -> literal
            | value ->
                let saved = fresh "operand"
                bindings <- (saved, value) :: bindings
                HL.Var saved)
    (build operands, bindings)
    ||> List.fold (fun body (saved, value) -> HL.Let([saved], value, body))

let private arrayOfOperands ctx items =
    bindOperands ctx items HL.JsNewArray

let private emitCallWithArgs ctx calleeId thisId argExprs =
    let argCount = List.length argExprs
    if argCount <= 4 then
        let callBuiltin = sprintf "fn_call%d" argCount
        bindOperands ctx argExprs (fun operands ->
            builtin callBuiltin (HL.Var calleeId :: HL.Var thisId :: operands))
    else
        let argsId = fresh "callArgs"
        HL.Let(
            [argsId],
            arrayOfOperands ctx argExprs,
            builtin "fn_apply" [HL.Var calleeId; HL.Var thisId; HL.Var argsId])


module T = Js.IR.Types

/// Only unconditional own-data reads may extend the guard. Conditional
/// paths can reuse its bindings until an operation might run user code.
type private FieldScope = Extend | Reuse | Killed

/// Inline a bounded JsIR region. Parameters and initialized locals
/// reference caller operands or fresh lets, never the caller's lexical scope.
/// A failed speculation calls the saved target with the saved operands.
let private trialMethod binary ctx target calleeId thisId args =
    // Approximate native bytes, shared across nested inlines. Reserve the
    // guard and miss call even for a trivial body. IC probes, arithmetic
    // slow paths and branches dominate; local aliases are usually free.
    let mutable remaining = 1792
    let charge bytes = remaining <- remaining - bytes
    let rec emit depth target calleeId thisId args =
        let fallback () = emitCallWithArgs ctx calleeId thisId args
        match Feedback.lookup target with
        | Some(index,fn) when depth < 2 && fn.Kind = Ordinary && not fn.IsArrow && fn.RestParameter.IsNone
                              && fn.Parameters.Length = args.Length && args.Length <= 1 ->
            let receiver = HL.Var thisId
            let savedCost = remaining
            charge 240
            let mutable calls = 0
            let mutable scope = if Feedback.shareFields then Extend else Killed
            let mutable fields = []
            let mutable parent = None
            let restrict () =
                if scope = Extend then scope <- Reuse
            let (|GuardedField|_|) node =
                match node with
                | ERead(EThis,Named key,false) when scope <> Killed ->
                    match fields |> List.tryFind (fun (name,_,_) -> name = key) with
                    | Some(_,value,_) -> Some value
                    | None when scope = Extend ->
                        match Feedback.fields.TryGetValue node with
                        | true,slot ->
                            // Cap the guard at two probes, not two uses.
                            if not fields.IsEmpty then restrict ()
                            charge (if fields.IsEmpty then 48 else 100)
                            let value = fresh "inlineField"
                            fields <- (key,value,slot) :: fields
                            Some value
                        | _ -> None
                    | None -> None
                | _ -> None
            let rec expr env node =
                if remaining < 0 then None else
                match node with
                | EThis -> Some receiver
                | EVar name ->
                    match Map.tryFind name env with
                    | Some _ as value -> value
                    | None ->
                        match Feedback.captures.TryGetValue node with
                        | true, struct (hops,slot) ->
                            // Only the parent pointer is invariant. A getter or
                            // coercion between two reads can change the cell.
                            charge (100 + 24 * hops)
                            let envId =
                                match parent with
                                | Some id -> id
                                | None ->
                                    let id = fresh "inlineParent"
                                    parent <- Some id
                                    id
                            Some(readB4EnvSlot envId hops slot)
                        | _ -> None
                | ELiteral LHole -> None
                | ELiteral lit -> Some(lowerLiteral lit)
                | GuardedField value -> Some(HL.Var value)
                | ERead(baseObj,key,false) ->
                    charge (match key with Computed _ -> 220 | _ -> 144)
                    expr env baseObj |> Option.bind (fun obj ->
                        scope <- Killed
                        match key with
                        | Named name -> Some(namedPropGet ctx node obj name)
                        | Computed k -> expr env k |> Option.map (fun key -> withOperand ctx obj (fun v -> HL.JsPropGetDyn(v,key)))
                        | Private _ -> None)
                | EBinary(op,a,b) ->
                    charge 180
                    expr env a |> Option.bind (fun l ->
                        match op with
                        | Js.Lang.Ast.And | Js.Lang.Ast.Or | Js.Lang.Ast.NullCoalesce -> restrict ()
                        | _ -> ()
                        expr env b |> Option.map (fun r ->
                            // Truthiness and strict comparisons never coerce objects.
                            match op with
                            | Js.Lang.Ast.And | Js.Lang.Ast.Or | Js.Lang.Ast.NullCoalesce
                            | Js.Lang.Ast.StrictEq | Js.Lang.Ast.StrictNe -> ()
                            | _ -> scope <- Killed
                            withOperand ctx l (fun v -> binary op v r)))
                | EConditional(test,t,f) -> branch env test (fun () -> expr env t) (fun () -> expr env f)
                | ECall((ERead(obj,Named name,false) as nested),Some r,operands,Method,false)
                    when calls = 0 && depth = 0 && System.Object.ReferenceEquals(obj,r) ->
                    calls <- calls + 1
                    charge 144
                    expr env obj |> Option.bind (fun value ->
                        scope <- Killed
                        let arguments =
                            match operands with
                            | [] -> Some []
                            | [arg] -> expr env arg |> Option.map List.singleton
                            | _ -> None
                        arguments |> Option.map (fun values ->
                            let recv,callee = fresh "nestedReceiver",fresh "nestedCallee"
                            let call = bindOperands ctx values (emit (depth+1) nested callee recv)
                            HL.Let([recv],value,HL.Let([callee],namedPropGet ctx nested (HL.Var recv) name,call))))
                | _ -> None
            and branch env test thn els =
                charge 100
                expr env test |> Option.bind (fun cond ->
                    // Both arms inherit the test's facts. A fact survives
                    // the join only when neither path invalidated it.
                    restrict ()
                    let inherited = scope
                    thn () |> Option.bind (fun t ->
                        let afterTrue = scope
                        scope <- inherited
                        els () |> Option.map (fun f ->
                            if afterTrue = Killed then scope <- Killed
                            truthyIf(cond,t,f))))
            let rec body env statements =
                match statements with
                | [SReturn(Some value)] -> expr env value
                | SVarDecl [{Name=n;Value=Some init}] :: rest when not (Map.containsKey n env) ->
                    charge 16
                    expr env init |> Option.bind (fun value ->
                        let local = fresh "inlineLocal"
                        body (Map.add n (HL.Var local) env) rest |> Option.map (fun tail -> HL.Let([local],value,tail)))
                | [SIf(test,t,Some f)] -> branch env test (fun () -> body env t) (fun () -> body env f)
                | SIf(test,[SReturn(Some value)],None) :: rest ->
                    branch env test (fun () -> expr env value) (fun () -> body env rest)
                | _ -> None
            match body (Map.ofList (List.zip fn.Parameters args)) fn.Body with
            | Some hot when remaining >= 0 ->
                // The guard proves function identity by table index, not by
                // closure instance. Use the actual callee's rooted environment.
                let hot =
                    match parent with
                    | None -> hot
                    | Some id -> HL.Let([id], closureParent calleeId, hot)
                if Feedback.trace then System.Console.Error.WriteLine($"[inline] id={fn.FuncId} index={index} depth={depth}")
                let operands = [HL.Var calleeId;receiver;HL.Const (int64 index * 8L + 1L)]
                // A miss must perform the normal JS call, but does not need
                // another speculative call dispatch at every guard.
                let fallback () =
                    builtin (if args.IsEmpty then "tier_miss0" else "tier_miss1") (HL.Var calleeId :: receiver :: args)
                let hit value = HL.Op(T.ICmp(T.W32,T.Ne),[HL.Var value;HL.Const 7L])
                let rec reads previous = function
                    | [] -> HL.IfRawBool(hit previous,hot,fallback ())
                    | (_,value,slot) :: rest ->
                        // Thread the miss sentinel through the probe, not a
                        // control-flow join. No user code or GC between reads.
                        let read = HL.javaScriptBuiltin "tier_next_field" [HL.Var previous;receiver;HL.Const slot]
                        HL.Let([value],read,reads value rest)
                match List.rev fields with
                | (_,value,slot) :: more ->
                    let read = HL.javaScriptBuiltin "tier_guard_field" (operands @ [HL.Const slot])
                    HL.Let([value],read,reads value more)
                | [] ->
                    let flag = genStated (sprintf "inlineGuard%d" (ThreadTmpCounter.Next())) T.ValueKind.Int
                    let guard = HL.Let([flag],HL.javaScriptBuiltin "tier_guard_call" operands,HL.Var flag)
                    HL.IfRawBool(guard,hot,fallback ())
            | _ ->
                remaining <- savedCost
                charge 160
                fallback ()
        | _ ->
            charge 160
            fallback ()
    if not Feedback.enabled || not ctx.FromBaseline then emitCallWithArgs ctx calleeId thisId args
    else bindOperands ctx args (emit 0 target calleeId thisId)

/// Every name mentioned (read, assigned, declared) anywhere in `stmts`, nested
/// function bodies included. Total over the JsIR: there is no wildcard arm, so a new
/// node kind cannot be silently skipped.
let private collectMentions stmts visitFunction =
    let mutable names = Set.empty
    let add n = names <- Set.add n names
    Walk.run (Walk.body stmts) (fun push node ->
        match node with
        | Walk.Function fn ->
            if visitFunction fn then
                List.iter add fn.Parameters; Option.iter add fn.RestParameter
                Walk.body fn.Body push
        | _ ->
            match node with
            | Walk.VariableRead name | Walk.Statement(SFunctionDecl(name, _)) -> add name
            | Walk.Declaration d -> add d.Name
            | Walk.Catch c -> Option.iter add c.Binding
            | _ -> ()
            Walk.children push node
        true) |> ignore
    names

let private mentionedNames stmts = collectMentions stmts (fun _ -> true)

/// A function's transitive mention set is also needed by every enclosing
/// function. Compute it once in postorder, even when all cache entries are
/// initially cold. Shadowing does not subtract names in this analysis.
let private capturedNames ctx body =
    let roots = Traversal.collectChildFunctions body
    if roots.IsEmpty then Set.empty else
    let cache = ctx.FunctionMentions
    let pending = System.Collections.Generic.Stack<Choice<FuncDef, FuncDef * Set<string> * ResizeArray<FuncDef>>>()
    for fn in roots do pending.Push(Choice1Of2 fn)
    while pending.Count > 0 do
        match pending.Pop() with
        | Choice1Of2 fn when not (cache.ContainsKey fn) ->
            let nested = ResizeArray<FuncDef>()
            let direct = collectMentions fn.Body (fun child -> nested.Add child; false)
            let locals = List.fold (fun names n -> Set.add n names) direct fn.Parameters
            let names = match fn.RestParameter with Some n -> Set.add n locals | None -> locals
            if nested.Count = 0 then cache.[fn] <- names else
            pending.Push(Choice2Of2(fn,names,nested))
            for child in nested do pending.Push(Choice1Of2 child)
        | Choice1Of2 _ -> ()
        | Choice2Of2(fn,names,nested) ->
            let mutable result = names
            for child in nested do result <- Set.union result cache.[child]
            cache.[fn] <- result
    roots |> List.fold (fun names child -> Set.union names cache.[child]) Set.empty

/// Function declarations directly in a function (or program) body are initialized
/// before any other statement of that body runs.
let private hoistFunctionDeclarations (body: Stmt list) =
    let decls, others = body |> List.partition (function SFunctionDecl _ -> true | _ -> false)
    decls @ others

/// Each visit and each delivery returns to this pass's own driver. In
/// particular a chain of completed binds cannot call its parents recursively.
type private LowerStep = Finished | Next of (unit -> LowerStep)
type private Lowering<'a> = Lowering of (('a -> LowerStep) -> LowerStep)
let private startLower (Lowering f) k = f k

type private LowerBuilder() =
    member _.Return value = Lowering (fun k -> k value)
    member _.ReturnFrom(work: Lowering<'a>) = work
    member _.Delay f = Lowering (fun k -> Next(fun () -> startLower (f()) k))
    member _.Bind(work, next) =
        Lowering (fun k -> startLower work (fun value -> Next(fun () -> startLower (next value) k)))
    member _.Zero() = Lowering (fun k -> k ())
    member this.Combine(first, second) = this.Bind(first, fun () -> second)

let private lower = LowerBuilder()
let private runLower work =
    let mutable result = Unchecked.defaultof<_>
    let mutable step = startLower work (fun value -> result <- value; Finished)
    let mutable running = true
    while running do
        match step with
        | Next next -> step <- next()
        | Finished -> running <- false
    result

let rec private foldLower f acc xs = lower {
    match xs with
    | [] -> return acc
    | x :: rest ->
        let! acc = f acc x
        return! foldLower f acc rest
}

let private mapLower f items = lower {
    let! rev = foldLower (fun acc x -> lower {
        let! value = f x
        return value :: acc }) [] items
    return List.rev rev
}

let private optLower f = function
    | Some v -> f v
    | None -> lower.Return(HL.Lit HL.LUndefined)

// Allocate the temporary before visiting the next operand. Wrapping the
// finished operation is independent of the number of children below it.
let private saveOperand (_ctx: LowerCtx) value =
    match value with
    | HL.Lit _ -> value, (fun body -> body)
    | _ ->
        let temp = fresh "operand"
        HL.Var temp, (fun body -> HL.Let([temp], value, body))

/// The JsIR API also accepts a separately built receiver equal to the read's
/// base. Compare structurally, without asking generated equality to descend
/// through an arbitrary operand, function, or statement tree.
let private sameReceiver (facts: System.Collections.Generic.Dictionary<ReceiverPair,bool>) left right =
    let root = struct (left,right)
    match facts.TryGetValue root with
    | true, same -> same
    | _ ->
        let work = System.Collections.Generic.Stack<struct (Walk.Node * Walk.Node)>()
        let mutable equal = true
        let pair a b = work.Push(struct (a,b))
        let visited = System.Collections.Generic.HashSet<ReceiverPair>(receiverPairs)
        let expr a b =
            let p = struct (a,b)
            match facts.TryGetValue p with
            | true, same -> equal <- equal && same
            | _ when visited.Add p -> pair (Walk.Expression a) (Walk.Expression b)
            | _ -> ()
        let stmt a b = pair (Walk.Statement a) (Walk.Statement b)
        let key a b = pair (Walk.Key a) (Walk.Key b)
        let fn a b = pair (Walk.Function a) (Walk.Function b)
        let optional f a b =
            if equal then
                match a,b with Some x,Some y -> f x y | None,None -> () | _ -> equal <- false
        let many f xs ys =
            let mutable xs, ys = xs, ys
            while equal && not (List.isEmpty xs) && not (List.isEmpty ys) do
                f xs.Head ys.Head
                xs <- xs.Tail; ys <- ys.Tail
            equal <- equal && xs.IsEmpty && ys.IsEmpty
        expr left right
        while equal && work.Count > 0 do
            let struct (left,right) = work.Pop()
            match left,right with
            | Walk.Expression a, Walk.Expression b ->
                match a,b with
                | ELiteral x, ELiteral y -> equal <- x = y
                | EVar x,EVar y -> equal <- x = y
                | EThis,EThis | EGlobalThis,EGlobalThis -> ()
                | EIntrinsic x,EIntrinsic y -> equal <- x = y
                | EArray x,EArray y | ESequence x,ESequence y -> many expr x y
                | EObject x,EObject y -> many (fun (k,v) (l,w) -> key k l; expr v w) x y
                | EFunction x,EFunction y -> fn x y
                | ERead(x,k,o),ERead(y,l,p) -> equal <- o = p; expr x y; key k l
                | EDelete(x,k),EDelete(y,l) -> expr x y; key k l
                | EWrite(x,k,v,s),EWrite(y,l,w,t) -> equal <- s = t; expr x y; key k l; expr v w
                | ECall(x,r,vs,k,o),ECall(y,s,ws,l,p) ->
                    equal <- k = l && o = p; expr x y; optional expr r s; many expr vs ws
                | EBuiltinCall(x,vs),EBuiltinCall(y,ws) -> equal <- x = y; many expr vs ws
                | EAwait(i,x),EAwait(j,y) | EYieldStar(i,x),EYieldStar(j,y) -> equal <- i = j; expr x y
                | EYield(i,x),EYield(j,y) -> equal <- i = j; optional expr x y
                | EUnary(i,x),EUnary(j,y) -> equal <- i = j; expr x y
                | EBinary(i,x,u),EBinary(j,y,v) -> equal <- i = j; expr x y; expr u v
                | EAssign(x,u),EAssign(y,v) -> expr x y; expr u v
                | EConditional(c,t,f),EConditional(d,u,g) -> expr c d; expr t u; expr f g
                | _ -> equal <- false
            | Walk.Key(Computed x),Walk.Key(Computed y) -> expr x y
            | Walk.Key(Named x),Walk.Key(Named y) -> equal <- x = y
            | Walk.Key(Private x),Walk.Key(Private y) -> equal <- x = y
            | Walk.Function x, Walk.Function y ->
                // Erase recursive fields before comparing the flat source metadata.
                equal <- { x with Parameters = []; Body = [] } = { y with Parameters = []; Body = [] }
                many (fun a b -> equal <- a = b) x.Parameters y.Parameters
                many stmt x.Body y.Body
            | Walk.Statement a,Walk.Statement b ->
                match a,b with
                | SExpr x,SExpr y | SThrow x,SThrow y | SExportDefault x,SExportDefault y -> expr x y
                | SBlock x,SBlock y -> many stmt x y
                | SLabel(n,x),SLabel(m,y) -> equal <- n = m; many stmt x y
                | SWith(e,x),SWith(f,y) -> expr e f; many stmt x y
                | SBreak n,SBreak m | SContinue n,SContinue m -> equal <- n = m
                | SVarDecl x,SVarDecl y ->
                    many (fun (a: VarInit) (b: VarInit) ->
                        equal <- a.Kind = b.Kind && a.Name = b.Name
                        optional expr a.Value b.Value) x y
                | SFunctionDecl(n,x),SFunctionDecl(m,y) -> equal <- n = m; fn x y
                | SReturn x,SReturn y -> optional expr x y
                | SDeferredBody(_,x),SDeferredBody(_,y) -> equal <- obj.ReferenceEquals(x,y)
                | SIf(c,t,f),SIf(d,u,g) -> expr c d; many stmt t u; optional (many stmt) f g
                | STry(x,c,f),STry(y,d,g) ->
                    many stmt x y
                    optional (fun (a: CatchClause) b -> equal <- a.Binding = b.Binding; many stmt a.Body b.Body) c d
                    optional (many stmt) f g
                | SSwitch(e,c),SSwitch(f,d) ->
                    expr e f
                    many (fun (a: SwitchCase) b -> optional expr a.Test b.Test; many stmt a.Body b.Body) c d
                | SLoop(i,k,a,b,c,ss),SLoop(j,l,d,e,f,ts) ->
                    equal <- i = j && k = l
                    optional stmt a d; optional expr b e; optional expr c f; many stmt ss ts
                | SExportNamed xs,SExportNamed ys -> many (fun a b -> equal <- a = b) xs ys
                | _ -> equal <- false
            | _ -> equal <- false
        if equal then
            for p in visited do facts.[p] <- true
        else facts.[root] <- false
        equal

/// The function's own body reads `this` (an arrow's `this` is an alias the
/// enclosing function binds, so nested functions are not entered).
let private readsOwnReceiver body =
    let mutable reads = false
    Walk.run (Walk.body body) (fun push node ->
        match node with
        | Walk.Expression EThis -> reads <- true
        | Walk.Expression(EFunction _) | Walk.Statement(SFunctionDecl _) -> ()
        | _ -> Walk.children push node
        true) |> ignore
    reads

/// A directly invoked literal has one use. Only splice a single return
/// expression closed over its parameters: no implicit receiver, environment,
/// function identity, nested control transfers or arguments-object prologue.
let private tryClosedLeaf (fn: FuncDef) =
    match fn.Body with
    | [SReturn(Some value)] ->
        let parameters = Set.ofList fn.Parameters
        let rec closed depth expr =
            depth > 0 &&
            match expr with
            | ELiteral _ -> true
            | EVar name -> Set.contains name parameters
            | EUnary(_, x) | ERead(x, Named _, false) -> closed (depth - 1) x
            | EBinary(_, x, y) -> closed (depth - 1) x && closed (depth - 1) y
            | _ -> false
        if parameters.Count = fn.Parameters.Length && closed 8 value then Some(parameters, value)
        else None
    | _ -> None

let rec private lowerExpr (ctx: LowerCtx) (expr: Expr) : Lowering<HL.Expr> = lower {
    match expr with
    | ELiteral lit -> return lowerLiteral lit
    | EVar name -> return lowerNameRead ctx name
    | EThis -> return HL.Var(id "this")
    | EGlobalThis -> return globalThis ()
    | EIntrinsic intrinsic -> return runtimeContextSlotValue (intrinsicSlot intrinsic)
    | EObject props ->
        let objId = fresh "obj"
        let obj = HL.Var objId
        let! writes = props |> mapLower (fun (k,v) -> lower {
            match k with
            | Computed key ->
                let! k = lowerExpr ctx key
                let k, wrapKey = saveOperand ctx k
                let! value = lowerExpr ctx v
                return wrapKey (withOperand ctx value (fun value -> HL.JsPropSetDyn(obj,k,value)))
            | _ ->
                let! value = lowerExpr ctx v
                match k with
                // A literal's member is defined (CreateDataPropertyOrThrow), never set:
                // a setter or a read-only property up the prototype chain plays no part.
                | Named name -> return withOperand ctx value (fun value -> builtin "obj_define_own_data_by_name" [obj; HL.Lit(HL.LString name); value])
                | Private pid -> return withOperand ctx value (fun value -> HL.JsPropSetDyn(obj,HL.Lit(HL.LFloat(float pid)),value))
                | Computed _ -> return failwith "computed key handled above" })
        // An object literal's [[Prototype]] is %Object.prototype% (the context's, not a
        // read of the global `Object`, which a page may replace).
        return HL.Let([objId], HL.javaScriptFrontendBuiltin "obj_create_default" [HL.Lit HL.LUndefined], HL.seqList (writes @ [obj]))
    | EArray items ->
        let! values = mapLower (lowerExpr ctx) items
        return arrayOfOperands ctx values
    | EFunction fn -> return! lowerFuncDef ctx fn
    | ERead(baseExpr, key, _) ->
        let! obj = lowerExpr ctx baseExpr
        match key with
        | Named name -> return namedPropGet ctx expr obj name
        | Private pid -> return HL.JsPropGetDyn(obj,HL.Lit(HL.LFloat(float pid)))
        | Computed k ->
            let obj, wrap = saveOperand ctx obj
            let! value = lowerExpr ctx k
            return wrap (HL.JsPropGetDyn(obj,value))
    | EWrite(baseExpr, key, value, isStrict) ->
        let! obj = lowerExpr ctx baseExpr
        match key with
        | Private pid ->
            let! v = lowerExpr ctx value
            return HL.JsPropSetDyn(obj,HL.Lit(HL.LFloat(float pid)),v)
        | Named name ->
            let obj, wrap = saveOperand ctx obj
            let! v = lowerExpr ctx value
            // Strict code: fast IC hits writable own properties and falls back to
            // baseline_named_set_strict on non-writable/non-extensible/Proxy targets.
            let store v =
                if isStrict then builtin "baseline_named_set_strict" [obj; HL.Lit(HL.LString name); v]
                else HL.JsPropSet(obj,name,v)
            return wrap (withOperand ctx v store)
        | Computed k ->
            let obj, wrapObj = saveOperand ctx obj
            let! k = lowerExpr ctx k
            let k, wrapKey = saveOperand ctx k
            let! v = lowerExpr ctx value
            let store v =
                if isStrict then builtin "obj_set_by_val_strict" [obj; k; v]
                else HL.JsPropSetDyn(obj,k,v)
            return wrapObj (wrapKey (withOperand ctx v store))
    | EDelete(baseExpr, key) ->
        let! obj = lowerExpr ctx baseExpr
        // `delete` of a property of undefined / null is a TypeError (ToObject of the
        // base), as on the baseline tier; a read of the nullish base throws it.
        let requireObject (obj: HL.Expr) deletion =
            HL.IfTaggedBool(
                HL.JsOp(Js.IR.Types.JsEq, [obj; HL.Lit HL.LNull]),
                HL.JsPropGet(obj, "delete"),
                deletion)
        match key with
        // [[Delete]] as the baseline tier does it (configurability, global var records).
        | Named name ->
            let obj, wrap = saveOperand ctx obj
            return wrap (requireObject obj (builtin "reflect_delete_property" [obj;HL.Lit(HL.LString name)]))
        // `delete o.#x` is a SyntaxError and private names never reach a tier (JsAstToJsIR).
        | Private _ -> return invalidOp "JsIRToHL: delete of a private name"
        | Computed k ->
            let obj, wrap = saveOperand ctx obj
            let! k = lowerExpr ctx k
            let k, wrapKey = saveOperand ctx k
            return wrap (wrapKey (requireObject obj (builtin "reflect_delete_property" [obj;k])))
    | ECall(target, receiver, args, kind, _) -> return! lowerCall ctx target receiver args kind
    | EBuiltinCall(name,args) ->
        let! args = mapLower (lowerExpr ctx) args
        return builtin name args
    | EAwait _ -> return unsupportedSuspension "await"
    | EYield _ -> return unsupportedSuspension "yield"
    | EYieldStar _ -> return unsupportedSuspension "yield*"
    | EUnary(op,e) -> return! lowerUnary ctx op e
    | EBinary(op,a,b) -> return! lowerBinary ctx op a b
    | EConditional(c,t,f) ->
        let! c = lowerExpr ctx c
        let! t = lowerExpr ctx t
        let! f = lowerExpr ctx f
        return truthyIf(c,t,f)
    | EAssign(lhs,rhs) ->
        let temp = fresh "assign"
        let! value = lowerExpr ctx rhs
        let! assignment = lowerAssignTargetValue ctx lhs (HL.Var temp)
        return HL.Let([temp],value,assignment)
    | ESequence items ->
        let! values = mapLower (lowerExpr ctx) items
        return HL.seqList values
}



and private lowerAssignTargetValue ctx lhs valueExpr = lower {
    match lhs with
    | EVar name ->
        return lowerNameWriteValue ctx name valueExpr
    | ERead(baseExpr, Named name, _) ->
        let objTmp = fresh "assignObj"
        let! obj = lowerExpr ctx baseExpr
        return HL.Let([objTmp], obj, HL.JsPropSet(HL.Var objTmp, name, valueExpr))
    | ERead(baseExpr, Computed key, _) ->
        let objTmp = fresh "assignObj"
        let keyTmp = fresh "assignKey"
        let! obj = lowerExpr ctx baseExpr
        let! k = lowerExpr ctx key
        return HL.Let(
            [objTmp], obj,
            HL.Let([keyTmp], k, HL.JsPropSetDyn(HL.Var objTmp, HL.Var keyTmp, valueExpr)))
    | ERead(baseExpr, Private pid, _) ->
        let objTmp = fresh "assignObj"
        let! obj = lowerExpr ctx baseExpr
        return HL.Let(
            [objTmp], obj,
            HL.JsPropSetDyn(HL.Var objTmp, HL.Lit(HL.LFloat(float pid)), valueExpr))
    | _ ->
        return unsupported "unsupported assignment target in JsIR->HL: %A" lhs
}

and private lowerCall ctx target thisArg args kind = lower {
    let! argExprs = args |> mapLower (lowerExpr ctx)
    match kind, target, thisArg with
    | CallKind.Plain, EFunction fn, None
        when ctx.FromBaseline && fn.Kind = Ordinary && fn.Name.IsNone && fn.CalleeBinding.IsNone
             && fn.RestParameter.IsNone && fn.Parameters.Length = args.Length ->
        let fn = materializeFunction fn
        match tryClosedLeaf fn with
        | Some(parameters, value) ->
            let leafCtx = { ctx with ScopeNames = parameters; CellNames = Set.empty; IsStrict = fn.IsStrict }
            let! result = lowerExpr leafCtx value
            // Snapshot every argument in caller scope before introducing any
            // parameter, including when a parameter shadows a caller binding.
            return bindOperands ctx argExprs (fun operands ->
                List.foldBack2 (fun name arg body -> HL.Let([id name], arg, body)) fn.Parameters operands result)
        | None ->
            // An anonymous literal has a fresh binder, so extending its scope
            // over the arguments cannot capture any caller variable. Closure
            // conversion supplies the environment when the body needs one.
            let! callee = lowerFuncDef ctx fn
            match callee with
            | HL.LetRec(bindings, HL.Var name) ->
                return HL.LetRec(bindings, bindOperands ctx argExprs (fun operands ->
                    HL.JsCall(HL.Var name, HL.Lit HL.LUndefined :: operands)))
            | _ -> return invalidOp "expected function binding"
    | CallKind.Construct, _, _ ->
        let ctorTmp = fresh "ctor"
        let argsTmp = fresh "ctorArgs"
        let! ctorExpr = lowerExpr ctx target
        return HL.Let(
            [ctorTmp],
            ctorExpr,
                HL.Let(
                    [argsTmp],
                    arrayOfOperands ctx argExprs,
                    builtin "js_construct_apply" [HL.Var ctorTmp; HL.Var argsTmp; HL.Lit HL.LUndefined]))
    | CallKind.Method, ERead(baseExpr, key, _), thisArg when Option.forall (sameReceiver ctx.ReceiverEquality baseExpr) thisArg ->
        // `base.key(args)`: the receiver is evaluated ONCE, then the key, then the
        // property is read from that receiver, then the arguments.
        let thisId = fresh "thisArg"
        let calleeId = fresh "callee"
        let! calleeExpr =
            match key with
            | Named name -> lower.Return(namedPropGet ctx target (HL.Var thisId) name)
            | Computed keyExpr -> lower {
                let! k = lowerExpr ctx keyExpr
                return HL.JsPropGetDyn(HL.Var thisId,k) }
            | Private pid -> lower.Return(HL.JsPropGetDyn(HL.Var thisId, HL.Lit(HL.LFloat(float pid))))
        let! obj = lowerExpr ctx baseExpr
        return HL.Let(
            [thisId], obj,
            HL.Let(
                [calleeId],
                calleeExpr,
                trialMethod lowerBinaryValues ctx target calleeId thisId argExprs))
    | _ ->
        let calleeId = fresh "callee"
        let thisId = fresh "thisArg"
        let effectiveThisArg =
            match kind, target, thisArg with
            | CallKind.Method, ERead(baseExpr, _, _), None -> Some baseExpr
            | _ -> thisArg
        let! calleeExpr = lowerExpr ctx target
        let! thisExpr =
            match kind, effectiveThisArg with
            | CallKind.Method, Some thisExpr -> lowerExpr ctx thisExpr
            | CallKind.Plain, None ->
                match target, ctx.WithScopes with
                | EVar name, _ :: _ when not (isLexical ctx name) && not (isEnvBinding ctx name) ->
                    lower.Return(chooseWith ctx.WithScopes name HL.Var (fun () -> callThisArg))
                // A plain call passes undefined; a sloppy-mode callee substitutes the
                // global object at its entry (lowerFuncDef), a strict one keeps it.
                | _ -> lower.Return(HL.Lit HL.LUndefined)
            | _, Some thisExpr -> lowerExpr ctx thisExpr
            | _ -> lower.Return callThisArg
        // Dispatch 0..4-arg calls through zero-alloc fn_call0..fn_call4 (and 5+ args
        // through fn_apply) so both compiled closures and native method adapters see
        // the exact `this` / user-argument separation.
        return HL.Let(
            [calleeId],
            calleeExpr,
            HL.Let(
                [thisId],
                thisExpr,
                emitCallWithArgs ctx calleeId thisId argExprs))
}

and private lowerUnary ctx op inner = lower {
    match op, inner with
    | Js.Lang.Ast.UnaryOp.TypeOf, EVar name when not (isLexical ctx name) && not (isEnvBinding ctx name) ->
        let read = chooseWith ctx.WithScopes name (fun obj -> HL.JsPropGet(HL.Var obj, name)) (fun () -> globalRead name)
        return HL.JsOp(Js.IR.Types.JsTypeOf, [read])
    | _ ->
        let! e = lowerExpr ctx inner
        let one = HL.Const((1L <<< 3) ||| 1L)
        // `EUnary(PreInc | PreDec, v)` is the value of an update (JsAstToJsIR does the read
        // and the write): a Smi steps inline, anything else is the shared js_increment /
        // js_decrement (ToNumeric, then one of its own type).
        let step jsOp builtinName =
            let t = fresh "update"
            let w64 = Js.IR.Types.W64
            HL.Let(
                [t],
                e,
                HL.IfRawBool(
                    HL.Op(Js.IR.Types.ICmp(w64, Js.IR.Types.Eq), [HL.Op(Js.IR.Types.IAnd w64, [HL.Var t; HL.Const 7L]); HL.Const 1L]),
                    HL.JsOp(jsOp, [HL.Var t; one]),
                    builtin builtinName [HL.Var t]))
        match op with
        | Js.Lang.Ast.UnaryOp.TypeOf -> return HL.JsOp(Js.IR.Types.JsTypeOf, [e])
        | Js.Lang.Ast.UnaryOp.Not -> return HL.JsOp(Js.IR.Types.JsNot, [e])
        | Js.Lang.Ast.UnaryOp.Neg -> return HL.JsOp(Js.IR.Types.JsNeg, [e])
        | Js.Lang.Ast.UnaryOp.Pos -> return builtin "to_number_runtime" [e]
        | Js.Lang.Ast.UnaryOp.BitNot -> return builtin "js_bitnot" [e]
        | Js.Lang.Ast.UnaryOp.Void -> return HL.seqList [e; HL.Lit HL.LUndefined]
        | Js.Lang.Ast.UnaryOp.Delete ->
            match inner with
            | EVar name when isLexical ctx name || isEnvBinding ctx name -> return HL.Lit(HL.LBool false)
            | EVar name -> return builtin "reflect_delete_property" [globalThis (); HL.Lit(HL.LString name)]
            | ERead(baseExpr, key, _) -> return! lowerExpr ctx (EDelete(baseExpr, key))
            | _ -> return HL.Lit(HL.LBool true)
        | Js.Lang.Ast.UnaryOp.PreInc -> return step Js.IR.Types.JsAdd "js_increment"
        | Js.Lang.Ast.UnaryOp.PreDec -> return step Js.IR.Types.JsSub "js_decrement"
        | Js.Lang.Ast.UnaryOp.ToNumeric -> return builtin "to_numeric" [e]
        | Js.Lang.Ast.UnaryOp.PostInc | Js.Lang.Ast.UnaryOp.PostDec ->
            return invalidOp "JsIRToHL: a postfix update reaches the tier only lowered (JsAstToJsIR)"
}

and private lowerBinary ctx op a b = lower {
    let! l = lowerExpr ctx a
    let! r = lowerExpr ctx b
    match op, b with
    | (Js.Lang.Ast.BinOp.And | Js.Lang.Ast.BinOp.Or | Js.Lang.Ast.BinOp.NullCoalesce), _
    | _, (ELiteral _ | EThis) -> return lowerBinaryValues op l r
    | _, EVar name when isLexical ctx name -> return lowerBinaryValues op l r
    | _ -> return withOperand ctx l (fun saved -> lowerBinaryValues op saved r)
}

and private lowerBinaryValues op l r =
    match op with
    | Js.Lang.Ast.BinOp.Add -> HL.JsOp(Js.IR.Types.JsAdd, [l; r])
    | Js.Lang.Ast.BinOp.Sub -> HL.JsOp(Js.IR.Types.JsSub, [l; r])
    | Js.Lang.Ast.BinOp.Mul -> HL.JsOp(Js.IR.Types.JsMul, [l; r])
    | Js.Lang.Ast.BinOp.Div -> HL.JsOp(Js.IR.Types.JsDiv, [l; r])
    | Js.Lang.Ast.BinOp.Mod -> HL.JsOp(Js.IR.Types.JsMod, [l; r])
    | Js.Lang.Ast.BinOp.Exp -> builtin "math_pow" [l; r]
    | Js.Lang.Ast.BinOp.Eq -> HL.JsOp(Js.IR.Types.JsEq, [l; r])
    | Js.Lang.Ast.BinOp.Ne -> HL.JsOp(Js.IR.Types.JsNe, [l; r])
    | Js.Lang.Ast.BinOp.StrictEq -> HL.JsOp(Js.IR.Types.JsStrictEq, [l; r])
    | Js.Lang.Ast.BinOp.StrictNe -> HL.JsOp(Js.IR.Types.JsStrictNe, [l; r])
    | Js.Lang.Ast.BinOp.Lt -> HL.JsOp(Js.IR.Types.JsLt, [l; r])
    | Js.Lang.Ast.BinOp.Le -> HL.JsOp(Js.IR.Types.JsLe, [l; r])
    | Js.Lang.Ast.BinOp.Gt -> HL.JsOp(Js.IR.Types.JsGt, [l; r])
    | Js.Lang.Ast.BinOp.Ge -> HL.JsOp(Js.IR.Types.JsGe, [l; r])
    | Js.Lang.Ast.BinOp.BitAnd -> builtin "js_bitand" [l; r]
    | Js.Lang.Ast.BinOp.BitOr -> builtin "js_bitor" [l; r]
    | Js.Lang.Ast.BinOp.BitXor -> builtin "js_bitxor" [l; r]
    | Js.Lang.Ast.BinOp.Shl -> builtin "js_shl" [l; r]
    | Js.Lang.Ast.BinOp.Shr -> builtin "js_shr" [l; r]
    | Js.Lang.Ast.BinOp.UShr -> builtin "js_ushr" [l; r]
    // Short-circuit operators are control flow: the right operand is evaluated only
    // when the left one does not decide the result.
    | Js.Lang.Ast.BinOp.And when producesBoolean l ->
        HL.IfTaggedBool(l, r, HL.Lit(HL.LBool false))
    | Js.Lang.Ast.BinOp.Or when producesBoolean l ->
        HL.IfTaggedBool(l, HL.Lit(HL.LBool true), r)
    | Js.Lang.Ast.BinOp.And ->
        let leftId = fresh "andLeft"
        HL.Let([leftId], l, truthyIf(HL.Var leftId, r, HL.Var leftId))
    | Js.Lang.Ast.BinOp.Or ->
        let leftId = fresh "orLeft"
        HL.Let([leftId], l, truthyIf(HL.Var leftId, HL.Var leftId, r))
    | Js.Lang.Ast.BinOp.NullCoalesce ->
        let leftId = fresh "nullishLeft"
        // `x == null` holds exactly for null and undefined.
        HL.Let(
            [leftId],
            l,
            HL.IfTaggedBool(HL.JsOp(Js.IR.Types.JsEq, [HL.Var leftId; HL.Lit HL.LNull]), r, HL.Var leftId))
    | Js.Lang.Ast.BinOp.In -> builtin "js_in" [l; r]
    | Js.Lang.Ast.BinOp.InstanceOf -> builtin "js_instanceof" [l; r]

and private lowerFuncDef (ctx: LowerCtx) (fn: FuncDef) = lower {
    let fn = materializeFunction fn
    match fn.Kind with
    | Ordinary -> ()
    | Async -> unsupportedSuspension (sprintf "async function %s" (Js.Compile.JsIR.canonicalFunctionName fn))
    | Generator -> unsupportedSuspension (sprintf "generator function %s" (Js.Compile.JsIR.canonicalFunctionName fn))
    | AsyncGenerator -> unsupportedSuspension (sprintf "async generator function %s" (Js.Compile.JsIR.canonicalFunctionName fn))
    let declared = collectDeclaredNames fn.Body
    let inheritedScope =
        if ctx.FromBaseline && ctx.B4EnvVar.IsSome then Set.intersect ctx.ScopeNames ctx.CellNames
        else ctx.ScopeNames
    let localScope =
        declared
        |> Set.union inheritedScope
        |> Set.union (fn.Parameters |> Set.ofList)
        |> Set.add "this"
        |> fun names ->
            match fn.RestParameter with
            | Some rest -> Set.add rest names
            | None -> names
        |> fun names ->
            match fn.Name with
            | Some name -> Set.add name names
            | None -> names
        |> fun names ->
            match fn.CalleeBinding with
            | Some callee -> Set.add callee names
            | None -> names
    // Names this function binds (parameters, declarations, catch parameters) that a
    // nested function mentions are held in cells; names it binds hide outer cells.
    let boundNames =
        declared
        |> Set.union (Set.ofList fn.Parameters)
        |> fun names ->
            match fn.RestParameter with
            | Some rest -> Set.add rest names
            | None -> names
    let hiddenOuterNames =
        boundNames
        |> Set.add "this"
        |> fun names ->
            match fn.Name with
            | Some name -> Set.add name names
            | None -> names
        |> fun names ->
            match fn.CalleeBinding with
            | Some callee -> Set.add callee names
            | None -> names
    let cellNames = Set.intersect boundNames (capturedNames ctx fn.Body)
    let childParentEnvs =
        if ctx.B4EnvVar.IsSome then
            let merged =
                (ctx.ParentEnvs, ctx.LocalEnvs)
                ||> Map.fold (fun acc name (slot, isConst) -> Map.add name (0, slot, isConst) acc)
            merged |> Map.filter (fun name _ -> not (Set.contains name hiddenOuterNames))
        else
            Map.empty
    let bodyCtx = {
        FunctionMentions = ctx.FunctionMentions
        ReceiverEquality = ctx.ReceiverEquality
        ScopeNames = localScope
        // Break/continue targets and completion scopes never cross a function boundary.
        Frames = []
        ResumedIterations = []
        CellNames = Set.union (Set.difference ctx.CellNames hiddenOuterNames) cellNames
        LocalEnvs = Map.empty
        ParentEnvs = childParentEnvs
        B4EnvVar = ctx.B4EnvVar
        InLoopBody = false
        WithScopes = ctx.WithScopes
        FromBaseline = ctx.FromBaseline
        IsStrict = fn.IsStrict
    }
    // `var` and function declarations are function-scoped: every declared name is
    // bound once at function entry (undefined), so a declaration nested in a block,
    // loop or switch case is visible to everything after it and to every closure
    // created before it. Declarations then assign. A parameter keeps its binding
    // unless it is shared with a nested function, in which case it moves into a cell.
    let parameterNames =
        fn.Parameters @ (fn.RestParameter |> Option.toList)
    let hoistedNames =
        boundNames |> Set.filter (fun name -> name <> "this" && not (List.contains name parameterNames))
    let! body = lowerStmtList bodyCtx (hoistFunctionDeclarations fn.Body)
    let bodyExpr =
        let withDeclarations =
            Set.foldBack (fun name rest -> bindLocal bodyCtx name (HL.Lit HL.LUndefined) rest) hoistedNames body
        List.foldBack
            (fun name rest ->
                if isCell bodyCtx name then HL.Let([id name], newCell (HL.Var(id name)), rest)
                else rest)
            parameterNames
            withDeclarations
    // A rest parameter is bound at entry to an array of the arguments after the declared
    // ones; below HL no function takes one (`restId` stays None).
    let bodyExpr =
        match fn.RestParameter with
        | Some rest -> HL.Let([id rest], restParameterArray fn.Parameters.Length, bodyExpr)
        | None -> bodyExpr
    // OrdinaryCallBindThis: a sloppy-mode function sees the global object for an
    // undefined or null receiver; a strict one (a "use strict" directive of its own or
    // of an enclosing scope: fn.IsStrict) sees the receiver as passed.
    let receiverParam, bodyExpr =
        if not fn.IsStrict && readsOwnReceiver fn.Body then
            let incoming = fresh "incomingThis"
            incoming, HL.Let([id "this"], sloppyReceiver incoming, bodyExpr)
        else id "this", bodyExpr
    // Every JS function takes a receiver; that is stated here, as data.
    let paramIds = HL.Params.withThis receiverParam (fn.Parameters |> List.map id)
    let restId : Ident option = None
    // The JS-visible name (the declared one, else the inferred one) is stated on the
    // binder as data: a pass that renames the binder keeps it.
    let visibleName = Js.Compile.JsIR.jsVisibleName fn |> Option.defaultValue ""
    // The function object's metadata (length, own-property bits, source span) is data
    // on the binder too: the lowering hands it to FuncTable with the closure's slot.
    let withFunctionName name ident =
        withFunctionName name ident |> Js.IR.Ident.withFunctionMeta (Js.Compile.JsIR.functionMeta fn)
    // The callee binding (FuncDef.CalleeBinding) is the function itself: its binder.
    let withCallee (binder: Ident) body =
        match fn.CalleeBinding with
        | Some callee -> HL.Let([id callee], HL.Var binder, body)
        | None -> body
    match fn.Name with
    | Some name ->
        return HL.LetRec([withFunctionName visibleName (id name), paramIds, restId, withCallee (id name) bodyExpr], HL.Var(id name))
    | None ->
        // The anonymous-function label is the canonical JsIR name (FuncId based),
        // so the CPS tier names the same function the baseline does.
        //
        // The inferred name is stated on the generated binder (Ident.FunctionName), not
        // made its identifier: a source identifier would also bind that name over the
        // body (this being a LetRec) and shadow a real variable.
        let anonName =
            genStated (Js.Compile.JsIR.canonicalFunctionName fn) Js.IR.Types.ValueKind.Value
            |> withFunctionName visibleName
        return HL.LetRec([anonName, paramIds, restId, withCallee anonName bodyExpr], HL.Var anonName)
}

and private lowerStmtListWithFallthrough (ctx: LowerCtx) (fallthrough: HL.Expr) (stmts: Stmt list) =
    foldLower (fun rest stmt -> lowerStmtInto ctx stmt rest) fallthrough (List.rev stmts)

and private lowerStmtList (ctx: LowerCtx) (stmts: Stmt list) =
    lowerStmtListWithFallthrough ctx (HL.Lit HL.LUndefined) stmts

and private lowerStmtListNested (ctx: LowerCtx) (stmts: Stmt list) =
    lowerStmtListWithFallthrough ctx (HL.Lit HL.LUndefined) stmts

and private lowerReturnValue (valueExpr: HL.Expr) =
    let valueId = fresh "ret"
    HL.Let([valueId], valueExpr, HL.Return([HL.Var valueId]))

and private lowerReturnExpr (ctx: LowerCtx) (expr: Expr) = lower {
    let! value = lowerExpr ctx expr
    return lowerReturnValue value
}

/// Leave the current statement by `return` or by a jump (`break` / `continue`).
///
/// This is the ONLY place a return or a jump is emitted, and it decides from the frame
/// list alone what the exit crosses. The frames an exit leaves are exactly those in
/// front of its target (all of them for a return). If one of them is the gate of a
/// completion scope, the exit is recorded in the innermost such scope and control
/// breaks to that gate; the scope's dispatch (`lowerCompletionScope`) re-issues the
/// exit from outside the gate through this same function, so it passes through each
/// enclosing scope in turn, innermost first. Otherwise the exit is emitted directly.
and private lowerExit (ctx: LowerCtx) (exit: Exit) : HL.Expr =
    let targetIndex =
        match exit with
        | ExitReturn _ -> None
        | ExitJump jump ->
            match jumpTargetIndex ctx.Frames jump with
            | Some index -> Some index
            | None -> unsupported "jump without an enclosing target in JsIR->HL: %A" jump
    let limit = Option.defaultValue System.Int32.MaxValue targetIndex
    let rec findGate index frames =
        match frames with
        | _ when index >= limit -> None
        | GateFrame scope :: _ -> Some(index,scope)
        | _ :: rest -> findGate (index + 1) rest
        | [] -> None
    let gate = findGate 0 ctx.Frames
    match gate, exit with
    | Some(gateIndex, scope), ExitReturn value ->
        scope.HasReturn <- true
        let valueId = fresh "completionRet"
        HL.Let(
            [valueId],
            value,
            HL.seqList [
                HL.Set(scope.ValueVar, HL.Var valueId)
                HL.Set(scope.KindVar, completionKindConst completionReturn)
                HL.Break(gateIndex, [])
            ])
    | Some(gateIndex, scope), ExitJump jump ->
        let jumpIndex =
            match scope.Jumps.IndexOf jump with
            | -1 ->
                scope.Jumps.Add jump
                scope.Jumps.Count - 1
            | known -> known
        HL.seqList [
            HL.Set(scope.KindVar, completionKindConst (completionJumpBase + jumpIndex))
            HL.Break(gateIndex, [])
        ]
    | None, ExitReturn value ->
        lowerReturnValue value
    | None, ExitJump _ ->
        HL.Break(Option.get targetIndex, [])

/// A protected region followed by a finalizer that runs however the region is left.
///
///     let kind = normal, value = undefined
///     block {                                   // the gate
///         try { <protected region> }
///         catch (e) { value = e; kind = throw }
///     }
///     <finalizer>                               // one copy
///     dispatch on kind: throw value | return value | jump i | fall through
///
/// Completeness is structural, not by enumeration of statement kinds:
///   - a normal completion falls out of the gate with kind = normal;
///   - every throw inside the region - a `throw` statement, a runtime error, a callee -
///     reaches the catch-all, which records it;
///   - every other exit is emitted by `lowerExit`, which sees the gate frame on the
///     frame list and records the exit instead of performing it.
/// The finalizer and the dispatch are lowered in the context OUTSIDE the gate, so an
/// exit performed by the finalizer itself simply never reaches the dispatch (it
/// overrides the recorded completion), and the dispatch's re-issued exits go through
/// the enclosing scopes' gates.
and private lowerCompletionScope
    (ctx: LowerCtx)
    (protectedRegion: LowerCtx -> Lowering<HL.Expr>)
    (finalizer: CompletionScope -> Lowering<HL.Expr>)
    : Lowering<HL.Expr> = lower {
    let scope = {
        KindVar = fresh "completionKind"
        ValueVar = fresh "completionValue"
        Jumps = ResizeArray()
        HasReturn = false
    }
    let exnId = fresh "completionExn"
    let! region = protectedRegion { ctx with Frames = GateFrame scope :: ctx.Frames }
    let gate =
        HL.Block(
            HL.Try(
                region,
                [ 0,
                  [exnId],
                  HL.seqList [
                      HL.Set(scope.ValueVar, HL.Var exnId)
                      HL.Set(scope.KindVar, completionKindConst completionThrow)
                      HL.Lit HL.LUndefined
                  ] ],
                None))
    let! finalizerExpr = finalizer scope
    // Built after the region was lowered: `scope.Jumps` / `HasReturn` are complete.
    let dispatch =
        let jumpArms =
            scope.Jumps
            |> Seq.mapi (fun index jump -> completionJumpBase + index, lowerExit ctx (ExitJump jump))
            |> List.ofSeq
        let returnArms =
            if scope.HasReturn then [ completionReturn, lowerExit ctx (ExitReturn(HL.Var scope.ValueVar)) ]
            else []
        let arms = (completionThrow, HL.Throw(0, [HL.Var scope.ValueVar])) :: returnArms @ jumpArms
        List.foldBack
            (fun (kind, arm) rest -> HL.IfRawBool(completionKindIs scope kind, arm, rest))
            arms
            (HL.Lit HL.LUndefined)
    return HL.Let(
        [scope.KindVar],
        completionKindConst completionNormal,
        HL.Let(
            [scope.ValueVar],
            HL.Lit HL.LUndefined,
            HL.seqList [ gate; finalizerExpr; dispatch; HL.Lit HL.LUndefined ]))
}

and private lowerTryStmt (ctx: LowerCtx) (body: Stmt list) (catchClause: CatchClause option) (finallyBody: Stmt list option) (rest: HL.Expr) = lower {
    // A catch parameter is block-scoped (lexical) to the catch body, even at the
    // program level: `try{}catch(e){e}` binds `e`, it is never a globalThis
    // property. Function bodies already have it in ScopeNames (collectDeclaredNames
    // adds catch bindings), but the top-level topScope does not, so a program-body
    // catch read of `e` fell through to globalRead → undefined. Add the binding to
    // ScopeNames for the catch body so `e` lowers to its lexical HL.Var.
    let catchBodyCtx (regionCtx: LowerCtx) (c: CatchClause) =
        match c.Binding with
        | Some b when not (isLocalEnv regionCtx b) -> { regionCtx with ScopeNames = Set.add b regionCtx.ScopeNames }
        | _ -> regionCtx
    // The try block with its catch clause. With a finally this whole expression is the
    // protected region: a throw from the catch body is not caught here (the handler
    // runs outside this HL.Try), so it reaches the completion scope's catch-all.
    let tryCatch (regionCtx: LowerCtx) = lower {
        match catchClause with
        | None -> return! lowerStmtListNested regionCtx body
        | Some c ->
            let handlerCtx = catchBodyCtx regionCtx c
            let ids, wrap =
                match c.Binding with
                | Some b when isLocalEnv regionCtx b ->
                    let exnId = fresh "caught"
                    let slot, _ = Map.find b regionCtx.LocalEnvs
                    let b4EnvId = regionCtx.B4EnvVar.Value
                    [exnId], fun h -> HL.Seq(writeB4EnvSlot b4EnvId 0 slot (HL.Var exnId), h)
                | Some b when isCell handlerCtx b ->
                    // The catch parameter is shared with a nested function: a fresh
                    // cell per entry to the handler.
                    let exnId = fresh "caught"
                    [exnId], bindLocal handlerCtx b (HL.Var exnId)
                | Some b -> [id b], (fun x -> x)
                | None -> [], (fun x -> x)
            let! handler = lowerStmtListNested handlerCtx c.Body
            let! region = lowerStmtListNested regionCtx body
            return HL.Try(region, [0, ids, wrap handler], None) }
    match finallyBody with
    | None ->
        let! managed = tryCatch ctx
        return HL.Seq(managed, rest)
    | Some finalStmts ->
        let! managed = lowerCompletionScope ctx tryCatch (fun _ -> lowerStmtListNested ctx finalStmts)
        return HL.Seq(managed, rest)
}

and private lowerStmtListWithTopLevelReturn (ctx: LowerCtx) (stmts: Stmt list) = lower {
    match List.rev stmts with
    | [] -> return HL.Lit HL.LUndefined
    | lastStmt :: restRev ->
        let! lastExpr =
            match lastStmt with
            | SExpr expr -> lowerReturnExpr ctx expr
            | other -> lowerStmtInto ctx other (HL.Lit HL.LUndefined)
        // Thread the real continuation through each statement so binding forms
        // (SVarDecl/SFunctionDecl Lets) scope over the statements that follow.
        // Lowering each statement against a dummy Undefined continuation and
        // concatenating leaves every Let with an empty body and later reads unbound.
        return! foldLower (fun rest stmt -> lowerStmtInto ctx stmt rest) lastExpr restRev
}

/// Loops. Shape shared by every kind:
///
///     loop {                      // BreakFrame: `break` leaves the loop
///         <test, or leave>
///         block { <body> }        // ContinueFrame: `continue` leaves one iteration
///         <update>
///     }
///
/// so `continue` always reaches the update expression and the test.
and private lowerLoopExpr (ctx: LowerCtx) (labels: string list) kind init cond step body = lower {
    let one = HL.Const((1L <<< 3) ||| 1L)
    let bodyCtx = { ctx with Frames = ContinueFrame labels :: BreakFrame(labels, true) :: ctx.Frames; InLoopBody = true }
    let lowerIteration stmts = lower {
        let! e = lowerStmtListNested bodyCtx stmts
        return HL.Block(HL.Seq(e,HL.Lit HL.LUndefined)) }
    let iteration () = lowerIteration body
    let withInit expr =
        match init with Some s -> lowerStmtInto ctx s expr | None -> lower.Return expr
    let branchOnLoopCond thn els = lower {
        match cond with
        | Some e ->
            let! test = lowerExpr ctx e
            return truthyIf(test,thn,els)
        | None -> return HL.IfRawBool(HL.Lit(HL.LInt 1L),thn,els) }
    match kind with
    | IterationKind.While | IterationKind.For ->
        match init with
        | Some (SBlock tail as block) when List.exists (fun s -> obj.ReferenceEquals(s, block)) ctx.ResumedIterations ->
            // Finish the interrupted iteration once, then enter the normal header.
            // Continue leaves the inner block for the update, break skips both the
            // update and the loop. Count the outer block in later jumps too.
            let! current = lowerIteration tail
            let! update = optLower (lowerExpr ctx) step
            let nextCtx = { ctx with Frames = BreakFrame(labels, true) :: ctx.Frames }
            let! next = lowerLoopExpr nextCtx labels kind None cond step body
            return HL.Block(HL.seqList [current; update; next; HL.Lit HL.LUndefined])
        | _ ->
            let! iteration = iteration ()
            let! update = optLower (lowerExpr ctx) step
            let! branch = branchOnLoopCond (HL.seqList [iteration; update; HL.Continue 0]) (HL.Break(0,[]))
            return! withInit (HL.Loop branch)
    | IterationKind.DoWhile ->
        let! iteration = iteration ()
        let! update = optLower (lowerExpr ctx) step
        let! branch = branchOnLoopCond (HL.seqList [update; HL.Continue 0]) (HL.Break(0,[]))
        return! withInit (HL.Loop(HL.seqList [iteration; branch]))
    | IterationKind.ForIn
    | IterationKind.ForOf ->
        let loopTargetOpt =
            match init with
            | Some (SVarDecl [{ Name = name; Value = None }]) -> Some(EVar name)
            | Some (SExpr target) -> Some target
            | _ -> None
        // A declared loop variable is bound at function entry like any other `var`.
        match kind, loopTargetOpt, cond with
        | IterationKind.ForIn, Some loopTarget, Some sourceExpr ->
            // The enumerable keys (own, then inherited), snapshotted up front by the
            // same runtime builtin the baseline tier calls.
            let itemsTmp = fresh "iterItems"
            let lenTmp = fresh "iterLen"
            let idxTmp = fresh "iterIdx"
            let valueTmp = fresh "iterValue"
            let sourceTmp = fresh "iterSource"
            let! source = lowerExpr ctx sourceExpr
            let keys = builtin "obj_keys_enum_proto" [HL.Var sourceTmp]
            let! assign = lowerAssignTargetValue ctx loopTarget (HL.Var valueTmp)
            let! iteration = iteration ()
            // Skip deleted ordinary keys without calling a proxy's `has` trap.
            return
                HL.Let([sourceTmp], source,
                HL.Let(
                    [itemsTmp],
                    keys,
                    HL.Let(
                        [lenTmp],
                        HL.JsPropGet(HL.Var itemsTmp, "length"),
                        HL.Let(
                            [idxTmp],
                            HL.Const((0L <<< 3) ||| 1L),
                            HL.Let(
                                [valueTmp],
                                HL.Lit HL.LUndefined,
                                HL.Loop(
                                    HL.IfTaggedBool(
                                        HL.JsOp(Js.IR.Types.JsLt, [HL.Var idxTmp; HL.Var lenTmp]),
                                        HL.seqList [
                                            HL.Set(valueTmp, HL.JsPropGetDyn(HL.Var itemsTmp, HL.Var idxTmp))
                                            HL.Set(idxTmp, HL.JsOp(Js.IR.Types.JsAdd, [HL.Var idxTmp; one]))
                                            HL.IfTaggedBool(
                                                builtin "for_in_present" [HL.Var valueTmp; HL.Var sourceTmp],
                                                HL.seqList [assign; iteration],
                                                HL.Lit HL.LUndefined)
                                            HL.Continue 0
                                        ],
                                        HL.Break(0, []))))))))
        | IterationKind.ForOf, Some loopTarget, Some sourceExpr ->
            return! lowerForOf ctx labels loopTarget sourceExpr body
        | _ ->
            return unsupported "loops are not yet supported in JsIR->HL: kind=%A init=%A cond=%A step=%A bodyLen=%d" kind init cond step body.Length
}

/// `for (target of source) body`, on the runtime's lazy iteration protocol - the same
/// three intrinsics the baseline tier calls (compiler/QuoteLang/ForOfRuntime.fs),
/// read from their runtime-context slots:
///
///     record = forofOpen(source)            // an array, or an iterator record
///     block {                               // BreakFrame: where `break` lands
///         completion scope {
///             loop {
///                 value = forofNext(record, index)
///                 if value is the done sentinel: leave normally
///                 index++; target = value
///                 block { body }            // ContinueFrame
///             }
///         } finalizer {
///             if the completion is not normal: forofClose(record, isThrow)
///         }
///     }
///
/// The loop is the protected region of a completion scope whose finalizer is the
/// iterator close, so closing on `break`, `return`, an outer `continue` and a throw
/// is the same mechanism as `finally` and composes with it. Exhaustion is the only
/// normal completion and does not close. For a throw completion whatever `return()`
/// does or throws is discarded and the original exception continues.
and private lowerForOf (ctx: LowerCtx) (labels: string list) (loopTarget: Expr) (sourceExpr: Expr) (body: Stmt list) = lower {
    let one = HL.Const((1L <<< 3) ||| 1L)
    let recordTmp = fresh "forofRecord"
    let idxTmp = fresh "forofIdx"
    let valueTmp = fresh "forofValue"
    let doneTmp = fresh "forofDone"
    let intrinsic slot args =
        builtin "fn_apply" [runtimeContextSlotValue slot; HL.Lit HL.LUndefined; HL.JsNewArray args]
    let outerCtx = { ctx with Frames = BreakFrame(labels, true) :: ctx.Frames }
    let protectedLoop (regionCtx: LowerCtx) = lower {
        // HL.Loop is a frame of its own that no JS statement targets by itself: the
        // loop is left through the gate (exhaustion) or through the outer BreakFrame.
        let loopCtx = { regionCtx with Frames = BreakFrame([], false) :: regionCtx.Frames }
        let bodyCtx = { loopCtx with Frames = ContinueFrame labels :: loopCtx.Frames; InLoopBody = true }
        let next = intrinsic IterationSlots.forofNext [HL.Var recordTmp; HL.Var idxTmp]
        let! assign = lowerAssignTargetValue loopCtx loopTarget (HL.Var valueTmp)
        let! statements = lowerStmtListNested bodyCtx body
        return HL.Loop(
            HL.seqList [
                HL.Set(valueTmp, next)
                HL.IfTaggedBool(
                    HL.JsOp(Js.IR.Types.JsStrictEq, [HL.Var valueTmp; HL.Var doneTmp]),
                    // Exhausted: leave the gate with the completion still normal.
                    HL.Break(1, []),
                    HL.Lit HL.LUndefined)
                HL.Set(idxTmp, HL.JsOp(Js.IR.Types.JsAdd, [HL.Var idxTmp; one]))
                assign
                HL.Block(HL.Seq(statements, HL.Lit HL.LUndefined))
                HL.Continue 0
            ]) }
    let close (scope: CompletionScope) =
        let closeExn = fresh "forofCloseExn"
        HL.IfRawBool(
            completionKindIs scope completionNormal,
            HL.Lit HL.LUndefined,
            HL.IfRawBool(
                completionKindIs scope completionThrow,
                HL.Try(
                    HL.Seq(intrinsic IterationSlots.forofClose [HL.Var recordTmp; HL.Lit(HL.LInt Js.Value.Tagged.Tag.True)], HL.Lit HL.LUndefined),
                    [0, [closeExn], HL.Lit HL.LUndefined],
                    None),
                HL.Seq(intrinsic IterationSlots.forofClose [HL.Var recordTmp; HL.Lit(HL.LInt Js.Value.Tagged.Tag.False)], HL.Lit HL.LUndefined)))
    let! source = lowerExpr ctx sourceExpr
    let opened = intrinsic IterationSlots.forofOpen [source]
    let! completion = lowerCompletionScope outerCtx protectedLoop (fun scope -> lower.Return(close scope))
    return HL.Let(
        [recordTmp], opened,
        HL.Let(
            [idxTmp],
            HL.Const((0L <<< 3) ||| 1L),
            HL.Let(
                [valueTmp],
                HL.Lit HL.LUndefined,
                HL.Let(
                    [doneTmp],
                    runtimeContextSlotValue IterationSlots.forofDone,
                    HL.Block(HL.Seq(completion, HL.Lit HL.LUndefined))))))
}

and private lowerStmtInto (ctx: LowerCtx) (stmt: Stmt) (rest: HL.Expr) = lower {
    match stmt with
    | SExpr expr ->
        let! value = lowerExpr ctx expr
        return HL.Seq(value,rest)
    | SBlock body ->
        let! value = lowerStmtListNested ctx body
        return HL.Seq(value,rest)
    | SVarDecl decls ->
        // Names in ScopeNames are lexical (function/block scope) → HL.Let.
        // Names NOT in ScopeNames are program-scope vars → globalThis properties
        // (JS semantics). Binding them as Lets breaks
        // closures created in the initializer that reference the name (capture
        // before definition) and diverges from `globalThis.x === x`.
        let bind body decl = lower {
            let! valueExpr = optLower (lowerExpr ctx) decl.Value
            if isLexical ctx decl.Name then
                // The binding itself was made at function entry (see lowerFuncDef).
                match decl.Value, decl.Kind with
                | None, Var -> return body
                | _, (Let | Const) when ctx.InLoopBody && isCell ctx decl.Name ->
                    // A block-scoped binding shared with a closure, declared in a loop
                    // body: each iteration's closures get their own cell.
                    return bindLocal ctx decl.Name valueExpr body
                | _ -> return HL.Seq(writeLocal ctx decl.Name valueExpr, body)
            elif isLocalEnv ctx decl.Name then
                match decl.Value, decl.Kind with
                | None, Var -> return body
                | _ ->
                    let slot, _ = Map.find decl.Name ctx.LocalEnvs
                    return HL.Seq(writeB4EnvSlot ctx.B4EnvVar.Value 0 slot valueExpr, body)
            else
                return HL.Seq(HL.JsPropSet(globalThis (), decl.Name, valueExpr), body) }
        return! foldLower bind rest (List.rev decls)
    | SFunctionDecl(name, fn) ->
        if isLexical ctx name then
            let! f = lowerFuncDef ctx fn
            return HL.Seq(writeLocal ctx name f, rest)
        elif isLocalEnv ctx name then
            let! f = lowerFuncDef ctx fn
            let slot, _ = Map.find name ctx.LocalEnvs
            return HL.Seq(writeB4EnvSlot ctx.B4EnvVar.Value 0 slot f, rest)
        else
            let g = globalThis ()
            let! f = lowerFuncDef ctx fn
            return HL.Seq(HL.JsPropSet(g, name, f), rest)
    | SReturn value ->
        let! valueExpr = optLower (lowerExpr ctx) value
        return lowerExit ctx (ExitReturn valueExpr)
    | SDeferredBody _ -> return invalidOp "deferred body reached HL statement lowering"
    | SThrow expr ->
        let! value = lowerExpr ctx expr
        return HL.Throw(0,[value])
    | SIf(cond, thn, els) ->
        let! c = lowerExpr ctx cond
        let! t = lowerStmtListNested ctx thn
        let! f = optLower (lowerStmtListNested ctx) els
        return HL.Seq(truthyIf(c,t,f),rest)
    | SBreak _
    | SContinue _ ->
        return HL.Seq(lowerExit ctx (ExitJump stmt), rest)
    | SLabel _ ->
        // `a: b: for (...)`: every label in front of a loop names that loop, for
        // `break` and `continue` alike. A label on anything else names a block that
        // only a labeled `break` leaves.
        let rec peel labels = function
            | SLabel(name, [inner]) -> peel (name :: labels) inner
            | SLabel(name, body) -> name :: labels, SBlock body
            | other -> labels, other
        match peel [] stmt with
        | labels, SLoop(_, kind, init, cond, step, body) ->
            let! loop = lowerLoopExpr ctx labels kind init cond step body
            return HL.Seq(loop,rest)
        | labels, labeled ->
            let labelCtx = { ctx with Frames = BreakFrame(labels, false) :: ctx.Frames }
            let! e = lowerStmtInto labelCtx labeled (HL.Lit HL.LUndefined)
            return HL.Seq(HL.Block(HL.Seq(e,HL.Lit HL.LUndefined)),rest)
    | STry(body, catchClause, finallyBody) ->
        return! lowerTryStmt ctx body catchClause finallyBody rest
    | SSwitch(expr, cases) ->
        let switchTmp = fresh "switch"
        let matchIdx = fresh "midx"
        let defaultIdx = cases |> List.tryFindIndex (fun c -> c.Test.IsNone)
        let numCases = List.length cases
        let noMatchVal = int64 numCases <<< 1 ||| 1L
        let! idxChecks =
            cases
            |> List.indexed
            |> mapLower (fun (i,case) -> lower {
                match case.Test with
                | Some test ->
                    let! test = lowerExpr ctx test
                    return [ HL.IfRawBool(
                        HL.Op(Js.IR.Types.ICmp(Js.IR.Types.W64, Js.IR.Types.Eq), [HL.Var matchIdx; HL.Const noMatchVal]),
                        HL.IfTaggedBool(
                            HL.JsOp(Js.IR.Types.JsStrictEq, [HL.Var switchTmp; test]),
                            HL.Set(matchIdx, HL.Const(int64 i <<< 1 ||| 1L)),
                            HL.Lit HL.LUndefined),
                        HL.Lit HL.LUndefined) ]
                | None -> return [] })
        let defaultFallback =
            match defaultIdx with
            | Some di ->
                [ HL.IfRawBool(
                    HL.Op(Js.IR.Types.ICmp(Js.IR.Types.W64, Js.IR.Types.Eq), [HL.Var matchIdx; HL.Const noMatchVal]),
                    HL.Set(matchIdx, HL.Const(int64 di <<< 1 ||| 1L)),
                    HL.Lit HL.LUndefined) ]
            | None -> []
        let switchCtx = { ctx with Frames = BreakFrame([], true) :: ctx.Frames }
        let! bodyExec =
            cases |> List.indexed |> mapLower (fun (i,case) -> lower {
                let! body = lowerStmtListNested switchCtx case.Body
                let caseBody = HL.Seq(body, HL.Lit HL.LUndefined)
                return HL.IfRawBool(
                    HL.Op(Js.IR.Types.ICmp(Js.IR.Types.W64, Js.IR.Types.Le), [HL.Var matchIdx; HL.Const(int64 i <<< 1 ||| 1L)]),
                    caseBody,
                    HL.Lit HL.LUndefined) })
        let! test = lowerExpr ctx expr
        let switchExpr =
            HL.Let(
                [switchTmp],
                test,
                HL.Let(
                    [matchIdx],
                    HL.Const noMatchVal,
                    HL.Block(HL.seqList (List.concat idxChecks @ defaultFallback @ bodyExec))))
        return HL.Seq(switchExpr, rest)
    | SLoop(_, kind, init, cond, step, body) ->
        let! loop = lowerLoopExpr ctx [] kind init cond step body
        return HL.Seq(loop,rest)
    | SWith(scopeExpr, body) ->
        let withObj = fresh "withObj"
        let withCtx = { ctx with WithScopes = withObj :: ctx.WithScopes }
        let! obj = lowerExpr ctx scopeExpr
        let! inner = lowerStmtListNested withCtx body
        return HL.Seq(HL.Let([withObj],obj,inner),rest)
    | SExportDefault expr ->
        let! value = lowerExpr ctx expr
        return HL.Seq(value,rest)
    | SExportNamed _ -> return rest
}

and private collectDeclaredNames (stmts: Stmt list) =
    let mutable names = Set.empty
    Walk.run (Walk.body stmts) (fun push node ->
        match node with
        | Walk.Statement(SFunctionDecl(name, _)) -> names <- Set.add name names
        | Walk.Catch c ->
            c.Binding |> Option.iter (fun name -> names <- Set.add name names)
            Walk.body c.Body push
        | Walk.Declaration d -> names <- Set.add d.Name names
        | Walk.Statement _ -> Walk.children push node
        | _ -> ()
        true) |> ignore
    names

/// The names a script's var-scoped declarations bind on the global object (CreateGlobalVarBinding):
/// `var` declarations outside nested functions and the top-level function declarations, as
/// the baseline tier's script prologue declares them.
let private scriptVarNames (program: Program) =
    let names = ResizeArray<string>()
    Walk.run (Walk.body program.Body) (fun push node ->
        match node with
        | Walk.Declaration d -> if d.Kind = BindingKind.Var then names.Add d.Name
        | Walk.Catch c -> Walk.body c.Body push
        | Walk.Statement _ -> Walk.children push node
        | _ -> ()
        true) |> ignore
    for stmt in program.Body do
        match stmt with
        | SFunctionDecl(name, _) -> names.Add name
        | _ -> ()
    let synthetic = Set.ofList program.SyntheticLocals
    names |> Seq.filter (fun n -> not (Set.contains n synthetic)) |> Seq.distinct |> List.ofSeq

let compileProgramWithOptions (options: CompileOptions) (program: Program) : HL.Module =
    ThreadTmpCounter.Reset ()
    ensureTierEnvBuiltinFacts ()
    // JsIR name reads are already lowered as live globalThis property reads
    // unless the name is lexical. There is no managed-global constant map
    // here, so AllowGlobalConstFold has no equivalent site.
    let _allowGlobalConstFold = options.AllowGlobalConstFold
    let _preferBuiltinNamedGet = options.PreferBuiltinNamedGet
    // Script lexical declarations are not global-object properties. Keep them
    // as program-frame bindings on this tier; var and function declarations
    // remain global-object bindings.
    let scriptLexicals =
        program.ScriptLexicalDecls |> Seq.map fst |> Set.ofSeq
    let programLocals = Set.union scriptLexicals (Set.ofList program.SyntheticLocals)
    let topScope = Set.add "this" programLocals
    let outer = emptyCtx ()
    let ctx = {
        outer with
            ScopeNames = topScope
            // A top-level lexical captured by a closure needs a shared cell.
            CellNames = Set.remove "this" (capturedNames outer program.Body)
            IsStrict = program.IsStrict
    }
    let mainBody =
        let body = runLower (lowerStmtListWithTopLevelReturn ctx (hoistFunctionDeclarations program.Body))
        // A script's var and function declarations are global-object properties that are
        // not configurable (the shared baseline_global_var_create), created before the body.
        let body =
            if program.Kind <> ProgramKind.Script then body
            else
                (scriptVarNames program, body)
                ||> List.foldBack (fun name rest -> HL.Seq(builtin "baseline_global_var_create" [HL.Lit(HL.LString name)], rest))
        (programLocals, body)
        ||> Set.foldBack (fun name body -> bindLocal ctx name (HL.Lit HL.LUndefined) body)
    { HL.Main =
        // `globalThis` is not bound here: it is an ordinary property of the global
        // object, read like any other global name (and shadowed like one).
        HL.Let([id "this"], globalThis (), mainBody) }
    |> requireJavaScriptHighLangModule "js-ir-to-highlang"

let compileProgram (program: Program) : HL.Module =
    compileProgramWithOptions defaultCompileOptions program

let private safeTierBuiltinNames =
    Set.ofList [
        "to_string"
        "regex_compile"
        "obj_create"
        "fn_apply"
        "js_construct_apply"
        "js_object_assign"
        "js_bigint_from_string"
        "js_private_get"
        "js_private_set"
        "js_object_get_prototype_static"
        "js_object_set_prototype_static"
        "fn_is_page_function"
        "reflect_get"
    ]

let private safeRealmIntrinsicIndices =
    Set.ofList [
        float Js.QuoteLang.JsHeap.IteratorIntrinsic.privateGet
        float Js.QuoteLang.JsHeap.IteratorIntrinsic.privateSet
        float Js.QuoteLang.JsHeap.IteratorIntrinsic.privateDefine
        float Js.QuoteLang.JsHeap.IteratorIntrinsic.privateDefineAccessor
        float Js.QuoteLang.JsHeap.IteratorIntrinsic.privateHas
        float Js.QuoteLang.JsHeap.IteratorIntrinsic.privateNameAlloc
        float Js.QuoteLang.JsHeap.IteratorIntrinsic.superConstructor
        float Js.QuoteLang.JsHeap.IteratorIntrinsic.derivedConstructorReturn
        float Js.QuoteLang.JsHeap.IteratorIntrinsic.copyDataProperties
        float Js.QuoteLang.JsHeap.IteratorIntrinsic.objectLiteralProto
        float Js.QuoteLang.JsHeap.IteratorIntrinsic.strictFailure
        float Js.QuoteLang.JsHeap.IteratorIntrinsic.destructOpen
        float Js.QuoteLang.JsHeap.IteratorIntrinsic.destructStep
        float Js.QuoteLang.JsHeap.IteratorIntrinsic.destructRest
        float Js.QuoteLang.JsHeap.IteratorIntrinsic.destructClose
        float Js.QuoteLang.JsHeap.IteratorIntrinsic.copyDataExcluding
        float Js.QuoteLang.JsHeap.IteratorIntrinsic.tdzError
        float Js.QuoteLang.JsHeap.IteratorIntrinsic.makeArguments
    ]

let private assignedNames stmts =
    let mutable names = Set.empty
    let add n = names <- Set.add n names
    Walk.run (Walk.body stmts) (fun push node ->
        match node with
        | Walk.Expression(EAssign(EVar name, _)) -> add name
        | Walk.Expression(EUnary((Js.Lang.Ast.UnaryOp.PreInc | Js.Lang.Ast.UnaryOp.PreDec | Js.Lang.Ast.UnaryOp.PostInc | Js.Lang.Ast.UnaryOp.PostDec), EVar name)) -> add name
        | Walk.Statement(SLoop(_, (ForOf | ForIn), init, _, _, _)) ->
            match init with
            | Some(SExpr(EVar name)) -> add name
            | Some(SVarDecl [{ Name = name }]) -> add name
            | _ -> ()
        | _ -> ()
        Walk.children push node
        true) |> ignore
    names

let private loopInitCapturesLexical (localEnvs: Map<string, int * bool>) (capturedLexicals: Set<string>) (init: Stmt option) =
    match init with
    | None -> false
    | Some initStmt ->
        not (Walk.run (Walk.single (Walk.Statement initStmt)) (fun push node ->
            match node with
            | Walk.Statement(SBlock body) -> Walk.body body push; true
            | Walk.Statement(SVarDecl decls) ->
                decls |> List.forall (fun decl ->
                    match decl.Kind with
                    | Let | Const -> not (Map.containsKey decl.Name localEnvs || Set.contains decl.Name capturedLexicals)
                    | Var -> true)
            | _ -> true))

/// Rebuild the continuation from the taken edge outwards. A successful search
/// always starts with a statement; [] means the site wasn't on a resumable path.
let private tryBuildLoopTailBody (funcId: int) (localEnvs: Map<string, int * bool>) (site: int) (stmts: Stmt list) =
    let mutable resumed = []
    let rec search statements =
        match statements with
        | [] -> Ok []
        | stmt :: rest ->
            let result =
                match stmt with
                | SLoop(s, ((While | For | DoWhile) as kind), init, cond, step, body) ->
                    match (if s = site then Ok [] else search body) with
                    | Error reason -> Error reason
                    | Ok [] when s <> site -> Ok []
                    | Ok _ when loopInitCapturesLexical localEnvs Set.empty init ->
                        Error "captured loop lexical binding"
                    | Ok [] -> Ok [SLoop(s, kind, None, cond, step, body)]
                    | Ok tail ->
                        // The enclosing loop has already passed its test.
                        // After the partial iteration even do/while must
                        // test before running the complete body again.
                        let block = SBlock tail
                        resumed <- block :: resumed
                        let nextKind = if kind = DoWhile then While else kind
                        Ok [SLoop(s, nextKind, Some block, cond, step, body)]
                | SLoop(s, _, _, _, _, _) when s = site -> Error "iterator loop state"
                | SBlock body -> search body
                | SIf(_, yes, no) ->
                    match search yes, no with
                    | Ok [], Some other -> search other
                    | result, _ -> result
                | SLabel(label, body) ->
                    match search body with
                    | Ok (_ :: _ as tail) ->
                        match body with
                        | [SLoop _] | [SLabel _] -> Ok [SLabel(label, tail)]
                        | _ -> Ok [SLabel(label, [SBlock tail])]
                    | other -> other
                | STry(body, handler, finalizer) ->
                    // The catch parameter, if already bound, arrives in the
                    // ordinary frame. A throw from catch must not re-enter it.
                    // Never descend into finally: its pending completion is not
                    // part of the transferred bindings.
                    match search body, handler with
                    | Ok (_ :: _ as tail), _ -> Ok [STry(tail, handler, finalizer)]
                    | Ok [], Some clause ->
                        match search clause.Body, finalizer with
                        | Ok (_ :: _ as tail), Some _ -> Ok [STry(tail, None, finalizer)]
                        | result, _ -> result
                    | result, _ -> result
                // Iterator state, with scopes and switch selection aren't copied.
                | _ -> Ok []
            match result with
            | Ok [] -> search rest
            | Ok _ when rest.IsEmpty -> result
            | Ok tail -> Ok (tail @ rest)
            | Error reason -> Error reason
    match search stmts with
    | Ok [] -> Error (sprintf "no resumable path to site %d in function %d" site funcId)
    | Ok body -> Ok (body, resumed)
    | Error reason -> Error reason

let canExtractTierLoopTail (site: int) (body: Stmt list) : bool =
    match tryBuildLoopTailBody 0 Map.empty site body with
    | Ok _ -> true
    | Error _ -> false

/// Only represent states for which the two tiers agree on all binding locations.
/// In particular a free name is not necessarily a global object property: it
/// might be a parent environment cell or a script lexical from an earlier script.
/// Never guess based on the spelling of a name. Properties on supplied JS values
/// use the normal dynamic JS operations, not a transfer-specific representation.
let rec private validateChildFunction (materializeChildren: bool) (allowedGlobals: Set<string>) (allowEnvCapture: bool) (inheritedCells: Set<string>) (inheritedEnvs: Map<string, int * int * bool>) (fn: FuncDef) : Result<unit, string> =
    match materializeChildren, fn.Body with
    | false, [SDeferredBody(refs, lazyBody)] when not lazyBody.IsValueCreated ->
        if fn.Kind <> Ordinary then Error "suspendable child function"
        else
            let paramList = fn.Parameters @ Option.toList fn.RestParameter
            let paramSet = Set.ofList paramList
            if paramSet.Count <> List.length paramList then Error "duplicate child parameter"
            else
                match fn.SelfBinding with
                | Some name when List.contains name refs && fn.Name <> Some name -> Error "child callee self binding"
                | _ -> Ok ()
    | _ ->
    let fn = materializeFunction fn
    if fn.Kind <> Ordinary then Error "suspendable child function"
    else
        let paramList = fn.Parameters @ Option.toList fn.RestParameter
        let paramSet = Set.ofList paramList
        if paramSet.Count <> List.length paramList then Error "duplicate child parameter"
        else
            match fn.SelfBinding with
            | Some name when Set.contains name (mentionedNames fn.Body)
                             && (fn.Name <> Some name || Set.contains name (assignedNames fn.Body)) ->
                Error "child callee self binding"
            | _ ->
                let declared = Set.union paramSet (collectDeclaredNames fn.Body)
                let childScope =
                    declared
                    |> fun scope -> match fn.Name with Some name -> Set.add name scope | None -> scope
                    |> fun scope -> match fn.CalleeBinding with Some callee -> Set.add callee scope | None -> scope
                let effectiveScope =
                    if allowEnvCapture then Set.union childScope inheritedCells
                    else childScope
                let effectiveEnvs =
                    if allowEnvCapture then inheritedEnvs |> Map.filter (fun name _ -> not (Set.contains name childScope))
                    else Map.empty
                let ownCaptured =
                    if allowEnvCapture then
                        let childMentioned =
                            Traversal.collectChildFunctions fn.Body
                            |> List.fold (fun s c -> Set.union s (mentionedNames c.Body)) Set.empty
                        Set.intersect declared childMentioned
                    else
                        Set.empty
                let nextInheritedCells = Set.union (Set.difference inheritedCells childScope) ownCaptured
                match checkTierBody materializeChildren 0 false effectiveScope allowedGlobals allowEnvCapture nextInheritedCells Map.empty effectiveEnvs ownCaptured fn.Body with
                | Error reason -> Error reason
                | Ok readsReceiver ->
                    if fn.IsArrow && readsReceiver then Error "arrow child function captures this"
                    else Ok ()

and private checkTierBody
    (materializeChildren: bool)
    (maxNodes: int)
    (requireProfitable: bool)
    (scope: Set<string>)
    (allowedGlobals: Set<string>)
    (allowEnvCapture: bool)
    (inheritedCells: Set<string>)
    (localEnvs: Map<string, int * bool>)
    (parentEnvs: Map<string, int * int * bool>)
    (capturedLexicals: Set<string>)
    (body: Stmt list) : Result<bool, string> =
    let mutable readsReceiver = false
    let mutable errorReason : string option = None
    let mutable visitedNodes = 0
    let mutable hasLoop = false
    let mutable callCount = 0
    let mutable slowOpCount = 0
    let mutable allocCount = 0
    let effectiveMaxNodes = if requireProfitable && maxNodes > 900 then 900 else maxNodes
    let fail reason =
        errorReason <- Some reason
        false
    let childEnvBindings =
        if allowEnvCapture then
            (parentEnvs, localEnvs)
            ||> Map.fold (fun acc name (slot, isConst) -> Map.add name (0, slot, isConst) acc)
        else
            Map.empty
    let loopInitCapturesLexicalFn init = loopInitCapturesLexical localEnvs capturedLexicals init
    Walk.run (Walk.body body) (fun push node ->
        visitedNodes <- visitedNodes + 1
        if effectiveMaxNodes > 0 && visitedNodes > effectiveMaxNodes then
            fail "tier function exceeds node budget"
        else
        if requireProfitable then
            match node with
            | Walk.Statement(SLoop _) -> hasLoop <- true
            | Walk.Expression(ECall(_, _, _, CallKind.Construct, _)) ->
                callCount <- callCount + 1
                slowOpCount <- slowOpCount + 1
                allocCount <- allocCount + 1
            | Walk.Expression(ECall _) -> callCount <- callCount + 1
            | Walk.Expression(EObject _) ->
                slowOpCount <- slowOpCount + 1
                allocCount <- allocCount + 1
            | Walk.Expression(EWrite _ | ERead(_, Computed _, _)) ->
                slowOpCount <- slowOpCount + 1
            | _ -> ()
        match node with
        | Walk.Key(Private _) -> fail "private property"
        | Walk.Expression EThis ->
            readsReceiver <- true
            Walk.children push node
            true
        | Walk.VariableRead name
            when not (Set.contains name scope)
                 && not (Set.contains name allowedGlobals)
                 && not (Map.containsKey name localEnvs)
                 && not (Map.containsKey name parentEnvs) ->
            fail (sprintf "non-local binding: %s" name)
        | Walk.Expression(ERead(_, _, true) | ECall(_, _, _, _, true)) -> fail "optional access"
        | Walk.Expression(EAssign(EVar name, _)) ->
            match Map.tryFind name localEnvs with
            | Some (_, true) -> fail (sprintf "write to const local binding: %s" name)
            | _ ->
                match Map.tryFind name parentEnvs with
                | Some (_, _, true) -> fail (sprintf "write to const parent binding: %s" name)
                | _ ->
                    Walk.children push node
                    true
        | Walk.Expression(EAssign _) -> fail "non-binding assignment"
        | Walk.Expression(RealmIntrinsicCall Js.Lang.Ast.TdzError args)
        | Walk.Expression(RealmIntrinsicCall Js.Lang.Ast.MakeArguments args) ->
            for arg in args do push (Walk.Expression arg)
            true
        | Walk.Expression(ERead(EIntrinsic Js.Lang.Ast.DirectEval, Computed(ELiteral(LNumber n)), false)) ->
            if Set.contains n safeRealmIntrinsicIndices then true
            else fail "intrinsic or builtin call"
        | Walk.Expression(EIntrinsic Js.Lang.Ast.DirectEval) ->
            fail "intrinsic or builtin call"
        | Walk.Expression(EIntrinsic intrinsic) ->
            match realmIntrinsicIndex intrinsic with
            | ValueSome _ -> fail "intrinsic or builtin call"
            | ValueNone ->
                match intrinsic with
                | Js.Lang.Ast.NamedEvaluation | Js.Lang.Ast.CallWithThis -> fail "intrinsic or builtin call"
                | _ -> true
        | Walk.Expression(EBuiltinCall(name, args)) when Set.contains name safeTierBuiltinNames ->
            for arg in args do push (Walk.Expression arg)
            true
        | Walk.Expression(EBuiltinCall _) -> fail "intrinsic or builtin call"
        | Walk.Expression(EFunction fn) | Walk.Statement(SFunctionDecl(_, fn)) ->
            match validateChildFunction materializeChildren allowedGlobals allowEnvCapture inheritedCells childEnvBindings fn with
            | Ok () -> true
            | Error reason -> fail reason
        | Walk.Expression(EAwait _ | EYield _ | EYieldStar _) -> fail "suspension"
        | Walk.Statement(SLoop(_, (ForOf | ForIn), init, cond, _, _)) ->
            let validTarget =
                match init with
                | Some (SVarDecl [{ Value = None }]) -> true
                | Some (SExpr (EVar _ | ERead _)) -> true
                | _ -> false
            let constEnvTarget =
                match init with
                | Some (SExpr (EVar name)) ->
                    match Map.tryFind name localEnvs with
                    | Some (_, true) -> Some (sprintf "write to const local binding: %s" name)
                    | _ ->
                        match Map.tryFind name parentEnvs with
                        | Some (_, _, true) -> Some (sprintf "write to const parent binding: %s" name)
                        | _ -> None
                | _ -> None
            match constEnvTarget with
            | Some err -> fail err
            | None when loopInitCapturesLexicalFn init -> fail "captured loop lexical binding"
            | None when cond.IsNone || not validTarget -> fail "unsupported iterator loop form"
            | None ->
                Walk.children push node
                true
        | Walk.Statement(SLoop(_, _, init, _, _, _)) when loopInitCapturesLexicalFn init ->
            fail "captured loop lexical binding"
        | Walk.Statement(SWith _) -> fail "dynamic scope"
        | Walk.Statement(SExportNamed _ | SExportDefault _) -> fail "module exports"
        | _ ->
            Walk.children push node
            true) |> ignore
    match errorReason with
    | Some reason -> Error reason
    | None when requireProfitable && not hasLoop && (visitedNodes < 48 || ((callCount + slowOpCount) > 0 && (callCount + slowOpCount) * 12 >= visitedNodes)) ->
        Error (if visitedNodes < 48 then "trivial loop-free function" else "call-dominated loop-free function")
    | None when requireProfitable && hasLoop && callCount >= 4 && callCount * 10 >= visitedNodes ->
        Error "call-dominated loop function"
    | None when requireProfitable && hasLoop && allocCount >= 4 && allocCount * 12 >= visitedNodes ->
        Error "allocation-dominated loop function"
    | None -> Ok readsReceiver

let private validateTierFunctionCore (materializeChildren: bool) (maxNodes: int) (requireProfitable: bool) (allowedGlobals: Set<string>) (localEnvs: Map<string, int * bool>) (parentEnvs: Map<string, int * int * bool>) (fn: FuncDef) =
    let fn = materializeFunction fn
    if fn.Kind <> Ordinary then Error "suspendable function"
    else
        let paramList = fn.Parameters @ Option.toList fn.RestParameter
        let paramSet = Set.ofList paramList
        if paramSet.Count <> List.length paramList then Error "duplicate entry parameter"
        else
            match fn.SelfBinding with
            | Some name when Set.contains name (mentionedNames fn.Body) && Set.contains name (assignedNames fn.Body) ->
                Error "callee self binding"
            | _ ->
                let declared = Set.union paramSet (collectDeclaredNames fn.Body)
                match fn.SelfBinding with
                | Some selfName when Set.contains selfName declared || Map.containsKey selfName parentEnvs || fn.CalleeBinding = Some selfName ->
                    Error "callee self binding"
                | _ ->
                match fn.CalleeBinding with
                | Some callee when Set.contains callee declared || Map.containsKey callee localEnvs || Map.containsKey callee parentEnvs ->
                    Error "callee binding overlaps local binding"
                | _ ->
                match declared |> Set.toSeq |> Seq.tryFind (fun name -> Map.containsKey name parentEnvs) with
                | Some overlap -> Error (sprintf "parent env overlaps local binding: %s" overlap)
                | None ->
                    let scope =
                        declared
                        |> fun s -> match fn.CalleeBinding with Some callee -> Set.add callee s | None -> s
                        |> fun s -> match fn.SelfBinding with Some selfName -> Set.add selfName s | None -> s
                    let allowEnvCapture = not (Map.isEmpty localEnvs) || not (Map.isEmpty parentEnvs)
                    let initialized = Set.difference declared paramSet
                    match checkTierBody materializeChildren maxNodes requireProfitable scope allowedGlobals allowEnvCapture Set.empty localEnvs parentEnvs Set.empty fn.Body with
                    | Error reason -> Error reason
                    | Ok readsReceiver ->
                        Ok (fn, sprintf "tier_call_%d" fn.FuncId, fn.Parameters, initialized, hoistFunctionDeclarations fn.Body, true, readsReceiver, localEnvs, parentEnvs, None)

let private validateTierFunction (allowedGlobals: Set<string>) (localEnvs: Map<string, int * bool>) (parentEnvs: Map<string, int * int * bool>) (fn: FuncDef) =
    validateTierFunctionCore true 0 false allowedGlobals localEnvs parentEnvs fn

let private validateTierLoopCore (materializeChildren: bool) (maxNodes: int) (allowedGlobals: Set<string>) (localEnvs: Map<string, int * bool>) (parentEnvs: Map<string, int * int * bool>) (fn: FuncDef) (loop: Stmt) (locals: string list) =
    let fn = materializeFunction fn
    if fn.Kind <> Ordinary then Error "suspendable function"
    else
        let paramList = fn.Parameters @ Option.toList fn.RestParameter
        let paramSet = Set.ofList paramList
        if paramSet.Count <> List.length paramList then Error "duplicate entry parameter"
        else
        let allowEnvCapture = not (Map.isEmpty localEnvs) || not (Map.isEmpty parentEnvs)
        // Only the residual body is lowered. checkTierBody validates its children
        // (including any repeated outer iteration). Closures created in the prefix
        // are already B4 values; do not parse their deferred bodies for OSR.
        let siteOpt =
            match loop with
            | SLoop(site, _, _, _, _, _) -> Some site
            | _ -> None
        match siteOpt with
        | None -> Error "not a loop entry"
        | Some site ->
            match tryBuildLoopTailBody fn.FuncId localEnvs site fn.Body with
            | Error reason -> Error reason
            | Ok (tailBody, resumed) ->
                match fn.CalleeBinding with
                | Some callee when Set.contains callee (collectMentions tailBody (fun _ -> false)) ->
                    Error "callee binding in tier loop tail"
                | _ ->
                let declared = Set.union paramSet (collectDeclaredNames fn.Body)
                let expected =
                    declared
                    |> fun names -> match fn.SelfBinding with Some name -> Set.add name names | None -> names
                    |> fun names -> match fn.CalleeBinding with Some name -> Set.add name names | None -> names
                let expectedStackLocals =
                    expected |> Set.filter (fun name -> not (Map.containsKey name localEnvs))
                let localSet = Set.ofList locals
                if localSet.Count <> List.length locals then Error "duplicate entry parameter"
                elif localSet <> expectedStackLocals then Error "incomplete or mismatched local frame"
                else
                    match localSet |> Set.toSeq |> Seq.tryFind (fun name -> Map.containsKey name parentEnvs) with
                    | Some overlap -> Error (sprintf "parent env overlaps local binding: %s" overlap)
                    | None ->
                        match checkTierBody materializeChildren maxNodes false localSet allowedGlobals allowEnvCapture Set.empty localEnvs parentEnvs Set.empty tailBody with
                        | Error reason -> Error reason
                        | Ok readsReceiver ->
                            Ok (fn, sprintf "tier_backedge_%d_%d" fn.FuncId site, locals, Set.empty, tailBody, false, readsReceiver, localEnvs, parentEnvs, Some resumed)

let private validateTierLoop (allowedGlobals: Set<string>) (localEnvs: Map<string, int * bool>) (parentEnvs: Map<string, int * int * bool>) (fn: FuncDef) (loop: Stmt) (locals: string list) =
    validateTierLoopCore true 0 allowedGlobals localEnvs parentEnvs fn loop locals

/// Zero-allocation bounded pre-filter used by BaselineV4 in production async mode
/// before allocating a PendingTierSite, tier-site cell, or inline entry probe.
/// Must be conservative (never return false for a function that
/// `checkTierFunctionPreEligibilityForThresholdWithEnvs` would accept).
let isTierCallWorthProbing (maxNodes: int) (callThreshold: int) (fn: FuncDef) : bool =
    if fn.Kind <> Ordinary then false
    else
        let requireProfitable = callThreshold >= 100
        let effectiveMaxNodes = if requireProfitable && maxNodes > 900 then 900 else maxNodes
        let mutable visited = 0
        let mutable hasLoop = false
        let mutable callCount = 0
        let mutable slowOpCount = 0
        let mutable allocCount = 0
        let mutable arithmetic = 0
        let mutable abort = false
        let bump () =
            visited <- visited + 1
            if effectiveMaxNodes > 0 && visited > effectiveMaxNodes then abort <- true
            not abort
        let rec visitKey k =
            if bump () then
                match k with
                | Private _ -> abort <- true
                | Computed e -> visitExpr e
                | Named _ -> ()
        and visitExpr e =
            if bump () then
                match e with
                | EVar _ | ELiteral _ | EThis | EGlobalThis -> ()
                | EIntrinsic Js.Lang.Ast.DirectEval
                | EIntrinsic Js.Lang.Ast.NamedEvaluation
                | EIntrinsic Js.Lang.Ast.CallWithThis -> abort <- true
                | EIntrinsic intrinsic ->
                    match realmIntrinsicIndex intrinsic with
                    | ValueSome _ -> abort <- true
                    | ValueNone -> ()
                | EFunction child ->
                    if child.Kind <> Ordinary then abort <- true
                | EObject props ->
                    if requireProfitable then
                        slowOpCount <- slowOpCount + 1
                        allocCount <- allocCount + 1
                    for k, v in props do
                        if not abort then
                            visitKey k
                            if not abort then visitExpr v
                | EArray items | ESequence items ->
                    match e with
                    | EArray (_ :: _) when requireProfitable -> allocCount <- allocCount + 1
                    | _ -> ()
                    for item in items do if not abort then visitExpr item
                | EBuiltinCall(name, args) ->
                    if not (Set.contains name safeTierBuiltinNames) then abort <- true
                    else
                        for arg in args do if not abort then visitExpr arg
                | ERead(EIntrinsic Js.Lang.Ast.DirectEval, Computed(ELiteral(LNumber n)), false) ->
                    if not (Set.contains n safeRealmIntrinsicIndices) then abort <- true
                | ERead(_, _, true) -> abort <- true
                | ERead(b, k, false) ->
                    if requireProfitable then
                        match k with
                        | Computed _ -> slowOpCount <- slowOpCount + 1
                        | _ -> ()
                    visitExpr b
                    if not abort then visitKey k
                | EDelete(b, k) ->
                    if requireProfitable then slowOpCount <- slowOpCount + 1
                    visitExpr b
                    if not abort then visitKey k
                | EWrite(b, k, v, _) ->
                    if requireProfitable then slowOpCount <- slowOpCount + 1
                    visitExpr b
                    if not abort then visitKey k
                    if not abort then visitExpr v
                | RealmIntrinsicCall Js.Lang.Ast.TdzError args
                | RealmIntrinsicCall Js.Lang.Ast.MakeArguments args ->
                    for arg in args do if not abort then visitExpr arg
                | ECall(_, _, _, _, true) -> abort <- true
                | ECall(t, r, args, kind, false) ->
                    if requireProfitable then
                        callCount <- callCount + 1
                        if kind = CallKind.Construct then
                            slowOpCount <- slowOpCount + 1
                            allocCount <- allocCount + 1
                    match t, r, kind with
                    | ERead(b, _, _), Some recv, CallKind.Method when obj.ReferenceEquals(b, recv) ->
                        visitExpr t
                        if not abort then
                            for arg in args do if not abort then visitExpr arg
                    | _ ->
                        visitExpr t
                        if not abort then
                            match r with Some recv -> visitExpr recv | None -> ()
                        if not abort then
                            for arg in args do if not abort then visitExpr arg
                | EAwait _ | EYield _ | EYieldStar _ -> abort <- true
                | EUnary(_, v) -> visitExpr v
                | EAssign(EVar _, v) -> visitExpr v
                | EAssign _ -> abort <- true
                | EBinary(op, a, b) ->
                    if requireProfitable then
                        match op with
                        | Js.Lang.Ast.Add | Js.Lang.Ast.Sub | Js.Lang.Ast.Mul | Js.Lang.Ast.Div | Js.Lang.Ast.Mod
                        | Js.Lang.Ast.BitAnd | Js.Lang.Ast.BitOr | Js.Lang.Ast.BitXor
                        | Js.Lang.Ast.Shl | Js.Lang.Ast.Shr | Js.Lang.Ast.UShr -> arithmetic <- arithmetic + 1
                        | _ -> ()
                    visitExpr a
                    if not abort then visitExpr b
                | EConditional(c, t, f) ->
                    visitExpr c
                    if not abort then visitExpr t
                    if not abort then visitExpr f
        and visitStmt s =
            if bump () then
                match s with
                | SExpr e | SThrow e -> visitExpr e
                | SReturn v -> match v with Some value -> visitExpr value | None -> ()
                | SDeferredBody(refs, _) ->
                    visited <- visited + refs.Length
                    if effectiveMaxNodes > 0 && visited > effectiveMaxNodes then abort <- true
                | SBlock ss | SLabel(_, ss) -> visitStmts ss
                | SWith _ | SExportNamed _ | SExportDefault _ -> abort <- true
                | SVarDecl ds ->
                    for d in ds do
                        if bump () then
                            match d.Value with Some v -> visitExpr v | None -> ()
                | SFunctionDecl(_, child) ->
                    if child.Kind <> Ordinary then abort <- true
                | SIf(c, t, f) ->
                    visitExpr c
                    if not abort then visitStmts t
                    if not abort then
                        match f with Some otherwise -> visitStmts otherwise | None -> ()
                | STry(ss, c, f) ->
                    visitStmts ss
                    if not abort then
                        match c with
                        | Some clause ->
                            if bump () then visitStmts clause.Body
                        | None -> ()
                    if not abort then
                        match f with Some finallyBody -> visitStmts finallyBody | None -> ()
                | SSwitch(e, cases) ->
                    visitExpr e
                    for c in cases do
                        if not abort then
                            match c.Test with Some test -> visitExpr test | None -> ()
                        if not abort then visitStmts c.Body
                | SLoop(_, _, i, c, step, ss) ->
                    hasLoop <- true
                    match i with Some initial -> visitStmt initial | None -> ()
                    if not abort then
                        match c with Some condition -> visitExpr condition | None -> ()
                    if not abort then
                        match step with Some increment -> visitExpr increment | None -> ()
                    if not abort then visitStmts ss
                | SBreak _ | SContinue _ -> ()
        and visitStmts ss =
            for s in ss do
                if not abort then visitStmt s
        visitStmts fn.Body
        if abort then false
        elif requireProfitable && not hasLoop && (visited < 48 || ((callCount + slowOpCount) > 0 && (callCount + slowOpCount) * 12 >= visited)) then
            false
        elif requireProfitable && not hasLoop && arithmetic = 0 && callCount >= 4 && visited >= 150 then
            false
        elif requireProfitable && hasLoop && arithmetic = 0 && callCount >= 3 then
            false
        elif requireProfitable && hasLoop && callCount >= 4 && callCount * 10 >= visited then
            false
        elif requireProfitable && hasLoop && allocCount >= 4 && allocCount * 12 >= visited then
            false
        else true

/// Bound the work of lowering the entire continuation, but judge the hot
/// iteration itself before cold statements can dilute its operation density.
let isTierLoopWorthProbing (maxNodes: int) (backedgeThreshold: int) (siteId: int) (fn: FuncDef) : bool =
    if fn.Kind <> Ordinary then false
    else
        let requireProfitable = backedgeThreshold >= 100
        let effectiveMaxNodes = if requireProfitable && maxNodes > 600 then 600 else maxNodes
        let maxScanSteps = if requireProfitable then max 1500 (effectiveMaxNodes * 3) else 0
        let mutable visited = 0
        let mutable scanSteps = 0
        let mutable callCount = 0
        let mutable allocCount = 0
        let mutable slowOpCount = 0
        let mutable abort = false
        let mutable foundLoop = false
        let mutable childNodes = 0
        let mutable arithmetic = 0
        let mutable writes = 0
        let mutable namedReads = 0
        let dominated condition =
            // Null-terminated traversals often have no arithmetic. Count the
            // named reads (including the test) that can use guarded ICs, but
            // don't let them offset allocations, deletes or excess calls.
            let traversal =
                match condition with
                | Some (EBinary((Js.Lang.Ast.Ne | Js.Lang.Ast.StrictNe), ELiteral LNull, _))
                | Some (EBinary((Js.Lang.Ast.Ne | Js.Lang.Ast.StrictNe), _, ELiteral LNull)) ->
                    allocCount = 0 && slowOpCount = 0 && namedReads >= callCount + writes
                | _ -> false
            // Count useful work, not the JSIR temporaries for moving values.
            // A constructor incurs both a call and an allocation. A single
            // accumulator update still justifies one callback, not a chain.
            requireProfitable && arithmetic < callCount + allocCount + slowOpCount + writes && not traversal
        let bump () =
            visited <- visited + 1
            if effectiveMaxNodes > 0 && visited + childNodes > effectiveMaxNodes then abort <- true
            not abort
        let bumpScan () =
            if maxScanSteps > 0 then
                scanSteps <- scanSteps + 1
                if scanSteps > maxScanSteps then abort <- true
            not abort
        let rec visitKey k =
            if bump () then
                match k with
                | Private _ -> abort <- true
                | Computed e -> visitExpr e
                | Named _ -> ()
        and visitExpr e =
            if bump () then
                match e with
                | EVar _ | ELiteral _ | EThis | EGlobalThis -> ()
                | EIntrinsic Js.Lang.Ast.DirectEval
                | EIntrinsic Js.Lang.Ast.NamedEvaluation
                | EIntrinsic Js.Lang.Ast.CallWithThis -> abort <- true
                | EIntrinsic intrinsic ->
                    match realmIntrinsicIndex intrinsic with
                    | ValueSome _ -> abort <- true
                    | ValueNone -> ()
                | EFunction child -> visitChild child
                | EObject props ->
                    if requireProfitable then allocCount <- allocCount + 1
                    let mutable rest = props
                    while not abort && not rest.IsEmpty do
                        let k, v = rest.Head
                        visitKey k
                        if not abort then visitExpr v
                        rest <- rest.Tail
                | EArray items | ESequence items ->
                    match e with
                    | EArray _ when requireProfitable -> allocCount <- allocCount + 1
                    | _ -> ()
                    visitExprs items
                | EBuiltinCall(name, args) ->
                    if not (Set.contains name safeTierBuiltinNames) then abort <- true
                    else visitExprs args
                | ERead(EIntrinsic Js.Lang.Ast.DirectEval, Computed(ELiteral(LNumber n)), false) ->
                    if not (Set.contains n safeRealmIntrinsicIndices) then abort <- true
                | ERead(_, _, true) -> abort <- true
                | ERead(b, k, false) ->
                    match k with Named _ -> namedReads <- namedReads + 1 | _ -> ()
                    visitExpr b
                    if not abort then visitKey k
                | EDelete(b, k) ->
                    if requireProfitable then slowOpCount <- slowOpCount + 1
                    visitExpr b
                    if not abort then visitKey k
                | EWrite(b, k, v, _) ->
                    if requireProfitable then writes <- writes + 1
                    visitExpr b
                    if not abort then visitKey k
                    if not abort then visitExpr v
                | RealmIntrinsicCall Js.Lang.Ast.TdzError args
                | RealmIntrinsicCall Js.Lang.Ast.MakeArguments args -> visitExprs args
                | ECall(_, _, _, _, true) -> abort <- true
                | ECall(t, r, args, kind, false) ->
                    if requireProfitable then
                        callCount <- callCount + 1
                        if kind = CallKind.Construct then allocCount <- allocCount + 1
                    visitExpr t
                    if not abort then
                        match t, r, kind with
                        | ERead(b, _, _), Some recv, CallKind.Method when obj.ReferenceEquals(b, recv) -> ()
                        | _, Some recv, _ -> visitExpr recv
                        | _ -> ()
                    visitExprs args
                | EAwait _ | EYield _ | EYieldStar _ -> abort <- true
                | EUnary(_, v) -> visitExpr v
                | EAssign(EVar _, v) -> visitExpr v
                | EAssign _ -> abort <- true
                | EBinary(op, a, b) ->
                    if requireProfitable then
                        match op with
                        | Js.Lang.Ast.Add | Js.Lang.Ast.Sub | Js.Lang.Ast.Mul | Js.Lang.Ast.Div | Js.Lang.Ast.Mod
                        | Js.Lang.Ast.BitAnd | Js.Lang.Ast.BitOr | Js.Lang.Ast.BitXor
                        | Js.Lang.Ast.Shl | Js.Lang.Ast.Shr | Js.Lang.Ast.UShr -> arithmetic <- arithmetic + 1
                        | _ -> ()
                    visitExpr a
                    if not abort then visitExpr b
                | EConditional(c, t, f) ->
                    visitExpr c
                    if not abort then visitExpr t
                    if not abort then visitExpr f
        and visitExprs items =
            match items with
            | item :: rest when not abort ->
                visitExpr item
                visitExprs rest
            | _ -> ()
        and visitChild (child: FuncDef) =
            if child.Kind <> Ordinary then abort <- true
            elif requireProfitable then
                // HL compiles nested closures eagerly. Charge their code to the
                // budget, not to the operation mix of the enclosing iteration.
                let start, calls, allocs, slowOps = visited, callCount, allocCount, slowOpCount
                let outerOps, outerWrites = arithmetic, writes
                visitStmts child.Body
                childNodes <- childNodes + visited - start
                visited <- start
                callCount <- calls
                allocCount <- allocs + 1
                slowOpCount <- slowOps
                arithmetic <- outerOps
                writes <- outerWrites
        and visitStmt s =
            if bump () then
                match s with
                | SExpr e | SThrow e -> visitExpr e
                | SReturn v -> match v with Some value -> visitExpr value | None -> ()
                | SDeferredBody(_, body) when requireProfitable ->
                    // Free-variable counts do not bound the work of parsing and
                    // compiling a lazy body. Never force one to size an OSR probe.
                    if body.IsValueCreated then visitStmts body.Value
                    else abort <- true
                | SDeferredBody(refs, _) ->
                    visited <- visited + refs.Length
                    if effectiveMaxNodes > 0 && visited > effectiveMaxNodes then abort <- true
                | SBlock ss | SLabel(_, ss) -> visitStmts ss
                | SWith _ | SExportNamed _ | SExportDefault _ -> abort <- true
                | SVarDecl ds ->
                    let mutable rest = ds
                    while not rest.IsEmpty && bump () do
                        match rest.Head.Value with Some v -> visitExpr v | None -> ()
                        rest <- rest.Tail
                | SFunctionDecl(_, child) -> visitChild child
                | SIf(c, t, f) ->
                    visitExpr c
                    if not abort then visitStmts t
                    if not abort then
                        match f with Some otherwise -> visitStmts otherwise | None -> ()
                | STry(ss, c, f) ->
                    visitStmts ss
                    if not abort then
                        match c with
                        | Some clause ->
                            if bump () then visitStmts clause.Body
                        | None -> ()
                    if not abort then
                        match f with Some finallyBody -> visitStmts finallyBody | None -> ()
                | SSwitch(e, cases) ->
                    visitExpr e
                    let mutable rest = cases
                    while not abort && not rest.IsEmpty do
                        let c = rest.Head
                        match c.Test with Some test -> visitExpr test | None -> ()
                        if not abort then visitStmts c.Body
                        rest <- rest.Tail
                | SLoop(_, _, i, c, step, ss) ->
                    match i with Some initial -> visitStmt initial | None -> ()
                    if not abort then
                        match c with Some condition -> visitExpr condition | None -> ()
                    if not abort then
                        match step with Some increment -> visitExpr increment | None -> ()
                    if not abort then visitStmts ss
                | SBreak _ | SContinue _ -> ()
        and visitStmts ss =
            match ss with
            | s :: rest when not abort ->
                visitStmt s
                visitStmts rest
            | _ -> ()
        // Mirror the resumable paths and count only the loop and its continuation.
        let rec scanTail ss =
            match ss with
            | [] -> ()
            | _ when not (bumpScan ()) -> ()
            | SLoop(s, (While | For | DoWhile), _, cond, step, body) :: rest when s = siteId ->
                foundLoop <- true
                if bump () then
                    match cond with Some c -> visitExpr c | None -> ()
                    if not abort then
                        match step with Some st -> visitExpr st | None -> ()
                    // Counting to the next callback is not work in the body.
                    arithmetic <- 0
                    if not abort then visitStmts body
                    if dominated cond then abort <- true
                    if not abort then visitStmts rest
            | SLoop(s, _, _, _, _, _) :: _ when s = siteId ->
                abort <- true
            | (SBlock inner | SLabel(_, inner)) :: rest ->
                scanTail inner
                if foundLoop then
                    if not abort then visitStmts rest
                elif not abort then
                    scanTail rest
            | SIf(_, thn, elsOpt) :: rest ->
                scanTail thn
                if foundLoop then
                    if not abort then visitStmts rest
                else
                    match elsOpt with
                    | Some els when not abort ->
                        scanTail els
                        if foundLoop then
                            if not abort then visitStmts rest
                        elif not abort then
                            scanTail rest
                    | _ ->
                        if not abort then scanTail rest
            | SLoop(_, (While | For | DoWhile), _, outerCond, outerStep, outerBody) :: rest ->
                scanTail outerBody
                if foundLoop then
                    if not abort && bump () then
                        match outerStep with Some st -> visitExpr st | None -> ()
                    if not abort then
                        match outerCond with Some c -> visitExpr c | None -> ()
                    if not abort then
                        match outerStep with Some st -> visitExpr st | None -> ()
                    if not abort then visitStmts outerBody
                    if not abort then visitStmts rest
                elif not abort then
                    scanTail rest
            | STry(body, handler, finalizer) :: rest ->
                scanTail body
                match handler with
                | Some clause when not abort ->
                    if foundLoop then
                        if bump () then visitStmts clause.Body
                    else scanTail clause.Body
                | _ -> ()
                if foundLoop then
                    if not abort && bump () then
                        match finalizer with Some f -> visitStmts f | None -> ()
                    if not abort then visitStmts rest
                elif not abort then scanTail rest
            | _ :: rest ->
                scanTail rest
        scanTail fn.Body
        // The continuation still consumes the node budget, but cold calls
        // after the loop run once, not on every taken backedge.
        foundLoop && not abort

let checkTierFunctionPreEligibilityForThresholdWithEnvs (maxNodes: int) (callThreshold: int) (allowedGlobals: Set<string>) (localEnvs: Map<string, int * bool>) (parentEnvs: Map<string, int * int * bool>) (fn: FuncDef) : Result<unit, string> =
    match validateTierFunctionCore false maxNodes (callThreshold >= 100) allowedGlobals localEnvs parentEnvs fn with
    | Ok _ -> Ok ()
    | Error reason -> Error reason

let isTierFunctionPreEligibleForThresholdWithEnvs (maxNodes: int) (callThreshold: int) (allowedGlobals: Set<string>) (localEnvs: Map<string, int * bool>) (parentEnvs: Map<string, int * int * bool>) (fn: FuncDef) : bool =
    match validateTierFunctionCore false maxNodes (callThreshold >= 100) allowedGlobals localEnvs parentEnvs fn with
    | Ok _ -> true
    | Error _ -> false

let checkTierFunctionPreEligibilityWithEnvs (maxNodes: int) (allowedGlobals: Set<string>) (localEnvs: Map<string, int * bool>) (parentEnvs: Map<string, int * int * bool>) (fn: FuncDef) : Result<unit, string> =
    checkTierFunctionPreEligibilityForThresholdWithEnvs maxNodes 0 allowedGlobals localEnvs parentEnvs fn

let isTierFunctionPreEligibleWithEnvs (maxNodes: int) (allowedGlobals: Set<string>) (localEnvs: Map<string, int * bool>) (parentEnvs: Map<string, int * int * bool>) (fn: FuncDef) : bool =
    isTierFunctionPreEligibleForThresholdWithEnvs maxNodes 0 allowedGlobals localEnvs parentEnvs fn

let checkTierLoopPreEligibilityWithEnvs (maxNodes: int) (allowedGlobals: Set<string>) (localEnvs: Map<string, int * bool>) (parentEnvs: Map<string, int * int * bool>) (fn: FuncDef) (loop: Stmt) (locals: string list) : Result<unit, string> =
    match validateTierLoopCore false maxNodes allowedGlobals localEnvs parentEnvs fn loop locals with
    | Ok _ -> Ok ()
    | Error reason -> Error reason

let isTierLoopPreEligibleWithEnvs (maxNodes: int) (allowedGlobals: Set<string>) (localEnvs: Map<string, int * bool>) (parentEnvs: Map<string, int * int * bool>) (fn: FuncDef) (loop: Stmt) (locals: string list) : bool =
    match validateTierLoopCore false maxNodes allowedGlobals localEnvs parentEnvs fn loop locals with
    | Ok _ -> true
    | Error _ -> false

let checkTierFunctionEligibilityWithEnvs (allowedGlobals: Set<string>) (localEnvs: Map<string, int * bool>) (parentEnvs: Map<string, int * int * bool>) (fn: FuncDef) : Result<unit, string> =
    match validateTierFunction allowedGlobals localEnvs parentEnvs fn with
    | Ok _ -> Ok ()
    | Error reason -> Error reason

let isTierFunctionEligibleWithEnvs (allowedGlobals: Set<string>) (localEnvs: Map<string, int * bool>) (parentEnvs: Map<string, int * int * bool>) (fn: FuncDef) : bool =
    match validateTierFunction allowedGlobals localEnvs parentEnvs fn with
    | Ok _ -> true
    | Error _ -> false

let checkTierFunctionEligibilityWithEnv (allowedGlobals: Set<string>) (parentEnvs: Map<string, int * int * bool>) (fn: FuncDef) : Result<unit, string> =
    checkTierFunctionEligibilityWithEnvs allowedGlobals Map.empty parentEnvs fn

let isTierFunctionEligibleWithEnv (allowedGlobals: Set<string>) (parentEnvs: Map<string, int * int * bool>) (fn: FuncDef) : bool =
    isTierFunctionEligibleWithEnvs allowedGlobals Map.empty parentEnvs fn

let checkTierFunctionEligibility (allowedGlobals: Set<string>) (fn: FuncDef) : Result<unit, string> =
    checkTierFunctionEligibilityWithEnv allowedGlobals Map.empty fn

let isTierFunctionEligible (allowedGlobals: Set<string>) (fn: FuncDef) : bool =
    isTierFunctionEligibleWithEnv allowedGlobals Map.empty fn

let checkTierLoopEligibilityWithEnvs (allowedGlobals: Set<string>) (localEnvs: Map<string, int * bool>) (parentEnvs: Map<string, int * int * bool>) (fn: FuncDef) (loop: Stmt) (locals: string list) : Result<unit, string> =
    match validateTierLoop allowedGlobals localEnvs parentEnvs fn loop locals with
    | Ok _ -> Ok ()
    | Error reason -> Error reason

let isTierLoopEligibleWithEnvs (allowedGlobals: Set<string>) (localEnvs: Map<string, int * bool>) (parentEnvs: Map<string, int * int * bool>) (fn: FuncDef) (loop: Stmt) (locals: string list) : bool =
    match validateTierLoop allowedGlobals localEnvs parentEnvs fn loop locals with
    | Ok _ -> true
    | Error _ -> false

let checkTierLoopEligibilityWithEnv (allowedGlobals: Set<string>) (parentEnvs: Map<string, int * int * bool>) (fn: FuncDef) (loop: Stmt) (locals: string list) : Result<unit, string> =
    checkTierLoopEligibilityWithEnvs allowedGlobals Map.empty parentEnvs fn loop locals

let isTierLoopEligibleWithEnv (allowedGlobals: Set<string>) (parentEnvs: Map<string, int * int * bool>) (fn: FuncDef) (loop: Stmt) (locals: string list) : bool =
    isTierLoopEligibleWithEnvs allowedGlobals Map.empty parentEnvs fn loop locals

let checkTierLoopEligibility (allowedGlobals: Set<string>) (fn: FuncDef) (loop: Stmt) (locals: string list) : Result<unit, string> =
    checkTierLoopEligibilityWithEnv allowedGlobals Map.empty fn loop locals

let isTierLoopEligible (allowedGlobals: Set<string>) (fn: FuncDef) (loop: Stmt) (locals: string list) : bool =
    isTierLoopEligibleWithEnv allowedGlobals Map.empty fn loop locals

let private compileValidatedTierEntry (fn: FuncDef, label, parameters, initialized, body, normalizeThis, readsReceiver, localEnvs, parentEnvs, osrIterations) =
    try
        let isOsr = Option.isSome osrIterations
        let envSlotCount = Map.count localEnvs
        let needsEnv = envSlotCount > 0
        let needsParentEnvVar = not needsEnv && not (Map.isEmpty parentEnvs)
        ensureTierEnvBuiltinFacts ()
        let b4EnvIdentOpt =
            if needsEnv then Some (fresh "$b4$env")
            elif needsParentEnvVar then Some (fresh "$b4$parentEnv")
            else None
        let stackInitialized = initialized |> Set.filter (fun name -> not (Map.containsKey name localEnvs))
        let stackParams = parameters |> List.filter (fun name -> not (Map.containsKey name localEnvs))
        let restInLocalEnv =
            if isOsr then None
            else
                fn.RestParameter
                |> Option.bind (fun name ->
                    Map.tryFind name localEnvs |> Option.map (fun (slot, _) -> slot))
        let selfInLocalEnv =
            if isOsr then None
            else
                fn.SelfBinding
                |> Option.bind (fun name ->
                    Map.tryFind name localEnvs |> Option.map (fun (slot, _) -> slot))
        let stackRest =
            if isOsr then Set.empty
            else
                match fn.RestParameter with
                | Some name when not (Map.containsKey name localEnvs) -> Set.singleton name
                | _ -> Set.empty
        let stackCallee = if isOsr then None else fn.CalleeBinding
        let stackSelf =
            if isOsr then None
            else
                match fn.SelfBinding with
                | Some name when not (Map.containsKey name localEnvs) -> Some name
                | _ -> None
        let scope =
            Set.union (Set.union (Set.ofList stackParams) stackInitialized) stackRest
            |> fun names -> match stackCallee with Some callee -> Set.add callee names | None -> names
            |> fun names -> match stackSelf with Some selfName -> Set.add selfName names | None -> names
        let ctx = {
            emptyCtx () with
                ScopeNames = scope
                ResumedIterations = Option.defaultValue [] osrIterations
                LocalEnvs = localEnvs
                ParentEnvs = parentEnvs
                B4EnvVar = b4EnvIdentOpt
                FromBaseline = true
                IsStrict = fn.IsStrict
        }
        let lowered = runLower (lowerStmtList ctx body)
        let withLocals =
            (stackInitialized, lowered)
            ||> Set.foldBack (fun name rest -> bindLocal ctx name (HL.Lit HL.LUndefined) rest)
        let withRestAndLocals =
            if isOsr then withLocals
            else
                match fn.RestParameter with
                | Some name when not (Map.containsKey name localEnvs) ->
                    HL.Let([id name], restParameterArray fn.Parameters.Length, withLocals)
                | _ -> withLocals
        let withSelf =
            match stackSelf with
            | Some selfName ->
                HL.Let([id selfName], builtin "baseline_closure_env" [HL.Lit(HL.LInt 0L)], withRestAndLocals)
            | None -> withRestAndLocals
        let withCallee =
            match stackCallee with
            | Some callee ->
                HL.Let([id callee], builtin "baseline_closure_env" [HL.Lit(HL.LInt 0L)], withSelf)
            | None -> withSelf
        let bindParentEnvFromCallee (b4EnvId: Ident) (inner: HL.Expr) =
            let calleeId = fresh "parentCalleeFn"
            HL.Let([calleeId], builtin "baseline_closure_env" [HL.Lit(HL.LInt 0L)], HL.Let([b4EnvId], closureParent calleeId, inner))
        let paramIdents, withEnvSetup =
            match b4EnvIdentOpt with
            | None ->
                List.map id parameters, withCallee
            | Some b4EnvId when needsParentEnvVar ->
                List.map id parameters, bindParentEnvFromCallee b4EnvId withCallee
            | Some b4EnvId when isOsr ->
                (List.map id parameters) @ [b4EnvId], withCallee
            | Some b4EnvId ->
                let paramPairs =
                    parameters
                    |> List.map (fun name ->
                        match Map.tryFind name localEnvs with
                        | Some (slot, _) ->
                            let incomingParam = fresh ("param_" + name)
                            incomingParam, Some (slot, incomingParam)
                        | None ->
                            id name, None)
                let withSelfEnvStores =
                    match selfInLocalEnv with
                    | Some slot ->
                        HL.Seq(writeB4EnvSlot b4EnvId 0 slot (builtin "baseline_closure_env" [HL.Lit(HL.LInt 0L)]), withCallee)
                    | None -> withCallee
                let withRestStores =
                    match restInLocalEnv with
                    | Some slot ->
                        HL.Seq(writeB4EnvSlot b4EnvId 0 slot (restParameterArray fn.Parameters.Length), withSelfEnvStores)
                    | None -> withSelfEnvStores
                let withParamStores =
                    (paramPairs, withRestStores)
                    ||> List.foldBack (fun (_, storeOpt) rest ->
                        match storeOpt with
                        | Some (slot, incomingParam) ->
                            HL.Seq(writeB4EnvSlot b4EnvId 0 slot (HL.Var incomingParam), rest)
                        | None -> rest)
                let withAlloc =
                    allocateB4Env (builtin "baseline_closure_env" [HL.Lit(HL.LInt 0L)]) envSlotCount b4EnvId withParamStores
                List.map fst paramPairs, withAlloc
        let receiver = id "this"
        let receiverParam, bodyExpr =
            if normalizeThis && readsReceiver && not fn.IsStrict then
                let incoming = fresh "incomingThis"
                incoming, HL.Let([receiver], sloppyReceiver incoming, withEnvSetup)
            else receiver, withEnvSetup
        let entry = genStated label Js.IR.Types.ValueKind.Value
        let pars = HL.Params.withThis receiverParam paramIdents
        let prog = { HL.Main = HL.LetRec([entry, pars, None, bodyExpr], HL.Var entry) }
        Ok(requireJavaScriptHighLangModule "baseline-tier-entry" prog, toLabel entry)
    with UnsupportedJsIrToHl reason -> Error reason

/// A single escaping ordinary JS entry. Its label is compiler-generated from
/// canonical identity, never a source-level binding (which might shadow a free
/// name, or resolve to a different function in the baseline environment).
let tryCompileTierFunctionWithEnvs (allowedGlobals: Set<string>) (localEnvs: Map<string, int * bool>) (parentEnvs: Map<string, int * int * bool>) (fn: FuncDef) =
    match validateTierFunction allowedGlobals localEnvs parentEnvs fn with
    | Error reason -> Error reason
    | Ok validated -> compileValidatedTierEntry validated

let tryCompileTierFunctionWithEnv (allowedGlobals: Set<string>) (parentEnvs: Map<string, int * int * bool>) (fn: FuncDef) =
    tryCompileTierFunctionWithEnvs allowedGlobals Map.empty parentEnvs fn

let tryCompileTierFunctionWithGlobals (allowedGlobals: Set<string>) (fn: FuncDef) =
    tryCompileTierFunctionWithEnv allowedGlobals Map.empty fn

let tryCompileTierFunction (fn: FuncDef) =
    tryCompileTierFunctionWithGlobals Set.empty fn

/// At the taken backedge, the initializer and previous iteration (including
/// its update/test) have already executed. Resume using the original loop form
/// minus its initializer, followed by the original continuation. Thus `continue`
/// still flows through the update; a do-while starts at its already-tested body.
/// Enclosing iterations and protected regions resume at their remaining bodies.
let tryCompileTierLoopWithEnvs (allowedGlobals: Set<string>) (localEnvs: Map<string, int * bool>) (parentEnvs: Map<string, int * int * bool>) (fn: FuncDef) (loop: Stmt) (locals: string list) =
    match validateTierLoop allowedGlobals localEnvs parentEnvs fn loop locals with
    | Error reason -> Error reason
    | Ok validated -> compileValidatedTierEntry validated

let tryCompileTierLoopWithEnv (allowedGlobals: Set<string>) (parentEnvs: Map<string, int * int * bool>) (fn: FuncDef) (loop: Stmt) (locals: string list) =
    tryCompileTierLoopWithEnvs allowedGlobals Map.empty parentEnvs fn loop locals

let tryCompileTierLoopWithGlobals (allowedGlobals: Set<string>) (fn: FuncDef) (loop: Stmt) (locals: string list) =
    tryCompileTierLoopWithEnv allowedGlobals Map.empty fn loop locals

let tryCompileTierLoop (fn: FuncDef) (loop: Stmt) (locals: string list) =
    tryCompileTierLoopWithGlobals Set.empty fn loop locals
