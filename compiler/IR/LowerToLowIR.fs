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
let mutable funcTableRegister: (int64 -> int) = fun _ -> 0
let mutable funcTablePatch: (int -> int64 -> unit) = fun _ _ -> ()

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

/// Track funcTable indices for Linearity continuation functions
let mutable private linearityFuncTableIndices = System.Collections.Generic.Dictionary<string, int>()

/// Map function Ident → user-visible parameter count (for function.length)
let mutable private funcUserParamCounts = System.Collections.Generic.Dictionary<Ident, int>()

/// Map function Ident → JS name string (for function.name)
let mutable private funcJsNames = System.Collections.Generic.Dictionary<Ident, string>()

/// Function JS names to pre-seed before lowering. QuoteLang runtime builders use
/// this to keep object-definition code declarative while closure allocation still
/// writes the normal function metadata at creation time.
let mutable preseedFunctionNames: (string * string) list = []

/// Callback to allocate a permanent string on the heap (set by js/Compile before lowering)
let mutable allocPermanentString: (string -> int64) = fun _ -> 3L

/// Get all Linearity funcTable indices for patching after compilation
let getLinearityFuncTableIndices() =
    linearityFuncTableIndices |> Seq.map (|KeyValue|) |> Map.ofSeq


/// Reserve a funcTable slot for a Linearity function and return the Smi-encoded index
let private reserveFuncTableSlot (funcName: string) : int64 =
    match linearityFuncTableIndices.TryGetValue(funcName) with
    | true, idx -> (int64 idx <<< 3) ||| 1L  // already reserved, return Smi
    | false, _ ->
        let idx = funcTableRegister 0L  // reserve slot with dummy address
        linearityFuncTableIndices.[funcName] <- idx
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
    /// The function of each closure variable of the program (collectClosureFunctions).
    ClosureFunctions: System.Collections.Generic.Dictionary<Ident, Ident>
    /// Direct-call target env-param metadata. Runtime closure values encode this
    /// bit so generic fn_apply can decide whether the closure itself is an env arg.
    FuncEnvParams: System.Collections.Generic.Dictionary<Ident, bool>
    /// Functions that can use the cheaper internal direct-call ABI even when the
    /// enclosing module uses JS-call convention at public/closure boundaries.
    DirectCallFuncs: System.Collections.Generic.HashSet<Ident>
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
}

type private LinearPrimCseKey = {
    Prim: Low.Primop
    Args: Low.Atom list
}

type private LinearPrimCse = System.Collections.Generic.Dictionary<LinearPrimCseKey, Low.VReg>

type private LowerWorkItem =
    | LowerExpr of LowerCtx * LinearPrimCse * LExpr * (Low.Expr -> unit)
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

/// Check if an expression contains AppCont to a specific continuation
let rec containsAppCont (contName: Ident) (e: LExpr) : bool =
    match e with
    | LAppCont(name, _) -> name = contName
    | LLetVal(_, _, body) -> containsAppCont contName body
    | LLetPrim(_, _, _, body) -> containsAppCont contName body
    | LLetLoad(_, _, _, _, body) -> containsAppCont contName body
    | LStore(_, _, _, body) -> containsAppCont contName body
    | LLetAllocBox(_, _, body) -> containsAppCont contName body
    | LLetLoadBox(_, _, body) -> containsAppCont contName body
    | LStoreBox(_, _, body) -> containsAppCont contName body
    | LLetMakeClosure(_, _, _, body) -> containsAppCont contName body
    | LLetEnvGet(_, _, _, body) -> containsAppCont contName body
    | LLetJsPropGet(_, _, _, body) -> containsAppCont contName body
    | LJsPropSet(_, _, _, body) -> containsAppCont contName body
    | LLetJsPropGetDyn(_, _, _, body) -> containsAppCont contName body
    | LJsPropSetDyn(_, _, _, body) -> containsAppCont contName body
    | LLetJsNewArray(_, _, body) -> containsAppCont contName body
    | LLetFuncAddr(_, _, body) -> containsAppCont contName body
    | LLetICGet(_, _, _, _, body) -> containsAppCont contName body
    | LPushCatch(_, body) -> containsAppCont contName body
    | LPopCatch body -> containsAppCont contName body
    | LLetCont(_, _, _, contBody, body) -> containsAppCont contName contBody || containsAppCont contName body
    | LIfTaggedBool(_, thn, els)
    | LIfRawBool(_, thn, els) -> containsAppCont contName thn || containsAppCont contName els
    | LCall(_, _, _, body) -> containsAppCont contName body
    | LCallIndirect(_, _, _, body) -> containsAppCont contName body
    | LJsCall(_, _, _, body) -> containsAppCont contName body
    | LJsCallIndirect(_, _, _, body) -> containsAppCont contName body
    | LJsClosureCall(_, _, _, body) -> containsAppCont contName body
    | LInternalClosureCall(_, _, _, body) -> containsAppCont contName body
    | LTry(body, catches, catchAll) ->
        containsAppCont contName body ||
        catches |> List.exists (fun (_, _, h) -> containsAppCont contName h) ||
        catchAll |> Option.exists (containsAppCont contName)
    | LThrow _ | LHalt _ -> false

/// Count how many times a continuation name appears in AppCont calls within an expression
let rec countAppCont (contName: Ident) (e: LExpr) : int =
    match e with
    | LAppCont(name, _) -> if name = contName then 1 else 0
    | LLetVal(_, _, body) | LLetPrim(_, _, _, body)
    | LLetLoad(_, _, _, _, body) | LStore(_, _, _, body)
    | LLetAllocBox(_, _, body) | LLetLoadBox(_, _, body) | LStoreBox(_, _, body)
    | LLetMakeClosure(_, _, _, body) | LLetEnvGet(_, _, _, body)
    | LLetJsPropGet(_, _, _, body) | LJsPropSet(_, _, _, body)
    | LLetJsPropGetDyn(_, _, _, body) | LJsPropSetDyn(_, _, _, body)
    | LLetJsNewArray(_, _, body)
    | LLetFuncAddr(_, _, body) | LLetICGet(_, _, _, _, body)
    | LPushCatch(_, body) | LPopCatch body
    | LCall(_, _, _, body) | LCallIndirect(_, _, _, body)
    | LJsCall(_, _, _, body) | LJsCallIndirect(_, _, _, body)
    | LJsClosureCall(_, _, _, body)
    | LInternalClosureCall(_, _, _, body) ->
        countAppCont contName body
    | LLetCont(_, _, _, contBody, body) ->
        countAppCont contName contBody + countAppCont contName body
    | LIfTaggedBool(_, thn, els)
    | LIfRawBool(_, thn, els) ->
        countAppCont contName thn + countAppCont contName els
    | LTry(body, catches, catchAll) ->
        countAppCont contName body +
        (catches |> List.sumBy (fun (_, _, h) -> countAppCont contName h)) +
        (catchAll |> Option.map (countAppCont contName) |> Option.defaultValue 0)
    | LThrow _ | LHalt _ -> 0

let rec private countAppContInCurrentContinuation (contName: Ident) (e: LExpr) : int =
    match e with
    | LAppCont(name, _) -> if name = contName then 1 else 0
    | LLetVal(_, _, body) | LLetPrim(_, _, _, body)
    | LLetLoad(_, _, _, _, body) | LStore(_, _, _, body)
    | LLetAllocBox(_, _, body) | LLetLoadBox(_, _, body) | LStoreBox(_, _, body)
    | LLetMakeClosure(_, _, _, body) | LLetEnvGet(_, _, _, body)
    | LLetJsPropGet(_, _, _, body) | LJsPropSet(_, _, _, body)
    | LLetJsPropGetDyn(_, _, _, body) | LJsPropSetDyn(_, _, _, body)
    | LLetJsNewArray(_, _, body)
    | LLetFuncAddr(_, _, body) | LLetICGet(_, _, _, _, body)
    | LPushCatch(_, body) | LPopCatch body
    | LCall(_, _, _, body) | LCallIndirect(_, _, _, body)
    | LJsCall(_, _, _, body) | LJsCallIndirect(_, _, _, body)
    | LJsClosureCall(_, _, _, body)
    | LInternalClosureCall(_, _, _, body) ->
        countAppContInCurrentContinuation contName body
    | LLetCont(_, _, _, _nestedContBody, body) ->
        countAppContInCurrentContinuation contName body
    | LIfTaggedBool(_, thn, els)
    | LIfRawBool(_, thn, els) ->
        countAppContInCurrentContinuation contName thn + countAppContInCurrentContinuation contName els
    | LTry(body, catches, catchAll) ->
        countAppContInCurrentContinuation contName body +
        (catches |> List.sumBy (fun (_, _, h) -> countAppContInCurrentContinuation contName h)) +
        (catchAll |> Option.map (countAppContInCurrentContinuation contName) |> Option.defaultValue 0)
    | LThrow _ | LHalt _ -> 0

/// The function of each closure variable of `e` (`LLetMakeClosure(v, f, ..)`): a call through `v`
/// returns what `f` returns. A closure captured by another function keeps its variable's name there.
let collectClosureFunctions (e: LExpr) (found: System.Collections.Generic.Dictionary<Ident, Ident>) : unit =
    let rec scan (e: LExpr) =
        match e with
        | LLetMakeClosure(v, f, _, body) -> found.[v] <- f; scan body
        | LLetVal(_, _, body) | LLetPrim(_, _, _, body)
        | LLetLoad(_, _, _, _, body) | LStore(_, _, _, body)
        | LLetAllocBox(_, _, body) | LLetLoadBox(_, _, body) | LStoreBox(_, _, body)
        | LLetEnvGet(_, _, _, body)
        | LLetJsPropGet(_, _, _, body) | LJsPropSet(_, _, _, body)
        | LLetJsPropGetDyn(_, _, _, body) | LJsPropSetDyn(_, _, _, body)
        | LLetJsNewArray(_, _, body)
        | LLetFuncAddr(_, _, body) | LLetICGet(_, _, _, _, body)
        | LPushCatch(_, body) | LPopCatch body
        | LCall(_, _, _, body) | LCallIndirect(_, _, _, body)
        | LJsCall(_, _, _, body) | LJsCallIndirect(_, _, _, body)
        | LJsClosureCall(_, _, _, body)
        | LInternalClosureCall(_, _, _, body) -> scan body
        | LLetCont(_, _, _, contBody, body) -> scan contBody; scan body
        | LIfTaggedBool(_, thn, els)
        | LIfRawBool(_, thn, els) -> scan thn; scan els
        | LTry(body, catches, catchAll) ->
            scan body
            for (_, _, h) in catches do scan h
            catchAll |> Option.iter scan
        | LAppCont _ | LThrow _ | LHalt _ -> ()
    scan e

/// Pre-scan LExpr to find handler continuation names from structured catch pushes.
let scanCatchHandlers (e: LExpr) : System.Collections.Generic.HashSet<string> =
    let handlers = System.Collections.Generic.HashSet<string>()
    let rec scan (e: LExpr) =
        match e with
        | LPushCatch(handler, body) ->
            handlers.Add(Ident.toLabel handler) |> ignore
            scan body
        | LLetVal(_, _, body) | LLetPrim(_, _, _, body)
        | LLetLoad(_, _, _, _, body) | LStore(_, _, _, body)
        | LLetAllocBox(_, _, body) | LLetLoadBox(_, _, body) | LStoreBox(_, _, body)
        | LLetMakeClosure(_, _, _, body) | LLetEnvGet(_, _, _, body)
        | LLetJsPropGet(_, _, _, body) | LJsPropSet(_, _, _, body)
        | LLetJsPropGetDyn(_, _, _, body) | LJsPropSetDyn(_, _, _, body)
        | LLetJsNewArray(_, _, body)
        | LLetFuncAddr(_, _, body) | LLetICGet(_, _, _, _, body)
        | LPushCatch(_, body) | LPopCatch body
        | LCall(_, _, _, body) | LCallIndirect(_, _, _, body)
        | LJsCall(_, _, _, body) | LJsCallIndirect(_, _, _, body)
        | LJsClosureCall(_, _, _, body)
        | LInternalClosureCall(_, _, _, body)
        | LPopCatch body -> scan body
        | LLetCont(_, _, _, contBody, body) -> scan contBody; scan body
        | LIfTaggedBool(_, thn, els)
        | LIfRawBool(_, thn, els) -> scan thn; scan els
        | LTry(body, catches, catchAll) ->
            scan body
            for (_, _, h) in catches do scan h
            catchAll |> Option.iter scan
        | LAppCont _ | LThrow _ | LHalt _ -> ()
    scan e
    handlers

/// Pre-register handler continuation labels in LoopConts.
/// Called before lower() to ensure structured catch pushes can find handler labels.
/// Handler LetConts appear after catch pushes in the CPS tree (stmts wrap children),
/// so we must pre-allocate their VRegs and labels before lowering starts.
let private preRegisterHandlerConts (ctx: LowerCtx) (e: LExpr) =
    if ctx.CatchHandlerConts.Count = 0 then ()
    else
    let rec scan (e: LExpr) =
        match e with
        | LLetCont(name, pars, _, contBody, body) ->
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
                    v)
                ctx.LoopConts.[name] <- (labelName, paramVregs)
                ctx.LoopContsByLabel.[Ident.toLabel name] <- (labelName, paramVregs)
            scan contBody
            scan body
        | LLetVal(_, _, body) | LLetPrim(_, _, _, body)
        | LLetLoad(_, _, _, _, body) | LStore(_, _, _, body)
        | LLetAllocBox(_, _, body) | LLetLoadBox(_, _, body) | LStoreBox(_, _, body)
        | LLetMakeClosure(_, _, _, body) | LLetEnvGet(_, _, _, body)
        | LLetJsPropGet(_, _, _, body) | LJsPropSet(_, _, _, body)
        | LLetJsPropGetDyn(_, _, _, body) | LJsPropSetDyn(_, _, _, body)
        | LLetJsNewArray(_, _, body)
        | LLetFuncAddr(_, _, body) | LLetICGet(_, _, _, _, body)
        | LCall(_, _, _, body) | LCallIndirect(_, _, _, body)
        | LJsCall(_, _, _, body) | LJsCallIndirect(_, _, _, body)
        | LJsClosureCall(_, _, _, body)
        | LInternalClosureCall(_, _, _, body)
        | LPushCatch(_, body)
        | LPopCatch body -> scan body
        | LIfTaggedBool(_, thn, els)
        | LIfRawBool(_, thn, els) -> scan thn; scan els
        | LTry(body, catches, catchAll) ->
            scan body
            for (_, _, h) in catches do scan h
            catchAll |> Option.iter scan
        | LAppCont _ | LThrow _ | LHalt _ -> ()
    scan e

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
/// The six scratch vregs are allocated eagerly (call time, matching the other
/// linear lowerings) and captured by the returned wrapper, which the frame
/// machinery invokes with the fully-lowered continuation.
let private coercibleReadWrapper (ctx: LowerCtx) (objAtom: Low.Atom) : (Low.Expr -> Low.Expr) =
    let tagReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.Int)
    let maskedReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.Int)
    let isNullishReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.Int)
    let isNullReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.Int)
    let errNullReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.Value)
    let errUndefReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.Value)
    // The runtime context lives just below the heap base: field f is at
    // [R14 + (f - ContextSize)] (R14 = heapBase), exactly as Context.loadField and
    // the baseline TypeError trampoline address it. LetHeapLoad(_, _, Lit 0L, d)
    // emits [R14 + d], so d is the field offset minus ContextSize.
    let ctxDisp (fieldOffset: int64) = fieldOffset - int64 RuntimeContextLayout.ContextSize
    fun getThenBody ->
        // tag = objAtom & 7; (tag & 6) == 2 iff tag is null (010) or undefined (011).
        let throwBranch =
            Low.LetPrim(isNullReg, Low.LowOp(ICmp(W64, Eq)), [Low.Vreg tagReg; Low.Lit Tag.Null],
                Low.CaseRawBool(Low.Vreg isNullReg,
                    Low.LetHeapLoad(errNullReg, W64, Low.Lit 0L, ctxDisp typeErrorNullValueOffset,
                        Low.ThrowWithUnwind(Low.Lit 0L, Low.Vreg errNullReg)),
                    Low.LetHeapLoad(errUndefReg, W64, Low.Lit 0L, ctxDisp typeErrorUndefinedValueOffset,
                        Low.ThrowWithUnwind(Low.Lit 0L, Low.Vreg errUndefReg))))
        Low.LetPrim(tagReg, Low.LowOp(IAnd W64), [objAtom; Low.Lit 7L],
            Low.LetPrim(maskedReg, Low.LowOp(IAnd W64), [Low.Vreg tagReg; Low.Lit 6L],
                Low.LetPrim(isNullishReg, Low.LowOp(ICmp(W64, Eq)), [Low.Vreg maskedReg; Low.Lit Tag.Null],
                    Low.CaseRawBool(Low.Vreg isNullishReg, throwBranch, getThenBody))))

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
    if not (linearPrimCseEnabled()) || not (pureLinearCsePrim prim) then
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
    let work = System.Collections.Generic.Stack<LExpr>()
    work.Push(expr)
    let mutable found = false
    while not found && work.Count > 0 do
        match work.Pop() with
        | LLetEnvGet _ -> found <- true
        | LLetVal(_, _, body) | LLetPrim(_, _, _, body)
        | LLetLoad(_, _, _, _, body) | LStore(_, _, _, body)
        | LLetAllocBox(_, _, body) | LLetLoadBox(_, _, body) | LStoreBox(_, _, body)
        | LLetMakeClosure(_, _, _, body) | LLetJsPropGet(_, _, _, body)
        | LJsPropSet(_, _, _, body) | LLetJsPropGetDyn(_, _, _, body)
        | LJsPropSetDyn(_, _, _, body)
        | LLetJsNewArray(_, _, body)
        | LLetFuncAddr(_, _, body)
        | LLetICGet(_, _, _, _, body) | LCall(_, _, _, body)
        | LPushCatch(_, body) | LPopCatch body
        | LCallIndirect(_, _, _, body)
        | LJsCall(_, _, _, body)
        | LJsCallIndirect(_, _, _, body)
        | LJsClosureCall(_, _, _, body)
        | LInternalClosureCall(_, _, _, body) ->
            work.Push(body)
        | LLetCont(_, _, _, contBody, body) ->
            work.Push(body)
            work.Push(contBody)
        | LIfTaggedBool(_, thn, els)
        | LIfRawBool(_, thn, els) ->
            work.Push(thn)
            work.Push(els)
        | LTry(body, catches, catchAll) ->
            work.Push(body)
            for (_, _, h) in catches do work.Push(h)
            match catchAll with Some h -> work.Push(h) | None -> ()
        | LAppCont _ | LThrow _ | LHalt _ -> ()
    found

let private inlineSingleUseOneShotContsEnabled () =
    System.Environment.GetEnvironmentVariable("JS_LOWIR_INLINE_ONESHOT") <> "0"

let private collectAddressTakenFunctions (prog: LProgram) =
    let taken = System.Collections.Generic.HashSet<Ident>()
    let rec walk e =
        match e with
        | LLetMakeClosure(_, funcName, _, body)
        | LLetFuncAddr(_, funcName, body) ->
            taken.Add(funcName) |> ignore
            walk body
        | LLetVal(_, _, body) | LLetPrim(_, _, _, body)
        | LLetLoad(_, _, _, _, body) | LStore(_, _, _, body)
        | LLetAllocBox(_, _, body) | LLetLoadBox(_, _, body) | LStoreBox(_, _, body)
        | LLetEnvGet(_, _, _, body)
        | LLetJsPropGet(_, _, _, body) | LJsPropSet(_, _, _, body)
        | LLetJsPropGetDyn(_, _, _, body) | LJsPropSetDyn(_, _, _, body)
        | LLetJsNewArray(_, _, body)
        | LLetICGet(_, _, _, _, body)
        | LPushCatch(_, body) | LPopCatch body
        | LCall(_, _, _, body) | LCallIndirect(_, _, _, body)
        | LJsCall(_, _, _, body) | LJsCallIndirect(_, _, _, body)
        | LJsClosureCall(_, _, _, body)
        | LInternalClosureCall(_, _, _, body) ->
            walk body
        | LLetCont(_, _, _, contBody, body) ->
            walk contBody
            walk body
        | LIfTaggedBool(_, thn, els)
        | LIfRawBool(_, thn, els) ->
            walk thn
            walk els
        | LTry(body, catches, catchAll) ->
            walk body
            catches |> List.iter (fun (_, _, h) -> walk h)
            catchAll |> Option.iter walk
        | LAppCont _ | LThrow _ | LHalt _ -> ()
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
    let rec walk e =
        match e with
        | LCall(_, funcName, args, body) ->
            add funcName args.Length
            walk body
        | LLetVal(_, _, body) | LLetPrim(_, _, _, body)
        | LLetLoad(_, _, _, _, body) | LStore(_, _, _, body)
        | LLetAllocBox(_, _, body) | LLetLoadBox(_, _, body) | LStoreBox(_, _, body)
        | LLetMakeClosure(_, _, _, body) | LLetEnvGet(_, _, _, body)
        | LLetJsPropGet(_, _, _, body) | LJsPropSet(_, _, _, body)
        | LLetJsPropGetDyn(_, _, _, body) | LJsPropSetDyn(_, _, _, body)
        | LLetJsNewArray(_, _, body)
        | LLetFuncAddr(_, _, body) | LLetICGet(_, _, _, _, body)
        | LPushCatch(_, body) | LPopCatch body
        | LCallIndirect(_, _, _, body)
        | LJsCall(_, _, _, body)
        | LJsCallIndirect(_, _, _, body)
        | LJsClosureCall(_, _, _, body)
        | LInternalClosureCall(_, _, _, body) ->
            walk body
        | LLetCont(_, _, _, contBody, body) ->
            walk contBody
            walk body
        | LIfTaggedBool(_, thn, els)
        | LIfRawBool(_, thn, els) ->
            walk thn
            walk els
        | LTry(body, catches, catchAll) ->
            walk body
            catches |> List.iter (fun (_, _, h) -> walk h)
            catchAll |> Option.iter walk
        | LAppCont _ | LThrow _ | LHalt _ -> ()
    prog.Functions |> List.iter (fun f -> walk f.Body)
    walk prog.Main
    counts

let private containsArgsAreaBuiltin (expr: LExpr) =
    let mutable found = false
    let rec walk e =
        if not found then
            match e with
            | LLetPrim(_, LinearBuiltinName "js_arg_count", [], _)
            | LLetPrim(_, LinearBuiltinName "js_args_base", [], _) ->
                found <- true
            | LLetVal(_, _, body) | LLetPrim(_, _, _, body)
            | LLetLoad(_, _, _, _, body) | LStore(_, _, _, body)
            | LLetAllocBox(_, _, body) | LLetLoadBox(_, _, body) | LStoreBox(_, _, body)
            | LLetMakeClosure(_, _, _, body) | LLetEnvGet(_, _, _, body)
            | LLetJsPropGet(_, _, _, body) | LJsPropSet(_, _, _, body)
            | LLetJsPropGetDyn(_, _, _, body) | LJsPropSetDyn(_, _, _, body)
            | LLetJsNewArray(_, _, body)
            | LLetFuncAddr(_, _, body) | LLetICGet(_, _, _, _, body)
            | LPushCatch(_, body) | LPopCatch body
            | LCall(_, _, _, body) | LCallIndirect(_, _, _, body)
            | LJsCall(_, _, _, body) | LJsCallIndirect(_, _, _, body)
            | LJsClosureCall(_, _, _, body)
            | LInternalClosureCall(_, _, _, body) ->
                walk body
            | LLetCont(_, _, _, contBody, body) ->
                walk contBody
                walk body
            | LIfTaggedBool(_, thn, els)
            | LIfRawBool(_, thn, els) ->
                walk thn
                walk els
            | LTry(body, catches, catchAll) ->
                walk body
                catches |> List.iter (fun (_, _, h) -> walk h)
                catchAll |> Option.iter walk
            | LAppCont _ | LThrow _ | LHalt _ -> ()
    walk expr
    found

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

let rec lower (ctx: LowerCtx) (e: LExpr) : Low.Expr =
    let applyFrames (result: Low.Expr) (frames: ResizeArray<Low.Expr -> Low.Expr>) =
        let mutable r = result
        for i = frames.Count - 1 downto 0 do
            r <- frames.[i] r
        r

    let work = System.Collections.Generic.Stack<LowerWorkItem>()
    let mutable result : Low.Expr option = None
    let push ctx expr cont = work.Push(LowerExpr(ctx, newLinearPrimCse(), expr, cont))
    let pushWithCse ctx cse expr cont = work.Push(LowerExpr(ctx, copyLinearPrimCse cse, expr, cont))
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

    push ctx e (fun low -> result <- Some low)

    while work.Count > 0 do
        match work.Pop() with
        | DeliverResult(cont, expr) ->
            cont expr
        | LowerExpr(ctx, cse, expr, itemCont) ->
            let frames = ResizeArray<Low.Expr -> Low.Expr>()
            let mutable cur = expr
            let mutable keepGoing = true
            while keepGoing do
                match cur with
                | LLetVal(var, LVar source, body) ->
                    // An alias shares its source's register - unless the front-end states the
                    // alias a kind the source's register does not have (a typed binding of an
                    // untyped temporary): then it is a register of its own, of the stated kind.
                    let src = getVar ctx source
                    match Ident.kind var with
                    | ValueSome kind when kind <> src.Kind || src.Source <> KindSource.Stated ->
                        let vreg = bindVar ctx var (fun id -> Low.VReg.stated id kind)
                        frames.Add(fun b -> Low.LetAtom(vreg, Low.Vreg src, b))
                    | _ -> ctx.Vars.[var] <- src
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
                | LLetPrim(var, LinearBuiltinName name, args, body) when Low.isHeapRecordConstructorName name ->
                    clearLinearPrimCse cse
                    let vreg = bindVar ctx var (fun id -> Low.VReg.stated id ValueKind.Ref)
                    let elemAtoms = lowerValues ctx args
                    frames.Add(fun b -> Low.LetHeapRecord(vreg, Low.heapRecord name, elemAtoms, b))
                    cur <- body
                | LLetPrim(var, prim, args, body) ->
                    let prim' = lowerPrim prim
                    let largs = lowerValues ctx args
                    if linearPrimCseEnabled() && pureLinearCsePrim prim' then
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
                    clearLinearPrimCse cse
                    let vreg = bindVar ctx var (fun id -> Low.VReg.stated id ValueKind.Ref)
                    let initAtom = lowerValue ctx initial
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
                    let vreg = bindVar ctx var (fun id -> Low.VReg.stated id ValueKind.Value)
                    let boxAtom = lowerValue ctx box
                    frames.Add(fun b -> Low.LetHeapLoad(vreg, W32, boxAtom, BoxLayout.ValueOffset, b))
                    cur <- body
                | LStoreBox(box, value, body) ->
                    clearLinearPrimCse cse
                    let boxAtom = lowerValue ctx box
                    let valAtom = lowerValue ctx value
                    frames.Add(fun b -> Low.HeapStore(W32, boxAtom, BoxLayout.ValueOffset, valAtom, b))
                    cur <- body
                | LLetMakeClosure(var, funcName, captures, body) ->
                    clearLinearPrimCse cse
                    let vreg = bindVar ctx var (fun id -> Low.VReg.stated id ValueKind.Ref)
                    let funcLabel = Ident.toLabel funcName
                    let closureSize = ClosureLayout.size (List.length captures)
                    let allocPtrReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.RawAddr)
                    let newAllocPtrReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.RawAddr)
                    let smiIdx = reserveFuncTableSlot funcLabel
                    let headerVal = 3L ||| (ClosureLayout.HeaderMagic <<< 8) ||| ((4L + int64 captures.Length) <<< 16)
                    let callMetaVal =
                        match funcUserParamCounts.TryGetValue(funcName) with
                        | true, pc ->
                            let hasEnv =
                                match ctx.FuncEnvParams.TryGetValue(funcName) with
                                | true, value -> value
                                | false, _ -> false
                            let payload = (int64 pc <<< 1) ||| (if hasEnv then 1L else 0L)
                            ((-(payload + 1L)) <<< 3) ||| 1L
                        | false, _ -> 3L
                    let nameVal =
                        match funcJsNames.TryGetValue(funcName) with
                        | true, "" -> 3L
                        | true, jsName -> allocPermanentString jsName
                        | false, _ -> 3L
                    let captureAtoms =
                        captures
                        |> List.mapi (fun idx cap ->
                            try
                                idx, lowerValue ctx cap
                            with ex ->
                                failwithf
                                    "Closure '%s' capture #%d '%s' could not be lowered in func '%s': %s"
                                    funcLabel
                                    idx
                                    (prettyValue cap)
                                    ctx.FuncName
                                    ex.Message)
                    frames.Add(fun b ->
                        let mutable cont = b
                        for i = captureAtoms.Length - 1 downto 0 do
                            let (idx, capAtom) = captureAtoms.[i]
                            cont <- Low.HeapStore(W32, Low.Vreg vreg, ClosureLayout.captureOffset idx, capAtom, cont)
                        Low.LetAllocPtr(allocPtrReg,
                            Low.LetPrim(vreg, Low.runtimeLowBuiltin "heap_ref_from_abs_ptr", [Low.Vreg allocPtrReg],
                                Low.LetPtrAdd(newAllocPtrReg, Low.Vreg allocPtrReg, Low.Lit closureSize,
                                    Low.SetAllocPtr(Low.Vreg newAllocPtrReg,
                                        Low.HeapStore(W32, Low.Vreg vreg, ClosureLayout.HeaderOffset, Low.Lit headerVal,
                                            Low.HeapStore(W32, Low.Vreg vreg, ClosureLayout.FuncIdxOffset, Low.Lit smiIdx,
                                                Low.HeapStore(W32, Low.Vreg vreg, ClosureLayout.CompanionOffset, Low.Lit 3L,
                                                    Low.HeapStore(W32, Low.Vreg vreg, ClosureLayout.NameOffset, Low.Lit nameVal,
                                                        Low.HeapStore(W32, Low.Vreg vreg, ClosureLayout.CallMetaOffset, Low.Lit callMetaVal, cont))))))))))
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
                    let setPrim = Low.javaScriptLowBuiltin "obj_set_by_val"
                    // The set returns the value written (a JS value), which nothing reads.
                    frames.Add(fun b -> Low.LetPrim(fresh ctx (fun id -> Low.VReg.stated id ValueKind.Value), setPrim, [objAtom; keyAtom; valAtom], b)); cur <- body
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
                    // The set returns the value written (a JS value), which nothing reads.
                    frames.Add(fun b -> Low.LetPrim(fresh ctx (fun id -> Low.VReg.stated id ValueKind.Value), setPrim, [objAtom; keyAtom; valAtom], b)); cur <- body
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
                    let funcTableBase = funcTableBaseAddr
                    let thisArg, restArgs =
                        match argAtoms with
                        | h :: t -> h, t
                        | [] -> Low.Lit 3L, []
                    frames.Add(fun b ->
                        Low.LetHeapLoad(fIdxReg, W32, closureAtom, ClosureLayout.FuncIdxOffset,
                            Low.LetPrim(idxReg, Low.LowOp(IAnd W64), [Low.Vreg fIdxReg; Low.Lit ~~~7L],
                                Low.LetPrim(entryAddrReg, Low.LowOp(IAdd W64), [Low.Lit funcTableBase; Low.Vreg idxReg],
                                    Low.LetLoad(funcPtrReg, W64, Low.Vreg entryAddrReg,
                                        Low.JsCallIndirect(vreg, Low.Vreg funcPtrReg, thisArg, closureAtom :: restArgs, b))))))
                    clearLinearPrimCse cse
                    cur <- body
                | LInternalClosureCall(var, closure, args, body) ->
                    clearLinearPrimCse cse
                    // What the closure's function returns, when the program says which function it is.
                    let vreg =
                        bindVar ctx var (fun id ->
                            let resultKind =
                                match closure with
                                | LVar c ->
                                    match ctx.ClosureFunctions.TryGetValue c with
                                    | true, f ->
                                        match ctx.FuncResultKinds.TryGetValue f, Ident.kind f with
                                        | (true, kind), _ | (false, _), ValueSome kind -> ValueSome kind
                                        | _ -> ValueNone
                                    | false, _ -> ValueNone
                                | LConst _ -> ValueNone
                            match resultKind with
                            | ValueSome kind -> Low.VReg.stated id kind
                            | ValueNone ->
                                let calleeName = match closure with LVar c -> Ident.toLabel c | LConst n -> string n
                                unstated ctx (sprintf "the result of a call of closure %s bound to %s" calleeName (Ident.toLabel var)) id)
                    let closureAtom = lowerValue ctx closure
                    let argAtoms = lowerValues ctx args
                    let fIdxReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.Int)
                    let idxReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.Int)
                    let entryAddrReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.RawAddr)
                    let funcPtrReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.RawAddr)
                    let funcTableBase = funcTableBaseAddr
                    let callBody b =
                        Low.CallIndirect(vreg, Low.Vreg funcPtrReg, closureAtom :: argAtoms, b)
                    frames.Add(fun b ->
                        Low.LetHeapLoad(fIdxReg, W32, closureAtom, ClosureLayout.FuncIdxOffset,
                            Low.LetPrim(idxReg, Low.LowOp(IAnd W64), [Low.Vreg fIdxReg; Low.Lit ~~~7L],
                                Low.LetPrim(entryAddrReg, Low.LowOp(IAdd W64), [Low.Lit funcTableBase; Low.Vreg idxReg],
                                    Low.LetLoad(funcPtrReg, W64, Low.Vreg entryAddrReg,
                                        callBody b)))))
                    clearLinearPrimCse cse
                    cur <- body
                | LIfTaggedBool _ | LIfRawBool _ | LHalt _ ->
                    keepGoing <- false
                | LLetCont _ | LAppCont _ | LTry _ | LThrow _ ->
                    clearLinearPrimCse cse
                    keepGoing <- false

            match cur with
            | LLetCont(name, pars, kind, contBody, body) ->
                let nameLabel = Ident.toLabel name
                match kind with
                | Linearity.OneShot ->
                    let canInline =
                        inlineSingleUseOneShotContsEnabled()
                        && not ctx.ForceOneShotLabels
                        && not (ctx.CatchHandlerConts.Contains(nameLabel))
                        && countAppCont name body = 1
                        && countAppContInCurrentContinuation name body = 1
                        && not (containsAppCont name contBody)
                    if canInline then
                        ctx.PendingConts.[name] <- (pars, contBody)
                        push ctx body (fun lowBody ->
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
                        push ctx contBody (fun lowContBody ->
                            push ctx body (fun lowBody ->
                                deliver itemCont (applyFrames (Low.resolvePendingKinds (Low.MultiLabel([("__body_" + nameLabel, [], lowBody); (labelName, paramVregs, lowContBody)]))) frames)))
                | Linearity.Escaping contHasEnvParam ->
                    let contUserParamCount = List.length pars - (if contHasEnvParam then 1 else 0)
                    ctx.FuncThisParams.[name] <- false
                    ctx.FuncEnvParams.[name] <- contHasEnvParam
                    funcUserParamCounts.[name] <- max 0 contUserParamCount
                    funcJsNames.[name] <- ""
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
                        ClosureFunctions = ctx.ClosureFunctions
                        FuncEnvParams = ctx.FuncEnvParams
                        DirectCallFuncs = ctx.DirectCallFuncs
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
                            Body = prependUninitInits contCtx lowContBody
                        }
                        ctx.LiftedConts.Add(contFun)
                        ctx.ClosureConts.[name] <- max 0 contUserParamCount
                        ctx.PendingConts.[name] <- (pars, contBody)
                        push ctx body (fun lowBody -> deliver itemCont (applyFrames lowBody frames)))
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
                        let funcTableBase = funcTableBaseAddr
                        let callBody =
                            Low.CallIndirect(resultReg, Low.Vreg funcPtrReg, closureAtom :: argAtoms, Low.Return(Low.Vreg resultReg))
                        let low =
                            Low.LetHeapLoad(fIdxReg, W32, closureAtom, ClosureLayout.FuncIdxOffset,
                                Low.LetPrim(idxReg, Low.LowOp(IAnd W64), [Low.Vreg fIdxReg; Low.Lit ~~~7L],
                                    Low.LetPrim(entryAddrReg, Low.LowOp(IAdd W64), [Low.Lit funcTableBase; Low.Vreg idxReg],
                                        Low.LetLoad(funcPtrReg, W64, Low.Vreg entryAddrReg,
                                            callBody))))
                        deliver itemCont (applyFrames low frames)
                    | false, _ ->
                        match ctx.PendingConts.TryGetValue(cont) with
                        | true, (pars, contBody) ->
                            let inlineBody = bindContArgsAsLets pars args contBody
                            push ctx inlineBody (fun lowBody ->
                                deliver itemCont (applyFrames lowBody frames))
                        | false, _ ->
                            failwithf "Unknown continuation: %s" (Ident.toLabel cont)
            | LIfTaggedBool(cond, thn, els) ->
                let condAtom = lowerValue ctx cond
                pushWithCse ctx cse thn (fun lowThn ->
                    pushWithCse ctx cse els (fun lowEls ->
                        deliver itemCont (
                            applyFrames
                                (Low.CaseTaggedBool(condAtom, lowThn, lowEls))
                                frames)))
            | LIfRawBool(cond, thn, els) ->
                let condAtom = lowerValue ctx cond
                pushWithCse ctx cse thn (fun lowThn ->
                    pushWithCse ctx cse els (fun lowEls ->
                        deliver itemCont (
                            applyFrames
                                (Low.CaseRawBool(condAtom, lowThn, lowEls))
                                frames)))
            | LTry(body, catches, catchAll) ->
                let handlerLabel = "catch_" + string (freshNumber ctx)
                let scheduleHandler finish =
                    match catchAll with
                    | Some h -> push ctx h finish
                    | None ->
                        match catches with
                        | (_, pars, h) :: _ ->
                            if not (List.isEmpty pars) then
                                let p = List.head pars
                                let exnReg = fresh ctx (fun id -> Low.VReg.stated id ValueKind.Value)
                                ctx.Vars.[p] <- exnReg
                            push ctx h finish
                        | [] -> finish (Low.Return(Low.Lit 0L))
                scheduleHandler (fun handlerBody ->
                    push ctx body (fun lowBody ->
                        deliver itemCont (applyFrames (Low.PushCatchFrame(Low.Lit 0L, handlerLabel, lowBody, handlerBody)) frames)))
            | LThrow(_, payload) ->
                let payloadAtom =
                    match payload with
                    | v :: _ -> lowerValue ctx v
                    | [] -> Low.Lit 0L
                deliver itemCont (applyFrames (Low.ThrowWithUnwind(Low.Lit 0L, payloadAtom)) frames)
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
    funcTableRegister <- fun _ -> 0
    funcTablePatch <- fun _ _ -> ()
    heapBaseAddr <- 0L
    linearityFuncTableIndices <- System.Collections.Generic.Dictionary<string, int>()
    funcUserParamCounts <- System.Collections.Generic.Dictionary<Ident, int>()
    funcJsNames <- System.Collections.Generic.Dictionary<Ident, string>()
    preseedFunctionNames <- []
    allocPermanentString <- fun _ -> 3L
    preseedIndices <- []

/// Lower a linear program to LowIR
let lowerProgramWithOptimizationContract
    (optimizationContract: ProgramOptimizationContract)
    (prog: LProgram)
    (jsCallConvention: bool)
    (forceOneShotLabels: bool)
    : Low.Program =
    // Reset Linearity funcTable tracking for fresh compilation
    linearityFuncTableIndices <- System.Collections.Generic.Dictionary<string, int>()
    // Apply pre-seeded FuncTable indices (for lazy compilation — reuse JsToIR indices)
    for (name, idx) in preseedIndices do
        linearityFuncTableIndices.[name] <- idx
    preseedIndices <- []
    // Build function param count map for function.length support
    funcUserParamCounts <- System.Collections.Generic.Dictionary<Ident, int>()
    // Build function name map for function.name support
    funcJsNames <- System.Collections.Generic.Dictionary<Ident, string>()
    let funcThisParams = System.Collections.Generic.Dictionary<Ident, bool>()
    let funcResultKinds = System.Collections.Generic.Dictionary<Ident, ValueKind>()
    let closureFunctions = System.Collections.Generic.Dictionary<Ident, Ident>()
    for f in prog.Functions do collectClosureFunctions f.Body closureFunctions
    collectClosureFunctions prog.Main closureFunctions
    let funcEnvParams = System.Collections.Generic.Dictionary<Ident, bool>()
    let directCallFuncs =
        if jsCallConvention then computeDirectCallAbiCandidates prog
        else System.Collections.Generic.HashSet<Ident>()
    let explicitFunctionNames = System.Collections.Generic.Dictionary<string, string>()
    for (funcLabel, jsName) in preseedFunctionNames do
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
            match CoreToCFG.captureParamCounts.TryGetValue(fLabel) with true, c -> c | _ -> 0
        let userParams = f.Params.Length - (if hasThis then 1 else 0) - (if hasEnv then 1 else 0) - captureCount
        funcUserParamCounts.[f.Name] <- userParams
        // Extract JS-visible name: source names keep their name, generated names
        // (compiler-minted idents) have no JS-visible name.
        let jsName =
            match explicitFunctionNames.TryGetValue(fLabel) with
            | true, n -> n
            | false, _ ->
                if Ident.isSource f.Name then Ident.name f.Name else ""
        funcJsNames.[f.Name] <- jsName
    // Shared collection for lifted continuations across all functions
    let liftedConts = ResizeArray<Low.FunDef>()

    let lowerFun (f: LFunDef) : Low.FunDef =
        let fNameLabel = Ident.toLabel f.Name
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
            ClosureFunctions = closureFunctions
            FuncEnvParams = funcEnvParams
            DirectCallFuncs = directCallFuncs
            HasEnvParam = false
            CaptureParamCount = 0
            UninitVRegs = ResizeArray<Low.VReg>()
            CatchHandlerConts = scanCatchHandlers f.Body
            ForceOneShotLabels = forceOneShotLabels
        }
        let callConvention = ctx.JsCallConvention
        let hasThisParam = callConvention && f.Conv.HasThis
        let hasEnvParam = callConvention && f.Conv.HasEnv
        ctx.HasEnvParam <- hasEnvParam
        let captureCount =
            match CoreToCFG.captureParamCounts.TryGetValue(fNameLabel) with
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
          Low.Body = prependUninitInits ctx body }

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
        ClosureFunctions = closureFunctions
        FuncEnvParams = funcEnvParams
        DirectCallFuncs = directCallFuncs
        HasEnvParam = false
        CaptureParamCount = 0
        UninitVRegs = ResizeArray<Low.VReg>()
        CatchHandlerConts = scanCatchHandlers prog.Main
        ForceOneShotLabels = forceOneShotLabels
    }

    let loweredFunctions =
        let totalFuncs = prog.Functions.Length
        if totalFuncs > 200 then
            eprintfn "[lower] lowering %d functions..." totalFuncs
        let sw = System.Diagnostics.Stopwatch.StartNew()
        prog.Functions
        |> List.mapi (fun i f ->
            if totalFuncs > 200 && i > 0 && i % 100 = 0 then
                eprintfn "[lower] funcs %d/%d (%dms)" i totalFuncs sw.ElapsedMilliseconds
            let sfn = System.Diagnostics.Stopwatch.StartNew()
            let result = lowerFun f
            let tfn = sfn.ElapsedMilliseconds
            if tfn > 200L then
                eprintfn "[lower-func] '%s' lowered in %dms" (Ident.toLabel f.Name) tfn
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
    let loweredMain = lower mainCtx prog.Main |> prependUninitInits mainCtx

    let allFuncs = loweredFunctions @ (liftedConts |> Seq.toList)
    // Combine original functions with lifted continuations
    let program =
        { Low.Functions = allFuncs
          Low.Main = loweredMain }

    if LowIROptimize.optionsEnabled() then
        let optimized, stats = LowIROptimize.optimizeProgramWithContractAndStats optimizationContract program
        if LowIROptimize.traceEnabled() then
            eprintfn
                "[lowir-opt] letAtom=%d litAtom=%d alias=%d prim=%d cse=%d ptr=%d funcAddr=%d branch=%d cmpBranch=%d labelParams=%d constLabelParams=%d boolLabelParams=%d jumpLabels=%d retargetGotos=%d inlineCalls=%d removedFuncs=%d smiFieldUpdates=%d fsharpAggFields=%d fsharpAggLens=%d fsharpArrayUnchecked=%d fsharpArrayKnownLen=%d deadFsharpAggs=%d"
                stats.LetAtomsRemoved
                stats.LiteralBindingsForwarded
                stats.AliasBindingsForwarded
                stats.PrimitiveBindingsRemoved
                stats.PrimitiveCseReuses
                stats.PointerBindingsRemoved
                stats.FuncAddrBindingsRemoved
                stats.BranchesFolded
                stats.CompareBranchesExposed
                stats.MultiLabelParamsRemoved
                stats.LabelConstParamsSpecialized
                stats.LabelBoolParamsSpecialized
                stats.JumpLabelsRemoved
                stats.GotosRetargeted
                stats.DirectCallsInlined
                stats.DirectFunctionsRemoved
                stats.SmiFieldUpdatesFolded
                stats.FSharpAggregateFieldsForwarded
                stats.FSharpAggregateLengthsForwarded
                stats.FSharpArrayReadsUnchecked
                stats.FSharpArrayReadsKnownLength
                stats.DeadFSharpAggregatesRemoved
        optimized
    else
        program

let lowerProgram (prog: LProgram) (jsCallConvention: bool) (forceOneShotLabels: bool) : Low.Program =
    lowerProgramWithOptimizationContract ProgramOptimizationContract.openWorld prog jsCallConvention forceOneShotLabels
