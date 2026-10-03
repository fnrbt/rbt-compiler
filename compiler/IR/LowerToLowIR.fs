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

let private isEnvParam (p: Ident) =
    match FrameState.tryGet p with
    | Some FrameState.FrameEnv -> true
    | _ ->
        let name = Ident.name p
        name = "env" || name.StartsWith("env_") || name.StartsWith("env$")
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

/// Per closure-converted scope (function or lifted continuation): env slot ->
/// the function whose closure that slot always holds. Recomputed per program by
/// `computeEnvSlotClosureTargets`.
let mutable private envSlotClosureTargets =
    System.Collections.Generic.Dictionary<Ident, System.Collections.Generic.Dictionary<int, Ident>>()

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
    /// Lifted continuations (AwaitResume/Escaping) that become functions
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
    /// Direct-call target env-param metadata. Runtime closure values encode this
    /// bit so generic fn_apply can decide whether the closure itself is an env arg.
    FuncEnvParams: System.Collections.Generic.Dictionary<Ident, bool>
    /// Closure values materialized in the current lowered scope.
    ClosureFuncVars: System.Collections.Generic.Dictionary<Ident, Ident>
    /// The current scope's env identifier and, per env slot, the function whose
    /// closure that slot is statically known to hold (see
    /// `computeEnvSlotClosureTargets`). A closure loaded from such a slot has a
    /// known target, so a call through it can use the target's real calling
    /// convention instead of the unknown-target default.
    EnvSlotClosureTargets: (Ident * System.Collections.Generic.Dictionary<int, Ident>) option
    /// Functions that can use the cheaper internal direct-call ABI even when the
    /// enclosing module uses JS-call convention at public/closure boundaries.
    DirectCallFuncs: System.Collections.Generic.HashSet<Ident>
    /// Functions entered from JavaScript through the generic call path
    /// (`fn_apply`): await-resume continuations, which the promise reaction
    /// drain invokes as ordinary JS functions. They must be defined AND called
    /// with the JsCall ABI even though they take an env and no `this` — the
    /// shape that otherwise selects the compact direct-call ABI.
    JsEntryFuncs: System.Collections.Generic.HashSet<Ident>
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
    | LLetLoad(_, _, _, body) -> containsAppCont contName body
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
    | LLetJsArrayGet(_, _, _, body) -> containsAppCont contName body
    | LJsArraySet(_, _, _, body) -> containsAppCont contName body
    | LLetJsNewArray(_, _, body) -> containsAppCont contName body
    | LLetJsNewObject(_, _, body) -> containsAppCont contName body
    | LLetFuncAddr(_, _, body) -> containsAppCont contName body
    | LLetICGet(_, _, _, _, body) -> containsAppCont contName body
    | LPushCatch(_, body) -> containsAppCont contName body
    | LPopCatch body -> containsAppCont contName body
    | LLetAwait(_, _, _, _, resumeBody) -> containsAppCont contName resumeBody
    | LLetCont(_, _, _, contBody, body) -> containsAppCont contName contBody || containsAppCont contName body
    | LIfJsBool(_, thn, els)
    | LIfRawBool(_, thn, els) -> containsAppCont contName thn || containsAppCont contName els
    | LCall(_, _, _, body) -> containsAppCont contName body
    | LCallIndirect(_, _, _, body) -> containsAppCont contName body
    | LJsCall(_, _, _, body) -> containsAppCont contName body
    | LJsCallIndirect(_, _, _, body) -> containsAppCont contName body
    | LJsClosureCall(_, _, _, body) -> containsAppCont contName body
    | LInternalClosureCall(_, _, _, body)
    | LFSharpClosureCall(_, _, _, body) -> containsAppCont contName body
    | LTry(body, catches, catchAll) ->
        containsAppCont contName body ||
        catches |> List.exists (fun (_, _, h) -> containsAppCont contName h) ||
        catchAll |> Option.exists (containsAppCont contName)
    | LThrow _ | LRethrow _ | LHalt _ -> false

/// Count how many times a continuation name appears in AppCont calls within an expression
let rec countAppCont (contName: Ident) (e: LExpr) : int =
    match e with
    | LAppCont(name, _) -> if name = contName then 1 else 0
    | LLetVal(_, _, body) | LLetPrim(_, _, _, body)
    | LLetLoad(_, _, _, body) | LStore(_, _, _, body)
    | LLetAllocBox(_, _, body) | LLetLoadBox(_, _, body) | LStoreBox(_, _, body)
    | LLetMakeClosure(_, _, _, body) | LLetEnvGet(_, _, _, body)
    | LLetJsPropGet(_, _, _, body) | LJsPropSet(_, _, _, body)
    | LLetJsPropGetDyn(_, _, _, body) | LJsPropSetDyn(_, _, _, body)
    | LLetJsArrayGet(_, _, _, body) | LJsArraySet(_, _, _, body)
    | LLetJsNewArray(_, _, body) | LLetJsNewObject(_, _, body)
    | LLetFuncAddr(_, _, body) | LLetICGet(_, _, _, _, body)
    | LPushCatch(_, body) | LPopCatch body
    | LCall(_, _, _, body) | LCallIndirect(_, _, _, body)
    | LJsCall(_, _, _, body) | LJsCallIndirect(_, _, _, body)
    | LJsClosureCall(_, _, _, body)
    | LInternalClosureCall(_, _, _, body)
    | LFSharpClosureCall(_, _, _, body) ->
        countAppCont contName body
    | LLetAwait(_, _, _, _, resumeBody) -> countAppCont contName resumeBody
    | LLetCont(_, _, _, contBody, body) ->
        countAppCont contName contBody + countAppCont contName body
    | LIfJsBool(_, thn, els)
    | LIfRawBool(_, thn, els) ->
        countAppCont contName thn + countAppCont contName els
    | LTry(body, catches, catchAll) ->
        countAppCont contName body +
        (catches |> List.sumBy (fun (_, _, h) -> countAppCont contName h)) +
        (catchAll |> Option.map (countAppCont contName) |> Option.defaultValue 0)
    | LThrow _ | LRethrow _ | LHalt _ -> 0

let rec private countAppContInCurrentContinuation (contName: Ident) (e: LExpr) : int =
    match e with
    | LAppCont(name, _) -> if name = contName then 1 else 0
    | LLetVal(_, _, body) | LLetPrim(_, _, _, body)
    | LLetLoad(_, _, _, body) | LStore(_, _, _, body)
    | LLetAllocBox(_, _, body) | LLetLoadBox(_, _, body) | LStoreBox(_, _, body)
    | LLetMakeClosure(_, _, _, body) | LLetEnvGet(_, _, _, body)
    | LLetJsPropGet(_, _, _, body) | LJsPropSet(_, _, _, body)
    | LLetJsPropGetDyn(_, _, _, body) | LJsPropSetDyn(_, _, _, body)
    | LLetJsArrayGet(_, _, _, body) | LJsArraySet(_, _, _, body)
    | LLetJsNewArray(_, _, body) | LLetJsNewObject(_, _, body)
    | LLetFuncAddr(_, _, body) | LLetICGet(_, _, _, _, body)
    | LPushCatch(_, body) | LPopCatch body
    | LCall(_, _, _, body) | LCallIndirect(_, _, _, body)
    | LJsCall(_, _, _, body) | LJsCallIndirect(_, _, _, body)
    | LJsClosureCall(_, _, _, body)
    | LInternalClosureCall(_, _, _, body)
    | LFSharpClosureCall(_, _, _, body) ->
        countAppContInCurrentContinuation contName body
    | LLetAwait(_, _, _, _, resumeBody) -> countAppContInCurrentContinuation contName resumeBody
    | LLetCont(_, _, _, _nestedContBody, body) ->
        countAppContInCurrentContinuation contName body
    | LIfJsBool(_, thn, els)
    | LIfRawBool(_, thn, els) ->
        countAppContInCurrentContinuation contName thn + countAppContInCurrentContinuation contName els
    | LTry(body, catches, catchAll) ->
        countAppContInCurrentContinuation contName body +
        (catches |> List.sumBy (fun (_, _, h) -> countAppContInCurrentContinuation contName h)) +
        (catchAll |> Option.map (countAppContInCurrentContinuation contName) |> Option.defaultValue 0)
    | LThrow _ | LRethrow _ | LHalt _ -> 0

/// Pre-scan LExpr to find handler continuation names from structured catch pushes.
let scanCatchHandlers (e: LExpr) : System.Collections.Generic.HashSet<string> =
    let handlers = System.Collections.Generic.HashSet<string>()
    let rec scan (e: LExpr) =
        match e with
        | LPushCatch(handler, body) ->
            handlers.Add(Ident.toLabel handler) |> ignore
            scan body
        | LLetVal(_, _, body) | LLetPrim(_, _, _, body)
        | LLetLoad(_, _, _, body) | LStore(_, _, _, body)
        | LLetAllocBox(_, _, body) | LLetLoadBox(_, _, body) | LStoreBox(_, _, body)
        | LLetMakeClosure(_, _, _, body) | LLetEnvGet(_, _, _, body)
        | LLetJsPropGet(_, _, _, body) | LJsPropSet(_, _, _, body)
        | LLetJsPropGetDyn(_, _, _, body) | LJsPropSetDyn(_, _, _, body)
        | LLetJsArrayGet(_, _, _, body) | LJsArraySet(_, _, _, body)
        | LLetJsNewArray(_, _, body) | LLetJsNewObject(_, _, body)
        | LLetFuncAddr(_, _, body) | LLetICGet(_, _, _, _, body)
        | LPushCatch(_, body) | LPopCatch body
        | LCall(_, _, _, body) | LCallIndirect(_, _, _, body)
        | LJsCall(_, _, _, body) | LJsCallIndirect(_, _, _, body)
        | LJsClosureCall(_, _, _, body)
        | LInternalClosureCall(_, _, _, body)
        | LFSharpClosureCall(_, _, _, body)
        | LPopCatch body -> scan body
        | LLetAwait(_, _, _, _, resumeBody) -> scan resumeBody
        | LLetCont(_, _, _, contBody, body) -> scan contBody; scan body
        | LIfJsBool(_, thn, els)
        | LIfRawBool(_, thn, els) -> scan thn; scan els
        | LTry(body, catches, catchAll) ->
            scan body
            for (_, _, h) in catches do scan h
            catchAll |> Option.iter scan
        | LAppCont _ | LThrow _ | LRethrow _ | LHalt _ -> ()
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
                let paramVregs = pars |> List.map (fun p ->
                    let v = ctx.NextVReg
                    ctx.NextVReg <- ctx.NextVReg + 1
                    ctx.Vars.[p] <- v
                    v)
                ctx.LoopConts.[name] <- (labelName, paramVregs)
                ctx.LoopContsByLabel.[Ident.toLabel name] <- (labelName, paramVregs)
            scan contBody
            scan body
        | LLetVal(_, _, body) | LLetPrim(_, _, _, body)
        | LLetLoad(_, _, _, body) | LStore(_, _, _, body)
        | LLetAllocBox(_, _, body) | LLetLoadBox(_, _, body) | LStoreBox(_, _, body)
        | LLetMakeClosure(_, _, _, body) | LLetEnvGet(_, _, _, body)
        | LLetJsPropGet(_, _, _, body) | LJsPropSet(_, _, _, body)
        | LLetJsPropGetDyn(_, _, _, body) | LJsPropSetDyn(_, _, _, body)
        | LLetJsArrayGet(_, _, _, body) | LJsArraySet(_, _, _, body)
        | LLetJsNewArray(_, _, body) | LLetJsNewObject(_, _, body)
        | LLetFuncAddr(_, _, body) | LLetICGet(_, _, _, _, body)
        | LCall(_, _, _, body) | LCallIndirect(_, _, _, body)
        | LJsCall(_, _, _, body) | LJsCallIndirect(_, _, _, body)
        | LJsClosureCall(_, _, _, body)
        | LInternalClosureCall(_, _, _, body)
        | LFSharpClosureCall(_, _, _, body)
        | LPushCatch(_, body)
        | LPopCatch body -> scan body
        | LLetAwait(_, _, _, _, resumeBody) -> scan resumeBody
        | LIfJsBool(_, thn, els)
        | LIfRawBool(_, thn, els) -> scan thn; scan els
        | LTry(body, catches, catchAll) ->
            scan body
            for (_, _, h) in catches do scan h
            catchAll |> Option.iter scan
        | LAppCont _ | LThrow _ | LRethrow _ | LHalt _ -> ()
    scan e

let fresh (ctx: LowerCtx) : Low.VReg =
    let v = ctx.NextVReg
    ctx.NextVReg <- ctx.NextVReg + 1
    v

let getVar (ctx: LowerCtx) (name: Ident) : Low.VReg =
    match ctx.Vars.TryGetValue(name) with
    | true, v -> v
    | false, _ ->
        let nearVars =
            ctx.Vars.Keys
            |> Seq.map Ident.toLabel
            |> Seq.filter (fun v -> v.StartsWith(fst name))
            |> Seq.sort
            |> Seq.truncate 10
            |> Seq.toList
        if nearVars.IsEmpty then
            failwithf
                "Variable '%s' used but not defined in func '%s' (ident=(%s,%d))"
                (Ident.toLabel name)
                ctx.FuncName
                (fst name)
                (snd name)
        else
            failwithf
                "Variable '%s' used but not defined in func '%s' (ident=(%s,%d)); similar vars in scope: %A"
                (Ident.toLabel name)
                ctx.FuncName
                (fst name)
                (snd name)
                nearVars

let bindVar (ctx: LowerCtx) (name: Ident) : Low.VReg =
    let v = fresh ctx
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
/// that returns `undefined`, so the tiers disagreed and a null-deref inside a
/// try/catch across an await was swallowed. This wraps the ordinary get with the
/// coercible check: when `objAtom` is null (tag 2) or undefined (tag 3) it loads
/// the pre-built context TypeError singleton (null vs undefined chosen by tag)
/// and throws it via ThrowWithUnwind — the same singleton the baseline throws —
/// so the surrounding handler observes a catchable TypeError. Otherwise it runs
/// `getThenBody`, the caller's real get bound to the result vreg and threaded to
/// the continuation. No new runtime builtin is introduced (only obj_get_by_val /
/// the IC, both already present in every compile path and snapshot), so this
/// lowers in the main compile, the await-OSR descriptor recompile, and the
/// scaffold paths alike. Optional (`?.`) chains are desugared to an explicit
/// nullish guard before the read reaches here, so they never throw.
///
/// The six scratch vregs are allocated eagerly (call time, matching the other
/// linear lowerings) and captured by the returned wrapper, which the frame
/// machinery invokes with the fully-lowered continuation.
let private coercibleReadWrapper (ctx: LowerCtx) (objAtom: Low.Atom) : (Low.Expr -> Low.Expr) =
    let tagReg = fresh ctx
    let maskedReg = fresh ctx
    let isNullishReg = fresh ctx
    let isNullReg = fresh ctx
    let errNullReg = fresh ctx
    let errUndefReg = fresh ctx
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
            let vreg = bindVar ctx var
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
        | LLetLoad(_, _, _, body) | LStore(_, _, _, body)
        | LLetAllocBox(_, _, body) | LLetLoadBox(_, _, body) | LStoreBox(_, _, body)
        | LLetMakeClosure(_, _, _, body) | LLetJsPropGet(_, _, _, body)
        | LJsPropSet(_, _, _, body) | LLetJsPropGetDyn(_, _, _, body)
        | LJsPropSetDyn(_, _, _, body) | LLetJsArrayGet(_, _, _, body)
        | LJsArraySet(_, _, _, body) | LLetJsNewArray(_, _, body)
        | LLetJsNewObject(_, _, body) | LLetFuncAddr(_, _, body)
        | LLetICGet(_, _, _, _, body) | LCall(_, _, _, body)
        | LPushCatch(_, body) | LPopCatch body
        | LCallIndirect(_, _, _, body)
        | LJsCall(_, _, _, body)
        | LJsCallIndirect(_, _, _, body)
        | LJsClosureCall(_, _, _, body)
        | LInternalClosureCall(_, _, _, body)
        | LFSharpClosureCall(_, _, _, body) ->
            work.Push(body)
        | LLetAwait(_, _, _, _, resumeBody) ->
            work.Push(resumeBody)
        | LLetCont(_, _, _, contBody, body) ->
            work.Push(body)
            work.Push(contBody)
        | LIfJsBool(_, thn, els)
        | LIfRawBool(_, thn, els) ->
            work.Push(thn)
            work.Push(els)
        | LTry(body, catches, catchAll) ->
            work.Push(body)
            for (_, _, h) in catches do work.Push(h)
            match catchAll with Some h -> work.Push(h) | None -> ()
        | LAppCont _ | LThrow _ | LRethrow _ | LHalt _ -> ()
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
        | LLetLoad(_, _, _, body) | LStore(_, _, _, body)
        | LLetAllocBox(_, _, body) | LLetLoadBox(_, _, body) | LStoreBox(_, _, body)
        | LLetEnvGet(_, _, _, body)
        | LLetJsPropGet(_, _, _, body) | LJsPropSet(_, _, _, body)
        | LLetJsPropGetDyn(_, _, _, body) | LJsPropSetDyn(_, _, _, body)
        | LLetJsArrayGet(_, _, _, body) | LJsArraySet(_, _, _, body)
        | LLetJsNewArray(_, _, body) | LLetJsNewObject(_, _, body)
        | LLetICGet(_, _, _, _, body)
        | LPushCatch(_, body) | LPopCatch body
        | LCall(_, _, _, body) | LCallIndirect(_, _, _, body)
        | LJsCall(_, _, _, body) | LJsCallIndirect(_, _, _, body)
        | LJsClosureCall(_, _, _, body)
        | LInternalClosureCall(_, _, _, body)
        | LFSharpClosureCall(_, _, _, body)
        | LLetAwait(_, _, _, _, body) ->
            walk body
        | LLetCont(_, _, _, contBody, body) ->
            walk contBody
            walk body
        | LIfJsBool(_, thn, els)
        | LIfRawBool(_, thn, els) ->
            walk thn
            walk els
        | LTry(body, catches, catchAll) ->
            walk body
            catches |> List.iter (fun (_, _, h) -> walk h)
            catchAll |> Option.iter walk
        | LAppCont _ | LThrow _ | LRethrow _ | LHalt _ -> ()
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
        | LLetLoad(_, _, _, body) | LStore(_, _, _, body)
        | LLetAllocBox(_, _, body) | LLetLoadBox(_, _, body) | LStoreBox(_, _, body)
        | LLetMakeClosure(_, _, _, body) | LLetEnvGet(_, _, _, body)
        | LLetJsPropGet(_, _, _, body) | LJsPropSet(_, _, _, body)
        | LLetJsPropGetDyn(_, _, _, body) | LJsPropSetDyn(_, _, _, body)
        | LLetJsArrayGet(_, _, _, body) | LJsArraySet(_, _, _, body)
        | LLetJsNewArray(_, _, body) | LLetJsNewObject(_, _, body)
        | LLetFuncAddr(_, _, body) | LLetICGet(_, _, _, _, body)
        | LPushCatch(_, body) | LPopCatch body
        | LCallIndirect(_, _, _, body)
        | LJsCall(_, _, _, body)
        | LJsCallIndirect(_, _, _, body)
        | LJsClosureCall(_, _, _, body)
        | LInternalClosureCall(_, _, _, body)
        | LFSharpClosureCall(_, _, _, body)
        | LLetAwait(_, _, _, _, body) ->
            walk body
        | LLetCont(_, _, _, contBody, body) ->
            walk contBody
            walk body
        | LIfJsBool(_, thn, els)
        | LIfRawBool(_, thn, els) ->
            walk thn
            walk els
        | LTry(body, catches, catchAll) ->
            walk body
            catches |> List.iter (fun (_, _, h) -> walk h)
            catchAll |> Option.iter walk
        | LAppCont _ | LThrow _ | LRethrow _ | LHalt _ -> ()
    prog.Functions |> List.iter (fun f -> walk f.Body)
    walk prog.Main
    counts

let private containsJsArgumentsBuiltin (expr: LExpr) =
    let mutable found = false
    let rec walk e =
        if not found then
            match e with
            | LLetPrim(_, LinearBuiltinName "js_arg_count", [], _)
            | LLetPrim(_, LinearBuiltinName "js_args_base", [], _) ->
                found <- true
            | LLetVal(_, _, body) | LLetPrim(_, _, _, body)
            | LLetLoad(_, _, _, body) | LStore(_, _, _, body)
            | LLetAllocBox(_, _, body) | LLetLoadBox(_, _, body) | LStoreBox(_, _, body)
            | LLetMakeClosure(_, _, _, body) | LLetEnvGet(_, _, _, body)
            | LLetJsPropGet(_, _, _, body) | LJsPropSet(_, _, _, body)
            | LLetJsPropGetDyn(_, _, _, body) | LJsPropSetDyn(_, _, _, body)
            | LLetJsArrayGet(_, _, _, body) | LJsArraySet(_, _, _, body)
            | LLetJsNewArray(_, _, body) | LLetJsNewObject(_, _, body)
            | LLetFuncAddr(_, _, body) | LLetICGet(_, _, _, _, body)
            | LPushCatch(_, body) | LPopCatch body
            | LCall(_, _, _, body) | LCallIndirect(_, _, _, body)
            | LJsCall(_, _, _, body) | LJsCallIndirect(_, _, _, body)
            | LJsClosureCall(_, _, _, body)
            | LInternalClosureCall(_, _, _, body)
            | LFSharpClosureCall(_, _, _, body)
            | LLetAwait(_, _, _, _, body) ->
                walk body
            | LLetCont(_, _, _, contBody, body) ->
                walk contBody
                walk body
            | LIfJsBool(_, thn, els)
            | LIfRawBool(_, thn, els) ->
                walk thn
                walk els
            | LTry(body, catches, catchAll) ->
                walk body
                catches |> List.iter (fun (_, _, h) -> walk h)
                catchAll |> Option.iter walk
            | LAppCont _ | LThrow _ | LRethrow _ | LHalt _ -> ()
    walk expr
    found

/// Functions entered from JavaScript through the generic call path (`fn_apply`).
///
/// Await-resume continuations are exactly that: `LLetAwait` lowers to
/// `fn_apply(resumeClosure, undefined, [state; value])` when the awaited promise
/// has already settled, and when it settles later the promise reaction drain
/// calls the very same closure as an ordinary JS function. Both entries use the
/// JsCall ABI ([RBP+16]=this, [RBP+24]=argCount, [RBP+32...]=env then args).
///
/// Their `env && not this` parameter shape would otherwise select the compact
/// direct-call ABI (params at [RBP+16+i*8]), and the resumed frame would read
/// every parameter from the wrong stack slot: env <- this, state <- argCount,
/// value <- the closure itself.
///
/// Identity comes from the IR, never from a name: the `AwaitResume`
/// continuation kind, plus `IsJsEntry` on the functions those continuations were
/// lifted into (`Linearity.liftAwaitResumeConts`).
let private collectJsEntryFunctions (prog: LProgram) =
    let result = System.Collections.Generic.HashSet<Ident>()
    for f in prog.Functions do
        if f.IsJsEntry then result.Add f.Name |> ignore
    let rec walk e =
        match e with
        | LLetVal(_, _, body) | LLetPrim(_, _, _, body)
        | LLetLoad(_, _, _, body) | LStore(_, _, _, body)
        | LLetAllocBox(_, _, body) | LLetLoadBox(_, _, body) | LStoreBox(_, _, body)
        | LLetMakeClosure(_, _, _, body) | LLetEnvGet(_, _, _, body)
        | LLetJsPropGet(_, _, _, body) | LJsPropSet(_, _, _, body)
        | LLetJsPropGetDyn(_, _, _, body) | LJsPropSetDyn(_, _, _, body)
        | LLetJsArrayGet(_, _, _, body) | LJsArraySet(_, _, _, body)
        | LLetJsNewArray(_, _, body) | LLetJsNewObject(_, _, body)
        | LLetFuncAddr(_, _, body) | LLetICGet(_, _, _, _, body)
        | LPushCatch(_, body) | LPopCatch body
        | LCall(_, _, _, body) | LCallIndirect(_, _, _, body)
        | LJsCall(_, _, _, body) | LJsCallIndirect(_, _, _, body)
        | LJsClosureCall(_, _, _, body)
        | LInternalClosureCall(_, _, _, body)
        | LFSharpClosureCall(_, _, _, body)
        | LLetAwait(_, _, _, _, body) ->
            walk body
        | LLetCont(name, _, kind, contBody, body) ->
            if kind = Linearity.AwaitResume then result.Add name |> ignore
            walk contBody
            walk body
        | LIfJsBool(_, thn, els)
        | LIfRawBool(_, thn, els) ->
            walk thn
            walk els
        | LTry(body, catches, catchAll) ->
            walk body
            catches |> List.iter (fun (_, _, h) -> walk h)
            catchAll |> Option.iter walk
        | LAppCont _ | LThrow _ | LRethrow _ | LHalt _ -> ()
    prog.Functions |> List.iter (fun f -> walk f.Body)
    walk prog.Main
    result

/// The env identifier of a scope with parameters `pars`: the env parameter is
/// the first parameter, or the second when a `this` parameter precedes it.
let private envParamOf (pars: Ident list) : Ident option =
    match pars with
    | first :: _ when isEnvParam first -> Some first
    | _ :: second :: _ when isEnvParam second -> Some second
    | _ -> None

/// For every closure-converted scope (function or lifted continuation), find the
/// env slots that provably always hold a closure of one specific function.
///
/// A closure's env is written exactly once, by the `LLetMakeClosure` that creates
/// it, with captures in slot order. So slot `i` of `G`'s env holds a closure of
/// `F` when EVERY `LLetMakeClosure(_, G, caps)` in the program has `caps[i]`
/// bound to a closure of `F` — either made in the same scope, or itself loaded
/// from an env slot already known to hold a closure of `F` (hence the fixpoint).
/// Anything else (a capture that is not a known closure, or two sites that
/// disagree) leaves the slot unknown.
///
/// Why this matters: a closure call picks its calling convention from the
/// TARGET's shape (`this`/env parameters). A target reached through a captured
/// variable is loaded with `LLetEnvGet`; without this analysis it is "unknown"
/// and the call falls back to the env-without-this direct convention, which is
/// wrong whenever the captured function takes a `this` parameter and was
/// therefore compiled with the JsCall frame layout.
let private computeEnvSlotClosureTargets (prog: LProgram) =
    let scopeKey (owner: Ident) (slot: int) = struct (owner, slot)
    let mutable facts = System.Collections.Generic.Dictionary<struct (Ident * int), Ident option>()

    let computeRound (prev: System.Collections.Generic.Dictionary<struct (Ident * int), Ident option>) =
        let next = System.Collections.Generic.Dictionary<struct (Ident * int), Ident option>()
        let record (target: Ident) (slot: int) (value: Ident option) =
            let key = scopeKey target slot
            match next.TryGetValue key with
            | true, existing -> if existing <> value then next.[key] <- None
            | false, _ -> next.[key] <- value
        let walkScope (owner: (Ident * Ident) option) (rootBody: LExpr) (walkNested: (Ident * Ident) option -> LExpr -> unit) =
            let known = System.Collections.Generic.Dictionary<Ident, Ident>()
            let rec walk e =
                match e with
                | LLetVal(var, LVar source, body) ->
                    match known.TryGetValue source with
                    | true, target -> known.[var] <- target
                    | false, _ -> ()
                    walk body
                | LLetMakeClosure(var, funcName, captures, body) ->
                    captures
                    |> List.iteri (fun slot cap ->
                        let value =
                            match cap with
                            | LVar capId ->
                                match known.TryGetValue capId with
                                | true, target -> Some target
                                | false, _ -> None
                            | LConst _ -> None
                        record funcName slot value)
                    known.[var] <- funcName
                    walk body
                | LLetEnvGet(var, env, slot, body) ->
                    match owner with
                    | Some(envId, ownerName) when envId = env ->
                        match prev.TryGetValue(scopeKey ownerName slot) with
                        | true, Some target -> known.[var] <- target
                        | _ -> ()
                    | _ -> ()
                    walk body
                | LLetCont(name, pars, kind, contBody, body) ->
                    match kind with
                    | Linearity.AwaitResume | Linearity.Escaping ->
                        // Lifted into its own function with its own env.
                        walkNested (envParamOf pars |> Option.map (fun envId -> envId, name)) contBody
                    | _ -> walk contBody
                    walk body
                | LLetVal(_, _, body) | LLetPrim(_, _, _, body)
                | LLetLoad(_, _, _, body) | LStore(_, _, _, body)
                | LLetAllocBox(_, _, body) | LLetLoadBox(_, _, body) | LStoreBox(_, _, body)
                | LLetJsPropGet(_, _, _, body) | LJsPropSet(_, _, _, body)
                | LLetJsPropGetDyn(_, _, _, body) | LJsPropSetDyn(_, _, _, body)
                | LLetJsArrayGet(_, _, _, body) | LJsArraySet(_, _, _, body)
                | LLetJsNewArray(_, _, body) | LLetJsNewObject(_, _, body)
                | LLetFuncAddr(_, _, body) | LLetICGet(_, _, _, _, body)
                | LPushCatch(_, body) | LPopCatch body
                | LCall(_, _, _, body) | LCallIndirect(_, _, _, body)
                | LJsCall(_, _, _, body) | LJsCallIndirect(_, _, _, body)
                | LJsClosureCall(_, _, _, body)
                | LInternalClosureCall(_, _, _, body)
                | LFSharpClosureCall(_, _, _, body)
                | LLetAwait(_, _, _, _, body) ->
                    walk body
                | LIfJsBool(_, thn, els)
                | LIfRawBool(_, thn, els) ->
                    walk thn
                    walk els
                | LTry(body, catches, catchAll) ->
                    walk body
                    catches |> List.iter (fun (_, _, h) -> walk h)
                    catchAll |> Option.iter walk
                | LAppCont _ | LThrow _ | LRethrow _ | LHalt _ -> ()
            walk rootBody
        let rec walkScopeRec owner body = walkScope owner body walkScopeRec
        for f in prog.Functions do
            let owner =
                if f.HasEnvParam then envParamOf f.Params |> Option.map (fun envId -> envId, f.Name)
                else None
            walkScopeRec owner f.Body
        walkScopeRec None prog.Main
        next

    let sameFacts
        (a: System.Collections.Generic.Dictionary<struct (Ident * int), Ident option>)
        (b: System.Collections.Generic.Dictionary<struct (Ident * int), Ident option>) =
        a.Count = b.Count
        && a |> Seq.forall (fun kv ->
            match b.TryGetValue kv.Key with
            | true, value -> value = kv.Value
            | false, _ -> false)

    // Each round can only turn unknown slots into known ones (a slot is known
    // only when every creation site resolved, and resolved captures stay
    // resolved), so this converges; the bound is a safety net.
    let mutable rounds = 0
    let mutable fixedPoint = false
    while not fixedPoint && rounds < 64 do
        let next = computeRound facts
        fixedPoint <- sameFacts facts next
        facts <- next
        rounds <- rounds + 1

    let result = System.Collections.Generic.Dictionary<Ident, System.Collections.Generic.Dictionary<int, Ident>>()
    if fixedPoint then
        for kv in facts do
            match kv.Value with
            | Some target ->
                let struct (owner, slot) = kv.Key
                let slots =
                    match result.TryGetValue owner with
                    | true, slots -> slots
                    | false, _ ->
                        let slots = System.Collections.Generic.Dictionary<int, Ident>()
                        result.[owner] <- slots
                        slots
                slots.[slot] <- target
            | None -> ()
    result

let private computeDirectCallAbiCandidates (prog: LProgram) =
    let result = System.Collections.Generic.HashSet<Ident>()
    let addressTaken = collectAddressTakenFunctions prog
    let directCalls = collectDirectCallArgCounts prog
    for f in prog.Functions do
        if not f.HasThisParam && not f.HasEnvParam && not (addressTaken.Contains f.Name) && not (containsJsArgumentsBuiltin f.Body) then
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
            let vreg = bindVar ctx p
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
                    ctx.Vars.[var] <- getVar ctx source
                    match ctx.ClosureFuncVars.TryGetValue source with
                    | true, target -> ctx.ClosureFuncVars.[var] <- target
                    | false, _ -> ()
                    cur <- body
                | LLetVal(var, value, body) ->
                    let vreg = bindVar ctx var
                    let atom = lowerValue ctx value
                    frames.Add(fun b -> Low.LetAtom(vreg, atom, b)); cur <- body
                | LLetPrim(var, LinearBuiltinName "js_arg_count", [], body) ->
                    let vreg = bindVar ctx var
                    let envAdj = if ctx.HasEnvParam then 1 else 0
                    let totalAdj = envAdj + ctx.CaptureParamCount
                    if totalAdj > 0 then
                        let rawReg = fresh ctx
                        frames.Add(fun b -> Low.LetJsArgCount(rawReg, Low.LetPrim(vreg, Low.LowOp(ISub W64), [Low.Vreg rawReg; Low.Lit (int64 totalAdj)], b)))
                    else
                        frames.Add(fun b -> Low.LetJsArgCount(vreg, b))
                    cur <- body
                | LLetPrim(var, LinearBuiltinName "js_args_base", [], body) ->
                    let vreg = bindVar ctx var
                    let envAdj = if ctx.HasEnvParam then 8 else 0
                    let captureAdj = ctx.CaptureParamCount * 8
                    let totalBaseAdj = envAdj + captureAdj
                    if totalBaseAdj > 0 then
                        let rawReg = fresh ctx
                        frames.Add(fun b -> Low.LetJsArgsBase(rawReg, Low.LetPrim(vreg, Low.LowOp(IAdd W64), [Low.Vreg rawReg; Low.Lit (int64 totalBaseAdj)], b)))
                    else
                        frames.Add(fun b -> Low.LetJsArgsBase(vreg, b))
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
                    let vreg = bindVar ctx var
                    frames.Add(fun b -> Low.LetAllocPtr(vreg, b))
                    cur <- body
                | LLetPrim(var, LinearBuiltinName "fsharp_resize_array_new", [], body) ->
                    clearLinearPrimCse cse
                    let vreg = bindVar ctx var
                    frames.Add(fun b -> Low.LetPrim(vreg, Low.javaScriptLowBuiltin "arr_alloc_empty_capacity", [Low.Lit (smi 4L)], b))
                    cur <- body
                | LLetPrim(var, LinearBuiltinName name, args, body) when Low.isFSharpAggregateAllocationConstructorName name ->
                    clearLinearPrimCse cse
                    let vreg = bindVar ctx var
                    let elemAtoms = lowerValues ctx args
                    frames.Add(fun b -> Low.LetFSharpPackedAggregate(vreg, name, elemAtoms, b))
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
                        let vreg = bindVar ctx var
                        frames.Add(fun b -> Low.LetPrim(vreg, prim', largs, b))
                        cur <- body
                | LLetLoad(var, width, ptr, body) ->
                    let vreg = bindVar ctx var
                    let ptrAtom = lowerValue ctx ptr
                    frames.Add(fun b -> Low.LetLoad(vreg, width, ptrAtom, b)); cur <- body
                | LStore(width, ptr, value, body) ->
                    clearLinearPrimCse cse
                    let ptrAtom = lowerValue ctx ptr
                    let valAtom = lowerValue ctx value
                    frames.Add(fun b -> Low.Store(width, ptrAtom, valAtom, b)); cur <- body
                | LLetAllocBox(var, initial, body) ->
                    clearLinearPrimCse cse
                    let vreg = bindVar ctx var
                    let initAtom = lowerValue ctx initial
                    let allocPtrReg = fresh ctx
                    let newAllocPtrReg = fresh ctx
                    frames.Add(fun b ->
                        Low.LetAllocPtr(allocPtrReg,
                            Low.LetPrim(vreg, Low.runtimeLowBuiltin "heap_ref_from_abs_ptr", [Low.Vreg allocPtrReg],
                                Low.LetPtrAdd(newAllocPtrReg, Low.Vreg allocPtrReg, Low.Lit BoxLayout.Size,
                                    Low.SetAllocPtr(Low.Vreg newAllocPtrReg,
                                        Low.HeapStore(W32, Low.Vreg vreg, BoxLayout.HeaderOffset, Low.Lit BoxLayout.Header,
                                            Low.HeapStore(W32, Low.Vreg vreg, BoxLayout.ValueOffset, initAtom, b)))))))
                    cur <- body
                | LLetLoadBox(var, box, body) ->
                    let vreg = bindVar ctx var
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
                    let vreg = bindVar ctx var
                    ctx.ClosureFuncVars.[var] <- funcName
                    let funcLabel = Ident.toLabel funcName
                    let closureSize = ClosureLayout.size (List.length captures)
                    let allocPtrReg = fresh ctx
                    let newAllocPtrReg = fresh ctx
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
                    if System.Environment.GetEnvironmentVariable("JS_TRACE_CLOSURE_CALL_META") = "1" then
                        let userParamText =
                            match funcUserParamCounts.TryGetValue(funcName) with
                            | true, pc -> string pc
                            | false, _ -> "-"
                        let hasEnvText =
                            match ctx.FuncEnvParams.TryGetValue(funcName) with
                            | true, value -> string value
                            | false, _ -> "-"
                        eprintfn
                            "[closure-meta] func=%s captures=%d userParams=%s hasEnv=%s callMeta=0x%X"
                            funcLabel
                            captures.Length
                            userParamText
                            hasEnvText
                            (uint64 callMetaVal)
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
                    let vreg = bindVar ctx var
                    let envReg = getVar ctx env
                    match ctx.EnvSlotClosureTargets with
                    | Some(envId, slots) when envId = env ->
                        match slots.TryGetValue slot with
                        | true, target -> ctx.ClosureFuncVars.[var] <- target
                        | false, _ -> ()
                    | _ -> ()
                    frames.Add(fun b -> Low.LetHeapLoad(vreg, W32, Low.Vreg envReg, ClosureLayout.captureOffset slot, b))
                    cur <- body
                | LLetJsPropGet(var, obj, prop, body) ->
                    clearLinearPrimCse cse
                    let vreg = bindVar ctx var
                    let objAtom = lowerValue ctx obj
                    let keyAtom = Low.Lit(allocPermanentString prop)
                    let coercible = coercibleReadWrapper ctx objAtom
                    frames.Add(fun b -> coercible (Low.LetPrim(vreg, Low.javaScriptLowBuiltin "obj_get_by_val", [objAtom; keyAtom], b))); cur <- body
                | LJsPropSet(obj, prop, value, body) ->
                    clearLinearPrimCse cse
                    let objAtom = lowerValue ctx obj
                    let keyAtom = Low.Lit(allocPermanentString prop)
                    let valAtom = lowerValue ctx value
                    frames.Add(fun b -> Low.LetPrim(fresh ctx, Low.javaScriptLowBuiltin "obj_set_by_val", [objAtom; keyAtom; valAtom], b)); cur <- body
                | LLetJsPropGetDyn(var, obj, key, body) ->
                    clearLinearPrimCse cse
                    let vreg = bindVar ctx var
                    let objAtom = lowerValue ctx obj
                    let keyAtom = lowerValue ctx key
                    let coercible = coercibleReadWrapper ctx objAtom
                    frames.Add(fun b -> coercible (Low.LetPrim(vreg, Low.javaScriptLowBuiltin "obj_get_by_val", [objAtom; keyAtom], b))); cur <- body
                | LJsPropSetDyn(obj, key, value, body) ->
                    clearLinearPrimCse cse
                    let objAtom = lowerValue ctx obj
                    let keyAtom = lowerValue ctx key
                    let valAtom = lowerValue ctx value
                    frames.Add(fun b -> Low.LetPrim(fresh ctx, Low.javaScriptLowBuiltin "obj_set_by_val", [objAtom; keyAtom; valAtom], b)); cur <- body
                | LLetJsArrayGet(var, arr, idx, body) ->
                    clearLinearPrimCse cse
                    let vreg = bindVar ctx var
                    let arrAtom = lowerValue ctx arr
                    let idxAtom = lowerValue ctx idx
                    frames.Add(fun b -> Low.LetJsArrayGet(vreg, arrAtom, idxAtom, b)); cur <- body
                | LJsArraySet(arr, idx, value, body) ->
                    clearLinearPrimCse cse
                    let arrAtom = lowerValue ctx arr
                    let idxAtom = lowerValue ctx idx
                    let valAtom = lowerValue ctx value
                    frames.Add(fun b -> Low.JsArraySet(arrAtom, idxAtom, valAtom, b)); cur <- body
                | LLetJsNewArray(var, elems, body) ->
                    clearLinearPrimCse cse
                    let vreg = bindVar ctx var
                    let elemAtoms = lowerValues ctx elems
                    frames.Add(fun b -> Low.LetJsNewArray(vreg, elemAtoms, b)); cur <- body
                | LLetJsNewObject(var, props, body) ->
                    clearLinearPrimCse cse
                    let vreg = bindVar ctx var
                    let propAtoms = props |> List.map (fun (k, v) -> (k, lowerValue ctx v))
                    frames.Add(fun b -> Low.LetJsNewObject(vreg, propAtoms, b)); cur <- body
                | LLetFuncAddr(var, funcName, body) ->
                    let vreg = bindVar ctx var
                    frames.Add(fun b -> Low.LetFuncAddr(vreg, Ident.toLabel funcName, b)); cur <- body
                | LLetICGet(var, obj, propHash, icDataAddr, body) ->
                    clearLinearPrimCse cse
                    let vreg = bindVar ctx var
                    let objAtom = lowerValue ctx obj
                    // Same RequireObjectCoercible guard as the plain reads: HlIcSeed
                    // rewrites an in-loop named read to this IC node, so a nullish
                    // receiver must still throw (never probe the IC with a non-object).
                    let coercible = coercibleReadWrapper ctx objAtom
                    frames.Add(fun b -> coercible (Low.LetICGet(vreg, objAtom, propHash, icDataAddr, b))); cur <- body
                | LLetAwait _ ->
                    clearLinearPrimCse cse
                    keepGoing <- false
                | LCall(var, func, args, body) ->
                    clearLinearPrimCse cse
                    let vreg = bindVar ctx var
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
                        not (ctx.JsEntryFuncs.Contains func)
                        && (ctx.DirectCallFuncs.Contains(func)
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
                    let vreg = bindVar ctx var
                    let addrAtom = lowerValue ctx addr
                    let argAtoms = lowerValues ctx args
                    if ctx.JsCallConvention then
                        match argAtoms with
                        | thisAtom :: restArgAtoms -> frames.Add(fun b -> Low.JsCallIndirect(vreg, addrAtom, thisAtom, restArgAtoms, b))
                        | [] -> frames.Add(fun b -> Low.CallIndirect(vreg, addrAtom, argAtoms, b))
                    else
                        frames.Add(fun b -> Low.CallIndirect(vreg, addrAtom, argAtoms, b))
                    clearLinearPrimCse cse
                    cur <- body
                | LJsCall(var, func, args, body) ->
                    clearLinearPrimCse cse
                    let vreg = bindVar ctx var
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
                    let vreg = bindVar ctx var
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
                    let vreg = bindVar ctx var
                    let closureAtom = lowerValue ctx closure
                    let argAtoms = lowerValues ctx args
                    let fIdxReg = fresh ctx
                    let idxReg = fresh ctx
                    let entryAddrReg = fresh ctx
                    let funcPtrReg = fresh ctx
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
                    let vreg = bindVar ctx var
                    let closureAtom = lowerValue ctx closure
                    let argAtoms = lowerValues ctx args
                    let fIdxReg = fresh ctx
                    let idxReg = fresh ctx
                    let entryAddrReg = fresh ctx
                    let funcPtrReg = fresh ctx
                    let funcTableBase = funcTableBaseAddr
                    // A JS-entry target (await-resume continuation) is compiled
                    // with the JsCall ABI, so an internal call to it must use the
                    // JsCall ABI too.
                    let targetIsJsEntry =
                        match closure with
                        | LVar closureId ->
                            match ctx.ClosureFuncVars.TryGetValue closureId with
                            | true, funcName -> ctx.JsEntryFuncs.Contains funcName
                            | false, _ -> false
                        | LConst _ -> false
                    let callBody b =
                        if targetIsJsEntry then
                            Low.JsCallIndirect(vreg, Low.Vreg funcPtrReg, Low.Lit Tag.Undefined, closureAtom :: argAtoms, b)
                        else
                            Low.CallIndirect(vreg, Low.Vreg funcPtrReg, closureAtom :: argAtoms, b)
                    frames.Add(fun b ->
                        Low.LetHeapLoad(fIdxReg, W32, closureAtom, ClosureLayout.FuncIdxOffset,
                            Low.LetPrim(idxReg, Low.LowOp(IAnd W64), [Low.Vreg fIdxReg; Low.Lit ~~~7L],
                                Low.LetPrim(entryAddrReg, Low.LowOp(IAdd W64), [Low.Lit funcTableBase; Low.Vreg idxReg],
                                    Low.LetLoad(funcPtrReg, W64, Low.Vreg entryAddrReg,
                                        callBody b)))))
                    clearLinearPrimCse cse
                    cur <- body
                | LFSharpClosureCall(var, closure, args, body) ->
                    clearLinearPrimCse cse
                    let vreg = bindVar ctx var
                    let closureAtom = lowerValue ctx closure
                    let argAtoms = lowerValues ctx args
                    let fIdxReg = fresh ctx
                    let idxReg = fresh ctx
                    let entryAddrReg = fresh ctx
                    let funcPtrReg = fresh ctx
                    let funcTableBase = funcTableBaseAddr
                    let targetFunc =
                        match closure with
                        | LVar closureId ->
                            match ctx.ClosureFuncVars.TryGetValue closureId with
                            | true, funcName -> Some funcName
                            | false, _ -> None
                        | LConst _ -> None
                    let targetHasThis, targetHasEnv =
                        match targetFunc with
                        | Some funcName ->
                            let hasThis =
                                match ctx.FuncThisParams.TryGetValue funcName with
                                | true, value -> value
                                | false, _ -> false
                            let hasEnv =
                                match ctx.FuncEnvParams.TryGetValue funcName with
                                | true, value -> value
                                | false, _ -> false
                            hasThis, hasEnv
                        | None ->
                            false, true
                    let fsharpCallBody b =
                        match targetFunc, targetHasThis, targetHasEnv with
                        | _, true, true ->
                            match argAtoms with
                            | thisArg :: restArgs ->
                                Low.JsCallIndirect(vreg, Low.Vreg funcPtrReg, thisArg, closureAtom :: restArgs, b)
                            | [] ->
                                Low.JsCallIndirect(vreg, Low.Vreg funcPtrReg, Low.Lit Tag.Undefined, [closureAtom], b)
                        | _, true, false ->
                            match argAtoms with
                            | thisArg :: restArgs ->
                                Low.JsCallIndirect(vreg, Low.Vreg funcPtrReg, thisArg, restArgs, b)
                            | [] ->
                                Low.JsCallIndirect(vreg, Low.Vreg funcPtrReg, Low.Lit Tag.Undefined, [], b)
                        | Some funcName, false, true when ctx.JsEntryFuncs.Contains funcName ->
                            // JS-entry target: defined with the JsCall ABI.
                            Low.JsCallIndirect(vreg, Low.Vreg funcPtrReg, Low.Lit Tag.Undefined, closureAtom :: argAtoms, b)
                        | _, false, true ->
                            Low.CallIndirect(vreg, Low.Vreg funcPtrReg, closureAtom :: argAtoms, b)
                        | _, false, false ->
                            Low.CallIndirect(vreg, Low.Vreg funcPtrReg, argAtoms, b)
                    frames.Add(fun b ->
                        Low.LetHeapLoad(fIdxReg, W32, closureAtom, ClosureLayout.FuncIdxOffset,
                            Low.LetPrim(idxReg, Low.LowOp(IAnd W64), [Low.Vreg fIdxReg; Low.Lit ~~~7L],
                                Low.LetPrim(entryAddrReg, Low.LowOp(IAdd W64), [Low.Lit funcTableBase; Low.Vreg idxReg],
                                    Low.LetLoad(funcPtrReg, W64, Low.Vreg entryAddrReg,
                                        fsharpCallBody b)))))
                    clearLinearPrimCse cse
                    cur <- body
                | LIfJsBool _ | LIfRawBool _ | LHalt _ ->
                    keepGoing <- false
                | LLetCont _ | LAppCont _ | LTry _ | LThrow _ | LRethrow _ ->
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
                                    let regs = pars |> List.map (bindVar ctx)
                                    ctx.LoopConts.[name] <- (labelName, regs)
                                    ctx.LoopContsByLabel.[Ident.toLabel name] <- (labelName, regs)
                                    labelName, regs
                            elif ctx.CatchHandlerConts.Contains(nameLabel) then
                                if not (ctx.LoopConts.ContainsKey(name)) then
                                    let labelName = "join_" + nameLabel
                                    let regs = pars |> List.map (bindVar ctx)
                                    ctx.LoopConts.[name] <- (labelName, regs)
                                    ctx.LoopContsByLabel.[nameLabel] <- (labelName, regs)
                                ctx.LoopConts.[name]
                            else
                                let labelName = "join_" + nameLabel
                                let regs = pars |> List.map (bindVar ctx)
                                ctx.LoopConts.[name] <- (labelName, regs)
                                ctx.LoopContsByLabel.[nameLabel] <- (labelName, regs)
                                labelName, regs
                        let (labelName, paramVregs) = ensureLoopCont()
                        push ctx contBody (fun lowContBody ->
                            push ctx body (fun lowBody ->
                                deliver itemCont (applyFrames (Low.MultiLabel([("__body_" + nameLabel, [], lowBody); (labelName, paramVregs, lowContBody)])) frames)))
                | Linearity.AwaitResume | Linearity.Escaping ->
                    let contHasEnvParam =
                        match pars with
                        | first :: _ -> isEnvParam first
                        | [] -> false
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
                        FuncEnvParams = ctx.FuncEnvParams
                        ClosureFuncVars = System.Collections.Generic.Dictionary<Ident, Ident>()
                        EnvSlotClosureTargets =
                            match envParamOf pars, envSlotClosureTargets.TryGetValue name with
                            | Some envId, (true, slots) -> Some(envId, slots)
                            | _ -> None
                        DirectCallFuncs = ctx.DirectCallFuncs
                        JsEntryFuncs = ctx.JsEntryFuncs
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
                    pars |> List.iteri (fun i p -> contCtx.Vars.[p] <- i)
                    contCtx.NextVReg <- List.length pars
                    preRegisterHandlerConts contCtx contBody
                    push contCtx contBody (fun lowContBody ->
                        let contFun: Low.FunDef = {
                            Name = nameLabel
                            Params = List.length pars
                            ThisParam = false
                            EnvParam = contHasEnvParam
                            // An Escaping continuation is applied by lowered code
                            // (LAppCont -> CallIndirect), which uses the direct-call
                            // ABI. An AwaitResume continuation is entered from JS
                            // through fn_apply, so it must use the JsCall ABI.
                            DirectCallAbi = (kind <> Linearity.AwaitResume)
                            Body = prependUninitInits contCtx lowContBody
                        }
                        ctx.LiftedConts.Add(contFun)
                        ctx.ClosureConts.[name] <- max 0 contUserParamCount
                        ctx.PendingConts.[name] <- (pars, contBody)
                        push ctx body (fun lowBody -> deliver itemCont (applyFrames lowBody frames)))
            | LLetAwait(_var, promise, asyncPromise, resumeCont, _resumeBody) ->
                let promiseAtom = lowerValue ctx promise
                let promiseReg = fresh ctx
                let asyncPromiseReg =
                    match ctx.Vars.TryGetValue(asyncPromise) with
                    | true, reg -> reg
                    | false, _ ->
                        let reg = fresh ctx
                        ctx.Vars.[asyncPromise] <- reg
                        reg
                let resumeClosureAtom = lowerValue ctx (LVar resumeCont)
                let attachResultReg = fresh ctx
                let attachMissStateReg = fresh ctx
                let attachMissValueReg = fresh ctx
                let attachMissStateShiftedReg = fresh ctx
                let attachMissStateTaggedReg = fresh ctx
                let attachMissArgsReg = fresh ctx
                let attachMissCallResultReg = fresh ctx
                let continueWith stateReg valueReg stateShiftedReg stateTaggedReg argsReg callResultReg =
                    Low.LetPrim(
                        stateShiftedReg,
                        Low.LowOp(IShl W64),
                        [Low.Vreg stateReg; Low.Lit 3L],
                        Low.LetPrim(
                            stateTaggedReg,
                            Low.LowOp(IOr W64),
                            [Low.Vreg stateShiftedReg; Low.Lit 1L],
                            Low.LetJsNewArray(
                                argsReg,
                                [Low.Vreg stateTaggedReg; Low.Vreg valueReg],
                                Low.LetPrim(
                                    callResultReg,
                                    Low.javaScriptLowBuiltin "fn_apply",
                                    [resumeClosureAtom; Low.Lit Js.IR.Types.Tag.Undefined; Low.Vreg argsReg],
                                    Low.Return(Low.Vreg asyncPromiseReg)))))
                let continueAfterAttachMiss =
                    Low.LetPrim(
                        attachMissStateReg,
                        Low.javaScriptLowBuiltin "promise_get_state_any",
                        [Low.Vreg promiseReg],
                        Low.LetPrim(
                            attachMissValueReg,
                            Low.javaScriptLowBuiltin "promise_get_value_any",
                            [Low.Vreg promiseReg],
                            continueWith attachMissStateReg attachMissValueReg attachMissStateShiftedReg attachMissStateTaggedReg attachMissArgsReg attachMissCallResultReg))
                let suspendAwait =
                    Low.LetPrim(
                        attachResultReg,
                        Low.javaScriptLowBuiltin "promise_set_continuation_any",
                        [Low.Vreg promiseReg; resumeClosureAtom],
                        Low.CaseRawBool(
                            Low.Vreg attachResultReg,
                            Low.Return(Low.Vreg asyncPromiseReg),
                            continueAfterAttachMiss))
                let low =
                    Low.LetAtom(promiseReg, promiseAtom, suspendAwait)
                deliver itemCont (applyFrames low frames)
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
                        let resultReg = fresh ctx
                        let fIdxReg = fresh ctx
                        let idxReg = fresh ctx
                        let entryAddrReg = fresh ctx
                        let funcPtrReg = fresh ctx
                        let funcTableBase = funcTableBaseAddr
                        // A JS-entry continuation (await-resume) is compiled with
                        // the JsCall ABI; applying it from lowered code must use
                        // that ABI too.
                        let callBody =
                            if ctx.JsEntryFuncs.Contains cont then
                                Low.JsCallIndirect(resultReg, Low.Vreg funcPtrReg, Low.Lit Tag.Undefined, closureAtom :: argAtoms, Low.Return(Low.Vreg resultReg))
                            else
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
            | LIfJsBool(cond, thn, els) ->
                let condAtom = lowerValue ctx cond
                pushWithCse ctx cse thn (fun lowThn ->
                    pushWithCse ctx cse els (fun lowEls ->
                        deliver itemCont (
                            applyFrames
                                (Low.CaseJsBool(condAtom, lowThn, lowEls))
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
                let handlerLabel = "catch_" + string (fresh ctx)
                let scheduleHandler finish =
                    match catchAll with
                    | Some h -> push ctx h finish
                    | None ->
                        match catches with
                        | (_, pars, h) :: _ ->
                            if not (List.isEmpty pars) then
                                let p = List.head pars
                                let exnReg = fresh ctx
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
            | LRethrow _ ->
                deliver itemCont (applyFrames (Low.ThrowWithUnwind(Low.Lit 0L, Low.Lit 0L)) frames)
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
    let funcEnvParams = System.Collections.Generic.Dictionary<Ident, bool>()
    let directCallFuncs =
        if jsCallConvention then computeDirectCallAbiCandidates prog
        else System.Collections.Generic.HashSet<Ident>()
    // Await-resume continuations are entered from JS: `LLetAwait` lowers to
    // `fn_apply(resumeClosure, ...)` for an already-settled promise, and the
    // promise reaction drain calls the very same closure as a JS function when
    // the promise settles later. Both entries use the JsCall ABI, so the
    // continuation must be defined (and internally called) with that ABI — the
    // `env && not this` shape would otherwise select the direct-call ABI and
    // every parameter would be read from the wrong stack slot. Identity comes
    // from the IR: the AwaitResume continuation kind, and `IsJsEntry` on the
    // functions those continuations were lifted into. No names, no walk order.
    let jsEntryFuncs = collectJsEntryFunctions prog
    envSlotClosureTargets <- computeEnvSlotClosureTargets prog
    let explicitFunctionNames = System.Collections.Generic.Dictionary<string, string>()
    for (funcLabel, jsName) in preseedFunctionNames do
        explicitFunctionNames.[funcLabel] <- jsName
    preseedFunctionNames <- []
    for f in prog.Functions do
        let hasThis, hasEnv = f.HasThisParam, f.HasEnvParam
        funcThisParams.[f.Name] <- hasThis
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
                match f.Name with
                | (n, 0) -> n
                | _ -> ""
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
            FuncEnvParams = funcEnvParams
            ClosureFuncVars = System.Collections.Generic.Dictionary<Ident, Ident>()
            EnvSlotClosureTargets =
                if jsCallConvention && f.HasEnvParam then
                    match envParamOf f.Params, envSlotClosureTargets.TryGetValue f.Name with
                    | Some envId, (true, slots) -> Some(envId, slots)
                    | _ -> None
                else None
            DirectCallFuncs = directCallFuncs
            JsEntryFuncs = jsEntryFuncs
            HasEnvParam = false
            CaptureParamCount = 0
            UninitVRegs = ResizeArray<Low.VReg>()
            CatchHandlerConts = scanCatchHandlers f.Body
            ForceOneShotLabels = forceOneShotLabels
        }
        let hasThisParam = jsCallConvention && f.HasThisParam
        let hasEnvParam = jsCallConvention && f.HasEnvParam
        ctx.HasEnvParam <- hasEnvParam
        let captureCount =
            match CoreToCFG.captureParamCounts.TryGetValue(fNameLabel) with
            | true, c -> c
            | false, _ -> 0
        ctx.CaptureParamCount <- captureCount
        if hasThisParam then
            // First param (this/arrowThis) gets vreg 0 (loaded from [RBP+16] by codegen prologue)
            ctx.Vars.[f.Params.Head] <- 0
            // Remaining params get vregs 1, 2, ... (loaded from [RBP+32+] by prologue)
            f.Params.Tail |> List.iteri (fun i p -> ctx.Vars.[p] <- i + 1)
            ctx.NextVReg <- List.length f.Params
        else
            f.Params |> List.iteri (fun i p -> ctx.Vars.[p] <- i)
            ctx.NextVReg <- List.length f.Params
        preRegisterHandlerConts ctx f.Body
        let body = lower ctx f.Body
        let directCallAbi =
            not (jsEntryFuncs.Contains f.Name)
            && (directCallFuncs.Contains(f.Name)
                || (hasEnvParam && not hasThisParam))
        { Low.Name = fNameLabel
          Low.Params = List.length f.Params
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
        FuncEnvParams = funcEnvParams
        ClosureFuncVars = System.Collections.Generic.Dictionary<Ident, Ident>()
        EnvSlotClosureTargets = None
        DirectCallFuncs = directCallFuncs
        JsEntryFuncs = jsEntryFuncs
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
            | Linearity.LLetLoad(_, _, _, body) | Linearity.LStore(_, _, _, body)
            | Linearity.LLetAllocBox(_, _, body) | Linearity.LLetLoadBox(_, _, body) | Linearity.LStoreBox(_, _, body)
            | Linearity.LLetMakeClosure(_, _, _, body) | Linearity.LLetEnvGet(_, _, _, body)
            | Linearity.LLetJsPropGet(_, _, _, body) | Linearity.LJsPropSet(_, _, _, body)
            | Linearity.LLetJsPropGetDyn(_, _, _, body) | Linearity.LJsPropSetDyn(_, _, _, body)
            | Linearity.LLetJsArrayGet(_, _, _, body) | Linearity.LJsArraySet(_, _, _, body)
            | Linearity.LLetJsNewArray(_, _, body) | Linearity.LLetJsNewObject(_, _, body)
            | Linearity.LLetFuncAddr(_, _, body) | Linearity.LLetICGet(_, _, _, _, body)
            | Linearity.LCall(_, _, _, body) | Linearity.LCallIndirect(_, _, _, body)
            | Linearity.LJsCall(_, _, _, body) | Linearity.LJsCallIndirect(_, _, _, body)
            | Linearity.LJsClosureCall(_, _, _, body)
            | Linearity.LInternalClosureCall(_, _, _, body)
            | Linearity.LFSharpClosureCall(_, _, _, body) -> countStack.Push(body)
            | Linearity.LLetCont(_, _, _, contBody, body) -> countStack.Push(body); countStack.Push(contBody)
            | Linearity.LIfJsBool(_, thn, els)
            | Linearity.LIfRawBool(_, thn, els) -> countStack.Push(thn); countStack.Push(els)
            | Linearity.LTry(body, catches, catchAll) ->
                countStack.Push(body)
                for (_, _, h) in catches do countStack.Push(h)
                match catchAll with Some h -> countStack.Push(h) | None -> ()
            | _ -> ()
        eprintfn "[lower] lowering main (%d nodes, %d lifted conts so far)..." mainSize liftedConts.Count
    let loweredMain = lower mainCtx prog.Main |> prependUninitInits mainCtx

    // Diagnostic: scan ALL functions for calls to wa/Ta (including indirect)
    let allFuncs = loweredFunctions @ (liftedConts |> Seq.toList)
    let mutable indirectCallerCount = 0
    for func in allFuncs do
        let callTargets = ResizeArray<string>()
        let stack = System.Collections.Generic.Stack<Low.Expr>()
        stack.Push(func.Body)
        while stack.Count > 0 do
            match stack.Pop() with
            | Low.Call(_, fn, _, b) -> callTargets.Add(sprintf "Call(%s)" fn); stack.Push(b)
            | Low.JsCall(_, fn, _, _, b) -> callTargets.Add(sprintf "JsCall(%s)" fn); stack.Push(b)
            | Low.CallIndirect(_, _, _, b) -> callTargets.Add("CallIndirect"); stack.Push(b)
            | Low.JsCallIndirect(_, _, _, _, b) -> callTargets.Add("JsCallIndirect"); stack.Push(b)
            | Low.CallDirect(_, addr, _, b) -> callTargets.Add(sprintf "CallDirect(0x%X)" addr); stack.Push(b)
            | Low.LetFuncAddr(_, fn, b) -> callTargets.Add(sprintf "FuncAddr(%s)" fn); stack.Push(b)
            | Low.LetAtom(_, _, b) | Low.LetPrim(_, _, _, b) | Low.LetLoad(_, _, _, b) | Low.Store(_, _, _, b)
            | Low.LetPtrAdd(_, _, _, b) | Low.LetHeapLoad(_, _, _, _, b) | Low.HeapStore(_, _, _, _, b)
            | Low.LetAllocPtr(_, b) | Low.SetAllocPtr(_, b) | Low.LetJsArgCount(_, b) | Low.LetJsArgsBase(_, b)
            | Low.LetJsPropGet(_, _, _, b) | Low.LetJsPropGetDyn(_, _, _, b) | Low.JsPropSet(_, _, _, b) | Low.JsPropSetDyn(_, _, _, b)
            | Low.LetJsArrayGet(_, _, _, b) | Low.JsArraySet(_, _, _, b) | Low.LetJsNewArray(_, _, b)
            | Low.LetFSharpPackedAggregate(_, _, _, b) | Low.LetJsNewObject(_, _, b)
            | Low.LetICGet(_, _, _, _, b) | Low.PushCatch(_, b) | Low.PopCatch(b) | Low.Label(_, b) ->
                stack.Push(b)
            | Low.CaseJsBool(_, thn, els)
            | Low.CaseRawBool(_, thn, els) -> stack.Push(thn); stack.Push(els)
            | Low.MultiLabel blocks -> for (_, _, b) in blocks do stack.Push(b)
            | Low.Loop(_, _, _, body, after) -> stack.Push(body); stack.Push(after)
            | Low.PushCatchFrame(_, _, body, after) -> stack.Push(body); stack.Push(after)
            | _ -> ()
        // Print functions referencing wa/Ta OR having indirect calls with FuncAddr(wa)
        let hasWaOrTa = callTargets |> Seq.exists (fun t -> t.Contains("(wa)") || t.Contains("(Ta)"))
        let hasIndirect = callTargets |> Seq.exists (fun t -> t.Contains("Indirect"))
        if hasWaOrTa then
            eprintfn "[LowIR] func '%s' callTargets: %s" func.Name (callTargets |> Seq.toArray |> String.concat ", ")
        if hasIndirect && (callTargets |> Seq.exists (fun t -> t.Contains("FuncAddr(wa)") || t.Contains("FuncAddr(Ta)"))) then
            indirectCallerCount <- indirectCallerCount + 1
            eprintfn "[LowIR-INDIRECT] func '%s' has indirect+FuncAddr: %s" func.Name (callTargets |> Seq.toArray |> String.concat ", ")
    eprintfn "[LowIR] Total functions: %d, indirect callers of wa/Ta: %d" allFuncs.Length indirectCallerCount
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
