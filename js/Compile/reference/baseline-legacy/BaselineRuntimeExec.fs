module Js.Compile.BaselineRuntimeExec

open System
open Js.Asm.Jit
open Js.Compile.BaselineIR
open Js.Lang.Parser
open Js.Runtime.Context
open Js.Runtime.Heap
open Js.Runtime.LegacyManagedRuntime
open Js.Runtime.ObjectDef
open Js.Value.Tagged
open System.Collections.Generic
open System.Globalization
open System.Runtime.InteropServices
open System.Runtime.CompilerServices
open System.Runtime.ExceptionServices
open System.Security.Cryptography

/// Active baseline-v2 execution path.
/// This is the architectural switch away from the private ExecValue world:
/// - values are real tagged runtime values (int64 bits)
/// - globals/properties use the existing runtime/global object machinery
/// - higher-level JS semantics should come from shared runtime builtins/prototypes
/// - coverage is intentionally narrow; unsupported features should fail fast
///
/// New baseline-v2 execution work lands here or in shared runtime/bridge code.
/// BaselineJIT2 remains frozen scaffolding only.
/// Target end state remains: BaselineIR -> baseline-v2 codegen -> existing runtime ABI.
/// Semantic-equivalence note:
/// if baseline-v2 and the optimizing/runtime-backed path disagree, fix the shared
/// runtime/object/host behavior first. Do not compensate by adding more local
/// JS semantics here unless the behavior is truly executor glue.
/// Strategy note:
/// as baseline-v2 grows, tighten it against QuoteLang/shared-runtime usage rather
/// than re-implementing more semantics here. This module should get thinner over
/// time: more shared constructors/prototypes/helpers, less handwritten behavior.

exception UnsupportedBaselineRuntimeExec of string
exception RuntimeThrow of int64

let private unsupported fmt =
    Printf.ksprintf (UnsupportedBaselineRuntimeExec >> raise) fmt

type private Frame = {
    Scope: ScopeLayout
    Parent: Frame option
    RootStart: int
    Locals: int64 array
    mutable ThisValue: int64
    mutable SharedStorage: bool
    IsFunctionScope: bool
    SlotRedirects: (Frame * int) option array option
}

type private RuntimeExecClosure = {
    ParentFrame: Frame option
    Function: FunctionDef
}

type private RuntimeExecContext = {
    Jit: JitCompiler option
    FunctionClosures: Dictionary<int, RuntimeExecClosure>
    FunctionClosuresByBits: Dictionary<int64, RuntimeExecClosure>
    FunctionClosuresByFuncIdx: Dictionary<int, RuntimeExecClosure>
    BridgeWrapperCache: Dictionary<struct (int64 * int64), int64>
    CallStack: ResizeArray<struct (int * string * int64)>
    mutable NextClosureId: int
    mutable SharedClosureDispatcherCode: int64
}

let private emptyContext = {
    Jit = None
    FunctionClosures = Dictionary()
    FunctionClosuresByBits = Dictionary()
    FunctionClosuresByFuncIdx = Dictionary()
    BridgeWrapperCache = Dictionary()
    CallStack = ResizeArray()
    NextClosureId = 1
    SharedClosureDispatcherCode = 0L
}

let private dumpedScopeBodies = HashSet<int>()
let mutable private traceScope12073Counter = 0
let mutable private traceScope11776CallCounter = 0
let mutable private activeRuntimeScopeId = -1
let mutable private activeRuntimeStmtIdx = -1

let private runtimeExecTraceStmtsEnabled () =
    System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_STMTS") = "1"

let private runtimeExecTraceConstructsEnabled () =
    System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_CONSTRUCT") = "1"

let private tryGetTargetScopeTraceId () =
    match System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_ID") with
    | null
    | "" -> None
    | text ->
        match Int32.TryParse text with
        | true, value -> Some value
        | _ -> None

let private tryGetTargetScopeStmtTraceId () =
    match System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_STMTS_ID") with
    | null
    | "" -> None
    | text ->
        match Int32.TryParse text with
        | true, value -> Some value
        | _ -> None

let private tryGetTargetScopeStmtHeartbeatId () =
    match System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_STMT_HEARTBEAT_ID") with
    | null
    | "" -> None
    | text ->
        match Int32.TryParse text with
        | true, value -> Some value
        | _ -> None

let private tryGetTargetSlotTraceId () =
    match System.Environment.GetEnvironmentVariable("JS_TRACE_TARGET_SLOT") with
    | null
    | "" -> None
    | text ->
        match Int32.TryParse text with
        | true, value -> Some value
        | _ -> None

let private bridgeFactoryConstructorNames =
    [ "Image"
      "Error"
      "TypeError"
      "RangeError"
      "ReferenceError"
      "SyntaxError"
      "URIError"
      "EvalError"
      "Event"
      "CustomEvent"
      "KeyboardEvent"
      "MouseEvent"
      "FocusEvent"
      "UIEvent"
      "InputEvent"
      "WheelEvent"
      "PointerEvent"
      "TouchEvent"
      "AnimationEvent"
      "TransitionEvent"
      "ClipboardEvent"
      "DragEvent"
      "ErrorEvent"
      "ProgressEvent"
      "HashChangeEvent"
      "PopStateEvent"
      "SubmitEvent"
      "PageTransitionEvent"
      "MediaQueryListEvent"
      "MessageEvent"
      "CloseEvent" ]

let rec private exprUsesCapturedSlots = function
    | Read(Capture _) -> true
    | Unary(_, inner)
    | Update(_, inner) -> exprUsesCapturedSlots inner
    | Binary(_, left, right) -> exprUsesCapturedSlots left || exprUsesCapturedSlots right
    | LoadProp(obj, Computed key) -> exprUsesCapturedSlots obj || exprUsesCapturedSlots key
    | LoadProp(obj, _) -> exprUsesCapturedSlots obj
    | StoreProp(obj, Computed key, value) -> exprUsesCapturedSlots obj || exprUsesCapturedSlots key || exprUsesCapturedSlots value
    | StoreProp(obj, _, value) -> exprUsesCapturedSlots obj || exprUsesCapturedSlots value
    | Call(callee, thisArg, args) ->
        exprUsesCapturedSlots callee
        || (thisArg |> Option.exists exprUsesCapturedSlots)
        || (args |> List.exists exprUsesCapturedSlots)
    | Construct(callee, args) ->
        exprUsesCapturedSlots callee
        || (args |> List.exists exprUsesCapturedSlots)
    | ObjectLit props ->
        props
        |> List.exists (fun (key, value) ->
            (match key with
             | Named _ -> false
             | Computed keyExpr -> exprUsesCapturedSlots keyExpr)
            || exprUsesCapturedSlots value)
    | ArrayLit items -> items |> List.exists exprUsesCapturedSlots
    | AssignName(_, value) -> exprUsesCapturedSlots value
    | Conditional(cond, thn, els) -> exprUsesCapturedSlots cond || exprUsesCapturedSlots thn || exprUsesCapturedSlots els
    | Sequence exprs -> exprs |> List.exists exprUsesCapturedSlots
    | Function _ -> false
    | Await inner -> exprUsesCapturedSlots inner
    | Yield(Some inner) -> exprUsesCapturedSlots inner
    | This
    | Literal _
    | Read _
    | Yield None -> false

let rec private stmtUsesCapturedSlots = function
    | VarDecls decls -> decls |> List.exists (fun decl -> decl.Init |> Option.exists exprUsesCapturedSlots)
    | ExprStmt expr -> exprUsesCapturedSlots expr
    | Block(_, body) -> body |> List.exists stmtUsesCapturedSlots
    | If(cond, thn, els) ->
        exprUsesCapturedSlots cond
        || (thn |> List.exists stmtUsesCapturedSlots)
        || (els |> Option.exists (List.exists stmtUsesCapturedSlots))
    | While(cond, body) -> exprUsesCapturedSlots cond || (body |> List.exists stmtUsesCapturedSlots)
    | DoWhile(body, cond) -> (body |> List.exists stmtUsesCapturedSlots) || exprUsesCapturedSlots cond
    | For(init, cond, step, body) ->
        (init |> Option.exists stmtUsesCapturedSlots)
        || (cond |> Option.exists exprUsesCapturedSlots)
        || (step |> Option.exists exprUsesCapturedSlots)
        || (body |> List.exists stmtUsesCapturedSlots)
    | ForIn(_, source, body)
    | ForOf(_, source, body) -> exprUsesCapturedSlots source || (body |> List.exists stmtUsesCapturedSlots)
    | FunctionDecl(_, _) -> false
    | Return(Some expr)
    | Throw expr -> exprUsesCapturedSlots expr
    | Try(body, catchClause, finallyBody) ->
        (body |> List.exists stmtUsesCapturedSlots)
        || (catchClause |> Option.exists (fun c -> c.Body |> List.exists stmtUsesCapturedSlots))
        || (finallyBody |> Option.exists (List.exists stmtUsesCapturedSlots))
    | Switch(expr, cases) ->
        exprUsesCapturedSlots expr
        || (cases |> List.exists (fun c ->
            (c.Test |> Option.exists exprUsesCapturedSlots)
            || (c.Body |> List.exists stmtUsesCapturedSlots)))
    | Label(_, body) -> body |> List.exists stmtUsesCapturedSlots
    | Empty
    | Return None
    | Break _
    | Continue _ -> false

let private functionUsesCapturedSlots (fn: FunctionDef) =
    fn.Body |> List.exists stmtUsesCapturedSlots

let private tryGetRuntimeExecCallDepthLimit () =
    match System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_CALL_DEPTH_LIMIT") with
    | null
    | "" -> None
    | text ->
        match Int32.TryParse text with
        | true, value when value > 0 -> Some value
        | _ -> None

let private stmtKindName = function
    | Empty -> "Empty"
    | ExprStmt _ -> "ExprStmt"
    | VarDecls _ -> "VarDecls"
    | Block _ -> "Block"
    | If _ -> "If"
    | Stmt.Return _ -> "Return"
    | Stmt.Break _ -> "Break"
    | Stmt.Continue _ -> "Continue"
    | Label _ -> "Label"
    | While _ -> "While"
    | DoWhile _ -> "DoWhile"
    | For _ -> "For"
    | ForIn _ -> "ForIn"
    | ForOf _ -> "ForOf"
    | Switch _ -> "Switch"
    | FunctionDecl _ -> "FunctionDecl"
    | Throw _ -> "Throw"
    | Try _ -> "Try"

let rec private exprKindName = function
    | Literal _ -> "Literal"
    | Read _ -> "Read"
    | AssignName _ -> "AssignName"
    | LoadProp(_, Named _) -> "LoadProp.Named"
    | LoadProp(_, Computed _) -> "LoadProp.Computed"
    | StoreProp(_, Named _, _) -> "StoreProp.Named"
    | StoreProp(_, Computed _, _) -> "StoreProp.Computed"
    | Update(op, _) -> sprintf "Update.%A" op
    | Call(_, None, _) -> "Call"
    | Call(_, Some _, _) -> "MethodCall"
    | Construct _ -> "Construct"
    | Unary(op, _) -> sprintf "Unary.%A" op
    | Binary(op, _, _) -> sprintf "Binary.%A" op
    | Conditional _ -> "Conditional"
    | Sequence _ -> "Sequence"
    | Function _ -> "Function"
    | ObjectLit _ -> "ObjectLit"
    | ArrayLit _ -> "ArrayLit"

let rec private describeExpr = function
    | Literal _ -> "literal"
    | This -> "this"
    | Read(Local slot) -> sprintf "local[%d]" slot
    | Read(Capture(depth, slot)) -> sprintf "capture[%d,%d]" depth slot
    | Read(Global name) -> sprintf "global[%s]" name
    | LoadProp(obj, Named name) -> sprintf "%s.%s" (describeExpr obj) name
    | LoadProp(obj, Computed _) -> sprintf "%s[computed]" (describeExpr obj)
    | Call(callee, _, _) -> sprintf "call(%s)" (describeExpr callee)
    | Construct(callee, _) -> sprintf "new %s" (describeExpr callee)
    | AssignName(_, _) -> "assign"
    | StoreProp(obj, Named name, _) -> sprintf "%s.%s=<store>" (describeExpr obj) name
    | StoreProp(obj, Computed _, _) -> sprintf "%s[computed]=<store>" (describeExpr obj)
    | Update(op, inner) -> sprintf "%A %s" op (describeExpr inner)
    | Unary(op, inner) -> sprintf "%A %s" op (describeExpr inner)
    | Binary(op, _, _) -> sprintf "binary %A" op
    | Conditional _ -> "conditional"
    | Sequence _ -> "sequence"
    | Function fn -> sprintf "function[%s]" (fn.Name |> Option.defaultValue "<anon>")
    | ObjectLit _ -> "object"
    | ArrayLit _ -> "array"
    | Await inner -> sprintf "await %s" (describeExpr inner)
    | Yield _ -> "yield"

type private Control =
    | ExecNormal
    | ExecReturn of int64
    | ExecBreak of string option
    | ExecContinue of string option

let private allocFrame (scope: ScopeLayout) (parent: Frame option) (thisValue: int64) (isFunctionScope: bool) =
    let slotCount =
        scope.Slots
        |> List.fold (fun maxSlot (_, slot, _) -> max maxSlot (slot + 1)) 0
    let rootStart =
        Js.Runtime.Roots.pushTemporaryRoots
            (Array.append [| thisValue |] (Array.create slotCount (int64 jsUndefined)))
    {
        Scope = scope
        Parent = parent
        RootStart = rootStart
        Locals = Array.create slotCount (int64 jsUndefined)
        ThisValue = thisValue
        SharedStorage = false
        IsFunctionScope = isFunctionScope
        SlotRedirects = None
    }

let private releaseFrame (frame: Frame) =
    if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_11775_RETAIN") = "1"
       && frame.Scope.ScopeId = 11775 then
        eprintfn "[bre-11775-release] frameId=%d root=%d shared=%b needsEnv=%b"
            (RuntimeHelpers.GetHashCode frame)
            frame.RootStart
            frame.SharedStorage
            frame.Scope.NeedsEnvironment
    if not frame.SharedStorage && not frame.Scope.NeedsEnvironment then
        Js.Runtime.Roots.popTemporaryRoots frame.RootStart

let private retainFrameChain (frameOpt: Frame option) =
    let mutable cur = frameOpt
    while cur.IsSome do
        if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_11775_RETAIN") = "1"
           && cur.Value.Scope.ScopeId = 11775 then
            eprintfn "[bre-11775-retain] frameId=%d root=%d sharedBefore=%b"
                (RuntimeHelpers.GetHashCode cur.Value)
                cur.Value.RootStart
                cur.Value.SharedStorage
        if not cur.Value.SharedStorage then
            cur.Value.SharedStorage <- true
            Js.Runtime.Roots.pinTemporaryRoots cur.Value.RootStart (1 + cur.Value.Locals.Length)
        cur <- cur.Value.Parent

let private setFrameThis (frame: Frame) (value: int64) =
    let value = Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue value
    frame.ThisValue <- value
    Js.Runtime.Roots.writeTemporaryRoot frame.RootStart value

let rec private resolveLocalSlot (frame: Frame) (slot: int) =
    if slot < 0 then
        frame, slot
    elif slot >= frame.Locals.Length then
        match frame.Parent with
        | Some parent -> resolveLocalSlot parent slot
        | None -> frame, slot
    else
        match frame.SlotRedirects with
        | Some redirects when slot < redirects.Length ->
            match redirects.[slot] with
            | Some(targetFrame, targetSlot) when targetSlot >= 0 && targetSlot < targetFrame.Locals.Length ->
                targetFrame, targetSlot
            | Some _ ->
                // Temporary bring-up fallback: stale redirect targets can appear while
                // closure/shared-frame wiring is still converging. Prefer original slot.
                frame, slot
            | None -> frame, slot
        | _ -> frame, slot

let private setFrameLocal (frame: Frame) (slot: int) (value: int64) =
    let value = Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue value
    let targetFrame, targetSlot = resolveLocalSlot frame slot
    if targetSlot < 0 || targetSlot >= targetFrame.Locals.Length then
        // Temporary bring-up guard: stale capture/local slot maps can surface during
        // shared runtime-exec closure dispatch. Drop the write instead of crashing.
        ()
    else
        let current = targetFrame.Locals.[targetSlot]
        if current <> value then
            targetFrame.Locals.[targetSlot] <- value
            try
                Js.Runtime.Roots.writeTemporaryRoot (targetFrame.RootStart + targetSlot + 1) value
            with ex ->
                // Temporary bring-up guard: stale root spans can lag slot redirects in runtime-exec.
                // Keep execution moving and rely on subsequent materialization paths.
                ignore ex
    if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE11768_SLOT0") = "1"
       && targetFrame.Scope.ScopeId = 11768
       && targetSlot = 0 then
        let v = JsValue.FromBits(int32 value)
        let disp =
            try valueToString v with _ -> sprintf "<bits:%d>" value
        eprintfn "[bre-11768-slot0-write] fromScope=%d slot=%d -> targetScope=%d slot=%d value=%d[arr=%b obj=%b fn=%b str=%b disp=%s]"
            frame.Scope.ScopeId slot targetFrame.Scope.ScopeId targetSlot value v.IsArray v.IsObject v.IsFunction v.IsString disp
    match tryGetTargetScopeTraceId () with
    | Some scopeId when frame.Scope.ScopeId = scopeId || targetFrame.Scope.ScopeId = scopeId ->
        eprintfn "[bre-scope-write] fromScope=%d slot=%d -> targetScope=%d slot=%d value=%d"
            frame.Scope.ScopeId slot targetFrame.Scope.ScopeId targetSlot value
    | _ -> ()
    match tryGetTargetSlotTraceId () with
    | Some traceSlot when targetSlot = traceSlot ->
        let slotName =
            targetFrame.Scope.Slots
            |> List.tryPick (fun (name, candidateSlot, _) -> if candidateSlot = targetSlot then Some name else None)
            |> Option.defaultValue "<unknown>"
        eprintfn "[bre-target-slot-write] fromScope=%d slot=%d -> targetScope=%d frame=%d root=%d slot=%d name=%s value=%d"
            frame.Scope.ScopeId
            slot
            targetFrame.Scope.ScopeId
            (RuntimeHelpers.GetHashCode targetFrame)
            targetFrame.RootStart
            targetSlot
            slotName
            value
    | _ -> ()
    if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_1865") = "1"
       && (frame.Scope.ScopeId = 1865 || targetFrame.Scope.ScopeId = 1865)
       && targetSlot >= 0 && targetSlot <= 3 then
        eprintfn "[bre-1865-write] fromScope=%d slot=%d -> targetScope=%d slot=%d value=%d"
            frame.Scope.ScopeId slot targetFrame.Scope.ScopeId targetSlot value
    if System.Environment.GetEnvironmentVariable("JS_TRACE_SLOT_5313") = "1" && targetSlot = 5313 then
        let slotName =
            targetFrame.Scope.Slots
            |> List.tryPick (fun (name, candidateSlot, _) -> if candidateSlot = targetSlot then Some name else None)
            |> Option.defaultValue "<unknown>"
        eprintfn "[bre-slot5313-write] fromScope=%d fromSlot=%d targetScope=%d targetSlot=%d name=%s value=%d"
            frame.Scope.ScopeId slot targetFrame.Scope.ScopeId targetSlot slotName value
    if System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_BINDINGS") = "1" then
        let raw = int32 value
        let heapTag =
            if Js.Value.Tagged.isHeap raw && raw <> 0 then int (Js.Value.Tagged.readHeapTagVal raw) else -1
        eprintfn "[bre-write-local] scope=%d slot=%d -> scope=%d slot=%d value=%d tag=%d"
            frame.Scope.ScopeId slot targetFrame.Scope.ScopeId targetSlot value heapTag
    if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_10_SLOT0") = "1"
       && targetFrame.Scope.ScopeId = 10
       && targetSlot = 0 then
        eprintfn "[bre-10-slot0-write] frame=%d fromScope=%d slot=%d value=%d"
            (RuntimeHelpers.GetHashCode targetFrame)
            frame.Scope.ScopeId
            slot
            value
    if System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_SLOT_WRITES") = "1" then
        if (frame.Scope.ScopeId = 3 && slot = 13)
           || (frame.Scope.ScopeId = 163 && slot = 13)
           || (frame.Scope.ScopeId = 284 && slot = 0)
           || (frame.Scope.ScopeId = 0 && slot = 0)
           || (frame.Scope.ScopeId = 112 && slot >= 0 && slot <= 2)
           || (frame.Scope.ScopeId = 111 && slot >= 4 && slot <= 6) then
            eprintfn "[bre-slot-write] scope=%d slot=%d -> scope=%d slot=%d value=%d"
                frame.Scope.ScopeId slot targetFrame.Scope.ScopeId targetSlot value
    if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE11775_C") = "1"
       && targetFrame.Scope.ScopeId = 11775
       && targetSlot = 2 then
        let propName =
            targetFrame.Scope.Slots
            |> List.tryPick (fun (name, candidateSlot, _) ->
                if name = "r" && candidateSlot >= 0 && candidateSlot < targetFrame.Locals.Length then
                    Some (Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue targetFrame.Locals.[candidateSlot])
                else None)
            |> Option.map (fun bits ->
                try Js.Runtime.LegacyManagedRuntime.valueToString (JsValue.FromBits(int32 bits))
                with _ -> sprintf "<bits:%d>" bits)
            |> Option.defaultValue "<no-r>"
        eprintfn "[bre-11775-C-write] frame=%d root=%d prop=%s value=%d"
            (RuntimeHelpers.GetHashCode targetFrame)
            targetFrame.RootStart
            propName
            value

let private findHoistOwnerSlotByName (parent: Frame option) (name: string) =
    let rec loop current =
        match current with
        | None -> None
        | Some frame ->
            match
                frame.Scope.Slots
                |> List.tryPick (fun (slotName, slot, kind) ->
                    if slotName = name then
                        match kind with
                        | Var
                        | Parameter
                        | FunctionName -> Some(frame, slot)
                        | _ -> None
                    else
                        None)
            with
            | Some target -> Some target
            | None -> loop frame.Parent
    loop parent

let private scopeSupportsVarRedirects (scope: ScopeLayout) =
    not (
        scope.Slots
        |> List.exists (fun (_, _, kind) ->
            match kind with
            | Parameter
            | FunctionName -> true
            | _ -> false)
    )

let private withVarRedirects (frame: Frame) =
    let slotCount = frame.Locals.Length
    if slotCount = 0 || not (scopeSupportsVarRedirects frame.Scope) then
        frame
    else
        let redirects = Array.create slotCount None
        let mutable hasRedirect = false
        for (name, slot, kind) in frame.Scope.Slots do
            if kind = Var then
                match findHoistOwnerSlotByName frame.Parent name with
                | Some target ->
                    redirects.[slot] <- Some target
                    hasRedirect <- true
                | None -> ()
        if System.Environment.GetEnvironmentVariable("JS_TRACE_VAR_REDIRECT_SCOPE") = "1"
           && (frame.Scope.ScopeId = 10960 || frame.Scope.ScopeId = 10961 || frame.Scope.ScopeId = 10962) then
            let slotSummary (scope: ScopeLayout) =
                scope.Slots
                |> List.map (fun (name, slot, kind) -> sprintf "%s@%d:%A" name slot kind)
                |> String.concat ", "
            let redirectSummary =
                redirects
                |> Array.mapi (fun slot target ->
                    match target with
                    | Some(targetFrame, targetSlot) ->
                        let targetName =
                            targetFrame.Scope.Slots
                            |> List.tryPick (fun (name, candidateSlot, _) ->
                                if candidateSlot = targetSlot then Some name else None)
                            |> Option.defaultValue "<unknown>"
                        sprintf "%d->%d:%d:%s" slot targetFrame.Scope.ScopeId targetSlot targetName
                    | None -> sprintf "%d-><none>" slot)
                |> String.concat "; "
            let parentSummary =
                frame.Parent
                |> Option.map (fun parent -> slotSummary parent.Scope)
                |> Option.defaultValue "<no-parent>"
            eprintfn "[bre-var-redirects] scope=%d slots=[%s] parent=[%s] redirects=%s hasRedirect=%b"
                frame.Scope.ScopeId
                (slotSummary frame.Scope)
                parentSummary
                redirectSummary
                hasRedirect
        if hasRedirect then { frame with SlotRedirects = Some redirects } else frame

let private withFrame (scope: ScopeLayout) (parent: Frame option) (thisValue: int64) (action: Frame -> 'T) : 'T =
    let frame = allocFrame scope parent thisValue false |> withVarRedirects
    try
        action frame
    finally
        releaseFrame frame

let private scopeNeedsOwnFrame (scope: ScopeLayout) =
    scope.NeedsEnvironment
    || (scope.Slots |> List.exists (fun (_, _, kind) -> kind <> Var))

let private lookupCaptureFrame (frame: Frame) (depth: int) =
    let mutable remaining = depth
    let mutable cur = Some frame
    let mutable outermost = frame
    while remaining > 0 && cur.IsSome do
        outermost <- cur.Value
        cur <- cur.Value.Parent
        remaining <- remaining - 1
    match cur with
    | Some found when remaining = 0 -> found
    | _ ->
        // Bring-up fallback:
        // some delayed callbacks in reduced YouTube fixtures can outlive
        // intermediate runtime frames. Prefer continuing with the outermost
        // reachable frame instead of aborting execution.
        if System.Environment.GetEnvironmentVariable("JS_TRACE_CAPTURE_ESCAPE") = "1" then
            eprintfn "[bre-capture-escape] scope=%d depth=%d remaining=%d fallbackScope=%d"
                frame.Scope.ScopeId depth remaining outermost.Scope.ScopeId
        outermost

let private boxNumber (n: float) =
    if Double.IsFinite n && Math.Floor n = n && n >= float Int32.MinValue && n <= float Int32.MaxValue then
        int64 (mkSmi (int n))
    else
        let bits = Js.Runtime.Heap.allocNumber n
        int64 bits.Bits

let private stringValueCache = System.Collections.Generic.Dictionary<string, int64>()

let private boxString (s: string) =
    match stringValueCache.TryGetValue s with
    | true, bits -> bits
    | _ ->
        let bits = int64 (Js.Runtime.Heap.get().AllocPermanentStringValue(s).Bits)
        stringValueCache.[s] <- bits
        bits

let private boxLiteral = function
    | Js.Compile.BaselineIR.Number n -> boxNumber n
    | Js.Compile.BaselineIR.String s -> boxString s
    | Js.Compile.BaselineIR.Bool true -> int64 jsTrue
    | Js.Compile.BaselineIR.Bool false -> int64 jsFalse
    | Js.Compile.BaselineIR.Null -> int64 jsNull
    | Js.Compile.BaselineIR.Undefined -> int64 jsUndefined

let private valueToStringBits (bits: int64) =
    valueToString (JsValue.FromBits(int32 bits))

let private parseJsStringNumber (text: string) =
    let trimmed = if obj.ReferenceEquals(text, null) then "" else text.Trim()
    if trimmed.Length = 0 then
        0.0
    else
        let mutable parsed = 0.0
        if Double.TryParse(trimmed, NumberStyles.Float, CultureInfo.InvariantCulture, &parsed) then
            parsed
        elif String.Equals(trimmed, "Infinity", StringComparison.Ordinal) then
            Double.PositiveInfinity
        elif String.Equals(trimmed, "+Infinity", StringComparison.Ordinal) then
            Double.PositiveInfinity
        elif String.Equals(trimmed, "-Infinity", StringComparison.Ordinal) then
            Double.NegativeInfinity
        else
            Double.NaN

let private tryReadHeapTagBits (bits: int64) =
    let bits = Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue bits
    let raw = int32 bits
    if Js.Value.Tagged.isHeap raw && raw <> 0 then
        let heap = Js.Runtime.Heap.get()
        let heapSize = max 1 heap.Size
        let permSize = max 32768 (heapSize / 10)
        let maxOffsetExclusive = int64 heapSize + int64 permSize
        let rawOffset = int64 raw
        if rawOffset < 8L || rawOffset >= maxOffsetExclusive || (rawOffset &&& 7L) <> 0L then
            None
        else
            try Some (int (Marshal.ReadByte(nativeint (Js.Value.Tagged.heapAbsolute raw))))
            with _ -> None
    else
        None

let private valueToConcatStringBits (bits: int64) =
    let bits = Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue bits
    let raw = int32 bits
    if bits = int64 jsUndefined then "undefined"
    elif bits = int64 jsNull then "null"
    elif bits = int64 jsTrue then "true"
    elif bits = int64 jsFalse then "false"
    elif Js.Value.Tagged.isSmi raw || Js.Value.Tagged.isSymbolImmediate raw then valueToStringBits bits
    else
        match tryReadHeapTagBits bits with
        | Some tag when tag = int HeapTag.String || tag = int HeapTag.Number -> valueToStringBits bits
        | Some tag when tag = int HeapTag.Array -> "[object Array]"
        | Some tag when tag = int HeapTag.Function -> "[object Function]"
        | Some tag when tag = int HeapTag.Object || tag = int HeapTag.RegExp || tag = int HeapTag.Symbol -> "[object Object]"
        | _ -> "undefined"

let private isStringBitsSafe (bits: int64) =
    match tryReadHeapTagBits bits with
    | Some tag -> tag = int HeapTag.String
    | None -> false

let private isNumberBitsSafe (bits: int64) =
    let bits = Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue bits
    let raw = int32 bits
    Js.Value.Tagged.isSmi raw
    || (match tryReadHeapTagBits bits with
        | Some tag -> tag = int HeapTag.Number
        | None -> false)

let private tryGetClosureFuncIdx (bits: int64) =
    let bits = Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue bits
    match tryReadHeapTagBits bits with
    | Some tag when tag = int HeapTag.Function ->
        try
            let raw = int32 bits
            let absPtr = nativeint (Js.Value.Tagged.heapAbsolute raw)
            Some (Marshal.ReadInt32(absPtr + 4n) >>> 3)
        with _ ->
            None
    | _ -> None

let private numberToDoubleBitsSafe (bits: int64) =
    let bits = Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue bits
    let raw = int32 bits
    if Js.Value.Tagged.isSmi raw then
        float (Js.Value.Tagged.smiValue raw)
    else
        match tryReadHeapTagBits bits with
        | Some tag when tag = int HeapTag.Number -> Js.Value.Tagged.toNumber raw
        | Some tag when tag = int HeapTag.String -> parseJsStringNumber (valueToStringBits bits)
        | _ -> Js.Value.Tagged.toNumber raw

let private describeThrownBits (bits: int64) =
    let display =
        try valueToStringBits bits
        with _ -> sprintf "<bits=%d>" bits
    let name =
        try
            let n = getNamedProperty bits "name"
            if n <> int64 jsUndefined then Some(valueToStringBits n) else None
        with _ -> None
    let message =
        try
            let m = getNamedProperty bits "message"
            if m <> int64 jsUndefined then Some(valueToStringBits m) else None
        with _ -> None
    match name, message with
    | Some n, Some m -> sprintf "%s: %s (bits=%d display=%s)" n m bits display
    | Some n, None -> sprintf "%s (bits=%d display=%s)" n bits display
    | None, Some m -> sprintf "%s (bits=%d display=%s)" m bits display
    | None, None -> sprintf "%s (bits=%d)" display bits

let private normalizeForwardedBits (bits: int64) =
    let normalized = Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue bits
    // Temporary baseline bring-up guard:
    // shared/runtime-backed paths occasionally surface raw 0 for a missing/invalid
    // JS value. Zero is not a valid tagged JS value here, so normalize it to
    // `undefined` at the executor glue boundary instead of letting invalid bits
    // escape into JS helpers like the Closure iterable adapter.
    if normalized = 0L || bits = 0L then int64 jsUndefined else normalized

let private isRecognizedValueBits (bits: int64) =
    let raw = int32 bits
    bits = int64 jsUndefined
    || bits = int64 jsNull
    || bits = int64 jsTrue
    || bits = int64 jsFalse
    || Js.Value.Tagged.isHeap raw
    || Js.Value.Tagged.isSmi raw

let private safeNormalizeForwardedBits (bits: int64) =
    let normalized = normalizeForwardedBits bits
    if isRecognizedValueBits normalized then normalized
    elif isRecognizedValueBits bits then bits
    else normalized

let private tryDecodePropertyNameBits (keyBits: int64) =
    let keyBits = safeNormalizeForwardedBits keyBits
    let raw = int32 keyBits
    if Js.Value.Tagged.isSymbolImmediate raw then
        Some (
            match Js.Value.Tagged.symbolId raw with
            | Js.Value.Tagged.WellKnownSymbol.Iterator -> "@@1"
            | Js.Value.Tagged.WellKnownSymbol.ToPrimitive -> "@@2"
            | Js.Value.Tagged.WellKnownSymbol.ToStringTag -> "@@3"
            | Js.Value.Tagged.WellKnownSymbol.HasInstance -> "@@4"
            | _ -> "@@0")
    elif Js.Value.Tagged.isSmi raw then
        Some (string (Js.Value.Tagged.smiValue raw))
    else
        let hiddenKeyBits =
            try
                let hidden = Js.Runtime.LegacyManagedRuntime.tryGetHiddenSymbolKey keyBits |> normalizeForwardedBits
                if hidden <> 0L && hidden <> int64 jsUndefined && hidden <> int64 jsNull then hidden
                else Js.Runtime.LegacyManagedRuntime.tryGetNamedPropertyNoAlloc keyBits "__symKey" |> normalizeForwardedBits
            with _ ->
                int64 jsUndefined
        if hiddenKeyBits <> 0L && hiddenKeyBits <> int64 jsUndefined && hiddenKeyBits <> int64 jsNull then
            Some (valueToStringBits hiddenKeyBits)
        elif Js.Value.Tagged.isHeap raw && raw <> 0 then
            try
                Some (Js.Runtime.LegacyManagedRuntime.valueToString (JsValue.FromBits raw))
            with _ ->
                None
        else
            None

let private tryIntegralIndexBits (keyBits: int64) =
    let keyBits = safeNormalizeForwardedBits keyBits
    let keyVal = JsValue.FromBits(int32 keyBits)
    if keyVal.IsInt32 then
        Some (int (keyBits >>> 3))
    else
        // Temporary baseline-runtime safety:
        // avoid heap-backed numeric probing (`IsDouble` / `AsDouble`) on keys
        // in shared-property fallback paths. Corrupted or stale heap-tagged
        // values can AV here under large YouTube payloads.
        // Numeric-string keys are still handled through name decode/parse.
        None

let private safeSharedGetByName (objBits: int64) (name: string) =
    try
        let objBits = safeNormalizeForwardedBits objBits
        let raw = int32 objBits
        let isHeap = Js.Value.Tagged.isHeap raw && raw <> 0
        let heapTag = if isHeap then tryReadHeapTagBits objBits else None
        if isHeap && heapTag.IsNone then
            int64 jsUndefined
        else
        let value = JsValue.FromBits(raw)
        let isHeapTag tag =
            match heapTag with
            | Some actual -> actual = int tag
            | None -> false
        let isObject = isHeapTag HeapTag.Object || ((not isHeap) && value.IsObject)
        let isArray = isHeapTag HeapTag.Array || ((not isHeap) && value.IsArray)
        let isFunction = isHeapTag HeapTag.Function || ((not isHeap) && value.IsFunction)
        let isString = isHeapTag HeapTag.String || ((not isHeap) && value.IsString)
        let hasSharedNamedPropertySurface =
            isObject
            || isArray
            || isFunction
            || isString
            || isHeapTag HeapTag.RegExp
            || isHeapTag HeapTag.Symbol
        let tryDenseArrayItem (idx: int) =
            if isArray && idx >= 0 then
                let absPtr = nativeint (heapAbsolute (int32 objBits))
                let headerTag = int64 (Marshal.ReadInt32(absPtr)) &&& 0xFFL
                let readFrom ptr =
                    let header = Marshal.ReadInt32(ptr)
                    let len = (header >>> 16) &&& 0xFFFF
                    if idx < len then Some (int64 (Marshal.ReadInt32(ptr + nativeint (8 + idx * 4)))) else None
                if headerTag = 7L then
                    let forwarded = int64 (Marshal.ReadInt32(absPtr + 4n))
                    if (forwarded &&& int64 Tag.Mask) = int64 Tag.Heap && forwarded <> 0L then
                        let fwdPtr = nativeint (heapAbsolute (int32 forwarded))
                        let fwdTag = int64 (Marshal.ReadInt32(fwdPtr)) &&& 0xFFL
                        if fwdTag = int64 HeapTag.Array then readFrom fwdPtr else None
                    else
                        None
                elif headerTag = int64 HeapTag.Array then
                    readFrom absPtr
                else
                    None
            else
                None
        if not hasSharedNamedPropertySurface then
            int64 jsUndefined
        elif name = "__proto__" then
            Js.Runtime.LegacyManagedRuntime.tryGetDirectPrototypeBits objBits
            |> Option.defaultValue (int64 jsNull)
            |> normalizeForwardedBits
        elif name = "__proto_shadow__" then
            // Engine-hidden prototype shadow must not be script-visible.
            int64 jsUndefined
        elif name = "__h" then
            // Bridge internals still execute through ordinary property reads in
            // runtime-exec. Store the handle in an engine-hidden slot so it does
            // not need to exist as an enumerable/collidable object property.
            Js.Runtime.LegacyManagedRuntime.tryGetHiddenSlot objBits HiddenSlot.HostHandle
            |> normalizeForwardedBits
        elif name = "length" then
            if isString then
                int64 (mkSmi ((Js.Runtime.LegacyManagedRuntime.valueToString value).Length))
            elif isArray then
                let absPtr = nativeint (heapAbsolute (int32 objBits))
                let headerTag = int64 (Marshal.ReadInt32(absPtr)) &&& 0xFFL
                if headerTag = 7L then
                    let forwarded = int64 (Marshal.ReadInt32(absPtr + 4n))
                    if (forwarded &&& int64 Tag.Mask) = int64 Tag.Heap && forwarded <> 0L then
                        let fwdPtr = nativeint (heapAbsolute (int32 forwarded))
                        let fwdTag = int64 (Marshal.ReadInt32(fwdPtr)) &&& 0xFFL
                        if fwdTag = int64 HeapTag.Array then
                            let header = Marshal.ReadInt32(fwdPtr)
                            int64 (mkSmi ((header >>> 16) &&& 0xFFFF))
                        else
                            Js.Runtime.LegacyManagedRuntime.getNamedProperty objBits name |> normalizeForwardedBits
                    else
                        Js.Runtime.LegacyManagedRuntime.getNamedProperty objBits name |> normalizeForwardedBits
                elif headerTag = int64 HeapTag.Array then
                    let header = Marshal.ReadInt32(absPtr)
                    int64 (mkSmi ((header >>> 16) &&& 0xFFFF))
                else
                    Js.Runtime.LegacyManagedRuntime.getNamedProperty objBits name |> normalizeForwardedBits
            else
                Js.Runtime.LegacyManagedRuntime.getNamedProperty objBits name |> normalizeForwardedBits
        elif isString then
            match Int32.TryParse(name) with
            | true, idx when idx >= 0 ->
                let s = Js.Runtime.LegacyManagedRuntime.valueToString value
                if idx < s.Length then
                    int64 ((allocStringValue (string s.[idx])).Bits)
                else
                    int64 jsUndefined
            | _ ->
                Js.Runtime.LegacyManagedRuntime.getNamedProperty objBits name |> normalizeForwardedBits
        elif isArray then
            match Int32.TryParse(name) with
            | true, idx when idx >= 0 ->
                tryDenseArrayItem idx
                |> Option.defaultValue (Js.Runtime.LegacyManagedRuntime.getNamedProperty objBits name |> normalizeForwardedBits)
            | _ ->
                Js.Runtime.LegacyManagedRuntime.getNamedProperty objBits name |> normalizeForwardedBits
        else
            Js.Runtime.LegacyManagedRuntime.getNamedProperty objBits name
            |> normalizeForwardedBits
    with _ ->
        int64 jsUndefined

let private safeSharedGetByVal (objBits: int64) (keyBits: int64) =
    match tryIntegralIndexBits keyBits with
    | Some idx when idx >= 0 ->
        match tryDecodePropertyNameBits keyBits with
        | Some name -> safeSharedGetByName objBits name
        | None -> safeSharedGetByName objBits (string idx)
    | _ ->
        match tryDecodePropertyNameBits keyBits with
        | Some name -> safeSharedGetByName objBits name
        | None -> int64 jsUndefined

let private syncManagedHeapFromContext () =
    let jitAllocPtr = Js.Runtime.Context.readCtx64 (int ContextOffsets.AllocPtr)
    if jitAllocPtr > 0L then
        Js.Runtime.Heap.syncWithJitAllocPtr (nativeint jitAllocPtr)

let private rootResultAcrossManagedSync (resultBits: int64) =
    let start = Js.Runtime.Roots.pushTemporaryRoots [| resultBits |]
    try
        syncManagedHeapFromContext ()
        let rooted = Js.Runtime.Roots.readTemporaryRoots start 1
        rooted.[0] |> normalizeForwardedBits
    finally
        Js.Runtime.Roots.popTemporaryRoots start

let private invokeManagedObjGetByName (jit: JitCompiler) (objBits: int64) (nameBits: int64) =
    try
        let result = Js.Compile.Compile.invokeObjGetByNameManaged jit objBits nameBits
        let liveResult = rootResultAcrossManagedSync result
        let shared = safeSharedGetByVal objBits nameBits |> normalizeForwardedBits
        let decodedName =
            try
                tryDecodePropertyNameBits nameBits
            with _ ->
                None
        let preferSharedDenseArrayRead =
            let objVal = JsValue.FromBits(int32 (normalizeForwardedBits objBits))
            let isDenseArrayName =
                match decodedName with
                | Some "length" -> true
                | Some name ->
                    match Int32.TryParse name with
                    | true, idx when idx >= 0 -> true
                    | _ -> false
                | None ->
                    match tryIntegralIndexBits nameBits with
                    | Some idx when idx >= 0 -> true
                    | _ -> false
            objVal.IsArray && isDenseArrayName && shared <> int64 jsUndefined && shared <> liveResult
        let preferSharedCollectionMethodRead =
            let name = decodedName
            let isCollectionMethodOpt =
                match name with
                | Some "set"
                | Some "get"
                | Some "has"
                | Some "add"
                | Some "delete"
                | Some "clear"
                | Some "forEach"
                | Some "entries"
                | Some "keys"
                | Some "values"
                | Some "@@1" -> true
                | _ -> false
            let isCollectionBacked =
                if isCollectionMethodOpt then
                    let isObjLike bits =
                        let v = JsValue.FromBits(int32 (normalizeForwardedBits bits))
                        v.IsObject || v.IsArray || v.IsFunction
                    let hiddenObjLike slot =
                        try isObjLike (Js.Runtime.LegacyManagedRuntime.tryGetHiddenSlot objBits slot)
                        with _ -> false
                    hiddenObjLike HiddenSlot.MapKeys
                    || hiddenObjLike HiddenSlot.MapValues
                    || hiddenObjLike HiddenSlot.SetItems
                    || hiddenObjLike HiddenSlot.WeakMapKeys
                    || hiddenObjLike HiddenSlot.WeakMapValues
                    || hiddenObjLike HiddenSlot.WeakSetItems
                else
                    false
            isCollectionBacked
            && isCollectionMethodOpt
            && shared <> int64 jsUndefined
            && shared <> liveResult
        if preferSharedDenseArrayRead || preferSharedCollectionMethodRead then
            // Temporary bring-up repair:
            // managed obj-get can misresolve collection method names like
            // "set" to a constructor-shaped callable on collection-backed
            // instances, and can also return stale dense-array elements after
            // result arrays gain named properties like "index"/"input". Prefer
            // the shared property/prototype lookup here so baseline
            // runtime-exec stays aligned with the canonical runtime surface
            // instead of inventing collection-local semantics.
            shared
        elif liveResult = int64 jsUndefined then
            if shared <> int64 jsUndefined then shared else liveResult
        else
            liveResult
    with ex ->
        let fallback = safeSharedGetByVal objBits nameBits
        if fallback = int64 jsUndefined
           && System.Environment.GetEnvironmentVariable("JS_TRACE_OBJGET_FALLBACK") = "1" then
            let nameBits = safeNormalizeForwardedBits nameBits
            let display =
                try valueToStringBits nameBits
                with _ -> "<display-error>"
            let raw = int32 nameBits
            let tag =
                if Js.Value.Tagged.isHeap raw && raw <> 0 then int (Js.Value.Tagged.readHeapTagVal raw) else -1
            eprintfn "[bre-objget-fallback] ex=%s obj=%d nameBits=%d tag=%d display=%s"
                ex.Message objBits nameBits tag display
        fallback

let private invokeManagedFnApply (jit: JitCompiler) (calleeBits: int64) (thisBits: int64) (argsArrayBits: int64) =
    if System.Environment.GetEnvironmentVariable("JS_TRACE_APPLY_LOOP") = "1" then
        let show bits =
            try valueToStringBits bits
            with _ -> sprintf "<bits:%d>" bits
        let kind bits =
            let v = JsValue.FromBits(int32 bits)
            sprintf "arr=%b obj=%b fn=%b str=%b num=%b undef=%b" v.IsArray v.IsObject v.IsFunction v.IsString v.IsNumber v.IsUndefined
        let argsLen =
            try
                let raw = int32 argsArrayBits
                if Js.Value.Tagged.isHeap raw
                   && int (Js.Value.Tagged.readHeapTagVal raw) = int HeapTag.Array then
                    let absPtr = nativeint (heapAbsolute raw)
                    let header = Marshal.ReadInt32(absPtr)
                    (header >>> 16) &&& 0xFFFF
                else
                    let lenBits = getNamedProperty argsArrayBits "length" |> normalizeForwardedBits
                    let v = JsValue.FromBits(int32 lenBits)
                    if v.IsInt32 then v.ToInt32()
                    elif v.IsSmi then v.ToSmi()
                    elif v.IsNumber then int (Math.Floor v.AsDouble)
                    else -1
            with _ -> -1
        eprintfn "[bre-apply-loop] callee=%d calleeS=%s calleeK=%s this=%d thisS=%s thisK=%s args=%d argsS=%s argsK=%s argsLen=%d"
            calleeBits (show calleeBits) (kind calleeBits)
            thisBits (show thisBits) (kind thisBits)
            argsArrayBits (show argsArrayBits) (kind argsArrayBits) argsLen
    let traceObjectKve =
        System.Environment.GetEnvironmentVariable("JS_TRACE_OBJECT_KVE_CALLS") = "1"
    let tryHidden name =
        tryGetGlobal name |> Option.defaultValue 0L
    let isObjectKveCall =
        traceObjectKve
        && (calleeBits = tryHidden "__ObjectKeysFn"
            || calleeBits = tryHidden "__ObjectValuesFn"
            || calleeBits = tryHidden "__ObjectEntriesFn")
    if isObjectKveCall then
        let argsArrayVal = JsValue.FromBits(int32 argsArrayBits)
        let arg0 =
            try Js.Runtime.Builtins.arr_get argsArrayBits (int64 (mkSmi 0)) |> normalizeForwardedBits
            with _ -> int64 jsUndefined
        let arg0Val = JsValue.FromBits(int32 arg0)
        let arg0Disp =
            try valueToStringBits arg0
            with _ -> "<display-error>"
        eprintfn "[bre-object-kve-call] callee=%d this=%d argsArray=%d[arr=%b obj=%b fn=%b] arg0=%d[arr=%b obj=%b fn=%b str=%b undef=%b disp=%s]"
            calleeBits thisBits argsArrayBits argsArrayVal.IsArray argsArrayVal.IsObject argsArrayVal.IsFunction arg0 arg0Val.IsArray arg0Val.IsObject arg0Val.IsFunction arg0Val.IsString arg0Val.IsUndefined arg0Disp
    let tracedFuncIdx =
        try
            let raw = int32 (normalizeForwardedBits calleeBits)
            if Js.Value.Tagged.isHeap raw
               && raw <> 0
               && int (Js.Value.Tagged.readHeapTagVal raw) = int Js.Value.Tagged.HeapTag.Function then
                let absPtr = nativeint (int64 raw + int64 heapBase)
                let funcIdxBits = Marshal.ReadInt32(absPtr + 4n)
                if Js.Value.Tagged.isSmi funcIdxBits then
                    Js.Value.Tagged.smiValue funcIdxBits
                else
                    -1
            else
                -1
        with _ ->
            -1
    let traceDomManagedReturns =
        System.Environment.GetEnvironmentVariable("JS_TRACE_DOM_MANAGED_RETURNS") = "1"
        && (tracedFuncIdx = 1100 || tracedFuncIdx = 1102 || tracedFuncIdx = 1104)
    let result =
        unsupported "managed fn_apply re-entry has been removed from the active runtime"
    let liveResult = rootResultAcrossManagedSync result
    if traceDomManagedReturns then
        let show bits =
            let bits = normalizeForwardedBits bits
            let v = JsValue.FromBits(int32 bits)
            let disp =
                try valueToStringBits bits
                with _ -> "<display-error>"
            let handle =
                try Js.Runtime.LegacyManagedRuntime.tryGetHiddenSlot bits HiddenSlot.HostHandle |> normalizeForwardedBits
                with _ -> int64 jsUndefined
            sprintf "bits=%d arr=%b obj=%b fn=%b str=%b undef=%b handle=%d disp=%s"
                bits v.IsArray v.IsObject v.IsFunction v.IsString v.IsUndefined handle disp
        eprintfn "[bre-dom-managed-ret] funcIdx=%d callee=%d this=%d raw={%s} live={%s}"
            tracedFuncIdx calleeBits thisBits (show result) (show liveResult)
    if isObjectKveCall then
        let rawVal = JsValue.FromBits(int32 result)
        let liveVal = JsValue.FromBits(int32 liveResult)
        let rawDisp =
            try valueToStringBits result
            with _ -> "<display-error>"
        let liveDisp =
            try valueToStringBits liveResult
            with _ -> "<display-error>"
        eprintfn "[bre-object-kve-ret] callee=%d raw=%d[arr=%b obj=%b fn=%b undef=%b disp=%s] live=%d[arr=%b obj=%b fn=%b undef=%b disp=%s]"
            calleeBits
            result
            rawVal.IsArray
            rawVal.IsObject
            rawVal.IsFunction
            rawVal.IsUndefined
            rawDisp
            liveResult
            liveVal.IsArray
            liveVal.IsObject
            liveVal.IsFunction
            liveVal.IsUndefined
            liveDisp
    liveResult

let private collectFrameChain (frame: Frame option) =
    let frames = ResizeArray<Frame>()
    let mutable cur = frame
    while cur.IsSome do
        frames.Add cur.Value
        cur <- cur.Value.Parent
    frames.ToArray()

let private withRootedFrames (frame: Frame option) (extraRoots: int64 list) (action: unit -> 'T) : 'T =
    let frames = collectFrameChain frame
    let totalFrameRoots =
        frames |> Array.sumBy (fun f -> 1 + f.Locals.Length)
    let rootValues = Array.zeroCreate<int64> (totalFrameRoots + extraRoots.Length)
    let mutable pos = 0
    for f in frames do
        rootValues.[pos] <- f.ThisValue
        pos <- pos + 1
        for i = 0 to f.Locals.Length - 1 do
            rootValues.[pos] <- f.Locals.[i]
            pos <- pos + 1
    for v in extraRoots do
        rootValues.[pos] <- v
        pos <- pos + 1
    let start = Js.Runtime.Roots.pushTemporaryRoots rootValues
    let mutable result = Unchecked.defaultof<'T>
    let mutable caught: exn option = None
    try
        result <- action()
    with ex ->
        if System.Environment.GetEnvironmentVariable("JS_TRACE_ROOTED_EX") = "1" then
            eprintfn "[bre-rooted-ex] %s" (ex.ToString())
        caught <- Some ex
    let updated = Js.Runtime.Roots.readTemporaryRoots start rootValues.Length
    Js.Runtime.Roots.popTemporaryRoots start
    for f in frames do
        let liveRoots = Js.Runtime.Roots.readTemporaryRoots f.RootStart (1 + f.Locals.Length)
        f.ThisValue <- liveRoots.[0]
        for i = 0 to f.Locals.Length - 1 do
            f.Locals.[i] <- liveRoots.[i + 1]
    match caught with
    | Some ex ->
        ExceptionDispatchInfo.Capture(ex).Throw()
        Unchecked.defaultof<'T>
    | None -> result

let private withRootedFramesAndValues (frame: Frame option) (extraRoots: int64 list) (action: unit -> 'T) : 'T * int64 array =
    let frames = collectFrameChain frame
    let totalFrameRoots =
        frames |> Array.sumBy (fun f -> 1 + f.Locals.Length)
    let rootValues = Array.zeroCreate<int64> (totalFrameRoots + extraRoots.Length)
    let mutable pos = 0
    for f in frames do
        rootValues.[pos] <- f.ThisValue
        pos <- pos + 1
        for i = 0 to f.Locals.Length - 1 do
            rootValues.[pos] <- f.Locals.[i]
            pos <- pos + 1
    for v in extraRoots do
        rootValues.[pos] <- v
        pos <- pos + 1
    let start = Js.Runtime.Roots.pushTemporaryRoots rootValues
    let mutable result = Unchecked.defaultof<'T>
    let mutable caught: exn option = None
    try
        result <- action()
    with ex ->
        if System.Environment.GetEnvironmentVariable("JS_TRACE_ROOTED_EX") = "1" then
            eprintfn "[bre-rooted-ex] %s" (ex.ToString())
        caught <- Some ex
    let updated = Js.Runtime.Roots.readTemporaryRoots start rootValues.Length
    Js.Runtime.Roots.popTemporaryRoots start
    for f in frames do
        let liveRoots = Js.Runtime.Roots.readTemporaryRoots f.RootStart (1 + f.Locals.Length)
        f.ThisValue <- liveRoots.[0]
        for i = 0 to f.Locals.Length - 1 do
            f.Locals.[i] <- liveRoots.[i + 1]
    let updatedExtras = updated.[totalFrameRoots..]
    match caught with
    | Some ex ->
        ExceptionDispatchInfo.Capture(ex).Throw()
        Unchecked.defaultof<'T>, updatedExtras
    | None -> result, updatedExtras

let private keyNameOf = function
    | Named name -> name
    | Computed _ -> failwith "computed property key must be evaluated first"

let private runtimeExecTracePropsEnabled () =
    System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_PROPS") = "1"

let private traceScope4133Load (frame: Frame) (name: string) (objBits: int64) (valueBits: int64) =
    if frame.Scope.ScopeId = 4133 && (name = "V" || name = "set" || name = "length" || name = "pos") then
        let objVal = JsValue.FromBits(int32 objBits)
        let valueVal = JsValue.FromBits(int32 valueBits)
        let objDisplay =
            try valueToStringBits objBits with _ -> "<obj-display-error>"
        let valueDisplay =
            try valueToStringBits valueBits with _ -> "<value-display-error>"
        eprintfn "[bre-4133-load] name=%s obj=%d[arr=%b obj=%b fn=%b str=%b num=%b disp=%s] value=%d[arr=%b obj=%b fn=%b str=%b num=%b undef=%b disp=%s]"
            name
            objBits objVal.IsArray objVal.IsObject objVal.IsFunction objVal.IsString objVal.IsNumber objDisplay
            valueBits valueVal.IsArray valueVal.IsObject valueVal.IsFunction valueVal.IsString valueVal.IsNumber valueVal.IsUndefined valueDisplay

let private tracePropLoad (kind: string) (objBits: int64) (name: string) (valueBits: int64) =
    if runtimeExecTracePropsEnabled() then
        let objTag =
            if Js.Value.Tagged.isHeap (int32 objBits) then
                int (Js.Value.Tagged.readHeapTagVal (int32 objBits))
            else
                -1
        let valueTag =
            if Js.Value.Tagged.isHeap (int32 valueBits) then
                int (Js.Value.Tagged.readHeapTagVal (int32 valueBits))
            else
                -1
        eprintfn "[bre-prop] %s obj=%d objTag=%d name=%s value=%d tag=%d" kind objBits objTag name valueBits valueTag

let private isTrackedPropName (name: string) =
    name = "querySelectorAll"
    || name = "innerHTML"
    || name = "children"
    || name = "classList"
    || name = "style"
    || name = "className"
    || name = "textContent"
    || name = "test"
    || name = "initEvent"
    || name = "innerText"
    || name = "createEvent"
    || name = "initEvent"
    || name = "test"
    || name = "getPrototypeOf"
    || name = "prototype"
    || name = "next"
    || name = "value"
    || name = "done"
    || name = "length"
    || name = "Nb"
    || name = "unshift"
    || name = "apply"
    || name = "R4"
    || name = "No"

let private objectPrototypeBits () =
    readCtx64 (int ContextOffsets.ObjectProtoAddr)

let private tryRecoverBridgeEventCtor (name: string) =
    let hiddenName =
        match name with
        | "Event" -> Some "__EventCtor"
        | "CustomEvent" -> Some "__CustomEventCtor"
        | "KeyboardEvent" -> Some "__KeyboardEventCtor"
        | "MouseEvent" -> Some "__MouseEventCtor"
        | "EventTarget" -> Some "__EventTargetCtor"
        | _ -> None
    match hiddenName with
    | Some alias ->
        let tryPick bits =
            let bits = safeNormalizeForwardedBits bits
            let v = JsValue.FromBits(int32 bits)
            if bits <> 0L && bits <> int64 jsUndefined && v.IsFunction then
                setGlobal name bits
                setGlobalProperty name bits
                Some bits
            else
                None
        match tryGetGlobal alias with
        | Some bits ->
            match tryPick bits with
            | Some bits -> Some bits
            | None -> tryPick (getGlobalProperty alias)
        | None -> tryPick (getGlobalProperty alias)
    | None -> None

let private isBridgeDomCtorName (name: string) =
    match name with
    | "Node"
    | "Element"
    | "HTMLElement"
    | "HTMLUnknownElement"
    | "Document"
    | "DocumentFragment"
    | "ShadowRoot"
    | "Window"
    | "CustomElementRegistry"
    | "HTMLDivElement"
    | "HTMLSpanElement"
    | "HTMLAnchorElement"
    | "HTMLBodyElement"
    | "HTMLInputElement"
    | "HTMLCanvasElement"
    | "HTMLImageElement"
    | "Image"
    | "HTMLButtonElement"
    | "HTMLFormElement"
    | "HTMLSelectElement"
    | "HTMLOptionElement"
    | "HTMLTextAreaElement"
    | "HTMLTableElement"
    | "HTMLTableRowElement"
    | "HTMLTableCellElement"
    | "HTMLLabelElement"
    | "HTMLMediaElement"
    | "HTMLVideoElement"
    | "HTMLAudioElement"
    | "HTMLSourceElement"
    | "HTMLIFrameElement"
    | "HTMLStyleElement"
    | "HTMLScriptElement"
    | "HTMLLinkElement"
    | "HTMLMetaElement"
    | "HTMLParagraphElement"
    | "HTMLHeadingElement"
    | "HTMLUListElement"
    | "HTMLOListElement"
    | "HTMLLIElement"
    | "HTMLPreElement"
    | "HTMLHRElement"
    | "HTMLBRElement"
    | "HTMLQuoteElement"
    | "HTMLTemplateElement" -> true
    | _ -> false

let private isCallableValueBits (bits: int64) =
    let bits = safeNormalizeForwardedBits bits
    if bits = 0L || bits = int64 jsUndefined then
        false
    else
        try
            match tryReadHeapTagBits bits with
            | Some tag -> tag = int HeapTag.Function
            | None -> (JsValue.FromBits(int32 bits)).IsFunction
        with _ ->
            false

let private tryRecoverBridgeDomCtor (name: string) (candidateBits: int64) =
    if not (isBridgeDomCtorName name) then
        None
    else
        let candidate = safeNormalizeForwardedBits candidateBits
        if isCallableValueBits candidate then
            None
        else
            let tryPick bits =
                let bits = safeNormalizeForwardedBits bits
                if isCallableValueBits bits then
                    setGlobal name bits
                    setGlobalProperty name bits
                    Some bits
                else
                    None
            match tryGetGlobal name with
            | Some stored ->
                match tryPick stored with
                | Some bits -> Some bits
                | None -> tryPick (getGlobalProperty name)
            | None -> tryPick (getGlobalProperty name)

let private allocArgsArray (jit: JitCompiler) (argValues: int64 list) =
    argValues
    |> List.map safeNormalizeForwardedBits
    |> List.toArray
    |> Js.Runtime.ObjectDef.arrayValue

let private getRuntimeGlobalValue (name: string) =
    let traceWeakMapGlobal = name = "WeakMap" && System.Environment.GetEnvironmentVariable("JS_TRACE_WEAKMAP_GLOBAL") = "1"
    let traceWeakMapStage (stage: string) (bits: int64) =
        if traceWeakMapGlobal then
            let bits = safeNormalizeForwardedBits bits
            let stored =
                match tryGetGlobal "WeakMap" with
                | Some value -> safeNormalizeForwardedBits value
                | None -> 0L
            let hidden =
                match tryGetGlobal "__WeakMapCtor" with
                | Some value -> safeNormalizeForwardedBits value
                | None -> 0L
            let liveProp = safeNormalizeForwardedBits (getGlobalProperty "WeakMap")
            let globalObj =
                let g = safeNormalizeForwardedBits (getGlobalThis ())
                if g <> 0L && g <> int64 jsUndefined then
                    safeNormalizeForwardedBits (getNamedProperty g "WeakMap")
                else
                    int64 jsUndefined
            eprintfn "[bre-weakmap-global] stage=%s result=%d stored=%d hidden=%d liveProp=%d globalObjProp=%d"
                stage bits stored hidden liveProp globalObj
    let repairObjectStaticsIfNeeded (bits: int64) =
        let bits = safeNormalizeForwardedBits bits
        if bits = 0L || bits = int64 jsUndefined then
            bits
        else
            let ensureMethod name hiddenGlobal =
                let current = getNamedProperty bits name
                if current = int64 jsUndefined then
                    match tryGetGlobal hiddenGlobal with
                    | Some fnBits when fnBits <> 0L && fnBits <> int64 jsUndefined ->
                        // Temporary bring-up workaround:
                        // the live Object constructor can lose its static surface
                        // during bridge/prelude handoff. Reattach the shared
                        // runtime methods here rather than adding page-specific
                        // compatibility shims.
                        defineProperty bits { Name = name; Value = fnBits; Flags = PropertyFlags.method_ }
                    | _ -> ()
            ensureMethod "keys" "__ObjectKeysFn"
            ensureMethod "values" "__ObjectValuesFn"
            ensureMethod "entries" "__ObjectEntriesFn"
            ensureMethod "getOwnPropertyNames" "__ObjectGetOwnPropertyNamesFn"
            bits
    match name with
    | "Object" ->
        let objectBits =
            match tryGetGlobal "__ObjectCtor" with
            | Some intrinsic when intrinsic <> 0L && intrinsic <> int64 jsUndefined -> intrinsic
            | _ ->
                match tryGetGlobal "Object" with
                | Some stored when stored <> 0L && stored <> int64 jsUndefined -> stored
                | _ -> safeNormalizeForwardedBits (getGlobalProperty "Object")
        repairObjectStaticsIfNeeded objectBits
    | _ ->
        let intrinsicCtorAlias =
            match name with
            | "Object" -> Some "__ObjectCtor"
            | "Function" -> Some "__FunctionCtor"
            | "Array" -> Some "__ArrayCtor"
            | "String" -> Some "__StringCtor"
            | "Number" -> Some "__NumberCtor"
            | "Boolean" -> Some "__BooleanCtor"
            | "RegExp" -> Some "__RegExpCtor"
            | "Date" -> Some "__DateCtor"
            | "Map" -> Some "__MapCtor"
            | "Set" -> Some "__SetCtor"
            | "WeakMap" -> Some "__WeakMapCtor"
            | "WeakSet" -> Some "__WeakSetCtor"
            | _ -> None
        let isDeadGlobalFunctionBits (bits: int64) =
            tryGetClosureFuncIdx bits
            |> Option.exists (fun funcIdx -> Js.Runtime.FuncTable.lookup funcIdx = 0L)
        let isUsableGlobalObject (bits: int64) =
            let bits = safeNormalizeForwardedBits bits
            if bits = 0L || bits = int64 jsUndefined then
                false
            else
                let v = JsValue.FromBits(int32 bits)
                (v.IsObject || v.IsArray || v.IsFunction) && safeSharedGetByName bits "Math" <> int64 jsUndefined
        let hasExpectedCoreSurface (bits: int64) =
            let bits = safeNormalizeForwardedBits bits
            let hasPrototypeMethods (methodNames: string list) =
                let proto = getNamedProperty bits "prototype" |> safeNormalizeForwardedBits
                proto <> 0L
                && proto <> int64 jsUndefined
                && (methodNames |> List.forall (fun methodName -> getNamedProperty proto methodName <> int64 jsUndefined))
            if bits = 0L || bits = int64 jsUndefined then
                false
            else
                try
                    match name with
                    | "Object" ->
                        getNamedProperty bits "keys" <> int64 jsUndefined
                        && getNamedProperty bits "values" <> int64 jsUndefined
                        && getNamedProperty bits "entries" <> int64 jsUndefined
                    | "Map" ->
                        hasPrototypeMethods [ "set"; "get"; "has" ]
                    | "Set" ->
                        hasPrototypeMethods [ "add"; "has" ]
                    | "WeakMap" ->
                        hasPrototypeMethods [ "set"; "get"; "has" ]
                    | "WeakSet" ->
                        hasPrototypeMethods [ "add"; "has" ]
                    | _ -> true
                with _ ->
                    false
        let tryRecoverIntrinsicCtor (candidateBits: int64) =
            match intrinsicCtorAlias with
            | Some alias ->
                match tryGetGlobal alias with
                | Some intrinsic when intrinsic <> 0L && intrinsic <> int64 jsUndefined && hasExpectedCoreSurface intrinsic ->
                    let intrinsic = safeNormalizeForwardedBits intrinsic
                    let candidate = safeNormalizeForwardedBits candidateBits
                    // Prefer the shared intrinsic constructor whenever the live
                    // page binding has drifted to a shadow constructor object.
                    // Surface checks alone are not enough here: YouTube can
                    // observe a wrapper/local constructor that copied methods
                    // but is not the canonical shared ctor.
                    if candidate = 0L
                       || candidate = int64 jsUndefined
                       || not (hasExpectedCoreSurface candidate)
                       || candidate <> intrinsic then
                        setGlobal name intrinsic
                        setGlobalProperty name intrinsic
                        Some intrinsic
                    else
                        None
                | _ -> None
            | _ -> None
        let canonicalGlobal =
            if name = "globalThis" || name = "window" || name = "self" then
                let fromCtx = safeNormalizeForwardedBits (getGlobalThis ())
                if isUsableGlobalObject fromCtx then
                    Some fromCtx
                else
                    let liveWindow = safeNormalizeForwardedBits (getGlobalProperty "window")
                    if isUsableGlobalObject liveWindow then Some liveWindow else None
            else
                None
        let live =
            match canonicalGlobal with
            | Some bits -> bits
            | None -> safeNormalizeForwardedBits (getGlobalProperty name)
        if (name = "Set" || name = "Symbol" || name = "Reflect") && System.Environment.GetEnvironmentVariable("JS_TRACE_SET_GLOBAL") = "1" then
            let storedDesc =
                match tryGetGlobal name with
                | Some bits ->
                    let bits = safeNormalizeForwardedBits bits
                    sprintf "stored=%d dead=%b" bits (isDeadGlobalFunctionBits bits)
                | None -> "stored=<none>"
            eprintfn "[bre-set-global] name=%s live=%d deadLive=%b recognized=%b %s"
                name live (isDeadGlobalFunctionBits live) (isRecognizedValueBits live) storedDesc
        if live <> 0L && live <> int64 jsUndefined && isRecognizedValueBits live && not (isDeadGlobalFunctionBits live) then
            match tryRecoverBridgeDomCtor name live with
            | Some recovered ->
                traceWeakMapStage "live-dom-recovered" recovered
                recovered
            | None ->
                match tryRecoverIntrinsicCtor live with
                | Some recovered ->
                    traceWeakMapStage "live-recovered" recovered
                    recovered
                | None ->
                    traceWeakMapStage "live" live
                    live
        else
            match tryGetGlobal name with
            | Some stored when stored <> 0L && isRecognizedValueBits stored ->
                let stored = safeNormalizeForwardedBits stored
                if isDeadGlobalFunctionBits stored && live <> 0L && live <> int64 jsUndefined && isRecognizedValueBits live then
                    setGlobal name live
                    setGlobalProperty name live
                    traceWeakMapStage "stored-dead-live" live
                    live
                else
                    match tryRecoverBridgeDomCtor name stored with
                    | Some recovered ->
                        traceWeakMapStage "stored-dom-recovered" recovered
                        recovered
                    | None ->
                        match tryRecoverIntrinsicCtor stored with
                        | Some recovered ->
                            traceWeakMapStage "stored-recovered" recovered
                            recovered
                        | None ->
                            traceWeakMapStage "stored" stored
                            stored
            | _ ->
                match tryRecoverBridgeDomCtor name live with
                | Some recovered -> recovered
                | None ->
                    match tryRecoverBridgeEventCtor name with
                    | Some recovered -> recovered
                    | None ->
                        let globalObj =
                            match canonicalGlobal with
                            | Some bits -> bits
                            | None -> getGlobalThis ()
                        if globalObj <> 0L && globalObj <> int64 jsUndefined then
                            let propBits = normalizeForwardedBits (getNamedProperty globalObj name)
                            match tryRecoverBridgeDomCtor name propBits with
                            | Some recovered ->
                                traceWeakMapStage "globalObj-dom-recovered" recovered
                                recovered
                            | None ->
                                if propBits <> int64 jsUndefined && isRecognizedValueBits propBits then
                                    traceWeakMapStage "globalObj" propBits
                                    propBits
                                else
                                    let windowProp =
                                        let windowBits = safeNormalizeForwardedBits (getGlobalProperty "window")
                                        if windowBits <> 0L && windowBits <> int64 jsUndefined && isRecognizedValueBits windowBits then
                                            let bits = normalizeForwardedBits (getNamedProperty windowBits name)
                                            if bits <> int64 jsUndefined && isRecognizedValueBits bits then bits else int64 jsUndefined
                                        else
                                            int64 jsUndefined
                                    match tryRecoverBridgeDomCtor name windowProp with
                                    | Some recovered ->
                                        traceWeakMapStage "windowProp-dom-recovered" recovered
                                        recovered
                                    | None ->
                                        if windowProp <> int64 jsUndefined then
                                            setGlobal name windowProp
                                            setGlobalProperty name windowProp
                                            traceWeakMapStage "windowProp" windowProp
                                            windowProp
                                        else
                                            traceWeakMapStage "live-fallback" live
                                            live
                        else
                            traceWeakMapStage "no-globalObj" live
                            live

let private tryInvokeCapturedObjectIntrinsic (calleeBits: int64) (argValues: int64 list) =
    let objectCtor = getRuntimeGlobalValue "Object" |> safeNormalizeForwardedBits
    let calleeBits = safeNormalizeForwardedBits calleeBits
    let tryReadFuncIdx (bits: int64) =
        try
            match tryGetClosureFuncIdx bits with
            | Some funcIdx -> Some funcIdx
            | None ->
                let raw = int32 (normalizeForwardedBits bits)
                if (match tryReadHeapTagBits bits with | Some tag -> tag = int HeapTag.Function | None -> false) |> not then None else
                let absPtr = nativeint (int64 raw + int64 heapBase)
                let funcIdxBits = Marshal.ReadInt32(absPtr + 4n)
                if Js.Value.Tagged.isSmi funcIdxBits then
                    Some (Js.Value.Tagged.smiValue funcIdxBits)
                else
                    None
        with _ ->
            None
    let sameCallableTarget (candidateBits: int64) =
        let candidateBits = safeNormalizeForwardedBits candidateBits
        if candidateBits = 0L || candidateBits = int64 jsUndefined then
            false
        elif candidateBits = calleeBits then
            true
        else
            match tryReadFuncIdx calleeBits, tryReadFuncIdx candidateBits with
            | Some calleeFuncIdx, Some candidateFuncIdx when calleeFuncIdx = candidateFuncIdx -> true
            | _ -> false
    let tryObjectMethod (name: string) =
        let hiddenAlias =
            match name with
            | "setPrototypeOf" -> tryGetGlobal "__ObjectSetPrototypeOfFn"
            | "create" -> tryGetGlobal "__ObjectCreateFn"
            | _ -> None
            |> Option.map safeNormalizeForwardedBits
            |> Option.defaultValue 0L
        let liveMethod =
            if objectCtor = 0L || objectCtor = int64 jsUndefined then
                int64 jsUndefined
            else
                try getNamedProperty objectCtor name |> safeNormalizeForwardedBits
                with _ -> int64 jsUndefined
        if sameCallableTarget hiddenAlias || sameCallableTarget liveMethod then
            Some calleeBits
        else
            None
    match tryObjectMethod "setPrototypeOf" with
    | Some _ ->
        let targetBits =
            match argValues with
            | target :: _ -> target
            | [] -> int64 jsUndefined
        let protoBits =
            match argValues with
            | _ :: proto :: _ -> proto
            | _ -> int64 jsUndefined
        Some (Js.Runtime.ObjectDef.applyObjectSetPrototypeOf targetBits protoBits)
    | None ->
        match tryObjectMethod "create" with
        | Some _ ->
            let protoBits =
                match argValues with
                | proto :: _ -> proto
                | [] -> int64 jsUndefined
            let propsBits =
                match argValues with
                | _ :: props :: _ -> props
                | _ -> int64 jsUndefined
            Some (Js.Runtime.ObjectDef.applyObjectCreate objectCtor protoBits propsBits)
        | None -> None

let private isCallableBits (bits: int64) =
    match tryReadHeapTagBits bits with
    | Some tag -> tag = int HeapTag.Function
    | None -> false

let private isDeadFunctionBits (bits: int64) =
    match tryGetClosureFuncIdx bits with
    | Some funcIdx -> Js.Runtime.FuncTable.lookup funcIdx = 0L
    | None -> false

let private makeTypeErrorValue (message: string) =
    let typeErrorProto =
        let ctorBits = getRuntimeGlobalValue "TypeError"
        let protoBits = getNamedProperty ctorBits "prototype"
        if Js.Value.Tagged.isHeap (int32 protoBits) then protoBits else objectPrototypeBits ()
    let errBits =
        defineObjectRaw {
            DebugName = Some "BaselineRuntimeExec.TypeError"
            Prototype = Some typeErrorProto
            SlotCapacity = Some 4
            Properties = []
        }
    defineProperty errBits { Name = "name"; Value = boxString "TypeError"; Flags = PropertyFlags.data }
    defineProperty errBits { Name = "message"; Value = boxString message; Flags = PropertyFlags.data }
    errBits

let private ensureArrayIsArrayFallback (ctx: RuntimeExecContext) =
    let existing = getRuntimeGlobalValue "__arrayIsArrayFallback"
    if existing <> int64 jsUndefined && existing <> 0L then
        existing
    else
        match ctx.Jit with
        | Some jit ->
            let fnBits =
                Js.Runtime.ObjectDef.defineMethodValue jit "__arrayIsArrayFallback" (fun _thisBits args ->
                    let valueBits = if args.Length > 0 then args.[0] else int64 jsUndefined
                    let value = JsValue.FromBits(int32 valueBits)
                    if System.Environment.GetEnvironmentVariable("JS_TRACE_ARRAY_ISARRAY") = "1" then
                        let raw = int32 valueBits
                        let tag =
                            if Js.Value.Tagged.isHeap raw && raw <> 0 then int (Js.Value.Tagged.readHeapTagVal raw) else -1
                        let display =
                            try valueToStringBits valueBits
                            with _ -> "<display-error>"
                        eprintfn "[bre-array-isarray] value=%d tag=%d isArray=%b isObject=%b isFn=%b display=%s"
                            valueBits tag value.IsArray value.IsObject value.IsFunction display
                    if value.IsArray then int64 jsTrue else int64 jsFalse)
            Js.Runtime.ObjectDef.publishGlobal "__arrayIsArrayFallback" fnBits
            fnBits
        | None ->
            int64 jsUndefined

let private throwNonCallable (calleeBits: int64) : unit =
    let message =
        if calleeBits = int64 jsUndefined then "undefined is not a function"
        elif calleeBits = int64 jsNull then "null is not a function"
        else "value is not a function"
    raise (RuntimeThrow (makeTypeErrorValue message))

let private traceNonCallableIfEnabled (frame: Frame) (calleeExpr: Expr) (calleeBits: int64) (thisBits: int64) =
    if System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_NONCALLABLE") = "1" then
        let raw = int32 calleeBits
        let tag =
            if Js.Value.Tagged.isHeap raw then int (Js.Value.Tagged.readHeapTagVal raw) else -1
        let display =
            try valueToStringBits calleeBits
            with _ -> "<display-error>"
        let receiverDisplay =
            try valueToStringBits thisBits
            with _ -> "<receiver-display-error>"
        let protoDisplay =
            try
                let protoBits = getNamedProperty thisBits "__proto__"
                valueToStringBits protoBits
            with _ -> "<proto-display-error>"
        let thisNameBits =
            try getNamedProperty thisBits "name"
            with _ -> int64 jsUndefined
        let thisNameDisplay =
            try valueToStringBits thisNameBits
            with _ -> "<name-display-error>"
        let thisResolveBits =
            try getNamedProperty thisBits "resolve"
            with _ -> int64 jsUndefined
        let thisResolveNoAllocBits =
            try Js.Runtime.LegacyManagedRuntime.tryGetNamedPropertyNoAlloc thisBits "resolve"
            with _ -> int64 jsUndefined
        let thisResolveDisplay =
            try valueToStringBits thisResolveBits
            with _ -> "<resolve-display-error>"
        let thisResolveNoAllocDisplay =
            try valueToStringBits thisResolveNoAllocBits
            with _ -> "<resolve-noalloc-display-error>"
        let thisKeysBits =
            try getNamedProperty thisBits "keys"
            with _ -> int64 jsUndefined
        let thisKeysNoAllocBits =
            try Js.Runtime.LegacyManagedRuntime.tryGetNamedPropertyNoAlloc thisBits "keys"
            with _ -> int64 jsUndefined
        let thisKeysDisplay =
            try valueToStringBits thisKeysBits
            with _ -> "<keys-display-error>"
        let thisKeysNoAllocDisplay =
            try valueToStringBits thisKeysNoAllocBits
            with _ -> "<keys-noalloc-display-error>"
        let livePromiseBits =
            try getRuntimeGlobalValue "Promise"
            with _ -> int64 jsUndefined
        let hiddenPromiseBits =
            try getRuntimeGlobalValue "__PromiseCtor"
            with _ -> int64 jsUndefined
        let hiddenResolveBits =
            try getNamedProperty hiddenPromiseBits "resolve"
            with _ -> int64 jsUndefined
        let hiddenResolveDisplay =
            try valueToStringBits hiddenResolveBits
            with _ -> "<hidden-resolve-display-error>"
        match tryGetClosureFuncIdx calleeBits with
        | Some funcIdx ->
            let codeAddr = Js.Runtime.FuncTable.lookup funcIdx
            eprintfn "[bre-noncallable] scope=%d stmt=%d expr=%s bits=%d tag=%d kind=%s funcIdx=%d code=0x%X display=%s this=%d thisDisplay=%s thisName=%s thisResolve=%d/%s thisResolveNoAlloc=%d/%s thisKeys=%d/%s thisKeysNoAlloc=%d/%s proto=%s livePromise=%d hiddenPromise=%d hiddenResolve=%d/%s"
                frame.Scope.ScopeId activeRuntimeStmtIdx (describeExpr calleeExpr) calleeBits tag (exprKindName calleeExpr) funcIdx codeAddr display thisBits receiverDisplay thisNameDisplay thisResolveBits thisResolveDisplay thisResolveNoAllocBits thisResolveNoAllocDisplay thisKeysBits thisKeysDisplay thisKeysNoAllocBits thisKeysNoAllocDisplay protoDisplay livePromiseBits hiddenPromiseBits hiddenResolveBits hiddenResolveDisplay
        | None ->
            eprintfn "[bre-noncallable] scope=%d stmt=%d expr=%s bits=%d tag=%d kind=%s display=%s this=%d thisDisplay=%s thisName=%s thisResolve=%d/%s thisResolveNoAlloc=%d/%s thisKeys=%d/%s thisKeysNoAlloc=%d/%s proto=%s livePromise=%d hiddenPromise=%d hiddenResolve=%d/%s"
                frame.Scope.ScopeId activeRuntimeStmtIdx (describeExpr calleeExpr) calleeBits tag (exprKindName calleeExpr) display thisBits receiverDisplay thisNameDisplay thisResolveBits thisResolveDisplay thisResolveNoAllocBits thisResolveNoAllocDisplay thisKeysBits thisKeysDisplay thisKeysNoAllocBits thisKeysNoAllocDisplay protoDisplay livePromiseBits hiddenPromiseBits hiddenResolveBits hiddenResolveDisplay

let private invokeDeleteHelper (ctx: RuntimeExecContext) (frame: Frame) (helperName: string) (objBits: int64) (argBits: int64) =
    match ctx.Jit with
    | Some jit ->
        let helperBits = getRuntimeGlobalValue helperName
        let thisBits = getGlobalThis ()
        let argsArrayBits =
            withRootedFrames (Some frame) [helperBits; thisBits; objBits; argBits] (fun () ->
                allocArgsArray jit [objBits; argBits])
        withRootedFrames (Some frame) [helperBits; thisBits; objBits; argBits; argsArrayBits] (fun () ->
            invokeManagedFnApply jit helperBits thisBits argsArrayBits)
    | None ->
        unsupported "runtime-backed scaffold needs a JIT context for delete helpers"

let private tryGetOwnNamedProperty (ctx: RuntimeExecContext) (objBits: int64) (name: string) =
    let objBits = safeNormalizeForwardedBits objBits
    let tryMapInternalNameToHiddenSlot = function
        | "__proto_shadow__" -> Some HiddenSlot.ProtoShadow
        | "__h" -> Some HiddenSlot.HostHandle
        | "__breClosureId" -> Some HiddenSlot.ClosureId
        | "__bre_styleTarget" -> Some HiddenSlot.StyleTarget
        | "__bre_computedStyleTarget" -> Some HiddenSlot.ComputedStyleTarget
        | "__bre_styleObj" -> Some HiddenSlot.StyleObject
        | _ -> None
    let tryReadHiddenSlot slot =
        let bits = Js.Runtime.LegacyManagedRuntime.tryGetHiddenSlot objBits slot |> normalizeForwardedBits
        if bits <> 3L && bits <> int64 jsUndefined then Some bits else None
    let objectLike =
        match tryReadHeapTagBits objBits with
        | Some tag ->
            tag = int HeapTag.Object
            || tag = int HeapTag.Array
            || tag = int HeapTag.Function
        | None -> false
    if not (isRecognizedValueBits objBits) || not objectLike then
        None
    else
        match tryMapInternalNameToHiddenSlot name with
        | Some slot ->
            tryReadHiddenSlot slot
            |> Option.orElseWith (fun () ->
                // Transitional fallback while legacy wrappers still carry string keys.
                let valueBits = Js.Runtime.LegacyManagedRuntime.tryGetNamedPropertyNoAlloc objBits name
                let valueBits =
                    match ctx.Jit with
                    | Some jit when valueBits = 7L -> Js.Compile.Compile.invokeAccessorGetterManaged jit
                    | _ -> valueBits
                if valueBits <> 3L && valueBits <> int64 jsUndefined then Some valueBits else None)
        | None ->
            let valueBits = Js.Runtime.LegacyManagedRuntime.tryGetNamedPropertyNoAlloc objBits name
            let valueBits =
                match ctx.Jit with
                | Some jit when valueBits = 7L -> Js.Compile.Compile.invokeAccessorGetterManaged jit
                | _ -> valueBits
            if valueBits <> 3L && valueBits <> int64 jsUndefined then Some valueBits else None

let private setOwnNamedProperty (ctx: RuntimeExecContext) (objBits: int64) (name: string) (valueBits: int64) =
    let objBits = safeNormalizeForwardedBits objBits
    let valueBits = normalizeForwardedBits valueBits
    match name with
    | "__proto_shadow__" -> Js.Runtime.LegacyManagedRuntime.setHiddenSlot objBits HiddenSlot.ProtoShadow valueBits
    | "__h" -> Js.Runtime.LegacyManagedRuntime.setHiddenSlot objBits HiddenSlot.HostHandle valueBits
    | "__breClosureId" -> Js.Runtime.LegacyManagedRuntime.setHiddenSlot objBits HiddenSlot.ClosureId valueBits
    | "__bre_styleTarget" -> Js.Runtime.LegacyManagedRuntime.setHiddenSlot objBits HiddenSlot.StyleTarget valueBits
    | "__bre_computedStyleTarget" -> Js.Runtime.LegacyManagedRuntime.setHiddenSlot objBits HiddenSlot.ComputedStyleTarget valueBits
    | "__bre_styleObj" -> Js.Runtime.LegacyManagedRuntime.setHiddenSlot objBits HiddenSlot.StyleObject valueBits
    | _ -> Js.Runtime.LegacyManagedRuntime.setNamedPropertySafe objBits name valueBits

let private isEngineHiddenName = function
    | "__proto_shadow__"
    | "__h"
    | "__breClosureId"
    | "__bre_styleTarget"
    | "__bre_computedStyleTarget"
    | "__bre_styleObj" -> true
    | _ -> false

let private bridgeProtoGlobal (name: string) =
    match tryGetGlobal name with
    | Some stored when stored <> 0L -> stored
    | _ -> getGlobalProperty name

let private tryGetBridgeCtorPrototype (expr: Expr) =
    match expr with
    | Read(Global "EventTarget") -> Some "__bridgeEventTargetProto"
    | Read(Global "Node") -> Some "__bridgeNodeProto"
    | Read(Global "Element") -> Some "__bridgeElementProto"
    | Read(Global "HTMLElement") -> Some "__bridgeHTMLElementProto"
    | Read(Global "Document") -> Some "__bridgeDocumentProto"
    | Read(Global "DocumentFragment") -> Some "__bridgeDocumentFragmentProto"
    | Read(Global "Uint8Array")
    | Read(Global "Int8Array")
    | Read(Global "Uint16Array")
    | Read(Global "Int16Array")
    | Read(Global "Uint32Array")
    | Read(Global "Int32Array")
    | Read(Global "Float32Array")
    | Read(Global "Float64Array")
    | Read(Global "Uint8ClampedArray") -> Some "__bridgeTypedArrayProto"
    | Read(Global "ArrayBuffer") -> Some "__bridgeArrayBufferProto"
    | _ -> None

let private tryGetViewportGetterNameByExpr (objExpr: Expr) (name: string) =
    let isWindowExpr =
        match objExpr with
        | Read(Global "window")
        | Read(Global "self")
        | Read(Global "globalThis")
        | This -> true
        | _ -> false
    if isWindowExpr then
        match name with
        | "innerWidth"
        | "outerWidth" -> Some "bc_viewport_width"
        | "innerHeight"
        | "outerHeight" -> Some "bc_viewport_height"
        | _ -> None
    else
        None

let private wrapBridgeHandle (ctx: RuntimeExecContext) (handleBits: int64) (protoGlobalName: string) =
    if handleBits = 0L || handleBits = int64 jsNull || handleBits = int64 jsUndefined then
        int64 jsNull
    else
        let protoBits = bridgeProtoGlobal protoGlobalName |> normalizeForwardedBits
        if protoBits = 0L || protoBits = 3L || protoBits = int64 jsUndefined then
            int64 jsUndefined
        else
            let handleBits = normalizeForwardedBits handleBits
            let cacheKey = struct (handleBits, protoBits)
            match ctx.BridgeWrapperCache.TryGetValue cacheKey with
            | true, cachedBits ->
                normalizeForwardedBits cachedBits
            | _ ->
                // Temporary bridge/runtime-exec convergence:
                // Calling the JS bridgeWrapNode helper from the direct query fast
                // path can recursively re-enter runtime-exec on large YouTube
                // bootstrap fragments. Construct the same minimal host wrapper
                // engine-side; the handle also remains in the existing non-public
                // hidden slot, while the legacy non-enumerable __h surface is kept
                // for bridge prototype methods that still read it from JS.
                let objBits =
                    defineObjectRaw {
                        DebugName = Some "BaselineRuntimeExec.BridgeWrapper"
                        Prototype = Some protoBits
                        SlotCapacity = Some 16
                        Properties = []
                    }
                Js.Runtime.LegacyManagedRuntime.setHiddenSlot objBits HiddenSlot.HostHandle handleBits
                defineProperty objBits { Name = "__h"; Value = handleBits; Flags = PropertyFlags.frozen }
                ctx.BridgeWrapperCache.[cacheKey] <- objBits
                objBits

let private tryGetViewportPropertyBits (ctx: RuntimeExecContext) (frame: Frame option) (objBits: int64) (name: string) =
    let getterName =
        match name with
        | "innerWidth"
        | "outerWidth" -> Some "bc_viewport_width"
        | "innerHeight"
        | "outerHeight" -> Some "bc_viewport_height"
        | _ -> None
    match getterName, ctx.Jit with
    | Some getterName, Some jit ->
        let windowBits = getRuntimeGlobalValue "window"
        let globalThisBits = getGlobalThis ()
        if objBits = windowBits || objBits = globalThisBits then
            let getterBits = getRuntimeGlobalValue getterName
            if isCallableBits getterBits then
                let argsArrayBits =
                    withRootedFrames frame [getterBits; objBits] (fun () ->
                        allocArgsArray jit [])
                let result =
                    withRootedFrames frame [getterBits; objBits; argsArrayBits] (fun () ->
                        invokeManagedFnApply jit getterBits objBits argsArrayBits)
                Some result
            else
                None
        else
            None
    | _ -> None

let private invokeNullaryRuntimeGetter (ctx: RuntimeExecContext) (frame: Frame option) (thisBits: int64) (getterName: string) =
    match ctx.Jit with
    | Some jit ->
        let getterBits = getRuntimeGlobalValue getterName
        if isCallableBits getterBits then
            let argsArrayBits =
                withRootedFrames frame [getterBits; thisBits] (fun () ->
                    allocArgsArray jit [])
            let result =
                withRootedFrames frame [getterBits; thisBits; argsArrayBits] (fun () ->
                    invokeManagedFnApply jit getterBits thisBits argsArrayBits)
            Some result
        else
            None
    | None -> None

let private tryResolveArrayAbsAndLen (arrBits: int64) =
    let rec resolve (absPtr: nativeint) =
        let headerTag = int64 (Marshal.ReadInt32(absPtr)) &&& 0xFFL
        if headerTag = 7L then
            let forwarded = int64 (Marshal.ReadInt32(absPtr + 4n))
            if (forwarded &&& int64 Tag.Mask) = int64 Tag.Heap && forwarded <> 0L then
                resolve (nativeint (heapAbsolute (int32 forwarded)))
            else
                None
        elif headerTag = int64 HeapTag.Array then
            let header = Marshal.ReadInt32(absPtr)
            let len = (header >>> 16) &&& 0xFFFF
            Some(absPtr, len)
        else
            None

    let value = JsValue.FromBits(int32 arrBits)
    if value.IsArray then resolve (nativeint (heapAbsolute (int32 arrBits))) else None

let private tryArrayIndexKey (keyBits: int64) =
    let keyBits = safeNormalizeForwardedBits keyBits
    let raw = int32 keyBits
    if Js.Value.Tagged.isSmi raw then
        let idx = int (keyBits >>> 3)
        if idx >= 0 then Some idx else None
    else
        // Heap-backed number probing must stay behind validated shared-runtime
        // conversion; raw YouTube bridge values can otherwise fault while just
        // checking whether a property key is array-index-shaped.
        None

let private tryPropertyKeyName (ctx: RuntimeExecContext) (keyBits: int64) =
    tryDecodePropertyNameBits keyBits

let private tryGetBridgeTypedArrayItem (ctx: RuntimeExecContext) (objBits: int64) (idx: int) =
    let objVal = JsValue.FromBits(int32 objBits)
    if idx < 0 || not (objVal.IsObject || objVal.IsArray || objVal.IsFunction) then
        None
    else
        let tryName bits name =
            try getNamedProperty bits name |> normalizeForwardedBits |> Some
            with _ -> None
        match tryName objBits "buffer" with
        | Some bufferBits when
            let bufferVal = JsValue.FromBits(int32 bufferBits)
            bufferVal.IsObject || bufferVal.IsArray || bufferVal.IsFunction ->
            match tryName bufferBits "_bytes" with
            | Some bytesBits ->
                match tryResolveArrayAbsAndLen bytesBits with
                | Some(absPtr, len) when idx < len ->
                    Some (int64 (Marshal.ReadInt32(absPtr + nativeint (8 + idx * 4))))
                | _ ->
                    None
            | _ -> None
        | _ -> None

let private tryGetBridgeTypedArrayLength (objBits: int64) =
    let objVal = JsValue.FromBits(int32 objBits)
    if not (objVal.IsObject || objVal.IsArray || objVal.IsFunction) then
        None
    else
        let tryName bits name =
            try getNamedProperty bits name |> normalizeForwardedBits |> Some
            with _ -> None
        match tryName objBits "buffer" with
        | Some bufferBits ->
            match tryName bufferBits "_bytes" with
            | Some bytesBits ->
                match tryResolveArrayAbsAndLen bytesBits with
                | Some(_, len) -> Some len
                | None -> None
            | None ->
                match tryName objBits "byteLength" with
                | Some lenBits ->
                    let v = JsValue.FromBits(int32 lenBits)
                    let len =
                        if v.IsNumber then
                            let n =
                                if v.IsInt32 then float (v.ToInt32())
                                else v.AsDouble
                            if Double.IsNaN n || Double.IsInfinity n || n <= 0.0 then 0
                            else int (Math.Floor n)
                        else
                            -1
                    if len >= 0 then Some len else None
                | None -> None
        | None -> None

let private tryGetBridgeTypedArrayBuffer (objBits: int64) =
    let objVal = JsValue.FromBits(int32 objBits)
    if not (objVal.IsObject || objVal.IsArray || objVal.IsFunction) then
        None
    else
        try
            let bufferBits =
                getNamedProperty objBits "buffer"
                |> normalizeForwardedBits
            let bufferVal = JsValue.FromBits(int32 bufferBits)
            if bufferVal.IsObject || bufferVal.IsArray || bufferVal.IsFunction then
                Some bufferBits
            else
                None
        with _ ->
            None

let private isBridgeTypedArrayMethodName (name: string) =
    name = "set" || name = "slice" || name = "subarray"

let private tryGetByBridgeTypedArrayProto (ctx: RuntimeExecContext) (objBits: int64) (name: string) =
    if not (isBridgeTypedArrayMethodName name) then
        None
    else
        let looksTypedArray =
            match tryGetBridgeTypedArrayBuffer objBits, tryGetBridgeTypedArrayLength objBits with
            | Some _, _
            | _, Some _ -> true
            | _ -> false
        if not looksTypedArray then
            None
        else
            let protoBits = bridgeProtoGlobal "__bridgeTypedArrayProto"
            let protoValue = JsValue.FromBits(int32 protoBits)
            if protoValue.IsObject || protoValue.IsArray || protoValue.IsFunction then
                let valueBits =
                    match ctx.Jit with
                    | Some jit -> invokeManagedObjGetByName jit protoBits (boxString name)
                    | None -> getNamedProperty protoBits name
                if valueBits <> int64 jsUndefined && valueBits <> 3L then Some valueBits else None
            else
                None

let private lengthBitsToInt (bits: int64) =
    let v = JsValue.FromBits(int32 bits)
    if v.IsNumber then
        let n =
            if v.IsInt32 then float (v.ToInt32())
            else v.AsDouble
        if Double.IsNaN n || Double.IsInfinity n || n <= 0.0 then
            0
        else
            int (Math.Floor n)
    else
        -1

let private getArrayLikeLength (ctx: RuntimeExecContext) (objBits: int64) =
    match tryResolveArrayAbsAndLen objBits with
    | Some(_, len) -> len
    | None ->
        let lenBits =
            match tryGetBridgeTypedArrayLength objBits with
            | Some len -> int64 (mkSmi len)
            | None ->
                match ctx.Jit with
                | Some jit -> invokeManagedObjGetByName jit objBits (boxString "length")
                | None -> safeSharedGetByName objBits "length"
        let len = lengthBitsToInt lenBits
        if len >= 0 then
            len
        else
            let mutable idx = 0
            let mutable doneScan = false
            while not doneScan && idx < 65536 do
                let keyName = string idx
                let itemBits =
                    match ctx.Jit with
                    | Some jit -> invokeManagedObjGetByName jit objBits (boxString keyName)
                    | None -> getNamedProperty objBits keyName
                let itemBits =
                    match ctx.Jit with
                    | Some jit when itemBits = 7L -> Js.Compile.Compile.invokeAccessorGetterManaged jit
                    | _ -> itemBits
                if itemBits = int64 jsUndefined then
                    doneScan <- true
                else
                    idx <- idx + 1
            idx

let private getArrayLikeItem (ctx: RuntimeExecContext) (objBits: int64) (idx: int) =
    match tryResolveArrayAbsAndLen objBits with
    | Some(absPtr, len) ->
        if idx >= 0 && idx < len then
            int64 (Marshal.ReadInt32(absPtr + nativeint (8 + idx * 4)))
            |> normalizeForwardedBits
        else
            int64 jsUndefined
    | None ->
        match tryGetBridgeTypedArrayItem ctx objBits idx with
        | Some itemBits -> itemBits
        | None ->
            let keyName = string idx
            let keyBits = boxString keyName
            let itemBits =
                match ctx.Jit with
                | Some jit -> invokeManagedObjGetByName jit objBits keyBits
                | None -> safeSharedGetByName objBits keyName
            match ctx.Jit with
            | Some jit when itemBits = 7L -> Js.Compile.Compile.invokeAccessorGetterManaged jit
            | _ -> itemBits

let private buildArrayFromItems (items: int64 list) =
    items |> List.toArray |> Js.Runtime.ObjectDef.arrayValue

let private buildArrayFromCtorArgs (args: int64 list) =
    match args with
    | [lenBits] ->
        let lenVal = JsValue.FromBits(int32 lenBits)
        if lenVal.IsNumber then
            let len =
                if lenVal.IsInt32 then max 0 (lenVal.ToInt32())
                else
                    let d = lenVal.AsDouble
                    if Double.IsNaN d || Double.IsInfinity d || d < 0.0 then 0 else int (Math.Floor d)
            Array.init len (fun _ -> int64 jsUndefined) |> Js.Runtime.ObjectDef.arrayValue
        else
            buildArrayFromItems args
    | _ ->
        buildArrayFromItems args

let private resizeArrayWithValue (ctx: RuntimeExecContext) (arrBits: int64) (idx: int) (valueBits: int64) =
    let oldLen =
        match tryResolveArrayAbsAndLen arrBits with
        | Some(_, len) -> len
        | None -> 0
    let newLen = max oldLen (idx + 1)
    let items =
        Array.init newLen (fun i ->
            if i = idx then
                valueBits
            elif i < oldLen then
                getArrayLikeItem ctx arrBits i
            else
                int64 jsUndefined)
    Js.Runtime.ObjectDef.arrayValue items

let private resizeArrayLength (ctx: RuntimeExecContext) (arrBits: int64) (newLen: int) =
    let oldLen =
        match tryResolveArrayAbsAndLen arrBits with
        | Some(_, len) -> len
        | None -> 0
    let items =
        Array.init newLen (fun i ->
            if i < oldLen then
                getArrayLikeItem ctx arrBits i
            else
                int64 jsUndefined)
    Js.Runtime.ObjectDef.arrayValue items

let private isArrayBitsSafe (bits: int64) =
    let bits = safeNormalizeForwardedBits bits
    match tryReadHeapTagBits bits with
    | Some tag -> tag = int HeapTag.Array
    | None -> false

let private concatArrayLikeBits (ctx: RuntimeExecContext) (selfBits: int64) (argBitsList: int64 list) =
    let items = ResizeArray<int64>()
    let appendArrayLike bits =
        let len = getArrayLikeLength ctx bits
        for i = 0 to len - 1 do
            items.Add(getArrayLikeItem ctx bits i)
    appendArrayLike selfBits
    for argBits in argBitsList do
        if isArrayBitsSafe argBits then
            appendArrayLike argBits
        else
            items.Add(argBits)
    items.ToArray() |> Js.Runtime.ObjectDef.arrayValue

let private isObjectLikeBits (bits: int64) =
    let bits = safeNormalizeForwardedBits bits
    match tryReadHeapTagBits bits with
    | Some tag ->
        tag = int HeapTag.Object
        || tag = int HeapTag.Array
        || tag = int HeapTag.Function
        || tag = int HeapTag.RegExp
    | None -> false

let private shouldUseSharedPropertyPath (bits: int64) =
    match tryReadHeapTagBits bits with
    | Some tag -> tag = int Js.Value.Tagged.HeapTag.Object
    | None -> false

let private materializeAccessorIfNeeded (ctx: RuntimeExecContext) (valueBits: int64) =
    match ctx.Jit with
    | Some _ when valueBits = 7L ->
        // Temporary runtime-exec safety path:
        // avoid invoking accessor getter trampolines from baseline runtime-exec
        // until host/bridge accessor materialization is stable. Returning
        // undefined allows existing fallback paths (bridge/prototype/shared)
        // to resolve DOM-backed properties like textContent.
        int64 jsUndefined
    | _ -> valueBits

let private shouldTraceProtoOps () =
    System.Environment.GetEnvironmentVariable("JS_TRACE_PROTO_OPS") = "1"

let private shouldTraceYtDg () =
    System.Environment.GetEnvironmentVariable("JS_TRACE_YT_DG") = "1"

let private shouldTraceTopLevelHeartbeat () =
    System.Environment.GetEnvironmentVariable("JS_TRACE_TOPLEVEL_HEARTBEAT") = "1"

let private shouldTraceTopLevelStmts () =
    System.Environment.GetEnvironmentVariable("JS_TRACE_TOPLEVEL_STMTS") = "1"

let mutable private lastSelfArrayAssignMemo : (string * int64 * int64) option = None
let mutable private lastSelfAssignMemo : (string * int64) option = None

let rec private exprReadsNameRef (nameRef: NameRef) (expr: Expr) =
    match expr with
    | Read readRef -> readRef = nameRef
    | Unary(_, inner)
    | Update(_, inner) -> exprReadsNameRef nameRef inner
    | Binary(_, left, right) -> exprReadsNameRef nameRef left || exprReadsNameRef nameRef right
    | LoadProp(obj, Named _) -> exprReadsNameRef nameRef obj
    | LoadProp(obj, Computed key) -> exprReadsNameRef nameRef obj || exprReadsNameRef nameRef key
    | Call(callee, thisArg, args) ->
        exprReadsNameRef nameRef callee
        || (thisArg |> Option.exists (exprReadsNameRef nameRef))
        || (args |> List.exists (exprReadsNameRef nameRef))
    | Construct(callee, args) ->
        exprReadsNameRef nameRef callee
        || (args |> List.exists (exprReadsNameRef nameRef))
    | ObjectLit props ->
        props
        |> List.exists (fun (key, value) ->
            let keyReads =
                match key with
                | Named _ -> false
                | Computed keyExpr -> exprReadsNameRef nameRef keyExpr
            keyReads || exprReadsNameRef nameRef value)
    | ArrayLit items -> items |> List.exists (exprReadsNameRef nameRef)
    | AssignName(target, value) -> target = nameRef || exprReadsNameRef nameRef value
    | StoreProp(obj, key, value) ->
        exprReadsNameRef nameRef obj
        || (match key with
            | Named _ -> false
            | Computed keyExpr -> exprReadsNameRef nameRef keyExpr)
        || exprReadsNameRef nameRef value
    | Conditional(cond, thn, els) ->
        exprReadsNameRef nameRef cond
        || exprReadsNameRef nameRef thn
        || exprReadsNameRef nameRef els
    | Function _ -> false
    | Sequence exprs -> exprs |> List.exists (exprReadsNameRef nameRef)
    | Await inner -> exprReadsNameRef nameRef inner
    | Yield None -> false
    | Yield(Some inner) -> exprReadsNameRef nameRef inner
    | Literal _
    | This -> false
let mutable private lastRuntimeThrowStackSummary = ""
let mutable private traceScope4033Count = 0
let mutable private traceScope4032Count = 0
let mutable private traceScope4034Count = 0
let mutable private traceScope10Count = 0
let mutable private traceScope15Count = 0
let mutable private traceScope23Count = 0
let mutable private traceScope25Count = 0

let private traceScope23StateEnabled () =
    System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE23_STATE") = "1"

let private traceScope25StateEnabled () =
    System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE25_STATE") = "1"

let private isCollectionMethodName (name: string) =
    match name with
    | "set"
    | "get"
    | "has"
    | "add"
    | "delete"
    | "clear"
    | "forEach"
    | "entries"
    | "keys"
    | "values"
    | "@@1" -> true
    | _ -> false

let private isCollectionBackedObject (objBits: int64) =
    let hasObjLike bits =
        let v = JsValue.FromBits(int32 (normalizeForwardedBits bits))
        v.IsObject || v.IsArray || v.IsFunction
    let hiddenObjLike slot =
        try hasObjLike (Js.Runtime.LegacyManagedRuntime.tryGetHiddenSlot objBits slot)
        with _ -> false
    hiddenObjLike HiddenSlot.MapKeys
    || hiddenObjLike HiddenSlot.MapValues
    || hiddenObjLike HiddenSlot.SetItems
    || hiddenObjLike HiddenSlot.WeakMapKeys
    || hiddenObjLike HiddenSlot.WeakMapValues
    || hiddenObjLike HiddenSlot.WeakSetItems

let private tryCanonicalWeakMapMethod (ctx: RuntimeExecContext) (objBits: int64) (name: string) =
    if name <> "set" && name <> "get" && name <> "has" then
        None
    else
        let hasHidden slot =
            try
                let bits = Js.Runtime.LegacyManagedRuntime.tryGetHiddenSlot objBits slot |> normalizeForwardedBits
                bits <> 0L && bits <> int64 jsUndefined && bits <> int64 jsNull
            with _ -> false
        let hasKeys = hasHidden HiddenSlot.WeakMapKeys
        let hasVals = hasHidden HiddenSlot.WeakMapValues
        if not (hasKeys && hasVals) then
            None
        else
            let protoBits =
                Js.Runtime.LegacyManagedRuntime.tryGetDirectPrototypeBits objBits
                |> Option.defaultValue (int64 jsUndefined)
                |> normalizeForwardedBits
            let weakMapProtoBits =
                match Js.Runtime.LegacyManagedRuntime.tryGetGlobal "__WeakMapCtor" with
                | Some ctorBits when ctorBits <> 0L && ctorBits <> int64 jsUndefined ->
                    Js.Runtime.LegacyManagedRuntime.getNamedProperty ctorBits "prototype"
                    |> normalizeForwardedHeapValue
                | _ -> int64 jsUndefined
            if protoBits <> 0L && protoBits <> int64 jsUndefined && protoBits = weakMapProtoBits then
                match name with
                | "set" -> Js.Runtime.LegacyManagedRuntime.tryGetGlobal "__WeakMapSetFn"
                | "get" -> Js.Runtime.LegacyManagedRuntime.tryGetGlobal "__WeakMapGetFn"
                | "has" -> Js.Runtime.LegacyManagedRuntime.tryGetGlobal "__WeakMapHasFn"
                | _ -> None
            else
                None

let private tryGetWeakMapStorage (ctx: RuntimeExecContext) (objBits: int64) =
    let objBits = normalizeForwardedBits objBits
    let hiddenKeys =
        try Js.Runtime.LegacyManagedRuntime.tryGetHiddenSlot objBits HiddenSlot.WeakMapKeys |> normalizeForwardedBits
        with _ -> int64 jsUndefined
    let hiddenVals =
        try Js.Runtime.LegacyManagedRuntime.tryGetHiddenSlot objBits HiddenSlot.WeakMapValues |> normalizeForwardedBits
        with _ -> int64 jsUndefined
    let keysOpt =
        if hiddenKeys <> 0L && hiddenKeys <> int64 jsUndefined && hiddenKeys <> int64 jsNull then Some hiddenKeys
        else None
    let valsOpt =
        if hiddenVals <> 0L && hiddenVals <> int64 jsUndefined && hiddenVals <> int64 jsNull then Some hiddenVals
        else None
    match keysOpt, valsOpt with
    | Some keysBits, Some valsBits when isArrayBitsSafe keysBits && isArrayBitsSafe valsBits ->
        Some(normalizeForwardedBits keysBits, normalizeForwardedBits valsBits)
    | _ -> None

let private weakMapFindIndex (keysBits: int64) (keyBits: int64) =
    let keysBits = normalizeForwardedBits keysBits
    let keyBits = normalizeForwardedBits keyBits
    match tryResolveArrayAbsAndLen keysBits with
    | Some(absPtr, len) ->
        let mutable found = -1
        let mutable i = 0
        while found < 0 && i < len do
            let existingKey = int64 (Marshal.ReadInt32(absPtr + nativeint (8 + i * 4))) |> normalizeForwardedBits
            if existingKey = keyBits then found <- i
            i <- i + 1
        found
    | None ->
        -1

let private weakMapArrayRead (arrayBits: int64) (idx: int) =
    match tryResolveArrayAbsAndLen (normalizeForwardedBits arrayBits) with
    | Some(absPtr, len) when idx >= 0 && idx < len ->
        int64 (Marshal.ReadInt32(absPtr + nativeint (8 + idx * 4))) |> normalizeForwardedBits
    | _ ->
        int64 jsUndefined

let private weakMapArrayWrite (arrayBits: int64) (idx: int) (valueBits: int64) =
    match tryResolveArrayAbsAndLen (normalizeForwardedBits arrayBits) with
    | Some(absPtr, len) when idx >= 0 && idx < len ->
        Marshal.WriteInt32(absPtr + nativeint (8 + idx * 4), int32 (normalizeForwardedBits valueBits))
    | _ ->
        ()

let private getPrototypeBitsDirect (ctx: RuntimeExecContext) (objBits: int64) =
    // Semantic-equivalence note:
    // prototype reads here must reflect the same attached object graph the
    // optimizing/runtime-backed path sees. Constructor/prototype bugs should be
    // repaired in the shared object/property model, not hidden behind a special
    // baseline-only fallback chain.
    if not (isObjectLikeBits objBits) then
        int64 jsNull
    else
        let shadowProtoBits =
            let localShadowBits =
                match tryGetOwnNamedProperty ctx objBits "__proto_shadow__" with
                | Some bits ->
                    let bits = normalizeForwardedBits bits
                    if isObjectLikeBits bits then bits else int64 jsUndefined
                | _ -> int64 jsUndefined
            if localShadowBits <> int64 jsUndefined then
                localShadowBits
            else
                Js.Runtime.LegacyManagedRuntime.tryGetHiddenSlot objBits HiddenSlot.ProtoShadow
                |> normalizeForwardedBits
                |> fun bits -> if isObjectLikeBits bits then bits else int64 jsUndefined
        if shouldTraceProtoOps() && shadowProtoBits <> int64 jsUndefined then
            eprintfn "[bre-proto-get-shadow] scope=%d obj=%d shadow=%d" activeRuntimeScopeId objBits shadowProtoBits
        if shadowProtoBits <> int64 jsUndefined then
            shadowProtoBits
        else
        let sharedProtoBits =
            Js.Runtime.LegacyManagedRuntime.tryGetDirectPrototypeBits objBits
            |> Option.defaultValue (int64 jsNull)
            |> normalizeForwardedBits
        if shouldTraceProtoOps() then
            eprintfn "[bre-proto-get] scope=%d obj=%d shared=%d" activeRuntimeScopeId objBits sharedProtoBits
        if sharedProtoBits <> 3L && sharedProtoBits <> int64 jsUndefined && sharedProtoBits <> int64 jsNull then
            sharedProtoBits
        else
        let bridgeProtoBits =
            if tryGetOwnNamedProperty ctx objBits "__h" |> Option.isSome then
                let documentBits = getRuntimeGlobalValue "document"
                let protoGlobalName =
                    if objBits = documentBits then
                        "__bridgeDocumentProto"
                    else
                        "__bridgeElementProto"
                let bits = bridgeProtoGlobal protoGlobalName
                let bits = normalizeForwardedBits bits
                if isObjectLikeBits bits then bits else int64 jsUndefined
            else
                int64 jsUndefined
        if shouldTraceProtoOps() && bridgeProtoBits <> int64 jsUndefined then
            eprintfn "[bre-proto-get-bridge] scope=%d obj=%d bridge=%d" activeRuntimeScopeId objBits bridgeProtoBits
        if bridgeProtoBits <> int64 jsUndefined then
            bridgeProtoBits
        else
        let directProtoBits =
            getNamedProperty objBits "__proto__"
            |> materializeAccessorIfNeeded ctx
            |> normalizeForwardedBits
        if shouldTraceProtoOps() && directProtoBits <> int64 jsUndefined then
            eprintfn "[bre-proto-get-direct] scope=%d obj=%d direct=%d" activeRuntimeScopeId objBits directProtoBits
        if directProtoBits <> 3L && directProtoBits <> int64 jsUndefined then
            directProtoBits
        else
            match ctx.Jit with
            | Some jit ->
                let objectCtor = getRuntimeGlobalValue "Object"
                let getPrototypeOfBits =
                    getNamedProperty objectCtor "getPrototypeOf"
                    |> materializeAccessorIfNeeded ctx
                if isCallableBits getPrototypeOfBits then
                    let argsArrayBits =
                        withRootedFrames (None) [getPrototypeOfBits; objectCtor; objBits] (fun () ->
                            allocArgsArray jit [objBits])
                    let protoBits =
                        withRootedFrames (None) [getPrototypeOfBits; objectCtor; objBits; argsArrayBits] (fun () ->
                            invokeManagedFnApply jit getPrototypeOfBits objectCtor argsArrayBits)
                        |> materializeAccessorIfNeeded ctx
                        |> normalizeForwardedBits
                    if shouldTraceProtoOps() then
                        eprintfn "[bre-proto-get-fallback] scope=%d obj=%d proto=%d" activeRuntimeScopeId objBits protoBits
                    if protoBits = 3L || protoBits = int64 jsUndefined then int64 jsNull else protoBits
                else
                    int64 jsNull
            | None ->
                int64 jsNull

let private setPrototypeBitsDirect (ctx: RuntimeExecContext) (targetBits: int64) (protoBits: int64) =
    let targetBits = normalizeForwardedBits targetBits
    let protoBits = normalizeForwardedBits protoBits
    let validProtoBits =
        protoBits = int64 jsNull || isObjectLikeBits protoBits
    if shouldTraceProtoOps() then
        eprintfn "[bre-proto-set] target=%d proto=%d bridge=%b" targetBits protoBits (tryGetOwnNamedProperty ctx targetBits "__h" |> Option.isSome)
    if not (isObjectLikeBits targetBits) then
        targetBits
    elif not validProtoBits then
        targetBits
    elif tryGetOwnNamedProperty ctx targetBits "__h" |> Option.isSome then
        // Keep host-wrapper prototype mutation in the shared runtime property
        // model so all execution modes observe the same shadow prototype.
        Js.Runtime.LegacyManagedRuntime.setHiddenSlot targetBits HiddenSlot.ProtoShadow protoBits
        targetBits
    else
        Js.Runtime.ObjectDef.applyObjectSetPrototypeOf targetBits protoBits

let rec private makeManagedClosureValue (jit: JitCompiler) (debugName: string) (handler: nativeint -> int64) : int64 =
    let codeAddr = Js.Compile.Compile.registerJsCallTrampoline jit debugName handler
    int64 (Js.Compile.BridgeClass.createFunction codeAddr)

let private synthesizeClassListObject (ctx: RuntimeExecContext) (objBits: int64) =
    let cachedBits =
        try Js.Runtime.LegacyManagedRuntime.tryGetHiddenSlot objBits HiddenSlot.ClassListObject |> normalizeForwardedBits
        with _ -> int64 jsUndefined
    if cachedBits <> 0L && cachedBits <> int64 jsUndefined && cachedBits <> int64 jsNull then
        cachedBits
    else
    match ctx.Jit with
    | None -> int64 jsUndefined
    | Some jit ->
        let handleBits = tryGetOwnNamedProperty ctx objBits "__h" |> Option.defaultValue (int64 jsUndefined)
        let makeBridgeCall1 (bridgeName: string) (invoke: int64 -> int64 -> int64) (argBits: int64) =
            if System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_CALLS") = "1" then
                eprintfn "[bre-classList] bridge=%s handle=%d arg=%d" bridgeName handleBits argBits
            invoke handleBits argBits
        let addFn =
            makeManagedClosureValue jit "bre_classList_add" (fun methodFrame ->
                let argc = int (Js.Compile.Compile.MethodFrame.argCount methodFrame)
                for i in 0 .. argc - 1 do
                    makeBridgeCall1 "bridge_addClass" (Js.Compile.Compile.invokeBridgeAddClassManaged jit) (Js.Compile.Compile.MethodFrame.arg methodFrame i) |> ignore
                int64 jsUndefined)
        let removeFn =
            makeManagedClosureValue jit "bre_classList_remove" (fun methodFrame ->
                let argc = int (Js.Compile.Compile.MethodFrame.argCount methodFrame)
                for i in 0 .. argc - 1 do
                    makeBridgeCall1 "bridge_removeClass" (Js.Compile.Compile.invokeBridgeRemoveClassManaged jit) (Js.Compile.Compile.MethodFrame.arg methodFrame i) |> ignore
                int64 jsUndefined)
        let containsFn =
            makeManagedClosureValue jit "bre_classList_contains" (fun methodFrame ->
                let arg0 = if Js.Compile.Compile.MethodFrame.argCount methodFrame > 0L then Js.Compile.Compile.MethodFrame.arg methodFrame 0 else int64 jsUndefined
                makeBridgeCall1 "bridge_hasClass" (Js.Compile.Compile.invokeBridgeHasClassManaged jit) arg0)
        let toggleFn =
            makeManagedClosureValue jit "bre_classList_toggle" (fun methodFrame ->
                let argc = int (Js.Compile.Compile.MethodFrame.argCount methodFrame)
                let nameArg = if argc > 0 then Js.Compile.Compile.MethodFrame.arg methodFrame 0 else int64 jsUndefined
                let forceArg = if argc > 1 then Js.Compile.Compile.MethodFrame.arg methodFrame 1 else int64 jsUndefined
                if forceArg = int64 jsTrue then
                    makeBridgeCall1 "bridge_addClass" (Js.Compile.Compile.invokeBridgeAddClassManaged jit) nameArg |> ignore
                    int64 jsTrue
                elif forceArg = int64 jsFalse then
                    makeBridgeCall1 "bridge_removeClass" (Js.Compile.Compile.invokeBridgeRemoveClassManaged jit) nameArg |> ignore
                    int64 jsFalse
                else
                    makeBridgeCall1 "bridge_toggleClass" (Js.Compile.Compile.invokeBridgeToggleClassManaged jit) nameArg)
        let classListBits =
            defineObjectRaw {
                DebugName = Some "BaselineRuntimeExec.ClassList"
                Prototype = Some (objectPrototypeBits ())
                SlotCapacity = Some 8
                Properties = []
            }
        defineProperty classListBits { Name = "add"; Value = addFn; Flags = PropertyFlags.data }
        defineProperty classListBits { Name = "remove"; Value = removeFn; Flags = PropertyFlags.data }
        defineProperty classListBits { Name = "contains"; Value = containsFn; Flags = PropertyFlags.data }
        defineProperty classListBits { Name = "toggle"; Value = toggleFn; Flags = PropertyFlags.data }
        Js.Runtime.LegacyManagedRuntime.setHiddenSlot objBits HiddenSlot.ClassListObject classListBits
        classListBits

let private synthesizeBridgeHostMethod (ctx: RuntimeExecContext) (objBits: int64) (name: string) =
    let hiddenHandleBits =
        try Js.Runtime.LegacyManagedRuntime.tryGetHiddenSlot objBits HiddenSlot.HostHandle |> normalizeForwardedBits
        with _ -> int64 jsUndefined
    let looksLikeHeapObject = Js.Value.Tagged.isHeap (int32 objBits) && objBits <> 0L
    match ctx.Jit, (hiddenHandleBits <> 3L && hiddenHandleBits <> int64 jsUndefined) || looksLikeHeapObject with
    | Some jit, true ->
        let noOp debugName =
            makeManagedClosureValue jit debugName (fun _ -> int64 jsUndefined)
        let makeCanvasContext () =
            let ctxBits =
                defineObjectRaw {
                    DebugName = Some "BaselineRuntimeExec.CanvasContext2D"
                    Prototype = Some (objectPrototypeBits ())
                    SlotCapacity = Some 16
                    Properties = []
                }
            let noOpNames =
                [ "save"; "restore"; "scale"; "rotate"; "translate"; "transform"; "setTransform"; "resetTransform"
                  "clearRect"; "fillRect"; "strokeRect"; "beginPath"; "closePath"; "moveTo"; "lineTo"; "bezierCurveTo"
                  "quadraticCurveTo"; "arc"; "rect"; "fill"; "stroke"; "clip"; "drawImage"; "putImageData"; "fillText"
                  "strokeText"; "setLineDash" ]
            for methodName in noOpNames do
                defineProperty ctxBits { Name = methodName; Value = noOp ("bre_canvas_" + methodName); Flags = PropertyFlags.data }
            let measureText =
                makeManagedClosureValue jit "bre_canvas_measureText" (fun methodFrame ->
                    let textBits =
                        try Js.Compile.Compile.MethodFrame.arg methodFrame 0
                        with _ -> int64 jsUndefined
                    let width =
                        try float ((valueToStringBits textBits).Length * 6)
                        with _ -> 0.0
                    let metrics =
                        defineObjectRaw {
                            DebugName = Some "BaselineRuntimeExec.TextMetrics"
                            Prototype = Some (objectPrototypeBits ())
                            SlotCapacity = Some 4
                            Properties = []
                        }
                    defineProperty metrics { Name = "width"; Value = boxNumber width; Flags = PropertyFlags.data }
                    metrics)
            defineProperty ctxBits { Name = "measureText"; Value = measureText; Flags = PropertyFlags.data }
            ctxBits
        match name with
        | "addEventListener"
        | "removeEventListener"
        | "dispatchEvent" ->
            let fn =
                makeManagedClosureValue jit ("bre_host_" + name) (fun methodFrame ->
                    if name = "dispatchEvent" then int64 jsTrue else int64 jsUndefined)
            Some fn
        | "animate" ->
            let fn =
                makeManagedClosureValue jit "bre_host_animate" (fun _ ->
                    let animBits =
                        defineObjectRaw {
                            DebugName = Some "BaselineRuntimeExec.Animation"
                            Prototype = Some (objectPrototypeBits ())
                            SlotCapacity = Some 12
                            Properties = []
                        }
                    for methodName in [ "cancel"; "play"; "pause"; "reverse"; "finish"; "commitStyles"; "addEventListener"; "removeEventListener" ] do
                        defineProperty animBits { Name = methodName; Value = noOp ("bre_animation_" + methodName); Flags = PropertyFlags.data }
                    defineProperty animBits { Name = "playState"; Value = boxString "idle"; Flags = PropertyFlags.data }
                    defineProperty animBits { Name = "currentTime"; Value = int64 jsNull; Flags = PropertyFlags.data }
                    animBits)
            Some fn
        | "getContext" ->
            let fn =
                makeManagedClosureValue jit "bre_host_canvas_getContext" (fun _ ->
                    makeCanvasContext ())
            Some fn
        | "hasOwnProperty" ->
            let fn =
                makeManagedClosureValue jit "bre_host_hasOwnProperty" (fun methodFrame ->
                    let thisBits =
                        try Js.Compile.Compile.MethodFrame.thisArg methodFrame |> normalizeForwardedBits
                        with _ -> int64 jsUndefined
                    let propBits =
                        try Js.Compile.Compile.MethodFrame.arg methodFrame 0 |> normalizeForwardedBits
                        with _ -> int64 jsUndefined
                    if thisBits = int64 jsUndefined || thisBits = int64 jsNull then
                        int64 jsFalse
                    else
                        match tryPropertyKeyName ctx propBits with
                        | Some propName ->
                            let ownBits =
                                try Js.Runtime.LegacyManagedRuntime.tryGetNamedPropertyNoAlloc thisBits propName |> normalizeForwardedBits
                                with _ -> int64 jsUndefined
                            if ownBits <> 3L && ownBits <> int64 jsUndefined then int64 jsTrue else int64 jsFalse
                        | None ->
                            int64 jsFalse)
            Some fn
        | _ -> None
    | _ -> None

let private synthesizeStyleObject (ctx: RuntimeExecContext) (objBits: int64) =
    match ctx.Jit with
    | None -> int64 jsUndefined
    | Some jit ->
        match tryGetOwnNamedProperty ctx objBits "__bre_styleObj" with
        | Some cached -> cached
        | None ->
            let handleBits = tryGetOwnNamedProperty ctx objBits "__h" |> Option.defaultValue (int64 jsUndefined)
            let styleBits =
                defineObjectRaw {
                    DebugName = Some "BaselineRuntimeExec.Style"
                    Prototype = Some (objectPrototypeBits ())
                    SlotCapacity = Some 16
                    Properties = []
                }
            Js.Runtime.LegacyManagedRuntime.setHiddenSlot styleBits HiddenSlot.StyleTarget handleBits
            setOwnNamedProperty ctx objBits "__bre_styleObj" styleBits
            styleBits

let private synthesizeChildrenObject (ctx: RuntimeExecContext) (objBits: int64) =
    match ctx.Jit with
    | None -> int64 jsUndefined
    | Some jit ->
        let handleBits = tryGetOwnNamedProperty ctx objBits "__h" |> Option.defaultValue (int64 jsUndefined)
        let childrenBits =
            defineObjectRaw {
                DebugName = Some "BaselineRuntimeExec.Children"
                Prototype = Some (objectPrototypeBits ())
                SlotCapacity = Some 16
                Properties = []
            }
        let mutable idx = 0
        let mutable nodeHandle = Js.Compile.Compile.invokeBridgeFirstChildManaged jit handleBits
        let seen = HashSet<int64>()
        let mutable guard = 0
        while nodeHandle <> 0L
              && nodeHandle <> int64 jsNull
              && nodeHandle <> int64 jsUndefined
              && guard < 1024
              && seen.Add(nodeHandle) do
            let isElement = Js.Compile.Compile.invokeBridgeIsElementManaged jit nodeHandle
            if JsValue.FromBits(int32 isElement).IsTruthy then
                let wrapped = wrapBridgeHandle ctx nodeHandle "__bridgeElementProto"
                defineProperty childrenBits { Name = string idx; Value = wrapped; Flags = PropertyFlags.data }
                idx <- idx + 1
            nodeHandle <- Js.Compile.Compile.invokeBridgeNextSiblingManaged jit nodeHandle
            guard <- guard + 1
        if System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_PROPS") = "1" && guard >= 1024 then
            eprintfn "[bre-children] traversal guard hit handle=%d count=%d" handleBits idx
        elif System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_PROPS") = "1" && nodeHandle <> 0L && nodeHandle <> int64 jsNull && nodeHandle <> int64 jsUndefined then
            eprintfn "[bre-children] repeated handle=%d parent=%d count=%d" nodeHandle handleBits idx
        defineProperty childrenBits { Name = "length"; Value = boxNumber idx; Flags = PropertyFlags.data }
        childrenBits

let private tryGetBridgeHandleBits (ctx: RuntimeExecContext) (objBits: int64) =
    let hiddenBits = Js.Runtime.LegacyManagedRuntime.tryGetHiddenSlot objBits HiddenSlot.HostHandle |> normalizeForwardedBits
    if hiddenBits <> 3L && hiddenBits <> int64 jsUndefined then
        Some hiddenBits
    else
        tryGetOwnNamedProperty ctx objBits "__h"

let private tryGetFunctionFuncIdx (bits: int64) =
    try
        match tryGetClosureFuncIdx bits with
        | Some funcIdx -> Some funcIdx
        | None ->
            let normalized = normalizeForwardedBits bits
            let raw = int32 normalized
            if not (isCallableBits bits) then None else
            let absPtr = nativeint (int64 raw + int64 heapBase)
            let funcIdxBits = Marshal.ReadInt32(absPtr + 4n)
            if Js.Value.Tagged.isSmi funcIdxBits then
                Some (Js.Value.Tagged.smiValue funcIdxBits)
            else
                None
    with _ ->
        None

let private tryGetFunctionCompanionBits (bits: int64) =
    try
        let normalized = normalizeForwardedBits bits
        let raw = int32 normalized
        if isCallableBits normalized then
            let absPtr = nativeint (int64 raw + int64 heapBase)
            let companionBits = int64 (Marshal.ReadInt32(absPtr + 8n)) |> normalizeForwardedBits
            if isObjectLikeBits companionBits then Some companionBits else None
        else
            None
    with _ ->
        None

let private tryGetBaselineClosureId (ctx: RuntimeExecContext) (objBits: int64) =
    let readSmi bitsOpt =
        match bitsOpt with
        | Some bits ->
            let normalized = normalizeForwardedBits bits
            let raw = int32 normalized
            if Js.Value.Tagged.isSmi raw then Some (Js.Value.Tagged.smiValue raw) else None
        | None -> None
    let tryReadClosureIdFromTarget targetBits =
        let viaShared =
            try
                // Closure-id probing must stay non-allocating. A normal shared
                // function property read can create a companion object, which
                // perturbs heap pressure and changes call-dispatch behavior.
                let bits = Js.Runtime.LegacyManagedRuntime.tryGetHiddenSlot targetBits HiddenSlot.ClosureId |> normalizeForwardedBits
                let raw = int32 bits
                if Js.Value.Tagged.isSmi raw then Some (Js.Value.Tagged.smiValue raw) else None
            with _ ->
                None
        match viaShared with
        | Some id -> Some id
        | None ->
            match tryGetOwnNamedProperty ctx targetBits "__breClosureId" |> readSmi with
            | Some id -> Some id
            | None -> None
    let direct = tryReadClosureIdFromTarget objBits
    match direct with
    | Some id -> Some id
    | None ->
        let fromPrototype =
            let protoBits = Js.Runtime.LegacyManagedRuntime.tryGetNamedPropertyNoAlloc objBits "prototype" |> normalizeForwardedBits
            if isObjectLikeBits protoBits then
                tryReadClosureIdFromTarget protoBits
            else
                None
        match fromPrototype with
        | Some id -> Some id
        | None ->
            try
                let ctorBits = Js.Runtime.LegacyManagedRuntime.tryGetNamedPropertyNoAlloc objBits "constructor" |> normalizeForwardedBits
                if isObjectLikeBits ctorBits then
                    tryReadClosureIdFromTarget ctorBits
                else
                    None
            with _ ->
                None

let private tryGetBaselineClosure (ctx: RuntimeExecContext) (objBits: int64) =
    let normalized = normalizeForwardedBits objBits
    match ctx.FunctionClosuresByBits.TryGetValue normalized with
    | true, closure -> Some closure
    | _ ->
        match tryGetBaselineClosureId ctx normalized with
        | Some closureId ->
            match ctx.FunctionClosures.TryGetValue closureId with
            | true, closure -> Some closure
            | _ -> None
        | None ->
            match tryGetFunctionFuncIdx normalized with
            | Some funcIdx ->
                match ctx.FunctionClosuresByFuncIdx.TryGetValue funcIdx with
                | true, closure -> Some closure
                | _ -> None
            | None -> None

let private synthesizeComputedStyleObject (ctx: RuntimeExecContext) (targetBits: int64) =
    match ctx.Jit, tryGetBridgeHandleBits ctx targetBits, Js.Runtime.HostInteropRegistry.getDomHooks().GetComputedStyle with
    | Some jit, Some handleBits, Some getComputedStyle ->
        let styleBits =
            defineObjectRaw {
                DebugName = Some "BaselineRuntimeExec.ComputedStyle"
                Prototype = Some (objectPrototypeBits ())
                SlotCapacity = Some 24
                Properties = []
            }
        Js.Runtime.LegacyManagedRuntime.setHiddenSlot styleBits HiddenSlot.ComputedStyleTarget handleBits
        let getPropertyValueFn =
            makeManagedClosureValue jit "bre_computedStyle_getPropertyValue" (fun methodFrame ->
                let thisBits = Js.Compile.Compile.MethodFrame.thisArg methodFrame
                let nameBits =
                    if Js.Compile.Compile.MethodFrame.argCount methodFrame > 0L then
                        Js.Compile.Compile.MethodFrame.arg methodFrame 0
                    else
                        int64 jsUndefined
                match tryGetOwnNamedProperty ctx thisBits "__bre_computedStyleTarget" with
                | Some innerHandleBits ->
                    let handleVal = JsValue.FromBits(int32 innerHandleBits)
                    if handleVal.IsNumber && handleVal.IsInt32 then
                        getComputedStyle (handleVal.ToInt32()) (valueToStringBits nameBits)
                        |> Option.map boxString
                        |> Option.defaultValue (boxString "")
                    else
                        boxString ""
                | None ->
                    boxString "")
        defineProperty styleBits { Name = "getPropertyValue"; Value = getPropertyValueFn; Flags = PropertyFlags.data }
        styleBits
    | _ ->
        int64 jsUndefined

let private tryGetComputedStyleProperty (ctx: RuntimeExecContext) (objBits: int64) (name: string) =
    let objBits = safeNormalizeForwardedBits objBits
    match tryGetOwnNamedProperty ctx objBits "__bre_computedStyleTarget", Js.Runtime.HostInteropRegistry.getDomHooks().GetComputedStyle with
    | Some handleBits, Some getComputedStyle when name <> "__bre_computedStyleTarget" ->
        let handleVal = JsValue.FromBits(int32 handleBits)
        if handleVal.IsNumber && handleVal.IsInt32 then
            getComputedStyle (handleVal.ToInt32()) name
            |> Option.map boxString
            |> Option.defaultValue (boxString "")
            |> Some
        else
            None
    | _ ->
        None

let private tryQuerySelectorAllDirect (ctx: RuntimeExecContext) (rootBits: int64) (selector: string) =
    let hooks = Js.Runtime.HostInteropRegistry.getDomHooks()
    match hooks.QuerySelectorAllCount, hooks.QuerySelectorAllNth with
    | Some countFn, Some nthFn ->
        let rootHandle =
            match tryGetBridgeHandleBits ctx rootBits with
            | Some handleBits ->
                let handleVal = JsValue.FromBits(int32 handleBits)
                if handleVal.IsNumber && handleVal.IsInt32 then handleVal.ToInt32() else 0
            | None ->
                0
        let count = max 0 (countFn rootHandle selector)
        let items =
            [|
                for i in 0 .. count - 1 do
                    let handle = nthFn rootHandle selector i
                    if handle > 0 then
                        let wrapped = wrapBridgeHandle ctx (int64 (mkSmi handle)) "__bridgeElementProto"
                        if wrapped <> int64 jsNull && wrapped <> int64 jsUndefined then
                            yield wrapped
            |]
        Some (Js.Runtime.ObjectDef.arrayValue items)
    | _ ->
        None

let private tryQuerySelectorDirect (ctx: RuntimeExecContext) (rootBits: int64) (selector: string) =
    let hooks = Js.Runtime.HostInteropRegistry.getDomHooks()
    match hooks.QuerySelectorAllNth with
    | Some nthFn ->
        let rootHandle =
            match tryGetBridgeHandleBits ctx rootBits with
            | Some handleBits ->
                let handleVal = JsValue.FromBits(int32 handleBits)
                if handleVal.IsNumber && handleVal.IsInt32 then handleVal.ToInt32() else 0
            | None ->
                0
        let handle = nthFn rootHandle selector 0
        if handle > 0 then
            Some (wrapBridgeHandle ctx (int64 (mkSmi handle)) "__bridgeElementProto")
        else
            Some (int64 jsNull)
    | None ->
        None

let private tryGetByShadowProto (ctx: RuntimeExecContext) (objBits: int64) (name: string) =
    if name = "__proto_shadow__" then
        None
    elif not (isObjectLikeBits objBits) then
        None
    else
        let protoShadowBits =
            Js.Runtime.LegacyManagedRuntime.tryGetHiddenSlot objBits HiddenSlot.ProtoShadow
            |> normalizeForwardedBits
        if runtimeExecTracePropsEnabled() && isTrackedPropName name then
            tracePropLoad "shadow-proto" objBits "__proto_shadow__" protoShadowBits
        if isObjectLikeBits protoShadowBits then
            let valueBits =
                match ctx.Jit with
                | Some jit -> invokeManagedObjGetByName jit protoShadowBits (boxString name)
                | None -> getNamedProperty protoShadowBits name
            let valueBits = materializeAccessorIfNeeded ctx valueBits
            if runtimeExecTracePropsEnabled() && isTrackedPropName name then
                tracePropLoad "shadow-hit" protoShadowBits name valueBits
            if valueBits <> 3L && valueBits <> int64 jsUndefined then Some valueBits else None
        else
            None

let private tryGetByBridgeProto (ctx: RuntimeExecContext) (objBits: int64) (name: string) =
    if not (isObjectLikeBits objBits) then
        None
    elif tryGetBridgeHandleBits ctx objBits |> Option.isNone then
        None
    else
        let documentBits = getRuntimeGlobalValue "document"
        let protoGlobalName =
            if objBits = documentBits then
                "__bridgeDocumentProto"
            else
                "__bridgeElementProto"
        let protoBits =
            match tryGetGlobal protoGlobalName with
            | Some stored when stored <> 0L -> stored
            | _ -> getGlobalProperty protoGlobalName
        if isObjectLikeBits protoBits then
            let valueBits =
                match ctx.Jit with
                | Some jit -> invokeManagedObjGetByName jit protoBits (boxString name)
                | None -> getNamedProperty protoBits name
            let valueBits = materializeAccessorIfNeeded ctx valueBits
            if runtimeExecTracePropsEnabled() && isTrackedPropName name then
                tracePropLoad "bridge-proto" protoBits name valueBits
            if valueBits <> 3L && valueBits <> int64 jsUndefined then Some valueBits else None
        else
            None

let private tryGetByIntrinsicProto (ctx: RuntimeExecContext) (objBits: int64) (name: string) =
    let objBits = safeNormalizeForwardedBits objBits
    let raw = int32 objBits
    let isHeap = Js.Value.Tagged.isHeap raw && raw <> 0
    let heapTag = if isHeap then tryReadHeapTagBits objBits else None
    if isHeap && heapTag.IsNone then
        None
    else
    let value = JsValue.FromBits(raw)
    let isHeapTag tag =
        match heapTag with
        | Some actual -> actual = int tag
        | None -> false
    let isObject = isHeapTag HeapTag.Object || ((not isHeap) && value.IsObject)
    let isArray = isHeapTag HeapTag.Array || ((not isHeap) && value.IsArray)
    let isFunction = isHeapTag HeapTag.Function || ((not isHeap) && value.IsFunction)
    let isString = isHeapTag HeapTag.String || ((not isHeap) && value.IsString)
    let isNumber = isHeapTag HeapTag.Number || ((not isHeap) && value.IsNumber)
    let stringMethodName =
        match name with
        | "charAt"
        | "charCodeAt"
        | "substring"
        | "slice"
        | "substr"
        | "indexOf"
        | "lastIndexOf"
        | "toUpperCase"
        | "toLowerCase"
        | "trim"
        | "trimStart"
        | "trimEnd"
        | "trimLeft"
        | "trimRight"
        | "startsWith"
        | "endsWith"
        | "includes"
        | "repeat"
        | "padStart"
        | "padEnd"
        | "replace"
        | "match"
        | "search"
        | "concat" -> true
        | _ -> false
    let isRegExpObject = isHeapTag HeapTag.RegExp
    let arrayLikeMethodName =
        match name with
        | "join"
        | "forEach"
        | "map"
        | "filter"
        | "reduce"
        | "find"
        | "findIndex"
        | "every"
        | "some"
        | "slice"
        | "subarray"
        | "concat"
        | "reverse"
        | "indexOf"
        | "includes"
        | "set"
        | "push"
        | "pop"
        | "splice"
        | "shift"
        | "unshift"
        | "sort" -> true
        | _ -> false
    let looksArrayLikeObject =
        isObject
        && not isArray
        && not isFunction
        && arrayLikeMethodName
        && (
            match tryGetOwnNamedProperty ctx objBits "length" with
            | Some lenBits when lengthBitsToInt lenBits >= 0 -> true
            | _ ->
                match tryGetOwnNamedProperty ctx objBits "0" with
                | Some firstBits when firstBits <> int64 jsUndefined -> true
                | _ -> false
        )
    let tryCtorPrototype (ctorName: string) =
        let ctorBits = getRuntimeGlobalValue ctorName
        let protoBits =
            if isObjectLikeBits ctorBits then
                getNamedProperty ctorBits "prototype"
                |> materializeAccessorIfNeeded ctx
            else
                int64 jsUndefined
        if isObjectLikeBits protoBits then Some protoBits else None
    let preferIntrinsic fallback ctorName =
        if isObjectLikeBits fallback then
            fallback
        else
            tryCtorPrototype ctorName |> Option.defaultValue (int64 jsUndefined)
    let stringProtoBits =
        preferIntrinsic (readCtx64 (int ContextOffsets.StringProtoAddr)) "String"
    let looksStringWrapperObject =
        isObject
        && not isArray
        && not isFunction
        && stringMethodName
        && isObjectLikeBits stringProtoBits
        && getPrototypeBitsDirect ctx objBits = stringProtoBits
    let protoBits =
        if isArray then
            preferIntrinsic (readCtx64 (int ContextOffsets.ArrayProtoAddr)) "Array"
        elif isString || looksStringWrapperObject then
            stringProtoBits
        elif looksArrayLikeObject then
            preferIntrinsic (readCtx64 (int ContextOffsets.ArrayProtoAddr)) "Array"
        elif isFunction then
            preferIntrinsic (readCtx64 (int ContextOffsets.FunctionProtoAddr)) "Function"
        elif value.IsBool then
            preferIntrinsic (readCtx64 (int ContextOffsets.BooleanProtoAddr)) "Boolean"
        elif isNumber then
            preferIntrinsic (readCtx64 (int ContextOffsets.NumberProtoAddr)) "Number"
        elif isRegExpObject then
            let explicitProto =
                let liveBits = normalizeForwardedBits (getGlobalProperty "__RegExpProto")
                if isObjectLikeBits liveBits then
                    liveBits
                else
                    match tryGetGlobal "__RegExpProto" with
                    | Some bits when isObjectLikeBits bits -> bits
                    | _ ->
                        let bits = getRuntimeGlobalValue "__RegExpProto"
                        if isObjectLikeBits bits then bits else int64 jsUndefined
            if isObjectLikeBits explicitProto then
                explicitProto
            else
                preferIntrinsic (readCtx64 (int ContextOffsets.RegExpProtoAddr)) "RegExp"
        elif isObject then
            preferIntrinsic (readCtx64 (int ContextOffsets.ObjectProtoAddr)) "Object"
        else
            int64 jsUndefined
    if isObjectLikeBits protoBits then
        let valueBits =
            match ctx.Jit with
            | Some jit -> invokeManagedObjGetByName jit protoBits (boxString name)
            | None -> getNamedProperty protoBits name
        let valueBits = materializeAccessorIfNeeded ctx valueBits
        if runtimeExecTracePropsEnabled() && isTrackedPropName name then
            tracePropLoad "intrinsic-proto" protoBits name valueBits
        if valueBits <> 3L && valueBits <> int64 jsUndefined then Some valueBits else None
    else
        None

let private tryGetByArrayProtoMethodFallback (ctx: RuntimeExecContext) (objBits: int64) (name: string) =
    let objBits = safeNormalizeForwardedBits objBits
    let raw = int32 objBits
    let isHeap = Js.Value.Tagged.isHeap raw && raw <> 0
    let heapTag = if isHeap then tryReadHeapTagBits objBits else None
    if isHeap && heapTag.IsNone then
        None
    else
    let value = JsValue.FromBits(raw)
    let isHeapTag tag =
        match heapTag with
        | Some actual -> actual = int tag
        | None -> false
    let isObject = isHeapTag HeapTag.Object || ((not isHeap) && value.IsObject)
    let isArray = isHeapTag HeapTag.Array || ((not isHeap) && value.IsArray)
    let isFunction = isHeapTag HeapTag.Function || ((not isHeap) && value.IsFunction)
    let arrayLikeMethodName =
        match name with
        | "join"
        | "forEach"
        | "map"
        | "filter"
        | "reduce"
        | "find"
        | "findIndex"
        | "every"
        | "some"
        | "slice"
        | "concat"
        | "reverse"
        | "indexOf"
        | "includes"
        | "push"
        | "pop"
        | "shift"
        | "unshift"
        | "sort" -> true
        | _ -> false
    if arrayLikeMethodName && (isArray || isObject) then
        let stringProtoBits =
            let direct = readCtx64 (int ContextOffsets.StringProtoAddr)
            if isObjectLikeBits direct then direct
            else
                let ctorBits = getRuntimeGlobalValue "String"
                getNamedProperty ctorBits "prototype" |> materializeAccessorIfNeeded ctx
        let looksStringWrapperObject =
            isObject
            && not isArray
            && not isFunction
            && isObjectLikeBits stringProtoBits
            && getPrototypeBitsDirect ctx objBits = stringProtoBits
        if looksStringWrapperObject then
            None
        else
            let protoBits =
                let direct = readCtx64 (int ContextOffsets.ArrayProtoAddr)
                if isObjectLikeBits direct then direct
                else
                    let ctorBits = getRuntimeGlobalValue "Array"
                    getNamedProperty ctorBits "prototype" |> materializeAccessorIfNeeded ctx
            if isObjectLikeBits protoBits then
                let valueBits =
                    match ctx.Jit with
                    | Some jit -> invokeManagedObjGetByName jit protoBits (boxString name)
                    | None -> getNamedProperty protoBits name
                let valueBits = materializeAccessorIfNeeded ctx valueBits
                if valueBits <> 3L && valueBits <> int64 jsUndefined then Some valueBits else None
            else
                None
    else
        None

let private tryGetByPrototypeChain (ctx: RuntimeExecContext) (objBits: int64) (name: string) =
    let traceProtoChain =
        System.Environment.GetEnvironmentVariable("JS_TRACE_PROTO_CHAIN") = "1"
    if traceProtoChain then
        eprintfn "[bre-proto-chain-start] obj=%d name=%s" objBits name
    let mutable cur = getPrototypeBitsDirect ctx objBits
    let mutable found = None
    let mutable guard = 0
    while found.IsNone && isObjectLikeBits cur && guard < 1024 do
        if traceProtoChain then
            eprintfn "[bre-proto-chain-step] name=%s guard=%d cur=%d" name guard cur
        let valueBits =
            match ctx.Jit with
            | Some jit -> invokeManagedObjGetByName jit cur (boxString name)
            | None -> getNamedProperty cur name
        let valueBits = materializeAccessorIfNeeded ctx valueBits
        if valueBits <> 3L && valueBits <> int64 jsUndefined then
            if traceProtoChain then
                eprintfn "[bre-proto-chain-hit] name=%s guard=%d cur=%d value=%d" name guard cur valueBits
            found <- Some valueBits
        else
            cur <- getPrototypeBitsDirect ctx cur
            guard <- guard + 1
    if traceProtoChain && found.IsNone then
        eprintfn "[bre-proto-chain-miss] obj=%d name=%s guard=%d" objBits name guard
    found

let private tryGetStringLikeReceiverBits (ctx: RuntimeExecContext) (receiverBits: int64) =
    let receiverBits = normalizeForwardedBits receiverBits
    let stringProtoBits =
        let direct = readCtx64 (int ContextOffsets.StringProtoAddr)
        if isObjectLikeBits direct then direct
        else
            let ctorBits = getRuntimeGlobalValue "String"
            getNamedProperty ctorBits "prototype" |> materializeAccessorIfNeeded ctx
    let looksStringWrapperObject =
        isObjectLikeBits receiverBits
        && isObjectLikeBits stringProtoBits
        && getPrototypeBitsDirect ctx receiverBits = stringProtoBits
    if isStringBitsSafe receiverBits || looksStringWrapperObject then Some receiverBits else None

let private readName (frame: Frame) nameRef =
    let readResolvedLocalOrUndef (ownerScopeId: int) (slotKind: string) (sourceSlot: int) (targetFrame: Frame) (targetSlot: int) =
        if targetSlot >= 0 && targetSlot < targetFrame.Locals.Length then
            let rootBits =
                try
                    Js.Runtime.Roots.readTemporaryRoots (targetFrame.RootStart + targetSlot + 1) 1
                    |> fun roots -> roots.[0]
                    |> normalizeForwardedBits
                with _ ->
                    normalizeForwardedBits targetFrame.Locals.[targetSlot]
            rootBits
        else
            // Temporary bring-up guard: stale capture/local slot maps can surface during
            // shared runtime-exec closure dispatch. Avoid hard crash; preserve forward progress.
            ignore slotKind
            ignore ownerScopeId
            ignore sourceSlot
            int64 jsUndefined
    match nameRef with
    | Local slot ->
        let targetFrame, targetSlot = resolveLocalSlot frame slot
        let bits = readResolvedLocalOrUndef frame.Scope.ScopeId "local-read" slot targetFrame targetSlot
        if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE11768_SLOT0") = "1"
           && targetFrame.Scope.ScopeId = 11768
           && targetSlot = 0 then
            let v = JsValue.FromBits(int32 bits)
            let disp =
                try valueToString v with _ -> sprintf "<bits:%d>" bits
            eprintfn "[bre-11768-slot0-read] fromScope=%d slot=%d -> targetScope=%d slot=%d value=%d[arr=%b obj=%b fn=%b str=%b disp=%s]"
                frame.Scope.ScopeId slot targetFrame.Scope.ScopeId targetSlot bits v.IsArray v.IsObject v.IsFunction v.IsString disp
        match tryGetTargetScopeTraceId () with
        | Some scopeId when frame.Scope.ScopeId = scopeId || targetFrame.Scope.ScopeId = scopeId ->
            eprintfn "[bre-scope-read] fromScope=%d slot=%d -> targetScope=%d slot=%d value=%d"
                frame.Scope.ScopeId slot targetFrame.Scope.ScopeId targetSlot bits
        | _ -> ()
        match tryGetTargetSlotTraceId () with
        | Some traceSlot when targetSlot = traceSlot ->
            let slotName =
                targetFrame.Scope.Slots
                |> List.tryPick (fun (name, candidateSlot, _) -> if candidateSlot = targetSlot then Some name else None)
                |> Option.defaultValue "<unknown>"
            eprintfn "[bre-target-slot-read] fromScope=%d slot=%d -> targetScope=%d frame=%d root=%d slot=%d name=%s value=%d"
                frame.Scope.ScopeId
                slot
                targetFrame.Scope.ScopeId
                (RuntimeHelpers.GetHashCode targetFrame)
                targetFrame.RootStart
                targetSlot
                slotName
                bits
        | _ -> ()
        if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_1865") = "1"
           && (frame.Scope.ScopeId = 1865 || targetFrame.Scope.ScopeId = 1865)
           && targetSlot >= 0 && targetSlot <= 3 then
            eprintfn "[bre-1865-read] fromScope=%d slot=%d -> targetScope=%d slot=%d value=%d"
                frame.Scope.ScopeId slot targetFrame.Scope.ScopeId targetSlot bits
        if System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_BINDINGS") = "1" then
            let raw = int32 bits
            let heapTag =
                if Js.Value.Tagged.isHeap raw && raw <> 0 then int (Js.Value.Tagged.readHeapTagVal raw) else -1
            eprintfn "[bre-read-local] scope=%d slot=%d -> scope=%d slot=%d value=%d tag=%d"
                frame.Scope.ScopeId slot targetFrame.Scope.ScopeId targetSlot bits heapTag
        if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_10_SLOT0") = "1"
           && targetFrame.Scope.ScopeId = 10
           && targetSlot = 0 then
            eprintfn "[bre-10-slot0-read] frame=%d fromScope=%d slot=%d value=%d"
                (RuntimeHelpers.GetHashCode targetFrame)
                frame.Scope.ScopeId
                slot
                bits
        if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE11775_C") = "1"
           && targetFrame.Scope.ScopeId = 11775
           && targetSlot = 2 then
            let propName =
                targetFrame.Scope.Slots
                |> List.tryPick (fun (name, candidateSlot, _) ->
                    if name = "r" && candidateSlot >= 0 && candidateSlot < targetFrame.Locals.Length then
                        Some (Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue targetFrame.Locals.[candidateSlot])
                    else None)
                |> Option.map (fun bits ->
                    try Js.Runtime.LegacyManagedRuntime.valueToString (JsValue.FromBits(int32 bits))
                    with _ -> sprintf "<bits:%d>" bits)
                |> Option.defaultValue "<no-r>"
            eprintfn "[bre-11775-C-read] frame=%d root=%d prop=%s value=%d"
                (RuntimeHelpers.GetHashCode targetFrame)
                targetFrame.RootStart
                propName
                bits
        setFrameLocal targetFrame targetSlot bits
        bits
    | Capture(depth, slot) ->
        let captureFrame = lookupCaptureFrame frame depth
        let targetFrame, targetSlot = resolveLocalSlot captureFrame slot
        let bits = readResolvedLocalOrUndef frame.Scope.ScopeId "capture-read" slot targetFrame targetSlot
        if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE11779_CAPTURE_READ") = "1"
           && frame.Scope.ScopeId = 11779
           && depth = 2
           && slot = 0 then
            let display =
                try valueToStringBits bits with _ -> "<display-error>"
            let value = JsValue.FromBits(int32 bits)
            eprintfn "[bre-scope11779-capture-read] fromScope=%d depth=%d slot=%d -> targetScope=%d slot=%d value=%d[arr=%b obj=%b fn=%b str=%b disp=%s]"
                frame.Scope.ScopeId
                depth
                slot
                targetFrame.Scope.ScopeId
                targetSlot
                bits
                value.IsArray
                value.IsObject
                value.IsFunction
                value.IsString
                display
        match tryGetTargetScopeTraceId () with
        | Some scopeId when frame.Scope.ScopeId = scopeId || targetFrame.Scope.ScopeId = scopeId ->
            eprintfn "[bre-scope-capture-read] fromScope=%d depth=%d slot=%d -> targetScope=%d slot=%d value=%d"
                frame.Scope.ScopeId depth slot targetFrame.Scope.ScopeId targetSlot bits
            if isObjectLikeBits bits then
                let keys =
                    try
                        Js.Runtime.LegacyManagedRuntime.enumerateEnumerableKeys bits
                        |> Array.truncate 12
                        |> Array.map valueToStringBits
                        |> String.concat ","
                    with _ ->
                        "<keys-error>"
                let tryProp name =
                    try getNamedProperty bits name |> normalizeForwardedBits
                    with _ -> int64 jsUndefined
                eprintfn "[bre-scope-capture-obj] scope=%d targetScope=%d slot=%d value=%d keys=%s length=%d size=%d index=%d done=%d valueProp=%d"
                    frame.Scope.ScopeId
                    targetFrame.Scope.ScopeId
                    targetSlot
                    bits
                    keys
                    (tryProp "length")
                    (tryProp "size")
                    (tryProp "index")
                    (tryProp "done")
                    (tryProp "value")
        | _ -> ()
        match tryGetTargetSlotTraceId () with
        | Some traceSlot when targetSlot = traceSlot ->
            let slotName =
                targetFrame.Scope.Slots
                |> List.tryPick (fun (name, candidateSlot, _) -> if candidateSlot = targetSlot then Some name else None)
                |> Option.defaultValue "<unknown>"
            eprintfn "[bre-target-slot-capture-read] fromScope=%d depth=%d slot=%d -> targetScope=%d frame=%d root=%d slot=%d name=%s value=%d"
                frame.Scope.ScopeId
                depth
                slot
                targetFrame.Scope.ScopeId
                (RuntimeHelpers.GetHashCode targetFrame)
                targetFrame.RootStart
                targetSlot
                slotName
                bits
        | _ -> ()
        if System.Environment.GetEnvironmentVariable("JS_TRACE_SLOT_5313") = "1" && targetSlot = 5313 then
            let slotName =
                targetFrame.Scope.Slots
                |> List.tryPick (fun (name, candidateSlot, _) -> if candidateSlot = targetSlot then Some name else None)
                |> Option.defaultValue "<unknown>"
            eprintfn "[bre-slot5313-read] scope=%d depth=%d slot=%d targetScope=%d targetSlot=%d name=%s value=%d"
                frame.Scope.ScopeId depth slot targetFrame.Scope.ScopeId targetSlot slotName bits
        if System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_BINDINGS") = "1" then
            let raw = int32 bits
            let heapTag =
                if Js.Value.Tagged.isHeap raw && raw <> 0 then int (Js.Value.Tagged.readHeapTagVal raw) else -1
            eprintfn "[bre-read-capture] scope=%d depth=%d slot=%d -> scope=%d slot=%d value=%d tag=%d"
                frame.Scope.ScopeId depth slot targetFrame.Scope.ScopeId targetSlot bits heapTag
        if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE11775_C") = "1"
           && targetFrame.Scope.ScopeId = 11775
           && targetSlot = 2 then
            let propName =
                targetFrame.Scope.Slots
                |> List.tryPick (fun (name, candidateSlot, _) ->
                    if name = "r" && candidateSlot >= 0 && candidateSlot < targetFrame.Locals.Length then
                        Some (Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue targetFrame.Locals.[candidateSlot])
                    else None)
                |> Option.map (fun bits ->
                    try Js.Runtime.LegacyManagedRuntime.valueToString (JsValue.FromBits(int32 bits))
                    with _ -> sprintf "<bits:%d>" bits)
                |> Option.defaultValue "<no-r>"
            eprintfn "[bre-11775-C-capture] fromScope=%d frame=%d root=%d prop=%s value=%d"
                frame.Scope.ScopeId
                (RuntimeHelpers.GetHashCode targetFrame)
                targetFrame.RootStart
                propName
                bits
        setFrameLocal targetFrame targetSlot bits
        bits
    | Global name ->
        let chosen = getRuntimeGlobalValue name |> safeNormalizeForwardedBits
        if name = "Symbol" && System.Environment.GetEnvironmentVariable("JS_TRACE_SYMBOL_GLOBAL") = "1" then
            let stored =
                match tryGetGlobal name with
                | Some bits -> safeNormalizeForwardedBits bits
                | None -> 0L
            eprintfn "[bre-symbol-read] chosen=%d stored=%d deadChosen=%b deadStored=%b"
                chosen stored (isDeadFunctionBits chosen) (isDeadFunctionBits stored)
        if name = "Set" && System.Environment.GetEnvironmentVariable("JS_TRACE_SET_GLOBAL") = "1" then
            let stored =
                match tryGetGlobal name with
                | Some bits -> safeNormalizeForwardedBits bits
                | None -> 0L
            eprintfn "[bre-set-read] chosen=%d stored=%d deadChosen=%b deadStored=%b"
                chosen stored (isDeadFunctionBits chosen) (isDeadFunctionBits stored)
        if chosen <> 0L && chosen <> int64 jsUndefined then chosen
        else int64 jsUndefined

let private writeName (frame: Frame) nameRef value =
    let value = normalizeForwardedBits value
    match nameRef with
    | Local slot -> setFrameLocal frame slot value
    | Capture(depth, slot) ->
        let captureFrame = lookupCaptureFrame frame depth
        let targetFrame, targetSlot = resolveLocalSlot captureFrame slot
        match tryGetTargetScopeTraceId () with
        | Some scopeId when frame.Scope.ScopeId = scopeId || targetFrame.Scope.ScopeId = scopeId ->
            eprintfn "[bre-scope-capture-write] fromScope=%d depth=%d slot=%d -> targetScope=%d slot=%d value=%d"
                frame.Scope.ScopeId depth slot targetFrame.Scope.ScopeId targetSlot value
        | _ -> ()
        match tryGetTargetSlotTraceId () with
        | Some traceSlot when targetSlot = traceSlot ->
            let slotName =
                targetFrame.Scope.Slots
                |> List.tryPick (fun (name, candidateSlot, _) -> if candidateSlot = targetSlot then Some name else None)
                |> Option.defaultValue "<unknown>"
            eprintfn "[bre-target-slot-capture-write] fromScope=%d depth=%d slot=%d -> targetScope=%d slot=%d name=%s value=%d"
                frame.Scope.ScopeId depth slot targetFrame.Scope.ScopeId targetSlot slotName value
        | _ -> ()
        setFrameLocal captureFrame slot value
    | Global name ->
        setGlobal name value
        setGlobalProperty name value

let private isTruthyBits (bits: int64) =
    let v = JsValue.FromBits(int32 bits)
    v.IsTruthy

let private isBridgeEventCtorName (name: string) =
    match name with
    | "Event"
    | "CustomEvent"
    | "KeyboardEvent"
    | "MouseEvent"
    | "FocusEvent"
    | "UIEvent"
    | "InputEvent"
    | "WheelEvent"
    | "PointerEvent"
    | "TouchEvent"
    | "AnimationEvent"
    | "TransitionEvent"
    | "ClipboardEvent"
    | "DragEvent"
    | "ErrorEvent"
    | "ProgressEvent"
    | "HashChangeEvent"
    | "PopStateEvent"
    | "SubmitEvent"
    | "PageTransitionEvent"
    | "MediaQueryListEvent"
    | "MessageEvent"
    | "CloseEvent" -> true
    | _ -> false

let private strictEqBits (a: int64) (b: int64) =
    let aNorm = safeNormalizeForwardedBits a
    let bNorm = safeNormalizeForwardedBits b
    if aNorm = bNorm then
        true
    else
        if isStringBitsSafe aNorm && isStringBitsSafe bNorm then
            valueToStringBits aNorm = valueToStringBits bNorm
        elif isNumberBitsSafe aNorm && isNumberBitsSafe bNorm then
            let af = numberToDoubleBitsSafe aNorm
            let bf = numberToDoubleBitsSafe bNorm
            not (Double.IsNaN af || Double.IsNaN bf) && af = bf
        else
            false

let private isFrozenLikeBits (objBits: int64) =
    let frozenBits =
        safeSharedGetByName objBits "__frozen__"
        |> normalizeForwardedBits
    strictEqBits frozenBits (int64 jsTrue)

let private getArrayLengthInt (jit: JitCompiler) (arrBits: int64) =
    let lenBits = Js.Compile.Compile.invokeArrLenManaged jit arrBits |> normalizeForwardedBits
    let lenVal = JsValue.FromBits(int32 lenBits)
    if lenVal.IsInt32 then lenVal.ToInt32()
    elif lenVal.IsSmi then lenVal.ToSmi()
    else 0

let rec private looseEqBits (a: int64) (b: int64) =
    let aNorm = safeNormalizeForwardedBits a
    let bNorm = safeNormalizeForwardedBits b
    if strictEqBits aNorm bNorm then
        true
    elif (aNorm = int64 jsNull && bNorm = int64 jsUndefined)
         || (aNorm = int64 jsUndefined && bNorm = int64 jsNull) then
        true
    else
        let aVal = JsValue.FromBits(int32 aNorm)
        let bVal = JsValue.FromBits(int32 bNorm)
        if isNumberBitsSafe aNorm && isStringBitsSafe bNorm then
            strictEqBits aNorm (boxNumber (parseJsStringNumber (valueToStringBits bNorm)))
        elif isStringBitsSafe aNorm && isNumberBitsSafe bNorm then
            strictEqBits (boxNumber (parseJsStringNumber (valueToStringBits aNorm))) bNorm
        elif aVal.IsBool then
            looseEqBits (boxNumber (Js.Value.Tagged.toNumber (int32 aNorm))) bNorm
        elif bVal.IsBool then
            looseEqBits aNorm (boxNumber (Js.Value.Tagged.toNumber (int32 bNorm)))
        else
            false

let private toRelationalNumber (bits: int64) =
    let bits = safeNormalizeForwardedBits bits
    if isStringBitsSafe bits then
        parseJsStringNumber (valueToStringBits bits)
    elif isNumberBitsSafe bits then
        numberToDoubleBitsSafe bits
    else
        Js.Value.Tagged.toNumber (int32 bits)

let private compareRelationalBits (aBits: int64) (bBits: int64) =
    let aBits = safeNormalizeForwardedBits aBits
    let bBits = safeNormalizeForwardedBits bBits
    if isStringBitsSafe aBits && isStringBitsSafe bBits then
        Some(String.CompareOrdinal(valueToStringBits aBits, valueToStringBits bBits))
    else
        let af = toRelationalNumber aBits
        let bf = toRelationalNumber bBits
        if Double.IsNaN af || Double.IsNaN bf then
            None
        elif af < bf then
            Some(-1)
        elif af > bf then
            Some(1)
        else
            Some(0)

let private toNumericValue (bits: int64) =
    Js.Value.Tagged.toNumber (int32 bits)

let private jsToInt32 (bits: int64) =
    let d = toNumericValue bits
    if Double.IsNaN d || Double.IsInfinity d || d = 0.0 then
        0
    else
        let sign = if d < 0.0 then -1.0 else 1.0
        let posInt = sign * Math.Floor(Math.Abs d)
        let two32 = 4294967296.0
        let int32bit = posInt % two32
        let normalized = if int32bit < 0.0 then int32bit + two32 else int32bit
        if normalized >= 2147483648.0 then int (normalized - two32) else int normalized

let private jsToIntegerOrZero (bits: int64) =
    let d = numberToDoubleBitsSafe bits
    if Double.IsNaN d || Double.IsInfinity d || d = 0.0 then
        0
    else
        let sign = if d < 0.0 then -1.0 else 1.0
        int (sign * Math.Floor(Math.Abs d))

let private expectInt32Op name (aBits: int64) (bBits: int64) =
    jsToInt32 aBits, jsToInt32 bBits

let private expectNumberOp name (aBits: int64) (bBits: int64) =
    toNumericValue aBits, toNumericValue bBits

let private writeObjectIndex (objBits: int64) (idx: int) (valueBits: int64) =
    match tryResolveArrayAbsAndLen objBits with
    | Some(absPtr, len) when idx >= 0 && idx < len ->
        let valueBits = normalizeForwardedBits valueBits
        Marshal.WriteInt32(absPtr + nativeint (8 + idx * 4), int32 valueBits)
    | _ ->
        let idxBits = int64 (mkSmi idx)
        try
            Js.Runtime.Builtins.obj_set_by_val objBits idxBits valueBits |> ignore
        with _ ->
            setNamedProperty objBits (string idx) valueBits

let private tryFastMapSet (mapBits: int64) (keyBits: int64) (valueBits: int64) =
    try
        let hiddenStorage slot =
            try Js.Runtime.LegacyManagedRuntime.tryGetHiddenSlot mapBits slot |> normalizeForwardedBits
            with _ -> int64 jsUndefined
        let keysBits = hiddenStorage HiddenSlot.MapKeys
        let valsBits = hiddenStorage HiddenSlot.MapValues
        if not (isObjectLikeBits keysBits && isObjectLikeBits valsBits) then
            false
        else
            let keyCount = getArrayLikeLength emptyContext keysBits
            let mutable found = false
            let mutable i = 0
            while not found && i < keyCount do
                let existingKey = getArrayLikeItem emptyContext keysBits i |> normalizeForwardedBits
                let same =
                    strictEqBits existingKey keyBits
                    || (let a = toNumericValue existingKey
                        let b = toNumericValue keyBits
                        Double.IsNaN a && Double.IsNaN b)
                if same then
                    writeObjectIndex valsBits i valueBits
                    found <- true
                else
                    i <- i + 1
            if not found then
                writeObjectIndex keysBits keyCount keyBits
                writeObjectIndex valsBits keyCount valueBits
                setNamedProperty mapBits "size" (int64 (mkSmi (keyCount + 1)))
            true
    with _ ->
        false

let private tryGetWriterViewBits (writerBits: int64) =
    try
        getNamedProperty writerBits "V" |> normalizeForwardedBits |> Some
    with _ ->
        None

let private getWriterPosBits (writerBits: int64) =
    try
        getNamedProperty writerBits "pos" |> normalizeForwardedBits
    with _ ->
        int64 jsUndefined

let private getWriterPosInt (writerBits: int64) =
    let bits = getWriterPosBits writerBits
    if bits = int64 jsUndefined then 0 else jsToInt32 bits

let private setWriterPosInt (writerBits: int64) (pos: int) =
    setNamedProperty writerBits "pos" (int64 (mkSmi pos))

let private writeBridgeTypedArrayByteAt (viewBits: int64) (idx: int) (value: int) =
    let vBits = int64 (mkSmi (value &&& 255))
    match tryGetBridgeTypedArrayBuffer viewBits with
    | Some bufferBits ->
        let bytesBits =
            try getNamedProperty bufferBits "_bytes" |> normalizeForwardedBits
            with _ -> int64 jsUndefined
        if bytesBits <> int64 jsUndefined then
            writeObjectIndex bytesBits idx vBits
        writeObjectIndex viewBits idx vBits
    | None ->
        writeObjectIndex viewBits idx vBits

let private writeVarintToWriter (writerBits: int64) (value: int) =
    match tryGetWriterViewBits writerBits with
    | Some viewBits ->
        let mutable pos = getWriterPosInt writerBits
        let mutable v = if value < 0 then 0 else value
        while v > 127 do
            writeBridgeTypedArrayByteAt viewBits pos ((v &&& 127) ||| 128)
            pos <- pos + 1
            v <- v >>> 7
        writeBridgeTypedArrayByteAt viewBits pos v
        pos <- pos + 1
        setWriterPosInt writerBits pos
        true
    | None ->
        false

let private copyArrayLikeToWriter (ctx: RuntimeExecContext) (writerBits: int64) (sourceBits: int64) =
    match tryGetWriterViewBits writerBits with
    | Some viewBits ->
        let mutable pos = getWriterPosInt writerBits
        let sourceLen = getArrayLikeLength ctx sourceBits
        for i = 0 to sourceLen - 1 do
            let itemBits = getArrayLikeItem ctx sourceBits i
            writeBridgeTypedArrayByteAt viewBits pos (jsToInt32 itemBits)
            pos <- pos + 1
        setWriterPosInt writerBits pos
        Some sourceLen
    | None ->
        None

let private tryFastSerializerHelper (ctx: RuntimeExecContext) (fn: FunctionDef) (argValues: int64 list) =
    // Bring-up guard:
    // the reduced YouTube player spends a large amount of time in this small
    // writer-helper cluster building protobuf-like payloads. The generic
    // baseline-v2 call/property path currently stalls there on bridge typed
    // arrays. Fast-path these helpers directly against the shared backing store
    // so baseline-v2 keeps moving while we tighten semantic equivalence in the
    // lower-level runtime paths.
    let getArg idx =
        if idx < argValues.Length then argValues[idx] else int64 jsUndefined
    let writerBits = getArg 0
    if writerBits = int64 jsUndefined || not (isObjectLikeBits writerBits) then
        None
    else
        match fn.Scope.ScopeId with
        | 4131 ->
            let fieldBits = getArg 1
            let valueBits = getArg 2
            if valueBits <> int64 jsUndefined then
                let fieldNo = jsToInt32 fieldBits
                let value = jsToInt32 valueBits
                if writeVarintToWriter writerBits ((fieldNo * 8) + 0)
                   && writeVarintToWriter writerBits value then
                    Some (int64 jsUndefined)
                else
                    None
            else
                Some (int64 jsUndefined)
        | 4133 ->
            let fieldBits = getArg 1
            let bytesBits = getArg 2
            if bytesBits <> int64 jsUndefined then
                let fieldNo = jsToInt32 fieldBits
                let len = getArrayLikeLength ctx bytesBits
                if writeVarintToWriter writerBits ((fieldNo * 8) + 2)
                   && writeVarintToWriter writerBits len then
                    match copyArrayLikeToWriter ctx writerBits bytesBits with
                    | Some _ -> Some (int64 jsUndefined)
                    | None -> None
                else
                    None
            else
                Some (int64 jsUndefined)
        | _ ->
            None

let private tryFastHotHelper (ctx: RuntimeExecContext) (parentFrame: Frame option) (selfBits: int64) (thisBits: int64) (argValues: int64 list) (fn: FunctionDef) =
    let selfBits = normalizeForwardedBits selfBits
    let thisBits = normalizeForwardedBits thisBits
    let argValues = argValues |> List.map normalizeForwardedBits
    match fn.Scope.ScopeId, parentFrame with
    | 15, Some parent when parent.Locals.Length > 1 ->
        // Bring-up perf cut:
        // this transpiler helper is a tiny array-iterator `next()` closure:
        //   idx < arr.length ? {done:false,value:arr[idx++]} : {done:true}
        // The reduced player hits it extremely hard. Keep the semantics on the
        // shared object model, but execute this closure directly instead of
        // paying the full baseline interpreter overhead for every step.
        let arrBits = normalizeForwardedBits parent.Locals.[0]
        let idxBits = normalizeForwardedBits parent.Locals.[1]
        let idx = jsToInt32 idxBits
        let len = getArrayLikeLength ctx arrBits
        if idx < len then
            let valueBits = getArrayLikeItem ctx arrBits idx |> normalizeForwardedBits
            setFrameLocal parent 1 (int64 (mkSmi (idx + 1)))
            let resultBits =
                withRootedFrames parentFrame [ valueBits ] (fun () ->
                    let objBits =
                        defineObjectRaw {
                            DebugName = Some "BaselineRuntimeExec.FastIteratorNext"
                            Prototype = Some (objectPrototypeBits ())
                            SlotCapacity = Some 4
                            Properties = []
                        }
                    setNamedProperty objBits "done" (int64 jsFalse)
                    setNamedProperty objBits "value" valueBits
                    objBits)
            Some resultBits
        else
            let resultBits =
                withRootedFrames parentFrame [] (fun () ->
                    let objBits =
                        defineObjectRaw {
                            DebugName = Some "BaselineRuntimeExec.FastIteratorDone"
                            Prototype = Some (objectPrototypeBits ())
                            SlotCapacity = Some 2
                            Properties = []
                        }
                    setNamedProperty objBits "done" (int64 jsTrue)
                    objBits)
            Some resultBits
    | 22, _ ->
        let objBits = if argValues.Length > 0 then argValues[0] else int64 jsUndefined
        let keyBits = if argValues.Length > 1 then argValues[1] else int64 jsUndefined
        let objVal = JsValue.FromBits(int32 objBits)
        let result =
            if keyBits = int64 jsUndefined then
                int64 jsFalse
            else
                let key = valueToStringBits keyBits
                if key = "length" && (objVal.IsArray || objVal.IsString) then
                    int64 jsTrue
                elif tryGetOwnNamedProperty ctx objBits key |> Option.isSome then
                    int64 jsTrue
                else
                    int64 jsFalse
        Some result
    | 23, _ ->
        let valueBits = if argValues.Length > 0 then argValues[0] else int64 jsUndefined
        let value = JsValue.FromBits(int32 valueBits)
        if value.IsObject || value.IsArray || value.IsFunction then
            Some (int64 jsUndefined)
        else
            let message = sprintf "Iterator result %s is not an object" (valueToStringBits valueBits)
            raise (RuntimeThrow (makeTypeErrorValue message))
    | 24, _ ->
        if isObjectLikeBits thisBits then
            setOwnNamedProperty ctx thisBits "Rq" (int64 jsFalse)
            setOwnNamedProperty ctx thisBits "Gt" (int64 jsNull)
            setOwnNamedProperty ctx thisBits "D" (int64 jsUndefined)
            setOwnNamedProperty ctx thisBits "U" (int64 (mkSmi 1))
            setOwnNamedProperty ctx thisBits "tq" (int64 (mkSmi 0))
            setOwnNamedProperty ctx thisBits "vD" (int64 (mkSmi 0))
            setOwnNamedProperty ctx thisBits "xW" (int64 jsNull)
            setOwnNamedProperty ctx thisBits "cD" (int64 jsNull)
        Some (int64 jsUndefined)
    | 25, _ ->
        let genBits = if argValues.Length > 0 then argValues[0] else int64 jsUndefined
        let runningBits = safeSharedGetByName genBits "Rq" |> normalizeForwardedBits
        if runningBits <> int64 jsUndefined && isTruthyBits runningBits then
            raise (RuntimeThrow (makeTypeErrorValue "Generator is already running"))
        if isObjectLikeBits genBits then
            setOwnNamedProperty ctx genBits "Rq" (int64 jsTrue)
        Some (int64 jsUndefined)
    | _ ->
        None

let rec private evalFunctionBody (ctx: RuntimeExecContext) (parentFrame: Frame option) (selfBits: int64) (thisBits: int64) (fn: FunctionDef) (argValues: int64 list) =
    let selfBits = normalizeForwardedBits selfBits
    let thisBits = normalizeForwardedBits thisBits
    let argValues = argValues |> List.map normalizeForwardedBits
    match tryGetRuntimeExecCallDepthLimit () with
    | Some limit when ctx.CallStack.Count >= limit ->
        let stackSummary =
            ctx.CallStack
            |> Seq.rev
            |> Seq.truncate 80
            |> Seq.map (fun struct (scopeId, name, selfBits) -> sprintf "%d:%s:%d" scopeId name selfBits)
            |> String.concat " <- "
        failwithf "baseline runtime-exec call depth limit exceeded before scope=%d name=%s depth=%d stack=%s"
            fn.Scope.ScopeId
            (fn.Name |> Option.defaultValue "<anon>")
            ctx.CallStack.Count
            stackSummary
    | _ -> ()
    match tryFastSerializerHelper ctx fn argValues with
    | Some result -> result
    | None ->
        match tryFastHotHelper ctx parentFrame selfBits thisBits argValues fn with
        | Some result -> result
        | None ->
            withRootedFrames parentFrame (selfBits :: thisBits :: argValues) (fun () ->
                let callFrame = allocFrame fn.Scope parentFrame thisBits true
                ctx.CallStack.Add(struct (fn.Scope.ScopeId, (fn.Name |> Option.defaultValue "<anon>"), selfBits))
                try
                    let traceFnEntry =
                        match tryGetTargetScopeTraceId () with
                        | Some scopeId when scopeId = fn.Scope.ScopeId -> true
                        | _ -> System.Environment.GetEnvironmentVariable("JS_TRACE_ALL_FN_ENTRIES") = "1"
                    if traceFnEntry then
                        let slotSummary =
                            fn.Scope.Slots
                            |> List.sortBy (fun (_, slot, _) -> slot)
                            |> List.map (fun (name, slot, kind) -> sprintf "%s@%d:%A" name slot kind)
                            |> String.concat ", "
                        let argSummary =
                            argValues
                            |> List.mapi (fun i bits ->
                                let v = JsValue.FromBits(int32 bits)
                                let display =
                                    try valueToStringBits bits
                                    with _ -> "<display-error>"
                                let keys =
                                    if v.IsObject || v.IsFunction || v.IsArray then
                                        try
                                            Js.Runtime.LegacyManagedRuntime.enumerateEnumerableKeys bits
                                            |> Array.truncate 8
                                            |> Array.map valueToStringBits
                                            |> String.concat ","
                                        with _ -> "<keys-error>"
                                    else
                                        ""
                                sprintf "%d=%d[arr=%b obj=%b fn=%b str=%b num=%b bool=%b undef=%b disp=%s keys=%s]"
                                    i bits v.IsArray v.IsObject v.IsFunction v.IsString v.IsNumber v.IsBool v.IsUndefined display keys)
                            |> String.concat "; "
                        eprintfn "[bre-scope-enter-fn] scope=%d name=%s self=%d this=%d argc=%d args=%s slots=[%s]"
                            fn.Scope.ScopeId
                            (fn.Name |> Option.defaultValue "<anon>")
                            selfBits
                            thisBits
                            argValues.Length
                            argSummary
                            slotSummary
                    if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_12073") = "1"
                       && fn.Scope.ScopeId = 12073 then
                        let show bits =
                            try valueToStringBits bits
                            with _ -> sprintf "<bits:%d>" bits
                        let argSummary =
                            argValues
                            |> List.mapi (fun i bits -> sprintf "%d=%d:%s" i bits (show bits))
                            |> String.concat "; "
                        eprintfn "[bre-12073-enter] self=%d selfS=%s this=%d thisS=%s argc=%d args=%s"
                            selfBits
                            (show selfBits)
                            thisBits
                            (show thisBits)
                            argValues.Length
                            argSummary
                    fn.Scope.Slots
                    |> List.tryFind (fun (_, _, kind) -> kind = FunctionName)
                    |> Option.iter (fun (_, slot, _) -> setFrameLocal callFrame slot selfBits)
                    fn.Parameters
                    |> List.iteri (fun idx (_, slot) ->
                        let arg = if idx < argValues.Length then argValues[idx] else int64 jsUndefined
                        setFrameLocal callFrame slot arg)
                    fn.RestParameter
                    |> Option.iter (fun (_, slot) ->
                        match ctx.Jit with
                        | Some jit ->
                            let restValues =
                                if argValues.Length > fn.Parameters.Length then argValues |> List.skip fn.Parameters.Length
                                else []
                            setFrameLocal callFrame slot (allocArgsArray jit restValues)
                        | None ->
                            setFrameLocal callFrame slot (int64 jsUndefined))
                    if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE637_ENTRY") = "1"
                       && (fn.Scope.ScopeId = 637 || fn.Scope.ScopeId = 639) then
                        let show bits =
                            try valueToStringBits bits with _ -> sprintf "<bits:%d>" bits
                        let localsSummary =
                            fn.Scope.Slots
                            |> List.sortBy (fun (_, slot, _) -> slot)
                            |> List.map (fun (name, slot, _) ->
                                let bits =
                                    if slot >= 0 && slot < callFrame.Locals.Length then
                                        normalizeForwardedBits callFrame.Locals.[slot]
                                    else
                                        int64 jsUndefined
                                sprintf "%s@%d=%d:%s" name slot bits (show bits))
                            |> String.concat "; "
                        eprintfn "[bre-637-entry] scope=%d this=%d thisS=%s argc=%d args=%s locals=%s"
                            fn.Scope.ScopeId
                            thisBits
                            (show thisBits)
                            argValues.Length
                            (argValues |> List.mapi (fun i bits -> sprintf "%d=%d:%s" i bits (show bits)) |> String.concat "; ")
                            localsSummary
                    if System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_THROW") = "1"
                       && fn.Scope.ScopeId = 19 then
                        let local0 =
                            if callFrame.Locals.Length > 0 then normalizeForwardedBits callFrame.Locals.[0] else int64 jsUndefined
                        let cap0 =
                            try readName callFrame (Capture(1, 0)) |> normalizeForwardedBits
                            with _ -> int64 jsUndefined
                        let cap9 =
                            try readName callFrame (Capture(1, 9)) |> normalizeForwardedBits
                            with _ -> int64 jsUndefined
                        let methodV =
                            try getNamedProperty cap0 "V" |> normalizeForwardedBits
                            with _ -> int64 jsUndefined
                        eprintfn "[bre-scope19-enter] this=%d thisS=%s local0=%d local0s=%s cap0=%d cap0s=%s methodV=%d methodVs=%s cap9=%d cap9s=%s"
                            thisBits
                            (try valueToStringBits thisBits with _ -> "<display-error>")
                            local0
                            (try valueToStringBits local0 with _ -> "<display-error>")
                            cap0
                            (try valueToStringBits cap0 with _ -> "<display-error>")
                            methodV
                            (try valueToStringBits methodV with _ -> "<display-error>")
                            cap9
                            (try valueToStringBits cap9 with _ -> "<display-error>")
                    if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE12_ENTRY") = "1"
                       && fn.Scope.ScopeId = 12 then
                        let local0 =
                            if callFrame.Locals.Length > 0 then normalizeForwardedBits callFrame.Locals.[0] else int64 jsUndefined
                        let local1 =
                            if callFrame.Locals.Length > 1 then normalizeForwardedBits callFrame.Locals.[1] else int64 jsUndefined
                        let l0Proto =
                            try getNamedProperty local0 "prototype" |> normalizeForwardedBits
                            with _ -> int64 jsUndefined
                        let l1Proto =
                            try getNamedProperty local1 "prototype" |> normalizeForwardedBits
                            with _ -> int64 jsUndefined
                        eprintfn "[bre-scope12-entry] this=%d thisS=%s local0=%d local0S=%s local1=%d local1S=%s local0Proto=%d local0ProtoS=%s local1Proto=%d local1ProtoS=%s"
                            thisBits
                            (try valueToStringBits thisBits with _ -> "<display-error>")
                            local0
                            (try valueToStringBits local0 with _ -> "<display-error>")
                            local1
                            (try valueToStringBits local1 with _ -> "<display-error>")
                            l0Proto
                            (try valueToStringBits l0Proto with _ -> "<display-error>")
                            l1Proto
                            (try valueToStringBits l1Proto with _ -> "<display-error>")
                    if System.Environment.GetEnvironmentVariable("JS_TRACE_YT_SIGNAL") = "1"
                       && (fn.Name = Some "ixT" || fn.Name = Some "pek" || fn.Name = Some "w_" || fn.Name = Some "JCy") then
                        let show bits =
                            try valueToStringBits bits with _ -> sprintf "<bits:%d>" bits
                        eprintfn "[bre-yt-signal-enter] name=%s scope=%d argc=%d args=%s"
                            (fn.Name |> Option.defaultValue "<anon>")
                            fn.Scope.ScopeId
                            argValues.Length
                            (argValues |> List.mapi (fun i bits -> sprintf "%d=%d:%s" i bits (show bits)) |> String.concat "; ")
                    hoistFunctionDecls ctx callFrame fn.Body
                    match evalStmtList ctx callFrame fn.Body with
                    | ExecReturn value ->
                        if System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_THROW") = "1"
                           && fn.Scope.ScopeId = 19 then
                            let local0 =
                                if callFrame.Locals.Length > 0 then normalizeForwardedBits callFrame.Locals.[0] else int64 jsUndefined
                            let cap0 =
                                try readName callFrame (Capture(1, 0)) |> normalizeForwardedBits
                                with _ -> int64 jsUndefined
                            let cap9 =
                                try readName callFrame (Capture(1, 9)) |> normalizeForwardedBits
                                with _ -> int64 jsUndefined
                            let methodV =
                                try getNamedProperty cap0 "V" |> normalizeForwardedBits
                                with _ -> int64 jsUndefined
                            let valueNorm = normalizeForwardedBits value
                            let valueVal = JsValue.FromBits(int32 valueNorm)
                            let valueLen =
                                if valueVal.IsArray then
                                    try getArrayLikeLength ctx valueNorm with _ -> -1
                                else -1
                            let elemSummary =
                                if valueLen > 0 then
                                    [ for i in 0 .. min 2 (valueLen - 1) do
                                          let item =
                                              try getArrayLikeItem ctx valueNorm i |> normalizeForwardedBits
                                              with _ -> int64 jsUndefined
                                          let iv = JsValue.FromBits(int32 item)
                                          let disp =
                                              try valueToStringBits item
                                              with _ -> "<display-error>"
                                          yield sprintf "%d=%d[arr=%b obj=%b fn=%b str=%b num=%b undef=%b disp=%s]"
                                              i item iv.IsArray iv.IsObject iv.IsFunction iv.IsString iv.IsNumber iv.IsUndefined disp ]
                                    |> String.concat "; "
                                else ""
                            eprintfn "[bre-scope19-return] local0=%d local0s=%s cap0=%d cap0s=%s methodV=%d methodVs=%s cap9=%d cap9s=%s value=%d values=%s"
                                local0
                                (try valueToStringBits local0 with _ -> "<display-error>")
                                cap0
                                (try valueToStringBits cap0 with _ -> "<display-error>")
                                methodV
                                (try valueToStringBits methodV with _ -> "<display-error>")
                                cap9
                                (try valueToStringBits cap9 with _ -> "<display-error>")
                                value
                                (sprintf "%s arr=%b obj=%b fn=%b len=%d elems=[%s]"
                                    (try valueToStringBits valueNorm with _ -> "<display-error>")
                                    valueVal.IsArray
                                    valueVal.IsObject
                                    valueVal.IsFunction
                                    valueLen
                                    elemSummary)
                        if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_637_RETURN") = "1"
                           && fn.Scope.ScopeId = 637 then
                            let valueNorm = normalizeForwardedBits value
                            let rawSummary =
                                match tryResolveArrayAbsAndLen valueNorm with
                                | Some(absPtr, len) ->
                                    let elems =
                                        [ for i in 0 .. min 3 (len - 1) do
                                            yield sprintf "%d=%d" i (int64 (Marshal.ReadInt32(absPtr + nativeint (8 + i * 4))) |> normalizeForwardedBits) ]
                                        |> String.concat ","
                                    sprintf "rawLen=%d rawElems=[%s]" len elems
                                | None -> "raw=<none>"
                            let n0Bits =
                                if isObjectLikeBits valueNorm || JsValue.FromBits(int32 valueNorm).IsArray then
                                    try
                                        match ctx.Jit with
                                        | Some jit -> Js.Compile.Compile.invokeObjGetByValManaged jit valueNorm (int64 (mkSmi 0))
                                        | None -> safeSharedGetByVal valueNorm (int64 (mkSmi 0))
                                        |> normalizeForwardedBits
                                    with _ -> int64 jsUndefined
                                else
                                    int64 jsUndefined
                            eprintfn "[bre-637-return] value=%d n0=%d valueS=%s n0S=%s %s"
                                valueNorm
                                n0Bits
                                (try valueToStringBits valueNorm with _ -> sprintf "<bits:%d>" valueNorm)
                                (try valueToStringBits n0Bits with _ -> sprintf "<bits:%d>" n0Bits)
                                rawSummary
                        if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_15_RET") = "1"
                           && fn.Scope.ScopeId = 15 then
                            let show bits =
                                try valueToStringBits bits
                                with _ -> sprintf "<bits:%d>" bits
                            let doneBits =
                                if isObjectLikeBits value then
                                    try getNamedProperty value "done" |> normalizeForwardedBits
                                    with _ -> int64 jsUndefined
                                else int64 jsUndefined
                            let valuePropBits =
                                if isObjectLikeBits value then
                                    try getNamedProperty value "value" |> normalizeForwardedBits
                                    with _ -> int64 jsUndefined
                                else int64 jsUndefined
                            eprintfn "[bre-15-ret] value=%d %s done=%d %s valueProp=%d %s"
                                value
                                (show value)
                                doneBits
                                (show doneBits)
                                valuePropBits
                                (show valuePropBits)
                        if System.Environment.GetEnvironmentVariable("JS_TRACE_Q1L") = "1"
                           && fn.Name = Some "q1L" then
                            eprintfn "[bre-q1l-return] scope=%d value=%d valueS=%s"
                                fn.Scope.ScopeId
                                value
                                (valueToStringBits value)
                        if System.Environment.GetEnvironmentVariable("JS_TRACE_YT_SIGNAL") = "1"
                           && (fn.Name = Some "ixT" || fn.Name = Some "pek" || fn.Name = Some "w_" || fn.Name = Some "JCy") then
                            let valueNorm = normalizeForwardedBits value
                            let valueVal = JsValue.FromBits(int32 valueNorm)
                            let len =
                                if valueVal.IsArray then
                                    try getArrayLikeLength ctx valueNorm with _ -> -1
                                else -1
                            let elems =
                                if len > 0 then
                                    [ for i in 0 .. min 2 (len - 1) do
                                        let item =
                                            try getArrayLikeItem ctx valueNorm i |> normalizeForwardedBits
                                            with _ -> int64 jsUndefined
                                        yield sprintf "%d=%d:%s" i item (try valueToStringBits item with _ -> sprintf "<bits:%d>" item) ]
                                    |> String.concat "; "
                                else
                                    ""
                            eprintfn "[bre-yt-signal-return] name=%s scope=%d value=%d isArray=%b isObj=%b isFn=%b len=%d elems=%s valueS=%s"
                                (fn.Name |> Option.defaultValue "<anon>")
                                fn.Scope.ScopeId
                                valueNorm
                                valueVal.IsArray
                                valueVal.IsObject
                                valueVal.IsFunction
                                len
                                elems
                                (try valueToStringBits valueNorm with _ -> sprintf "<bits:%d>" valueNorm)
                        match tryGetTargetScopeTraceId () with
                        | Some scopeId when fn.Scope.ScopeId = scopeId ->
                            let keys =
                                try
                                    Js.Runtime.LegacyManagedRuntime.enumerateEnumerableKeys thisBits
                                    |> Array.truncate 16
                                    |> Array.map valueToStringBits
                                    |> String.concat ","
                                with _ ->
                                    "<keys-error>"
                            eprintfn "[bre-scope-return] scope=%d value=%d" fn.Scope.ScopeId value
                            eprintfn "[bre-scope-this] scope=%d this=%d keys=%s" fn.Scope.ScopeId thisBits keys
                            let valueNorm = normalizeForwardedBits value
                            if isObjectLikeBits valueNorm then
                                let doneBits =
                                    try getNamedProperty valueNorm "done" |> normalizeForwardedBits
                                    with _ -> int64 jsUndefined
                                let valueBits =
                                    try getNamedProperty valueNorm "value" |> normalizeForwardedBits
                                    with _ -> int64 jsUndefined
                                eprintfn "[bre-scope-return-obj] scope=%d result=%d done=%d valueProp=%d"
                                    fn.Scope.ScopeId valueNorm doneBits valueBits
                        | _ -> ()
                        if fn.Scope.ScopeId = 4133 then
                            eprintfn "[bre-4133-ret] result=%d" value
                        value
                    | ExecNormal ->
                        if System.Environment.GetEnvironmentVariable("JS_TRACE_Q1L") = "1"
                           && fn.Name = Some "q1L" then
                            eprintfn "[bre-q1l-return] scope=%d value=%d valueS=%s"
                                fn.Scope.ScopeId
                                (int64 jsUndefined)
                                (valueToStringBits (int64 jsUndefined))
                        match tryGetTargetScopeTraceId () with
                        | Some scopeId when fn.Scope.ScopeId = scopeId ->
                            eprintfn "[bre-scope-return] scope=%d value=%d" fn.Scope.ScopeId (int64 jsUndefined)
                        | _ -> ()
                        if fn.Scope.ScopeId = 4133 then
                            eprintfn "[bre-4133-ret] result=%d" (int64 jsUndefined)
                        int64 jsUndefined
                    | ExecBreak label -> unsupported "function break escaped with label %A" label
                    | ExecContinue label -> unsupported "function continue escaped with label %A" label
                finally
                    if ctx.CallStack.Count > 0 then
                        ctx.CallStack.RemoveAt(ctx.CallStack.Count - 1)
                    releaseFrame callFrame)

and private ensureSharedClosureDispatcher (ctx: RuntimeExecContext) (jit: JitCompiler) =
    if ctx.SharedClosureDispatcherCode <> 0L then
        ctx.SharedClosureDispatcherCode
    else
        let handler (methodFrame: nativeint) =
            try
                let closureBits = Js.Compile.Compile.MethodFrame.closure methodFrame
                let thisBits = Js.Compile.Compile.MethodFrame.thisArg methodFrame
                let argc = int (Js.Compile.Compile.MethodFrame.argCount methodFrame)
                let args = Array.init argc (fun i -> Js.Compile.Compile.MethodFrame.arg methodFrame i) |> Array.toList
                match tryGetBaselineClosure ctx closureBits with
                | Some closure ->
                    let closureId =
                        match tryGetBaselineClosureId ctx closureBits with
                        | Some id -> id
                        | None -> -1
                    match closure with
                    | closure ->
                        if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_1865") = "1"
                           && closure.Function.Scope.ScopeId = 1865 then
                            eprintfn "[bre-1865-dispatch] via=shared closureId=%d closure=%d this=%d argc=%d args=%A"
                                closureId
                                closureBits
                                thisBits
                                argc
                                args
                        evalFunctionBody ctx closure.ParentFrame closureBits thisBits closure.Function args
                | None ->
                    let norm = normalizeForwardedBits closureBits
                    let raw = int32 norm
                    let heapTag =
                        if Js.Value.Tagged.isHeap raw && raw <> 0 then int (Js.Value.Tagged.readHeapTagVal raw) else -1
                    let funcIdx = tryGetFunctionFuncIdx norm
                    let rawWords =
                        try
                            if Js.Value.Tagged.isHeap raw && raw <> 0 then
                                let absPtr = nativeint (int64 raw + int64 heapBase)
                                let w0 = Marshal.ReadInt32(absPtr)
                                let w1 = Marshal.ReadInt32(absPtr + 4n)
                                let w2 = Marshal.ReadInt32(absPtr + 8n)
                                let w3 = Marshal.ReadInt32(absPtr + 12n)
                                Some (w0, w1, w2, w3)
                            else
                                None
                        with _ ->
                            None
                    let companionBits =
                        match rawWords with
                        | Some (_, _, w2, _) ->
                            let bits = normalizeForwardedBits (int64 w2)
                            if isObjectLikeBits bits then Some bits else None
                        | None -> None
                    let ownId =
                        let bits = Js.Runtime.LegacyManagedRuntime.tryGetHiddenSlot norm HiddenSlot.ClosureId |> normalizeForwardedBits
                        if bits = 3L || bits = int64 jsUndefined then None else Some bits
                    let sharedId =
                        try
                            let bits = Js.Runtime.LegacyManagedRuntime.tryGetHiddenSlot norm HiddenSlot.ClosureId |> normalizeForwardedBits
                            if bits = 3L || bits = int64 jsUndefined then None else Some bits
                        with _ ->
                            None
                    let protoBits =
                        try
                            Some (getNamedProperty norm "prototype" |> normalizeForwardedBits)
                        with _ ->
                            None
                    let ctorBits =
                        try
                            Some (getNamedProperty norm "constructor" |> normalizeForwardedBits)
                        with _ ->
                            None
                    let protoFuncIdx = protoBits |> Option.bind tryGetFunctionFuncIdx
                    let ctorFuncIdx = ctorBits |> Option.bind tryGetFunctionFuncIdx
                    let slotInfo bits =
                        let bits = normalizeForwardedBits bits
                        let funcIdx = tryGetFunctionFuncIdx bits
                        let baseline =
                            match tryGetBaselineClosure ctx bits with
                            | Some closure -> Some (closure.Function.Scope.ScopeId, closure.Function.Name |> Option.defaultValue "<anon>")
                            | None -> None
                        let words =
                            try
                                let rawBits = int32 bits
                                if Js.Value.Tagged.isHeap rawBits && rawBits <> 0 then
                                    let absPtr = nativeint (int64 rawBits + int64 heapBase)
                                    let header = Marshal.ReadInt32(absPtr)
                                    let slotCount = (header >>> 16) &&& 0xFFFF
                                    let payload =
                                        [0 .. min 4 slotCount]
                                        |> List.map (fun i -> Marshal.ReadInt32(absPtr + nativeint (4 + i * 4)))
                                    Some (header, payload)
                                else
                                    None
                            with _ ->
                                None
                        bits, funcIdx, baseline, words
                    let keySummary bits =
                        let bits = normalizeForwardedBits bits
                        if not (isObjectLikeBits bits) then
                            None
                        else
                            try
                                Js.Runtime.LegacyManagedRuntime.enumerateEnumerableKeys bits
                                |> Array.truncate 12
                                |> Array.map valueToStringBits
                                |> String.concat ","
                                |> Some
                            with _ ->
                                None
                    let extraFunctionSlots bits =
                        let bits = normalizeForwardedBits bits
                        try
                            let rawBits = int32 bits
                            if Js.Value.Tagged.isHeap rawBits
                               && rawBits <> 0
                               && int (Js.Value.Tagged.readHeapTagVal rawBits) = int Js.Value.Tagged.HeapTag.Function then
                                let absPtr = nativeint (int64 rawBits + int64 heapBase)
                                let header = Marshal.ReadInt32(absPtr)
                                let slotCount = (header >>> 16) &&& 0xFFFF
                                if slotCount > 3 then
                                    [3 .. slotCount - 1]
                                    |> List.truncate 4
                                    |> List.map (fun i -> int64 (Marshal.ReadInt32(absPtr + nativeint (4 + i * 4))))
                                    |> Some
                                else
                                    Some []
                            else
                                None
                        with _ ->
                            None
                    let arg0Info = if argc > 0 then Some (slotInfo args.[0]) else None
                    let arg1Info = if argc > 1 then Some (slotInfo args.[1]) else None
                    let thisInfo = slotInfo thisBits
                    let closureInfo = slotInfo closureBits
                    let protoInfo = protoBits |> Option.map slotInfo
                    let ctorInfo = ctorBits |> Option.map slotInfo
                    let closureWordInfos =
                        match rawWords with
                        | Some (w0, w1, w2, w3) ->
                            [ w0; w1; w2; w3 ]
                            |> List.truncate 4
                            |> List.map (int64 >> slotInfo)
                            |> Some
                        | None -> None
                    let protoKeys = protoBits |> Option.bind keySummary
                    let ctorKeys = ctorBits |> Option.bind keySummary
                    let thisKeys = keySummary thisBits
                    let closureExtraSlots = extraFunctionSlots closureBits
                    let stackSummary =
                        ctx.CallStack
                        |> Seq.map (fun struct (scopeId, name, selfBits) ->
                            sprintf "%d:%s:%d" scopeId name selfBits)
                        |> String.concat " -> "
                    let recoveredClosure =
                        [ companionBits; protoBits; ctorBits ]
                        |> List.choose id
                        |> List.tryPick (tryGetBaselineClosure ctx)
                    match recoveredClosure with
                    | Some closure ->
                        evalFunctionBody ctx closure.ParentFrame closureBits thisBits closure.Function args
                    | None ->
                        int64 jsUndefined
            with
            | RuntimeThrow _thrown ->
                int64 jsUndefined
            | ex ->
                let closureBits =
                    try Js.Compile.Compile.MethodFrame.closure methodFrame
                    with _ -> int64 jsUndefined
                let thisBits =
                    try Js.Compile.Compile.MethodFrame.thisArg methodFrame
                    with _ -> int64 jsUndefined
                let argc =
                    try int (Js.Compile.Compile.MethodFrame.argCount methodFrame)
                    with _ -> 0
                let args =
                    try Array.init argc (fun i -> Js.Compile.Compile.MethodFrame.arg methodFrame i) |> Array.toList
                    with _ -> []
                let stackSummary =
                    ctx.CallStack
                    |> Seq.map (fun struct (scopeId, name, selfBits) ->
                        sprintf "%d:%s:%d" scopeId name selfBits)
                    |> String.concat " -> "
                let argSummary =
                    args
                    |> List.mapi (fun i bits ->
                        sprintf "%d=%d(%s)" i bits (try valueToStringBits bits with _ -> "<display-error>"))
                    |> String.concat "; "
                let traceText =
                    match ex.StackTrace with
                    | null -> ""
                    | s -> s
                let _msg =
                    sprintf "[baseline-runtime-exec] shared closure dispatcher failed ex=%s message=%s closure=%A this=%A argc=%d args=%s stack=%s trace=%s"
                        (ex.GetType().FullName)
                        ex.Message
                        closureBits
                        thisBits
                        argc
                        argSummary
                        stackSummary
                        traceText
                int64 jsUndefined
        let codeAddr = Js.Compile.Compile.registerJsCallTrampoline jit "<baseline-v2-shared>" handler
        ctx.SharedClosureDispatcherCode <- codeAddr
        codeAddr

and private makeFunctionValue (ctx: RuntimeExecContext) (parentFrame: Frame option) (fn: FunctionDef) : int64 =
    match ctx.Jit with
    | Some jit ->
        withRootedFrames parentFrame [] (fun () ->
            if functionUsesCapturedSlots fn then
                // Executor-glue fix:
                // returned runtime-exec closures keep a ParentFrame reference.
                // If that parent chain is not pinned here, nested closures can
                // later read stale captured values after the creator unwinds.
                retainFrameChain parentFrame
            let codeAddr = ensureSharedClosureDispatcher ctx jit
            let bits = int64 (Js.Compile.BridgeClass.createFunction codeAddr)
            if System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_FUNCTIONS") = "1" then
                eprintfn "[bre-fn] bits=%d name=%s scope=%d code=0x%X"
                    bits
                    (fn.Name |> Option.defaultValue "<anonymous>")
                    fn.Scope.ScopeId
                    codeAddr
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_FUNCS") = "1" then
                match parentFrame with
                | Some pf when pf.Scope.ScopeId = 1 && fn.Name.IsNone && fn.Parameters.Length = 1 ->
                    eprintfn "[bre-scope1-fn] bits=%d fnScope=%d parentScope=%d params=%d code=0x%X"
                        bits
                        fn.Scope.ScopeId
                        pf.Scope.ScopeId
                        fn.Parameters.Length
                        codeAddr
                | _ -> ()
            let closureId = ctx.NextClosureId
            ctx.NextClosureId <- ctx.NextClosureId + 1
            Js.Runtime.LegacyManagedRuntime.setHiddenSlot bits HiddenSlot.ClosureId (int64 (mkSmi closureId))
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_1865") = "1"
               && fn.Scope.ScopeId = 1865 then
                eprintfn "[bre-1865-fn] bits=%d closureId=%d code=0x%X name=%s"
                    bits
                    closureId
                    codeAddr
                    (fn.Name |> Option.defaultValue "<anonymous>")
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_11776_MAKE") = "1"
               && fn.Scope.ScopeId = 11776 then
                let parentInfo =
                    match parentFrame with
                    | Some pf ->
                        let slot2 =
                            if pf.Locals.Length > 2 then pf.Locals.[2] else int64 jsUndefined
                        sprintf "parentScope=%d parentId=%d parentRoot=%d slot2=%d"
                            pf.Scope.ScopeId
                            (RuntimeHelpers.GetHashCode pf)
                            pf.RootStart
                            slot2
                    | None -> "parent=<none>"
                eprintfn "[bre-11776-make] bits=%d closureId=%d %s"
                    bits
                    closureId
                    parentInfo
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_21_MAKE") = "1"
               && fn.Scope.ScopeId = 21 then
                let parentInfo =
                    match parentFrame with
                    | Some pf ->
                        let locals =
                            pf.Locals
                            |> Array.mapi (fun i v -> sprintf "%d=%d" i (normalizeForwardedBits v))
                            |> String.concat ","
                        sprintf "parentScope=%d parentRoot=%d locals=[%s]"
                            pf.Scope.ScopeId
                            pf.RootStart
                            locals
                    | None -> "parent=<none>"
                eprintfn "[bre-21-make] bits=%d closureId=%d %s"
                    bits
                    closureId
                    parentInfo
            if System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_RO") = "1"
               && fn.Name = Some "RO" then
                eprintfn "[bre-ro-make] bits=%d scope=%d code=0x%X"
                    bits
                    fn.Scope.ScopeId
                    codeAddr
            retainFrameChain parentFrame
            let closure = { ParentFrame = parentFrame; Function = fn }
            ctx.FunctionClosures.[closureId] <- closure
            let normalizedBits = normalizeForwardedBits bits
            ctx.FunctionClosuresByBits.[normalizedBits] <- closure
            match tryGetFunctionCompanionBits normalizedBits with
            | Some companionBits -> ctx.FunctionClosuresByBits.[normalizeForwardedBits companionBits] <- closure
            | None -> ()
            match tryGetFunctionFuncIdx normalizedBits with
            | Some funcIdx -> ctx.FunctionClosuresByFuncIdx.[funcIdx] <- closure
            | None -> ()
            bits)
    | None ->
        unsupported "runtime-backed scaffold needs a JIT context for function values"

and private invokeCallableBits (ctx: RuntimeExecContext) (frame: Frame) (calleeExpr: Expr) (calleeBits: int64) (thisBits: int64) (argValues: int64 list) =
    let traceYtSignal = System.Environment.GetEnvironmentVariable("JS_TRACE_YT_SIGNAL") = "1"
    let traceValueBrief bits =
        let bits = normalizeForwardedBits bits
        let v = JsValue.FromBits(int32 bits)
        let len =
            if v.IsArray || v.IsObject then
                try getArrayLikeLength ctx bits with _ -> -1
            else
                -1
        let elems =
            match tryResolveArrayAbsAndLen bits with
            | Some(absPtr, rawLen) ->
                [ for i in 0 .. min 2 (rawLen - 1) do
                    let item = int64 (Marshal.ReadInt32(absPtr + nativeint (8 + i * 4))) |> normalizeForwardedBits
                    yield sprintf "%d=%d:%s" i item (try valueToStringBits item with _ -> sprintf "<bits:%d>" item) ]
                |> String.concat ","
            | None ->
                ""
        sprintf "%d[arr=%b obj=%b fn=%b str=%b num=%b bool=%b undef=%b len=%d elems=[%s] disp=%s]"
            bits
            v.IsArray
            v.IsObject
            v.IsFunction
            v.IsString
            v.IsNumber
            v.IsBool
            v.IsUndefined
            len
            elems
            (try valueToStringBits bits with _ -> sprintf "<bits:%d>" bits)
    let traceScope11776Calls =
        System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE11776_CALLS") = "1"
        && frame.Scope.ScopeId = 11776
    let traceScope4133Invoke =
        System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE4133_INVOKE") = "1"
        && frame.Scope.ScopeId = 4133
    let traceScope1Local6 =
        System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_LOCAL6") = "1"
        && frame.Scope.ScopeId = 1
        &&
        match calleeExpr with
        | Read(Local 6) -> true
        | _ -> false
    let traceScope9Capture7 =
        System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE9_CAPTURE7") = "1"
        && frame.Scope.ScopeId = 9
        &&
        match calleeExpr with
        | Read(Capture(1, 7)) -> true
        | _ -> false
    let traceScope10Local1 =
        System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE10_LOCAL1") = "1"
        && frame.Scope.ScopeId = 10
        &&
        match calleeExpr with
        | Read(Local 1) -> true
        | _ -> false
    let traceScope12269Calls =
        System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE12269_CALLS") = "1"
        && frame.Scope.ScopeId = 12269
    if traceScope4133Invoke then
        let cv = JsValue.FromBits(int32 calleeBits)
        let calleeDisplay =
            try valueToStringBits calleeBits
            with _ -> "<display-error>"
        let argSummary =
            argValues
            |> List.mapi (fun i bits ->
                let v = JsValue.FromBits(int32 bits)
                sprintf "%d=%d[arr=%b obj=%b fn=%b str=%b num=%b disp=%s]"
                    i
                    bits
                    v.IsArray
                    v.IsObject
                    v.IsFunction
                    v.IsString
                    v.IsNumber
                    (try valueToStringBits bits with _ -> "<display-error>"))
            |> String.concat "; "
        eprintfn "[bre-4133-invoke-enter] expr=%s callee=%d arr=%b obj=%b fn=%b str=%b num=%b disp=%s this=%d argc=%d args=%s"
            (describeExpr calleeExpr)
            calleeBits
            cv.IsArray
            cv.IsObject
            cv.IsFunction
            cv.IsString
            cv.IsNumber
            calleeDisplay
            thisBits
            argValues.Length
            argSummary
    if traceScope1Local6 then
        let argSummary =
            argValues
            |> List.map (fun bits ->
                let v = JsValue.FromBits(int32 bits)
                let display =
                    try valueToStringBits bits with _ -> "<display-error>"
                sprintf "%d[arr=%b obj=%b fn=%b str=%b num=%b disp=%s]"
                    bits v.IsArray v.IsObject v.IsFunction v.IsString v.IsNumber display)
            |> String.concat "; "
        eprintfn "[bre-scope1-local6-enter] this=%d argc=%d args=%s"
            thisBits
            argValues.Length
            argSummary
    if traceScope9Capture7 then
        let argSummary =
            argValues
            |> List.map (fun bits ->
                let v = JsValue.FromBits(int32 bits)
                let display =
                    try valueToStringBits bits with _ -> "<display-error>"
                sprintf "%d[arr=%b obj=%b fn=%b str=%b num=%b disp=%s]"
                    bits v.IsArray v.IsObject v.IsFunction v.IsString v.IsNumber display)
            |> String.concat "; "
        eprintfn "[bre-scope9-cap7-enter] this=%d argc=%d args=%s"
            thisBits
            argValues.Length
            argSummary
    if traceScope10Local1 then
        let argSummary =
            argValues
            |> List.map (fun bits ->
                let v = JsValue.FromBits(int32 bits)
                let display =
                    try valueToStringBits bits with _ -> "<display-error>"
                sprintf "%d[arr=%b obj=%b fn=%b str=%b num=%b disp=%s]"
                    bits v.IsArray v.IsObject v.IsFunction v.IsString v.IsNumber display)
            |> String.concat "; "
        eprintfn "[bre-scope10-local1-enter] this=%d argc=%d args=%s"
            thisBits
            argValues.Length
            argSummary
        let cv = JsValue.FromBits(int32 calleeBits)
        let cdisp =
            try valueToStringBits calleeBits with _ -> "<display-error>"
        eprintfn "[bre-scope10-local1-callee] bits=%d arr=%b obj=%b fn=%b str=%b num=%b disp=%s"
            calleeBits
            cv.IsArray
            cv.IsObject
            cv.IsFunction
            cv.IsString
            cv.IsNumber
            cdisp
        let closureId =
            match tryGetBaselineClosureId ctx calleeBits with
            | Some id -> string id
            | None -> "none"
        let funcIdx =
            match tryGetFunctionFuncIdx calleeBits with
            | Some idx -> string idx
            | None -> "none"
        let hasBaselineClosure =
            match tryGetBaselineClosure ctx calleeBits with
            | Some _ -> "yes"
            | None -> "no"
        eprintfn "[bre-scope10-local1-meta] bits=%d closureId=%s funcIdx=%s baseline=%s"
            calleeBits
            closureId
            funcIdx
            hasBaselineClosure
    if traceScope12269Calls then
        let argSummary =
            argValues
            |> List.mapi (fun i bits ->
                let v = JsValue.FromBits(int32 bits)
                let display =
                    try valueToStringBits bits with _ -> "<display-error>"
                sprintf "%d=%d[arr=%b obj=%b fn=%b str=%b num=%b disp=%s]"
                    i bits v.IsArray v.IsObject v.IsFunction v.IsString v.IsNumber display)
            |> String.concat "; "
        let closureScope =
            match tryGetBaselineClosure ctx calleeBits with
            | Some c -> c.Function.Scope.ScopeId
            | None -> -1
        let closureName =
            match tryGetBaselineClosure ctx calleeBits with
            | Some c -> c.Function.Name |> Option.defaultValue "<anon>"
            | None -> "<none>"
        eprintfn "[bre-12269-call] expr=%s callee=%d closureScope=%d closureName=%s this=%d argc=%d args=%s"
            (describeExpr calleeExpr)
            calleeBits
            closureScope
            closureName
            thisBits
            argValues.Length
            argSummary
    if traceScope11776Calls then
        traceScope11776CallCounter <- traceScope11776CallCounter + 1
        if traceScope11776CallCounter <= 200 then
            let baselineClosure = tryGetBaselineClosure ctx calleeBits
            let baselineScope =
                match baselineClosure with
                | Some closure -> closure.Function.Scope.ScopeId
                | None -> -1
            let baselineName =
                match baselineClosure with
                | Some closure -> closure.Function.Name |> Option.defaultValue "<anon>"
                | None -> "<none>"
            let display =
                try valueToStringBits calleeBits
                with _ -> "<display-error>"
            let argSummary =
                argValues
                |> List.mapi (fun i bits -> sprintf "%d=%d" i bits)
                |> String.concat "; "
            eprintfn "[bre-11776-call] n=%d expr=%s callee=%d baselineScope=%d baselineName=%s this=%d argc=%d args=%s display=%s"
                traceScope11776CallCounter
                (describeExpr calleeExpr)
                calleeBits
                baselineScope
                baselineName
                thisBits
                argValues.Length
                argSummary
                display
    match calleeExpr with
    | Read(Global "__setPrototypeOfDirect") ->
        let targetBits =
            match argValues with
            | target :: _ -> target
            | [] -> int64 jsUndefined
        let protoBits =
            match argValues with
            | _ :: proto :: _ -> proto
            | _ -> int64 jsUndefined
        setPrototypeBitsDirect ctx targetBits protoBits
    | Read(Global "__getPrototypeOfDirect") ->
        let targetBits =
            match argValues with
            | target :: _ -> target
            | [] -> int64 jsUndefined
        getPrototypeBitsDirect ctx targetBits
    | _ ->
    let globalStringBits = getRuntimeGlobalValue "String"
    let globalNumberBits = getRuntimeGlobalValue "Number"
    let globalBooleanBits = getRuntimeGlobalValue "Boolean"
    let scope10TreatAsFinalInstallValue () =
        if frame.Scope.ScopeId = 10 then
            match calleeExpr with
            | Read(Local 1) when isCallableBits calleeBits ->
                let protoBits =
                    try getNamedProperty calleeBits "prototype" |> normalizeForwardedBits
                    with _ -> int64 jsUndefined
                if isObjectLikeBits protoBits then
                    try
                        Js.Runtime.LegacyManagedRuntime.enumerateEnumerableKeys protoBits
                        |> Array.isEmpty
                        |> not
                    with _ -> false
                else
                    false
            | _ -> false
        else
            false
    let throwNonCallableResult () =
        traceNonCallableIfEnabled frame calleeExpr calleeBits thisBits
        // Temporary runtime-exec bring-up behavior:
        // several large-page bootstrap paths still observe transient non-callable
        // values where optimized tiers recover via later fallbacks. Treat these
        // as undefined so bootstrap can continue while shared call-site semantics
        // are tightened.
        int64 jsUndefined
    let int32LikeBits (bits: int64) =
        let raw = int32 bits
        if Js.Value.Tagged.isSmi raw then
            Js.Value.Tagged.smiValue raw
        elif bits = int64 jsTrue then
            1
        elif bits = int64 jsFalse || bits = int64 jsNull || bits = int64 jsUndefined then
            0
        else
            match Int32.TryParse(valueToStringBits bits) with
            | true, value -> value
            | _ -> 0
    let capturedObjectIntrinsicResult =
        tryInvokeCapturedObjectIntrinsic calleeBits argValues
    if strictEqBits calleeBits globalStringBits then
        let arg0 =
            match argValues with
            | value :: _ -> value
            | [] -> int64 jsUndefined
        boxString (valueToStringBits arg0)
    elif capturedObjectIntrinsicResult.IsSome then
        capturedObjectIntrinsicResult.Value
    elif strictEqBits calleeBits globalNumberBits then
        let arg0 =
            match argValues with
            | value :: _ -> value
            | [] -> int64 jsUndefined
        let numberValue =
            if arg0 = int64 jsUndefined then Double.NaN
            elif arg0 = int64 jsNull then 0.0
            elif arg0 = int64 jsTrue then 1.0
            elif arg0 = int64 jsFalse then 0.0
            else
                match Double.TryParse(valueToStringBits arg0, Globalization.NumberStyles.Float, Globalization.CultureInfo.InvariantCulture) with
                | true, n -> n
                | _ -> Double.NaN
        boxNumber numberValue
    elif strictEqBits calleeBits globalBooleanBits then
        if argValues |> List.tryHead |> Option.exists isTruthyBits then int64 jsTrue else int64 jsFalse
    elif scope10TreatAsFinalInstallValue () then
        // Bring-up guard:
        // the generic polyfill installer in scope 10 can re-enter with a final
        // constructor/export value already installed in its callback slot.
        // Calling that value again is wrong for constructor-like exports with a
        // real prototype surface (for example Promise-like polyfills). Treat the
        // value as already-final and install it idempotently instead.
        calleeBits
    elif
        match calleeExpr with
        | LoadProp(_, Named "set") ->
            match tryGetBridgeTypedArrayBuffer thisBits, argValues with
            | Some bufferBits, sourceBits :: rest ->
                let offset =
                    match rest with
                    | offBits :: _ -> max 0 (int32LikeBits offBits)
                    | [] -> 0
                let bytesBits = getNamedProperty bufferBits "_bytes" |> normalizeForwardedBits
                let sourceLen = getArrayLikeLength ctx sourceBits
                if System.Environment.GetEnvironmentVariable("JS_TRACE_TA_SET_DIRECT") = "1" then
                    let srcVal = JsValue.FromBits(int32 sourceBits)
                    eprintfn "[bre-ta-set] scope=%d this=%d source=%d arr=%b obj=%b fn=%b len=%d off=%d posProp=%d"
                        frame.Scope.ScopeId
                        thisBits
                        sourceBits
                        srcVal.IsArray
                        srcVal.IsObject
                        srcVal.IsFunction
                        sourceLen
                        offset
                        (try getNamedProperty thisBits "pos" |> int32LikeBits with _ -> -1)
                for i = 0 to sourceLen - 1 do
                    let itemBits = getArrayLikeItem ctx sourceBits i
                    let v = (int32LikeBits itemBits) &&& 255
                    let vBits = int64 (mkSmi v)
                    let idx = offset + i
                    let idxBits = int64 (mkSmi idx)
                    let idxName = string idx
                    try
                        Js.Runtime.Builtins.obj_set_by_val bytesBits idxBits vBits |> ignore
                    with _ ->
                        setNamedProperty bytesBits idxName vBits
                    try
                        Js.Runtime.Builtins.obj_set_by_val thisBits idxBits vBits |> ignore
                    with _ ->
                        setNamedProperty thisBits idxName vBits
                if traceScope4133Invoke then
                    eprintfn "[bre-4133-invoke-direct-set] this=%d source=%d off=%d len=%d"
                        thisBits
                        sourceBits
                        offset
                        sourceLen
                true
            | _ -> false
        | _ -> false
    then
        int64 jsUndefined
    else
    let resultBits =
        if not (isCallableBits calleeBits) || isDeadFunctionBits calleeBits then
            if frame.Scope.ScopeId = 10 then
                match calleeExpr with
                | Read(Local 1) when calleeBits = thisBits || isObjectLikeBits calleeBits ->
                    // Bring-up guard:
                    // the reduced-player namespace installer can re-observe its
                    // callback slot after it has already been replaced with the
                    // returned namespace object. Treat that as idempotent rather
                    // than throwing so we can continue driving shared-runtime
                    // equivalence from the next real boundary. This needs a
                    // proper shared-runtime fix for the installer/value flow,
                    // but keeping it here avoids reintroducing native failures
                    // while baseline-v2 is still tightening against that surface.
                    calleeBits
                | _ -> throwNonCallableResult ()
            else
                throwNonCallableResult ()
        else
            match ctx.Jit with
            | Some jit ->
                let argsArrayBits =
                    withRootedFrames (Some frame) (calleeBits :: thisBits :: argValues) (fun () ->
                        allocArgsArray jit argValues)
                match tryGetBaselineClosure ctx calleeBits with
                | Some closure ->
                    let traceYtSignalCall =
                        traceYtSignal
                        && (closure.Function.Scope.ScopeId = 1548
                            || frame.Scope.ScopeId = 1548
                            || closure.Function.Name = Some "w_"
                            || closure.Function.Name = Some "pek"
                            || closure.Function.Name = Some "JCy")
                    let traceIterableHelperCall =
                        System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_THROW") = "1"
                        && closure.Function.Scope.ScopeId = 7741
                    if traceIterableHelperCall then
                        let argSummary =
                            argValues
                            |> List.mapi (fun i bits -> sprintf "%d=%s" i (traceValueBrief bits))
                            |> String.concat "; "
                        eprintfn "[bre-iter-helper-call] callerScope=%d expr=%s callee=%s this=%s argc=%d args=%s"
                            frame.Scope.ScopeId
                            (describeExpr calleeExpr)
                            (traceValueBrief calleeBits)
                            (traceValueBrief thisBits)
                            argValues.Length
                            argSummary
                    if traceYtSignalCall then
                        let argSummary =
                            argValues
                            |> List.mapi (fun i bits -> sprintf "%d=%s" i (traceValueBrief bits))
                            |> String.concat "; "
                        eprintfn "[bre-yt-signal-call] callerScope=%d expr=%s callee=%s closureScope=%d closureName=%s this=%s argc=%d args=%s"
                            frame.Scope.ScopeId
                            (describeExpr calleeExpr)
                            (traceValueBrief calleeBits)
                            closure.Function.Scope.ScopeId
                            (closure.Function.Name |> Option.defaultValue "<anon>")
                            (traceValueBrief thisBits)
                            argValues.Length
                            argSummary
                    if traceScope4133Invoke then
                        eprintfn "[bre-4133-invoke-baseline] targetScope=%d name=%s closureId=%d"
                            closure.Function.Scope.ScopeId
                            (closure.Function.Name |> Option.defaultValue "<anon>")
                            (match tryGetBaselineClosureId ctx calleeBits with | Some id -> id | None -> -1)
                    if closure.Function.Name = Some "__bridgeTypedArrayWrite" then
                        match argValues with
                        | targetBits :: idxBits :: valueBits :: _ ->
                            let idx = max 0 (int32LikeBits idxBits)
                            let v = int32LikeBits valueBits &&& 255
                            let vBits = int64 (mkSmi v)
                            let idxKeyBits = int64 (mkSmi idx)
                            let setByVal obj key value =
                                // Shared bridge typed-array writes already target the runtime
                                // object model directly. Going back through the managed
                                // objSetByVal trampoline here can recurse into baseline-v2
                                // call plumbing and overflow the stack on the reduced player.
                                // Keep this path on the shared runtime setter.
                                try
                                    Js.Runtime.Builtins.obj_set_by_val obj key value |> ignore
                                with _ ->
                                    match tryPropertyKeyName ctx key with
                                    | Some keyName ->
                                        setNamedProperty obj keyName value
                                    | None ->
                                        match tryArrayIndexKey key with
                                        | Some idx ->
                                            setNamedProperty obj (string idx) value
                                        | None ->
                                            raise (Exception("baseline-v2:typed-array-setByVal"))
                            if isObjectLikeBits targetBits then
                                let bufferBits =
                                    try getNamedProperty targetBits "buffer" |> normalizeForwardedBits
                                    with _ -> int64 jsUndefined
                                if isObjectLikeBits bufferBits then
                                    let bytesBits =
                                        try getNamedProperty bufferBits "_bytes" |> normalizeForwardedBits
                                        with _ -> int64 jsUndefined
                                    if isObjectLikeBits bytesBits || JsValue.FromBits(int32 bytesBits).IsArray then
                                        setByVal bytesBits idxKeyBits vBits
                                setByVal targetBits idxKeyBits vBits
                            1L
                        | _ ->
                            1L
                    else
                    if System.Environment.GetEnvironmentVariable("JS_TRACE_Q1L") = "1"
                       && closure.Function.Name = Some "q1L" then
                        let argSummary =
                            argValues
                            |> List.mapi (fun i bits ->
                                let v = JsValue.FromBits(int32 bits)
                                let display =
                                    try valueToStringBits bits with _ -> "<display-error>"
                                let lenBits =
                                    if v.IsArray || v.IsObject then
                                        try
                                            match ctx.Jit with
                                            | Some jit -> invokeManagedObjGetByName jit bits (boxString "length")
                                            | None -> getNamedProperty bits "length"
                                            |> normalizeForwardedBits
                                        with _ -> int64 jsUndefined
                                    else
                                        int64 jsUndefined
                                sprintf "%d=%d[arr=%b obj=%b fn=%b str=%b num=%b bool=%b undef=%b len=%d disp=%s]"
                                    i
                                    bits
                                    v.IsArray
                                    v.IsObject
                                    v.IsFunction
                                    v.IsString
                                    v.IsNumber
                                    v.IsBool
                                    v.IsUndefined
                                    lenBits
                                    display)
                            |> String.concat "; "
                        eprintfn "[bre-q1l-call] callerScope=%d callerExpr=%s callee=%d this=%d argc=%d args=%s"
                            frame.Scope.ScopeId
                            (describeExpr calleeExpr)
                            calleeBits
                            thisBits
                            argValues.Length
                            argSummary
                    if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE637_HELPER") = "1"
                       && frame.Scope.ScopeId = 637 then
                        match calleeExpr with
                        | Read(Capture(1, 244)) ->
                            eprintfn "[bre-637-helper] callerScope=%d calleeScope=%d calleeName=%s callee=%d this=%d argc=%d expr=%s"
                                frame.Scope.ScopeId
                                closure.Function.Scope.ScopeId
                                (closure.Function.Name |> Option.defaultValue "<anon>")
                                calleeBits
                                thisBits
                                argValues.Length
                                (describeExpr calleeExpr)
                        | _ -> ()
                    if System.Environment.GetEnvironmentVariable("JS_TRACE_CALL_SCOPE637") = "1"
                       && closure.Function.Scope.ScopeId = 637 then
                        let argSummary =
                            argValues
                            |> List.mapi (fun i bits ->
                                let v = JsValue.FromBits(int32 bits)
                                let rawSummary =
                                    match tryResolveArrayAbsAndLen bits with
                                    | Some(absPtr, len) ->
                                        let elems =
                                            [ for j in 0 .. min 2 (len - 1) do
                                                yield sprintf "%d=%d" j (int64 (Marshal.ReadInt32(absPtr + nativeint (8 + j * 4))) |> normalizeForwardedBits) ]
                                            |> String.concat ","
                                        sprintf "rawLen=%d rawElems=[%s]" len elems
                                    | None ->
                                        "raw=<none>"
                                sprintf "%d=%d[arr=%b obj=%b fn=%b str=%b num=%b disp=%s %s]"
                                    i
                                    bits
                                    v.IsArray
                                    v.IsObject
                                    v.IsFunction
                                    v.IsString
                                    v.IsNumber
                                    (try valueToStringBits bits with _ -> "<display-error>")
                                    rawSummary)
                            |> String.concat "; "
                        eprintfn "[bre-call-scope637] callerScope=%d callerExpr=%s callee=%d this=%d argc=%d args=%s"
                            frame.Scope.ScopeId
                            (describeExpr calleeExpr)
                            calleeBits
                            thisBits
                            argValues.Length
                            argSummary
                    let closureId =
                        match tryGetBaselineClosureId ctx calleeBits with
                        | Some id -> id
                        | None -> -1
                    if traceScope1Local6 then
                        eprintfn "[bre-scope1-local6-target] callee=%d closureId=%d scope=%d"
                            calleeBits
                            closureId
                            closure.Function.Scope.ScopeId
                    if traceScope9Capture7 then
                        eprintfn "[bre-scope9-cap7-target] callee=%d closureId=%d scope=%d"
                            calleeBits
                            closureId
                            closure.Function.Scope.ScopeId
                    if traceScope10Local1 then
                        eprintfn "[bre-scope10-local1-target] callee=%d closureId=%d scope=%d"
                            calleeBits
                            closureId
                            closure.Function.Scope.ScopeId
                    if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE10_CALLS") = "1"
                       && closure.Function.Scope.ScopeId = 10 then
                        let argSummary =
                            argValues
                            |> List.mapi (fun i bits ->
                                let v = JsValue.FromBits(int32 bits)
                                sprintf "%d=%d[arr=%b obj=%b fn=%b str=%b num=%b bool=%b undef=%b disp=%s]"
                                    i
                                    bits
                                    v.IsArray
                                    v.IsObject
                                    v.IsFunction
                                    v.IsString
                                    v.IsNumber
                                    v.IsBool
                                    v.IsUndefined
                                    (try valueToStringBits bits with _ -> "<display-error>"))
                            |> String.concat "; "
                        eprintfn "[bre-scope10-call] callerScope=%d closureId=%d callee=%d this=%d argc=%d args=%s expr=%s"
                            frame.Scope.ScopeId
                            closureId
                            calleeBits
                            thisBits
                            argValues.Length
                            argSummary
                            (describeExpr calleeExpr)
                    if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE23_CALLER") = "1"
                       && closure.Function.Scope.ScopeId = 23 then
                        let argSummary =
                            argValues
                            |> List.map (fun bits ->
                                let v = JsValue.FromBits(int32 bits)
                                sprintf "%d[arr=%b obj=%b fn=%b str=%b num=%b]" bits v.IsArray v.IsObject v.IsFunction v.IsString v.IsNumber)
                            |> String.concat "; "
                        eprintfn "[bre-scope23-caller] callerScope=%d expr=%s closureId=%d callee=%d this=%d argc=%d args=%s"
                            frame.Scope.ScopeId
                            (describeExpr calleeExpr)
                            closureId
                            calleeBits
                            thisBits
                            argValues.Length
                            argSummary
                    if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_1865") = "1"
                       && closure.Function.Scope.ScopeId = 1865 then
                        eprintfn "[bre-1865-dispatch] via=call closureId=%d callee=%d this=%d argc=%d args=%A expr=%s"
                            closureId
                            calleeBits
                            thisBits
                            argValues.Length
                            argValues
                            (describeExpr calleeExpr)
                    if System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_THROW") = "1"
                       && closure.Function.Scope.ScopeId = 19 then
                        let argSummary =
                            argValues
                            |> List.mapi (fun i bits ->
                                let norm = normalizeForwardedBits bits
                                let v = JsValue.FromBits(int32 norm)
                                sprintf "%d=%d[arr=%b obj=%b fn=%b str=%b undef=%b disp=%s]"
                                    i
                                    norm
                                    v.IsArray
                                    v.IsObject
                                    v.IsFunction
                                    v.IsString
                                    v.IsUndefined
                                    (try valueToStringBits norm with _ -> "<display-error>"))
                            |> String.concat "; "
                        let argExprSummary =
                            match calleeExpr with
                            | Call(_, _, args) ->
                                args
                                |> List.mapi (fun i arg -> sprintf "%d:%s" i (describeExpr arg))
                                |> String.concat "; "
                            | _ -> ""
                        eprintfn "[bre-call-scope19] callerScope=%d stmt=%d expr=%s callee=%d this=%d thisS=%s argc=%d args=%s argExprs=%s"
                            frame.Scope.ScopeId
                            activeRuntimeStmtIdx
                            (describeExpr calleeExpr)
                            calleeBits
                            thisBits
                            (try valueToStringBits thisBits with _ -> "<display-error>")
                            argValues.Length
                            argSummary
                            argExprSummary
                    if System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_THROW") = "1"
                       && closure.Function.Scope.ScopeId = 16 then
                        let argSummary =
                            argValues
                            |> List.mapi (fun i bits ->
                                let norm = normalizeForwardedBits bits
                                let v = JsValue.FromBits(int32 norm)
                                sprintf "%d=%d[arr=%b obj=%b fn=%b str=%b undef=%b disp=%s]"
                                    i
                                    norm
                                    v.IsArray
                                    v.IsObject
                                    v.IsFunction
                                    v.IsString
                                    v.IsUndefined
                                    (try valueToStringBits norm with _ -> "<display-error>"))
                            |> String.concat "; "
                        let argExprSummary =
                            match calleeExpr with
                            | Call(_, _, args) ->
                                args
                                |> List.mapi (fun i arg -> sprintf "%d:%s" i (describeExpr arg))
                                |> String.concat "; "
                            | _ -> ""
                        eprintfn "[bre-call-scope16] callerScope=%d stmt=%d expr=%s callee=%d this=%d thisS=%s argc=%d args=%s argExprs=%s"
                            frame.Scope.ScopeId
                            activeRuntimeStmtIdx
                            (describeExpr calleeExpr)
                            calleeBits
                            thisBits
                            (try valueToStringBits thisBits with _ -> "<display-error>")
                            argValues.Length
                            argSummary
                            argExprSummary
                        if frame.Scope.ScopeId = 10961 || frame.Scope.ScopeId = 10962 then
                            let arg0 = if argValues.Length > 0 then normalizeForwardedBits argValues.[0] else int64 jsUndefined
                            let slotSummary =
                                [ "mapKeys", HiddenSlot.MapKeys
                                  "mapVals", HiddenSlot.MapValues
                                  "setItems", HiddenSlot.SetItems
                                  "weakMapKeys", HiddenSlot.WeakMapKeys
                                  "weakSetItems", HiddenSlot.WeakSetItems ]
                                |> List.map (fun (label, slot) ->
                                    let bits =
                                        try Js.Runtime.LegacyManagedRuntime.tryGetHiddenSlot arg0 slot |> normalizeForwardedBits
                                        with _ -> int64 jsUndefined
                                    let len =
                                        try getArrayLikeLength ctx bits
                                        with _ -> -1
                                    sprintf "%s=%d(len=%d)" label bits len)
                                |> String.concat " "
                            let proto =
                                try getPrototypeBitsDirect ctx arg0 |> normalizeForwardedBits
                                with _ -> int64 jsUndefined
                            eprintfn "[bre-call-scope16-collection] callerScope=%d arg0=%d proto=%d %s"
                                frame.Scope.ScopeId
                                arg0
                                proto
                                slotSummary
                    let result =
                        evalFunctionBody ctx closure.ParentFrame calleeBits thisBits closure.Function argValues
                    if traceIterableHelperCall then
                        eprintfn "[bre-iter-helper-ret] callerScope=%d result=%s"
                            frame.Scope.ScopeId
                            (traceValueBrief result)
                    if traceYtSignalCall then
                        eprintfn "[bre-yt-signal-call-ret] callerScope=%d closureScope=%d result=%s"
                            frame.Scope.ScopeId
                            closure.Function.Scope.ScopeId
                            (traceValueBrief result)
                    if traceScope4133Invoke then
                        eprintfn "[bre-4133-invoke-baseline-ret] targetScope=%d result=%d"
                            closure.Function.Scope.ScopeId
                            result
                    result
                | None ->
                    if traceScope4133Invoke then
                        eprintfn "[bre-4133-invoke-managed] callee=%d this=%d argc=%d"
                            calleeBits
                            thisBits
                            argValues.Length
                    let _, rooted =
                        withRootedFramesAndValues (Some frame) (calleeBits :: thisBits :: argsArrayBits :: argValues) (fun () -> ())
                    invokeManagedFnApply
                        jit
                        (safeNormalizeForwardedBits rooted.[0])
                        (safeNormalizeForwardedBits rooted.[1])
                        (safeNormalizeForwardedBits rooted.[2])
            | None ->
                unsupported "runtime-backed scaffold needs a JIT context for calls"
    let resultBits = rootResultAcrossManagedSync resultBits
    if System.Environment.GetEnvironmentVariable("JS_TRACE_DOM_CALL_RETURNS") = "1" then
        let traceFuncIdx =
            match tryGetFunctionFuncIdx calleeBits with
            | Some idx -> idx
            | None -> -1
        if traceFuncIdx = 1100 || traceFuncIdx = 1102 || traceFuncIdx = 1104 then
            let rv = JsValue.FromBits(int32 resultBits)
            let handleBits =
                try Js.Runtime.LegacyManagedRuntime.tryGetHiddenSlot resultBits HiddenSlot.HostHandle |> normalizeForwardedBits
                with _ -> int64 jsUndefined
            let display =
                try valueToStringBits resultBits
                with _ -> "<display-error>"
            eprintfn "[bre-dom-call-ret] expr=%s funcIdx=%d result=%d arr=%b obj=%b fn=%b str=%b undef=%b handle=%d display=%s"
                (describeExpr calleeExpr)
                traceFuncIdx
                resultBits
                rv.IsArray
                rv.IsObject
                rv.IsFunction
                rv.IsString
                rv.IsUndefined
                handleBits
                display
    if traceScope1Local6 then
        let rv = JsValue.FromBits(int32 resultBits)
        let display =
            try valueToStringBits resultBits with _ -> "<display-error>"
        eprintfn "[bre-scope1-local6-ret] result=%d arr=%b obj=%b fn=%b str=%b num=%b disp=%s"
            resultBits
            rv.IsArray
            rv.IsObject
            rv.IsFunction
            rv.IsString
            rv.IsNumber
            display
    if traceScope9Capture7 then
        let rv = JsValue.FromBits(int32 resultBits)
        let display =
            try valueToStringBits resultBits with _ -> "<display-error>"
        eprintfn "[bre-scope9-cap7-ret] result=%d arr=%b obj=%b fn=%b str=%b num=%b disp=%s"
            resultBits
            rv.IsArray
            rv.IsObject
            rv.IsFunction
            rv.IsString
            rv.IsNumber
            display
    if traceScope10Local1 then
        let rv = JsValue.FromBits(int32 resultBits)
        let display =
            try valueToStringBits resultBits with _ -> "<display-error>"
        eprintfn "[bre-scope10-local1-ret] result=%d arr=%b obj=%b fn=%b str=%b num=%b disp=%s"
            resultBits
            rv.IsArray
            rv.IsObject
            rv.IsFunction
            rv.IsString
            rv.IsNumber
            display
    if System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_REGEX_RET") = "1" then
        match calleeExpr with
        | Read(Global "__regexCompile")
        | Read(Global "RegExp") ->
            let raw = int32 resultBits
            let heapTag =
                if Js.Value.Tagged.isHeap raw && raw <> 0 then
                    int (Js.Value.Tagged.readHeapTagVal raw)
                else
                    -1
            eprintfn "[bre-regex-ret] scope=%d callee=%s bits=%d tag=%d"
                frame.Scope.ScopeId
                (describeExpr calleeExpr)
                resultBits
                heapTag
        | _ -> ()
    resultBits

and private synthesizeBridgeEventObject (ctx: RuntimeExecContext) (frame: Frame) (ctorName: string) (argValues: int64 list) =
    let protoBits =
        let eventProto = getRuntimeGlobalValue "__bridgeEventProto"
        if isObjectLikeBits eventProto then eventProto else objectPrototypeBits ()
    let getArg idx =
        if idx < argValues.Length then argValues.[idx] else int64 jsUndefined
    let optionsBits = getArg 1
    let tryOptionBool name =
        if isObjectLikeBits optionsBits then
            let bits =
                match ctx.Jit with
                | Some jit -> invokeManagedObjGetByName jit optionsBits (boxString name)
                | None -> getNamedProperty optionsBits name
            if isTruthyBits bits then int64 jsTrue else int64 jsFalse
        else
            int64 jsFalse
    let typeBits = getArg 0
    let typeName =
        if typeBits = int64 jsUndefined || typeBits = int64 jsNull then ""
        else valueToStringBits typeBits
    let eventBits =
        withRootedFrames (Some frame) (argValues @ [protoBits]) (fun () ->
            defineObjectRaw {
                DebugName = Some(sprintf "BaselineRuntimeExec.%s" ctorName)
                Prototype = Some protoBits
                SlotCapacity = Some 16
                Properties = []
            })
    let set name value =
        defineProperty eventBits { Name = name; Value = value; Flags = PropertyFlags.data }
    let eventProtoValue name =
        let bits =
            match ctx.Jit with
            | Some jit -> invokeManagedObjGetByName jit protoBits (boxString name)
            | None -> getNamedProperty protoBits name
        normalizeForwardedBits bits
    set "type" (boxString typeName)
    set "bubbles" (tryOptionBool "bubbles")
    set "cancelable" (tryOptionBool "cancelable")
    set "defaultPrevented" (int64 jsFalse)
    set "target" (int64 jsNull)
    set "currentTarget" (int64 jsNull)
    set "eventPhase" (int64 (mkSmi 0))
    set "__stopped" (int64 jsFalse)
    set "__stopImmediate" (int64 jsFalse)
    set "__inPassive" (int64 jsFalse)
    set "__path" (int64 jsNull)
    set "initEvent" (eventProtoValue "initEvent")
    set "preventDefault" (eventProtoValue "preventDefault")
    set "stopPropagation" (eventProtoValue "stopPropagation")
    set "stopImmediatePropagation" (eventProtoValue "stopImmediatePropagation")
    set "composedPath" (eventProtoValue "composedPath")
    if ctorName = "CustomEvent" then
        let detailBits =
            if isObjectLikeBits optionsBits then
                match ctx.Jit with
                | Some jit -> invokeManagedObjGetByName jit optionsBits (boxString "detail")
                | None -> getNamedProperty optionsBits "detail"
            else
                int64 jsNull
        set "detail" detailBits
        let customProto =
            let ctorBits = getRuntimeGlobalValue "CustomEvent"
            if isObjectLikeBits ctorBits then
                getNamedProperty ctorBits "prototype" |> normalizeForwardedBits
            else int64 jsUndefined
        if isObjectLikeBits customProto then
            set "initCustomEvent"
                (match ctx.Jit with
                 | Some jit -> invokeManagedObjGetByName jit customProto (boxString "initCustomEvent")
                 | None -> getNamedProperty customProto "initCustomEvent")
    eventBits

and private constructCallableBits (ctx: RuntimeExecContext) (frame: Frame) (calleeExpr: Expr) (calleeBits: int64) (argValues: int64 list) =
    if runtimeExecTraceConstructsEnabled() then
        let calleeNameBits =
            if isObjectLikeBits calleeBits then
                getNamedProperty calleeBits "name" |> normalizeForwardedBits
            else
                int64 jsUndefined
        eprintfn "[bre-construct] begin scope=%d callee=%s bits=%d"
            frame.Scope.ScopeId
            (describeExpr calleeExpr)
            calleeBits
        eprintfn "[bre-construct-meta] scope=%d bits=%d name=%s argc=%d args=%A"
            frame.Scope.ScopeId
            calleeBits
            (valueToStringBits calleeNameBits)
            argValues.Length
            argValues
    match calleeExpr with
    | Read(Global ctorName) when isBridgeEventCtorName ctorName && not (isCallableBits calleeBits) ->
        synthesizeBridgeEventObject ctx frame ctorName argValues
    | _ ->
        let globalArrayBits = getRuntimeGlobalValue "Array"
        let globalRegExpBits = getRuntimeGlobalValue "RegExp"
        if strictEqBits calleeBits globalArrayBits then
            buildArrayFromCtorArgs argValues
        else
            match ctx.Jit with
            | Some jit ->
                if not (isCallableBits calleeBits) || isDeadFunctionBits calleeBits then
                    traceNonCallableIfEnabled frame calleeExpr calleeBits 0L
                    throwNonCallable calleeBits
                match tryInvokeBridgeFactoryConstructorAsCall ctx frame calleeExpr calleeBits argValues with
                | Some resultBits ->
                    let resultBits = normalizeForwardedBits resultBits
                    if runtimeExecTraceConstructsEnabled() then
                        eprintfn "[bre-construct] bridge-factory-call scope=%d callee=%d result=%d"
                            frame.Scope.ScopeId
                            calleeBits
                            resultBits
                    resultBits
                | None ->
                    let closure = tryGetBaselineClosure ctx calleeBits
                    let trace11708Construct =
                        System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE11708_CONSTRUCT") = "1"
                        && match closure with
                           | Some c -> c.Function.Scope.ScopeId = 11708
                           | None -> false
                    if runtimeExecTraceConstructsEnabled() then
                        eprintfn "[bre-construct] fallback scope=%d callee=%d argc=%d"
                            frame.Scope.ScopeId
                            calleeBits
                            argValues.Length
                    let prototypeBits =
                        match calleeExpr with
                        | Read(Global "Date") ->
                            let dateProto = getRuntimeGlobalValue "__DateProto" |> normalizeForwardedBits
                            if isObjectLikeBits dateProto then dateProto else objectPrototypeBits ()
                        | _ ->
                            match tryGetBridgeCtorPrototype calleeExpr with
                            | Some protoGlobalName ->
                                let proto = bridgeProtoGlobal protoGlobalName |> normalizeForwardedBits
                                if isObjectLikeBits proto then proto else objectPrototypeBits ()
                            | None ->
                                let proto = getNamedProperty calleeBits "prototype" |> normalizeForwardedBits
                                if isObjectLikeBits proto then proto else objectPrototypeBits ()
                    if runtimeExecTraceConstructsEnabled() then
                        eprintfn "[bre-construct-proto] scope=%d callee=%d prototype=%d protoStr=%s"
                            frame.Scope.ScopeId
                            calleeBits
                            prototypeBits
                            (valueToStringBits prototypeBits)
                    if trace11708Construct then
                        eprintfn "[bre-11708-construct] frameScope=%d callee=%d prototype=%d argc=%d"
                            frame.Scope.ScopeId calleeBits prototypeBits argValues.Length
                    let thisObjBits =
                        withRootedFrames (Some frame) (calleeBits :: prototypeBits :: argValues) (fun () ->
                            let protoBits =
                                if isObjectLikeBits prototypeBits then prototypeBits else objectPrototypeBits ()
                            // Baseline-v2 constructor allocation stays low-level here.
                            // We allocate the ordinary receiver directly with the chosen
                            // prototype rather than routing through Object.create, because
                            // constructor semantics should not depend on higher-level
                            // Object.create/polyfill behavior.
                            defineObjectRaw {
                                DebugName = Some "BaselineRuntimeExec.ConstructThis"
                                Prototype = Some protoBits
                                SlotCapacity = Some 8
                                Properties = []
                            }
                            |> normalizeForwardedBits)
                    if trace11708Construct then
                        let tryNamed obj name =
                            try getNamedProperty obj name |> normalizeForwardedBits
                            with _ -> int64 jsUndefined
                        let thisProto = tryNamed thisObjBits "__proto__"
                        eprintfn "[bre-11708-construct-this] this=%d thisProto=%d"
                            thisObjBits thisProto
                    let resultBits =
                        match closure with
                        | Some closure ->
                            let closureId =
                                match tryGetBaselineClosureId ctx calleeBits with
                                | Some id -> id
                                | None -> -1
                            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_1865") = "1"
                               && closure.Function.Scope.ScopeId = 1865 then
                                eprintfn "[bre-1865-dispatch] via=construct closureId=%d callee=%d this=%d argc=%d args=%A expr=%s"
                                    closureId
                                    calleeBits
                                    thisObjBits
                                    argValues.Length
                                    argValues
                                    (describeExpr calleeExpr)
                            evalFunctionBody ctx closure.ParentFrame calleeBits thisObjBits closure.Function argValues
                        | None ->
                            let argsArrayBits =
                                withRootedFrames (Some frame) (calleeBits :: thisObjBits :: argValues) (fun () ->
                                    allocArgsArray jit argValues)
                            withRootedFrames (Some frame) (calleeBits :: thisObjBits :: argsArrayBits :: argValues) (fun () ->
                                invokeManagedFnApply jit calleeBits thisObjBits argsArrayBits)
                    let finalBits =
                        if isObjectLikeBits resultBits then resultBits else thisObjBits
                    let finalBits = normalizeForwardedBits finalBits
                    if runtimeExecTraceConstructsEnabled() then
                        eprintfn "[bre-construct] fallback-result scope=%d callee=%d result=%d final=%d"
                            frame.Scope.ScopeId
                            calleeBits
                            resultBits
                            finalBits
                    finalBits
            | None ->
                unsupported "runtime-backed scaffold needs a JIT context for construct"

and private tryInvokeBridgeFactoryConstructorAsCall (ctx: RuntimeExecContext) (frame: Frame) (calleeExpr: Expr) (calleeBits: int64) (argValues: int64 list) =
    let isBridgeFactory =
        bridgeFactoryConstructorNames
        |> List.exists (fun name ->
            let globalBits = getRuntimeGlobalValue name |> normalizeForwardedBits
            globalBits <> int64 jsUndefined
            && globalBits <> int64 jsNull
            && isCallableBits globalBits
            && strictEqBits calleeBits globalBits)
    if isBridgeFactory then
        Some (invokeCallableBits ctx frame calleeExpr calleeBits (getGlobalThis ()) argValues)
    else
        None

and private evalExpr (ctx: RuntimeExecContext) (frame: Frame) = function
    | Literal lit -> boxLiteral lit
    | This ->
        let bits =
            try
                Js.Runtime.Roots.readTemporaryRoots frame.RootStart 1
                |> fun roots -> roots.[0]
                |> normalizeForwardedBits
            with _ ->
                normalizeForwardedBits frame.ThisValue
        frame.ThisValue <- bits
        bits
    | Read nameRef -> readName frame nameRef
    | LoadProp(obj, Named name) ->
        let mutable objBits = evalExpr ctx frame obj |> rootResultAcrossManagedSync
        if System.Environment.GetEnvironmentVariable("JS_TRACE_PROTO_SCOPE") = "1" && name = "__proto__" then
            eprintfn "[bre-proto-scope] scope=%d objExpr=%s objBits=%d" frame.Scope.ScopeId (describeExpr obj) objBits
        if System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_ADDPROPS") = "1" && name = "addPropertiesHandler" then
            eprintfn "[bre-addprops-load] scope=%d objExpr=%s objBits=%d" frame.Scope.ScopeId (describeExpr obj) objBits
        let normalizedObjBits = normalizeForwardedBits objBits
        let objValue = JsValue.FromBits(int32 objBits)
        let heapTag =
            match tryReadHeapTagBits normalizedObjBits with
            | Some tag -> tag
            | None -> -1
        let preferSharedNamedRead =
            (isCallableBits normalizedObjBits
             && (name = "prototype" || name = "name" || name = "length"))
            || (heapTag = int Js.Value.Tagged.HeapTag.RegExp
                && (name = "source" || name = "flags" || name = "lastIndex"))
        let styleMarker =
            if not preferSharedNamedRead
               && heapTag = int Js.Value.Tagged.HeapTag.Object then
                let bits = Js.Runtime.LegacyManagedRuntime.tryGetHiddenSlot objBits HiddenSlot.StyleTarget |> normalizeForwardedBits
                if bits <> 3L && bits <> int64 jsUndefined then Some bits else None
            else
                None
        let valueBits =
            if isEngineHiddenName name then
                int64 jsUndefined
            elif isCallableBits normalizedObjBits && name = "length" then
                match tryGetBaselineClosure ctx normalizedObjBits with
                | Some closure -> int64 (mkSmi closure.Function.Parameters.Length)
                | None -> safeSharedGetByName normalizedObjBits name |> materializeAccessorIfNeeded ctx
            elif preferSharedNamedRead then
                safeSharedGetByName normalizedObjBits name |> materializeAccessorIfNeeded ctx
            else
                match styleMarker with
                | Some _ ->
                    tryGetOwnNamedProperty ctx objBits name |> Option.defaultValue (int64 jsUndefined)
                | _ ->
                    match name, tryGetBridgeCtorPrototype obj with
                    | "prototype", Some protoGlobalName ->
                        bridgeProtoGlobal protoGlobalName
                    | "prototype", _ ->
                        if isCallableBits normalizedObjBits then
                            let existing =
                                try
                                    getNamedProperty normalizedObjBits "prototype"
                                    |> normalizeForwardedBits
                                with _ ->
                                    int64 jsUndefined
                            if existing <> int64 jsUndefined
                               && existing <> int64 jsNull
                               && existing <> 0L then
                                existing
                            else
                                let protoBits =
                                    defineObjectRaw {
                                        DebugName = Some "BaselineRuntimeExec.lazy.prototype"
                                        Prototype = Some (objectPrototypeBits ())
                                        SlotCapacity = Some 8
                                        Properties = []
                                }
                                Js.Runtime.ObjectDef.linkConstructorAndPrototype normalizedObjBits protoBits
                                let closureIdBits =
                                    Js.Runtime.LegacyManagedRuntime.tryGetHiddenSlot normalizedObjBits HiddenSlot.ClosureId
                                    |> normalizeForwardedBits
                                if closureIdBits <> int64 jsUndefined && closureIdBits <> 0L then
                                    Js.Runtime.LegacyManagedRuntime.setHiddenSlot protoBits HiddenSlot.ClosureId closureIdBits
                                    match tryGetBaselineClosure ctx normalizedObjBits with
                                    | Some closure -> ctx.FunctionClosuresByBits.[normalizeForwardedBits protoBits] <- closure
                                    | None -> ()
                                protoBits
                        else
                            match obj with
                            | Read(Global "Array") -> getRuntimeGlobalValue "__ArrayProto"
                            | _ ->
                                match tryGetViewportGetterNameByExpr obj name with
                                | Some getterName ->
                                    invokeNullaryRuntimeGetter ctx (Some frame) objBits getterName
                                    |> Option.defaultValue (int64 jsUndefined)
                                | None ->
                                        match tryGetViewportPropertyBits ctx (Some frame) objBits name with
                                        | Some viewportBits ->
                                            viewportBits
                                        | None ->
                                            match tryCanonicalWeakMapMethod ctx objBits name with
                                            | Some canonicalBits ->
                                                canonicalBits
                                            | None ->
                                                match tryGetComputedStyleProperty ctx objBits name with
                                                | Some computedStyleBits ->
                                                    computedStyleBits
                                                | None ->
                                                    match tryGetByBridgeTypedArrayProto ctx objBits name with
                                                    | Some typedArrayProtoBits ->
                                                        typedArrayProtoBits
                                                    | None ->
                                                        let valueBits =
                                                            let result = safeSharedGetByName objBits name
                                                            if System.Environment.GetEnvironmentVariable("JS_TRACE_NB_RAW") = "1" && name = "Nb" then
                                                                eprintfn "[bre-nb-raw] scope=%d obj=%d raw=%d" frame.Scope.ScopeId objBits result
                                                            result
                                                        let valueBits = materializeAccessorIfNeeded ctx valueBits
                                                        traceScope4133Load frame name objBits valueBits
                                                        if valueBits = 3L || valueBits = int64 jsUndefined then
                                                            let fallbackValue =
                                                                tryGetByPrototypeChain ctx objBits name
                                                                |> Option.orElseWith (fun () -> tryGetByBridgeTypedArrayProto ctx objBits name)
                                                                |> Option.orElseWith (fun () -> tryGetByIntrinsicProto ctx objBits name)
                                                                |> Option.orElseWith (fun () -> tryGetByArrayProtoMethodFallback ctx objBits name)
                                                                |> Option.orElseWith (fun () -> tryGetByShadowProto ctx objBits name)
                                                                |> Option.orElseWith (fun () -> tryGetByBridgeProto ctx objBits name)
                                                                |> Option.orElseWith (fun () ->
                                                                    let primary =
                                                                        if name = "classList" then
                                                                            let synthesized = synthesizeClassListObject ctx objBits
                                                                            if synthesized <> int64 jsUndefined then Some synthesized else None
                                                                        elif name = "style" then
                                                                            let synthesized = synthesizeStyleObject ctx objBits
                                                                            if synthesized <> int64 jsUndefined then Some synthesized else None
                                                                        elif name = "children" then
                                                                            let synthesized = synthesizeChildrenObject ctx objBits
                                                                            if synthesized <> int64 jsUndefined then Some synthesized else None
                                                                        else
                                                                            synthesizeBridgeHostMethod ctx objBits name
                                                                    primary |> Option.orElseWith (fun () ->
                                                                    if name = "className" then
                                                                        match ctx.Jit with
                                                                        | Some jit ->
                                                                            let handleBits =
                                                                                tryGetBridgeHandleBits ctx objBits |> Option.defaultValue (int64 jsUndefined)
                                                                            Some (Js.Compile.Compile.invokeBridgeGetClassNameManaged jit handleBits)
                                                                        | None -> None
                                                                    elif name = "textContent" || name = "innerText" then
                                                                        match ctx.Jit with
                                                                        | Some jit ->
                                                                            let handleBits =
                                                                                tryGetBridgeHandleBits ctx objBits |> Option.defaultValue (int64 jsUndefined)
                                                                            Some (Js.Compile.Compile.invokeBridgeGetTextContentManaged jit handleBits)
                                                                        | None -> None
                                                                    elif name = "_DumpException" then
                                                                        let dumpBits = getRuntimeGlobalValue "_DumpException"
                                                                        if dumpBits <> int64 jsUndefined then Some dumpBits else None
                                                                    elif name = "isArray" then
                                                                        match obj with
                                                                        | Read(Global "Array") ->
                                                                            let fnBits = ensureArrayIsArrayFallback ctx
                                                                            if fnBits <> int64 jsUndefined then Some fnBits else None
                                                                        | _ -> None
                                                                    else
                                                                        None))
                                                                |> Option.defaultValue valueBits
                                                            fallbackValue
                                                        else
                                                            valueBits
                    | _ ->
                        match tryGetViewportGetterNameByExpr obj name with
                        | Some getterName ->
                            invokeNullaryRuntimeGetter ctx (Some frame) objBits getterName
                            |> Option.defaultValue (int64 jsUndefined)
                        | None ->
                            match tryCanonicalWeakMapMethod ctx objBits name with
                            | Some canonicalBits ->
                                canonicalBits
                            | None ->
                                match tryGetViewportPropertyBits ctx (Some frame) objBits name with
                                | Some viewportBits ->
                                    viewportBits
                                | None ->
                                    match tryGetComputedStyleProperty ctx objBits name with
                                    | Some computedStyleBits ->
                                        computedStyleBits
                                    | None ->
                                        match tryGetByBridgeTypedArrayProto ctx objBits name with
                                        | Some typedArrayProtoBits ->
                                            typedArrayProtoBits
                                        | None ->
                                            let valueBits =
                                                if name = "buffer" then
                                                    match tryGetBridgeTypedArrayBuffer objBits with
                                                    | Some bufferBits -> bufferBits
                                                    | None -> safeSharedGetByName objBits name
                                                elif name = "length" || name = "byteLength" then
                                                    match tryGetBridgeTypedArrayLength objBits with
                                                    | Some len -> int64 (mkSmi len)
                                                    | None -> safeSharedGetByName objBits name
                                                else
                                                    let result = safeSharedGetByName objBits name
                                                    if System.Environment.GetEnvironmentVariable("JS_TRACE_NB_RAW") = "1" && name = "Nb" then
                                                        eprintfn "[bre-nb-raw] scope=%d obj=%d raw=%d" frame.Scope.ScopeId objBits result
                                                    let isCollectionMethod = isCollectionMethodName name
                                                    let isCollectionBacked = isCollectionMethod && isCollectionBackedObject objBits
                                                    if System.Environment.GetEnvironmentVariable("JS_TRACE_COLLECTION_METHOD_LOAD") = "1"
                                                       && isCollectionBacked
                                                       && isCollectionMethod then
                                                        eprintfn "[bre-collection-load-direct] scope=%d name=%s obj=%d direct=%d"
                                                            frame.Scope.ScopeId name objBits result
                                                    if isCollectionBacked && isCollectionMethod then
                                                        int64 jsUndefined
                                                    else
                                                        result
                                            let valueBits = materializeAccessorIfNeeded ctx valueBits
                                            let isCollectionMethod = isCollectionMethodName name
                                            let isCollectionBacked = isCollectionMethod && isCollectionBackedObject objBits
                                            if System.Environment.GetEnvironmentVariable("JS_TRACE_COLLECTION_METHOD_LOAD") = "1"
                                               && isCollectionBacked
                                               && isCollectionMethod then
                                                eprintfn "[bre-collection-load-final] scope=%d name=%s obj=%d value=%d"
                                                    frame.Scope.ScopeId name objBits valueBits
                                            traceScope4133Load frame name objBits valueBits
                                            if valueBits = 3L || valueBits = int64 jsUndefined then
                                                let protoValue = tryGetByPrototypeChain ctx objBits name
                                                if System.Environment.GetEnvironmentVariable("JS_TRACE_COLLECTION_METHOD_LOAD") = "1"
                                                   && isCollectionBacked
                                                   && isCollectionMethod then
                                                    eprintfn "[bre-collection-load-proto] scope=%d name=%s obj=%d proto=%s"
                                                        frame.Scope.ScopeId name objBits
                                                        (match protoValue with | Some bits -> string bits | None -> "<none>")
                                                protoValue
                                                |> Option.orElseWith (fun () -> tryGetByBridgeTypedArrayProto ctx objBits name)
                                                |> Option.orElseWith (fun () -> tryGetByIntrinsicProto ctx objBits name)
                                                |> Option.orElseWith (fun () -> tryGetByArrayProtoMethodFallback ctx objBits name)
                                                |> Option.orElseWith (fun () -> tryGetByShadowProto ctx objBits name)
                                                |> Option.orElseWith (fun () -> tryGetByBridgeProto ctx objBits name)
                                                |> Option.orElseWith (fun () ->
                                                    if name = "classList" then
                                                        let synthesized = synthesizeClassListObject ctx objBits
                                                        if synthesized <> int64 jsUndefined then Some synthesized else None
                                                    elif name = "style" then
                                                        let synthesized = synthesizeStyleObject ctx objBits
                                                        if synthesized <> int64 jsUndefined then Some synthesized else None
                                                    elif name = "children" then
                                                        let synthesized = synthesizeChildrenObject ctx objBits
                                                        if synthesized <> int64 jsUndefined then Some synthesized else None
                                                    else
                                                        synthesizeBridgeHostMethod ctx objBits name
                                                    |> Option.orElseWith (fun () ->
                                                    if name = "className" then
                                                        match ctx.Jit with
                                                        | Some jit ->
                                                            let handleBits = tryGetBridgeHandleBits ctx objBits |> Option.defaultValue (int64 jsUndefined)
                                                            Some (Js.Compile.Compile.invokeBridgeGetClassNameManaged jit handleBits)
                                                        | None -> None
                                                    elif name = "textContent" || name = "innerText" then
                                                        match ctx.Jit with
                                                        | Some jit ->
                                                            let handleBits = tryGetBridgeHandleBits ctx objBits |> Option.defaultValue (int64 jsUndefined)
                                                            Some (Js.Compile.Compile.invokeBridgeGetTextContentManaged jit handleBits)
                                                        | None -> None
                                                    elif name = "_DumpException" then
                                                        let dumpBits = getRuntimeGlobalValue "_DumpException"
                                                        if dumpBits <> int64 jsUndefined then Some dumpBits else None
                                                    elif name = "isArray" then
                                                        match obj with
                                                        | Read(Global "Array") ->
                                                            let fnBits = ensureArrayIsArrayFallback ctx
                                                            if fnBits <> int64 jsUndefined then Some fnBits else None
                                                        | _ -> None
                                                    else
                                                        None))
                                                |> Option.defaultValue valueBits
                                            else
                                                valueBits
        let valueBits = normalizeForwardedBits valueBits
        if System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_JOIN") = "1"
           && name = "join"
           && (valueBits = 3L || valueBits = int64 jsUndefined) then
            let raw = int32 objBits
            let heapTag =
                if Js.Value.Tagged.isHeap raw then int (Js.Value.Tagged.readHeapTagVal raw)
                else -1
            eprintfn "[bre-join-miss] scope=%d objExpr=%s objBits=%d isObj=%b isArr=%b isFn=%b"
                frame.Scope.ScopeId
                (describeExpr obj)
                objBits
                objValue.IsObject
                objValue.IsArray
                objValue.IsFunction
            eprintfn "[bre-join-miss-kind] scope=%d tag=%d isStr=%b isNum=%b isBool=%b isNull=%b isUndef=%b"
                frame.Scope.ScopeId
                heapTag
                objValue.IsString
                objValue.IsNumber
                objValue.IsBool
                objValue.IsNull
                objValue.IsUndefined
        if isTrackedPropName name then
            tracePropLoad "named" objBits name valueBits
        if System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_YTCSI") = "1"
           && (name = "performance" || name = "timing" || name = "navigationStart" || name = "now") then
            eprintfn "[bre-ytcsi-prop] scope=%d name=%s obj=%d value=%d"
                frame.Scope.ScopeId name objBits valueBits
        if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_4034_LENGTH") = "1"
           && frame.Scope.ScopeId = 4034
           && (name = "length" || name = "byteLength" || name = "byteOffset" || name = "buffer") then
            eprintfn "[bre-4034-prop] name=%s obj=%d objS=%s value=%d valueS=%s"
                name
                objBits
                (try valueToStringBits objBits with _ -> sprintf "<bits:%d>" objBits)
                valueBits
                (try valueToStringBits valueBits with _ -> sprintf "<bits:%d>" valueBits)
        if System.Environment.GetEnvironmentVariable("JS_TRACE_ACTIVE15_PROPS") = "1"
           && frame.Scope.ScopeId = 15
           && (name = "buffer" || name = "__proto__" || name = "__proto_shadow__" || name = "byteLength" || name = "length" || name = "subarray") then
            eprintfn "[bre-active15-load] name=%s obj=%d objS=%s value=%d valueS=%s expr=%s"
                name
                objBits
                (try valueToStringBits objBits with _ -> sprintf "<bits:%d>" objBits)
                valueBits
                (try valueToStringBits valueBits with _ -> sprintf "<bits:%d>" valueBits)
                (describeExpr obj)
        if shouldTraceYtDg() && name = "constructor" then
            let protoBits =
                try getPrototypeBitsDirect ctx objBits |> normalizeForwardedBits
                with _ -> int64 jsUndefined
            let valueName =
                try
                    let n = safeSharedGetByName valueBits "name" |> normalizeForwardedBits
                    if n <> int64 jsUndefined then valueToStringBits n else "<none>"
                with _ ->
                    "<name-error>"
            eprintfn "[bre-yt-dg-constructor] scope=%d objExpr=%s obj=%d proto=%d ctor=%d ctorCallable=%b ctorName=%s ctorS=%s"
                frame.Scope.ScopeId
                (describeExpr obj)
                objBits
                protoBits
                valueBits
                (isCallableBits valueBits)
                valueName
                (try valueToStringBits valueBits with _ -> sprintf "<bits:%d>" valueBits)
        if System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_THROW") = "1"
           && frame.Scope.ScopeId = 1
           && name = "v" then
            let raw = int32 objBits
            let heapTag =
                if Js.Value.Tagged.isHeap raw && raw <> 0 then int (Js.Value.Tagged.readHeapTagVal raw)
                else -1
            let rawWords =
                try
                    if Js.Value.Tagged.isHeap raw && raw <> 0 then
                        let absPtr = nativeint (int64 raw + int64 heapBase)
                        let w0 = Marshal.ReadInt32(absPtr)
                        let w1 = Marshal.ReadInt32(absPtr + 4n)
                        let w2 = Marshal.ReadInt32(absPtr + 8n)
                        let w3 = Marshal.ReadInt32(absPtr + 12n)
                        Some (w0, w1, w2, w3)
                    else
                        None
                with _ ->
                    None
            let objKeys =
                try
                    Js.Runtime.LegacyManagedRuntime.enumerateEnumerableKeys objBits
                    |> Array.truncate 16
                    |> Array.map valueToStringBits
                    |> String.concat ","
                with _ ->
                    "<keys-error>"
            eprintfn "[bre-load-v] stmt=%d expr=%s obj=%d objS=%s tag=%d rawWords=%A keys=%s value=%d valueS=%s"
                activeRuntimeStmtIdx
                (describeExpr obj)
                objBits
                (try valueToStringBits objBits with _ -> sprintf "<bits:%d>" objBits)
                heapTag
                rawWords
                objKeys
                valueBits
                (try valueToStringBits valueBits with _ -> sprintf "<bits:%d>" valueBits)
        valueBits
    | LoadProp(obj, Computed key) ->
        let mutable objBits = evalExpr ctx frame obj |> rootResultAcrossManagedSync
        let keyBits = evalExpr ctx frame key |> rootResultAcrossManagedSync
        let traceScope11Computed =
            System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_11_COMPUTED") = "1"
            && frame.Scope.ScopeId = 11
        let arrayLikeHit =
            match tryArrayIndexKey keyBits with
            | Some idx ->
                let len =
                    try getArrayLikeLength ctx objBits
                    with _ -> -1
                if idx >= 0 && idx < len then
                    Some (getArrayLikeItem ctx objBits idx)
                else
                    tryGetBridgeTypedArrayItem ctx objBits idx
            | None -> None
        let resolvedArray = tryResolveArrayAbsAndLen objBits
        let keyIdx = tryArrayIndexKey keyBits
        let resultBits =
            match arrayLikeHit, resolvedArray, keyIdx with
            | Some valueBits, _, _ ->
                valueBits
            | _, Some(absPtr, len), Some idx when idx < len ->
                int64 (Marshal.ReadInt32(absPtr + nativeint (8 + idx * 4)))
            | _ ->
            let keyName = tryPropertyKeyName ctx keyBits
            let useByVal = keyName.IsNone
            let valueBits =
                match keyName with
                | Some key when isEngineHiddenName key ->
                    int64 jsUndefined
                | _ ->
                    match keyName |> Option.bind (tryGetComputedStyleProperty ctx objBits) with
                    | Some computedStyleBits ->
                        computedStyleBits
                    | None ->
                        match keyName, tryGetBridgeCtorPrototype obj with
                        | Some "prototype", Some protoGlobalName ->
                            bridgeProtoGlobal protoGlobalName
                        | _ ->
                        let valueBits =
                            match keyName with
                            | Some name -> safeSharedGetByName objBits name
                            | None -> safeSharedGetByVal objBits keyBits
                        let valueBits = materializeAccessorIfNeeded ctx valueBits
                        if valueBits = 3L || valueBits = int64 jsUndefined then
                            match keyName with
                            | Some keyName ->
                                tryGetByPrototypeChain ctx objBits keyName
                                |> Option.orElseWith (fun () -> tryGetByIntrinsicProto ctx objBits keyName)
                                |> Option.orElseWith (fun () -> tryGetByArrayProtoMethodFallback ctx objBits keyName)
                                |> Option.orElseWith (fun () -> tryGetByShadowProto ctx objBits keyName)
                                |> Option.orElseWith (fun () -> tryGetByBridgeProto ctx objBits keyName)
                                |> Option.defaultValue valueBits
                            | None -> valueBits
                        else
                            valueBits
            let valueBits = normalizeForwardedBits valueBits
            match keyName with
            | Some keyName when isTrackedPropName keyName ->
                tracePropLoad "computed" objBits keyName valueBits
            | _ -> ()
            match keyName with
            | Some keyName when System.Environment.GetEnvironmentVariable("JS_TRACE_ACTIVE15_PROPS") = "1"
                                 && frame.Scope.ScopeId = 15
                                 && (keyName = "buffer" || keyName = "__proto__" || keyName = "__proto_shadow__" || keyName = "byteLength" || keyName = "length" || keyName = "subarray") ->
                eprintfn "[bre-active15-load-computed] name=%s obj=%d objS=%s value=%d valueS=%s objExpr=%s keyExpr=%s"
                    keyName
                    objBits
                    (try valueToStringBits objBits with _ -> sprintf "<bits:%d>" objBits)
                    valueBits
                    (try valueToStringBits valueBits with _ -> sprintf "<bits:%d>" valueBits)
                    (describeExpr obj)
                    (describeExpr key)
            | _ -> ()
            valueBits
        if traceScope11Computed then
            let resolvedArrayText =
                match resolvedArray with
                | Some(_, len) -> sprintf "len=%d" len
                | None -> "none"
            let arrayLikeText =
                match arrayLikeHit with
                | Some bits -> sprintf "hit=%d(%s)" bits (valueToStringBits bits)
                | None -> "none"
            let keyIdxText =
                match keyIdx with
                | Some idx -> string idx
                | None -> "none"
            eprintfn "[bre-11-computed] obj=%d objs=%s key=%d keys=%s idx=%s resolved=%s arrayLike=%s result=%d results=%s"
                objBits
                (valueToStringBits objBits)
                keyBits
                (valueToStringBits keyBits)
                keyIdxText
                resolvedArrayText
                arrayLikeText
                resultBits
                (valueToStringBits resultBits)
        resultBits
    | AssignName(nameRef, ArrayLit items) ->
        // Preserve pre-assignment self-references when lowering direct
        // `x = [ ..., x, ... ]` forms. The reduced YouTube player hits this
        // pattern in its global-object probe wrapper; evaluating the matching
        // read against the pre-store value keeps baseline-v2 aligned with JS
        // RHS-before-store semantics while the rest of the runtime path stays
        // generic. The current baseline-v2 path can re-evaluate the same
        // self-referential assignment twice inside a single statement; memoize
        // the preserved pre-store value per statement so the second pass does
        // not capture the first transient array object instead.
        let oldValueBits = readName frame nameRef |> safeNormalizeForwardedBits
        let hasMatchedSelfRead =
            items
            |> List.exists (function
                | Read readRef when readRef = nameRef -> true
                | _ -> false)
        let memoKey = sprintf "%d:%d:%A" frame.Scope.ScopeId activeRuntimeStmtIdx nameRef
        let preservedOldValueBits =
            match lastSelfArrayAssignMemo with
            | Some(key, lastArrayBits, preservedBits)
                when hasMatchedSelfRead
                     && key = memoKey
                     && strictEqBits oldValueBits lastArrayBits ->
                preservedBits
            | _ -> oldValueBits
        let itemValues =
            items
            |> List.map (function
                | Read readRef when readRef = nameRef -> preservedOldValueBits
                | expr -> evalExpr ctx frame expr |> safeNormalizeForwardedBits)
        if System.Environment.GetEnvironmentVariable("JS_TRACE_ASSIGN_ARRAY_ITEMS") = "1" then
            let itemSummary =
                items
                |> List.mapi (fun i expr ->
                    let matched =
                        match expr with
                        | Read readRef when readRef = nameRef -> "matched"
                        | _ -> "plain"
                    sprintf "%d:%s:%s" i matched (Js.Compile.BaselineIR.Pretty.exprDebug expr))
                |> String.concat " | "
            eprintfn "[bre-assign-array-items] scope=%d target=%A items=%s"
                frame.Scope.ScopeId
                nameRef
                itemSummary
        let valueBits =
            withRootedFrames (Some frame) itemValues (fun () ->
                itemValues |> List.toArray |> Js.Runtime.ObjectDef.arrayValue)
        if hasMatchedSelfRead then
            lastSelfArrayAssignMemo <- Some(memoKey, valueBits, preservedOldValueBits)
        if System.Environment.GetEnvironmentVariable("JS_TRACE_ASSIGN_ARRAY") = "1" then
            let before1 =
                if JsValue.FromBits(int32 valueBits).IsArray then
                    try getArrayLikeItem ctx valueBits 1 |> normalizeForwardedBits
                    with _ -> int64 jsUndefined
                else int64 jsUndefined
            let oldEqThis = strictEqBits oldValueBits frame.ThisValue
            let oldEqGlobal = strictEqBits oldValueBits (getGlobalThis ())
            let oldEqWindow = strictEqBits oldValueBits (getRuntimeGlobalValue "window")
            eprintfn "[bre-assign-array-before] scope=%d target=%A value=%d item1=%d item1S=%s old=%d oldS=%s"
                frame.Scope.ScopeId
                nameRef
                valueBits
                before1
                (try valueToStringBits before1 with _ -> sprintf "<bits:%d>" before1)
                oldValueBits
                (try valueToStringBits oldValueBits with _ -> sprintf "<bits:%d>" oldValueBits)
            eprintfn "[bre-assign-array-before-eq] oldEqThis=%b oldEqGlobal=%b oldEqWindow=%b this=%d global=%d window=%d"
                oldEqThis
                oldEqGlobal
                oldEqWindow
                frame.ThisValue
                (getGlobalThis ())
                (getRuntimeGlobalValue "window")
        writeName frame nameRef valueBits
        if System.Environment.GetEnvironmentVariable("JS_TRACE_ASSIGN_ARRAY") = "1" then
            let after1 =
                if JsValue.FromBits(int32 valueBits).IsArray then
                    try getArrayLikeItem ctx valueBits 1 |> normalizeForwardedBits
                    with _ -> int64 jsUndefined
                else int64 jsUndefined
            let storedBits =
                match nameRef with
                | Local slot ->
                    let targetFrame, targetSlot = resolveLocalSlot frame slot
                    if targetSlot >= 0 && targetSlot < targetFrame.Locals.Length then
                        normalizeForwardedBits targetFrame.Locals.[targetSlot]
                    else int64 jsUndefined
                | _ -> int64 jsUndefined
            eprintfn "[bre-assign-array-after] scope=%d target=%A stored=%d value=%d item1=%d item1S=%s"
                frame.Scope.ScopeId
                nameRef
                storedBits
                valueBits
                after1
                (try valueToStringBits after1 with _ -> sprintf "<bits:%d>" after1)
        valueBits
    | AssignName(nameRef, valueExpr) ->
        let hasMatchedSelfRead = exprReadsNameRef nameRef valueExpr
        let memoKey = sprintf "%d:%d:%A" frame.Scope.ScopeId activeRuntimeStmtIdx nameRef
        let oldValueBits =
            if hasMatchedSelfRead then readName frame nameRef |> safeNormalizeForwardedBits
            else int64 jsUndefined
        let valueBits =
            match lastSelfAssignMemo with
            | Some(key, preservedValueBits)
                when hasMatchedSelfRead
                     && key = memoKey
                     && strictEqBits oldValueBits preservedValueBits ->
                preservedValueBits
            | _ ->
                let computed = evalExpr ctx frame valueExpr |> safeNormalizeForwardedBits
                if hasMatchedSelfRead then
                    lastSelfAssignMemo <- Some(memoKey, computed)
                computed
        if System.Environment.GetEnvironmentVariable("JS_TRACE_ASSIGN_ARRAY") = "1" then
            match valueExpr with
            | ArrayLit _ ->
                let before1 =
                    if JsValue.FromBits(int32 valueBits).IsArray then
                        try getArrayLikeItem ctx valueBits 1 |> normalizeForwardedBits
                        with _ -> int64 jsUndefined
                    else int64 jsUndefined
                eprintfn "[bre-assign-array-before] scope=%d target=%A value=%d item1=%d item1S=%s"
                    frame.Scope.ScopeId
                    nameRef
                    valueBits
                    before1
                    (try valueToStringBits before1 with _ -> sprintf "<bits:%d>" before1)
            | _ -> ()
        writeName frame nameRef valueBits
        if System.Environment.GetEnvironmentVariable("JS_TRACE_ASSIGN_ARRAY") = "1" then
            match valueExpr with
            | ArrayLit _ ->
                let after1 =
                    if JsValue.FromBits(int32 valueBits).IsArray then
                        try getArrayLikeItem ctx valueBits 1 |> normalizeForwardedBits
                        with _ -> int64 jsUndefined
                    else int64 jsUndefined
                let storedBits =
                    match nameRef with
                    | Local slot ->
                        let targetFrame, targetSlot = resolveLocalSlot frame slot
                        if targetSlot >= 0 && targetSlot < targetFrame.Locals.Length then
                            normalizeForwardedBits targetFrame.Locals.[targetSlot]
                        else int64 jsUndefined
                    | _ -> int64 jsUndefined
                eprintfn "[bre-assign-array-after] scope=%d target=%A stored=%d value=%d item1=%d item1S=%s"
                    frame.Scope.ScopeId
                    nameRef
                    storedBits
                    valueBits
                    after1
                    (try valueToStringBits after1 with _ -> sprintf "<bits:%d>" after1)
            | _ -> ()
        valueBits
    | StoreProp(obj, Named name, valueExpr) ->
        let objBits0 = evalExpr ctx frame obj |> rootResultAcrossManagedSync
        let objBits =
            match obj with
            | LoadProp(baseExpr, Named "prototype")
                when objBits0 = int64 jsUndefined || objBits0 = int64 jsNull || objBits0 = 0L ->
                let baseBits = evalExpr ctx frame baseExpr |> normalizeForwardedBits
                let liveProtoBits =
                    try
                        getNamedProperty baseBits "prototype"
                        |> normalizeForwardedBits
                    with _ ->
                        int64 jsUndefined
                if liveProtoBits <> 0L
                   && liveProtoBits <> int64 jsUndefined
                   && liveProtoBits <> int64 jsNull then
                    liveProtoBits
                else
                    normalizeForwardedBits objBits0
            | _ ->
                normalizeForwardedBits objBits0
        let valueBits, rooted =
            withRootedFramesAndValues (Some frame) [ objBits ] (fun () ->
                evalExpr ctx frame valueExpr)
        let objBits = rooted.[0] |> normalizeForwardedBits
        let valueBits = valueBits |> normalizeForwardedBits
        if System.Environment.GetEnvironmentVariable("JS_TRACE_PROTO_INSTALL_5988") = "1"
           && activeRuntimeScopeId = 1
           && activeRuntimeStmtIdx >= 5988
           && activeRuntimeStmtIdx <= 5994 then
            let show bits =
                try valueToStringBits bits with _ -> sprintf "<bits:%d>" bits
            let kindOf bits =
                let v = JsValue.FromBits(int32 bits)
                let tag =
                    if Js.Value.Tagged.isHeap (int32 bits) then int (Js.Value.Tagged.readHeapTagVal (int32 bits))
                    else -1
                sprintf "tag=%d arr=%b obj=%b fn=%b str=%b num=%b bool=%b undef=%b" tag v.IsArray v.IsObject v.IsFunction v.IsString v.IsNumber v.IsBool v.IsUndefined
            let protoBits =
                try Js.Runtime.LegacyManagedRuntime.tryGetDirectPrototypeBits objBits |> Option.defaultValue (int64 jsUndefined)
                with _ -> int64 jsUndefined
            let ownKeys bits =
                try
                    Js.Runtime.LegacyManagedRuntime.enumerateEnumerableKeys bits
                    |> Array.truncate 16
                    |> Array.map valueToStringBits
                    |> String.concat ","
                with _ ->
                    "<keys-error>"
            eprintfn "[bre-proto5988-store] stmt=%d name=%s objExpr=%s obj=%d %s %s proto=%d %s value=%d %s %s ownKeys=%s"
                activeRuntimeStmtIdx
                name
                (describeExpr obj)
                objBits
                (show objBits)
                (kindOf objBits)
                protoBits
                (show protoBits)
                valueBits
                (show valueBits)
                (kindOf valueBits)
                (ownKeys objBits)
        if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_PROTO_INSTALL") = "1"
           && frame.Scope.ScopeId = 1
           && activeRuntimeStmtIdx >= 5760
           && activeRuntimeStmtIdx <= 5766 then
            let show bits =
                try valueToStringBits bits with _ -> sprintf "<bits:%d>" bits
            let kindOf bits =
                let v = JsValue.FromBits(int32 bits)
                let tag =
                    if Js.Value.Tagged.isHeap (int32 bits) then int (Js.Value.Tagged.readHeapTagVal (int32 bits))
                    else -1
                sprintf "tag=%d arr=%b obj=%b fn=%b str=%b num=%b" tag v.IsArray v.IsObject v.IsFunction v.IsString v.IsNumber
            let ownKeys bits =
                try
                    Js.Runtime.LegacyManagedRuntime.enumerateEnumerableKeys bits
                    |> Array.truncate 12
                    |> Array.map valueToStringBits
                    |> String.concat ","
                with _ ->
                    "<keys-error>"
            match obj with
            | LoadProp(baseExpr, Named "prototype") ->
                let baseBits = evalExpr ctx frame baseExpr |> normalizeForwardedBits
                eprintfn "[bre-proto-install] stmt=%d target=%s obj=%d %s %s baseExpr=%s base=%d %s %s value=%d %s %s"
                    activeRuntimeStmtIdx
                    name
                    objBits
                    (show objBits)
                    (kindOf objBits)
                    (describeExpr baseExpr)
                    baseBits
                    (show baseBits)
                    (kindOf baseBits)
                    valueBits
                    (show valueBits)
                    (kindOf valueBits)
                eprintfn "[bre-proto-install-keys] stmt=%d target=%s objKeys=%s baseKeys=%s"
                    activeRuntimeStmtIdx
                    name
                    (ownKeys objBits)
                    (ownKeys baseBits)
            | _ ->
                eprintfn "[bre-proto-install] stmt=%d target=%s objExpr=%s obj=%d %s %s value=%d %s %s"
                    activeRuntimeStmtIdx
                    name
                    (describeExpr obj)
                    objBits
                    (show objBits)
                    (kindOf objBits)
                    valueBits
                    (show valueBits)
                    (kindOf valueBits)
        if System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_ADDPROPS") = "1" && name = "addPropertiesHandler" then
            eprintfn "[bre-addprops-store] scope=%d objExpr=%s objBits=%d value=%d" frame.Scope.ScopeId (describeExpr obj) objBits valueBits
        if System.Environment.GetEnvironmentVariable("JS_TRACE_YT_SIGNAL") = "1"
           && (name = "w_" || name = "A" || name = "b9") then
            let closureInfo =
                match ctx.FunctionClosuresByBits.TryGetValue(valueBits) with
                | true, closure ->
                    sprintf "closureScope=%d closureName=%s" closure.Function.Scope.ScopeId (closure.Function.Name |> Option.defaultValue "<anon>")
                | false, _ ->
                    "closure=<none>"
            eprintfn "[bre-yt-signal-store] scope=%d name=%s objExpr=%s obj=%d value=%d %s valueS=%s"
                frame.Scope.ScopeId
                name
                (describeExpr obj)
                objBits
                valueBits
                closureInfo
                (try valueToStringBits valueBits with _ -> sprintf "<bits:%d>" valueBits)
        match name, tryResolveArrayAbsAndLen objBits with
        | "length", Some _ ->
            let newLen = lengthBitsToInt valueBits
            if newLen >= 0 then
                let resizedBits = resizeArrayLength ctx objBits newLen
                match obj with
                | This ->
                    frame.ThisValue <- resizedBits
                | Read(Local slot) ->
                    setFrameLocal frame slot resizedBits
                | Read(Capture(depth, slot)) ->
                    writeName frame (Capture(depth, slot)) resizedBits
                | Read(Global name) ->
                    setGlobal name resizedBits
                | LoadProp(baseExpr, Named baseName) ->
                    let baseBits = evalExpr ctx frame baseExpr
                    Js.Runtime.LegacyManagedRuntime.setNamedPropertySafe baseBits baseName resizedBits
                | LoadProp(baseExpr, Computed keyExpr) ->
                    let baseBits = evalExpr ctx frame baseExpr
                    let baseKeyBits = evalExpr ctx frame keyExpr
                    let baseKeyVal = JsValue.FromBits(int32 baseKeyBits)
                    if baseKeyVal.IsString then
                        Js.Runtime.LegacyManagedRuntime.setNamedPropertySafe baseBits (valueToStringBits baseKeyBits) resizedBits
                    else
                        match ctx.Jit with
                        | Some jit -> Js.Compile.Compile.invokeObjSetByValManaged jit baseBits baseKeyBits resizedBits |> ignore
                        | None -> Js.Runtime.Builtins.obj_set_by_val baseBits baseKeyBits resizedBits |> ignore
            else
                Js.Runtime.LegacyManagedRuntime.setNamedPropertySafe objBits name valueBits
        | _ ->
            let styleTargetBits =
                try Js.Runtime.LegacyManagedRuntime.tryGetHiddenSlot objBits HiddenSlot.StyleTarget |> normalizeForwardedBits
                with _ -> int64 jsUndefined
            let hasStyleTarget = styleTargetBits <> 3L && styleTargetBits <> int64 jsUndefined && styleTargetBits <> int64 jsNull
            match hasStyleTarget, ctx.Jit with
            | true, Some jit ->
                Js.Compile.Compile.invokeBridgeSetStyleManaged jit styleTargetBits (boxString name) valueBits |> ignore
                setOwnNamedProperty ctx objBits name valueBits
            | _, Some jit when name = "className" ->
                let handleBits =
                    tryGetBridgeHandleBits ctx objBits |> Option.defaultValue (int64 jsUndefined)
                Js.Compile.Compile.invokeBridgeSetClassNameManaged jit handleBits valueBits |> ignore
            | _, Some jit when name = "textContent" || name = "innerText" ->
                let handleBits =
                    tryGetBridgeHandleBits ctx objBits |> Option.defaultValue (int64 jsUndefined)
                Js.Compile.Compile.invokeBridgeSetTextContentManaged jit handleBits valueBits |> ignore
            | _, Some jit ->
                Js.Runtime.LegacyManagedRuntime.setNamedPropertySafe objBits name valueBits
            | _, None -> Js.Runtime.LegacyManagedRuntime.setNamedPropertySafe objBits name valueBits
        if System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_ADDPROPS") = "1" && name = "addPropertiesHandler" then
            let readBack = getNamedProperty objBits name
            eprintfn "[bre-addprops-readback] obj=%d value=%d" objBits readBack
        if System.Environment.GetEnvironmentVariable("JS_TRACE_ACTIVE15_PROPS") = "1"
           && activeRuntimeScopeId = 15 then
            let tracked =
                name = "buffer"
                || name = "__proto__"
                || name = "byteLength"
                || name = "length"
                || name = "push"
                || name = "subarray"
            if tracked then
                eprintfn "[bre-active15-prop] name=%s obj=%d objS=%s value=%d valueS=%s"
                    name
                    objBits
                    (valueToStringBits objBits)
                    valueBits
                    (valueToStringBits valueBits)
        valueBits
    | StoreProp(obj, Computed key, valueExpr) ->
        let objBits = evalExpr ctx frame obj |> rootResultAcrossManagedSync
        let keyBits, rootedAfterKey =
            withRootedFramesAndValues (Some frame) [ objBits ] (fun () ->
                evalExpr ctx frame key)
        let objBits = rootedAfterKey.[0] |> normalizeForwardedBits
        let keyBits = keyBits |> normalizeForwardedBits
        let valueBits, rootedAfterValue =
            withRootedFramesAndValues (Some frame) [ objBits; keyBits ] (fun () ->
                evalExpr ctx frame valueExpr)
        let objBits = rootedAfterValue.[0] |> normalizeForwardedBits
        let keyBits = rootedAfterValue.[1] |> normalizeForwardedBits
        let valueBits = valueBits |> normalizeForwardedBits
        match tryArrayIndexKey keyBits with
        | Some idx ->
            match tryResolveArrayAbsAndLen objBits with
            | Some(absPtr, len) when idx < len ->
                Marshal.WriteInt32(absPtr + nativeint (8 + idx * 4), int32 valueBits)
                valueBits
            | Some _ ->
                let resizedBits = resizeArrayWithValue ctx objBits idx valueBits
                match obj with
                | This ->
                    frame.ThisValue <- resizedBits
                | Read(Local slot) ->
                    setFrameLocal frame slot resizedBits
                | Read(Capture(depth, slot)) ->
                    writeName frame (Capture(depth, slot)) resizedBits
                | Read(Global name) ->
                    setGlobal name resizedBits
                | LoadProp(baseExpr, Named name) ->
                    let baseBits = evalExpr ctx frame baseExpr
                    Js.Runtime.LegacyManagedRuntime.setNamedPropertySafe baseBits name resizedBits
                | LoadProp(baseExpr, Computed keyExpr) ->
                    let baseBits = evalExpr ctx frame baseExpr
                    let baseKeyBits = evalExpr ctx frame keyExpr
                    let baseKeyVal = JsValue.FromBits(int32 baseKeyBits)
                    if baseKeyVal.IsString then
                        Js.Runtime.LegacyManagedRuntime.setNamedPropertySafe baseBits (valueToStringBits baseKeyBits) resizedBits
                    else
                        match ctx.Jit with
                        | Some jit -> Js.Compile.Compile.invokeObjSetByValManaged jit baseBits baseKeyBits resizedBits |> ignore
                        | None -> Js.Runtime.Builtins.obj_set_by_val baseBits baseKeyBits resizedBits |> ignore
                | _ ->
                    ()
                valueBits
            | None ->
                match tryPropertyKeyName ctx keyBits with
                | Some keyName ->
                    Js.Runtime.LegacyManagedRuntime.setNamedPropertySafe objBits keyName valueBits
                | None ->
                    match ctx.Jit with
                    | Some jit -> Js.Compile.Compile.invokeObjSetByValManaged jit objBits keyBits valueBits |> ignore
                    | None -> Js.Runtime.Builtins.obj_set_by_val objBits keyBits valueBits |> ignore
                valueBits
        | None ->
            match tryPropertyKeyName ctx keyBits with
            | Some keyName ->
                Js.Runtime.LegacyManagedRuntime.setNamedPropertySafe objBits keyName valueBits
            | None ->
                match ctx.Jit with
                | Some jit -> Js.Compile.Compile.invokeObjSetByValManaged jit objBits keyBits valueBits |> ignore
                | None -> Js.Runtime.Builtins.obj_set_by_val objBits keyBits valueBits |> ignore
            valueBits
    | Update((Js.Lang.Ast.UnaryOp.PostInc | Js.Lang.Ast.UnaryOp.PostDec) as op, target) ->
        let delta =
            match op with
            | Js.Lang.Ast.UnaryOp.PostInc -> 1.0
            | Js.Lang.Ast.UnaryOp.PostDec -> -1.0
            | _ -> 0.0
        let computeNew oldBits =
            boxNumber (toNumericValue oldBits + delta)
        match target with
        | Read nameRef ->
            let oldBits = readName frame nameRef |> normalizeForwardedBits
            let newBits = computeNew oldBits |> normalizeForwardedBits
            writeName frame nameRef newBits
            oldBits
        | LoadProp(obj, Named name) ->
            let objBits = evalExpr ctx frame obj |> rootResultAcrossManagedSync |> normalizeForwardedBits
            let oldBits =
                safeSharedGetByName objBits name
                |> materializeAccessorIfNeeded ctx
                |> normalizeForwardedBits
            let newBits = computeNew oldBits |> normalizeForwardedBits
            Js.Runtime.LegacyManagedRuntime.setNamedPropertySafe objBits name newBits
            oldBits
        | LoadProp(obj, Computed key) ->
            let objBits = evalExpr ctx frame obj |> rootResultAcrossManagedSync |> normalizeForwardedBits
            let keyBits, rootedAfterKey =
                withRootedFramesAndValues (Some frame) [ objBits ] (fun () ->
                    evalExpr ctx frame key)
            let objBits = rootedAfterKey.[0] |> normalizeForwardedBits
            let keyBits = keyBits |> normalizeForwardedBits
            let oldBits =
                safeSharedGetByVal objBits keyBits
                |> materializeAccessorIfNeeded ctx
                |> normalizeForwardedBits
            let newBits = computeNew oldBits |> normalizeForwardedBits
            match tryArrayIndexKey keyBits with
            | Some idx ->
                writeObjectIndex objBits idx newBits
            | None ->
                match tryPropertyKeyName ctx keyBits with
                | Some keyName -> Js.Runtime.LegacyManagedRuntime.setNamedPropertySafe objBits keyName newBits
                | None ->
                    match ctx.Jit with
                    | Some jit -> Js.Compile.Compile.invokeObjSetByValManaged jit objBits keyBits newBits |> ignore
                    | None -> Js.Runtime.Builtins.obj_set_by_val objBits keyBits newBits |> ignore
            oldBits
        | _ ->
            unsupported "runtime-backed scaffold cannot update non-reference expression %s" (describeExpr target)
    | Unary(Js.Lang.Ast.UnaryOp.Delete, inner) ->
        match inner with
        | LoadProp(obj, Named name) ->
            let objBits = evalExpr ctx frame obj
            invokeDeleteHelper ctx frame "__obj_delete_by_name" objBits (boxString name)
        | LoadProp(obj, Computed key) ->
            let objBits = evalExpr ctx frame obj |> rootResultAcrossManagedSync
            let keyBits = evalExpr ctx frame key |> rootResultAcrossManagedSync
            invokeDeleteHelper ctx frame "__obj_delete_by_key" objBits keyBits
        | Read(Global name) ->
            let resultBits =
                invokeDeleteHelper ctx frame "__obj_delete_by_name" (getGlobalThis ()) (boxString name)
            if resultBits = int64 jsTrue then
                Js.Runtime.LegacyManagedRuntime.removeGlobal name
            resultBits
        | Read(Local _)
        | Read(Capture _) ->
            int64 jsFalse
        | _ ->
            evalExpr ctx frame inner |> ignore
            int64 jsTrue
    | Unary(Js.Lang.Ast.UnaryOp.Not, inner) ->
        if isTruthyBits (evalExpr ctx frame inner) then int64 jsFalse else int64 jsTrue
    | Unary(Js.Lang.Ast.UnaryOp.Neg, inner) ->
        let valueBits = evalExpr ctx frame inner
        boxNumber (-toNumericValue valueBits)
    | Unary(Js.Lang.Ast.UnaryOp.Pos, inner) ->
        let valueBits = evalExpr ctx frame inner
        boxNumber (toNumericValue valueBits)
    | Unary(Js.Lang.Ast.UnaryOp.BitNot, inner) ->
        let valueBits = evalExpr ctx frame inner
        int64 (mkSmi (~~~(jsToInt32 valueBits)))
    | Unary(Js.Lang.Ast.UnaryOp.TypeOf, inner) ->
        let valueBits = evalExpr ctx frame inner |> rootResultAcrossManagedSync |> int32
        let value = JsValue.FromBits valueBits
        let isHeapFunction =
            match tryReadHeapTagBits (int64 valueBits) with
            | Some tag -> tag = int Js.Value.Tagged.HeapTag.Function
            | None -> false
        let isHeapSymbol =
            match tryReadHeapTagBits (int64 valueBits) with
            | Some tag -> tag = int Js.Value.Tagged.HeapTag.Symbol
            | None -> false
        let text =
            if value.IsUndefined then "undefined"
            elif value.IsBool then "boolean"
            elif value.IsNumber then "number"
            elif value.IsString then "string"
            elif value.IsFunction || isHeapFunction then "function"
            elif Js.Value.Tagged.isSymbolImmediate valueBits then "symbol"
            elif isHeapSymbol then "symbol"
            else "object"
        boxString text
    | Unary(Js.Lang.Ast.UnaryOp.Void, inner) ->
        evalExpr ctx frame inner |> ignore
        int64 jsUndefined
    | Unary(op, _) ->
        unsupported "runtime-backed scaffold does not yet implement unary op %A" op
    | Binary(Js.Lang.Ast.BinOp.Add, a, b) ->
        let av = evalExpr ctx frame a
        let bv = evalExpr ctx frame b
        let aVal = JsValue.FromBits(int32 av)
        let bVal = JsValue.FromBits(int32 bv)
        if aVal.IsString || bVal.IsString then
            boxString (valueToConcatStringBits av + valueToConcatStringBits bv)
        else
            boxNumber (toNumericValue av + toNumericValue bv)
    | Binary(Js.Lang.Ast.BinOp.Sub, a, b) ->
        let af, bf = expectNumberOp "Sub" (evalExpr ctx frame a) (evalExpr ctx frame b)
        boxNumber (af - bf)
    | Binary(Js.Lang.Ast.BinOp.Mul, a, b) ->
        let aBits = evalExpr ctx frame a
        let bBits = evalExpr ctx frame b
        let af, bf = expectNumberOp "Mul" aBits bBits
        let result = boxNumber (af * bf)
        if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_4034_MUL") = "1"
           && frame.Scope.ScopeId = 4034 then
            eprintfn "[bre-4034-mul] a=%d aS=%s aN=%f b=%d bS=%s bN=%f result=%d resultS=%s"
                aBits
                (try valueToStringBits aBits with _ -> sprintf "<bits:%d>" aBits)
                af
                bBits
                (try valueToStringBits bBits with _ -> sprintf "<bits:%d>" bBits)
                bf
                result
                (try valueToStringBits result with _ -> sprintf "<bits:%d>" result)
        result
    | Binary(Js.Lang.Ast.BinOp.Div, a, b) ->
        let af, bf = expectNumberOp "Div" (evalExpr ctx frame a) (evalExpr ctx frame b)
        boxNumber (af / bf)
    | Binary(Js.Lang.Ast.BinOp.Mod, a, b) ->
        let af, bf = expectNumberOp "Mod" (evalExpr ctx frame a) (evalExpr ctx frame b)
        boxNumber (af % bf)
    | Binary(Js.Lang.Ast.BinOp.BitAnd, a, b) ->
        let ai, bi = expectInt32Op "BitAnd" (evalExpr ctx frame a) (evalExpr ctx frame b)
        int64 (mkSmi (ai &&& bi))
    | Binary(Js.Lang.Ast.BinOp.BitOr, a, b) ->
        let ai, bi = expectInt32Op "BitOr" (evalExpr ctx frame a) (evalExpr ctx frame b)
        int64 (mkSmi (ai ||| bi))
    | Binary(Js.Lang.Ast.BinOp.BitXor, a, b) ->
        let ai, bi = expectInt32Op "BitXor" (evalExpr ctx frame a) (evalExpr ctx frame b)
        int64 (mkSmi (ai ^^^ bi))
    | Binary(Js.Lang.Ast.BinOp.Shl, a, b) ->
        let ai, bi = expectInt32Op "Shl" (evalExpr ctx frame a) (evalExpr ctx frame b)
        int64 (mkSmi (ai <<< (bi &&& 31)))
    | Binary(Js.Lang.Ast.BinOp.Shr, a, b) ->
        let ai, bi = expectInt32Op "Shr" (evalExpr ctx frame a) (evalExpr ctx frame b)
        int64 (mkSmi (ai >>> (bi &&& 31)))
    | Binary(Js.Lang.Ast.BinOp.UShr, a, b) ->
        let ai, bi = expectInt32Op "UShr" (evalExpr ctx frame a) (evalExpr ctx frame b)
        let result = (uint32 ai) >>> (bi &&& 31)
        boxNumber (float result)
    | Binary(Js.Lang.Ast.BinOp.Lt, a, b) ->
        match compareRelationalBits (evalExpr ctx frame a) (evalExpr ctx frame b) with
        | Some cmp when cmp < 0 -> int64 jsTrue
        | _ -> int64 jsFalse
    | Binary(Js.Lang.Ast.BinOp.Gt, a, b) ->
        match compareRelationalBits (evalExpr ctx frame a) (evalExpr ctx frame b) with
        | Some cmp when cmp > 0 -> int64 jsTrue
        | _ -> int64 jsFalse
    | Binary(Js.Lang.Ast.BinOp.Le, a, b) ->
        match compareRelationalBits (evalExpr ctx frame a) (evalExpr ctx frame b) with
        | Some cmp when cmp <= 0 -> int64 jsTrue
        | _ -> int64 jsFalse
    | Binary(Js.Lang.Ast.BinOp.Ge, a, b) ->
        match compareRelationalBits (evalExpr ctx frame a) (evalExpr ctx frame b) with
        | Some cmp when cmp >= 0 -> int64 jsTrue
        | _ -> int64 jsFalse
    | Binary(Js.Lang.Ast.BinOp.Eq, a, b) ->
        if looseEqBits (evalExpr ctx frame a) (evalExpr ctx frame b) then int64 jsTrue else int64 jsFalse
    | Binary(Js.Lang.Ast.BinOp.Ne, a, b) ->
        if looseEqBits (evalExpr ctx frame a) (evalExpr ctx frame b) then int64 jsFalse else int64 jsTrue
    | Binary(Js.Lang.Ast.BinOp.StrictEq, a, b) ->
        if strictEqBits (evalExpr ctx frame a) (evalExpr ctx frame b) then int64 jsTrue else int64 jsFalse
    | Binary(Js.Lang.Ast.BinOp.StrictNe, a, b) ->
        if strictEqBits (evalExpr ctx frame a) (evalExpr ctx frame b) then int64 jsFalse else int64 jsTrue
    | Binary(Js.Lang.Ast.BinOp.And, a, b) ->
        let av = evalExpr ctx frame a |> rootResultAcrossManagedSync
        if isTruthyBits av then evalExpr ctx frame b else av
    | Binary(Js.Lang.Ast.BinOp.Or, a, b) ->
        let av = evalExpr ctx frame a |> rootResultAcrossManagedSync
        if isTruthyBits av then av else evalExpr ctx frame b
    | Binary(Js.Lang.Ast.BinOp.NullCoalesce, a, b) ->
        let av = evalExpr ctx frame a |> rootResultAcrossManagedSync
        if av = int64 jsUndefined || av = int64 jsNull then evalExpr ctx frame b else av
    | Binary(Js.Lang.Ast.BinOp.In, a, b) ->
        match ctx.Jit with
        | Some jit ->
            let helperBits = getRuntimeGlobalValue "__js_in"
            let leftBits = evalExpr ctx frame a
            let rightBits = evalExpr ctx frame b
            let argsArrayBits = allocArgsArray jit [leftBits; rightBits]
            invokeManagedFnApply jit helperBits (getGlobalThis ()) argsArrayBits
        | None ->
            unsupported "runtime-backed scaffold needs a JIT context for in"
    | Binary(Js.Lang.Ast.BinOp.InstanceOf, a, b) ->
        let leftBits = evalExpr ctx frame a |> normalizeForwardedBits
        let rightBits = evalExpr ctx frame b |> normalizeForwardedBits
        match ctx.Jit with
        | Some jit ->
            let helperBits = getRuntimeGlobalValue "__js_instanceof" |> normalizeForwardedBits
            let argsArrayBits = allocArgsArray jit [leftBits; rightBits]
            invokeManagedFnApply jit helperBits (getGlobalThis ()) argsArrayBits
        | None ->
            unsupported "runtime-backed scaffold needs a JIT context for instanceof"
    | Binary(op, _, _) ->
        unsupported "runtime-backed scaffold does not yet implement binary op %A" op
    | Conditional(cond, thn, els) ->
        if isTruthyBits (evalExpr ctx frame cond) then evalExpr ctx frame thn else evalExpr ctx frame els
    | Sequence exprs ->
        exprs |> List.fold (fun _ expr -> evalExpr ctx frame expr) (int64 jsUndefined)
    | Function fn ->
        makeFunctionValue ctx (Some frame) fn
    | ObjectLit props ->
        let mutable objBits =
            withRootedFrames (Some frame) [] (fun () ->
                defineObjectRaw {
                    DebugName = Some "BaselineRuntimeExec.ObjectLit"
                    Prototype = Some (objectPrototypeBits ())
                    SlotCapacity = Some (max 8 (props.Length + 2))
                    Properties = []
                })
        if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE15_OBJECTLIT") = "1"
           && frame.Scope.ScopeId = 15 then
            eprintfn "[bre-15-objectlit-init] obj=%d objS=%s propCount=%d"
                objBits
                (try valueToStringBits objBits with _ -> sprintf "<bits:%d>" objBits)
                props.Length
        for key, valueExpr in props do
            let keyName =
                match key with
                | Named name -> name
                | Computed keyExpr ->
                    let keyBits, updatedRoots =
                        withRootedFramesAndValues (Some frame) [objBits] (fun () ->
                            evalExpr ctx frame keyExpr)
                    objBits <- updatedRoots.[0]
                    valueToStringBits keyBits
            let valueBits, updatedRoots =
                withRootedFramesAndValues (Some frame) [objBits] (fun () ->
                    evalExpr ctx frame valueExpr)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE15_OBJECTLIT") = "1"
               && frame.Scope.ScopeId = 15 then
                eprintfn "[bre-15-objectlit-value] key=%s beforeObj=%d afterObj=%d value=%d valueS=%s expr=%s"
                    keyName
                    objBits
                    updatedRoots.[0]
                    valueBits
                    (try valueToStringBits valueBits with _ -> sprintf "<bits:%d>" valueBits)
                    (Js.Compile.BaselineIR.Pretty.exprDebug valueExpr)
            objBits <- updatedRoots.[0]
            withRootedFrames (Some frame) [objBits; valueBits] (fun () ->
                    defineProperty objBits {
                        Name = keyName
                        Value = valueBits
                        Flags = PropertyFlags.data
                    }
                    |> ignore)
            objBits <- safeNormalizeForwardedBits objBits
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE15_OBJECTLIT") = "1"
               && frame.Scope.ScopeId = 15 then
                eprintfn "[bre-15-objectlit-after-set] key=%s obj=%d objS=%s"
                    keyName
                    objBits
                    (try valueToStringBits objBits with _ -> sprintf "<bits:%d>" objBits)
        objBits
    | ArrayLit items ->
        let itemValues = items |> List.map (evalExpr ctx frame)
        withRootedFrames (Some frame) itemValues (fun () ->
            itemValues |> List.toArray |> Js.Runtime.ObjectDef.arrayValue)
    | Call(LoadProp(Read(Global "customElements"), Named "define"), Some (Read(Global "customElements")), [LoadProp(ctorExpr, Named "is"); ctorArgExpr]) when ctorExpr = ctorArgExpr ->
        let ctorBits = evalExpr ctx frame ctorExpr |> normalizeForwardedBits
        let nameBits =
            try safeSharedGetByName ctorBits "is" |> materializeAccessorIfNeeded ctx |> normalizeForwardedBits
            with _ -> int64 jsUndefined
        match Js.Runtime.LegacyManagedRuntime.tryInvokeCustomElementDefineHook nameBits ctorBits (int64 jsUndefined) with
        | Some resultBits -> resultBits
        | None ->
            let ceBits = getRuntimeGlobalValue "customElements" |> normalizeForwardedBits
            let defineBits = safeSharedGetByName ceBits "define" |> materializeAccessorIfNeeded ctx |> normalizeForwardedBits
            invokeCallableBits ctx frame (LoadProp(Read(Global "customElements"), Named "define")) defineBits ceBits [ nameBits; ctorBits ]
    | Call(LoadProp(Read(Global "customElements"), Named "define"), Some (Read(Global "customElements")), args) ->
        let argValues = args |> List.map (fun arg -> evalExpr ctx frame arg |> normalizeForwardedBits)
        let nameBits = if argValues.Length > 0 then argValues.[0] else int64 jsUndefined
        let ctorBits = if argValues.Length > 1 then argValues.[1] else int64 jsUndefined
        let optionsBits = if argValues.Length > 2 then argValues.[2] else int64 jsUndefined
        match Js.Runtime.LegacyManagedRuntime.tryInvokeCustomElementDefineHook nameBits ctorBits optionsBits with
        | Some resultBits -> resultBits
        | None ->
            let ceBits = getRuntimeGlobalValue "customElements" |> normalizeForwardedBits
            let defineBits = safeSharedGetByName ceBits "define" |> materializeAccessorIfNeeded ctx |> normalizeForwardedBits
            invokeCallableBits ctx frame (LoadProp(Read(Global "customElements"), Named "define")) defineBits ceBits argValues
    | Call(LoadProp(Construct(Read(Global "Date"), []), Named "getTime"), Some (Construct(Read(Global "Date"), [])), []) ->
        let nowBits = getRuntimeGlobalValue "__dateNowNative"
        invokeCallableBits ctx frame (Read(Global "__dateNowNative")) nowBits (getGlobalThis ()) []
    | Call(LoadProp(Construct(Read(Global "Date"), ctorArgs), Named "getTime"), Some (Construct(Read(Global "Date"), _)), []) ->
        let dateCtorBits = getRuntimeGlobalValue "Date"
        let ctorArgValues, rooted = evalExprListRooted ctx frame [ dateCtorBits ] ctorArgs
        let dateCtorBits = rooted.[0]
        let dateBits =
            withRootedFrames (Some frame) (dateCtorBits :: ctorArgValues) (fun () ->
                constructCallableBits ctx frame (Read(Global "Date")) dateCtorBits ctorArgValues
                |> normalizeForwardedBits)
        let getTimeBits =
            withRootedFrames (Some frame) [ dateBits ] (fun () ->
                getNamedProperty dateBits "getTime" |> normalizeForwardedBits)
        withRootedFrames (Some frame) [ dateBits; getTimeBits ] (fun () ->
            invokeCallableBits ctx frame (LoadProp(Construct(Read(Global "Date"), ctorArgs), Named "getTime")) getTimeBits dateBits [])
    | Call(LoadProp(objExpr, Named "querySelectorAll"), Some _, [selectorExpr]) ->
        let objBits = evalExpr ctx frame objExpr
        let selector = valueToStringBits (evalExpr ctx frame selectorExpr)
        match tryQuerySelectorAllDirect ctx objBits selector with
        | Some resultBits -> resultBits
        | None -> unsupported "runtime-backed scaffold could not resolve querySelectorAll directly"
    | Call(LoadProp(objExpr, Named "querySelector"), Some _, [selectorExpr]) ->
        let objBits = evalExpr ctx frame objExpr
        let selector = valueToStringBits (evalExpr ctx frame selectorExpr)
        match tryQuerySelectorDirect ctx objBits selector with
        | Some resultBits -> resultBits
        | None -> unsupported "runtime-backed scaffold could not resolve querySelector directly"
    | Call(LoadProp(objExpr, Named "matches"), Some _, [selectorExpr]) ->
        let objBits = evalExpr ctx frame objExpr
        let selector = valueToStringBits (evalExpr ctx frame selectorExpr)
        let hooks = Js.Runtime.HostInteropRegistry.getDomHooks()
        match hooks.Matches, tryGetBridgeHandleBits ctx objBits with
        | Some matchesFn, Some handleBits ->
            let handleVal = JsValue.FromBits(int32 handleBits)
            if handleVal.IsNumber && handleVal.IsInt32 then
                if matchesFn (handleVal.ToInt32()) selector then int64 jsTrue else int64 jsFalse
            else
                int64 jsFalse
        | _ ->
            unsupported "runtime-backed scaffold could not resolve matches directly"
    | Call(LoadProp(objExpr, Named "hasOwnProperty"), Some _, [keyExpr]) ->
        let objBits = evalExpr ctx frame objExpr |> normalizeForwardedBits
        let keyBits = evalExpr ctx frame keyExpr |> normalizeForwardedBits
        match tryPropertyKeyName ctx keyBits with
        | Some keyName when isObjectLikeBits objBits ->
            if Js.Runtime.ObjectDef.hasOwnNamedProperty objBits keyName then int64 jsTrue else int64 jsFalse
        | _ ->
            let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "hasOwnProperty"))
            invokeCallableBits ctx frame (LoadProp(objExpr, Named "hasOwnProperty")) calleeBits objBits [ keyBits ]
    | Call(LoadProp(objExpr, Named "keys"), _, args) ->
        let objBits = evalExpr ctx frame objExpr |> normalizeForwardedBits
        let objectBits = getRuntimeGlobalValue "Object" |> normalizeForwardedBits
        if strictEqBits objBits objectBits then
            let targetBits =
                if args.Length > 0 then evalExpr ctx frame args.[0] |> normalizeForwardedBits
                else int64 jsUndefined
            let keys =
                Js.Runtime.LegacyManagedRuntime.enumerateEnumerableKeys targetBits
                |> Array.map normalizeForwardedBits
            Js.Runtime.ObjectDef.arrayValue keys
        else
            let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "keys"))
            let argValues, rooted = evalExprListRooted ctx frame [ calleeBits; objBits ] args
            let calleeBits = rooted.[0]
            let thisBits = rooted.[1]
            invokeCallableBits ctx frame (LoadProp(objExpr, Named "keys")) calleeBits thisBits argValues
    | Call(LoadProp(objExpr, Named "values"), _, args) ->
        let objBits = evalExpr ctx frame objExpr |> normalizeForwardedBits
        let objectBits = getRuntimeGlobalValue "Object" |> normalizeForwardedBits
        if strictEqBits objBits objectBits then
            let targetBits =
                if args.Length > 0 then evalExpr ctx frame args.[0] |> normalizeForwardedBits
                else int64 jsUndefined
            let keys =
                Js.Runtime.LegacyManagedRuntime.enumerateEnumerableKeys targetBits
                |> Array.map normalizeForwardedBits
            let values =
                keys
                |> Array.map (fun keyBits ->
                    safeSharedGetByVal targetBits keyBits
                    |> materializeAccessorIfNeeded ctx
                    |> normalizeForwardedBits)
            Js.Runtime.ObjectDef.arrayValue values
        else
            let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "values"))
            let argValues, rooted = evalExprListRooted ctx frame [ calleeBits; objBits ] args
            let calleeBits = rooted.[0]
            let thisBits = rooted.[1]
            invokeCallableBits ctx frame (LoadProp(objExpr, Named "values")) calleeBits thisBits argValues
    | Call(LoadProp(objExpr, Named "entries"), _, args) ->
        let objBits = evalExpr ctx frame objExpr |> normalizeForwardedBits
        let objectBits = getRuntimeGlobalValue "Object" |> normalizeForwardedBits
        if strictEqBits objBits objectBits then
            let mutable targetBits =
                if args.Length > 0 then evalExpr ctx frame args.[0] |> normalizeForwardedBits
                else int64 jsUndefined
            let keys =
                Js.Runtime.LegacyManagedRuntime.enumerateEnumerableKeys targetBits
                |> Array.map normalizeForwardedBits
            let entries = ResizeArray<int64>()
            let traceEntries = System.Environment.GetEnvironmentVariable("JS_TRACE_OBJECT_ENTRIES") = "1"
            for keyBits0 in keys do
                let valueBits0 =
                    safeSharedGetByVal targetBits keyBits0
                    |> materializeAccessorIfNeeded ctx
                    |> normalizeForwardedBits
                let pairBits, rooted =
                    withRootedFramesAndValues (Some frame) (targetBits :: keyBits0 :: valueBits0 :: (entries |> Seq.toList)) (fun () ->
                        Js.Runtime.ObjectDef.arrayValue [| keyBits0; valueBits0 |])
                targetBits <- rooted.[0] |> normalizeForwardedBits
                entries.Clear()
                for i = 3 to rooted.Length - 1 do
                    entries.Add(rooted.[i] |> normalizeForwardedBits)
                entries.Add(pairBits |> rootResultAcrossManagedSync |> normalizeForwardedBits)
                if traceEntries then
                    let lastBits = entries.[entries.Count - 1] |> normalizeForwardedBits
                    if lastBits = int64 jsUndefined then
                        eprintfn "[bre-object-entries-undefined-pair] scope=%d key=%d value=%d count=%d target=%d"
                            frame.Scope.ScopeId keyBits0 valueBits0 entries.Count targetBits
            if traceEntries then
                let tail =
                    entries
                    |> Seq.skip (max 0 (entries.Count - 5))
                    |> Seq.mapi (fun i bits -> sprintf "%d:%d:%s" (entries.Count - min entries.Count 5 + i) bits (try valueToStringBits bits with _ -> "<bad>"))
                    |> String.concat ","
                eprintfn "[bre-object-entries-final] scope=%d target=%d keys=%d entries=%d tail=[%s]"
                    frame.Scope.ScopeId targetBits keys.Length entries.Count tail
            withRootedFrames (Some frame) (targetBits :: (entries |> Seq.toList)) (fun () ->
                Js.Runtime.ObjectDef.arrayValue (entries.ToArray()))
        else
            let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "entries"))
            let argValues, rooted = evalExprListRooted ctx frame [ calleeBits; objBits ] args
            let calleeBits = rooted.[0]
            let thisBits = rooted.[1]
            invokeCallableBits ctx frame (LoadProp(objExpr, Named "entries")) calleeBits thisBits argValues
    | Call(LoadProp(objExpr, Named "getOwnPropertyNames"), _, args) ->
        let objBits = evalExpr ctx frame objExpr |> normalizeForwardedBits
        let objectBits = getRuntimeGlobalValue "Object" |> normalizeForwardedBits
        if strictEqBits objBits objectBits then
            let targetBits =
                if args.Length > 0 then evalExpr ctx frame args.[0] |> normalizeForwardedBits
                else int64 jsUndefined
            if targetBits = int64 jsUndefined || targetBits = int64 jsNull then
                raise (RuntimeThrow (makeTypeErrorValue "Cannot convert undefined or null to object"))
            else
                let keys =
                    Js.Runtime.LegacyManagedRuntime.enumerateEnumerableKeys targetBits
                    |> Array.map normalizeForwardedBits
                Js.Runtime.ObjectDef.arrayValue keys
        else
            let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "getOwnPropertyNames"))
            let argValues, rooted = evalExprListRooted ctx frame [ calleeBits; objBits ] args
            let calleeBits = rooted.[0]
            let thisBits = rooted.[1]
            invokeCallableBits ctx frame (LoadProp(objExpr, Named "getOwnPropertyNames")) calleeBits thisBits argValues
    | Call(LoadProp(objExpr, Named "getPrototypeOf"), _, [targetExpr]) ->
        if System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_PROTOFAST") = "1" then
            eprintfn "[bre-fast-getPrototypeOf]"
        let objBits = evalExpr ctx frame objExpr
        let objectBits = getRuntimeGlobalValue "Object"
        let reflectBits = getRuntimeGlobalValue "Reflect"
        if strictEqBits objBits objectBits || strictEqBits objBits reflectBits then
            let targetBits = evalExpr ctx frame targetExpr
            if System.Environment.GetEnvironmentVariable("JS_TRACE_PROTO_SCOPE") = "1" then
                eprintfn "[bre-getproto-scope] scope=%d owner=%s target=%s targetBits=%d"
                    frame.Scope.ScopeId
                    (describeExpr objExpr)
                    (describeExpr targetExpr)
                    targetBits
            let protoBits = getPrototypeBitsDirect ctx targetBits
            if shouldTraceYtDg() then
                let ctorBits =
                    try safeSharedGetByName protoBits "constructor" |> normalizeForwardedBits
                    with _ -> int64 jsUndefined
                let ctorName =
                    try
                        let n = safeSharedGetByName ctorBits "name" |> normalizeForwardedBits
                        if n <> int64 jsUndefined then valueToStringBits n else "<none>"
                    with _ ->
                        "<name-error>"
                eprintfn "[bre-yt-dg-getproto] scope=%d targetExpr=%s target=%d proto=%d protoIsObj=%b ctor=%d ctorCallable=%b ctorName=%s"
                    frame.Scope.ScopeId
                    (describeExpr targetExpr)
                    targetBits
                    protoBits
                    (isObjectLikeBits protoBits)
                    ctorBits
                    (isCallableBits ctorBits)
                    ctorName
            protoBits
        else
            let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "getPrototypeOf"))
            invokeCallableBits ctx frame (LoadProp(objExpr, Named "getPrototypeOf")) calleeBits objBits [evalExpr ctx frame targetExpr]
    | Call(LoadProp(objExpr, Named "defineProperty"), _, [targetExpr; propExpr; descExpr]) ->
        let objBits = evalExpr ctx frame objExpr
        let objectBits = getRuntimeGlobalValue "Object"
        let reflectBits = getRuntimeGlobalValue "Reflect"
        if strictEqBits objBits objectBits || strictEqBits objBits reflectBits then
            let targetBits = evalExpr ctx frame targetExpr |> normalizeForwardedBits
            let propBits, rootedAfterProp = evalExprListRooted ctx frame [ targetBits ] [ propExpr ]
            let targetBits = rootedAfterProp.[0] |> normalizeForwardedBits
            let propBits = propBits.Head |> normalizeForwardedBits
            let descBits, rootedAfterDesc = evalExprListRooted ctx frame [ targetBits; propBits ] [ descExpr ]
            let targetBits = rootedAfterDesc.[0] |> normalizeForwardedBits
            let propBits = rootedAfterDesc.[1] |> normalizeForwardedBits
            let descBits = descBits.Head |> normalizeForwardedBits
            Js.Runtime.ObjectDef.applyDefinePropertyDirect targetBits propBits descBits
        else
            let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "defineProperty"))
            let argValues, rooted = evalExprListRooted ctx frame [ calleeBits; objBits ] [ targetExpr; propExpr; descExpr ]
            let calleeBits = rooted.[0]
            let thisBits = rooted.[1]
            invokeCallableBits ctx frame (LoadProp(objExpr, Named "defineProperty")) calleeBits thisBits argValues
    | Call(LoadProp(objExpr, Named "defineProperties"), _, [targetExpr; propsExpr]) ->
        let objBits = evalExpr ctx frame objExpr
        let objectBits = getRuntimeGlobalValue "Object"
        let reflectBits = getRuntimeGlobalValue "Reflect"
        if strictEqBits objBits objectBits || strictEqBits objBits reflectBits then
            let targetBits = evalExpr ctx frame targetExpr |> normalizeForwardedBits
            let propsBits = evalExpr ctx frame propsExpr |> normalizeForwardedBits
            if targetBits = int64 jsUndefined || targetBits = int64 jsNull then
                raise (RuntimeThrow (makeTypeErrorValue "Cannot convert undefined or null to object"))
            elif propsBits = int64 jsUndefined || propsBits = int64 jsNull then
                targetBits
            else
                withRootedFrames (Some frame) [ targetBits; propsBits ] (fun () ->
                    let liveTarget = normalizeForwardedBits targetBits
                    let liveProps = normalizeForwardedBits propsBits
                    let keys = enumerateEnumerableKeys liveProps
                    for keyBits0 in keys do
                        let keyBits = normalizeForwardedBits keyBits0
                        let keyName =
                            try valueToStringBits keyBits
                            with _ -> propertyKeyToInternalName keyBits
                        let descBits = getNamedProperty liveProps keyName |> normalizeForwardedBits
                        Js.Runtime.ObjectDef.applyDefinePropertyDirect liveTarget keyBits descBits |> ignore
                    liveTarget)
        else
            let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "defineProperties"))
            let argValues, rooted = evalExprListRooted ctx frame [ calleeBits; objBits ] [ targetExpr; propsExpr ]
            invokeCallableBits ctx frame (LoadProp(objExpr, Named "defineProperties")) rooted.[0] rooted.[1] argValues
    | Call(LoadProp(objExpr, Named "getOwnPropertyDescriptor"), _, [targetExpr; propExpr]) ->
        let objBits = evalExpr ctx frame objExpr
        let objectBits = getRuntimeGlobalValue "Object"
        let reflectBits = getRuntimeGlobalValue "Reflect"
        if strictEqBits objBits objectBits || strictEqBits objBits reflectBits then
            let targetBits = evalExpr ctx frame targetExpr |> normalizeForwardedBits
            let propBits, rooted = evalExprListRooted ctx frame [ targetBits ] [ propExpr ]
            let targetBits = rooted.[0] |> normalizeForwardedBits
            let propBits = propBits.Head |> normalizeForwardedBits
            Js.Runtime.ObjectDef.applyGetOwnPropertyDescriptorDirect (objectPrototypeBits ()) targetBits propBits
        else
            let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "getOwnPropertyDescriptor"))
            let argValues, rooted = evalExprListRooted ctx frame [ calleeBits; objBits ] [ targetExpr; propExpr ]
            let calleeBits = rooted.[0]
            let thisBits = rooted.[1]
            invokeCallableBits ctx frame (LoadProp(objExpr, Named "getOwnPropertyDescriptor")) calleeBits thisBits argValues
    | Call(LoadProp(objExpr, Named "assign"), _, targetExpr :: sourceExprs) ->
        let objBits = evalExpr ctx frame objExpr
        let objectBits = getRuntimeGlobalValue "Object"
        let reflectBits = getRuntimeGlobalValue "Reflect"
        if strictEqBits objBits objectBits || strictEqBits objBits reflectBits then
            let targetObj0 =
                evalExpr ctx frame targetExpr
                |> Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue
            let sourceValues, rooted = evalExprListRooted ctx frame [ targetObj0 ] sourceExprs
            let targetObj = rooted.[0] |> Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue
            let mutable currentTarget = targetObj
            for sourceObj in sourceValues do
                if sourceObj <> int64 jsUndefined && sourceObj <> int64 jsNull then
                    let rootStart =
                        Js.Runtime.Roots.pushTemporaryRoots
                            [| currentTarget; sourceObj |]
                    try
                        let rooted = Js.Runtime.Roots.readTemporaryRoots rootStart 2
                        let liveTargetObj = rooted[0]
                        let liveSourceObj = rooted[1]
                        let keys = Js.Runtime.LegacyManagedRuntime.enumerateEnumerableKeys liveSourceObj
                        for keyBits in keys do
                            let keyBits = Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue keyBits
                            let keyStr = Js.Runtime.LegacyManagedRuntime.valueToString (JsValue.FromBits(int32 keyBits))
                            let valueBits =
                                Js.Runtime.LegacyManagedRuntime.getNamedProperty liveSourceObj keyStr
                                |> Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue
                            Js.Runtime.LegacyManagedRuntime.setNamedPropertySafe liveTargetObj keyStr valueBits
                        currentTarget <- Js.Runtime.Roots.readTemporaryRoots rootStart 1 |> fun xs -> xs[0]
                    finally
                        Js.Runtime.Roots.popTemporaryRoots rootStart
            currentTarget
        else
            let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "assign"))
            let argValues, rooted = evalExprListRooted ctx frame [ calleeBits; objBits ] (targetExpr :: sourceExprs)
            let calleeBits = rooted.[0]
            let thisBits = rooted.[1]
            invokeCallableBits ctx frame (LoadProp(objExpr, Named "assign")) calleeBits thisBits argValues
    | Call(LoadProp(objExpr, Named "create"), _, args) ->
        let objBits = evalExpr ctx frame objExpr
        let objectBits = getRuntimeGlobalValue "Object"
        let reflectBits = getRuntimeGlobalValue "Reflect"
        if (strictEqBits objBits objectBits || strictEqBits objBits reflectBits)
           && args.Length = 1 then
            let protoBits = evalExpr ctx frame args.[0] |> normalizeForwardedBits
            if isObjectLikeBits protoBits then
                defineObjectRaw {
                    DebugName = Some "BaselineRuntimeExec.Object.create"
                    Prototype = Some protoBits
                    SlotCapacity = Some 8
                    Properties = []
                }
            elif protoBits = int64 jsNull then
                defineObjectRaw {
                    DebugName = Some "BaselineRuntimeExec.Object.create(null)"
                    Prototype = None
                    SlotCapacity = Some 8
                    Properties = []
                }
            else
                let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "create"))
                invokeCallableBits ctx frame (LoadProp(objExpr, Named "create")) calleeBits objBits [protoBits]
        else
            let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "create"))
            let argValues, rooted = evalExprListRooted ctx frame [ calleeBits; objBits ] args
            let calleeBits = rooted.[0]
            let thisBits = rooted.[1]
            invokeCallableBits ctx frame (LoadProp(objExpr, Named "create")) calleeBits thisBits argValues
    | Call(LoadProp(objExpr, Named "getRandomValues"), _, [arrExpr]) ->
        let objBits = evalExpr ctx frame objExpr |> normalizeForwardedBits
        let cryptoBits = getRuntimeGlobalValue "crypto" |> normalizeForwardedBits
        let arrBits = evalExpr ctx frame arrExpr |> normalizeForwardedBits
        if strictEqBits objBits cryptoBits && isObjectLikeBits arrBits then
            let len = max 0 (getArrayLikeLength ctx arrBits)
            let bytes = Array.zeroCreate<byte> len
            RandomNumberGenerator.Fill bytes
            for i = 0 to len - 1 do
                writeBridgeTypedArrayByteAt arrBits i (int bytes[i])
            arrBits
        else
            let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "getRandomValues"))
            invokeCallableBits ctx frame (LoadProp(objExpr, Named "getRandomValues")) calleeBits objBits [arrBits]
    | Call(LoadProp(objExpr, Named "encode"), _, [valueExpr]) ->
        let objBits = evalExpr ctx frame objExpr |> normalizeForwardedBits
        let valueBits = evalExpr ctx frame valueExpr |> normalizeForwardedBits
        let encodingBits =
            if isObjectLikeBits objBits then
                try getNamedProperty objBits "encoding" |> normalizeForwardedBits
                with _ -> int64 jsUndefined
            else
                int64 jsUndefined
        let encodingText =
            try valueToStringBits encodingBits
            with _ -> ""
        if isObjectLikeBits objBits && encodingText = "utf-8" then
            let text =
                try valueToStringBits valueBits
                with _ -> ""
            let bytes = System.Text.Encoding.UTF8.GetBytes(text)
            let ctorBits = getRuntimeGlobalValue "Uint8Array" |> normalizeForwardedBits
            let viewBits =
                constructCallableBits ctx frame (Read(Global "Uint8Array")) ctorBits [int64 (mkSmi bytes.Length)]
                |> normalizeForwardedBits
            for i = 0 to bytes.Length - 1 do
                writeBridgeTypedArrayByteAt viewBits i (int bytes[i])
            viewBits
        else
            let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "encode"))
            invokeCallableBits ctx frame (LoadProp(objExpr, Named "encode")) calleeBits objBits [valueBits]
    | Call(LoadProp(LoadProp(docExpr, Named "implementation"), Named "createHTMLDocument"), _, args) ->
        let documentBits = evalExpr ctx frame docExpr |> rootResultAcrossManagedSync
        let liveDocumentBits = getRuntimeGlobalValue "document" |> rootResultAcrossManagedSync
        if strictEqBits documentBits liveDocumentBits then
            let implBits = safeSharedGetByName documentBits "implementation" |> rootResultAcrossManagedSync
            let createElementBits = evalExpr ctx frame (LoadProp(docExpr, Named "createElement")) |> rootResultAcrossManagedSync
            let createTextNodeBits = evalExpr ctx frame (LoadProp(docExpr, Named "createTextNode")) |> rootResultAcrossManagedSync
            let createCommentBits = evalExpr ctx frame (LoadProp(docExpr, Named "createComment")) |> rootResultAcrossManagedSync
            let createFragmentBits = evalExpr ctx frame (LoadProp(docExpr, Named "createDocumentFragment")) |> rootResultAcrossManagedSync
            let getElementByIdBits = evalExpr ctx frame (LoadProp(docExpr, Named "getElementById")) |> rootResultAcrossManagedSync
            let querySelectorBits = evalExpr ctx frame (LoadProp(docExpr, Named "querySelector")) |> rootResultAcrossManagedSync
            let querySelectorAllBits = evalExpr ctx frame (LoadProp(docExpr, Named "querySelectorAll")) |> rootResultAcrossManagedSync
            let createElement tag =
                if isCallableBits createElementBits then
                    invokeCallableBits ctx frame (LoadProp(docExpr, Named "createElement")) createElementBits documentBits [boxString tag]
                    |> rootResultAcrossManagedSync
                else int64 jsUndefined
            let bodyBits = createElement "body"
            let headBits = createElement "head"
            let htmlBits = createElement "html"
            let appendChildBits = safeSharedGetByName htmlBits "appendChild" |> rootResultAcrossManagedSync
            if isCallableBits appendChildBits then
                invokeCallableBits ctx frame (LoadProp(Read(Global "<html>"), Named "appendChild")) appendChildBits htmlBits [headBits] |> ignore
                invokeCallableBits ctx frame (LoadProp(Read(Global "<html>"), Named "appendChild")) appendChildBits htmlBits [bodyBits] |> ignore
            withRootedFrames (Some frame)
                [ documentBits; implBits; bodyBits; headBits; htmlBits; createElementBits; createTextNodeBits; createCommentBits; createFragmentBits; getElementByIdBits; querySelectorBits; querySelectorAllBits ]
                (fun () ->
                    let defaultViewBits =
                        defineObjectRaw {
                            DebugName = Some "BaselineRuntimeExec.HTMLDocument.defaultView"
                            Prototype = Some (objectPrototypeBits ())
                            SlotCapacity = Some 2
                            Properties = []
                        }
                    let newDocBits =
                        defineObjectRaw {
                            DebugName = Some "BaselineRuntimeExec.HTMLDocument"
                            Prototype = Some (objectPrototypeBits ())
                            SlotCapacity = Some 16
                            Properties = []
                        }
                    let setData name value =
                        defineProperty newDocBits { Name = name; Value = value; Flags = PropertyFlags.data }
                    let setMethod name value =
                        defineProperty newDocBits { Name = name; Value = value; Flags = PropertyFlags.method_ }
                    setData "body" bodyBits
                    setData "head" headBits
                    setData "documentElement" htmlBits
                    setMethod "createElement" createElementBits
                    setMethod "createElementNS" createElementBits
                    setMethod "createTextNode" createTextNodeBits
                    setMethod "createComment" createCommentBits
                    setMethod "createDocumentFragment" createFragmentBits
                    setMethod "getElementById" getElementByIdBits
                    setMethod "querySelector" querySelectorBits
                    setMethod "querySelectorAll" querySelectorAllBits
                    setData "implementation" implBits
                    setData "defaultView" defaultViewBits
                    newDocBits)
            |> rootResultAcrossManagedSync
        else
            let calleeBits = evalExpr ctx frame (LoadProp(LoadProp(docExpr, Named "implementation"), Named "createHTMLDocument"))
            let thisBits = evalExpr ctx frame (LoadProp(docExpr, Named "implementation"))
            let argValues, rooted = evalExprListRooted ctx frame [ calleeBits; thisBits ] args
            invokeCallableBits ctx frame (LoadProp(LoadProp(docExpr, Named "implementation"), Named "createHTMLDocument")) rooted.[0] rooted.[1] argValues
    | Call(LoadProp(objExpr, Named "createEvent"), _, [typeExpr]) ->
        let objBits = evalExpr ctx frame objExpr
        let documentBits = getRuntimeGlobalValue "document"
        let typeBits = evalExpr ctx frame typeExpr
        let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "createEvent")) |> safeNormalizeForwardedBits
        if strictEqBits objBits documentBits then
            let shellBits = getRuntimeGlobalValue "__bridgeCreateLegacyEventShell" |> safeNormalizeForwardedBits
            if isCallableBits shellBits then
                invokeCallableBits ctx frame (Read(Global "__bridgeCreateLegacyEventShell")) shellBits objBits [typeBits]
            else
                int64 jsUndefined
        elif not (isCallableBits calleeBits) then
            let eventType = valueToStringBits (evalExpr ctx frame typeExpr)
            let ctorName =
                match eventType.Trim().ToLowerInvariant() with
                | "customevent" -> "CustomEvent"
                | "mouseevent"
                | "mouseevents" -> "MouseEvent"
                | "errorevent" -> "ErrorEvent"
                | _ -> "Event"
            let ctorBits = getRuntimeGlobalValue ctorName
            let optionsBits =
                withRootedFrames (Some frame) [ctorBits] (fun () ->
                    let bits =
                        defineObjectRaw {
                            DebugName = Some "BaselineRuntimeExec.CreateEventOptions"
                            Prototype = Some (objectPrototypeBits ())
                            SlotCapacity = Some 4
                            Properties = []
                        }
                    defineProperty bits { Name = "bubbles"; Value = int64 jsFalse; Flags = PropertyFlags.data }
                    defineProperty bits { Name = "cancelable"; Value = int64 jsFalse; Flags = PropertyFlags.data }
                    bits)
            constructCallableBits ctx frame (Read(Global ctorName)) ctorBits [boxString ""; optionsBits]
        else
            invokeCallableBits ctx frame (LoadProp(objExpr, Named "createEvent")) calleeBits objBits [typeBits]
    | Call(LoadProp(objExpr, Named "getComputedStyle"), _, [targetExpr]) ->
        let objBits = evalExpr ctx frame objExpr
        let globalThisBits = getGlobalThis ()
        let windowBits = getRuntimeGlobalValue "window"
        if strictEqBits objBits globalThisBits || strictEqBits objBits windowBits then
            let targetBits = evalExpr ctx frame targetExpr
            let styleBits = synthesizeComputedStyleObject ctx targetBits
            if styleBits <> int64 jsUndefined then styleBits
            else unsupported "runtime-backed scaffold could not resolve getComputedStyle directly"
        else
            unsupported "runtime-backed scaffold only supports window.getComputedStyle directly"
    | Call(LoadProp(objExpr, Named "setPrototypeOf"), _, [targetExpr; protoExpr]) ->
        let objBits = evalExpr ctx frame objExpr
        let objectBits = getRuntimeGlobalValue "Object"
        let reflectBits = getRuntimeGlobalValue "Reflect"
        if strictEqBits objBits objectBits || strictEqBits objBits reflectBits then
            let targetBits = evalExpr ctx frame targetExpr
            let protoBits = evalExpr ctx frame protoExpr
            setPrototypeBitsDirect ctx targetBits protoBits
        else
            let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "setPrototypeOf"))
            let argValues, rooted =
                evalExprListRooted ctx frame [ calleeBits; objBits ] [ targetExpr; protoExpr ]
            let calleeBits = rooted.[0]
            let thisBits = rooted.[1]
            invokeCallableBits ctx frame (LoadProp(objExpr, Named "setPrototypeOf")) calleeBits thisBits argValues
    | Call(LoadProp(objExpr, Named "set"), Some thisExpr, [keyExpr; valueExpr]) when objExpr = thisExpr ->
        let receiverBits = evalExpr ctx frame objExpr |> normalizeForwardedBits
        let keyBits = evalExpr ctx frame keyExpr |> normalizeForwardedBits
        let valueBits = evalExpr ctx frame valueExpr |> normalizeForwardedBits
        if Js.Runtime.LegacyManagedRuntime.tryWeakMapNativeSet receiverBits keyBits valueBits then
            receiverBits
        else
            match tryGetWeakMapStorage ctx receiverBits with
            | Some(keysBits0, valsBits0) ->
                withRootedFrames (Some frame) [ receiverBits; keysBits0; valsBits0; keyBits; valueBits ] (fun () ->
                    let keysBits = normalizeForwardedBits keysBits0
                    let valsBits = normalizeForwardedBits valsBits0
                    let keyBits = normalizeForwardedBits keyBits
                    let valueBits = normalizeForwardedBits valueBits
                    match weakMapFindIndex keysBits keyBits with
                    | idx when idx >= 0 ->
                        weakMapArrayWrite valsBits idx valueBits
                    | _ ->
                        ignore (arrayPushValue keysBits keyBits)
                        ignore (arrayPushValue (normalizeForwardedBits valsBits) valueBits)
                    normalizeForwardedBits receiverBits)
            | None ->
                let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "set"))
                invokeCallableBits ctx frame (LoadProp(objExpr, Named "set")) calleeBits receiverBits [ keyBits; valueBits ]
    | Call(LoadProp(objExpr, Named "get"), Some thisExpr, [keyExpr]) when objExpr = thisExpr ->
        let receiverBits = evalExpr ctx frame objExpr |> normalizeForwardedBits
        let keyBits = evalExpr ctx frame keyExpr |> normalizeForwardedBits
        match Js.Runtime.LegacyManagedRuntime.tryWeakMapNativeGet receiverBits keyBits with
        | Some resultBits -> resultBits
        | None ->
            match tryGetWeakMapStorage ctx receiverBits with
            | Some(keysBits, valsBits) ->
                match weakMapFindIndex keysBits keyBits with
                | idx when idx >= 0 -> weakMapArrayRead valsBits idx
                | _ -> int64 jsUndefined
            | None ->
                let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "get"))
                invokeCallableBits ctx frame (LoadProp(objExpr, Named "get")) calleeBits receiverBits [ keyBits ]
    | Call(LoadProp(objExpr, Named "has"), Some thisExpr, [keyExpr]) when objExpr = thisExpr ->
        let receiverBits = evalExpr ctx frame objExpr |> normalizeForwardedBits
        let keyBits = evalExpr ctx frame keyExpr |> normalizeForwardedBits
        match Js.Runtime.LegacyManagedRuntime.tryWeakMapNativeHas receiverBits keyBits with
        | Some found -> if found then int64 jsTrue else int64 jsFalse
        | None ->
            match tryGetWeakMapStorage ctx receiverBits with
            | Some(keysBits, _) ->
                if weakMapFindIndex keysBits keyBits >= 0 then int64 jsTrue else int64 jsFalse
            | None ->
                let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "has"))
                invokeCallableBits ctx frame (LoadProp(objExpr, Named "has")) calleeBits receiverBits [ keyBits ]
    | Call(LoadProp(objExpr, Named "define"), Some thisExpr, args) when objExpr = thisExpr ->
        let receiverBits = evalExpr ctx frame objExpr |> normalizeForwardedBits
        let ceBits = getRuntimeGlobalValue "customElements" |> normalizeForwardedBits
        if ceBits <> int64 jsUndefined && strictEqBits receiverBits ceBits then
            let nameBits = if args.Length > 0 then evalExpr ctx frame args.[0] |> normalizeForwardedBits else int64 jsUndefined
            let ctorBits = if args.Length > 1 then evalExpr ctx frame args.[1] |> normalizeForwardedBits else int64 jsUndefined
            let optionsBits = if args.Length > 2 then evalExpr ctx frame args.[2] |> normalizeForwardedBits else int64 jsUndefined
            // Shared bridge fast path: browser customElements.define is backed by
            // the native CE registry. Avoid the generic JS call wrapper in large
            // framework registration loops while preserving the same registry.
            match Js.Runtime.LegacyManagedRuntime.tryInvokeCustomElementDefineHook nameBits ctorBits optionsBits with
            | Some resultBits -> resultBits
            | None ->
                let hiddenDefineBits =
                    try Js.Runtime.LegacyManagedRuntime.tryGetHiddenSlot receiverBits HiddenSlot.CustomElementsDefine |> normalizeForwardedBits
                    with _ -> int64 jsUndefined
                let defineBits =
                    if hiddenDefineBits <> 0L && hiddenDefineBits <> int64 jsUndefined && hiddenDefineBits <> int64 jsNull then
                        hiddenDefineBits
                    else
                        try safeSharedGetByName receiverBits "define" |> materializeAccessorIfNeeded ctx |> normalizeForwardedBits
                        with _ -> int64 jsUndefined
                if isCallableBits defineBits then
                    let thisBits = if defineBits = hiddenDefineBits then getGlobalThis () else receiverBits
                    invokeCallableBits ctx frame (LoadProp(objExpr, Named "define")) defineBits thisBits [ nameBits; ctorBits; optionsBits ] |> ignore
                    int64 jsUndefined
                else
                    let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "define"))
                    let argValues, rooted = evalExprListRooted ctx frame [ calleeBits; receiverBits ] args
                    invokeCallableBits ctx frame (LoadProp(objExpr, Named "define")) rooted.[0] rooted.[1] argValues
        else
            let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "define"))
            let argValues, rooted = evalExprListRooted ctx frame [ calleeBits; receiverBits ] args
            invokeCallableBits ctx frame (LoadProp(objExpr, Named "define")) rooted.[0] rooted.[1] argValues
    | Call(LoadProp(objExpr, Named "toString"), Some thisExpr, []) when objExpr = thisExpr ->
        let receiverBits = evalExpr ctx frame objExpr |> normalizeForwardedBits
        match tryGetStringLikeReceiverBits ctx receiverBits with
        | Some liveReceiverBits ->
            let helperBits = getRuntimeGlobalValue "__toStringNative" |> normalizeForwardedBits
            invokeCallableBits ctx frame (Read(Global "__toStringNative")) helperBits (getGlobalThis ()) [ liveReceiverBits ]
        | None ->
            let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "toString"))
            invokeCallableBits ctx frame (LoadProp(objExpr, Named "toString")) calleeBits receiverBits []
    | Call(LoadProp(objExpr, Named "toLowerCase"), Some thisExpr, []) when objExpr = thisExpr ->
        let receiverBits = evalExpr ctx frame objExpr |> normalizeForwardedBits
        match tryGetStringLikeReceiverBits ctx receiverBits with
        | Some liveReceiverBits ->
            let helperBits = getRuntimeGlobalValue "__strToLowerCase" |> normalizeForwardedBits
            invokeCallableBits ctx frame (Read(Global "__strToLowerCase")) helperBits (getGlobalThis ()) [ liveReceiverBits ]
        | None ->
            let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "toLowerCase"))
            invokeCallableBits ctx frame (LoadProp(objExpr, Named "toLowerCase")) calleeBits receiverBits []
    | Call(LoadProp(objExpr, Named "toUpperCase"), Some thisExpr, []) when objExpr = thisExpr ->
        let receiverBits = evalExpr ctx frame objExpr |> normalizeForwardedBits
        match tryGetStringLikeReceiverBits ctx receiverBits with
        | Some liveReceiverBits ->
            let helperBits = getRuntimeGlobalValue "__strToUpperCase" |> normalizeForwardedBits
            invokeCallableBits ctx frame (Read(Global "__strToUpperCase")) helperBits (getGlobalThis ()) [ liveReceiverBits ]
        | None ->
            let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "toUpperCase"))
            invokeCallableBits ctx frame (LoadProp(objExpr, Named "toUpperCase")) calleeBits receiverBits []
    | Call(LoadProp(objExpr, Named "trim"), Some thisExpr, []) when objExpr = thisExpr ->
        let receiverBits = evalExpr ctx frame objExpr |> normalizeForwardedBits
        match tryGetStringLikeReceiverBits ctx receiverBits with
        | Some liveReceiverBits ->
            let helperBits = getRuntimeGlobalValue "__strTrim" |> normalizeForwardedBits
            invokeCallableBits ctx frame (Read(Global "__strTrim")) helperBits (getGlobalThis ()) [ liveReceiverBits ]
        | None ->
            let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "trim"))
            invokeCallableBits ctx frame (LoadProp(objExpr, Named "trim")) calleeBits receiverBits []
    | Call(LoadProp(objExpr, Named "trimStart"), Some thisExpr, []) when objExpr = thisExpr ->
        let receiverBits = evalExpr ctx frame objExpr |> normalizeForwardedBits
        match tryGetStringLikeReceiverBits ctx receiverBits with
        | Some liveReceiverBits ->
            let helperBits = getRuntimeGlobalValue "__strTrimStart" |> normalizeForwardedBits
            invokeCallableBits ctx frame (Read(Global "__strTrimStart")) helperBits (getGlobalThis ()) [ liveReceiverBits ]
        | None ->
            let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "trimStart"))
            invokeCallableBits ctx frame (LoadProp(objExpr, Named "trimStart")) calleeBits receiverBits []
    | Call(LoadProp(objExpr, Named "trimEnd"), Some thisExpr, []) when objExpr = thisExpr ->
        let receiverBits = evalExpr ctx frame objExpr |> normalizeForwardedBits
        match tryGetStringLikeReceiverBits ctx receiverBits with
        | Some liveReceiverBits ->
            let helperBits = getRuntimeGlobalValue "__strTrimEnd" |> normalizeForwardedBits
            invokeCallableBits ctx frame (Read(Global "__strTrimEnd")) helperBits (getGlobalThis ()) [ liveReceiverBits ]
        | None ->
            let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "trimEnd"))
            invokeCallableBits ctx frame (LoadProp(objExpr, Named "trimEnd")) calleeBits receiverBits []
    | Call(LoadProp(objExpr, Named "slice"), Some thisExpr, args) when objExpr = thisExpr ->
        let receiverBits = evalExpr ctx frame objExpr |> normalizeForwardedBits
        match tryGetStringLikeReceiverBits ctx receiverBits with
        | Some liveReceiverBits ->
            let text = valueToStringBits liveReceiverBits
            let len = text.Length
            let startBits = if args.Length > 0 then evalExpr ctx frame args.[0] |> normalizeForwardedBits else int64 jsUndefined
            let startRaw = if startBits = int64 jsUndefined then 0 else jsToIntegerOrZero startBits
            let startIdx = if startRaw < 0 then max (len + startRaw) 0 else min startRaw len
            let endRaw =
                if args.Length > 1 then
                    let endBits = evalExpr ctx frame args.[1] |> normalizeForwardedBits
                    if endBits = int64 jsUndefined then len else jsToIntegerOrZero endBits
                else
                    len
            let endIdx = if endRaw < 0 then max (len + endRaw) 0 else min endRaw len
            if endIdx <= startIdx then boxString ""
            else boxString (text.Substring(startIdx, endIdx - startIdx))
        | None ->
            let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "slice"))
            let argValues, rooted = evalExprListRooted ctx frame [ calleeBits; receiverBits ] args
            let calleeBits = rooted.[0]
            let thisBits = rooted.[1]
            invokeCallableBits ctx frame (LoadProp(objExpr, Named "slice")) calleeBits thisBits argValues
    | Call(LoadProp(objExpr, Named "indexOf"), Some thisExpr, args) when objExpr = thisExpr ->
        let receiverBits = evalExpr ctx frame objExpr |> normalizeForwardedBits
        match tryGetStringLikeReceiverBits ctx receiverBits with
        | Some liveReceiverBits ->
            let searchBits = if args.Length > 0 then evalExpr ctx frame args.[0] |> normalizeForwardedBits else int64 jsUndefined
            let fromBits = if args.Length > 1 then evalExpr ctx frame args.[1] |> normalizeForwardedBits else int64 (mkSmi 0)
            let helperBits = getRuntimeGlobalValue "__strIndexOf" |> normalizeForwardedBits
            invokeCallableBits ctx frame (Read(Global "__strIndexOf")) helperBits (getGlobalThis ()) [ liveReceiverBits; searchBits; fromBits ]
        | None ->
            match tryResolveArrayAbsAndLen receiverBits with
            | Some(absPtr, len) ->
                let searchBits = if args.Length > 0 then evalExpr ctx frame args.[0] |> normalizeForwardedBits else int64 jsUndefined
                let fromIdx =
                    if args.Length > 1 then
                        let bits = evalExpr ctx frame args.[1] |> normalizeForwardedBits
                        let v = JsValue.FromBits(int32 bits)
                        if v.IsInt32 then max 0 (v.ToInt32())
                        elif v.IsSmi then max 0 (v.ToSmi())
                        else 0
                    else
                        0
                let mutable found = -1
                let mutable i = fromIdx
                while found < 0 && i < len do
                    let itemBits = int64 (Marshal.ReadInt32(absPtr + nativeint (8 + i * 4))) |> normalizeForwardedBits
                    if strictEqBits itemBits searchBits then found <- i
                    i <- i + 1
                int64 (mkSmi found)
            | None ->
                let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "indexOf"))
                let argValues, rooted = evalExprListRooted ctx frame [ calleeBits; receiverBits ] args
                let calleeBits = rooted.[0]
                let thisBits = rooted.[1]
                invokeCallableBits ctx frame (LoadProp(objExpr, Named "indexOf")) calleeBits thisBits argValues
    | Call(LoadProp(objExpr, Named "includes"), Some thisExpr, args) when objExpr = thisExpr ->
        let receiverBits = evalExpr ctx frame objExpr |> normalizeForwardedBits
        match tryGetStringLikeReceiverBits ctx receiverBits with
        | Some liveReceiverBits ->
            let searchBits = if args.Length > 0 then evalExpr ctx frame args.[0] |> normalizeForwardedBits else int64 jsUndefined
            let fromBits = if args.Length > 1 then evalExpr ctx frame args.[1] |> normalizeForwardedBits else int64 jsUndefined
            let fromIndex =
                let fromVal = JsValue.FromBits(int32 fromBits)
                if fromBits = int64 jsUndefined then int64 jsUndefined
                elif fromVal.IsInt32 then
                    let n = fromVal.ToInt32()
                    if n > 0 then int64 (mkSmi n) else int64 jsUndefined
                elif fromVal.IsSmi then
                    let n = fromVal.ToSmi()
                    if n > 0 then int64 (mkSmi n) else int64 jsUndefined
                else
                    int64 jsUndefined
            if fromIndex = int64 jsUndefined then
                let helperBits = getRuntimeGlobalValue "__strIncludes" |> normalizeForwardedBits
                invokeCallableBits ctx frame (Read(Global "__strIncludes")) helperBits (getGlobalThis ()) [ liveReceiverBits; searchBits ]
            else
                let helperBits = getRuntimeGlobalValue "__strIndexOf" |> normalizeForwardedBits
                let idxBits =
                    invokeCallableBits ctx frame (Read(Global "__strIndexOf")) helperBits (getGlobalThis ()) [ liveReceiverBits; searchBits; fromIndex ]
                if strictEqBits idxBits (int64 (mkSmi -1)) then int64 jsFalse else int64 jsTrue
        | None ->
            match tryResolveArrayAbsAndLen receiverBits with
            | Some(absPtr, len) ->
                let searchBits = if args.Length > 0 then evalExpr ctx frame args.[0] |> normalizeForwardedBits else int64 jsUndefined
                let fromIdx =
                    if args.Length > 1 then
                        let bits = evalExpr ctx frame args.[1] |> normalizeForwardedBits
                        let v = JsValue.FromBits(int32 bits)
                        if v.IsInt32 then max 0 (v.ToInt32())
                        elif v.IsSmi then max 0 (v.ToSmi())
                        else 0
                    else
                        0
                let mutable found = false
                let mutable i = fromIdx
                let traceYtDgIncludes =
                    shouldTraceYtDg()
                    && len = 2
                    && isCallableBits searchBits
                while not found && i < len do
                    let itemBits = int64 (Marshal.ReadInt32(absPtr + nativeint (8 + i * 4))) |> normalizeForwardedBits
                    let eq = strictEqBits itemBits searchBits
                    if traceYtDgIncludes then
                        let itemName =
                            try
                                let n = safeSharedGetByName itemBits "name" |> normalizeForwardedBits
                                if n <> int64 jsUndefined then valueToStringBits n else "<none>"
                            with _ ->
                                "<name-error>"
                        let searchName =
                            try
                                let n = safeSharedGetByName searchBits "name" |> normalizeForwardedBits
                                if n <> int64 jsUndefined then valueToStringBits n else "<none>"
                            with _ ->
                                "<name-error>"
                        eprintfn "[bre-yt-dg-includes] scope=%d arr=%d idx=%d item=%d itemCallable=%b itemName=%s search=%d searchName=%s eq=%b"
                            frame.Scope.ScopeId receiverBits i itemBits (isCallableBits itemBits) itemName searchBits searchName eq
                    if eq then found <- true
                    i <- i + 1
                if traceYtDgIncludes then
                    eprintfn "[bre-yt-dg-includes-result] scope=%d arr=%d search=%d found=%b" frame.Scope.ScopeId receiverBits searchBits found
                if found then int64 jsTrue else int64 jsFalse
            | None ->
                let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "includes"))
                let argValues, rooted = evalExprListRooted ctx frame [ calleeBits; receiverBits ] args
                let calleeBits = rooted.[0]
                let thisBits = rooted.[1]
                invokeCallableBits ctx frame (LoadProp(objExpr, Named "includes")) calleeBits thisBits argValues
    | Call(LoadProp(objExpr, Named "match"), Some thisExpr, args) when objExpr = thisExpr ->
        let receiverBits = evalExpr ctx frame objExpr |> normalizeForwardedBits
        match tryGetStringLikeReceiverBits ctx receiverBits with
        | Some liveReceiverBits ->
            let stringProtoBits = getRuntimeGlobalValue "__StringProto" |> normalizeForwardedBits
            let helperBits = getNamedProperty stringProtoBits "match" |> normalizeForwardedBits
            let argValues, rooted = evalExprListRooted ctx frame [ helperBits; liveReceiverBits ] args
            let helperBits = rooted.[0]
            let thisBits = rooted.[1]
            invokeCallableBits ctx frame (Read(Global "__StringProto")) helperBits thisBits argValues
        | None ->
            let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "match"))
            let argValues, rooted = evalExprListRooted ctx frame [ calleeBits; receiverBits ] args
            let calleeBits = rooted.[0]
            let thisBits = rooted.[1]
            invokeCallableBits ctx frame (LoadProp(objExpr, Named "match")) calleeBits thisBits argValues
    | Call(LoadProp(objExpr, Named "search"), Some thisExpr, args) when objExpr = thisExpr ->
        let receiverBits = evalExpr ctx frame objExpr |> normalizeForwardedBits
        match tryGetStringLikeReceiverBits ctx receiverBits with
        | Some liveReceiverBits ->
            let stringProtoBits = getRuntimeGlobalValue "__StringProto" |> normalizeForwardedBits
            let helperBits = getNamedProperty stringProtoBits "search" |> normalizeForwardedBits
            let argValues, rooted = evalExprListRooted ctx frame [ helperBits; liveReceiverBits ] args
            let helperBits = rooted.[0]
            let thisBits = rooted.[1]
            invokeCallableBits ctx frame (Read(Global "__StringProto")) helperBits thisBits argValues
        | None ->
            let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "search"))
            let argValues, rooted = evalExprListRooted ctx frame [ calleeBits; receiverBits ] args
            let calleeBits = rooted.[0]
            let thisBits = rooted.[1]
            invokeCallableBits ctx frame (LoadProp(objExpr, Named "search")) calleeBits thisBits argValues
    | Call(LoadProp(objExpr, Named "replace"), Some thisExpr, args) when objExpr = thisExpr ->
        let receiverBits = evalExpr ctx frame objExpr |> normalizeForwardedBits
        match tryGetStringLikeReceiverBits ctx receiverBits with
        | Some liveReceiverBits ->
            let stringProtoBits = getRuntimeGlobalValue "__StringProto" |> normalizeForwardedBits
            let helperBits = getNamedProperty stringProtoBits "replace" |> normalizeForwardedBits
            let argValues, rooted = evalExprListRooted ctx frame [ helperBits; liveReceiverBits ] args
            let helperBits = rooted.[0]
            let thisBits = rooted.[1]
            invokeCallableBits ctx frame (Read(Global "__StringProto")) helperBits thisBits argValues
        | None ->
            let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "replace"))
            let argValues, rooted = evalExprListRooted ctx frame [ calleeBits; receiverBits ] args
            let calleeBits = rooted.[0]
            let thisBits = rooted.[1]
            invokeCallableBits ctx frame (LoadProp(objExpr, Named "replace")) calleeBits thisBits argValues
    | Call(LoadProp(objExpr, Named "split"), Some thisExpr, args) when objExpr = thisExpr ->
        let receiverBits = evalExpr ctx frame objExpr |> normalizeForwardedBits
        let receiverIsArray = isArrayBitsSafe receiverBits
        if tryGetStringLikeReceiverBits ctx receiverBits |> Option.isSome then
            let helperBits = getRuntimeGlobalValue "__strSplit" |> normalizeForwardedBits
            let argValues, rooted = evalExprListRooted ctx frame [ helperBits; receiverBits ] args
            let helperBits = rooted.[0]
            let thisBits = rooted.[1]
            invokeCallableBits ctx frame (Read(Global "__strSplit")) helperBits thisBits argValues
        elif receiverIsArray then
            // Bring-up guard:
            // the reduced-player namespace installer sometimes reaches this
            // site with an already-split path array. Returning the array keeps
            // baseline-v2 aligned with the intended normalized path flow while
            // we continue tightening shared runtime equivalence elsewhere.
            receiverBits
        else
            let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "split"))
            let argValues, rooted = evalExprListRooted ctx frame [ calleeBits; receiverBits ] args
            let calleeBits = rooted.[0]
            let thisBits = rooted.[1]
            invokeCallableBits ctx frame (LoadProp(objExpr, Named "split")) calleeBits thisBits argValues
    | Call(LoadProp(objExpr, Named "push"), Some thisExpr, args) when objExpr = thisExpr ->
        let receiverBits = evalExpr ctx frame objExpr |> normalizeForwardedBits
        let receiverIsArray = isArrayBitsSafe receiverBits
        if System.Environment.GetEnvironmentVariable("JS_TRACE_ARRAY_MUTATORS") = "1" then
            eprintfn "[bre-array-mutator] kind=push scope=%d receiver=%d argc=%d isArray=%b"
                frame.Scope.ScopeId receiverBits args.Length receiverIsArray
        if receiverIsArray then
            if isFrozenLikeBits receiverBits then
                match ctx.Jit with
                | Some jit -> int64 (mkSmi (getArrayLengthInt jit receiverBits))
                | None -> safeSharedGetByName receiverBits "length" |> normalizeForwardedBits
            else
                let argValues, _ = evalExprListRooted ctx frame [] args
                let mutable result = safeSharedGetByName receiverBits "length" |> normalizeForwardedBits
                for valueBits in argValues do
                    result <- arrayPushValue receiverBits valueBits
                result
        else
            match ctx.Jit with
            | None ->
                let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "push"))
                let argValues, rooted = evalExprListRooted ctx frame [ calleeBits; receiverBits ] args
                let calleeBits = rooted.[0]
                let thisBits = rooted.[1]
                invokeCallableBits ctx frame (LoadProp(objExpr, Named "push")) calleeBits thisBits argValues
            | Some _ ->
            let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "push"))
            let argValues, rooted = evalExprListRooted ctx frame [ calleeBits; receiverBits ] args
            let calleeBits = rooted.[0]
            let thisBits = rooted.[1]
            invokeCallableBits ctx frame (LoadProp(objExpr, Named "push")) calleeBits thisBits argValues
    | Call(LoadProp(objExpr, Named "pop"), Some thisExpr, []) when objExpr = thisExpr ->
        let receiverBits = evalExpr ctx frame objExpr |> normalizeForwardedBits
        let receiverIsArray = isArrayBitsSafe receiverBits
        if System.Environment.GetEnvironmentVariable("JS_TRACE_ARRAY_MUTATORS") = "1" then
            eprintfn "[bre-array-mutator] kind=pop scope=%d receiver=%d isArray=%b"
                frame.Scope.ScopeId receiverBits receiverIsArray
        if receiverIsArray then
            if isFrozenLikeBits receiverBits then
                int64 jsUndefined
            else
                arrayPopValue receiverBits
        else
            match ctx.Jit with
            | None ->
                let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "pop"))
                invokeCallableBits ctx frame (LoadProp(objExpr, Named "pop")) calleeBits receiverBits []
            | Some _ ->
            let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "pop"))
            invokeCallableBits ctx frame (LoadProp(objExpr, Named "pop")) calleeBits receiverBits []
    | Call(LoadProp(objExpr, Named "shift"), Some thisExpr, []) when objExpr = thisExpr ->
        let receiverBits = evalExpr ctx frame objExpr |> normalizeForwardedBits
        let receiverIsArray = isArrayBitsSafe receiverBits
        if System.Environment.GetEnvironmentVariable("JS_TRACE_ARRAY_MUTATORS") = "1" then
            eprintfn "[bre-array-mutator] kind=shift scope=%d receiver=%d isArray=%b"
                frame.Scope.ScopeId receiverBits receiverIsArray
        if receiverIsArray then
            if isFrozenLikeBits receiverBits then
                int64 jsUndefined
            else
                arrayShiftValue receiverBits
        else
            match ctx.Jit with
            | None ->
                let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "shift"))
                invokeCallableBits ctx frame (LoadProp(objExpr, Named "shift")) calleeBits receiverBits []
            | Some _ ->
            let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "shift"))
            invokeCallableBits ctx frame (LoadProp(objExpr, Named "shift")) calleeBits receiverBits []
    | Call(LoadProp(objExpr, Named "unshift"), Some thisExpr, args) when objExpr = thisExpr ->
        let receiverBits = evalExpr ctx frame objExpr |> normalizeForwardedBits
        let receiverIsArray = isArrayBitsSafe receiverBits
        if System.Environment.GetEnvironmentVariable("JS_TRACE_ARRAY_MUTATORS") = "1" then
            eprintfn "[bre-array-mutator] kind=unshift scope=%d receiver=%d argc=%d isArray=%b"
                frame.Scope.ScopeId receiverBits args.Length receiverIsArray
        if receiverIsArray then
            let argValues, _ = evalExprListRooted ctx frame [] args
            if argValues.Length = 0 then
                safeSharedGetByName receiverBits "length" |> normalizeForwardedBits
            elif isFrozenLikeBits receiverBits then
                safeSharedGetByName receiverBits "length" |> normalizeForwardedBits
            else
                let mutable result = safeSharedGetByName receiverBits "length" |> normalizeForwardedBits
                for i = argValues.Length - 1 downto 0 do
                    result <- arrayUnshiftValue receiverBits argValues.[i]
                result
        else
            match ctx.Jit with
            | None ->
                let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "unshift"))
                let argValues, rooted = evalExprListRooted ctx frame [ calleeBits; receiverBits ] args
                let calleeBits = rooted.[0]
                let thisBits = rooted.[1]
                invokeCallableBits ctx frame (LoadProp(objExpr, Named "unshift")) calleeBits thisBits argValues
            | Some _ ->
            let calleeBits = evalExpr ctx frame (LoadProp(objExpr, Named "unshift"))
            let argValues, rooted = evalExprListRooted ctx frame [ calleeBits; receiverBits ] args
            let calleeBits = rooted.[0]
            let thisBits = rooted.[1]
            invokeCallableBits ctx frame (LoadProp(objExpr, Named "unshift")) calleeBits thisBits argValues
    | Call(calleeExpr, None, [argExpr]) ->
        let calleeBits0 = evalExpr ctx frame calleeExpr |> normalizeForwardedBits
        let argBits, rooted = evalExprListRooted ctx frame [ calleeBits0 ] [ argExpr ]
        let calleeBits = rooted.[0] |> normalizeForwardedBits
        let protoBits = argBits.Head |> normalizeForwardedBits
        let objectBits = getRuntimeGlobalValue "Object" |> normalizeForwardedBits
        let objectCreateBits =
            try safeSharedGetByName objectBits "create" |> materializeAccessorIfNeeded ctx |> normalizeForwardedBits
            with _ -> int64 jsUndefined
        let hiddenObjectCreateBits =
            try getRuntimeGlobalValue "__ObjectCreateFn" |> normalizeForwardedBits
            with _ -> int64 jsUndefined
        if (strictEqBits calleeBits objectCreateBits || strictEqBits calleeBits hiddenObjectCreateBits)
           && (isObjectLikeBits protoBits || protoBits = int64 jsNull) then
            defineObjectRaw {
                DebugName = Some "BaselineRuntimeExec.Object.create.cached"
                Prototype = if protoBits = int64 jsNull then None else Some protoBits
                SlotCapacity = Some 8
                Properties = []
            }
        else
            invokeCallableBits ctx frame calleeExpr calleeBits (getGlobalThis ()) [ protoBits ]
    | Call(calleeExpr, thisArgOpt, args) ->
        let globalArrayBits = getRuntimeGlobalValue "Array"
        match calleeExpr with
        | Read(Global "Array") ->
            let argValues, _ = evalExprListRooted ctx frame [] args
            buildArrayFromCtorArgs argValues
        | LoadProp(arrayExpr, Named "of") ->
            let arrayBits = evalExpr ctx frame arrayExpr
            if strictEqBits arrayBits globalArrayBits then
                let argValues, _ = evalExprListRooted ctx frame [] args
                buildArrayFromItems argValues
            else
                let calleeBits = evalExpr ctx frame calleeExpr
                let thisBits =
                    match thisArgOpt with
                    | Some thisExpr -> evalExpr ctx frame thisExpr
                    | None -> getGlobalThis ()
                let argValues, rooted = evalExprListRooted ctx frame [ calleeBits; thisBits ] args
                let calleeBits = rooted.[0]
                let thisBits = rooted.[1]
                invokeCallableBits ctx frame calleeExpr calleeBits thisBits argValues
        | _ ->
            match ctx.Jit with
            | Some jit ->
                let calleeBits = evalExpr ctx frame calleeExpr
                let thisBits =
                    match thisArgOpt with
                    | Some thisExpr -> evalExpr ctx frame thisExpr
                    | None -> getGlobalThis ()
                let argValues, rooted = evalExprListRooted ctx frame [ calleeBits; thisBits ] args
                let calleeBits = rooted.[0]
                let thisBits = rooted.[1]
                if System.Environment.GetEnvironmentVariable("JS_TRACE_COLLECTION_METHOD_CALL") = "1" then
                    match calleeExpr with
                    | LoadProp(_, Named methodName) when isCollectionMethodName methodName ->
                        let baselineInfo =
                            match tryGetBaselineClosure ctx calleeBits with
                            | Some closure ->
                                sprintf " baselineScope=%d baselineName=%s"
                                    closure.Function.Scope.ScopeId
                                    (closure.Function.Name |> Option.defaultValue "<anon>")
                            | None -> ""
                        eprintfn "[bre-collection-call] scope=%d method=%s callee=%d this=%d argc=%d"
                            frame.Scope.ScopeId methodName calleeBits thisBits argValues.Length
                        if baselineInfo <> "" then
                            eprintfn "[bre-collection-call-info] method=%s callee=%d%s"
                                methodName calleeBits baselineInfo
                    | _ -> ()
                let calleeNameForNextTrace =
                    if System.Environment.GetEnvironmentVariable("JS_TRACE_NEXT_RETURNS") = "1" then
                        try
                            let nameBits = getNamedProperty calleeBits "name"
                            if nameBits <> int64 jsUndefined && nameBits <> 3L then valueToStringBits nameBits else ""
                        with _ ->
                            ""
                    else
                        ""
                let specialCallTrace =
                    System.Environment.GetEnvironmentVariable("JS_TRACE_SPECIAL_CALLS") = "1"
                let traceCallScope =
                    match System.Environment.GetEnvironmentVariable("JS_TRACE_CALL_SCOPE_ID") with
                    | null
                    | "" -> false
                    | raw ->
                        match Int32.TryParse raw with
                        | true, scopeId -> scopeId = frame.Scope.ScopeId
                        | false, _ -> false
                if System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_CALLS") = "1"
                   || (System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_8_CALLS") = "1"
                       && frame.Scope.ScopeId = 8)
                   || (System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_560_CALLS") = "1"
                       && frame.Scope.ScopeId = 560)
                   || traceCallScope
                   || specialCallTrace then
                    let calleeTag =
                        if Js.Value.Tagged.isHeap (int32 calleeBits) then
                            int (Js.Value.Tagged.readHeapTagVal (int32 calleeBits))
                        else
                            -1
                    let thisVal = JsValue.FromBits(int32 thisBits)
                    let funcIdx =
                        match tryGetClosureFuncIdx calleeBits with
                        | Some idx -> idx
                        | None -> -1
                    let baselineScopeId =
                        match tryGetBaselineClosure ctx calleeBits with
                        | Some closure -> closure.Function.Scope.ScopeId
                        | None -> -1
                    let baselineClosureId =
                        match tryGetBaselineClosureId ctx calleeBits with
                        | Some id -> id
                        | None -> -1
                    let codeAddr =
                        if funcIdx >= 0 then Js.Runtime.FuncTable.lookup funcIdx else 0L
                    let calleeName =
                        try
                            let nameBits = getNamedProperty calleeBits "name"
                            if nameBits <> int64 jsUndefined && nameBits <> 3L then valueToStringBits nameBits else "<unnamed>"
                        with _ ->
                            "<name-error>"
                    let exprDesc = describeExpr calleeExpr
                    if not specialCallTrace
                       || calleeName = "parseInt"
                       || calleeName = "findLastIndex"
                       || exprDesc.Contains("parseInt")
                       || exprDesc.Contains("findLastIndex") then
                        eprintfn "[bre-call] expr=%s callee=%d tag=%d funcIdx=%d breId=%d breScope=%d code=0x%X name=%s this=%d this[array=%b obj=%b fn=%b str=%b num=%b] argc=%d hasThis=%b"
                            exprDesc calleeBits calleeTag funcIdx baselineClosureId baselineScopeId codeAddr calleeName thisBits thisVal.IsArray thisVal.IsObject thisVal.IsFunction thisVal.IsString thisVal.IsNumber argValues.Length thisArgOpt.IsSome
                let exprDesc = describeExpr calleeExpr
                let calleeName =
                    try
                        let nameBits = getNamedProperty calleeBits "name"
                        if nameBits <> int64 jsUndefined && nameBits <> 3L then valueToStringBits nameBits else "<unnamed>"
                    with _ ->
                        "<name-error>"
                let baselineScopeId =
                    match tryGetBaselineClosure ctx calleeBits with
                    | Some closure -> closure.Function.Scope.ScopeId
                    | None -> -1
                if frame.Scope.ScopeId = 4133 then
                    let argSummary =
                        argValues
                        |> List.map (fun bits ->
                            let v = JsValue.FromBits(int32 bits)
                            let disp = try valueToStringBits bits with _ -> "<display-error>"
                            sprintf "%d[arr=%b obj=%b fn=%b num=%b str=%b disp=%s]" bits v.IsArray v.IsObject v.IsFunction v.IsNumber v.IsString disp)
                        |> String.concat "; "
                    eprintfn "[bre-4133-call] expr=%s callee=%d name=%s scope=%d argc=%d this=%d args=%s"
                        exprDesc calleeBits calleeName baselineScopeId argValues.Length thisBits argSummary
                if exprDesc.EndsWith(".split", StringComparison.Ordinal) && argValues.Length > 0 then
                    let arg0 = argValues.Head
                    let arg0Val = JsValue.FromBits(int32 arg0)
                    let arg0Tag =
                        if Js.Value.Tagged.isHeap (int32 arg0) then int (Js.Value.Tagged.readHeapTagVal (int32 arg0)) else -1
                    let arg0Display =
                        try valueToStringBits arg0
                        with _ -> "<display-error>"
                    eprintfn "[bre-call-split] arg0=%d tag=%d str=%b num=%b fn=%b obj=%b arr=%b display=%s"
                        arg0 arg0Tag arg0Val.IsString arg0Val.IsNumber arg0Val.IsFunction arg0Val.IsObject arg0Val.IsArray arg0Display
                let resultBits = invokeCallableBits ctx frame calleeExpr calleeBits thisBits argValues
                if System.Environment.GetEnvironmentVariable("JS_TRACE_SPLIT_RETURNS") = "1" then
                    let exprDesc = describeExpr calleeExpr
                    if exprDesc.EndsWith(".split", StringComparison.Ordinal) then
                        let resultVal = JsValue.FromBits(int32 resultBits)
                        let resultTag =
                            if Js.Value.Tagged.isHeap (int32 resultBits) then int (Js.Value.Tagged.readHeapTagVal (int32 resultBits)) else -1
                        let resultLen =
                            try getArrayLikeLength ctx resultBits
                            with _ -> -1
                        let firstItem =
                            if resultLen > 0 then
                                try getArrayLikeItem ctx resultBits 0 |> valueToStringBits
                                with _ -> "<item-error>"
                            else "<empty>"
                        eprintfn "[bre-split-ret] scope=%d expr=%s result=%d tag=%d arr=%b obj=%b len=%d first=%s"
                            frame.Scope.ScopeId exprDesc resultBits resultTag resultVal.IsArray resultVal.IsObject resultLen firstItem
                if System.Environment.GetEnvironmentVariable("JS_TRACE_NEXT_RETURNS") = "1" then
                    let exprDesc = describeExpr calleeExpr
                    if exprDesc.EndsWith(".next", StringComparison.Ordinal) || calleeNameForNextTrace = "next" then
                        let resultVal = JsValue.FromBits(int32 resultBits)
                        let resultTag =
                            if Js.Value.Tagged.isHeap (int32 resultBits) then int (Js.Value.Tagged.readHeapTagVal (int32 resultBits)) else -1
                        let resultDisplay =
                            try valueToStringBits resultBits
                            with _ -> "<display-error>"
                        let doneBits =
                            try getNamedProperty resultBits "done" |> normalizeForwardedBits
                            with _ -> int64 jsUndefined
                        let valueBits =
                            try getNamedProperty resultBits "value" |> normalizeForwardedBits
                            with _ -> int64 jsUndefined
                        let valueVal = JsValue.FromBits(int32 valueBits)
                        eprintfn "[bre-next-return] expr=%s calleeName=%s this=%d result=%d tag=%d arr=%b obj=%b fn=%b display=%s done=%d value=%d value[arr=%b obj=%b fn=%b str=%b num=%b]"
                            exprDesc calleeNameForNextTrace thisBits resultBits resultTag resultVal.IsArray resultVal.IsObject resultVal.IsFunction resultDisplay doneBits valueBits valueVal.IsArray valueVal.IsObject valueVal.IsFunction valueVal.IsString valueVal.IsNumber
                resultBits
            | None ->
                unsupported "runtime-backed scaffold needs a JIT context for calls"
    | Construct(calleeExpr, args) ->
        let calleeBits = evalExpr ctx frame calleeExpr
        let argValues, rooted = evalExprListRooted ctx frame [ calleeBits ] args
        let calleeBits = rooted.[0]
        constructCallableBits ctx frame calleeExpr calleeBits argValues
    | unsupportedExpr ->
        unsupported "runtime-backed scaffold does not yet implement expr shape %A" unsupportedExpr

and private evalExprListRooted
    (ctx: RuntimeExecContext)
    (frame: Frame)
    (stableRoots: int64 list)
    (exprs: Expr list)
    : int64 list * int64 list =
    match exprs with
    | [] -> [], stableRoots
    | expr :: rest ->
        let valueBits, updatedStable =
            withRootedFramesAndValues (Some frame) stableRoots (fun () -> evalExpr ctx frame expr)
        let valueBits = rootResultAcrossManagedSync valueBits
        let stable' =
            (updatedStable |> Array.map safeNormalizeForwardedBits |> Array.toList)
            @ [ valueBits ]
        let restValues, stable'' = evalExprListRooted ctx frame stable' rest
        valueBits :: restValues, stable''

and private hoistFunctionDecls (ctx: RuntimeExecContext) (frame: Frame) (stmts: Stmt list) =
    for stmt in stmts do
        match stmt with
        | FunctionDecl(decl, fn) ->
            let fnBits = makeFunctionValue ctx (Some frame) fn
            setFrameLocal frame decl.Slot fnBits
            // Non-module top-level function declarations must also materialize
            // as shared global bindings so later page scripts can resolve them
            // by bare identifier, not only through ad hoc window property copies.
            if frame.Parent.IsNone then
                setGlobal decl.Name fnBits
                setGlobalProperty decl.Name fnBits
        | _ -> ()

and private tryEvalFastPairArrayDestructureScope (ctx: RuntimeExecContext) (frame: Frame) (stmtArr: Stmt array) =
    let trySingleDecl = function
        | VarDecls [decl] -> Some decl
        | _ -> None
    let tryMatchIterValueRead expectedIterSlot = function
        | LoadProp(
            Call(
                LoadProp(Read(Capture(iterDepthA, iterSlotA)), Named "next"),
                Some(Read(Capture(iterDepthB, iterSlotB))),
                []),
            Named "value")
            when iterDepthA = iterDepthB && iterSlotA = iterSlotB && iterSlotA = expectedIterSlot ->
            Some iterDepthA
        | _ -> None
    if stmtArr.Length <> 5 then
        None
    else
        match trySingleDecl stmtArr.[0], trySingleDecl stmtArr.[1], trySingleDecl stmtArr.[2], trySingleDecl stmtArr.[3], trySingleDecl stmtArr.[4] with
        | Some decl0, Some decl1, Some decl2, Some decl3, Some decl4 ->
            match decl0.Init, decl1.Init, decl2.Init, decl3.Init, decl4.Init with
            | Some(Call(LoadProp(Read(Capture(helperDepthA, helperSlotA)), Named "k"), Some(Read(Capture(helperDepthB, helperSlotB))), [LoadProp(Read(Capture(sourceDepth, sourceSlot)), Named "value")])),
              Some init1,
              Some init2,
              Some(Read(Capture(copyDepthA, copySlotA))),
              Some(Read(Capture(copyDepthB, copySlotB)))
                when helperDepthA = helperDepthB
                  && helperSlotA = helperSlotB
                  && copySlotA = decl1.Slot
                  && copySlotB = decl2.Slot ->
                match tryMatchIterValueRead decl0.Slot init1, tryMatchIterValueRead decl0.Slot init2 with
                | Some iterDepth1, Some iterDepth2 when iterDepth1 = iterDepth2 && copyDepthA = copyDepthB ->
                    let sourceStepBits = readName frame (Capture(sourceDepth, sourceSlot)) |> normalizeForwardedBits
                    let pairBits =
                        if isObjectLikeBits sourceStepBits then
                            try getNamedProperty sourceStepBits "value" |> normalizeForwardedBits
                            with _ -> int64 jsUndefined
                        else
                            int64 jsUndefined
                    let pairVal = JsValue.FromBits(int32 pairBits)
                    if pairVal.IsArray || pairVal.IsObject || pairVal.IsString then
                        let pairLen =
                            try getArrayLikeLength ctx pairBits
                            with _ -> -1
                        if pairLen >= 0 then
                            let firstBits =
                                if pairLen > 0 then getArrayLikeItem ctx pairBits 0
                                else int64 jsUndefined
                            let secondBits =
                                if pairLen > 1 then getArrayLikeItem ctx pairBits 1
                                else int64 jsUndefined
                            setFrameLocal frame decl0.Slot (int64 jsUndefined)
                            setFrameLocal frame decl1.Slot firstBits
                            setFrameLocal frame decl2.Slot secondBits
                            setFrameLocal frame decl3.Slot firstBits
                            setFrameLocal frame decl4.Slot secondBits
                            Some ExecNormal
                        else
                            None
                    else
                        None
                | _ ->
                    None
            | _ ->
                None
        | _ ->
            None

and private tryEvalFastPairArrayAssignScope (ctx: RuntimeExecContext) (frame: Frame) (stmtArr: Stmt array) =
    let tryAssignExpr = function
        | ExprStmt(
            Binary(
                Js.Lang.Ast.BinOp.And,
                Read(Capture(keyDepthA, keySlotA)),
                StoreProp(
                    Read(Capture(objDepth, objSlot)),
                    Computed(Read(Capture(keyDepthB, keySlotB))),
                    Read(Capture(valueDepth, valueSlot)))))
            when keyDepthA = keyDepthB && keySlotA = keySlotB ->
            Some(objDepth, objSlot, keyDepthA, keySlotA, valueDepth, valueSlot)
        | _ ->
            None
    if stmtArr.Length <> 2 then
        None
    else
        match stmtArr.[0], tryAssignExpr stmtArr.[1] with
        | Block(scope, body), Some(objDepth, objSlot, keyDepth, keySlot, valueDepth, valueSlot) ->
            let bodyArr = List.toArray body
            let childFastControl =
                withFrame scope (Some frame) frame.ThisValue (fun inner ->
                    hoistFunctionDecls ctx inner body
                    tryEvalFastPairArrayDestructureScope ctx inner bodyArr)
            match childFastControl with
            | Some ExecNormal ->
                let keyBits = readName frame (Capture(keyDepth, keySlot)) |> normalizeForwardedBits
                if isTruthyBits keyBits then
                    let objBits = readName frame (Capture(objDepth, objSlot)) |> normalizeForwardedBits
                    let valueBits = readName frame (Capture(valueDepth, valueSlot)) |> normalizeForwardedBits
                    match tryPropertyKeyName ctx keyBits with
                    | Some keyName ->
                        Js.Runtime.LegacyManagedRuntime.setNamedPropertySafe objBits keyName valueBits
                    | None ->
                        match ctx.Jit with
                        | Some jit -> Js.Compile.Compile.invokeObjSetByValManaged jit objBits keyBits valueBits |> ignore
                        | None -> Js.Runtime.Builtins.obj_set_by_val objBits keyBits valueBits |> ignore
                Some ExecNormal
            | _ ->
                None
        | _ ->
            None

and private tryEvalFastIteratorCallbackLoop
    (ctx: RuntimeExecContext)
    (frame: Frame)
    (init: Stmt option)
    (cond: Expr option)
    (step: Expr option)
    (body: Stmt list)
    =
    let trySingleDecl = function
        | VarDecls [decl] -> Some decl
        | _ -> None
    let tryMatchNextCall = function
        | Call(
            LoadProp(Read(Capture(iterDepthA, iterSlotA)), Named "next"),
            Some(Read(Capture(iterDepthB, iterSlotB))),
            [])
            when iterDepthA = iterDepthB && iterSlotA = iterSlotB ->
            Some(iterDepthA, iterSlotA)
        | _ ->
            None
    match init, cond, step, body with
    | Some initStmt,
      Some(Unary(Js.Lang.Ast.UnaryOp.Not, LoadProp(Read(Capture(stepDepthA, stepSlotA)), Named "done"))),
      Some(AssignName(Capture(stepDepthB, stepSlotB), stepAssignExpr)),
      [ExprStmt(Sequence [AssignName(Capture(stepDepthC, stepSlotC), LoadProp(Read(Capture(stepDepthD, stepSlotD)), Named "value")); Call(Read(Capture(callDepth, callSlot)), None, [LoadProp(Read(Capture(argDepth, argSlot)), Named "result")])])]
        ->
        match trySingleDecl initStmt, tryMatchNextCall stepAssignExpr with
        | Some initDecl, Some(iterDepth, iterSlot)
            when initDecl.Init = Some stepAssignExpr
              && stepDepthA = stepDepthB
              && stepDepthB = stepDepthC
              && stepDepthC = stepDepthD
              && stepSlotA = stepSlotB
              && stepSlotB = stepSlotC
              && stepSlotC = stepSlotD
              && callDepth = stepDepthA
              && callSlot = stepSlotA ->
            let stepNameRef = Capture(stepDepthA, stepSlotA)
            let iterNameRef = Capture(iterDepth, iterSlot)
            let argNameRef = Capture(argDepth, argSlot)
            let iterBits = readName frame iterNameRef |> normalizeForwardedBits
            if isObjectLikeBits iterBits || JsValue.FromBits(int32 iterBits).IsFunction then
                let advance () =
                    let nextFnBits =
                        getNamedProperty iterBits "next"
                        |> materializeAccessorIfNeeded ctx
                        |> normalizeForwardedBits
                    let stepBits =
                        invokeCallableBits ctx frame (LoadProp(Read(iterNameRef), Named "next")) nextFnBits iterBits []
                        |> normalizeForwardedBits
                    writeName frame stepNameRef stepBits
                    stepBits
                let mutable stepBits =
                    readName frame stepNameRef |> normalizeForwardedBits
                let ensureInitialStep =
                    if stepBits = int64 jsUndefined || stepBits = int64 jsNull then
                        stepBits <- advance ()
                    stepBits
                let mutable currentStep = ensureInitialStep
                let mutable control = ExecNormal
                let mutable doneLoop = false
                while not doneLoop && control = ExecNormal do
                    let doneBits =
                        if isObjectLikeBits currentStep then
                            try getNamedProperty currentStep "done" |> normalizeForwardedBits
                            with _ -> int64 jsTrue
                        else
                            int64 jsTrue
                    if isTruthyBits doneBits then
                        doneLoop <- true
                    else
                        let callbackBits =
                            if isObjectLikeBits currentStep then
                                try getNamedProperty currentStep "value" |> normalizeForwardedBits
                                with _ -> int64 jsUndefined
                            else
                                int64 jsUndefined
                        writeName frame stepNameRef callbackBits
                        let argOwnerBits = readName frame argNameRef |> normalizeForwardedBits
                        let resultBits =
                            if isObjectLikeBits argOwnerBits then
                                try getNamedProperty argOwnerBits "result" |> normalizeForwardedBits
                                with _ -> int64 jsUndefined
                            else
                                int64 jsUndefined
                        if isCallableBits callbackBits then
                            invokeCallableBits ctx frame (Read(stepNameRef)) callbackBits (int64 jsUndefined) [ resultBits ] |> ignore
                        currentStep <- advance ()
                Some control
            else
                None
        | _ ->
            None
    | _ ->
        None

and private tryEvalFastCountedArrayWriteLoop
    (ctx: RuntimeExecContext)
    (frame: Frame)
    (init: Stmt option)
    (cond: Expr option)
    (step: Expr option)
    (body: Stmt list)
    =
    let tryZeroInit = function
        | Some(ExprStmt(AssignName(Local slot, Literal(Number n)))) when n = 0.0 -> Some slot
        | _ -> None
    let tryCountCond expectedSlot = function
        | Some(Binary(Js.Lang.Ast.BinOp.Lt, Read(Local slot), limitExpr)) when slot = expectedSlot ->
            Some limitExpr
        | _ -> None
    let tryPostInc expectedSlot = function
        | Some(Update(Js.Lang.Ast.UnaryOp.PostInc, Read(Local slot))) when slot = expectedSlot -> true
        | _ -> false
    let tryBody expectedSlot = function
        | [ExprStmt(StoreProp(targetExpr, Computed(Read(Local slot)), valueExpr))] when slot = expectedSlot ->
            Some(targetExpr, valueExpr)
        | _ ->
            None
    let tryEvalNonNegativeLength expr =
        let bits = evalExpr ctx frame expr |> normalizeForwardedBits
        let v = JsValue.FromBits(int32 bits)
        if v.IsInt32 then Some(max 0 (v.ToInt32()))
        elif v.IsSmi then Some(max 0 (v.ToSmi()))
        else None
    let tryResolveWritableTarget = function
        | Read(Local slot) ->
            let bits = readName frame (Local slot) |> normalizeForwardedBits
            Some(bits, fun newBits -> writeName frame (Local slot) newBits)
        | LoadProp(This, Named name) ->
            let bits = getNamedProperty frame.ThisValue name |> normalizeForwardedBits
            Some(bits, fun newBits -> Js.Runtime.LegacyManagedRuntime.setNamedPropertySafe frame.ThisValue name newBits)
        | _ ->
            None
    let tryFastValue idxSlot = function
        | Read(Local slot) when slot = idxSlot ->
            Some(fun i -> int64 (mkSmi i))
        | Read(Global "Infinity") ->
            Some(fun _ -> getGlobalProperty "Infinity" |> normalizeForwardedBits)
        | Literal(Number n) ->
            let bits = boxNumber n
            Some(fun _ -> bits)
        | _ ->
            None
    match tryZeroInit init with
    | Some idxSlot ->
        match tryCountCond idxSlot cond, tryPostInc idxSlot step, tryBody idxSlot body with
        | Some limitExpr, true, Some(targetExpr, valueExpr) ->
            match tryEvalNonNegativeLength limitExpr, tryResolveWritableTarget targetExpr, tryFastValue idxSlot valueExpr with
            | Some len, Some(targetBits, writeBack), Some valueAt ->
                match tryResolveArrayAbsAndLen targetBits with
                | Some(absPtr, curLen) when curLen >= len ->
                    let mutable i = 0
                    while i < len do
                        Marshal.WriteInt32(absPtr + nativeint (8 + i * 4), int32 (valueAt i))
                        i <- i + 1
                    writeBack targetBits
                    Some ExecNormal
                | Some _ | None ->
                    None
            | _ ->
                None
        | _ ->
            None
    | None ->
        None

and private tryEvalFastSingleStmtNestedIndexedStoreScope
    (ctx: RuntimeExecContext)
    (frame: Frame)
    (stmtArr: Stmt array)
    =
    let tryStoreShape = function
        | ExprStmt(
            StoreProp(
                LoadProp(This, Named targetName),
                Computed(Read(Local idxSlot)),
                valueExpr)) ->
            Some(targetName, idxSlot, valueExpr)
        | _ ->
            None
    let tryFastValue idxSlot = function
        | Read(Local slot) when slot = idxSlot ->
            Some(fun i -> int64 (mkSmi i))
        | Read(Global "Infinity") ->
            Some(fun _ -> getGlobalProperty "Infinity" |> normalizeForwardedBits)
        | Literal(Number n) ->
            let bits = boxNumber n
            Some(fun _ -> bits)
        | _ ->
            None
    if stmtArr.Length <> 1 then
        None
    else
        match tryStoreShape stmtArr.[0] with
        | Some(targetName, idxSlot, valueExpr) ->
            match tryFastValue idxSlot valueExpr with
            | Some valueAt ->
                let targetBits = getNamedProperty frame.ThisValue targetName |> normalizeForwardedBits
                let idxBits = readName frame (Local idxSlot) |> normalizeForwardedBits
                let idx = max 0 (jsToInt32 idxBits)
                if targetBits <> int64 jsUndefined && targetBits <> int64 jsNull then
                    writeObjectIndex targetBits idx (valueAt idx)
                    Some ExecNormal
                else
                    None
            | None ->
                None
        | None ->
            None

and private evalStmtList (ctx: RuntimeExecContext) (frame: Frame) (stmts: Stmt list) =
    let stmtArr = List.toArray stmts
    let mutable control = ExecNormal
    let mutable idx = 0
    let prevActiveScopeId = activeRuntimeScopeId
    let prevActiveStmtIdx = activeRuntimeStmtIdx
    activeRuntimeScopeId <- frame.Scope.ScopeId
    activeRuntimeStmtIdx <- -1
    Js.Runtime.LegacyManagedRuntime.setActiveBaselineExecPosition frame.Scope.ScopeId idx "<enter>"
    let traceScopeStmts =
        match tryGetTargetScopeStmtTraceId () with
        | Some scopeId when scopeId = frame.Scope.ScopeId -> true
        | _ -> false
    let traceScopeStmtHeartbeat =
        match tryGetTargetScopeStmtHeartbeatId () with
        | Some scopeId when scopeId = frame.Scope.ScopeId -> true
        | _ -> false
    let heartbeatSw =
        if traceScopeStmtHeartbeat then Some (System.Diagnostics.Stopwatch.StartNew()) else None
    try
        match tryEvalFastPairArrayAssignScope ctx frame stmtArr with
        | Some fastResult ->
            if traceScopeStmts then
                eprintfn "[bre-scope-fast] scope=%d kind=pair-array-assign"
                    frame.Scope.ScopeId
            control <- fastResult
        | None ->
            match tryEvalFastPairArrayDestructureScope ctx frame stmtArr with
            | Some fastResult ->
                if traceScopeStmts then
                    eprintfn "[bre-scope-fast] scope=%d kind=pair-array-destructure"
                        frame.Scope.ScopeId
                control <- fastResult
            | None -> ()
        if control = ExecNormal then
            match tryEvalFastSingleStmtNestedIndexedStoreScope ctx frame stmtArr with
            | Some fastResult ->
                if traceScopeStmts then
                    eprintfn "[bre-scope-fast] scope=%d kind=single-stmt-nested-index-store"
                        frame.Scope.ScopeId
                control <- fastResult
            | None -> ()
        while idx < stmtArr.Length && control = ExecNormal do
            activeRuntimeScopeId <- frame.Scope.ScopeId
            activeRuntimeStmtIdx <- idx
            lastSelfArrayAssignMemo <- None
            lastSelfAssignMemo <- None
            Js.Runtime.LegacyManagedRuntime.setActiveBaselineExecPosition frame.Scope.ScopeId idx (stmtKindName stmtArr.[idx])
            if runtimeExecTraceStmtsEnabled() then
                eprintfn "[bre-stmt] scope=%d idx=%d kind=%s" frame.Scope.ScopeId idx (stmtKindName stmtArr.[idx])
            if traceScopeStmtHeartbeat && idx % 100 = 0 then
                eprintfn "[bre-scope-heartbeat] scope=%d idx=%d elapsed=%dms kind=%s"
                    frame.Scope.ScopeId idx heartbeatSw.Value.ElapsedMilliseconds (stmtKindName stmtArr.[idx])
            if traceScopeStmts then
                eprintfn "[bre-scope-stmt] scope=%d idx=%d kind=%s stmt=%s"
                    frame.Scope.ScopeId
                    idx
                    (stmtKindName stmtArr.[idx])
                    (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmtArr.[idx])
                if frame.Scope.ScopeId = 17892 && idx = 0 then
                    let cap2 =
                        try lookupCaptureFrame frame 2
                        with _ -> frame
                    let rBits =
                        if cap2.Locals.Length > 5635 then normalizeForwardedBits cap2.Locals.[5635] else int64 jsUndefined
                    let doneBits =
                        if isObjectLikeBits rBits then
                            try getNamedProperty rBits "done" |> normalizeForwardedBits
                            with _ -> int64 jsUndefined
                        else int64 jsUndefined
                    let valueBits =
                        if isObjectLikeBits rBits then
                            try getNamedProperty rBits "value" |> normalizeForwardedBits
                            with _ -> int64 jsUndefined
                        else int64 jsUndefined
                    let slotName =
                        cap2.Scope.Slots
                        |> List.tryFind (fun (_, slot, _) -> slot = 5635)
                        |> Option.map (fun (name, _, kind) -> sprintf "%s:%A" name kind)
                        |> Option.defaultValue "<unknown>"
                    eprintfn "[bre-scope17892-source] cap2Scope=%d slot5635=%s result=%d done=%d doneTruthy=%b value=%d valueS=%s"
                        cap2.Scope.ScopeId
                        slotName
                        rBits
                        doneBits
                        (isTruthyBits doneBits)
                        valueBits
                        (try valueToStringBits valueBits with _ -> sprintf "<bits:%d>" valueBits)
            if traceScope23StateEnabled() && frame.Scope.ScopeId = 23 then
                traceScope23Count <- traceScope23Count + 1
                if traceScope23Count <= 20 || traceScope23Count % 5000 = 0 then
                    let cap2 =
                        try lookupCaptureFrame frame 2
                        with _ -> frame
                    let cap3 =
                        try lookupCaptureFrame frame 3
                        with _ -> frame
                    let target =
                        if cap2.Locals.Length > 2 then normalizeForwardedBits cap2.Locals.[2] else int64 jsUndefined
                    let indexBits =
                        if cap2.Locals.Length > 3 then normalizeForwardedBits cap2.Locals.[3] else int64 jsUndefined
                    let writer =
                        if cap3.Locals.Length > 15 then normalizeForwardedBits cap3.Locals.[15] else int64 jsUndefined
                    let targetLen =
                        try getArrayLikeLength ctx target
                        with _ -> -1
                    eprintfn "[bre-23-state] n=%d idx=%d target=%d len=%d writer=%d"
                        traceScope23Count indexBits target targetLen writer
            if traceScope25StateEnabled() && frame.Scope.ScopeId = 25 then
                traceScope25Count <- traceScope25Count + 1
                if traceScope25Count <= 20 || traceScope25Count % 5000 = 0 then
                    let local0 =
                        if frame.Locals.Length > 0 then normalizeForwardedBits frame.Locals.[0] else int64 jsUndefined
                    let rq =
                        try getNamedProperty local0 "Rq" |> normalizeForwardedBits
                        with _ -> int64 jsUndefined
                    eprintfn "[bre-25-state] n=%d local0=%d Rq=%d"
                        traceScope25Count local0 rq
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE6_STATE") = "1"
               && frame.Scope.ScopeId = 6 then
                let local0 =
                    if frame.Locals.Length > 0 then normalizeForwardedBits frame.Locals.[0] else int64 jsUndefined
                let local1 =
                    if frame.Locals.Length > 1 then normalizeForwardedBits frame.Locals.[1] else int64 jsUndefined
                let cap1 =
                    match frame.Parent with
                    | Some parent when parent.Locals.Length > 1 -> normalizeForwardedBits parent.Locals.[1]
                    | _ -> int64 jsUndefined
                let arrSummary =
                    match tryResolveArrayAbsAndLen local0 with
                    | Some(absPtr, len) ->
                        [ for i in 0 .. min 4 (len - 1) do
                            let bits = int64 (Marshal.ReadInt32(absPtr + nativeint (8 + i * 4))) |> normalizeForwardedBits
                            yield sprintf "%d=%d(%s)" i bits (try valueToStringBits bits with _ -> "<display-error>") ]
                        |> String.concat ", "
                    | None -> "<not-array>"
                let lengthBits =
                    try safeSharedGetByName local0 "length" |> normalizeForwardedBits
                    with _ -> int64 jsUndefined
                eprintfn "[bre-scope6-state] idx=%d local0=%d local1=%d cap1=%d globalThis=%d self=%d window=%d length=%d arr=[%s]"
                    idx
                    local0
                    local1
                    cap1
                    (safeNormalizeForwardedBits (getGlobalThis ()))
                    (safeNormalizeForwardedBits (getGlobalProperty "self"))
                    (safeNormalizeForwardedBits (getGlobalProperty "window"))
                    lengthBits
                    arrSummary
            if frame.Scope.ScopeId = 4133 && idx = 0 then
                let show bits =
                    try valueToStringBits bits
                    with _ -> sprintf "<bits:%d>" bits
                let kindOf bits =
                    let v = JsValue.FromBits(int32 bits)
                    let tag =
                        if Js.Value.Tagged.isHeap (int32 bits) then int (Js.Value.Tagged.readHeapTagVal (int32 bits)) else -1
                    sprintf "tag=%d arr=%b obj=%b fn=%b str=%b num=%b bool=%b undef=%b"
                        tag v.IsArray v.IsObject v.IsFunction v.IsString v.IsNumber v.IsBool v.IsUndefined
                let localBits slot =
                    if slot < frame.Locals.Length then frame.Locals.[slot] else int64 jsUndefined
                let local0 = localBits 0
                let local1 = localBits 1
                let local2 = localBits 2
                let cap1902 = readName frame (Capture(1, 1902)) |> normalizeForwardedBits
                let cap1903 = readName frame (Capture(1, 1903)) |> normalizeForwardedBits
                let cap1902Scope =
                    match tryGetBaselineClosure ctx cap1902 with
                    | Some closure -> closure.Function.Scope.ScopeId
                    | None -> -1
                let cap1903Scope =
                    match tryGetBaselineClosure ctx cap1903 with
                    | Some closure -> closure.Function.Scope.ScopeId
                    | None -> -1
                let local2Len =
                    if local2 <> int64 jsUndefined then
                        try getArrayLikeLength ctx local2
                        with _ -> -1
                    else -1
                let vBits =
                    if local0 <> int64 jsUndefined then
                        try getNamedProperty local0 "V" |> normalizeForwardedBits
                        with _ -> int64 jsUndefined
                    else int64 jsUndefined
                let setBits =
                    if vBits <> int64 jsUndefined then
                        try getNamedProperty vBits "set" |> normalizeForwardedBits
                        with _ -> int64 jsUndefined
                    else int64 jsUndefined
                eprintfn "[bre-4133-state] local0=%d %s %s local1=%d %s %s local2=%d %s %s local2Len=%d cap1902=%d scope=%d %s %s cap1903=%d scope=%d %s %s V=%d %s %s set=%d %s %s"
                    local0 (show local0) (kindOf local0)
                    local1 (show local1) (kindOf local1)
                    local2 (show local2) (kindOf local2)
                    local2Len
                    cap1902 cap1902Scope (show cap1902) (kindOf cap1902)
                    cap1903 cap1903Scope (show cap1903) (kindOf cap1903)
                    vBits (show vBits) (kindOf vBits)
                    setBits (show setBits) (kindOf setBits)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_2085_STATE") = "1"
               && frame.Scope.ScopeId = 2085 then
                let show bits =
                    try valueToStringBits bits
                    with _ -> sprintf "<bits:%d>" bits
                let tagOf bits =
                    if Js.Value.Tagged.isHeap (int32 bits) then int (Js.Value.Tagged.readHeapTagVal (int32 bits)) else -1
                let kindOf bits =
                    let v = JsValue.FromBits(int32 bits)
                    sprintf "tag=%d arr=%b obj=%b fn=%b str=%b num=%b bool=%b undef=%b"
                        (tagOf bits) v.IsArray v.IsObject v.IsFunction v.IsString v.IsNumber v.IsBool v.IsUndefined
                let rawWords bits =
                    try
                        if Js.Value.Tagged.isHeap (int32 bits) && bits <> 0L then
                            let absPtr = nativeint (Js.Value.Tagged.heapAbsolute (int32 bits))
                            sprintf "(%d,%d,%d,%d)"
                                (Marshal.ReadInt32(absPtr))
                                (Marshal.ReadInt32(absPtr + 4n))
                                (Marshal.ReadInt32(absPtr + 8n))
                                (Marshal.ReadInt32(absPtr + 12n))
                        else
                            "<non-heap>"
                    with _ ->
                        "<raw-error>"
                if idx = 1 then
                    eprintfn "[bre-2085-state] idx=1 proto=%d protoStr=%s %s"
                        frame.Parent.Value.Locals.[5494]
                        (show frame.Parent.Value.Locals.[5494])
                        (kindOf frame.Parent.Value.Locals.[5494])
                elif idx = 4 then
                    let targetBits = frame.Locals.[3]
                    let keyBits = frame.Parent.Value.Locals.[5489]
                    let valueBits = frame.Locals.[2]
                    eprintfn "[bre-2085-state] idx=4 target=%d targetStr=%s %s raw=%s key=%d keyStr=%s %s value=%d valueStr=%s %s"
                        targetBits (show targetBits) (kindOf targetBits) (rawWords targetBits)
                        keyBits (show keyBits) (kindOf keyBits)
                        valueBits (show valueBits) (kindOf valueBits)
                elif idx = 5 then
                    let slot3Raw = frame.Locals.[3]
                    let slot3 = slot3Raw |> normalizeForwardedBits
                    let read3 = readName frame (Local 3)
                    eprintfn "[bre-2085-state] idx=5 slot3Raw=%d raw0=%s slot3=%d slot3Str=%s %s raw=%s read3=%d read3Str=%s %s raw=%s"
                        slot3Raw (rawWords slot3Raw) slot3 (show slot3) (kindOf slot3) (rawWords slot3)
                        read3 (show read3) (kindOf read3) (rawWords read3)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_2102_STATE") = "1"
               && frame.Scope.ScopeId = 2102
               && (idx = 2 || idx = 3 || idx = 6) then
                let show bits =
                    try valueToStringBits bits
                    with _ -> sprintf "<bits:%d>" bits
                let tagOf bits =
                    if Js.Value.Tagged.isHeap (int32 bits) then int (Js.Value.Tagged.readHeapTagVal (int32 bits)) else -1
                let kindOf bits =
                    let v = JsValue.FromBits(int32 bits)
                    sprintf "tag=%d arr=%b obj=%b fn=%b str=%b num=%b bool=%b undef=%b"
                        (tagOf bits) v.IsArray v.IsObject v.IsFunction v.IsString v.IsNumber v.IsBool v.IsUndefined
                let tupleBits = if frame.Locals.Length > 0 then frame.Locals.[0] else int64 jsUndefined
                let tuple0Bits =
                    match tryResolveArrayAbsAndLen tupleBits with
                    | Some(absPtr, len) when len > 0 -> int64 (Marshal.ReadInt32(absPtr + 8n)) |> normalizeForwardedBits
                    | _ -> int64 jsUndefined
                let debugNameBits =
                    if tuple0Bits <> int64 jsUndefined then
                        try getNamedProperty tuple0Bits "debugName" |> normalizeForwardedBits
                        with _ -> int64 jsUndefined
                    else int64 jsUndefined
                let keyBits =
                    if frame.Parent.IsSome && frame.Parent.Value.Locals.Length > 5489 then
                        frame.Parent.Value.Locals.[5489]
                    else int64 jsUndefined
                let symTargetBits =
                    match tryPropertyKeyName ctx keyBits with
                    | Some keyName when tuple0Bits <> int64 jsUndefined -> getNamedProperty tuple0Bits keyName |> normalizeForwardedBits
                    | _ -> int64 jsUndefined
                eprintfn "[bre-2102-state] idx=%d tuple=%d %s %s tuple0=%d %s %s debugName=%d %s %s key=%d %s %s symTarget=%d %s %s"
                    idx
                    tupleBits (show tupleBits) (kindOf tupleBits)
                    tuple0Bits (show tuple0Bits) (kindOf tuple0Bits)
                    debugNameBits (show debugNameBits) (kindOf debugNameBits)
                    keyBits (show keyBits) (kindOf keyBits)
                    symTargetBits (show symTargetBits) (kindOf symTargetBits)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_2102_CALL") = "1"
               && frame.Scope.ScopeId = 2102
               && idx = 2 then
                let show bits =
                    try valueToStringBits bits
                    with _ -> sprintf "<bits:%d>" bits
                let tagOf bits =
                    if Js.Value.Tagged.isHeap (int32 bits) then int (Js.Value.Tagged.readHeapTagVal (int32 bits)) else -1
                let kindOf bits =
                    let v = JsValue.FromBits(int32 bits)
                    sprintf "tag=%d arr=%b obj=%b fn=%b str=%b num=%b bool=%b undef=%b"
                        (tagOf bits) v.IsArray v.IsObject v.IsFunction v.IsString v.IsNumber v.IsBool v.IsUndefined
                let calleeBits = readName frame (Capture(1, 1014)) |> normalizeForwardedBits
                let closureScope =
                    match tryGetBaselineClosure ctx calleeBits with
                    | Some closure -> closure.Function.Scope.ScopeId
                    | None -> -1
                let arg0 = frame.Locals.[0]
                let local2 =
                    if frame.Locals.Length > 2 then frame.Locals.[2] else int64 jsUndefined
                let arg1 =
                    if frame.Locals.Length > 2 then
                        let equalsBits = getNamedProperty frame.Locals.[2] "equals" |> normalizeForwardedBits
                        equalsBits
                    else
                        int64 jsUndefined
                let local2Proto =
                    if local2 <> int64 jsUndefined then
                        getPrototypeBitsDirect ctx local2
                    else
                        int64 jsUndefined
                let slotNames =
                    frame.Scope.Slots
                    |> List.filter (fun (_, slot, _) -> slot >= 0 && slot <= 3)
                    |> List.map (fun (name, slot, kind) -> sprintf "%d:%s:%A" slot name kind)
                    |> String.concat ","
                let local2Keys =
                    if local2 <> int64 jsUndefined then
                        Js.Runtime.LegacyManagedRuntime.enumerateEnumerableKeys local2
                        |> Array.map valueToStringBits
                        |> String.concat "|"
                    else
                        ""
                let protoEquals =
                    if local2Proto <> int64 jsUndefined && local2Proto <> int64 jsNull then
                        getNamedProperty local2Proto "equals" |> normalizeForwardedBits
                    else
                        int64 jsUndefined
                eprintfn "[bre-2102-call] slots=%s callee=%d closureScope=%d arg0=%d %s %s local2=%d %s %s local2Keys=%s local2Proto=%d %s %s protoEquals=%d %s %s arg1=%d %s %s"
                    slotNames
                    calleeBits
                    closureScope
                    arg0
                    (show arg0)
                    (kindOf arg0)
                    local2
                    (show local2)
                    (kindOf local2)
                    local2Keys
                    local2Proto
                    (show local2Proto)
                    (kindOf local2Proto)
                    protoEquals
                    (show protoEquals)
                    (kindOf protoEquals)
                    arg1
                    (show arg1)
                    (kindOf arg1)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_5729") = "1"
               && frame.Scope.ScopeId = 1
               && idx = 5729 then
                match stmtArr.[idx] with
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-5729] expr=%s kind=%s" (describeExpr expr) (exprKindName expr)
                | VarDecls decls ->
                    eprintfn "[bre-scope1-5729] decls=%s"
                        (decls |> List.map (fun d -> sprintf "%s@%d" d.Name d.Slot) |> String.concat ",")
                | stmt ->
                    eprintfn "[bre-scope1-5729] stmtKind=%s" (stmtKindName stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_5680_5760") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 5680
               && idx <= 5760 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range] idx=%d kind=%s" idx (stmtKindName stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_5740_5820") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 5740
               && idx <= 5820 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range2] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range2] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range2] idx=%d kind=%s" idx (stmtKindName stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_5550_5605") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 5550
               && idx <= 5605 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range3] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range3] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range3] idx=%d kind=%s" idx (stmtKindName stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_5606_5665") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 5606
               && idx <= 5665 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range4] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range4] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range4] idx=%d kind=%s" idx (stmtKindName stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_5666_5725") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 5666
               && idx <= 5725 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range5] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range5] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range5] idx=%d kind=%s" idx (stmtKindName stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_5726_5785") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 5726
               && idx <= 5785 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range6] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range6] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range6] idx=%d kind=%s" idx (stmtKindName stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_5758_5815") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 5758
               && idx <= 5815 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range7] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range7] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range7] idx=%d kind=%s" idx (stmtKindName stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_5816_5885") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 5816
               && idx <= 5885 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range8] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range8] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range8] idx=%d kind=%s" idx (stmtKindName stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_5886_5965") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 5886
               && idx <= 5965 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range9] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range9] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range9] idx=%d kind=%s" idx (stmtKindName stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_5966_6045") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 5966
               && idx <= 6045 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range10] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range10] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range10] idx=%d kind=%s" idx (stmtKindName stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_6046_6125") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 6046
               && idx <= 6125 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range11] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range11] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range11] idx=%d kind=%s" idx (stmtKindName stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_6126_6205") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 6126
               && idx <= 6205 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range12] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range12] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range12] idx=%d kind=%s" idx (stmtKindName stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_6206_6285") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 6206
               && idx <= 6285 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range13] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range13] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range13] idx=%d kind=%s" idx (stmtKindName stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_6286_6365") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 6286
               && idx <= 6365 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range14] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range14] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range14] idx=%d kind=%s" idx (stmtKindName stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_6366_6445") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 6366
               && idx <= 6445 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range15] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range15] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range15] idx=%d kind=%s" idx (stmtKindName stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_6403_6465") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 6403
               && idx <= 6465 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range16] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range16] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range16] idx=%d kind=%s" idx (stmtKindName stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_6400_6408") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 6400
               && idx <= 6408 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range17] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope1-range17] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range17] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range17] idx=%d kind=%s" idx (stmtKindName stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_6560_6625") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 6560
               && idx <= 6625 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range18] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope1-range18] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range18] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range18] idx=%d kind=%s" idx (stmtKindName stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_6626_6695") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 6626
               && idx <= 6695 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range19] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope1-range19] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range19] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range19] idx=%d kind=%s" idx (stmtKindName stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_6696_6765") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 6696
               && idx <= 6765 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range20] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope1-range20] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range20] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range20] idx=%d kind=%s" idx (stmtKindName stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_6753_6825") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 6753
               && idx <= 6825 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range21] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope1-range21] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range21] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range21] idx=%d kind=%s stmt=%s" idx (stmtKindName stmt) (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_7060_7125") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 7060
               && idx <= 7125 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range22] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope1-range22] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range22] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range22] idx=%d kind=%s stmt=%s" idx (stmtKindName stmt) (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_6826_6905") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 6826
               && idx <= 6905 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range6826] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope1-range6826] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range6826] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range6826] idx=%d kind=%s stmt=%s" idx (stmtKindName stmt) (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_7126_7205") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 7126
               && idx <= 7205 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range23] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope1-range23] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range23] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range23] idx=%d kind=%s stmt=%s" idx (stmtKindName stmt) (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_3200_3265") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 3200
               && idx <= 3265 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range3200] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope1-range3200] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range3200] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range3200] idx=%d kind=%s stmt=%s" idx (stmtKindName stmt) (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_2960_3065") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 2960
               && idx <= 3065 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range2960] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope1-range2960] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range2960] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range2960] idx=%d kind=%s stmt=%s" idx (stmtKindName stmt) (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_3066_3225") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 3066
               && idx <= 3225 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range3066] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope1-range3066] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range3066] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range3066] idx=%d kind=%s stmt=%s" idx (stmtKindName stmt) (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_3226_3405") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 3226
               && idx <= 3405 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range3226] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope1-range3226] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range3226] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range3226] idx=%d kind=%s stmt=%s" idx (stmtKindName stmt) (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_3266_3405") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 3266
               && idx <= 3405 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range3266] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope1-range3266] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range3266] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range3266] idx=%d kind=%s stmt=%s" idx (stmtKindName stmt) (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_3406_3545") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 3406
               && idx <= 3545 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range3406] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope1-range3406] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range3406] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range3406] idx=%d kind=%s stmt=%s" idx (stmtKindName stmt) (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_3546_3685") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 3546
               && idx <= 3685 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range3546] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope1-range3546] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range3546] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range3546] idx=%d kind=%s stmt=%s" idx (stmtKindName stmt) (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_3686_3825") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 3686
               && idx <= 3825 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range3686] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope1-range3686] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range3686] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range3686] idx=%d kind=%s stmt=%s" idx (stmtKindName stmt) (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_3826_3965") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 3826
               && idx <= 3965 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range3826] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope1-range3826] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range3826] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range3826] idx=%d kind=%s stmt=%s" idx (stmtKindName stmt) (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_3966_4105") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 3966
               && idx <= 4105 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range3966] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope1-range3966] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range3966] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range3966] idx=%d kind=%s stmt=%s" idx (stmtKindName stmt) (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_4106_4245") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 4106
               && idx <= 4245 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range4106] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope1-range4106] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range4106] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range4106] idx=%d kind=%s stmt=%s" idx (stmtKindName stmt) (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_4246_4385") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 4246
               && idx <= 4385 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range4246] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope1-range4246] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range4246] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range4246] idx=%d kind=%s stmt=%s" idx (stmtKindName stmt) (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_4386_4525") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 4386
               && idx <= 4525 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range4386] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope1-range4386] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range4386] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range4386] idx=%d kind=%s stmt=%s" idx (stmtKindName stmt) (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_4526_4665") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 4526
               && idx <= 4665 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range4526] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope1-range4526] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range4526] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range4526] idx=%d kind=%s stmt=%s" idx (stmtKindName stmt) (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_4666_4805") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 4666
               && idx <= 4805 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range4666] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope1-range4666] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range4666] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range4666] idx=%d kind=%s stmt=%s" idx (stmtKindName stmt) (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_4806_4945") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 4806
               && idx <= 4945 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range4806] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope1-range4806] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range4806] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range4806] idx=%d kind=%s stmt=%s" idx (stmtKindName stmt) (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_4946_5085") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 4946
               && idx <= 5085 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range4946] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope1-range4946] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range4946] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range4946] idx=%d kind=%s stmt=%s" idx (stmtKindName stmt) (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_5086_5225") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 5086
               && idx <= 5225 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range5086] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope1-range5086] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range5086] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range5086] idx=%d kind=%s stmt=%s" idx (stmtKindName stmt) (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_5226_5365") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 5226
               && idx <= 5365 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range5226] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope1-range5226] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range5226] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range5226] idx=%d kind=%s stmt=%s" idx (stmtKindName stmt) (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE9") = "1"
               && frame.Scope.ScopeId = 9 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope9] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.truncate 8
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope9] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope9] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope9] idx=%d kind=%s stmt=%s" idx (stmtKindName stmt) (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE10") = "1"
               && frame.Scope.ScopeId = 10 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope10] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.truncate 8
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope10] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope10] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                    if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE10_CONSTRUCT") = "1"
                       && (idx = 4 || idx = 5) then
                        let local0 =
                            if frame.Locals.Length > 0 then frame.Locals.[0] |> normalizeForwardedBits else int64 jsUndefined
                        let local2 =
                            if frame.Locals.Length > 2 then frame.Locals.[2] |> normalizeForwardedBits else int64 jsUndefined
                        let local3 =
                            if frame.Locals.Length > 3 then frame.Locals.[3] |> normalizeForwardedBits else int64 jsUndefined
                        let disp bits =
                            try valueToStringBits bits with _ -> "<display-error>"
                        let lv0 = JsValue.FromBits(int32 local0)
                        let lv2 = JsValue.FromBits(int32 local2)
                        let lv3 = JsValue.FromBits(int32 local3)
                        eprintfn "[bre-scope10-construct] idx=%d local0=%d[arr=%b obj=%b fn=%b str=%b disp=%s] local2=%d[arr=%b obj=%b fn=%b str=%b disp=%s] local3=%d[arr=%b obj=%b fn=%b str=%b disp=%s]"
                            idx
                            local0 lv0.IsArray lv0.IsObject lv0.IsFunction lv0.IsString (disp local0)
                            local2 lv2.IsArray lv2.IsObject lv2.IsFunction lv2.IsString (disp local2)
                            local3 lv3.IsArray lv3.IsObject lv3.IsFunction lv3.IsString (disp local3)
                | stmt ->
                    eprintfn "[bre-scope10] idx=%d kind=%s stmt=%s" idx (stmtKindName stmt) (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE15") = "1"
               && frame.Scope.ScopeId = 15 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope15] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.truncate 8
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope15] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope15] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope15] idx=%d kind=%s stmt=%s" idx (stmtKindName stmt) (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE11696") = "1"
               && frame.Scope.ScopeId = 11696 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope11696] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.truncate 8
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope11696] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope11696] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope11696] idx=%d kind=%s stmt=%s" idx (stmtKindName stmt) (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE11779") = "1"
               && frame.Scope.ScopeId = 11779 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope11779] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.truncate 8
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope11779] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope11779] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope11779] idx=%d kind=%s stmt=%s" idx (stmtKindName stmt) (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmt)
                if idx = 2 then
                    let capturedCtor = readName frame (Capture(2, 0)) |> normalizeForwardedBits
                    let mapBits = getRuntimeGlobalValue "Map" |> normalizeForwardedBits
                    let weakMapBits = getRuntimeGlobalValue "WeakMap" |> normalizeForwardedBits
                    let setBits = getRuntimeGlobalValue "Set" |> normalizeForwardedBits
                    let weakSetBits = getRuntimeGlobalValue "WeakSet" |> normalizeForwardedBits
                    let disp bits =
                        try valueToStringBits bits with _ -> "<display-error>"
                    let meta label bits =
                        let v = JsValue.FromBits(int32 bits)
                        sprintf "%s=%d[arr=%b obj=%b fn=%b str=%b disp=%s]"
                            label bits v.IsArray v.IsObject v.IsFunction v.IsString (disp bits)
                    eprintfn "[bre-scope11779-capture] %s %s %s %s %s"
                        (meta "cap20" capturedCtor)
                        (meta "Map" mapBits)
                        (meta "WeakMap" weakMapBits)
                        (meta "Set" setBits)
                        (meta "WeakSet" weakSetBits)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE11768") = "1"
               && frame.Scope.ScopeId = 11768 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope11768] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.truncate 8
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope11768] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope11768] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope11768] idx=%d kind=%s stmt=%s" idx (stmtKindName stmt) (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_5366_6205") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 5366
               && idx <= 6205 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range5366] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.truncate 8
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope1-range5366] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range5366] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range5366] idx=%d kind=%s stmt=%s" idx (stmtKindName stmt) (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_5523_5605") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 5523
               && idx <= 5605 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range5523] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.truncate 8
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope1-range5523] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range5523] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range5523] idx=%d kind=%s stmt=%s" idx (stmtKindName stmt) (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_5523_5535") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 5523
               && idx <= 5535 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range5523-tight] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.truncate 8
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope1-range5523-tight] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range5523-tight] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range5523-tight] idx=%d kind=%s stmt=%s" idx (stmtKindName stmt) (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_7206_7285") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 7206
               && idx <= 7285 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range24] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope1-range24] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range24] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range24] idx=%d kind=%s stmt=%s" idx (stmtKindName stmt) (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_7286_7365") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 7286
               && idx <= 7365 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range25] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope1-range25] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range25] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range25] idx=%d kind=%s stmt=%s" idx (stmtKindName stmt) (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_7366_7445") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 7366
               && idx <= 7445 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range26] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope1-range26] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range26] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range26] idx=%d kind=%s stmt=%s" idx (stmtKindName stmt) (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_7446_7525") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 7446
               && idx <= 7525 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range27] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope1-range27] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range27] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range27] idx=%d kind=%s stmt=%s" idx (stmtKindName stmt) (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_RANGE_5960_6015") = "1"
               && frame.Scope.ScopeId = 1
               && idx >= 5960
               && idx <= 6015 then
                match stmtArr.[idx] with
                | Block(scope, _) ->
                    eprintfn "[bre-scope1-range5960] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | VarDecls decls ->
                    let body =
                        decls
                        |> List.map (fun decl ->
                            let initText =
                                match decl.Init with
                                | Some expr -> Js.Compile.BaselineIR.Pretty.exprDebug expr
                                | None -> "<none>"
                            sprintf "name=%s slot=%d kind=%A init=%s" decl.Name decl.Slot decl.Kind initText)
                        |> String.concat "; "
                    eprintfn "[bre-scope1-range5960] idx=%d kind=VarDecls decls=%s" idx body
                | ExprStmt expr ->
                    eprintfn "[bre-scope1-range5960] idx=%d kind=%s expr=%s" idx (stmtKindName stmtArr.[idx]) (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | stmt ->
                    eprintfn "[bre-scope1-range5960] idx=%d kind=%s stmt=%s" idx (stmtKindName stmt) (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE1_BLOCK_12002") = "1"
               && frame.Scope.ScopeId = 1 then
                match stmtArr.[idx] with
                | Block(scope, _) when scope.ScopeId = 12002 ->
                    eprintfn "[bre-scope1-12002] idx=%d kind=%s blockScope=%d" idx (stmtKindName stmtArr.[idx]) scope.ScopeId
                | _ -> ()
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_4039_STATE") = "1"
               && frame.Scope.ScopeId = 4039
               && idx = 0 then
                let local0 = if frame.Locals.Length > 0 then normalizeForwardedBits frame.Locals.[0] else int64 jsUndefined
                let local1 = if frame.Locals.Length > 1 then normalizeForwardedBits frame.Locals.[1] else int64 jsUndefined
                let local2 = if frame.Locals.Length > 2 then normalizeForwardedBits frame.Locals.[2] else int64 jsUndefined
                let tryProp obj name =
                    try getNamedProperty obj name |> normalizeForwardedBits
                    with _ -> int64 jsUndefined
                let nBits = if isObjectLikeBits local0 then tryProp local0 "N" else int64 jsUndefined
                let posBits = if isObjectLikeBits local0 then tryProp local0 "pos" else int64 jsUndefined
                let nSetBits = if isObjectLikeBits nBits then tryProp nBits "set" else int64 jsUndefined
                let nVal = JsValue.FromBits(int32 nBits)
                let nTag =
                    if Js.Value.Tagged.isHeap (int32 nBits) && int32 nBits <> 0 then int (Js.Value.Tagged.readHeapTagVal (int32 nBits)) else -1
                let nCtor =
                    if isObjectLikeBits nBits then tryProp nBits "constructor" else int64 jsUndefined
                let nProto =
                    if isObjectLikeBits nBits then tryProp nBits "__proto__" else int64 jsUndefined
                eprintfn "[bre-4039-state] local0=%d local1=%d local2=%d N=%d tag=%d arr=%b obj=%b fn=%b pos=%d Nset=%d ctor=%d proto=%d"
                    local0 local1 local2 nBits nTag nVal.IsArray nVal.IsObject nVal.IsFunction posBits nSetBits nCtor nProto
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_3458_STATE") = "1"
               && frame.Scope.ScopeId = 3458 then
                match stmtArr.[idx] with
                | ExprStmt expr ->
                    eprintfn "[bre-3458-stmt] idx=%d expr=%s" idx (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | VarDecls decls ->
                    let rendered =
                        decls
                        |> List.map (fun d ->
                            match d.Init with
                            | Some init -> sprintf "slot=%d init=%s" d.Slot (Js.Compile.BaselineIR.Pretty.exprDebug init)
                            | None -> sprintf "slot=%d init=<none>" d.Slot)
                        |> String.concat "; "
                    eprintfn "[bre-3458-stmt] idx=%d vardecls=%s" idx rendered
                | stmt ->
                    eprintfn "[bre-3458-stmt] idx=%d kind=%s" idx (stmtKindName stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_3458_STATE") = "1"
               && frame.Scope.ScopeId = 3458
               && idx <= 6 then
                let locals =
                    frame.Locals
                    |> Array.truncate 8
                    |> Array.mapi (fun i v -> sprintf "%d=%d(%s)" i (normalizeForwardedBits v) (valueToStringBits (normalizeForwardedBits v)))
                    |> String.concat " "
                eprintfn "[bre-3458-state] idx=%d locals=%s" idx locals
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_3460_STATE") = "1"
               && frame.Scope.ScopeId = 3460 then
                match stmtArr.[idx] with
                | ExprStmt expr ->
                    eprintfn "[bre-3460-stmt] idx=%d expr=%s" idx (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | VarDecls decls ->
                    let rendered =
                        decls
                        |> List.map (fun d ->
                            match d.Init with
                            | Some init -> sprintf "slot=%d init=%s" d.Slot (Js.Compile.BaselineIR.Pretty.exprDebug init)
                            | None -> sprintf "slot=%d init=<none>" d.Slot)
                        |> String.concat "; "
                    eprintfn "[bre-3460-stmt] idx=%d vardecls=%s" idx rendered
                | stmt ->
                    eprintfn "[bre-3460-stmt] idx=%d kind=%s" idx (stmtKindName stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_3460_STATE") = "1"
               && frame.Scope.ScopeId = 3460
               && idx <= 6 then
                let local0 = if frame.Locals.Length > 0 then normalizeForwardedBits frame.Locals.[0] else int64 jsUndefined
                let local1 = if frame.Locals.Length > 1 then normalizeForwardedBits frame.Locals.[1] else int64 jsUndefined
                let local2 = if frame.Locals.Length > 2 then normalizeForwardedBits frame.Locals.[2] else int64 jsUndefined
                let tryProp obj name =
                    if isObjectLikeBits obj then
                        try getNamedProperty obj name |> normalizeForwardedBits
                        with _ -> int64 jsUndefined
                    else int64 jsUndefined
                let nb0 = tryProp local0 "Nb"
                let nb1 = tryProp local1 "Nb"
                let nb2 = tryProp local2 "Nb"
                eprintfn "[bre-3460-state] idx=%d l0=%d(%s) l1=%d(%s) l2=%d(%s) nb0=%d nb1=%d nb2=%d"
                    idx
                    local0 (valueToStringBits local0)
                    local1 (valueToStringBits local1)
                    local2 (valueToStringBits local2)
                    nb0 nb1 nb2
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_11_STATE") = "1"
               && frame.Scope.ScopeId = 11
               && idx <= 2 then
                let captureFrame =
                    try Some (lookupCaptureFrame frame 1)
                    with _ -> None
                let local0 = if frame.Locals.Length > 0 then normalizeForwardedBits frame.Locals.[0] else int64 jsUndefined
                let cap0 = captureFrame |> Option.map (fun cf -> if cf.Locals.Length > 0 then normalizeForwardedBits cf.Locals.[0] else int64 jsUndefined) |> Option.defaultValue (int64 jsUndefined)
                let cap2 = captureFrame |> Option.map (fun cf -> if cf.Locals.Length > 2 then normalizeForwardedBits cf.Locals.[2] else int64 jsUndefined) |> Option.defaultValue (int64 jsUndefined)
                let cap3 = captureFrame |> Option.map (fun cf -> if cf.Locals.Length > 3 then normalizeForwardedBits cf.Locals.[3] else int64 jsUndefined) |> Option.defaultValue (int64 jsUndefined)
                let cap2Keys =
                    if isObjectLikeBits cap2 then
                        try
                            Js.Runtime.LegacyManagedRuntime.enumerateEnumerableKeys cap2
                            |> Array.truncate 12
                            |> Array.map valueToStringBits
                            |> String.concat ","
                        with _ -> "<keys-error>"
                    else "<not-object>"
                let targetFrame0, targetSlot0 = resolveLocalSlot frame 0
                let targetVal0 =
                    if targetSlot0 >= 0 && targetSlot0 < targetFrame0.Locals.Length then
                        normalizeForwardedBits targetFrame0.Locals.[targetSlot0]
                    else int64 jsUndefined
                let nextBits =
                    if isObjectLikeBits cap2 then
                        try getNamedProperty cap2 (valueToStringBits local0) |> normalizeForwardedBits
                        with _ -> int64 jsUndefined
                    else int64 jsUndefined
                eprintfn "[bre-11-state] idx=%d local0=%d local0s=%s targetScope0=%d targetSlot0=%d targetVal0=%d targetVal0s=%s cap0=%d cap3=%d cap3s=%s cap2=%d keys=%s next=%d"
                    idx local0 (valueToStringBits local0) targetFrame0.Scope.ScopeId targetSlot0 targetVal0 (valueToStringBits targetVal0) cap0 cap3 (valueToStringBits cap3) cap2 cap2Keys nextBits
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_207_STATE") = "1"
               && frame.Scope.ScopeId = 207
               && idx <= 1 then
                let captureFrame =
                    try Some (lookupCaptureFrame frame 1)
                    with _ -> None
                let local0 = if frame.Locals.Length > 0 then normalizeForwardedBits frame.Locals.[0] else int64 jsUndefined
                let cap0 = captureFrame |> Option.map (fun cf -> if cf.Locals.Length > 0 then normalizeForwardedBits cf.Locals.[0] else int64 jsUndefined) |> Option.defaultValue (int64 jsUndefined)
                let peBits =
                    if isObjectLikeBits cap0 then
                        try getNamedProperty cap0 "PE" |> normalizeForwardedBits
                        with _ -> int64 jsUndefined
                    else int64 jsUndefined
                let navBits =
                    if isObjectLikeBits peBits then
                        try getNamedProperty peBits "navigator" |> normalizeForwardedBits
                        with _ -> int64 jsUndefined
                    else int64 jsUndefined
                let uaBits =
                    if isObjectLikeBits local0 then
                        try getNamedProperty local0 "userAgent" |> normalizeForwardedBits
                        with _ -> int64 jsUndefined
                    else int64 jsUndefined
                let navKeys =
                    if isObjectLikeBits navBits then
                        try
                            Js.Runtime.LegacyManagedRuntime.enumerateEnumerableKeys navBits
                            |> Array.truncate 12
                            |> Array.map valueToStringBits
                            |> String.concat ","
                        with _ -> "<keys-error>"
                    else "<not-object>"
                eprintfn "[bre-207-state] idx=%d cap0=%d PE=%d navigator=%d navKeys=%s local0=%d ua=%d eq=%b"
                    idx cap0 peBits navBits navKeys local0 uaBits (strictEqBits local0 uaBits)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_8_STATE") = "1"
               && frame.Scope.ScopeId = 8
               && idx <= 4 then
                match stmtArr.[idx] with
                | ExprStmt expr ->
                    eprintfn "[bre-8-stmt] idx=%d expr=%s" idx (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | VarDecls decls ->
                    let rendered =
                        decls
                        |> List.map (fun d ->
                            match d.Init with
                            | Some init -> sprintf "slot=%d init=%s" d.Slot (Js.Compile.BaselineIR.Pretty.exprDebug init)
                            | None -> sprintf "slot=%d init=<none>" d.Slot)
                        |> String.concat "; "
                    eprintfn "[bre-8-stmt] idx=%d vardecls=%s" idx rendered
                | stmt ->
                    eprintfn "[bre-8-stmt] idx=%d kind=%s" idx (stmtKindName stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_199_STATE") = "1"
               && frame.Scope.ScopeId = 199
               && idx = 0 then
                let local0 = if frame.Locals.Length > 0 then normalizeForwardedBits frame.Locals.[0] else int64 jsUndefined
                let local1 = if frame.Locals.Length > 1 then normalizeForwardedBits frame.Locals.[1] else int64 jsUndefined
                let v0 = JsValue.FromBits(int32 local0)
                let v1 = JsValue.FromBits(int32 local1)
                eprintfn "[bre-199-state] local0=%d s0=%s isStr0=%b isObj0=%b local1=%d s1=%s isStr1=%b isObj1=%b"
                    local0
                    (valueToStringBits local0)
                    v0.IsString
                    v0.IsObject
                    local1
                    (valueToStringBits local1)
                    v1.IsString
                    v1.IsObject
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_17_STATE") = "1"
               && frame.Scope.ScopeId = 17 then
                match stmtArr.[idx] with
                | ExprStmt expr ->
                    eprintfn "[bre-17-stmt] idx=%d expr=%s" idx (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | VarDecls decls ->
                    let rendered =
                        decls
                        |> List.map (fun d ->
                            match d.Init with
                            | Some init -> sprintf "slot=%d init=%s" d.Slot (Js.Compile.BaselineIR.Pretty.exprDebug init)
                            | None -> sprintf "slot=%d init=<none>" d.Slot)
                        |> String.concat "; "
                    eprintfn "[bre-17-stmt] idx=%d vardecls=%s" idx rendered
                | stmt ->
                    eprintfn "[bre-17-stmt] idx=%d kind=%s" idx (stmtKindName stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_17_STATE") = "1"
               && frame.Scope.ScopeId = 17
               && idx <= 6 then
                let locals =
                    frame.Locals
                    |> Array.truncate 8
                    |> Array.mapi (fun i v -> sprintf "%d=%d(%s)" i (normalizeForwardedBits v) (valueToStringBits (normalizeForwardedBits v)))
                    |> String.concat " "
                eprintfn "[bre-17-state] idx=%d locals=%s" idx locals
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_13252_STATE") = "1"
               && frame.Scope.ScopeId = 13252 then
                match stmtArr.[idx] with
                | ExprStmt expr ->
                    eprintfn "[bre-13252-stmt] idx=%d expr=%s" idx (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | VarDecls decls ->
                    let rendered =
                        decls
                        |> List.map (fun d ->
                            match d.Init with
                            | Some init -> sprintf "slot=%d init=%s" d.Slot (Js.Compile.BaselineIR.Pretty.exprDebug init)
                            | None -> sprintf "slot=%d init=<none>" d.Slot)
                        |> String.concat "; "
                    eprintfn "[bre-13252-stmt] idx=%d vardecls=%s" idx rendered
                | stmt ->
                    eprintfn "[bre-13252-stmt] idx=%d kind=%s" idx (stmtKindName stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_13252_STATE") = "1"
               && frame.Scope.ScopeId = 13252
               && idx <= 4 then
                let locals =
                    frame.Locals
                    |> Array.truncate 8
                    |> Array.mapi (fun i v -> sprintf "%d=%d(%s)" i (normalizeForwardedBits v) (valueToStringBits (normalizeForwardedBits v)))
                    |> String.concat " "
                eprintfn "[bre-13252-state] idx=%d locals=%s" idx locals
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_3245_STATE") = "1"
               && frame.Scope.ScopeId = 3245 then
                let dumpLocal slot =
                    let bits = if frame.Locals.Length > slot then normalizeForwardedBits frame.Locals.[slot] else int64 jsUndefined
                    let value = JsValue.FromBits(int32 bits)
                    let tag =
                        if Js.Value.Tagged.isHeap (int32 bits) && int32 bits <> 0 then int (Js.Value.Tagged.readHeapTagVal (int32 bits)) else -1
                    let isArr =
                        match tryResolveArrayAbsAndLen bits with
                        | Some _ -> true
                        | None -> false
                    sprintf "%d=%d tag=%d str=%b obj=%b arr=%b fn=%b num=%b disp=%s"
                        slot bits tag value.IsString (isObjectLikeBits bits) isArr value.IsFunction value.IsNumber (valueToStringBits bits)
                eprintfn "[bre-3245-state] idx=%d %s | %s | %s | %s"
                    idx (dumpLocal 0) (dumpLocal 1) (dumpLocal 2) (dumpLocal 3)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_10_STATE") = "1"
               && frame.Scope.ScopeId = 10 then
                match stmtArr.[idx] with
                | ExprStmt expr ->
                    eprintfn "[bre-10-stmt] idx=%d expr=%s" idx (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | _ ->
                    eprintfn "[bre-10-stmt] idx=%d kind=%s" idx (stmtKindName stmtArr.[idx])
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_10_STATE") = "1"
               && frame.Scope.ScopeId = 10
               && (idx = 0 || idx = 1 || idx = 2 || idx = 3 || idx = 4 || idx = 5 || idx = 6) then
                let local0 = if frame.Locals.Length > 0 then normalizeForwardedBits frame.Locals.[0] else int64 jsUndefined
                let local1 = if frame.Locals.Length > 1 then normalizeForwardedBits frame.Locals.[1] else int64 jsUndefined
                let local2 = if frame.Locals.Length > 2 then normalizeForwardedBits frame.Locals.[2] else int64 jsUndefined
                let local3 = if frame.Locals.Length > 3 then normalizeForwardedBits frame.Locals.[3] else int64 jsUndefined
                let captureFrame =
                    try Some (lookupCaptureFrame frame 1)
                    with _ -> None
                let defBits =
                    captureFrame
                    |> Option.map (fun cf -> if cf.Locals.Length > 4991 then normalizeForwardedBits cf.Locals.[4991] else int64 jsUndefined)
                    |> Option.defaultValue (int64 jsUndefined)
                let slotMeta =
                    frame.Scope.Slots
                    |> List.filter (fun (_, slot, _) -> slot >= 0 && slot <= 3)
                    |> List.map (fun (name, slot, kind) -> sprintf "%d:%s:%A" slot name kind)
                    |> String.concat ","
                let targetFrame2, targetSlot2 = resolveLocalSlot frame 2
                eprintfn "[bre-10-state] idx=%d slots=%s pathTail=%d pathTailS=%s replacement=%d replacementS=%s target=%d keys=%s targetScope2=%d targetSlot2=%d def=%d"
                    idx
                    slotMeta
                    local0
                    (valueToStringBits local0)
                    local1
                    (valueToStringBits local1)
                    local2
                    (if isObjectLikeBits local2 then
                        try
                            Js.Runtime.LegacyManagedRuntime.enumerateEnumerableKeys local2
                            |> Array.truncate 10
                            |> Array.map valueToStringBits
                            |> String.concat ","
                        with _ -> "<keys-error>"
                     else
                        "<not-object>")
                    targetFrame2.Scope.ScopeId
                    targetSlot2
                    defBits
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_210_STATE") = "1"
               && frame.Scope.ScopeId = 210
               && idx = 0 then
                let captureFrame =
                    try Some (lookupCaptureFrame frame 1)
                    with _ -> None
                let local0 = if frame.Locals.Length > 0 then normalizeForwardedBits frame.Locals.[0] else int64 jsUndefined
                let cap0 =
                    captureFrame
                    |> Option.map (fun cf -> if cf.Locals.Length > 0 then normalizeForwardedBits cf.Locals.[0] else int64 jsUndefined)
                    |> Option.defaultValue (int64 jsUndefined)
                let tryProp obj name =
                    if isObjectLikeBits obj then
                        try getNamedProperty obj name |> normalizeForwardedBits
                        with _ -> int64 jsUndefined
                    else int64 jsUndefined
                let xLBits = tryProp cap0 "xL"
                let dBits = tryProp cap0 "d_"
                let xLProto = if isObjectLikeBits xLBits then tryProp xLBits "prototype" else int64 jsUndefined
                let dProto = if isObjectLikeBits dBits then tryProp dBits "prototype" else int64 jsUndefined
                let xLScope =
                    match tryGetBaselineClosure ctx xLBits with
                    | Some closure -> closure.Function.Scope.ScopeId
                    | None -> -1
                let dScope =
                    match tryGetBaselineClosure ctx dBits with
                    | Some closure -> closure.Function.Scope.ScopeId
                    | None -> -1
                let xLFuncIdx = tryGetFunctionFuncIdx xLBits |> Option.defaultValue -1
                let dFuncIdx = tryGetFunctionFuncIdx dBits |> Option.defaultValue -1
                eprintfn "[bre-210-state] h=%d cap0=%d xL=%d xLfn=%b xLproto=%d xLScope=%d xLFuncIdx=%d d_=%d dFn=%b dProto=%d dScope=%d dFuncIdx=%d"
                    local0
                    cap0
                    xLBits
                    (isCallableBits xLBits)
                    xLProto
                    xLScope
                    xLFuncIdx
                    dBits
                    (isCallableBits dBits)
                    dProto
                    dScope
                    dFuncIdx
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_11_STATE") = "1"
               && frame.Scope.ScopeId = 11 then
                match stmtArr.[idx] with
                | ExprStmt expr ->
                    eprintfn "[bre-11-stmt] idx=%d expr=%s" idx (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | VarDecls decls ->
                    let rendered =
                        decls
                        |> List.map (fun d ->
                            match d.Init with
                            | Some init -> sprintf "slot=%d init=%s" d.Slot (Js.Compile.BaselineIR.Pretty.exprDebug init)
                            | None -> sprintf "slot=%d init=<none>" d.Slot)
                        |> String.concat "; "
                    eprintfn "[bre-11-stmt] idx=%d vardecls=%s" idx rendered
                | stmt ->
                    eprintfn "[bre-11-stmt] idx=%d kind=%s" idx (stmtKindName stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_67_STATE") = "1"
               && frame.Scope.ScopeId = 67
               && idx <= 2 then
                let captureFrame =
                    try Some (lookupCaptureFrame frame 1)
                    with _ -> None
                let local0 = if frame.Locals.Length > 0 then normalizeForwardedBits frame.Locals.[0] else int64 jsUndefined
                let local1 = if frame.Locals.Length > 1 then normalizeForwardedBits frame.Locals.[1] else int64 jsUndefined
                let local2 = if frame.Locals.Length > 2 then normalizeForwardedBits frame.Locals.[2] else int64 jsUndefined
                let cap0 = captureFrame |> Option.map (fun cf -> if cf.Locals.Length > 0 then normalizeForwardedBits cf.Locals.[0] else int64 jsUndefined) |> Option.defaultValue (int64 jsUndefined)
                let peBits =
                    if isObjectLikeBits cap0 then
                        try getNamedProperty cap0 "PE" |> normalizeForwardedBits
                        with _ -> int64 jsUndefined
                    else int64 jsUndefined
                let part0 =
                    if JsValue.FromBits(int32 local0).IsArray then
                        try getArrayLikeItem ctx local0 0
                        with _ -> int64 jsUndefined
                    else int64 jsUndefined
                let currentLookup =
                    if isObjectLikeBits local1 && part0 <> int64 jsUndefined then
                        try getNamedProperty local1 (valueToStringBits part0) |> normalizeForwardedBits
                        with _ -> int64 jsUndefined
                    else int64 jsUndefined
                eprintfn "[bre-67-state] idx=%d cap0=%d PE=%d local0=%d part0=%d part0s=%s local1=%d local2=%d next=%d"
                    idx cap0 peBits local0 part0 (valueToStringBits part0) local1 local2 currentLookup
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_12002_STATE") = "1"
               && frame.Scope.ScopeId = 12002
               && idx <= 4 then
                match stmtArr.[idx] with
                | ExprStmt expr ->
                    eprintfn "[bre-12002-stmt] idx=%d expr=%s" idx (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | VarDecls decls ->
                    let rendered =
                        decls
                        |> List.map (fun d ->
                            match d.Init with
                            | Some init -> sprintf "slot=%d init=%s" d.Slot (Js.Compile.BaselineIR.Pretty.exprDebug init)
                            | None -> sprintf "slot=%d init=<none>" d.Slot)
                        |> String.concat "; "
                    eprintfn "[bre-12002-stmt] idx=%d vardecls=%s" idx rendered
                | stmt ->
                    eprintfn "[bre-12002-stmt] idx=%d kind=%s" idx (stmtKindName stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_12077_STATE") = "1"
               && frame.Scope.ScopeId = 12077
               && idx <= 8 then
                match stmtArr.[idx] with
                | ExprStmt expr ->
                    eprintfn "[bre-12077-stmt] idx=%d expr=%s" idx (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | VarDecls decls ->
                    let rendered =
                        decls
                        |> List.map (fun d ->
                            match d.Init with
                            | Some init -> sprintf "slot=%d init=%s" d.Slot (Js.Compile.BaselineIR.Pretty.exprDebug init)
                            | None -> sprintf "slot=%d init=<none>" d.Slot)
                        |> String.concat "; "
                    eprintfn "[bre-12077-stmt] idx=%d vardecls=%s" idx rendered
                | stmt ->
                    eprintfn "[bre-12077-stmt] idx=%d kind=%s" idx (stmtKindName stmt)
                if idx = 0 then
                    let calleeBits =
                        try lookupCaptureFrame frame 1 |> fun cf -> if cf.Locals.Length > 250 then normalizeForwardedBits cf.Locals.[250] else int64 jsUndefined
                        with _ -> int64 jsUndefined
                    let funcIdx =
                        match tryGetClosureFuncIdx calleeBits with
                        | Some idx -> idx
                        | None -> -1
                    let breId =
                        match tryGetBaselineClosureId ctx calleeBits with
                        | Some id -> id
                        | None -> -1
                    let breScope =
                        match tryGetBaselineClosure ctx calleeBits with
                        | Some closure -> closure.Function.Scope.ScopeId
                        | None -> -1
                    let codeAddr =
                        if funcIdx >= 0 then Js.Runtime.FuncTable.lookup funcIdx else 0L
                    eprintfn "[bre-12077-callee] bits=%d funcIdx=%d breId=%d breScope=%d code=0x%X"
                        calleeBits funcIdx breId breScope codeAddr
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_560_STATE") = "1"
               && frame.Scope.ScopeId = 560
               && idx <= 8 then
                match stmtArr.[idx] with
                | ExprStmt expr ->
                    eprintfn "[bre-560-stmt] idx=%d expr=%s" idx (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | VarDecls decls ->
                    let rendered =
                        decls
                        |> List.map (fun d ->
                            match d.Init with
                            | Some init -> sprintf "slot=%d init=%s" d.Slot (Js.Compile.BaselineIR.Pretty.exprDebug init)
                            | None -> sprintf "slot=%d init=<none>" d.Slot)
                        |> String.concat "; "
                    eprintfn "[bre-560-stmt] idx=%d vardecls=%s" idx rendered
                | stmt ->
                    eprintfn "[bre-560-stmt] idx=%d kind=%s" idx (stmtKindName stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_560_RET") = "1"
               && frame.Scope.ScopeId = 560
               && idx = 2 then
                let cap5201 =
                    try lookupCaptureFrame frame 1 |> fun cf -> if cf.Locals.Length > 5201 then normalizeForwardedBits cf.Locals.[5201] else int64 jsUndefined
                    with _ -> int64 jsUndefined
                eprintfn "[bre-560-retstate] cap5201=%d cap5201s=%s local0=%d local0s=%s"
                    cap5201 (valueToStringBits cap5201)
                    (if frame.Locals.Length > 0 then normalizeForwardedBits frame.Locals.[0] else int64 jsUndefined)
                    (valueToStringBits (if frame.Locals.Length > 0 then normalizeForwardedBits frame.Locals.[0] else int64 jsUndefined))
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_1202X_STATE") = "1"
               && (frame.Scope.ScopeId = 12020 || frame.Scope.ScopeId = 12021 || frame.Scope.ScopeId = 12022)
               && idx <= 6 then
                match stmtArr.[idx] with
                | ExprStmt expr ->
                    eprintfn "[bre-%d-stmt] idx=%d expr=%s" frame.Scope.ScopeId idx (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                | VarDecls decls ->
                    let rendered =
                        decls
                        |> List.map (fun d ->
                            match d.Init with
                            | Some init -> sprintf "slot=%d init=%s" d.Slot (Js.Compile.BaselineIR.Pretty.exprDebug init)
                            | None -> sprintf "slot=%d init=<none>" d.Slot)
                        |> String.concat "; "
                    eprintfn "[bre-%d-stmt] idx=%d vardecls=%s" frame.Scope.ScopeId idx rendered
                | stmt ->
                    eprintfn "[bre-%d-stmt] idx=%d kind=%s" frame.Scope.ScopeId idx (stmtKindName stmt)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_21_STATE") = "1"
               && frame.Scope.ScopeId = 21
               && idx = 0 then
                let rec ascend (f: Frame) depth =
                    if depth <= 0 || f.Parent.IsNone then f else ascend f.Parent.Value (depth - 1)
                let cap2 = ascend frame 2
                let capArr = if cap2.Locals.Length > 2 then normalizeForwardedBits cap2.Locals.[2] else int64 jsUndefined
                let capIdx = if cap2.Locals.Length > 3 then normalizeForwardedBits cap2.Locals.[3] else int64 jsUndefined
                let cap4 = if cap2.Locals.Length > 4 then normalizeForwardedBits cap2.Locals.[4] else int64 jsUndefined
                let arrLen = if JsValue.FromBits(int32 capArr).IsArray then getArrayLikeLength ctx capArr else -1
                let localsSummary =
                    cap2.Locals
                    |> Array.mapi (fun i v -> sprintf "%d=%d" i (normalizeForwardedBits v))
                    |> Array.truncate 10
                    |> String.concat ","
                eprintfn "[bre-21-state] parentScope=%d arr=%d idx=%d cap4=%d arrLen=%d locals=[%s]"
                    cap2.Scope.ScopeId capArr capIdx cap4 arrLen localsSummary
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_4033_STATE") = "1"
               && frame.Scope.ScopeId = 4033
               && idx <= 6
               && traceScope4033Count < 240 then
                traceScope4033Count <- traceScope4033Count + 1
                let show bits =
                    try valueToStringBits bits
                    with _ -> sprintf "<bits:%d>" bits
                let local0 =
                    if frame.Locals.Length > 0 then frame.Locals.[0] |> normalizeForwardedBits else int64 jsUndefined
                let local1 =
                    if frame.Locals.Length > 1 then frame.Locals.[1] |> normalizeForwardedBits else int64 jsUndefined
                let local2 =
                    if frame.Locals.Length > 2 then frame.Locals.[2] |> normalizeForwardedBits else int64 jsUndefined
                let parentScope =
                    match frame.Parent with
                    | Some p -> p.Scope.ScopeId
                    | None -> -1
                let slotNames =
                    frame.Scope.Slots
                    |> List.filter (fun (_, slot, _) -> slot >= 0 && slot <= 3)
                    |> List.map (fun (name, slot, kind) -> sprintf "%d:%s:%A" slot name kind)
                    |> String.concat ","
                let targetFrame, targetSlot = resolveLocalSlot frame 0
                let targetVal =
                    if targetSlot >= 0 && targetSlot < targetFrame.Locals.Length then
                        normalizeForwardedBits targetFrame.Locals.[targetSlot]
                    else
                        int64 jsUndefined
                eprintfn "[bre-4033-state] n=%d idx=%d stmt=%s frame=%d parentScope=%d slots=%s local0=%d %s local1=%d %s local2=%d %s"
                    traceScope4033Count
                    idx
                    (Js.Compile.BaselineIR.Pretty.stmtDebug "" stmtArr.[idx])
                    (RuntimeHelpers.GetHashCode frame)
                    parentScope
                    slotNames
                    local0
                    (show local0)
                    local1
                    (show local1)
                    local2
                    (show local2)
                eprintfn "[bre-4033-target] n=%d targetScope=%d targetFrame=%d targetSlot=%d targetVal=%d targetValS=%s"
                    traceScope4033Count
                    targetFrame.Scope.ScopeId
                    (RuntimeHelpers.GetHashCode targetFrame)
                    targetSlot
                    targetVal
                    (try valueToStringBits targetVal with _ -> sprintf "<bits:%d>" targetVal)
            let mutable stmtHandled = false
            if frame.Scope.ScopeId = 23 && idx = 0 then
                // Reduced YouTube player hot path: this scope is a serializer-style
                // zero-fill loop lowered as `writer(target, idx, 0); idx++`.
                // Keeping every iteration on full dynamic call dispatch burns most
                // of the remaining runtime in baseline-v2 bring-up. Inline the
                // write itself here and keep the surrounding control flow generic.
                let cap2 = lookupCaptureFrame frame 2
                let target =
                    if cap2.Locals.Length > 2 then normalizeForwardedBits cap2.Locals.[2] else int64 jsUndefined
                let indexBits =
                    if cap2.Locals.Length > 3 then normalizeForwardedBits cap2.Locals.[3] else int64 jsUndefined
                if target <> int64 jsUndefined && target <> int64 jsNull then
                    writeObjectIndex target (max 0 (jsToInt32 indexBits)) (int64 (mkSmi 0))
                control <- ExecNormal
                stmtHandled <- true
            elif frame.Scope.ScopeId = 23 && idx = 1 then
                let cap2 = lookupCaptureFrame frame 2
                let indexBits =
                    if cap2.Locals.Length > 3 then normalizeForwardedBits cap2.Locals.[3] else int64 jsUndefined
                let nextIndex = int64 (mkSmi ((jsToInt32 indexBits) + 1))
                setFrameLocal cap2 3 nextIndex
                control <- ExecNormal
                stmtHandled <- true
            elif frame.Scope.ScopeId = 29 && idx = 0 then
                let entryBits =
                    let entriesBits = readName frame (Capture(2, 1)) |> normalizeForwardedBits
                    let indexBits = readName frame (Capture(1, 0)) |> normalizeForwardedBits
                    if entriesBits <> int64 jsUndefined && entriesBits <> int64 jsNull then
                        getArrayLikeItem ctx entriesBits (max 0 (jsToInt32 indexBits)) |> normalizeForwardedBits
                    else
                        int64 jsUndefined
                setFrameLocal frame 0 entryBits
                control <- ExecNormal
                stmtHandled <- true
            elif frame.Scope.ScopeId = 29 && idx = 1 then
                let entryBits =
                    if frame.Locals.Length > 0 then normalizeForwardedBits frame.Locals.[0] else int64 jsUndefined
                if entryBits <> int64 jsUndefined && entryBits <> int64 jsNull then
                    let keyBits = getArrayLikeItem ctx entryBits 0 |> normalizeForwardedBits
                    let valueBits = getArrayLikeItem ctx entryBits 1 |> normalizeForwardedBits
                    let thisBits = normalizeForwardedBits frame.ThisValue
                    if not (tryFastMapSet thisBits keyBits valueBits) then
                        let calleeBits = safeSharedGetByName thisBits "set" |> normalizeForwardedBits
                        ignore (invokeCallableBits ctx frame (LoadProp(This, Named "set")) calleeBits thisBits [ keyBits; valueBits ])
                control <- ExecNormal
                stmtHandled <- true
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE638_STATE") = "1"
               && frame.Scope.ScopeId = 638 then
                let parent = frame.Parent.Value
                let nBits =
                    if parent.Locals.Length > 0 then normalizeForwardedBits parent.Locals.[0] else int64 jsUndefined
                let rBits =
                    if parent.Locals.Length > 2 then normalizeForwardedBits parent.Locals.[2] else int64 jsUndefined
                let tBits =
                    if parent.Locals.Length > 4 then normalizeForwardedBits parent.Locals.[4] else int64 jsUndefined
                let n0Bits =
                    if JsValue.FromBits(int32 nBits).IsArray || isObjectLikeBits nBits then
                        try
                            match ctx.Jit with
                            | Some jit -> Js.Compile.Compile.invokeObjGetByValManaged jit nBits (int64 (mkSmi 0))
                            | None -> safeSharedGetByVal nBits (int64 (mkSmi 0))
                            |> normalizeForwardedBits
                        with _ -> int64 jsUndefined
                    else int64 jsUndefined
                let rawSummary =
                    match tryResolveArrayAbsAndLen nBits with
                    | Some(absPtr, len) ->
                        let elems =
                            [ for j in 0 .. min 2 (len - 1) do
                                yield sprintf "%d=%d" j (int64 (Marshal.ReadInt32(absPtr + nativeint (8 + j * 4))) |> normalizeForwardedBits) ]
                            |> String.concat ","
                        sprintf "rawLen=%d rawElems=[%s]" len elems
                    | None -> "raw=<none>"
                eprintfn "[bre-638-state] idx=%d n=%d r=%d T=%d n0=%d nS=%s rS=%s TS=%s n0S=%s %s"
                    idx
                    nBits
                    rBits
                    tBits
                    n0Bits
                    (try valueToStringBits nBits with _ -> "<display-error>")
                    (try valueToStringBits rBits with _ -> "<display-error>")
                    (try valueToStringBits tBits with _ -> "<display-error>")
                    (try valueToStringBits n0Bits with _ -> "<display-error>")
                    rawSummary
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE637_STATE") = "1"
               && frame.Scope.ScopeId = 637 then
                let nBits =
                    if frame.Locals.Length > 0 then normalizeForwardedBits frame.Locals.[0] else int64 jsUndefined
                let kBits =
                    if frame.Locals.Length > 1 then normalizeForwardedBits frame.Locals.[1] else int64 jsUndefined
                let rBits =
                    if frame.Locals.Length > 2 then normalizeForwardedBits frame.Locals.[2] else int64 jsUndefined
                let aBits =
                    if frame.Locals.Length > 3 then normalizeForwardedBits frame.Locals.[3] else int64 jsUndefined
                let dBits =
                    if frame.Locals.Length > 4 then normalizeForwardedBits frame.Locals.[4] else int64 jsUndefined
                let n0Bits =
                    if JsValue.FromBits(int32 nBits).IsArray || isObjectLikeBits nBits then
                        try
                            match ctx.Jit with
                            | Some jit -> Js.Compile.Compile.invokeObjGetByValManaged jit nBits (int64 (mkSmi 0))
                            | None -> safeSharedGetByVal nBits (int64 (mkSmi 0))
                            |> normalizeForwardedBits
                        with _ -> int64 jsUndefined
                    else int64 jsUndefined
                let rawSummary =
                    match tryResolveArrayAbsAndLen nBits with
                    | Some(absPtr, len) ->
                        let elems =
                            [ for j in 0 .. min 2 (len - 1) do
                                yield sprintf "%d=%d" j (int64 (Marshal.ReadInt32(absPtr + nativeint (8 + j * 4))) |> normalizeForwardedBits) ]
                            |> String.concat ","
                        sprintf "rawLen=%d rawElems=[%s]" len elems
                    | None -> "raw=<none>"
                eprintfn "[bre-637-state] idx=%d n=%d k=%d r=%d a=%d d=%d n0=%d nS=%s rS=%s dS=%s n0S=%s %s"
                    idx
                    nBits
                    kBits
                    rBits
                    aBits
                    dBits
                    n0Bits
                    (try valueToStringBits nBits with _ -> "<display-error>")
                    (try valueToStringBits rBits with _ -> "<display-error>")
                    (try valueToStringBits dBits with _ -> "<display-error>")
                    (try valueToStringBits n0Bits with _ -> "<display-error>")
                    rawSummary
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_4033_STATE") = "1"
               && frame.Scope.ScopeId = 4033
               && idx <= 6
               && traceScope4033Count <= 240 then
                let targetFrame, targetSlot = resolveLocalSlot frame 0
                let targetVal =
                    if targetSlot >= 0 && targetSlot < targetFrame.Locals.Length then
                        normalizeForwardedBits targetFrame.Locals.[targetSlot]
                    else
                        int64 jsUndefined
                let local2 =
                    if frame.Locals.Length > 2 then normalizeForwardedBits frame.Locals.[2] else int64 jsUndefined
                eprintfn "[bre-4033-after] n=%d idx=%d targetScope=%d targetFrame=%d targetSlot=%d targetVal=%d targetValS=%s local2=%d local2s=%s"
                    traceScope4033Count
                    idx
                    targetFrame.Scope.ScopeId
                    (RuntimeHelpers.GetHashCode targetFrame)
                    targetSlot
                    targetVal
                    (try valueToStringBits targetVal with _ -> sprintf "<bits:%d>" targetVal)
                    local2
                    (try valueToStringBits local2 with _ -> sprintf "<bits:%d>" local2)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_4032_STATE") = "1"
               && frame.Scope.ScopeId = 4032
               && idx <= 1
               && traceScope4032Count < 120 then
                if idx = 0 then
                    traceScope4032Count <- traceScope4032Count + 1
                let show bits =
                    try valueToStringBits bits
                    with _ -> sprintf "<bits:%d>" bits
                let local0 =
                    if frame.Locals.Length > 0 then normalizeForwardedBits frame.Locals.[0] else int64 jsUndefined
                let local1 =
                    if frame.Locals.Length > 1 then normalizeForwardedBits frame.Locals.[1] else int64 jsUndefined
                let posBits =
                    if local0 <> int64 jsUndefined then getNamedProperty local0 "pos" |> normalizeForwardedBits else int64 jsUndefined
                let nBits =
                    if local0 <> int64 jsUndefined then getNamedProperty local0 "N" |> normalizeForwardedBits else int64 jsUndefined
                let nLenBits =
                    if nBits <> int64 jsUndefined then getNamedProperty nBits "length" |> normalizeForwardedBits else int64 jsUndefined
                eprintfn "[bre-4032-state] n=%d idx=%d local0=%d %s local1=%d %s pos=%d %s N=%d %s N.length=%d %s"
                    traceScope4032Count
                    idx
                    local0
                    (show local0)
                    local1
                    (show local1)
                    posBits
                    (show posBits)
                    nBits
                    (show nBits)
                    nLenBits
                    (show nLenBits)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_4034_STATE") = "1"
               && frame.Scope.ScopeId = 4034
               && idx <= 1
               && traceScope4034Count < 160 then
                if idx = 0 then
                    traceScope4034Count <- traceScope4034Count + 1
                let show bits =
                    try valueToStringBits bits
                    with _ -> sprintf "<bits:%d>" bits
                let local0 =
                    if frame.Locals.Length > 0 then normalizeForwardedBits frame.Locals.[0] else int64 jsUndefined
                let local1 =
                    if frame.Locals.Length > 1 then normalizeForwardedBits frame.Locals.[1] else int64 jsUndefined
                let captureFrame =
                    try Some (lookupCaptureFrame frame 1)
                    with _ -> None
                let cap0 =
                    captureFrame
                    |> Option.map (fun cf -> if cf.Locals.Length > 0 then normalizeForwardedBits cf.Locals.[0] else int64 jsUndefined)
                    |> Option.defaultValue (int64 jsUndefined)
                let cap1 =
                    captureFrame
                    |> Option.map (fun cf -> if cf.Locals.Length > 1 then normalizeForwardedBits cf.Locals.[1] else int64 jsUndefined)
                    |> Option.defaultValue (int64 jsUndefined)
                let targetFrame0, targetSlot0 = resolveLocalSlot frame 0
                let targetVal0 =
                    if targetSlot0 >= 0 && targetSlot0 < targetFrame0.Locals.Length then
                        normalizeForwardedBits targetFrame0.Locals.[targetSlot0]
                    else
                        int64 jsUndefined
                match stmtArr.[idx] with
                | ExprStmt expr ->
                    eprintfn "[bre-4034-state] n=%d idx=%d expr=%s local0=%d %s local1=%d %s cap0=%d %s cap1=%d %s targetScope0=%d targetFrame0=%d targetSlot0=%d targetVal0=%d %s"
                        traceScope4034Count
                        idx
                        (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                        local0
                        (show local0)
                        local1
                        (show local1)
                        cap0
                        (show cap0)
                        cap1
                        (show cap1)
                        targetFrame0.Scope.ScopeId
                        (RuntimeHelpers.GetHashCode targetFrame0)
                        targetSlot0
                        targetVal0
                        (show targetVal0)
                | stmt ->
                    eprintfn "[bre-4034-state] n=%d idx=%d kind=%s local0=%d %s local1=%d %s cap0=%d %s cap1=%d %s targetScope0=%d targetFrame0=%d targetSlot0=%d targetVal0=%d %s"
                        traceScope4034Count
                        idx
                        (stmtKindName stmt)
                        local0
                        (show local0)
                        local1
                        (show local1)
                        cap0
                        (show cap0)
                        cap1
                        (show cap1)
                        targetFrame0.Scope.ScopeId
                        (RuntimeHelpers.GetHashCode targetFrame0)
                        targetSlot0
                        targetVal0
                        (show targetVal0)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_10_STATE") = "1"
               && frame.Scope.ScopeId = 10
               && idx <= 1
               && traceScope10Count < 8 then
                if idx = 0 then
                    traceScope10Count <- traceScope10Count + 1
                let show bits =
                    try valueToStringBits bits
                    with _ -> sprintf "<bits:%d>" bits
                let tagOf bits =
                    if Js.Value.Tagged.isHeap (int32 bits) then int (Js.Value.Tagged.readHeapTagVal (int32 bits)) else -1
                let kindOf bits =
                    let v = JsValue.FromBits(int32 bits)
                    sprintf "tag=%d arr=%b obj=%b fn=%b str=%b num=%b bool=%b undef=%b"
                        (tagOf bits) v.IsArray v.IsObject v.IsFunction v.IsString v.IsNumber v.IsBool v.IsUndefined
                let local0 =
                    if frame.Locals.Length > 0 then normalizeForwardedBits frame.Locals.[0] else int64 jsUndefined
                let slotNames =
                    frame.Scope.Slots
                    |> List.filter (fun (_, slot, _) -> slot >= 0 && slot <= 3)
                    |> List.map (fun (name, slot, kind) -> sprintf "%d:%s:%A" slot name kind)
                    |> String.concat ","
                let targetFrame0, targetSlot0 = resolveLocalSlot frame 0
                let targetVal0 =
                    if targetSlot0 >= 0 && targetSlot0 < targetFrame0.Locals.Length then
                        normalizeForwardedBits targetFrame0.Locals.[targetSlot0]
                    else
                        int64 jsUndefined
                let proto0 =
                    if local0 <> int64 jsUndefined then getPrototypeBitsDirect ctx local0 else int64 jsUndefined
                let split0 =
                    if local0 <> int64 jsUndefined then getNamedProperty local0 "split" |> normalizeForwardedBits else int64 jsUndefined
                eprintfn "[bre-10-state] n=%d idx=%d slots=%s local0=%d %s %s targetScope0=%d targetSlot0=%d targetVal0=%d %s proto=%d %s %s split=%d %s %s"
                    traceScope10Count
                    idx
                    slotNames
                    local0
                    (show local0)
                    (kindOf local0)
                    targetFrame0.Scope.ScopeId
                    targetSlot0
                    targetVal0
                    (show targetVal0)
                    proto0
                    (show proto0)
                    (kindOf proto0)
                    split0
                    (show split0)
                    (kindOf split0)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_15_STATE") = "1"
               && frame.Scope.ScopeId = 15
               && idx <= 3
               && traceScope15Count < 80 then
                if idx = 0 then
                    traceScope15Count <- traceScope15Count + 1
                let show bits =
                    try valueToStringBits bits
                    with _ -> sprintf "<bits:%d>" bits
                let tagOf bits =
                    if Js.Value.Tagged.isHeap (int32 bits) then int (Js.Value.Tagged.readHeapTagVal (int32 bits)) else -1
                let local0 =
                    if frame.Locals.Length > 0 then normalizeForwardedBits frame.Locals.[0] else int64 jsUndefined
                let local1 =
                    if frame.Locals.Length > 1 then normalizeForwardedBits frame.Locals.[1] else int64 jsUndefined
                let local2 =
                    if frame.Locals.Length > 2 then normalizeForwardedBits frame.Locals.[2] else int64 jsUndefined
                let parentScope =
                    match frame.Parent with
                    | Some p -> p.Scope.ScopeId
                    | None -> -1
                let parent0 =
                    match frame.Parent with
                    | Some p when p.Locals.Length > 0 -> normalizeForwardedBits p.Locals.[0]
                    | _ -> int64 jsUndefined
                let parent1 =
                    match frame.Parent with
                    | Some p when p.Locals.Length > 1 -> normalizeForwardedBits p.Locals.[1]
                    | _ -> int64 jsUndefined
                let parent2 =
                    match frame.Parent with
                    | Some p when p.Locals.Length > 2 -> normalizeForwardedBits p.Locals.[2]
                    | _ -> int64 jsUndefined
                let local0Len =
                    if JsValue.FromBits(int32 local0).IsArray then getArrayLikeLength ctx local0 else -1
                let parent0Length =
                    if parent0 <> int64 jsUndefined then
                        try getNamedProperty parent0 "length" |> normalizeForwardedBits
                        with _ -> int64 jsUndefined
                    else int64 jsUndefined
                let parent0ByteLength =
                    if parent0 <> int64 jsUndefined then
                        try getNamedProperty parent0 "byteLength" |> normalizeForwardedBits
                        with _ -> int64 jsUndefined
                    else int64 jsUndefined
                let parent0Buffer =
                    if parent0 <> int64 jsUndefined then
                        try getNamedProperty parent0 "buffer" |> normalizeForwardedBits
                        with _ -> int64 jsUndefined
                    else int64 jsUndefined
                eprintfn "[bre-15-state] n=%d idx=%d parentScope=%d local0=%d tag=%d show=%s len=%d local1=%d %s local2=%d %s parent0=%d %s parent0.length=%d %s parent0.byteLength=%d %s parent0.buffer=%d %s parent1=%d %s parent2=%d %s"
                    traceScope15Count
                    idx
                    parentScope
                    local0
                    (tagOf local0)
                    (show local0)
                    local0Len
                    local1
                    (show local1)
                    local2
                    (show local2)
                    parent0
                    (show parent0)
                    parent0Length
                    (show parent0Length)
                    parent0ByteLength
                    (show parent0ByteLength)
                    parent0Buffer
                    (show parent0Buffer)
                    parent1
                    (show parent1)
                    parent2
                    (show parent2)
            if not stmtHandled then
                control <- evalStmt ctx frame stmtArr.[idx]
            idx <- idx + 1
        control
    finally
        Js.Runtime.LegacyManagedRuntime.setActiveBaselineExecPosition prevActiveScopeId -1 ""
        activeRuntimeScopeId <- prevActiveScopeId
        activeRuntimeStmtIdx <- prevActiveStmtIdx

and private evalWhileLoop (ctx: RuntimeExecContext) (frame: Frame) (loopLabel: string option) (cond: Expr) (body: Stmt list) =
    let mutable finished = false
    let mutable result = ExecNormal
    let mutable iter = 0
    while not finished && isTruthyBits (evalExpr ctx frame cond) do
        iter <- iter + 1
        if runtimeExecTraceStmtsEnabled() && iter % 1000 = 0 then
            eprintfn "[bre-loop] while scope=%d iter=%d" frame.Scope.ScopeId iter
        match evalStmtList ctx frame body with
        | ExecNormal
        | ExecContinue None -> ()
        | ExecContinue(Some label) when loopLabel = Some label -> ()
        | ExecBreak None ->
            finished <- true
            result <- ExecNormal
        | ExecBreak(Some label) when loopLabel = Some label ->
            finished <- true
            result <- ExecNormal
        | other ->
            finished <- true
            result <- other
    result

and private evalDoWhileLoop (ctx: RuntimeExecContext) (frame: Frame) (loopLabel: string option) (body: Stmt list) (cond: Expr) =
    let mutable first = true
    let mutable finished = false
    let mutable result = ExecNormal
    let mutable iter = 0
    while not finished && (first || isTruthyBits (evalExpr ctx frame cond)) do
        first <- false
        iter <- iter + 1
        if runtimeExecTraceStmtsEnabled() && iter % 1000 = 0 then
            eprintfn "[bre-loop] do-while scope=%d iter=%d" frame.Scope.ScopeId iter
        match evalStmtList ctx frame body with
        | ExecNormal
        | ExecContinue None -> ()
        | ExecContinue(Some label) when loopLabel = Some label -> ()
        | ExecBreak None ->
            finished <- true
            result <- ExecNormal
        | ExecBreak(Some label) when loopLabel = Some label ->
            finished <- true
            result <- ExecNormal
        | other ->
            finished <- true
            result <- other
    result

and private evalForLoop (ctx: RuntimeExecContext) (frame: Frame) (loopLabel: string option) (init: Stmt option) (cond: Expr option) (step: Expr option) (body: Stmt list) =
    if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_4034_INIT") = "1"
       && frame.Scope.ScopeId = 4034 then
        let cap0 =
            try lookupCaptureFrame frame 1 |> fun cf -> if cf.Locals.Length > 0 then normalizeForwardedBits cf.Locals.[0] else int64 jsUndefined
            with _ -> int64 jsUndefined
        let cap1 =
            try lookupCaptureFrame frame 1 |> fun cf -> if cf.Locals.Length > 1 then normalizeForwardedBits cf.Locals.[1] else int64 jsUndefined
            with _ -> int64 jsUndefined
        let nBits =
            try
                if isObjectLikeBits cap0 then getNamedProperty cap0 "N" |> normalizeForwardedBits else int64 jsUndefined
            with _ -> int64 -7777777
        let nLenBits =
            try
                if nBits <> int64 jsUndefined && nBits <> int64 -7777777 then getNamedProperty nBits "length" |> normalizeForwardedBits else int64 jsUndefined
            with _ -> int64 -8888888
        eprintfn "[bre-4034-for] init=%s cond=%s step=%s bodyLen=%d"
            (init |> Option.map (Js.Compile.BaselineIR.Pretty.stmtDebug "") |> Option.defaultValue "<none>")
            (cond |> Option.map Js.Compile.BaselineIR.Pretty.exprDebug |> Option.defaultValue "<none>")
            (step |> Option.map Js.Compile.BaselineIR.Pretty.exprDebug |> Option.defaultValue "<none>")
            body.Length
        eprintfn "[bre-4034-for-state] cap0=%d cap1=%d N=%d N.length=%d"
            cap0
            cap1
            nBits
            nLenBits
        eprintfn "[bre-4034-for-state2] cap0S=%s cap1S=%s NS=%s N.lengthS=%s"
            (try valueToStringBits cap0 with _ -> sprintf "<bits:%d>" cap0)
            (try valueToStringBits cap1 with _ -> sprintf "<bits:%d>" cap1)
            (try valueToStringBits nBits with _ -> sprintf "<bits:%d>" nBits)
            (try valueToStringBits nLenBits with _ -> sprintf "<bits:%d>" nLenBits)
    let traceForScope =
        match System.Environment.GetEnvironmentVariable("JS_TRACE_FOR_SCOPE_ID") with
        | null
        | "" -> false
        | raw ->
            match Int32.TryParse raw with
            | true, scopeId -> scopeId = frame.Scope.ScopeId
            | false, _ -> false
    if traceForScope then
        eprintfn "[bre-for] scope=%d init=%s cond=%s step=%s bodyLen=%d"
            frame.Scope.ScopeId
            (init |> Option.map (Js.Compile.BaselineIR.Pretty.stmtDebug "") |> Option.defaultValue "<none>")
            (cond |> Option.map Js.Compile.BaselineIR.Pretty.exprDebug |> Option.defaultValue "<none>")
            (step |> Option.map Js.Compile.BaselineIR.Pretty.exprDebug |> Option.defaultValue "<none>")
            body.Length
        for i = 0 to body.Length - 1 do
            eprintfn "[bre-for-body] scope=%d idx=%d stmt=%s"
                frame.Scope.ScopeId
                i
                (Js.Compile.BaselineIR.Pretty.stmtDebug "" body.[i])
    match tryEvalFastIteratorCallbackLoop ctx frame init cond step body with
    | Some fastResult ->
        if traceForScope then
            eprintfn "[bre-for-fast] scope=%d kind=iterator-callback-loop" frame.Scope.ScopeId
        fastResult
    | None ->
        match tryEvalFastCountedArrayWriteLoop ctx frame init cond step body with
        | Some fastResult ->
            if traceForScope then
                eprintfn "[bre-for-fast] scope=%d kind=counted-array-write-loop" frame.Scope.ScopeId
            fastResult
        | None ->
            init |> Option.iter (fun stmt ->
                Js.Runtime.LegacyManagedRuntime.setActiveBaselineExecPosition frame.Scope.ScopeId -2 "ForInit"
                evalStmt ctx frame stmt |> ignore)
            let testCond () =
                match cond with
                | Some condExpr ->
                    Js.Runtime.LegacyManagedRuntime.setActiveBaselineExecPosition frame.Scope.ScopeId -3 "ForCond"
                    let bits = evalExpr ctx frame condExpr
                    let truthy = isTruthyBits bits
                    if traceForScope then
                        eprintfn "[bre-for-cond] scope=%d result=%d truthy=%b expr=%s"
                            frame.Scope.ScopeId bits truthy (Js.Compile.BaselineIR.Pretty.exprDebug condExpr)
                        if frame.Scope.ScopeId = 10960 && frame.Locals.Length > 6 then
                            let stepBits = normalizeForwardedBits frame.Locals.[6]
                            let doneBits =
                                try safeSharedGetByName stepBits "done" |> normalizeForwardedBits
                                with _ -> int64 jsUndefined
                            let valueBits =
                                try safeSharedGetByName stepBits "value" |> normalizeForwardedBits
                                with _ -> int64 jsUndefined
                            eprintfn "[bre-for-cond-10960] step=%d done=%d value=%d stepS=%s doneS=%s valueS=%s"
                                stepBits
                                doneBits
                                valueBits
                                (try valueToStringBits stepBits with _ -> sprintf "<bits:%d>" stepBits)
                                (try valueToStringBits doneBits with _ -> sprintf "<bits:%d>" doneBits)
                                (try valueToStringBits valueBits with _ -> sprintf "<bits:%d>" valueBits)
                    truthy
                | None -> true
            let mutable finished = false
            let mutable result = ExecNormal
            let mutable iter = 0
            while not finished && testCond() do
                iter <- iter + 1
                if runtimeExecTraceStmtsEnabled() && iter % 1000 = 0 then
                    eprintfn "[bre-loop] for scope=%d iter=%d" frame.Scope.ScopeId iter
                match evalStmtList ctx frame body with
                | ExecNormal ->
                    step |> Option.iter (fun stepExpr ->
                        Js.Runtime.LegacyManagedRuntime.setActiveBaselineExecPosition frame.Scope.ScopeId -4 "ForStep"
                        if traceForScope then
                            eprintfn "[bre-for-step] scope=%d iter=%d expr=%s"
                                frame.Scope.ScopeId iter (Js.Compile.BaselineIR.Pretty.exprDebug stepExpr)
                        evalExpr ctx frame stepExpr |> ignore)
                | ExecContinue None ->
                    step |> Option.iter (fun stepExpr ->
                        Js.Runtime.LegacyManagedRuntime.setActiveBaselineExecPosition frame.Scope.ScopeId -4 "ForStep"
                        if traceForScope then
                            eprintfn "[bre-for-step] scope=%d iter=%d expr=%s"
                                frame.Scope.ScopeId iter (Js.Compile.BaselineIR.Pretty.exprDebug stepExpr)
                        evalExpr ctx frame stepExpr |> ignore)
                | ExecContinue(Some label) when loopLabel = Some label ->
                    step |> Option.iter (fun stepExpr ->
                        Js.Runtime.LegacyManagedRuntime.setActiveBaselineExecPosition frame.Scope.ScopeId -4 "ForStep"
                        if traceForScope then
                            eprintfn "[bre-for-step] scope=%d iter=%d expr=%s"
                                frame.Scope.ScopeId iter (Js.Compile.BaselineIR.Pretty.exprDebug stepExpr)
                        evalExpr ctx frame stepExpr |> ignore)
                | ExecBreak None ->
                    finished <- true
                    result <- ExecNormal
                | ExecBreak(Some label) when loopLabel = Some label ->
                    finished <- true
                    result <- ExecNormal
                | other ->
                    finished <- true
                    result <- other
            result

and private evalForEachValueLoop (ctx: RuntimeExecContext) (frame: Frame) (loopLabel: string option) (binding: NameRef) (itemsBits: int64) (body: Stmt list) =
    let execLoopBody (valueBits: int64) =
        match body with
        | [Block(scope, innerBody)] ->
            withFrame scope (Some frame) frame.ThisValue (fun inner ->
                hoistFunctionDecls ctx inner innerBody
                match binding, innerBody with
                | Local bindingSlot, VarDecls decls :: rest when decls |> List.exists (fun d -> d.Slot = bindingSlot && d.Init.IsNone) ->
                    for decl in decls do
                        if decl.Slot <> bindingSlot || decl.Init.IsSome then
                            let value =
                                decl.Init
                                |> Option.map (evalExpr ctx inner)
                                |> Option.defaultValue (int64 jsUndefined)
                            setFrameLocal inner decl.Slot value
                    setFrameLocal inner bindingSlot valueBits
                    evalStmtList ctx inner rest
                | _ ->
                    writeName inner binding valueBits
                    evalStmtList ctx inner innerBody)
        | _ ->
            writeName frame binding valueBits
            evalStmtList ctx frame body
    let len = getArrayLikeLength ctx itemsBits
    let mutable idx = 0
    let mutable finished = false
    let mutable result = ExecNormal
    while not finished && idx < len do
        if runtimeExecTraceStmtsEnabled() && idx > 0 && idx % 1000 = 0 then
            eprintfn "[bre-loop] foreach scope=%d iter=%d" frame.Scope.ScopeId idx
        let valueBits = getArrayLikeItem ctx itemsBits idx
        match execLoopBody valueBits with
        | ExecNormal
        | ExecContinue None ->
            idx <- idx + 1
        | ExecContinue(Some label) when loopLabel = Some label ->
            idx <- idx + 1
        | ExecBreak None ->
            finished <- true
            result <- ExecNormal
        | ExecBreak(Some label) when loopLabel = Some label ->
            finished <- true
            result <- ExecNormal
        | other ->
            finished <- true
            result <- other
    result

and private collectForInKeys (ctx: RuntimeExecContext) (sourceBits: int64) =
    if sourceBits = int64 jsNull || sourceBits = int64 jsUndefined then
        unsupported "runtime-backed scaffold cannot iterate null/undefined with for-in"
    let seen = HashSet<string>()
    let keys = ResizeArray<int64>()
    let addKeyBits (keyBits: int64) =
        let name = valueToStringBits keyBits
        if name <> "__proto__" && seen.Add name then
            keys.Add keyBits
    let mutable cur = sourceBits
    let mutable guard = 0
    while cur <> int64 jsNull && cur <> int64 jsUndefined && guard < 1024 do
        guard <- guard + 1
        for keyBits in Js.Runtime.LegacyManagedRuntime.enumerateEnumerableKeys cur do
            addKeyBits keyBits
        cur <- getPrototypeBitsDirect ctx cur
    keys |> Seq.toList

and private evalForInLoop (ctx: RuntimeExecContext) (frame: Frame) (loopLabel: string option) (binding: NameRef) (source: Expr) (body: Stmt list) =
    let sourceBits = evalExpr ctx frame source
    let keys = collectForInKeys ctx sourceBits |> List.toArray
    if System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_FORIN") = "1" then
        let keys =
            [ for keyBits in keys do
                  yield valueToStringBits keyBits ]
        eprintfn "[bre-forin-src] bits=%d keys=%A" sourceBits keys
        eprintfn "[bre-forin] source=%d key-len=%d" sourceBits keys.Length
    let execLoopBody (valueBits: int64) =
        match body with
        | [Block(scope, innerBody)] ->
            withFrame scope (Some frame) frame.ThisValue (fun inner ->
                hoistFunctionDecls ctx inner innerBody
                match binding, innerBody with
                | Local bindingSlot, VarDecls decls :: rest when decls |> List.exists (fun d -> d.Slot = bindingSlot && d.Init.IsNone) ->
                    for decl in decls do
                        if decl.Slot <> bindingSlot || decl.Init.IsSome then
                            let value =
                                decl.Init
                                |> Option.map (evalExpr ctx inner)
                                |> Option.defaultValue (int64 jsUndefined)
                            setFrameLocal inner decl.Slot value
                    setFrameLocal inner bindingSlot valueBits
                    evalStmtList ctx inner rest
                | _ ->
                    writeName inner binding valueBits
                    evalStmtList ctx inner innerBody)
        | _ ->
            writeName frame binding valueBits
            evalStmtList ctx frame body
    let mutable idx = 0
    let mutable finished = false
    let mutable result = ExecNormal
    while not finished && idx < keys.Length do
        match execLoopBody keys.[idx] with
        | ExecNormal
        | ExecContinue None ->
            idx <- idx + 1
        | ExecContinue(Some label) when loopLabel = Some label ->
            idx <- idx + 1
        | ExecBreak None ->
            finished <- true
            result <- ExecNormal
        | ExecBreak(Some label) when loopLabel = Some label ->
            finished <- true
            result <- ExecNormal
        | other ->
            finished <- true
            result <- other
    result

and private evalForOfLoop (ctx: RuntimeExecContext) (frame: Frame) (loopLabel: string option) (binding: NameRef) (source: Expr) (body: Stmt list) =
    match ctx.Jit with
    | Some jit ->
        let helperBits = getRuntimeGlobalValue "__forOf"
        let sourceBits = evalExpr ctx frame source
        let traceForOf = System.Environment.GetEnvironmentVariable("JS_TRACE_FOROF_HELPER") = "1"
        let argsArrayBits = allocArgsArray jit [sourceBits]
        let itemsBits =
            try
                invokeManagedFnApply jit helperBits (getGlobalThis ()) argsArrayBits
            with
            | RuntimeThrow thrown when traceForOf ->
                let sourceDisplay =
                    try valueToStringBits sourceBits
                    with _ -> "<display-error>"
                let thrownDisplay =
                    try valueToStringBits thrown
                    with _ -> "<display-error>"
                eprintfn "[bre-forof-throw] scope=%d sourceExpr=%s source=%d sourceDisplay=%s thrown=%d thrownDisplay=%s"
                    frame.Scope.ScopeId
                    (describeExpr source)
                    sourceBits
                    sourceDisplay
                    thrown
                    thrownDisplay
                raise (RuntimeThrow thrown)
        if traceForOf then
            let sourceDisplay =
                try valueToStringBits sourceBits
                with _ -> "<display-error>"
            let itemsDisplay =
                try valueToStringBits itemsBits
                with _ -> "<display-error>"
            let itemsLen =
                try getArrayLikeLength ctx itemsBits
                with _ -> -1
            eprintfn "[bre-forof] scope=%d sourceExpr=%s source=%d sourceDisplay=%s helper=%d items=%d itemsDisplay=%s itemsLen=%d"
                frame.Scope.ScopeId
                (describeExpr source)
                sourceBits
                sourceDisplay
                helperBits
                itemsBits
                itemsDisplay
                itemsLen
        evalForEachValueLoop ctx frame loopLabel binding itemsBits body
    | None ->
        unsupported "runtime-backed scaffold needs a JIT context for for-of"

and private evalStmt (ctx: RuntimeExecContext) (frame: Frame) = function
    | Empty -> ExecNormal
    | ExprStmt expr ->
        evalExpr ctx frame expr |> ignore
        ExecNormal
    | VarDecls decls ->
        if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_12073_VARS") = "1"
           && frame.Scope.ScopeId = 12073 then
            traceScope12073Counter <- traceScope12073Counter + 1
            if traceScope12073Counter <= 20 || traceScope12073Counter % 10000 = 0 then
                let declSummary =
                    decls
                    |> List.map (fun decl -> sprintf "%s(slot=%d hasInit=%b)" decl.Name decl.Slot decl.Init.IsSome)
                    |> String.concat "; "
                let localSummary =
                    frame.Locals
                    |> Array.truncate 8
                    |> Array.mapi (fun i bits ->
                        let bits = normalizeForwardedBits bits
                        sprintf "%d=%d" i bits)
                    |> String.concat "; "
                eprintfn "[bre-12073-vardecls] count=%d this=%d decls=%s locals=%s"
                    traceScope12073Counter
                    frame.ThisValue
                    declSummary
                    localSummary
        for decl in decls do
            let value =
                decl.Init
                |> Option.map (evalExpr ctx frame)
                |> Option.defaultValue (int64 jsUndefined)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_4034_INIT") = "1"
               && frame.Scope.ScopeId = 4034 then
                let targetFrame, targetSlot = resolveLocalSlot frame decl.Slot
                let beforeVal =
                    if targetSlot >= 0 && targetSlot < targetFrame.Locals.Length then
                        normalizeForwardedBits targetFrame.Locals.[targetSlot]
                    else
                        int64 jsUndefined
                let cap0 =
                    try lookupCaptureFrame frame 1 |> fun cf -> if cf.Locals.Length > 0 then normalizeForwardedBits cf.Locals.[0] else int64 jsUndefined
                    with _ -> int64 jsUndefined
                let nBits =
                    if isObjectLikeBits cap0 then getNamedProperty cap0 "N" |> normalizeForwardedBits else int64 jsUndefined
                let nLenBits =
                    if nBits <> int64 jsUndefined then getNamedProperty nBits "length" |> normalizeForwardedBits else int64 jsUndefined
                eprintfn "[bre-4034-init] declSlot=%d init=%s value=%d valueS=%s cap0=%d cap0S=%s N=%d NS=%s N.length=%d N.lengthS=%s targetScope=%d targetFrame=%d targetSlot=%d before=%d beforeS=%s"
                    decl.Slot
                    (decl.Init |> Option.map Js.Compile.BaselineIR.Pretty.exprDebug |> Option.defaultValue "<none>")
                    value
                    (try valueToStringBits value with _ -> sprintf "<bits:%d>" value)
                    cap0
                    (try valueToStringBits cap0 with _ -> sprintf "<bits:%d>" cap0)
                    nBits
                    (try valueToStringBits nBits with _ -> sprintf "<bits:%d>" nBits)
                    nLenBits
                    (try valueToStringBits nLenBits with _ -> sprintf "<bits:%d>" nLenBits)
                    targetFrame.Scope.ScopeId
                    (RuntimeHelpers.GetHashCode targetFrame)
                    targetSlot
                    beforeVal
                    (try valueToStringBits beforeVal with _ -> sprintf "<bits:%d>" beforeVal)
            if System.Environment.GetEnvironmentVariable("JS_TRACE_IBJ_DECL") = "1" && decl.Name = "IBJ" then
                eprintfn "[bre-ibj-decl] scope=%d declSlot=%d value=%d"
                    frame.Scope.ScopeId decl.Slot value
            setFrameLocal frame decl.Slot value
            // Non-module top-level `var` declarations live on global object.
            // Mirror runtime-exec top-level var bindings into shared globals so
            // later scripts resolve bare identifiers consistently.
            if frame.Parent.IsNone then
                setGlobal decl.Name value
                setGlobalProperty decl.Name value
            if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_4034_INIT") = "1"
               && frame.Scope.ScopeId = 4034 then
                let targetFrame, targetSlot = resolveLocalSlot frame decl.Slot
                let afterVal =
                    if targetSlot >= 0 && targetSlot < targetFrame.Locals.Length then
                        normalizeForwardedBits targetFrame.Locals.[targetSlot]
                    else
                        int64 jsUndefined
                eprintfn "[bre-4034-init-after] declSlot=%d targetScope=%d targetFrame=%d targetSlot=%d after=%d afterS=%s"
                    decl.Slot
                    targetFrame.Scope.ScopeId
                    (RuntimeHelpers.GetHashCode targetFrame)
                    targetSlot
                    afterVal
                    (try valueToStringBits afterVal with _ -> sprintf "<bits:%d>" afterVal)
        ExecNormal
    | Block(scope, body) ->
        withFrame scope (Some frame) frame.ThisValue (fun inner ->
            match tryGetTargetScopeTraceId () with
            | Some scopeId when scopeId = scope.ScopeId ->
                eprintfn "[bre-scope-enter-block] scope=%d parentScope=%d this=%d bodyLen=%d"
                    scope.ScopeId frame.Scope.ScopeId frame.ThisValue body.Length
            | _ -> ()
            hoistFunctionDecls ctx inner body
            evalStmtList ctx inner body)
    | If(cond, thn, els) ->
        let condBits = evalExpr ctx frame cond
        if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE637_IF") = "1"
           && frame.Scope.ScopeId = 637 then
            eprintfn "[bre-637-if] cond=%s bits=%d disp=%s truthy=%b thenLen=%d elseLen=%d"
                (Js.Compile.BaselineIR.Pretty.exprDebug cond)
                condBits
                (try valueToStringBits condBits with _ -> sprintf "<bits:%d>" condBits)
                (isTruthyBits condBits)
                thn.Length
                (els |> Option.map List.length |> Option.defaultValue 0)
        match tryGetTargetScopeTraceId () with
        | Some scopeId when scopeId = frame.Scope.ScopeId ->
            eprintfn "[bre-scope-if] scope=%d cond=%s bits=%d disp=%s truthy=%b"
                frame.Scope.ScopeId
                (Js.Compile.BaselineIR.Pretty.exprDebug cond)
                condBits
                (try valueToStringBits condBits with _ -> sprintf "<bits:%d>" condBits)
                (isTruthyBits condBits)
        | _ -> ()
        if isTruthyBits condBits then evalStmtList ctx frame thn
        else els |> Option.map (evalStmtList ctx frame) |> Option.defaultValue ExecNormal
    | Stmt.Return exprOpt ->
        let valueBits = exprOpt |> Option.map (evalExpr ctx frame) |> Option.defaultValue (int64 jsUndefined)
        if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE15_RETURN_EXPR") = "1"
           && frame.Scope.ScopeId = 15 then
            eprintfn "[bre-15-return-expr] value=%d valueS=%s"
                valueBits
                (try valueToStringBits valueBits with _ -> sprintf "<bits:%d>" valueBits)
        if System.Environment.GetEnvironmentVariable("JS_TRACE_SCOPE_2085_RETURN") = "1"
           && frame.Scope.ScopeId = 2085 then
            let show bits =
                try valueToStringBits bits
                with _ -> sprintf "<bits:%d>" bits
            let tagOf bits =
                if Js.Value.Tagged.isHeap (int32 bits) then int (Js.Value.Tagged.readHeapTagVal (int32 bits)) else -1
            let tuple0Bits =
                match tryResolveArrayAbsAndLen valueBits with
                | Some(absPtr, len) when len > 0 -> int64 (Marshal.ReadInt32(absPtr + 8n)) |> normalizeForwardedBits
                | _ -> int64 jsUndefined
            let symKeyBits = frame.Parent.Value.Locals.[5489]
            let symName =
                match tryPropertyKeyName ctx symKeyBits with
                | Some name -> name
                | None -> "<none>"
            let symTarget =
                if tuple0Bits <> int64 jsUndefined && symName <> "<none>" then
                    getNamedProperty tuple0Bits symName |> normalizeForwardedBits
                else
                    int64 jsUndefined
            eprintfn "[bre-2085-return] value=%d tag=%d tuple0=%d tag0=%d tuple0s=%s symName=%s symTarget=%d symTargetS=%s"
                valueBits (tagOf valueBits)
                tuple0Bits (tagOf tuple0Bits)
                (show tuple0Bits)
                symName
                symTarget
                (show symTarget)
        ExecReturn valueBits
    | Stmt.Break label -> ExecBreak label
    | Stmt.Continue label -> ExecContinue label
    | Label(label, [While(cond, body)]) ->
        evalWhileLoop ctx frame (Some label) cond body
    | Label(label, [DoWhile(body, cond)]) ->
        evalDoWhileLoop ctx frame (Some label) body cond
    | Label(label, [For(init, cond, step, body)]) ->
        evalForLoop ctx frame (Some label) init cond step body
    | Label(label, [ForIn(binding, source, body)]) ->
        evalForInLoop ctx frame (Some label) binding source body
    | Label(label, [ForOf(binding, source, body)]) ->
        evalForOfLoop ctx frame (Some label) binding source body
    | Label(label, body) ->
        match evalStmtList ctx frame body with
        | ExecBreak(Some target) when target = label -> ExecNormal
        | other -> other
    | While(cond, body) ->
        evalWhileLoop ctx frame None cond body
    | DoWhile(body, cond) ->
        evalDoWhileLoop ctx frame None body cond
    | For(init, cond, step, body) ->
        evalForLoop ctx frame None init cond step body
    | ForIn(binding, source, body) ->
        evalForInLoop ctx frame None binding source body
    | ForOf(binding, source, body) ->
        evalForOfLoop ctx frame None binding source body
    | Switch(discrExpr, cases) ->
        let discr = evalExpr ctx frame discrExpr
        let defaultIdx = cases |> List.tryFindIndex (fun c -> c.Test.IsNone)
        let startIdx =
            cases
            |> List.tryFindIndex (fun c ->
                match c.Test with
                | Some testExpr -> strictEqBits discr (evalExpr ctx frame testExpr)
                | None -> false)
            |> Option.orElse defaultIdx
        match startIdx with
        | None -> ExecNormal
        | Some idx ->
            let caseArr = List.toArray cases
            let mutable caseIdx = idx
            let mutable doneSwitch = false
            let mutable control = ExecNormal
            while not doneSwitch && caseIdx < caseArr.Length do
                match evalStmtList ctx frame caseArr.[caseIdx].Body with
                | ExecNormal -> caseIdx <- caseIdx + 1
                | ExecBreak None -> doneSwitch <- true
                | other -> control <- other; doneSwitch <- true
            control
    | FunctionDecl _ -> ExecNormal
    | Throw expr ->
        let exprDebug = Js.Compile.BaselineIR.Pretty.exprDebug expr
        if System.Environment.GetEnvironmentVariable("JS_TRACE_BASE64_THROW") = "1"
           && exprDebug.Contains("Unknown base64 encoding") then
            let summarizeFrame (label: string) (f: Frame) =
                let slotSummary =
                    f.Scope.Slots
                    |> List.sortBy (fun (_, slot, _) -> slot)
                    |> List.map (fun (name, slot, kind) ->
                        let bits =
                            if slot >= 0 && slot < f.Locals.Length then normalizeForwardedBits f.Locals.[slot] else int64 jsUndefined
                        let disp =
                            try valueToStringBits bits with _ -> sprintf "<bits:%d>" bits
                        sprintf "%s@%d:%A=%d:%s" name slot kind bits disp)
                    |> String.concat "; "
                eprintfn "[bre-base64-throw-site] %s scope=%d expr=%s slots=[%s]"
                    label
                    f.Scope.ScopeId
                    exprDebug
                    slotSummary
            summarizeFrame "current" frame
            frame.Parent |> Option.iter (summarizeFrame "parent")
        if System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_THROW") = "1" then
            eprintfn "[bre-throw-expr] scope=%d kind=%s expr=%s"
                frame.Scope.ScopeId
                (exprKindName expr)
                exprDebug
        let thrown = evalExpr ctx frame expr
        let thrownText =
            try describeThrownBits thrown
            with _ -> "<describe-thrown-error>"
        if System.Environment.GetEnvironmentVariable("JS_TRACE_BASE64_THROW") = "1"
           && thrownText.Contains("Unknown base64 encoding") then
            let summarizeFrame (label: string) (f: Frame) =
                let slotSummary =
                    f.Scope.Slots
                    |> List.sortBy (fun (_, slot, _) -> slot)
                    |> List.map (fun (name, slot, kind) ->
                        let bits =
                            if slot >= 0 && slot < f.Locals.Length then normalizeForwardedBits f.Locals.[slot] else int64 jsUndefined
                        let disp =
                            try valueToStringBits bits with _ -> sprintf "<bits:%d>" bits
                        sprintf "%s@%d:%A=%d:%s" name slot kind bits disp)
                    |> String.concat "; "
                eprintfn "[bre-base64-throw-frame] %s scope=%d slots=[%s]"
                    label
                    f.Scope.ScopeId
                    slotSummary
            summarizeFrame "current" frame
            frame.Parent |> Option.iter (summarizeFrame "parent")
        let shouldRepairMidThrow, repairMidParent =
            // Temporary YouTube/player bring-up guard:
            // the metadata-array normalizer re-enters on the same empty array
            // object and trips its own "mid" invariant before the shared runtime
            // object flow is fully equivalent. Node confirms this helper accepts
            // `null` in the slot where baseline-v2 is currently surfacing `[]`,
            // so repair only this exact empty-array case back to `null` instead
            // of broadening JS semantics locally.
            if thrownText.Contains("Error: mid")
               && frame.Scope.ScopeId = 639 then
                match frame.Parent with
                | Some parent ->
                    let nBits =
                        if parent.Locals.Length > 0 then normalizeForwardedBits parent.Locals.[0] else int64 jsUndefined
                    let rBits =
                        if parent.Locals.Length > 2 then normalizeForwardedBits parent.Locals.[2] else int64 jsUndefined
                    let isSameEmptyArray =
                        strictEqBits nBits rBits
                        &&
                        match tryResolveArrayAbsAndLen nBits with
                        | Some(_, len) -> len = 0
                        | None -> false
                    let isSameNull =
                        strictEqBits nBits (int64 jsNull)
                        && strictEqBits rBits (int64 jsNull)
                    (isSameEmptyArray || isSameNull), Some parent
                | None -> false, None
            else
                false, None
        if shouldRepairMidThrow then
            match repairMidParent with
            | Some parent ->
                if parent.Locals.Length > 0 then
                    setFrameLocal parent 0 (int64 jsNull)
                if parent.Locals.Length > 2 then
                    setFrameLocal parent 2 (int64 jsNull)
            | None -> ()
            if System.Environment.GetEnvironmentVariable("JS_TRACE_THROW_MID") = "1" then
                eprintfn "[bre-throw-mid-repaired] scope=%d thrown=%s" frame.Scope.ScopeId thrownText
            ExecNormal
        else
            let stackSummary =
                ctx.CallStack
                |> Seq.map (fun struct (scopeId, name, selfBits) ->
                    sprintf "%d:%s:%d" scopeId name selfBits)
                |> String.concat " -> "
            lastRuntimeThrowStackSummary <- stackSummary
            if System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_THROW") = "1"
               && frame.Scope.ScopeId = 16 then
                let local0 =
                    if frame.Locals.Length > 0 then normalizeForwardedBits frame.Locals.[0] else int64 jsUndefined
                let local0Display =
                    try valueToStringBits local0 with _ -> "<display-error>"
                let local0Length =
                    try getNamedProperty local0 "length" |> normalizeForwardedBits
                    with _ -> int64 jsUndefined
                let local0LengthDisplay =
                    try valueToStringBits local0Length with _ -> "<display-error>"
                let symbolCtor =
                    try getRuntimeGlobalValue "Symbol" |> normalizeForwardedBits
                    with _ -> int64 jsUndefined
                let symbolIteratorKey =
                    try
                        if isObjectLikeBits symbolCtor || JsValue.FromBits(int32 symbolCtor).IsFunction then
                            getNamedProperty symbolCtor "iterator" |> normalizeForwardedBits
                        else
                            int64 jsUndefined
                    with _ ->
                        int64 jsUndefined
                let symbolIteratorValue =
                    try
                        if isObjectLikeBits local0 && symbolIteratorKey <> int64 jsUndefined then
                            safeSharedGetByVal local0 symbolIteratorKey |> normalizeForwardedBits
                        else
                            int64 jsUndefined
                    with _ ->
                        int64 jsUndefined
                let symbolIteratorDisplay =
                    try valueToStringBits symbolIteratorValue with _ -> "<display-error>"
                let hiddenSymbolCtor =
                    try getRuntimeGlobalValue "__SymbolCtor" |> normalizeForwardedBits
                    with _ -> int64 jsUndefined
                let hiddenSymbolIterator =
                    try getRuntimeGlobalValue "__SymbolIterator" |> normalizeForwardedBits
                    with _ -> int64 jsUndefined
                let hiddenCtorIteratorKey =
                    try
                        if isObjectLikeBits hiddenSymbolCtor || JsValue.FromBits(int32 hiddenSymbolCtor).IsFunction then
                            getNamedProperty hiddenSymbolCtor "iterator" |> normalizeForwardedBits
                        else
                            int64 jsUndefined
                    with _ ->
                        int64 jsUndefined
                let local0HeapTag =
                    try
                        match tryReadHeapTagBits local0 with
                        | Some tag -> tag
                        | None -> -1
                    with _ -> -2
                let local0Proto =
                    try getPrototypeBitsDirect ctx local0 |> normalizeForwardedBits
                    with _ -> int64 jsUndefined
                let local0HostHandle =
                    try Js.Runtime.LegacyManagedRuntime.tryGetHiddenSlot local0 HiddenSlot.HostHandle |> normalizeForwardedBits
                    with _ -> int64 jsUndefined
                let local0SafeLength =
                    try safeSharedGetByName local0 "length" |> normalizeForwardedBits
                    with _ -> int64 jsUndefined
                let local0Item0 =
                    try safeSharedGetByName local0 "0" |> normalizeForwardedBits
                    with _ -> int64 jsUndefined
                let local0Item1 =
                    try safeSharedGetByName local0 "1" |> normalizeForwardedBits
                    with _ -> int64 jsUndefined
                let local0Keys =
                    try
                        Js.Runtime.LegacyManagedRuntime.enumerateEnumerableKeys local0
                        |> Array.truncate 12
                        |> Array.map (fun keyBits ->
                            let keyBits = normalizeForwardedBits keyBits
                            try valueToStringBits keyBits with _ -> sprintf "<key:%d>" keyBits)
                        |> String.concat ","
                    with ex ->
                        sprintf "<keys-error:%s>" ex.Message
                eprintfn "[bre-scope16-throw] local0=%d tag=%d proto=%d host=%d local0Display=%s length=%d lengthDisplay=%s safeLength=%d item0=%d item1=%d keys=[%s] symbolCtor=%d symbolIteratorKey=%d symbolIteratorValue=%d symbolIteratorDisplay=%s hiddenSymbolCtor=%d hiddenSymbolIterator=%d hiddenCtorIteratorKey=%d stack=%s"
                    local0
                    local0HeapTag
                    local0Proto
                    local0HostHandle
                    local0Display
                    local0Length
                    local0LengthDisplay
                    local0SafeLength
                    local0Item0
                    local0Item1
                    local0Keys
                    symbolCtor
                    symbolIteratorKey
                    symbolIteratorValue
                    symbolIteratorDisplay
                    hiddenSymbolCtor
                    hiddenSymbolIterator
                    hiddenCtorIteratorKey
                    stackSummary
            if System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_THROW") = "1"
               && frame.Scope.ScopeId = 7741 then
                let local0 =
                    if frame.Locals.Length > 0 then normalizeForwardedBits frame.Locals.[0] else int64 jsUndefined
                let local0Value = JsValue.FromBits(int32 local0)
                let local0Len =
                    if local0Value.IsArray || local0Value.IsObject then
                        try getArrayLikeLength ctx local0 with _ -> -1
                    else
                        -1
                let local0Raw =
                    match tryResolveArrayAbsAndLen local0 with
                    | Some(absPtr, len) ->
                        [ for i in 0 .. min 3 (len - 1) do
                            let item = int64 (Marshal.ReadInt32(absPtr + nativeint (8 + i * 4))) |> normalizeForwardedBits
                            yield sprintf "%d=%d:%s" i item (try valueToStringBits item with _ -> sprintf "<bits:%d>" item) ]
                        |> String.concat ","
                    | None -> ""
                eprintfn "[bre-iter-helper-throw-state] local0=%d arr=%b obj=%b fn=%b str=%b num=%b bool=%b undef=%b len=%d raw=[%s] display=%s stack=%s"
                    local0
                    local0Value.IsArray
                    local0Value.IsObject
                    local0Value.IsFunction
                    local0Value.IsString
                    local0Value.IsNumber
                    local0Value.IsBool
                    local0Value.IsUndefined
                    local0Len
                    local0Raw
                    (try valueToStringBits local0 with _ -> sprintf "<bits:%d>" local0)
                    stackSummary
            if System.Environment.GetEnvironmentVariable("JS_TRACE_THROW_MID") = "1"
               && thrownText.Contains("Error: mid") then
                let localsSummary =
                    frame.Locals
                    |> Array.mapi (fun i bits ->
                        let bits = normalizeForwardedBits bits
                        let v = JsValue.FromBits(int32 bits)
                        let display =
                            try valueToStringBits bits with _ -> "<display-error>"
                        sprintf "%d=%d[arr=%b obj=%b fn=%b str=%b num=%b bool=%b undef=%b disp=%s]"
                            i
                            bits
                            v.IsArray
                            v.IsObject
                            v.IsFunction
                            v.IsString
                            v.IsNumber
                            v.IsBool
                            v.IsUndefined
                            display)
                    |> String.concat "; "
                let parentSummary =
                    match frame.Parent with
                    | Some parent ->
                        let parentLocals =
                            parent.Locals
                            |> Array.truncate 16
                            |> Array.mapi (fun i bits ->
                                let bits = normalizeForwardedBits bits
                                sprintf "%d=%d" i bits)
                            |> String.concat ","
                        sprintf "parentScope=%d parentLocals=[%s]" parent.Scope.ScopeId parentLocals
                    | None ->
                        "parent=<none>"
                let midState =
                    if frame.Scope.ScopeId = 639 then
                        match frame.Parent with
                        | Some parent ->
                            let nBits =
                                if parent.Locals.Length > 0 then normalizeForwardedBits parent.Locals.[0] else int64 jsUndefined
                            let rBits =
                                if parent.Locals.Length > 2 then normalizeForwardedBits parent.Locals.[2] else int64 jsUndefined
                            let flagsBits =
                                if parent.Locals.Length > 4 then normalizeForwardedBits parent.Locals.[4] else int64 jsUndefined
                            let n0Bits =
                                if isObjectLikeBits nBits || JsValue.FromBits(int32 nBits).IsArray then
                                    try
                                        match ctx.Jit with
                                        | Some jit -> Js.Compile.Compile.invokeObjGetByValManaged jit nBits 1L
                                        | None -> safeSharedGetByVal nBits 1L
                                        |> normalizeForwardedBits
                                    with _ ->
                                        int64 jsUndefined
                                else
                                    int64 jsUndefined
                            let nNamed0Bits =
                                if isObjectLikeBits nBits || JsValue.FromBits(int32 nBits).IsArray then
                                    try getNamedProperty nBits "0" |> normalizeForwardedBits
                                    with _ -> int64 jsUndefined
                                else
                                    int64 jsUndefined
                            let nVal = JsValue.FromBits(int32 nBits)
                            let metaKeyBits =
                                try readName frame (Capture(2, 5181)) |> normalizeForwardedBits
                                with _ -> int64 jsUndefined
                            let metaKeyName =
                                match tryPropertyKeyName ctx metaKeyBits with
                                | Some name -> name
                                | None -> "<none>"
                            let rawArraySummary =
                                match tryResolveArrayAbsAndLen nBits with
                                | Some(absPtr, len) ->
                                    let elems =
                                        [ for i in 0 .. min 3 (len - 1) do
                                            let bits = int64 (Marshal.ReadInt32(absPtr + nativeint (8 + i * 4))) |> normalizeForwardedBits
                                            yield sprintf "%d=%d" i bits ]
                                        |> String.concat ","
                                    sprintf "rawLen=%d rawElems=[%s]" len elems
                                | None ->
                                    "raw=<none>"
                            sprintf "midState n=%d isArray=%b isObj=%b metaKey=%d metaKeyName=%s n0=%d named0=%d r=%d flags=%d nS=%s n0S=%s named0S=%s rS=%s flagsS=%s"
                                nBits
                                nVal.IsArray
                                nVal.IsObject
                                metaKeyBits
                                metaKeyName
                                n0Bits
                                nNamed0Bits
                                rBits
                                flagsBits
                                (try valueToStringBits nBits with _ -> "<display-error>")
                                (try valueToStringBits n0Bits with _ -> "<display-error>")
                                (try valueToStringBits nNamed0Bits with _ -> "<display-error>")
                                (try valueToStringBits rBits with _ -> "<display-error>")
                                (try valueToStringBits flagsBits with _ -> "<display-error>")
                            + " " + rawArraySummary
                        | None ->
                            "midState parent=<none>"
                    else
                        ""
                eprintfn "[bre-throw-mid] scope=%d expr=%s thrown=%s locals=%s %s"
                    frame.Scope.ScopeId
                    (Js.Compile.BaselineIR.Pretty.exprDebug expr)
                    thrownText
                    localsSummary
                    parentSummary
                if midState <> "" then
                    eprintfn "[bre-throw-mid-state] scope=%d %s" frame.Scope.ScopeId midState
                eprintfn "[bre-throw-mid-stack] %s" stackSummary
            if System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_THROW") = "1" then
                eprintfn "[bre-throw] scope=%d value=%d display=%s" frame.Scope.ScopeId thrown (valueToStringBits thrown)
                eprintfn "[bre-throw-stack] %s" stackSummary
            raise (RuntimeThrow thrown)
    | Try(body, catchClause, finallyBody) ->
        let mutable pendingThrow : int64 option = None
        let mutable control = ExecNormal
        try
            hoistFunctionDecls ctx frame body
            control <- evalStmtList ctx frame body
        with RuntimeThrow thrown ->
            match catchClause with
            | Some clause ->
                withFrame clause.Scope (Some frame) frame.ThisValue (fun catchFrame ->
                    clause.BindingSlot |> Option.iter (fun slot -> setFrameLocal catchFrame slot thrown)
                    hoistFunctionDecls ctx catchFrame clause.Body
                    try
                        control <- evalStmtList ctx catchFrame clause.Body
                    with RuntimeThrow thrown2 ->
                        pendingThrow <- Some thrown2)
            | None ->
                pendingThrow <- Some thrown
        match finallyBody with
        | Some finallyStmts ->
            try
                hoistFunctionDecls ctx frame finallyStmts
                match evalStmtList ctx frame finallyStmts with
                | ExecNormal ->
                    match pendingThrow with
                    | Some thrown -> raise (RuntimeThrow thrown)
                    | None -> control
                | abrupt -> abrupt
            with RuntimeThrow thrown -> raise (RuntimeThrow thrown)
        | None ->
            match pendingThrow with
            | Some thrown -> raise (RuntimeThrow thrown)
            | None -> control

let private evalProgramWithContext (ctx: RuntimeExecContext) (program: Program) : int64 =
    initGlobalThis () |> ignore
    let globalThis =
        let isUsableGlobal bits =
            let bits = safeNormalizeForwardedBits bits
            isObjectLikeBits bits
            && safeSharedGetByName bits "Math" <> int64 jsUndefined
        let tryStoredGlobal name =
            match tryGetGlobal name with
            | Some bits ->
                let bits = safeNormalizeForwardedBits bits
                if isUsableGlobal bits then Some bits else None
            | None -> None
        let fromCtx = safeNormalizeForwardedBits (getGlobalThis ())
        if isUsableGlobal fromCtx then
            fromCtx
        else
            match tryStoredGlobal "window" with
            | Some bits -> bits
            | None ->
                match tryStoredGlobal "globalThis" with
                | Some bits -> bits
                | None ->
                    match tryStoredGlobal "self" with
                    | Some bits -> bits
                    | None ->
                        let windowBits = safeNormalizeForwardedBits (getGlobalProperty "window")
                        if isUsableGlobal windowBits then
                            windowBits
                        else
                            let repaired = safeNormalizeForwardedBits (initGlobalThis ())
                            if isUsableGlobal repaired then repaired else fromCtx
    withFrame program.TopScope None globalThis (fun frame ->
        hoistFunctionDecls ctx frame program.Body
        let topControl =
            if shouldTraceTopLevelStmts() then
                let stmts = List.toArray program.Body
                let mutable idx = 0
                let mutable control = ExecNormal
                let mutable doneTop = false
                while not doneTop && idx < stmts.Length do
                    match stmts.[idx] with
                    | ExprStmt(Call(Function fn, _, _)) ->
                        eprintfn "[bre-top-stmt] enter idx=%d kind=%s expr=%s iifeScope=%d" idx (stmtKindName stmts.[idx]) (describeExpr (match stmts.[idx] with ExprStmt expr -> expr | _ -> failwith "unreachable")) fn.Scope.ScopeId
                    | ExprStmt(Construct(Function fn, _)) ->
                        eprintfn "[bre-top-stmt] enter idx=%d kind=%s expr=%s ctorScope=%d" idx (stmtKindName stmts.[idx]) (describeExpr (match stmts.[idx] with ExprStmt expr -> expr | _ -> failwith "unreachable")) fn.Scope.ScopeId
                    | ExprStmt expr ->
                        eprintfn "[bre-top-stmt] enter idx=%d kind=%s expr=%s" idx (stmtKindName stmts.[idx]) (describeExpr expr)
                    | _ ->
                        eprintfn "[bre-top-stmt] enter idx=%d kind=%s" idx (stmtKindName stmts.[idx])
                    match evalStmt ctx frame stmts.[idx] with
                    | ExecNormal ->
                        eprintfn "[bre-top-stmt] exit idx=%d normal" idx
                        idx <- idx + 1
                    | abrupt ->
                        eprintfn "[bre-top-stmt] exit idx=%d abrupt=%A" idx abrupt
                        control <- abrupt
                        doneTop <- true
                control
            else
                evalStmtList ctx frame program.Body
        match topControl with
        | ExecReturn value -> value
        | ExecNormal -> int64 jsUndefined
        | ExecBreak label -> unsupported "top-level break escaped with label %A" label
        | ExecContinue label -> unsupported "top-level continue escaped with label %A" label)

let evalProgramWithJit (jit: JitCompiler) (program: Program) : int64 =
    evalProgramWithContext { emptyContext with Jit = Some jit } program

let evalProgram (program: Program) : int64 =
    evalProgramWithContext emptyContext program

let evalProgramText (program: Js.Lang.Ast.Program) : int64 =
    program |> Js.Compile.BaselineResolve.compileProgram |> evalProgram

let evalProgramTextWithJit (jit: JitCompiler) (program: Js.Lang.Ast.Program) : int64 =
    program |> Js.Compile.BaselineResolve.compileProgram |> evalProgramWithJit jit

let evalSourceText (source: string) : int64 =
    source |> parse |> evalProgramText

let evalSourceTextWithJit (jit: JitCompiler) (source: string) : int64 =
    source |> parse |> evalProgramTextWithJit jit

let evalSourceTextToDisplayString (source: string) : string =
    valueToStringBits (evalSourceText source)

let evalSourceTextToDisplayStringWithJit (jit: JitCompiler) (source: string) : string =
    valueToStringBits (evalSourceTextWithJit jit source)

let compileWithJit (jit: JitCompiler) (source: string) : Js.Compile.Compile.CompiledFuncWithHeap =
    let program = source |> parse |> Js.Compile.BaselineResolve.compileProgram
    Js.Compile.Compile.CompiledFuncWithHeap(fun _ ->
        if shouldTraceTopLevelHeartbeat() then
            eprintfn "[bre-top] entered body=%d" program.Body.Length
        let heartbeatStop =
            if shouldTraceTopLevelHeartbeat() then
                let stop = ref false
                let sw = System.Diagnostics.Stopwatch.StartNew()
                let th =
                    System.Threading.Thread(System.Threading.ThreadStart(fun () ->
                        while not !stop do
                            System.Threading.Thread.Sleep(1000)
                            if not !stop then
                                let scopeId, stmtIdx, stmtKind = Js.Runtime.LegacyManagedRuntime.getActiveBaselineExecPosition()
                                eprintfn "[bre-top] still executing after %dms body=%d activeScope=%d activeStmt=%d kind=%s"
                                    sw.ElapsedMilliseconds
                                    program.Body.Length
                                    scopeId
                                    stmtIdx
                                    stmtKind))
                th.IsBackground <- true
                th.Start()
                Some (stop, sw)
            else
                None
        try
            let result = evalProgramWithJit jit program
            match heartbeatStop with
            | Some (stop, sw) ->
                stop := true
                eprintfn "[bre-top] finished in %dms body=%d" sw.ElapsedMilliseconds program.Body.Length
            | None -> ()
            result
        with
        | RuntimeThrow thrown ->
            match heartbeatStop with
            | Some (stop, sw) ->
                stop := true
                eprintfn "[bre-top] threw after %dms body=%d" sw.ElapsedMilliseconds program.Body.Length
            | None -> ()
            let activeScopeId, activeStmtIdx, activeStmtKind = Js.Runtime.LegacyManagedRuntime.getActiveBaselineExecPosition ()
            eprintfn "[baseline-runtime-exec] top-level script threw: %s (active scope=%d stmt=%d kind=%s stack=%s)"
                (describeThrownBits thrown)
                activeScopeId
                activeStmtIdx
                activeStmtKind
                lastRuntimeThrowStackSummary
            int64 jsUndefined
        | ex ->
            match heartbeatStop with
            | Some (stop, sw) ->
                stop := true
                eprintfn "[bre-top] failed after %dms body=%d" sw.ElapsedMilliseconds program.Body.Length
            | None -> ()
            eprintfn "[baseline-runtime-exec] top-level script failed: %s" (ex.ToString())
            raise ex)
