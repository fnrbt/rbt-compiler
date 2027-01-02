/// Static IR verification passes and built-in invariant checkers (e.g.
/// allocation-free call-graph verification).
module Js.IR.IrVerify

open System.Collections.Generic
open Js.IR.Types
open Js.IR.LowIR

/// A single static verification diagnostic.
type VerifyDiagnostic = {
    Pass: string
    Function: string
    Message: string
    CallChain: string list
}

/// A verification pass registered with the backend (standalone or via a
/// `LanguagePack`).
type LowIrVerifyPass = {
    Name: string
    Verify: Program -> VerifyDiagnostic list
}

/// Active verification passes installed by the active `LanguagePack`(s).
let mutable packPasses : LowIrVerifyPass list = []

/// Run an explicit list of verification passes and collect all diagnostics.
let verifyProgram (passes: LowIrVerifyPass list) (prog: Program) : VerifyDiagnostic list =
    passes |> List.collect (fun p -> p.Verify prog)

/// Run all verification passes installed via `Backend.install`.
let verifyInstalled (prog: Program) : Result<unit, VerifyDiagnostic list> =
    let diags = verifyProgram packPasses prog
    if List.isEmpty diags then Ok () else Error diags

let private intrinsicNoAllocBuiltins =
    HashSet<string>(
        [ "HeapBase"; "CtxPtr"; "CodeAddr"; "MemCopy"; "HeapExhausted"
          "heap_abs_from_ref"; "heap_ref_from_abs_ptr"; "AllocPtrSet"; "__rbt_preempt_poll" ],
        System.StringComparer.Ordinal)

let private isDirectNoAllocBuiltin (builtins: BuiltinRegistry) (allowIndirectCalls: bool) (name: string) : string option =
    if name = "AllocBytes" || name = "AllocPtr" then
        Some (sprintf "explicit allocation builtin '%s'" name)
    elif isHeapRecordConstructorName name then
        Some (sprintf "heap allocation constructor '%s'" name)
    elif intrinsicNoAllocBuiltins.Contains name then
        None
    else
        match builtins.TryGetEffect name with
        | Some BuiltinCallEffect.NoSafepoint -> None
        | Some BuiltinCallEffect.MaySafepoint ->
            Some (sprintf "call to safepoint/allocating builtin '%s'" name)
        | None when allowIndirectCalls -> None
        | None ->
            Some (sprintf "call to unverified external builtin '%s'" name)

type private FuncFacts = {
    Calls: ResizeArray<string>
    Violations: ResizeArray<string>
}

let private analyzeFuncFacts (builtins: BuiltinRegistry) (allowIndirectCalls: bool) (expr: Expr) : FuncFacts =
    let calls = ResizeArray<string>()
    let violations = ResizeArray<string>()
    let seenCalls = HashSet<string>(System.StringComparer.Ordinal)
    let work = Stack<Expr>()
    work.Push expr
    let addCall name =
        if seenCalls.Add name then calls.Add name
    while work.Count > 0 do
        let node = work.Pop()
        match node with
        | LetAllocPtr _ ->
            violations.Add "LetAllocPtr allocation pointer read"
        | LetPrim(_, prim, _, _) ->
            match prim with
            | LowOp _ | LowIntrinsic _ -> ()
            | LowJsOp _ -> violations.Add "JS semantic op may allocate/throw"
            | LowBuiltin name ->
                match isDirectNoAllocBuiltin builtins allowIndirectCalls name with
                | Some reason -> violations.Add reason
                | None -> ()
            | LowSemanticBuiltin sb ->
                match isDirectNoAllocBuiltin builtins allowIndirectCalls sb.Name with
                | Some reason -> violations.Add reason
                | None -> ()
        | LetHeapRecord(_, record, _, _) ->
            violations.Add (sprintf "heap record allocation '%s'" record.Ctor)
        | LetJsNewArray _ ->
            violations.Add "array literal allocation"
        | LetICGet _ ->
            violations.Add "inline cache lookup may call slow path / allocate"
        | Call(_, target, _, _)
        | TailCall(target, _)
        | JsCall(_, target, _, _, _) ->
            addCall target
        | CallIndirect _
        | TailJump _ ->
            if not allowIndirectCalls then
                violations.Add "indirect call/tail-jump cannot be statically verified allocation-free"
        | JsCallIndirect _ ->
            if not allowIndirectCalls then
                violations.Add "indirect closure call cannot be statically verified allocation-free"
        | CallDirect(_, addr, _, _) ->
            if not allowIndirectCalls then
                violations.Add (sprintf "direct unmanaged call (0x%x) cannot be verified allocation-free" addr)
        | _ -> ()
        iterExprSteps work.Push node
    { Calls = calls; Violations = violations }

/// Create a static verification pass asserting that functions matching
/// `isNoAllocFunc` never allocate, invoke `MaySafepoint` builtins, or
/// transitively call any function that does.
let noAllocationPass
    (passName: string)
    (builtins: BuiltinRegistry)
    (isNoAllocFunc: string -> bool)
    (allowIndirectCalls: bool)
    : LowIrVerifyPass =
    let verify (prog: Program) : VerifyDiagnostic list =
        let factsByName = Dictionary<string, FuncFacts>(System.StringComparer.Ordinal)
        for f in prog.Functions do
            factsByName.[f.Name] <- analyzeFuncFacts builtins allowIndirectCalls f.Body
        let diagnostics = ResizeArray<VerifyDiagnostic>()
        for f in prog.Functions do
            if isNoAllocFunc f.Name then
                // BFS over internal calls to find the shortest allocation path per root function.
                let visited = HashSet<string>(System.StringComparer.Ordinal)
                let queue = Queue<string * string list>()
                visited.Add f.Name |> ignore
                queue.Enqueue(f.Name, [ f.Name ])
                while queue.Count > 0 do
                    let cur, chain = queue.Dequeue()
                    match factsByName.TryGetValue cur with
                    | true, facts ->
                        for reason in facts.Violations do
                            diagnostics.Add
                                { Pass = passName
                                  Function = f.Name
                                  Message = reason
                                  CallChain = chain }
                        for callee in facts.Calls do
                            if visited.Add callee then
                                queue.Enqueue(callee, chain @ [ callee ])
                    | false, _ -> ()
        List.ofSeq diagnostics
    { Name = passName; Verify = verify }

let private isForbiddenHeapIndependentIntrinsic = function
    | SymbolAddress _ -> true
    | _ -> false

let private analyzeHeapIndependentFacts (expr: Expr) : FuncFacts =
    let calls = ResizeArray<string>()
    let violations = ResizeArray<string>()
    let seenCalls = HashSet<string>(System.StringComparer.Ordinal)
    let work = Stack<Expr>()
    work.Push expr
    let addCall name =
        if seenCalls.Add name then calls.Add name
    while work.Count > 0 do
        let node = work.Pop()
        match node with
        | LetAllocPtr _ ->
            violations.Add "LetAllocPtr allocation pointer read"
        | SetAllocPtr _ ->
            violations.Add "SetAllocPtr allocation pointer write"
        | LetHeapLoad _ ->
            violations.Add "LetHeapLoad managed-heap read"
        | HeapStore _ ->
            violations.Add "HeapStore managed-heap write"
        | LetHeapRecord(_, record, _, _) ->
            violations.Add (sprintf "heap record allocation '%s'" record.Ctor)
        | LetJsNewArray _ ->
            violations.Add "array literal allocation"
        | LetICGet _ ->
            violations.Add "inline cache lookup (LetICGet)"
        | LetICSet _ ->
            violations.Add "inline cache store (LetICSet)"
        | PushCatch _ | PushCatchFrame _ ->
            violations.Add "exception handler frame (PushCatch) accesses runtime context"
        | PopCatch _ ->
            violations.Add "exception handler frame (PopCatch) accesses runtime context"
        | ThrowWithUnwind _ ->
            violations.Add "ThrowWithUnwind accesses runtime context"
        | LetArgCount _ | LetArgsBase _ ->
            violations.Add "JS argument-area access"
        | LetFuncAddr(_, name, _) ->
            violations.Add (sprintf "function address escape '%s'" name)
        | LetPrim(_, prim, _, _) ->
            match prim with
            | LowOp _ -> ()
            | LowIntrinsic intr ->
                if isForbiddenHeapIndependentIntrinsic intr then
                    violations.Add (sprintf "symbol/external reference intrinsic '%A'" intr)
            | LowJsOp _ ->
                violations.Add "JS semantic op may allocate/throw/touch heap"
            | LowBuiltin name ->
                violations.Add (sprintf "runtime/heap builtin '%s' forbidden in NoAllocSysV" name)
            | LowSemanticBuiltin sb ->
                violations.Add (sprintf "semantic builtin '%s' forbidden in NoAllocSysV" sb.Name)
        | Call(_, target, _, _)
        | TailCall(target, _) ->
            addCall target
        | JsCall(_, target, _, _, _) ->
            violations.Add (sprintf "JS call to '%s' forbidden in NoAllocSysV" target)
        | CallIndirect _
        | TailJump _ ->
            violations.Add "indirect call/tail-jump cannot be statically verified heap-independent"
        | JsCallIndirect _ ->
            violations.Add "indirect closure call cannot be statically verified heap-independent"
        | CallDirect(_, addr, _, _) ->
            violations.Add (sprintf "direct unmanaged call (0x%x) forbidden in NoAllocSysV" addr)
        | _ -> ()
        iterExprSteps work.Push node
    { Calls = calls; Violations = violations }

/// Create a static verification pass asserting that functions matching
/// `isSysVRoot` are strictly allocation-free AND heap/context/symbol-independent
/// across their entire transitive call graph.
let noAllocHeapIndependentPass
    (passName: string)
    (isSysVRoot: string -> bool)
    : LowIrVerifyPass =
    let verify (prog: Program) : VerifyDiagnostic list =
        let factsByName = Dictionary<string, FuncFacts>(System.StringComparer.Ordinal)
        for f in prog.Functions do
            factsByName.[f.Name] <- analyzeHeapIndependentFacts f.Body
        let diagnostics = ResizeArray<VerifyDiagnostic>()
        for f in prog.Functions do
            if isSysVRoot f.Name then
                let visited = HashSet<string>(System.StringComparer.Ordinal)
                let queue = Queue<string * string list>()
                visited.Add f.Name |> ignore
                queue.Enqueue(f.Name, [ f.Name ])
                while queue.Count > 0 do
                    let cur, chain = queue.Dequeue()
                    match factsByName.TryGetValue cur with
                    | true, facts ->
                        for reason in facts.Violations do
                            diagnostics.Add
                                { Pass = passName
                                  Function = f.Name
                                  Message = reason
                                  CallChain = chain }
                        for callee in facts.Calls do
                            if visited.Add callee then
                                queue.Enqueue(callee, chain @ [ callee ])
                    | false, _ ->
                        diagnostics.Add
                            { Pass = passName
                              Function = f.Name
                              Message = sprintf "call to unknown/external function '%s'" cur
                              CallChain = chain }
        List.ofSeq diagnostics
    { Name = passName; Verify = verify }

/// Policy predicates identifying spinlock acquire, release, and forbidden-under-spinlock
/// functions (e.g. `[<SpinLockAcquire>]`, `[<SpinLockRelease>]`, `[<SpinLockForbid>]`).
type SpinLockPolicy = {
    IsAcquire: string -> bool
    IsRelease: string -> bool
    IsForbid: string -> bool
}

let private directSpinLockNodeViolation
    (builtins: BuiltinRegistry)
    (policy: SpinLockPolicy)
    (node: Expr)
    : string option =
    match node with
    | LetAllocPtr _ ->
        Some "LetAllocPtr allocation pointer read"
    | LetPrim(_, prim, _, _) ->
        match prim with
        | LowOp _ | LowIntrinsic _ -> None
        | LowJsOp _ -> Some "JS semantic op may allocate/throw"
        | LowBuiltin name ->
            if policy.IsForbid name then Some (sprintf "call to [<SpinLockForbid>] builtin '%s'" name)
            else isDirectNoAllocBuiltin builtins false name
        | LowSemanticBuiltin sb ->
            if policy.IsForbid sb.Name then Some (sprintf "call to [<SpinLockForbid>] builtin '%s'" sb.Name)
            else isDirectNoAllocBuiltin builtins false sb.Name
    | LetHeapRecord(_, record, _, _) ->
        Some (sprintf "heap record allocation '%s'" record.Ctor)
    | LetJsNewArray _ ->
        Some "array literal allocation"
    | LetICGet _ ->
        Some "inline cache lookup may call slow path / allocate"
    | CallIndirect _ ->
        Some "indirect call cannot be statically verified allocation-free"
    | JsCallIndirect _ ->
        Some "indirect closure call cannot be statically verified allocation-free"
    | CallDirect(_, addr, _, _) ->
        Some (sprintf "direct unmanaged call (0x%x) cannot be statically verified allocation-free" addr)
    | _ -> None

/// Region-aware O(V + E) LowIR CFG dataflow pass enforcing compile-time spinlock safety.
///
/// Tracks abstract `lockDepth` over every function's LowIR CFG (propagating through branches,
/// switches, loops, exception handlers, and join labels):
/// - Rejects mismatched `lockDepth` at any merge point / loop back-edge.
/// - Rejects releasing a lock when `lockDepth = 0` (underflow) or exiting a function with
///   `lockDepth <> 0` (leaked spinlock, including via `TailCall` or `ThrowWithUnwind`).
/// - Whenever `lockDepth > 0`:
///   - Rejects any heap allocation (including hidden `struct (...)` tuples, records, unions,
///     arrays, strings, closures, and allocating/safepoint builtins).
///   - Rejects any call to a function that transitively allocates (reusing `analyzeFuncFacts`).
///   - Rejects any direct or transitive call to a `[<SpinLockForbid>]` function.
///   - Rejects any indirect or unmanaged call.
///
/// Functions that neither acquire nor release a spinlock are skipped in O(1) after the single
/// whole-program `analyzeFuncFacts` scan, so non-OS code pays near-zero overhead.
let noAllocUnderSpinLockPass
    (passName: string)
    (builtins: BuiltinRegistry)
    (policy: SpinLockPolicy)
    : LowIrVerifyPass =
    let verify (prog: Program) : VerifyDiagnostic list =
        // Single linear pass over every function to collect direct call edges & direct allocation facts.
        let factsByName = Dictionary<string, FuncFacts>(System.StringComparer.Ordinal)
        for f in prog.Functions do
            factsByName.[f.Name] <- analyzeFuncFacts builtins false f.Body
        let mainFacts = analyzeFuncFacts builtins false prog.Main

        let diagnostics = ResizeArray<VerifyDiagnostic>()
        let seenDiags = HashSet<string>(System.StringComparer.Ordinal)
        let report (funcName: string) (message: string) (chain: string list) =
            let key = funcName + "\u0000" + message + "\u0000" + String.concat "\u0001" chain
            if seenDiags.Add key then
                diagnostics.Add
                    { Pass = passName
                      Function = funcName
                      Message = message
                      CallChain = chain }

        // Check a callee invoked while `funcName` holds a spinlock (`depth > 0`):
        // shortest BFS path to every transitive allocation, indirect call, or [<SpinLockForbid>] target.
        let checkCalleeUnderLock (funcName: string) (callee: string) (depth: int) =
            let visited = HashSet<string>(System.StringComparer.Ordinal)
            let queue = Queue<string * string list>()
            visited.Add callee |> ignore
            queue.Enqueue(callee, [ funcName; callee ])
            while queue.Count > 0 do
                let cur, chain = queue.Dequeue()
                if policy.IsForbid cur then
                    report funcName
                        (sprintf "call to [<SpinLockForbid>] function '%s' while holding spinlock (lockDepth=%d)" cur depth)
                        chain
                elif not (policy.IsAcquire cur || policy.IsRelease cur) then
                    match factsByName.TryGetValue cur with
                    | true, facts ->
                        for reason in facts.Violations do
                            report funcName
                                (sprintf "%s while holding spinlock (lockDepth=%d)" reason depth)
                                chain
                        for nextCallee in facts.Calls do
                            if visited.Add nextCallee then
                                queue.Enqueue(nextCallee, chain @ [ nextCallee ])
                    | false, _ -> ()

        let hasAnyLockTransition (facts: FuncFacts) =
            let mutable found = false
            for i = 0 to facts.Calls.Count - 1 do
                let c = facts.Calls.[i]
                if policy.IsAcquire c || policy.IsRelease c then found <- true
            found

        let verifyBody (funcName: string) (facts: FuncFacts) (body: Expr) =
            // Skip lock primitive/wrapper implementations themselves, and fast-skip functions
            // that contain no acquire or release calls at all.
            if not (policy.IsAcquire funcName || policy.IsRelease funcName) && hasAnyLockTransition facts then
                // Step 1: Index all label bodies in `body` in O(V).
                let labelBodies = Dictionary<string, Expr>(System.StringComparer.Ordinal)
                let indexWork = Stack<Expr>()
                indexWork.Push body
                while indexWork.Count > 0 do
                    let n = indexWork.Pop()
                    match n with
                    | Label(name, inner) ->
                        labelBodies.[name] <- inner
                    | MultiLabel blocks ->
                        for (name, _, inner) in blocks do
                            labelBodies.[name] <- inner
                    | _ -> ()
                    iterExprSteps indexWork.Push n

                // Step 2: O(V + E) CFG worklist dataflow tracking exact `lockDepth`.
                let labelDepth = Dictionary<string, int>(System.StringComparer.Ordinal)
                let labelConflictReported = HashSet<string>(System.StringComparer.Ordinal)
                let work = Queue<Expr * int>()

                let propagateToLabel (labelName: string) (depth: int) =
                    match labelDepth.TryGetValue labelName with
                    | false, _ ->
                        labelDepth.[labelName] <- depth
                        match labelBodies.TryGetValue labelName with
                        | true, targetBody -> work.Enqueue(targetBody, depth)
                        | false, _ -> ()
                    | true, existingDepth ->
                        if existingDepth <> depth && labelConflictReported.Add labelName then
                            report funcName
                                (sprintf "spinlock depth mismatch at merge point '%s' (incoming depth %d vs established depth %d)"
                                    labelName depth existingDepth)
                                [ funcName ]

                work.Enqueue(body, 0)
                while work.Count > 0 do
                    let mutable cur, d = work.Dequeue()
                    let mutable stepping = true
                    while stepping do
                        match cur with
                        | Label(name, _) ->
                            propagateToLabel name d
                            stepping <- false
                        | MultiLabel blocks ->
                            match blocks with
                            | (entryName, _, _) :: _ -> propagateToLabel entryName d
                            | [] -> ()
                            stepping <- false
                        | Goto name
                        | GotoArgs(name, _)
                        | Throw(name, _) ->
                            propagateToLabel name d
                            stepping <- false
                        | PushCatch(handlerLabel, next) ->
                            propagateToLabel handlerLabel d
                            cur <- next
                        | PushCatchFrame(_, handlerLabel, tryBody, afterBody) ->
                            propagateToLabel handlerLabel d
                            work.Enqueue(afterBody, d)
                            cur <- tryBody
                        | CaseTaggedBool(_, t, e)
                        | CaseRawBool(_, t, e) ->
                            work.Enqueue(e, d)
                            cur <- t
                        | Switch(_, _, cases, def) ->
                            work.Enqueue(def, d)
                            for (_, arm) in cases do
                                work.Enqueue(arm, d)
                            stepping <- false
                        | Loop(_, _, _, loopBody, after) ->
                            work.Enqueue(loopBody, d)
                            work.Enqueue(after, d)
                            stepping <- false
                        | Return _ ->
                            if d <> 0 then
                                report funcName
                                    (sprintf "function exits with unbalanced spinlock (lockDepth=%d, expected 0)" d)
                                    [ funcName ]
                            stepping <- false
                        | ThrowWithUnwind _ ->
                            if d > 0 then
                                report funcName
                                    (sprintf "exception unwind (ThrowWithUnwind) while holding spinlock (lockDepth=%d)" d)
                                    [ funcName ]
                            stepping <- false
                        | Call(_, target, _, next)
                        | JsCall(_, target, _, _, next) ->
                            if policy.IsAcquire target then
                                d <- d + 1
                            elif policy.IsRelease target then
                                if d <= 0 then
                                    report funcName
                                        (sprintf "spinlock release '%s' without matching acquire (lockDepth underflow)" target)
                                        [ funcName; target ]
                                else
                                    d <- d - 1
                            elif d > 0 then
                                checkCalleeUnderLock funcName target d
                            cur <- next
                        | TailCall(target, _) ->
                            if policy.IsAcquire target then
                                let exitDepth = d + 1
                                report funcName
                                    (sprintf "function exits with unbalanced spinlock after tail call to '%s' (lockDepth=%d, expected 0)"
                                        target exitDepth)
                                    [ funcName; target ]
                            elif policy.IsRelease target then
                                if d <= 0 then
                                    report funcName
                                        (sprintf "spinlock release '%s' without matching acquire (lockDepth underflow)" target)
                                        [ funcName; target ]
                                else
                                    let exitDepth = d - 1
                                    if exitDepth <> 0 then
                                        report funcName
                                            (sprintf "function exits with unbalanced spinlock after release '%s' (lockDepth=%d, expected 0)"
                                                target exitDepth)
                                            [ funcName; target ]
                            else
                                if d > 0 then
                                    checkCalleeUnderLock funcName target d
                                    report funcName
                                        (sprintf "function exits with unbalanced spinlock via tail call to '%s' (lockDepth=%d, expected 0)"
                                            target d)
                                        [ funcName; target ]
                            stepping <- false
                        | TailJump _ ->
                            if d > 0 then
                                report funcName
                                    (sprintf "function exits with unbalanced spinlock via tail jump (lockDepth=%d, expected 0)" d)
                                    [ funcName ]
                            stepping <- false
                        | node ->
                            if d > 0 then
                                match directSpinLockNodeViolation builtins policy node with
                                | Some reason ->
                                    report funcName
                                        (sprintf "%s while holding spinlock (lockDepth=%d)" reason d)
                                        [ funcName ]
                                | None -> ()
                            match exprSingleStep node with
                            | ValueSome next -> cur <- next
                            | ValueNone -> stepping <- false

        for f in prog.Functions do
            verifyBody f.Name factsByName.[f.Name] f.Body
        verifyBody "<main>" mainFacts prog.Main
        List.ofSeq diagnostics
    { Name = passName; Verify = verify }
