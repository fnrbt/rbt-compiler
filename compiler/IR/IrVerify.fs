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
        | CallIndirect _ ->
            if not allowIndirectCalls then
                violations.Add "indirect call cannot be statically verified allocation-free"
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
        | CallIndirect _ ->
            violations.Add "indirect call cannot be statically verified heap-independent"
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
