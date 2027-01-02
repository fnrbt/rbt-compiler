/// Small, source-independent HighLang simplifications.
module Js.IR.HighLangOptimize

open System
open System.Runtime.CompilerServices
open Js.IR
open Js.IR.Types
open Js.IR.SemanticDomains

module HL = Js.IR.HighLang
module Ops = Js.FSharpBackend.Ops
module StringOps = Js.FSharpBackend.StringOps

let private optimizerSemanticValidationOptions : HL.SemanticValidationOptions = {
    AllowedDomains =
        Set.ofList [
            SourceNeutralSemantics
            FSharpSemantics
            JavaScriptSemantics
            WasmSemantics
            DinahSemantics
            SharedAbiSemantics
            RuntimeSemantics
            MachineSemantics
        ]
    WarnOnUnknownBuiltin = true
    WarnOnBuiltinDomainMismatch = true
    WarnOnTaggedBoolIf = false
    WarnOnRuntimeCall = false
}

let private requireOptimizerSemantics context expr =
    HL.requireSemantics optimizerSemanticValidationOptions context expr

let private tryBuiltinRefCall =
    function
    | HL.SemanticBuiltin(builtin, args) -> Some(builtin, args)
    | _ -> None

let private isNoop =
    function
    | HL.Lit(HL.LInt 0L) -> true
    | _ -> false

let private tryRawBoolOfInt =
    function
    | 0L -> Some false
    | 1L -> Some true
    | _ -> None

let private tryJsBoolOfInt =
    function
    | n when n = Tag.False -> Some false
    | n when n = Tag.True -> Some true
    | _ -> None

let private isFalseExpr =
    function
    | HL.Lit(HL.LBool false)
    | HL.Lit(HL.LInt 0L) -> true
    | _ -> false

let private branchOnShortCircuitAnd cond ifTrue ifFalse =
    let work = Collections.Generic.Stack<struct (bool * HL.Expr)>()
    work.Push(struct (true, cond))
    let mutable result = ifTrue
    while work.Count <> 0 do
        let struct (raw, e) = work.Pop()
        // Build the inner (right) test first, then wrap it with the left.
        match e with
        | HL.IfTaggedBool(left, right, no) when isFalseExpr no ->
            work.Push(struct (false, left)); work.Push(struct (false, right))
        | HL.IfRawBool(left, right, no) when isFalseExpr no ->
            work.Push(struct (true, left)); work.Push(struct (true, right))
        | _ -> result <- if raw then HL.IfRawBool(e, result, ifFalse) else HL.IfTaggedBool(e, result, ifFalse)
    result

let private compactShortCircuitAndLoopBody =
    function
    | HL.IfRawBool(cond, HL.Seq(loopBody, HL.Continue 0), HL.Break(0, [])) ->
        match cond with
        | HL.IfTaggedBool(_, _, falseExpr)
        | HL.IfRawBool(_, _, falseExpr) when isFalseExpr falseExpr ->
            Some(branchOnShortCircuitAnd cond (HL.Seq(loopBody, HL.Continue 0)) (HL.Break(0, [])))
        | _ ->
            None
    | _ ->
        None

let private evalCmp op a b =
    match op with
    | Eq -> a = b
    | Ne -> a <> b
    | Lt -> a < b
    | Le -> a <= b
    | Gt -> a > b
    | Ge -> a >= b

let private evalOp op args =
    match op, args with
    | IAdd W64, [a; b] -> Some(a + b)
    | ISub W64, [a; b] -> Some(a - b)
    | IMul W64, [a; b] -> Some(a * b)
    | IDiv W64, [a; b] when b <> 0L -> Some(a / b)
    | IRem W64, [a; b] when b <> 0L -> Some(a % b)
    | IAnd W64, [a; b] -> Some(a &&& b)
    | IOr W64, [a; b] -> Some(a ||| b)
    | IXor W64, [a; b] -> Some(a ^^^ b)
    | IShl W64, [a; b] -> Some(a <<< int b)
    | IShr W64, [a; b] -> Some(a >>> int b)
    | IShrU W64, [a; b] -> Some(int64 (uint64 a >>> int b))
    | ICmp(W64, cmp), [a; b] -> Some(if evalCmp cmp a b then 1L else 0L)
    | ICmpU(W64, cmp), [a; b] ->
        let a' = uint64 a
        let b' = uint64 b
        let res =
            match cmp with
            | Eq -> a' = b'
            | Ne -> a' <> b'
            | Lt -> a' < b'
            | Le -> a' <= b'
            | Gt -> a' > b'
            | Ge -> a' >= b'
        Some(if res then 1L else 0L)
    | _ -> None

// The optional alias rewrite asks for mutations on each successively smaller
// body. Cache those results just like free variables (but without unbinding).
let private freeVarsCache = ConditionalWeakTable<HL.Expr, Set<Ident.Ident>>()
let private writesCache = ConditionalWeakTable<HL.Expr, Set<Ident.Ident>>()

let private cachedVars free (cache: ConditionalWeakTable<HL.Expr, Set<Ident.Ident>>) expr =
    match cache.TryGetValue expr with
    | true, cached -> cached
    | _ ->
        let work = Collections.Generic.Stack<struct (HL.Expr * int)>()
        let results = ResizeArray<Set<Ident.Ident>>()
        let visit e = work.Push(struct (e, -1))
        let unbind (ps: HL.Params) rest vars =
            let vars = List.fold (fun s p -> Set.remove p s) vars (HL.Params.all ps)
            match rest with Some p -> Set.remove p vars | None -> vars
        visit expr
        while work.Count <> 0 do
            let struct (node, first) = work.Pop()
            if first < 0 then
                match cache.TryGetValue node with
                | true, cached -> results.Add cached
                | _ ->
                    work.Push(struct (node, results.Count))
                    HL.pushChildrenReverse visit node
            else
                let mutable i = first
                let next () = let s = results.[i] in i <- i + 1; s
                let vars =
                    match node with
                    | HL.Var v when free -> Set.singleton v
                    | HL.Set(v, _) -> Set.add v (next())
                    | HL.Let(ns, _, _) when free ->
                        let value = next()
                        Set.union value (Set.difference (next()) (Set.ofList ns))
                    | HL.Lambda(ps, rest, _) when free -> unbind ps rest (next())
                    | HL.LetRec(defs, _) when free ->
                        let mutable live = Set.empty
                        for _, ps, rest, _ in defs do live <- Set.union live (unbind ps rest (next()))
                        List.fold (fun s (name, _, _, _) -> Set.remove name s) (Set.union live (next())) defs
                    | HL.Try(_, catches, catchAll) when free ->
                        let mutable live = next()
                        for _, names, _ in catches do live <- Set.union live (Set.difference (next()) (Set.ofList names))
                        if catchAll.IsSome then Set.union live (next()) else live
                    | _ ->
                        let mutable live = Set.empty
                        while i < results.Count do live <- Set.union live (next())
                        live
                results.RemoveRange(first, results.Count - first)
                results.Add vars
                // A concurrent optimizer may publish or clear the table. Child
                // results on our own stack remain valid in either case.
                cache.AddOrUpdate(node, vars)
        results.[0]

let private freeVars expr = cachedVars true freeVarsCache expr
let private modifiedVars expr = cachedVars false writesCache expr

let private isPure expr =
    let work = Collections.Generic.Stack<HL.Expr>()
    work.Push expr
    let mutable pure = true
    while pure && work.Count <> 0 do
        match work.Pop() with
        | HL.Lit _ | HL.Var _ | HL.Lambda _ -> ()
        | HL.Op(_, args) | HL.JsOp(_, args) | Ops.FSharpOp(_, args) | HL.Intrinsic(_, args) ->
            for arg in List.rev args do work.Push arg
        | HL.Load(_, _, p) -> work.Push p
        | _ -> pure <- false
    pure

let private hlInlineMaxNodes () =
    match Int32.TryParse(Environment.GetEnvironmentVariable("JS_HL_INLINE_MAX_NODES")) with
    | true, n when n > 0 -> n
    | _ -> 32

let private hlInlineSingleUseMaxNodes multiMaxNodes =
    match Int32.TryParse(Environment.GetEnvironmentVariable("JS_HL_INLINE_SINGLE_USE_MAX_NODES")) with
    | true, n when n > 0 -> n
    | _ ->
        match Int32.TryParse(Environment.GetEnvironmentVariable("JS_HL_INLINE_MAX_NODES")) with
        | true, n when n > 0 -> n
        | _ -> max multiMaxNodes 256

let private removeMany (names: Ident.Ident list) (subst: Map<Ident.Ident, 'T>) =
    names |> List.fold (fun acc name -> Map.remove name acc) subst

// Stop before inspecting the rest of an ineligible candidate. The configurable
// limit bounds inlining cost, not the stack of any of the other analyses.
let private fitsNodeBudget limit expr =
    let work = Collections.Generic.Stack<HL.Expr>()
    work.Push expr
    let mutable remaining = limit
    while remaining > 0 && work.Count <> 0 do
        let node = work.Pop()
        remaining <- remaining - 1
        HL.pushChildrenReverse work.Push node
    work.Count = 0

let private hasHeavyControl expr =
    let work = Collections.Generic.Stack<HL.Expr>()
    work.Push expr
    let mutable found = false
    while not found && work.Count <> 0 do
        match work.Pop() with
        | HL.Loop _ | HL.Block _ | HL.LetRec _ | HL.Lambda _ | HL.Throw _
        | HL.Try _ | HL.Return _ | HL.Break _ | HL.Continue _ -> found <- true
        | e -> HL.pushChildrenReverse work.Push e
    found

let private boundVars expr =
    let work = Collections.Generic.Stack<HL.Expr>()
    let mutable names = Set.empty
    let add p = names <- Set.add p names
    let params ps rest = List.iter add (HL.Params.all ps); Option.iter add rest
    work.Push expr
    while work.Count <> 0 do
        let e = work.Pop()
        match e with
        | HL.Let(ns, _, _) -> List.iter add ns
        | HL.LetRec(defs, _) ->
            for name, ps, rest, _ in defs do add name; params ps rest
        | HL.Lambda(ps, rest, _) -> params ps rest
        | HL.Try(_, catches, _) ->
            for _, ns, _ in catches do List.iter add ns
        | _ -> ()
        HL.pushChildrenReverse work.Push e
    names

// Structural equality on Expr follows the native call stack. Compare only
// non-expression fields here; the two worklists compare the ordered children.
let private exprEqual a b =
    let rec sameList f xs ys =
        match xs, ys with
        | x :: xt, y :: yt when f x y -> sameList f xt yt
        | [], [] -> true
        | _ -> false
    let sameParams (p: HL.Params) (q: HL.Params) = p.This = q.This && sameList (=) p.Args q.Args
    let sameHead a b =
        match a, b with
        | HL.Lit x, HL.Lit y -> x = y
        | HL.Var x, HL.Var y -> x = y
        | HL.Continue x, HL.Continue y -> x = y
        | HL.Let(x, _, _), HL.Let(y, _, _) -> sameList (=) x y
        | HL.Set(x, _), HL.Set(y, _) -> x = y
        | HL.LetRec(xs, _), HL.LetRec(ys, _) ->
            sameList (fun (x, ps, rest, _) (y, qs, other, _) -> x = y && sameParams ps qs && rest = other) xs ys
        | HL.Lambda(p, r, _), HL.Lambda(q, s, _) -> sameParams p q && r = s
        | HL.Seq _, HL.Seq _ | HL.IfTaggedBool _, HL.IfTaggedBool _ | HL.IfRawBool _, HL.IfRawBool _
        | HL.Loop _, HL.Loop _ | HL.Block _, HL.Block _ | HL.Return _, HL.Return _
        | HL.JsPropGetDyn _, HL.JsPropGetDyn _ | HL.JsPropSetDyn _, HL.JsPropSetDyn _
        | HL.JsNewArray _, HL.JsNewArray _ | HL.RuntimeCall _, HL.RuntimeCall _
        | HL.PlainClosureCall _, HL.PlainClosureCall _ | HL.WasmCall _, HL.WasmCall _ | HL.JsCall _, HL.JsCall _ -> true
        | HL.Break(x, _), HL.Break(y, _) | HL.Throw(x, _), HL.Throw(y, _) -> x = y
        | HL.Op(x, _), HL.Op(y, _) -> x = y
        | HL.JsOp(x, _), HL.JsOp(y, _) -> x = y
        | HL.SemanticBuiltin(x, _), HL.SemanticBuiltin(y, _) -> x = y
        | HL.Intrinsic(x, _), HL.Intrinsic(y, _) -> x = y
        | HL.Load(w, k, _), HL.Load(v, l, _) -> w = v && k = l
        | HL.Store(w, _, _), HL.Store(v, _, _) -> w = v
        | HL.JsPropGet(_, x), HL.JsPropGet(_, y) | HL.JsPropSet(_, x, _), HL.JsPropSet(_, y, _) -> x = y
        | HL.ICGet(_, x, h), HL.ICGet(_, y, k) -> x = y && h = k
        | HL.Try(_, xs, c), HL.Try(_, ys, d) ->
            c.IsSome = d.IsSome && sameList (fun (x, ns, _) (y, ms, _) -> x = y && sameList (=) ns ms) xs ys
        | _ -> false
    let left, right = Collections.Generic.Stack<HL.Expr>(), Collections.Generic.Stack<HL.Expr>()
    left.Push a; right.Push b
    let mutable equal = true
    while equal && left.Count <> 0 do
        let x, y = left.Pop(), right.Pop()
        equal <- sameHead x y
        if equal then
            HL.pushChildrenReverse left.Push x
            HL.pushChildrenReverse right.Push y
            equal <- left.Count = right.Count
    equal

let private isSimpleInlineArg =
    function
    | HL.Lit _ | HL.Var _ -> true
    | _ -> false

/// Functions a front end needs to stay out of line (default: none). The F# front end keeps its
/// [<NoAlloc>] functions here: their bodies are checked as functions of their own (IrVerify
/// noAllocationPass by label), and an inlined copy would move the body into an unchecked caller.
let mutable keepOutOfLine : Ident.Ident -> bool = fun _ -> false

/// Functions a front end requires kept alive even when unreferenced by the entry body
/// (e.g. `[<NoAllocSysV>]` shared-library exports).
let mutable keepLive : Ident.Ident -> bool = fun _ -> false

let private inlineCandidate maxNodes (name: Ident.Ident) (ps: Ident.Ident list) (rest: Ident.Ident option) (body: HL.Expr) =
    not (keepOutOfLine name)
    && rest.IsNone
    && fitsNodeBudget maxNodes body
    && not (hasHeavyControl body)
    && Set.isEmpty (Set.intersect (modifiedVars body) (Set.ofList ps))
    && not (Set.contains name (freeVars body))

let private traceTiming () =
    match Environment.GetEnvironmentVariable("JS_HL_OPT_TIMING") with
    | "1" | "true" | "TRUE" -> true
    | _ -> false

type private RewriteStep = Visit | Keep | Finish | ChooseBranch

// A finish frame remembers the slice of transformed children in forward
// order. Scoped passes can keep a shadowed child without entering it. The
// simplifier alone decides which arms to visit *after* optimizing a condition:
// optimizing an unreachable arm can allocate names or evaluate a bad literal op.
let private rewrite chooseBranches skipScope schedule finish initial expr =
    let work = Collections.Generic.Stack<struct (RewriteStep * 'scope * HL.Expr * int * int64 * int64)>()
    let results = ResizeArray<HL.Expr>()
    let mutable revision = 0L
    let visit scope e = work.Push(struct (Visit, scope, e, 0, 0L, 0L))
    let keep e = work.Push(struct (Keep, initial, e, 0, 0L, 0L))
    visit initial expr
    while work.Count <> 0 do
        let struct (step, scope, node, first, before, started) = work.Pop()
        match step with
        | Keep -> results.Add node
        | Visit when skipScope scope -> results.Add node
        | Visit ->
            match node with
            | HL.IfTaggedBool(c, _, _) | HL.IfRawBool(c, _, _) when chooseBranches ->
                work.Push(struct (ChooseBranch, scope, node, results.Count, revision, 0L))
                visit scope c
            | _ ->
                let started =
                    match node with
                    | HL.LetRec(defs, _) when chooseBranches && traceTiming() && defs.Length >= 100 -> Diagnostics.Stopwatch.GetTimestamp()
                    | _ -> 0L
                work.Push(struct (Finish, scope, node, results.Count, revision, started))
                schedule visit keep scope node
        | ChooseBranch ->
            let raw, yes, no =
                match node with
                | HL.IfRawBool(_, t, f) -> true, t, f
                | HL.IfTaggedBool(_, t, f) -> false, t, f
                | _ -> invalidOp "expected conditional"
            let choice =
                match results.[first] with
                | HL.Lit(HL.LBool b) -> Some b
                | HL.Lit(HL.LInt n) -> if raw then tryRawBoolOfInt n else tryJsBoolOfInt n
                | _ -> None
            match choice with
            | Some b ->
                revision <- revision + 1L
                results.RemoveAt first
                visit scope (if b then yes else no)
            | None ->
                work.Push(struct (Finish, scope, node, first, before, 0L))
                visit scope no; visit scope yes
        | Finish ->
            let rebuilt =
                if revision = before then node
                else
                    let mutable i = first
                    HL.mapImmediate (fun _ -> let e = results.[i] in i <- i + 1; e) node
            if started <> 0L then
                match node with
                | HL.LetRec(defs, _) ->
                    eprintfn "[hl-opt-letrec-timing] bindings=%d phase=children ms=%d" defs.Length (int64 (Diagnostics.Stopwatch.GetElapsedTime(started).TotalMilliseconds))
                | _ -> ()
            let result = finish scope node rebuilt
            if not (obj.ReferenceEquals(rebuilt, result)) then revision <- revision + 1L
            results.RemoveRange(first, results.Count - first)
            results.Add result
    results.[0]

let private defaultChildren visit _ scope e = HL.pushChildrenReverse (visit scope) e
let private postorder chooseBranches finish expr =
    rewrite chooseBranches (fun () -> false) defaultChildren (fun () -> finish) () expr

let private substitute (subst: Map<Ident.Ident, HL.Expr>) expr =
    let withoutParams ps rest env =
        let env = removeMany (HL.Params.all ps) env
        match rest with Some r -> Map.remove r env | None -> env
    let children visit keep env node =
        match node with
        | HL.Let(ns, value, body) -> visit (removeMany ns env) body; visit env value
        | HL.LetRec(defs, body) ->
            let outer = List.fold (fun s (name, _, _, _) -> Map.remove name s) env defs
            visit outer body
            for _, ps, rest, b in List.rev defs do visit (withoutParams ps rest outer) b
        | HL.Lambda(ps, rest, b) -> visit (withoutParams ps rest env) b
        | HL.Try(b, catches, catchAll) ->
            Option.iter (visit env) catchAll
            for _, ns, h in List.rev catches do visit (removeMany ns env) h
            visit env b
        | e -> defaultChildren visit keep env e
    let finish env _ node =
        match node with
        | HL.Var v -> Map.tryFind v env |> Option.defaultValue node
        | _ -> node
    rewrite false Map.isEmpty children finish subst expr

let mutable private inlineArgCounter = 0

let private inlineArgTemp (param: Ident.Ident) =
    let n = Threading.Interlocked.Increment(&inlineArgCounter)
    let id = Ident.src (sprintf "__inline_arg_%s_%d" (Ident.name param) n)
    match Ident.kind param with
    | ValueSome k -> Ident.withKind k id
    | ValueNone -> id

let private inlineCalls (candidates: Map<Ident.Ident, Ident.Ident list * HL.Expr>) expr =
    let finish original node =
        match original, node with
        | HL.RuntimeCall(HL.Var name, _), HL.RuntimeCall(_, args)
        | HL.PlainClosureCall(HL.Var name, _), HL.PlainClosureCall(_, args)
        | HL.WasmCall(HL.Var name, _), HL.WasmCall(_, args) ->
            match Map.tryFind name candidates with
            | Some(ps, body) when ps.Length = args.Length ->
                let mutable lastNonSimple = -1
                let mutable idx = 0
                for arg in args do
                    if not (isSimpleInlineArg arg) then lastNonSimple <- idx
                    idx <- idx + 1
                let bodyBound = boundVars body
                let bodyWrites = modifiedVars body
                if lastNonSimple < 0 then
                    let argFree = List.fold (fun acc arg -> Set.union acc (freeVars arg)) Set.empty args
                    if Set.isEmpty (Set.intersect argFree bodyBound) then
                        let bindings = ResizeArray<Ident.Ident * HL.Expr>()
                        let subst =
                            List.map2 (fun p arg ->
                                match arg with
                                | HL.Var v when Set.contains v bodyWrites ->
                                    let tmp = inlineArgTemp p
                                    bindings.Add(tmp, arg)
                                    p, HL.Var tmp
                                | _ -> p, arg) ps args
                            |> Map.ofList
                        let inlined = substitute subst body
                        Seq.foldBack (fun (tmp, value) acc -> HL.Let([tmp], value, acc)) bindings inlined
                    else node
                else
                    // Bind non-trivial arguments (and any variable evaluated before one,
                    // or colliding with body binders/writes) in exact left-to-right order.
                    let bindings = ResizeArray<Ident.Ident * HL.Expr>()
                    let subst =
                        List.mapi2 (fun i p arg ->
                            match arg with
                            | HL.Lit _ -> p, arg
                            | HL.Var v when i > lastNonSimple && not (Set.contains v bodyBound) && not (Set.contains v bodyWrites) ->
                                p, arg
                            | _ ->
                                let tmp = inlineArgTemp p
                                bindings.Add(tmp, arg)
                                p, HL.Var tmp) ps args
                        |> Map.ofList
                    let inlined = substitute subst body
                    Seq.foldBack (fun (tmp, value) acc -> HL.Let([tmp], value, acc)) bindings inlined
            | _ -> node
        | _, HL.Loop b ->
            match compactShortCircuitAndLoopBody b with Some body -> HL.Loop body | None -> node
        | _ -> node
    postorder false finish expr

type private UseScanFrame =
    | ScanExpr of HL.Expr
    | PushShadow of Ident.Ident list
    | PopShadow of Ident.Ident list

let private countLetRecDirectUses (bindings: (Ident.Ident * HL.Params * Ident.Ident option * HL.Expr) list) (body: HL.Expr) =
    let arityMap = Collections.Generic.Dictionary<Ident.Ident, int>()
    for name, ps, rest, _ in bindings do
        arityMap.[name] <- if rest.IsNone then (HL.Params.all ps).Length else -1
    let callCounts = Collections.Generic.Dictionary<Ident.Ident, int>()
    let escaped = Collections.Generic.HashSet<Ident.Ident>()
    let shadows = Collections.Generic.Dictionary<Ident.Ident, int>()
    let isShadowed v =
        match shadows.TryGetValue v with
        | true, count -> count > 0
        | false, _ -> false
    let pushShadow names =
        for v in names do
            if arityMap.ContainsKey v then
                let prev = match shadows.TryGetValue v with true, c -> c | false, _ -> 0
                shadows.[v] <- prev + 1
    let popShadow names =
        for v in names do
            if arityMap.ContainsKey v then
                let prev = shadows.[v]
                if prev <= 1 then shadows.Remove v |> ignore else shadows.[v] <- prev - 1
    let paramList (ps: HL.Params) (rest: Ident.Ident option) =
        match rest with
        | Some r -> r :: HL.Params.all ps
        | None -> HL.Params.all ps
    let work = Collections.Generic.Stack<UseScanFrame>()
    let scanRoot root =
        work.Push(ScanExpr root)
        while work.Count <> 0 do
            match work.Pop() with
            | PushShadow names -> pushShadow names
            | PopShadow names -> popShadow names
            | ScanExpr expr ->
                match expr with
                | HL.RuntimeCall(HL.Var name, args)
                | HL.PlainClosureCall(HL.Var name, args)
                | HL.WasmCall(HL.Var name, args) when arityMap.ContainsKey name && not (isShadowed name) ->
                    let expected = arityMap.[name]
                    if expected >= 0 && args.Length = expected then
                        let prev = match callCounts.TryGetValue name with true, c -> c | false, _ -> 0
                        callCounts.[name] <- prev + 1
                    else
                        escaped.Add name |> ignore
                    for arg in List.rev args do work.Push(ScanExpr arg)
                | HL.Var v when arityMap.ContainsKey v && not (isShadowed v) ->
                    escaped.Add v |> ignore
                | HL.Set(v, value) ->
                    if arityMap.ContainsKey v && not (isShadowed v) then escaped.Add v |> ignore
                    work.Push(ScanExpr value)
                | HL.Let(ns, value, letBody) ->
                    work.Push(PopShadow ns)
                    work.Push(ScanExpr letBody)
                    work.Push(PushShadow ns)
                    work.Push(ScanExpr value)
                | HL.Lambda(ps, rest, lambdaBody) ->
                    let bound = paramList ps rest
                    work.Push(PopShadow bound)
                    work.Push(ScanExpr lambdaBody)
                    work.Push(PushShadow bound)
                | HL.LetRec(defs, recBody) ->
                    let recNames = defs |> List.map (fun (n, _, _, _) -> n)
                    work.Push(PopShadow recNames)
                    work.Push(ScanExpr recBody)
                    for _, ps, rest, defBody in List.rev defs do
                        let pbound = paramList ps rest
                        work.Push(PopShadow pbound)
                        work.Push(ScanExpr defBody)
                        work.Push(PushShadow pbound)
                    work.Push(PushShadow recNames)
                | HL.Try(tryBody, catches, catchAll) ->
                    Option.iter (fun h -> work.Push(ScanExpr h)) catchAll
                    for _, ns, handler in List.rev catches do
                        work.Push(PopShadow ns)
                        work.Push(ScanExpr handler)
                        work.Push(PushShadow ns)
                    work.Push(ScanExpr tryBody)
                | e ->
                    HL.pushChildrenReverse (fun c -> work.Push(ScanExpr c)) e
    scanRoot body
    for _, ps, rest, fnBody in bindings do
        let pbound = paramList ps rest
        pushShadow pbound
        scanRoot fnBody
        popShadow pbound
    callCounts, escaped

let private pruneUnreferencedLetRec bindings body =
    let names = bindings |> List.map (fun (name, _, _, _) -> name) |> Set.ofList
    let refsOfBinding (_, ps, rest, b) =
        let bound =
            Set.ofList (HL.Params.all ps)
            |> fun s -> rest |> Option.map (fun r -> Set.add r s) |> Option.defaultValue s
        Set.intersect names (Set.difference (freeVars b) bound)
    let refMap =
        bindings
        |> List.map (fun (name, ps, rest, b as binding) -> name, refsOfBinding binding)
        |> Map.ofList
    let rec close seen work =
        match work with
        | [] -> seen
        | name :: rest when Set.contains name seen -> close seen rest
        | name :: rest ->
            let next = Map.tryFind name refMap |> Option.defaultValue Set.empty |> Set.toList
            close (Set.add name seen) (next @ rest)
    let roots =
        Set.union (Set.intersect names (freeVars body)) (names |> Set.filter keepLive)
        |> Set.toList
    let live = close Set.empty roots
    bindings |> List.filter (fun (name, _, _, _) -> Set.contains name live)

let private lowerCaseLiteralTestsEnabled () =
    match Environment.GetEnvironmentVariable("JS_HL_LOWERCASE_LITERAL_TESTS") with
    | "1" | "true" | "TRUE" -> true
    | _ -> false

let private rewriteLowercaseLiteralTests lowered source expr =
    let aliasIsImmutable alias body = not (Set.contains alias (modifiedVars body))
    let children visit keep target node =
        let shadowed ns body = if List.contains target ns then keep body else visit target body
        let paramShadows ps rest = List.contains target (HL.Params.all ps) || rest = Some target
        match node with
        | HL.Let([alias], (HL.Var v as value), body) when v = target && aliasIsImmutable alias body ->
            visit alias body; keep value
        | HL.Let(ns, value, body) -> shadowed ns body; visit target value
        | HL.LetRec(defs, body) ->
            if List.exists (fun (n, _, _, _) -> n = target) defs then keep body else visit target body
            for n, ps, rest, b in List.rev defs do
                if n = target || paramShadows ps rest then keep b else visit target b
        | HL.Lambda(ps, rest, b) -> if paramShadows ps rest then keep b else visit target b
        | HL.Try(b, catches, catchAll) ->
            Option.iter (visit target) catchAll
            for _, ns, h in List.rev catches do shadowed ns h
            visit target b
        | e -> defaultChildren visit keep target e
    let finish target original node =
        match original, node with
        | HL.Let([alias], HL.Var v, oldBody), HL.Let(_, _, body)
            when v = target && aliasIsImmutable alias oldBody && not (Set.contains alias (freeVars body)) -> body
        | _, HL.SemanticBuiltin(builtin, HL.Var v :: rest) when v = target ->
            match StringOps.tryLiteralTestBuiltin builtin |> Option.bind StringOps.lowercaseLiteralTestBuiltinRef with
            | Some replacement -> HL.SemanticBuiltin(replacement, source :: rest)
            | None -> node
        | _ -> node
    rewrite false (fun _ -> false) children finish lowered expr

let private maxOptimizePasses () =
    match Int32.TryParse(Environment.GetEnvironmentVariable("JS_HL_OPT_MAX_PASSES")) with
    | true, n when n > 0 -> n
    | _ ->
        match Environment.GetEnvironmentVariable("JS_FSHARP_FAST_ITERATION") with
        | "1" | "true" | "TRUE" -> 1
        | _ -> 4

let private simplify _ expr =
    match expr with
    | HL.Let(names, value', body') ->
        let expr' =
            match names, value' with
            | [lowered], value' when
                (match tryBuiltinRefCall value' with
                 | Some(lowerBuiltin, [source]) ->
                     StringOps.tryCaseConversionBuiltin lowerBuiltin = Some StringOps.FSharpStringToLower
                     && lowerCaseLiteralTestsEnabled()
                     && not (Set.contains lowered (modifiedVars body'))
                 | _ -> false) ->
                let lowerBuiltin, source =
                    match tryBuiltinRefCall value' with
                    | Some(builtin, [source]) -> builtin, source
                    | _ -> failwith "unreachable"
                let sourceForTests, wrapSource =
                    if isSimpleInlineArg source then
                        source, id
                    else
                        let sourceId = Ident.gen (Ident.name lowered + "_source")
                        HL.Var sourceId, fun result -> HL.Let([sourceId], source, result)
                let rewrittenBody = rewriteLowercaseLiteralTests lowered sourceForTests body'
                if exprEqual rewrittenBody body' then
                    expr
                else
                    let lowerLive = Set.contains lowered (freeVars rewrittenBody)
                    if lowerLive then
                        wrapSource (HL.Let(names, HL.SemanticBuiltin(lowerBuiltin, [sourceForTests]), rewrittenBody))
                    else
                        wrapSource rewrittenBody
            | _ ->
                expr
        match expr' with
        | HL.Let(names', value'', body'') ->
            let live = freeVars body''
            if List.forall (fun n -> not (Set.contains n live)) names' && isPure value'' then
                body''
            else
                expr'
        | _ ->
            expr'
    | HL.LetRec(bindings, body) ->
        let timing = traceTiming() && bindings.Length >= 100
        let timed label f =
            if timing then
                let sw = Diagnostics.Stopwatch.StartNew()
                let result = f()
                sw.Stop()
                eprintfn "[hl-opt-letrec-timing] bindings=%d phase=%s ms=%d" bindings.Length label sw.ElapsedMilliseconds
                result
            else
                f()
        let liveBindings =
            timed "prune-before" (fun () -> pruneUnreferencedLetRec bindings body)
        let maxNodes = hlInlineMaxNodes()
        let singleUseMaxNodes = hlInlineSingleUseMaxNodes maxNodes
        let candidates =
            timed "inline-candidates" (fun () ->
                let callCounts, escaped = countLetRecDirectUses liveBindings body
                liveBindings
                |> List.choose (fun (name, ps, rest, fnBody) ->
                    // Inlining binds parameters positionally (receiver first), which is
                    // how every HighLang call supplies its arguments.
                    let positional = HL.Params.all ps
                    let isSingleUse =
                        not (escaped.Contains name)
                        && (match callCounts.TryGetValue name with true, c -> c <= 1 | false, _ -> true)
                    let budget = if isSingleUse then singleUseMaxNodes else maxNodes
                    if inlineCandidate budget name positional rest fnBody then Some(name, (positional, fnBody))
                    else None)
                |> Map.ofList)
        let bindings'' =
            timed "inline-bindings" (fun () ->
                if candidates.IsEmpty then liveBindings
                else liveBindings |> List.map (fun (name, ps, rest, fnBody) -> name, ps, rest, inlineCalls candidates fnBody))
        let body'' =
            timed "inline-body" (fun () ->
                if candidates.IsEmpty then body
                else inlineCalls candidates body)
        let pruned =
            timed "prune" (fun () -> pruneUnreferencedLetRec bindings'' body'')
        HL.LetRec(pruned, body'')
    | HL.Seq(a, b) ->
        if isNoop a then b
        elif isNoop b && isPure a then a
        else expr
    | HL.Loop b ->
        match compactShortCircuitAndLoopBody b with Some body -> HL.Loop body | None -> expr
    | HL.Op(op, args') ->
        let litArgs =
            args'
            |> List.map (function HL.Lit(HL.LInt n) -> Some n | _ -> None)
        if List.forall Option.isSome litArgs then
            let nums = litArgs |> List.map Option.get
            match evalOp op nums with
            | Some n -> HL.Lit(HL.LInt n)
            | None -> expr
        else
            match op, args' with
            | IAdd W64, [x; HL.Lit(HL.LInt 0L)]
            | IAdd W64, [HL.Lit(HL.LInt 0L); x]
            | ISub W64, [x; HL.Lit(HL.LInt 0L)] -> x
            | IAdd W64, [x; HL.Op(ISub W64, [y; z])]
            | IAdd W64, [HL.Op(ISub W64, [y; z]); x] when exprEqual x z && isPure x -> y
            | ISub W64, [HL.Op(IAdd W64, [x; y]); z]
            | ISub W64, [HL.Op(IAdd W64, [y; x]); z] when exprEqual x z && isPure x -> y
            | IMul W64, [x; HL.Lit(HL.LInt 1L)]
            | IMul W64, [HL.Lit(HL.LInt 1L); x] -> x
            | _ -> expr
    | _ -> expr

let private optimizeExprPass expr = postorder true simplify expr

// ============================================================================
// Evaluation order of operands
//
// F# evaluates the operands of an operator, the arguments of a call and the
// fields of a constructor left to right. The HighLang -> Core conversion keeps
// that order only among operands of the same kind: an operand that needs
// statements (a `let`, an assignment, a sequence, anything with control flow)
// has those statements emitted BEFORE the node, while an operand that is an
// expression (a call, a field load) is evaluated AT the node - so in
//
//     (int (r.U16()) <<< 8) ||| (let b = data.[p] in p <- p + 1; b)
//
// the right operand's read-and-advance ran before the left operand's call, and
// a big-endian reader assembled its bytes in the wrong order. The second shape
// is what inlining a small method into an operand position produces.
//
// This pass restores the order: wherever an operand needs statements, every
// operand to its left that is not a literal (or a variable nothing to its right
// assigns) is bound to a temporary first, in order.
// ============================================================================

let mutable private orderCounter = 0

let private orderTemp () =
    orderCounter <- orderCounter + 1
    Ident.src (sprintf "__ordered_operand_%d" orderCounter)

/// Bind only operands evaluated before the last statement-bearing operand.
/// A variable needs saving iff the last write to it in this prefix is to its
/// right. Compute those positions once instead of rescanning each suffix.
let private sequenceOperands needsStatements (writes: HL.Expr -> Set<Ident.Ident>) (operands: HL.Expr list) =
    let mutable last = -1
    let mutable firstVar = Int32.MaxValue
    let mutable i = 0
    for operand in operands do
        if needsStatements operand then last <- i
        match operand with HL.Var _ when i < firstVar -> firstVar <- i | _ -> ()
        i <- i + 1
    if last <= 0 then operands, id
    else
        let lastWrite = Collections.Generic.Dictionary<Ident.Ident, int>()
        if firstVar < last then
            i <- 0
            for operand in operands do
                if firstVar < i && i <= last && needsStatements operand then
                    for v in writes operand do lastWrite.[v] <- i
                i <- i + 1
        let binds = ResizeArray<Ident.Ident * HL.Expr>()
        let ordered =
            operands |> List.mapi (fun index operand ->
                let save =
                    index < last &&
                        match operand with
                        | HL.Lit _ -> false
                        | HL.Var v ->
                            match lastWrite.TryGetValue v with true, pos -> pos > index | _ -> false
                        | _ -> true
                if not save then operand
                else
                    let temp = orderTemp ()
                    binds.Add(temp, operand)
                    HL.Var temp)
        if binds.Count = 0 then operands, id
        else ordered, (fun node -> Seq.foldBack (fun (temp, value) acc -> HL.Let([temp], value, acc)) binds node)

let private orderOperands expr =
    // Every operand is already ordered when its parent is finished. Record its
    // simplicity then, so a chain of nested pure ops is inspected only once.
    let nonSimple = Collections.Generic.HashSet<HL.Expr>(HashIdentity.Reference)
    let writes = cachedVars false (ConditionalWeakTable<HL.Expr, Set<Ident.Ident>>())
    let finish _ expr =
        let node operands rebuild =
            let ordered, wrap = sequenceOperands nonSimple.Contains writes operands
            if obj.ReferenceEquals(operands, ordered) then expr else wrap (rebuild ordered)
        let result =
            match expr with
            | HL.Break(d, values) -> node values (fun xs -> HL.Break(d, xs))
            | HL.Return values -> node values HL.Return
            | HL.Op(op, args) -> node args (fun args' -> HL.Op(op, args'))
            | HL.JsOp(op, args) -> node args (fun args' -> HL.JsOp(op, args'))
            | HL.Store(w, ptr, value) -> node [ ptr; value ] (function [ p; v ] -> HL.Store(w, p, v) | _ -> expr)
            | HL.JsPropSet(obj, prop, value) -> node [ obj; value ] (function [ o; v ] -> HL.JsPropSet(o, prop, v) | _ -> expr)
            | HL.JsPropGetDyn(obj, key) -> node [ obj; key ] (function [ o; k ] -> HL.JsPropGetDyn(o, k) | _ -> expr)
            | HL.JsPropSetDyn(obj, key, value) ->
                node [ obj; key; value ] (function [ o; k; v ] -> HL.JsPropSetDyn(o, k, v) | _ -> expr)
            | HL.JsNewArray elems -> node elems HL.JsNewArray
            | HL.RuntimeCall(func, args) -> node (func :: args) (function f :: rest -> HL.RuntimeCall(f, rest) | [] -> expr)
            | HL.JsCall(func, args) -> node (func :: args) (function f :: rest -> HL.JsCall(f, rest) | [] -> expr)
            | HL.PlainClosureCall(func, args) -> node (func :: args) (function f :: rest -> HL.PlainClosureCall(f, rest) | [] -> expr)
            | HL.WasmCall(func, args) -> node (func :: args) (function f :: rest -> HL.WasmCall(f, rest) | [] -> expr)
            | HL.SemanticBuiltin(builtin, args) -> node args (fun args' -> HL.SemanticBuiltin(builtin, args'))
            | HL.Intrinsic(intrinsic, args) -> node args (fun args' -> HL.Intrinsic(intrinsic, args'))
            | HL.Throw(tag, payload) -> node payload (fun payload' -> HL.Throw(tag, payload'))
            | _ -> expr
        let mutable simple = HLToCore.isSimpleNode result
        if simple && nonSimple.Count <> 0 then HL.pushChildrenReverse (fun c -> if nonSimple.Contains c then simple <- false) result
        if not simple then nonSimple.Add result |> ignore
        result
    postorder false finish expr

let optimizeExpr expr =
    try
        expr
        |> requireOptimizerSemantics "HighLangOptimize input"
        |> optimizeExprPass
        |> requireOptimizerSemantics "HighLangOptimize output"
    finally
        // Weak keys do not bound the table's backing storage or analyses of IR
        // still retained by callers. Memoization is needed only during a pass.
        // Clear is thread-safe; concurrent passes may lose hits, never results.
        freeVarsCache.Clear()
        writesCache.Clear()

let optimizeModule (m: HL.Module) : HL.Module =
    let timing = traceTiming()
    let maxPasses = maxOptimizePasses()
    let rec fixedPoint remaining current =
        if remaining <= 0 then
            current
        else
            let pass = maxPasses - remaining + 1
            let swOptimize = Diagnostics.Stopwatch.StartNew()
            let next = optimizeExpr current
            swOptimize.Stop()
            let swCompare = Diagnostics.Stopwatch.StartNew()
            let unchanged = exprEqual next current
            swCompare.Stop()
            if timing then
                eprintfn
                    "[hl-opt-timing] pass=%d optimizeMs=%d compareMs=%d changed=%b"
                    pass
                    swOptimize.ElapsedMilliseconds
                    swCompare.ElapsedMilliseconds
                    (not unchanged)
            if unchanged then next else fixedPoint (remaining - 1) next
    // Operand order is restored once, on the optimizer's final output: inlining is what moves a
    // statement-shaped body into an operand position.
    { Main = orderOperands (fixedPoint maxPasses m.Main) }
