/// Wave 31F: Opt-in whole-program closed-world syntactic nested-CPS optimization passes.
///
/// Designed for F# closed-world compilation (`rbtc --whole-program` and `JS_CPS_WHOLE_PROGRAM=1`):
///   1. WP1 (`devirtualizeClosedWorld`):
///        - 0-capture `CpsLetMakeClosure` + `CpsAppInternalClosure` -> direct `CpsAppFun`
///        - Single-arm interface dispatch wrappers (`load tag -> cmp -> if/else throw`) -> direct call
///   2. WP2 (`specializeHigherOrderFunctions`):
///        - Specializes small higher-order functions on locally known closures (incl. capturing closures
///          cloned to env-free workers) or `CpsLetFuncAddr` targets, turning indirect calls into `CpsAppFun`.
///   3. WP3a (`unboxAggregateParamsCps`):
///        - Worker/wrapper unboxing of non-escaping tuple / tagged-DU / list / immutable-record params
///          when all call sites pass locally constructed aggregates.
///   4. WP3b (`unboxAggregateReturnsCps`):
///        - Unboxing of tuple (`2..5` elems) and tagged-DU (`Option`/`Result`/general DUs, `1..5` slots)
///          returns via caller stack out-buffer (`__stack_alloc_bytes` -> `Low.LetStackAlloc`), returning
///          slot 0 (tag or elem 0) in `rax` and storing slots `1..N-1` straight into the stack buffer with
///          zero safepoints between store/return and reload. Exact GC safety from `gc=<mask>`.
///   5. WP4a (`propagateWholeProgramConstants`):
///        - Propagates 0-arg constant-returning thunks directly to `CpsAppCont(kAfter, [CpsConst c])`.
///
/// All tree walks use explicit stacks and honor `keepLive` / `keepOutOfLine` so F#<->JS, OS exports,
/// `[<NoAlloc>]`, `[<NoPreempt>]`, and `[<SpinLock*>]` boundaries are strictly preserved.
module Js.IR.CpsWholeProgram

open System
open System.Collections.Generic
open Js.IR.Types
open Js.IR.Ident
open Js.IR.SemanticDomains
open Js.IR.CpsConvert

type WholeProgramStats = {
    Devirtualized: int64
    HofsSpecialized: int64
    ParamsUnboxed: int64
    ReturnsUnboxed: int64
    ConstantsPropagated: int64
}

let emptyStats =
    { Devirtualized = 0L
      HofsSpecialized = 0L
      ParamsUnboxed = 0L
      ReturnsUnboxed = 0L
      ConstantsPropagated = 0L }

let addStats (a: WholeProgramStats) (b: WholeProgramStats) : WholeProgramStats =
    { Devirtualized = a.Devirtualized + b.Devirtualized
      HofsSpecialized = a.HofsSpecialized + b.HofsSpecialized
      ParamsUnboxed = a.ParamsUnboxed + b.ParamsUnboxed
      ReturnsUnboxed = a.ReturnsUnboxed + b.ReturnsUnboxed
      ConstantsPropagated = a.ConstantsPropagated + b.ConstantsPropagated }

// ============================================================================
// Shared Explicit-Stack Helpers & Fresh Identifiers
// ============================================================================

let mutable private wpCounter = 0

let private freshWpIdent (prefix: string) (kind: ValueKind) : Ident =
    let n = System.Threading.Interlocked.Increment(&wpCounter)
    Ident.genStated (sprintf "__wp_%s_%d" prefix n) kind

let private freshWpUntyped (prefix: string) : Ident =
    let n = System.Threading.Interlocked.Increment(&wpCounter)
    Ident.gen (sprintf "__wp_%s_%d" prefix n)

let private identKindOr (fallback: ValueKind) (id: Ident) : ValueKind =
    match id.Kind with
    | ValueSome k -> k
    | ValueNone -> fallback

let private pushChildren (push: CpsExpr -> unit) (node: CpsExpr) =
    match node with
    | CpsLetVal (_, _, b) | CpsLetPrim (_, _, _, b) | CpsLetLoad (_, _, _, _, b)
    | CpsStore (_, _, _, b) | CpsLetAllocBox (_, _, b) | CpsLetLoadBox (_, _, b)
    | CpsStoreBox (_, _, b) | CpsLetMakeClosure (_, _, _, b) | CpsLetEnvGet (_, _, b)
    | CpsLetJsPropGet (_, _, _, b) | CpsJsPropSet (_, _, _, b)
    | CpsLetJsPropGetDyn (_, _, _, b) | CpsJsPropSetDyn (_, _, _, b)
    | CpsLetJsNewArray (_, _, b) | CpsLetFuncAddr (_, _, b) | CpsLetICGet (_, _, _, _, b)
    | CpsPushCatch (_, b) | CpsPopCatch b | CpsGuard (_, _, _, b) -> push b
    | CpsLetCont (_, _, _, cb, b) -> push b; push cb
    | CpsIfTaggedBool (_, t, f) | CpsIfRawBool (_, t, f) -> push f; push t
    | CpsTry (b, cs, ca) ->
        ca |> Option.iter push
        for _, _, h in List.rev cs do push h
        push b
    | CpsLetRec (fs, b) ->
        push b
        for f in List.rev fs do push f.Body
    | CpsAppFun _ | CpsAppFunIndirect _ | CpsAppJsFun _ | CpsAppJsFunIndirect _
    | CpsAppJsClosure _ | CpsAppInternalClosure _ | CpsAppCont _
    | CpsThrow _ | CpsTransfer _ | CpsHalt _ -> ()

let private rebuildNode (next: unit -> CpsExpr) (head: CpsExpr) : CpsExpr =
    match head with
    | CpsLetVal (v, rhs, _) -> CpsLetVal(v, rhs, next ())
    | CpsLetPrim (v, p, args, _) -> CpsLetPrim(v, p, args, next ())
    | CpsLetLoad (v, w, k, ptr, _) -> CpsLetLoad(v, w, k, ptr, next ())
    | CpsStore (w, ptr, v, _) -> CpsStore(w, ptr, v, next ())
    | CpsLetAllocBox (v, init, _) -> CpsLetAllocBox(v, init, next ())
    | CpsLetLoadBox (v, bx, _) -> CpsLetLoadBox(v, bx, next ())
    | CpsStoreBox (bx, v, _) -> CpsStoreBox(bx, v, next ())
    | CpsLetMakeClosure (v, fn, caps, _) -> CpsLetMakeClosure(v, fn, caps, next ())
    | CpsLetEnvGet (v, slot, _) -> CpsLetEnvGet(v, slot, next ())
    | CpsLetJsPropGet (v, o, prop, _) -> CpsLetJsPropGet(v, o, prop, next ())
    | CpsJsPropSet (o, prop, v, _) -> CpsJsPropSet(o, prop, v, next ())
    | CpsLetJsPropGetDyn (v, o, k, _) -> CpsLetJsPropGetDyn(v, o, k, next ())
    | CpsJsPropSetDyn (o, k, v, _) -> CpsJsPropSetDyn(o, k, v, next ())
    | CpsLetJsNewArray (v, es, _) -> CpsLetJsNewArray(v, es, next ())
    | CpsLetFuncAddr (v, fn, _) -> CpsLetFuncAddr(v, fn, next ())
    | CpsLetICGet (v, o, ph, addr, _) -> CpsLetICGet(v, o, ph, addr, next ())
    | CpsPushCatch (h, _) -> CpsPushCatch(h, next ())
    | CpsPopCatch _ -> CpsPopCatch(next ())
    | CpsGuard (c, sid, la, _) -> CpsGuard(c, sid, la, next ())
    | CpsLetCont (k, ps, kd, _, _) ->
        let cb = next ()
        let b = next ()
        CpsLetCont(k, ps, kd, cb, b)
    | CpsIfTaggedBool (c, _, _) ->
        let t = next ()
        let f = next ()
        CpsIfTaggedBool(c, t, f)
    | CpsIfRawBool (c, _, _) ->
        let t = next ()
        let f = next ()
        CpsIfRawBool(c, t, f)
    | CpsTry (_, cs, ca) ->
        let b = next ()
        let cs' = cs |> List.map (fun (tag, ps, _) -> tag, ps, next ())
        let ca' = ca |> Option.map (fun _ -> next ())
        CpsTry(b, cs', ca')
    | CpsLetRec (fs, _) ->
        let fs' = fs |> List.map (fun f -> { f with Body = next () })
        let b = next ()
        CpsLetRec(fs', b)
    | leaf -> leaf

/// Explicit-stack top-down rewrite; when `step` returns `Some replacement`, the replacement
/// node replaces `node` and traversal descends into `replacement`'s children (without re-running
/// `step` on `replacement` itself, preventing self-match loops while rewriting nested binders).
let private rewriteTopDown (step: CpsExpr -> CpsExpr option) (root: CpsExpr) : CpsExpr * bool =
    let work = Stack<struct (CpsExpr * int)>()
    let heads = Stack<CpsExpr>()
    let results = ResizeArray<CpsExpr>()
    let mutable changed = false
    let inline descend (n: CpsExpr) =
        match n with
        | CpsAppFun _ | CpsAppFunIndirect _ | CpsAppJsFun _ | CpsAppJsFunIndirect _
        | CpsAppJsClosure _ | CpsAppInternalClosure _ | CpsAppCont _
        | CpsThrow _ | CpsTransfer _ | CpsHalt _ ->
            results.Add n
        | _ ->
            let f0 = results.Count
            heads.Push n
            work.Push(struct (n, f0))
            // Push children in reverse so `results.[f0..]` matches `rebuildNode` order.
            match n with
            | CpsLetCont (_, _, _, cb, b) ->
                work.Push(struct (b, -1))
                work.Push(struct (cb, -1))
            | CpsIfTaggedBool (_, t, f) | CpsIfRawBool (_, t, f) ->
                work.Push(struct (f, -1))
                work.Push(struct (t, -1))
            | CpsTry (b, cs, ca) ->
                ca |> Option.iter (fun h -> work.Push(struct (h, -1)))
                for _, _, h in List.rev cs do work.Push(struct (h, -1))
                work.Push(struct (b, -1))
            | CpsLetRec (fs, b) ->
                work.Push(struct (b, -1))
                for f in List.rev fs do work.Push(struct (f.Body, -1))
            | _ ->
                pushChildren (fun ch -> work.Push(struct (ch, -1))) n
    work.Push(struct (root, -1))
    while work.Count > 0 do
        let struct (node, first) = work.Pop()
        if first < 0 then
            match step node with
            | Some repl ->
                changed <- true
                descend repl
            | None ->
                descend node
        else
            let head = heads.Pop()
            let mutable idx = first
            let next () =
                let c = results.[idx]
                idx <- idx + 1
                c
            let rebuilt = rebuildNode next head
            results.RemoveRange(first, results.Count - first)
            results.Add rebuilt
    if not changed then root, false else results.[0], true

let private countNodes (limit: int64) (root: CpsExpr) : int64 =
    let st = Stack<CpsExpr>()
    st.Push root
    let mutable n = 0L
    while st.Count > 0 && n <= limit do
        let cur = st.Pop()
        n <- n + 1L
        pushChildren st.Push cur
    n

let private iterVal (f: Ident -> unit) = function
    | CpsVar id -> f id
    | CpsConst _ -> ()

let private iterVals (f: Ident -> unit) (vs: CpsValue list) =
    for v in vs do iterVal f v

let private exprValueUses (f: Ident -> unit) (node: CpsExpr) =
    match node with
    | CpsLetVal (_, v, _) | CpsLetAllocBox (_, v, _) | CpsLetLoadBox (_, v, _)
    | CpsLetLoad (_, _, _, v, _) | CpsLetJsPropGet (_, v, _, _) | CpsLetICGet (_, v, _, _, _)
    | CpsIfRawBool (v, _, _) | CpsIfTaggedBool (v, _, _) | CpsHalt v -> iterVal f v
    | CpsStore (_, a, b, _) | CpsStoreBox (a, b, _) | CpsJsPropSet (a, _, b, _)
    | CpsLetJsPropGetDyn (_, a, b, _) -> iterVal f a; iterVal f b
    | CpsJsPropSetDyn (a, b, c, _) -> iterVal f a; iterVal f b; iterVal f c
    | CpsLetPrim (_, _, args, _) | CpsLetJsNewArray (_, args, _)
    | CpsLetMakeClosure (_, _, args, _) | CpsAppCont (_, args)
    | CpsThrow (_, args) | CpsTransfer (_, args)
    | CpsAppFun (_, args, _) | CpsAppJsFun (_, args, _) -> iterVals f args
    | CpsAppFunIndirect (a, args, _) | CpsAppJsFunIndirect (a, args, _)
    | CpsAppJsClosure (a, args, _) | CpsAppInternalClosure (a, args, _) ->
        iterVal f a; iterVals f args
    | CpsGuard (c, _, la, _) -> iterVal f c; iterVals f la
    | CpsLetEnvGet _ | CpsLetFuncAddr _ | CpsPushCatch _ | CpsPopCatch _
    | CpsLetCont _ | CpsTry _ | CpsLetRec _ -> ()

let private isPlainFun (f: CpsFunDef) =
    not f.Conv.HasThis && not f.Conv.HasEnv

let private hasDuplicateBinders (initial: Ident list) (root: CpsExpr) : bool =
    let seen = HashSet<Ident>()
    let mutable dup = false
    let note id = if not (seen.Add id) then dup <- true
    for p in initial do note p
    let st = Stack<CpsExpr>()
    st.Push root
    while not dup && st.Count > 0 do
        let node = st.Pop()
        match node with
        | CpsLetVal (v, _, _) | CpsLetPrim (v, _, _, _) | CpsLetLoad (v, _, _, _, _)
        | CpsLetAllocBox (v, _, _) | CpsLetLoadBox (v, _, _) | CpsLetMakeClosure (v, _, _, _)
        | CpsLetEnvGet (v, _, _) | CpsLetJsPropGet (v, _, _, _) | CpsLetJsPropGetDyn (v, _, _, _)
        | CpsLetJsNewArray (v, _, _) | CpsLetFuncAddr (v, _, _) | CpsLetICGet (v, _, _, _, _) ->
            note v
        | CpsLetCont (_, ps, _, _, _) ->
            for p in ps do note p
        | CpsTry (_, cs, _) ->
            for _, ps, _ in cs do
                for p in ps do note p
        | CpsLetRec (fs, _) ->
            for f in fs do
                note f.Name
                for p in f.Params do note p
        | _ -> ()
        pushChildren st.Push node
    dup

/// Freshness-preserving alpha clone for `CpsLetCont`/`CpsTry`/`CpsLetRec` with exact param substitution.
let private alphaCloneSafe (paramSubst: Map<Ident, Ident>) (root: CpsExpr) : CpsExpr =
    let vMap = Dictionary<Ident, Ident>()
    for KeyValue(k, v) in paramSubst do vMap.[k] <- v
    let kMap = Dictionary<Ident, Ident>()
    // Pre-scan for `CpsPushCatch` handler continuations defined inside `root`:
    // CpsEmit may place `CpsPushCatch(h, ...)` before `CpsLetCont(h, ...)` lexically.
    let pushCatchHandlers = HashSet<Ident>()
    let letContNames = HashSet<Ident>()
    let scanSt = Stack<CpsExpr>()
    scanSt.Push root
    while scanSt.Count > 0 do
        match scanSt.Pop() with
        | CpsPushCatch (h, b) ->
            pushCatchHandlers.Add h |> ignore
            scanSt.Push b
        | CpsLetCont (k, _, _, cb, b) ->
            letContNames.Add k |> ignore
            scanSt.Push b
            scanSt.Push cb
        | node -> pushChildren scanSt.Push node
    for h in pushCatchHandlers do
        if letContNames.Contains h && not (kMap.ContainsKey h) then
            kMap.[h] <- freshWpUntyped (Ident.name h)
    let substV = function
        | CpsVar id -> match vMap.TryGetValue id with true, r -> CpsVar r | false, _ -> CpsVar id
        | c -> c
    let substVs = List.map substV
    let substK k = match kMap.TryGetValue k with true, r -> r | false, _ -> k
    let freshV (v: Ident) =
        match v.Kind with
        | ValueSome k -> freshWpIdent (Ident.name v) k
        | ValueNone -> freshWpUntyped (Ident.name v)
    let bindV (v: Ident) =
        let v' = freshV v
        let prev = match vMap.TryGetValue v with true, p -> Some p | false, _ -> None
        vMap.[v] <- v'
        v', (v, prev)
    let bindVTo (v: Ident) (v': Ident) =
        let prev = match vMap.TryGetValue v with true, p -> Some p | false, _ -> None
        vMap.[v] <- v'
        (v, prev)
    let bindK (k: Ident) =
        let k' = freshWpUntyped (Ident.name k)
        let prev = match kMap.TryGetValue k with true, p -> Some p | false, _ -> None
        kMap.[k] <- k'
        k', (k, prev)
    let restoreV (v, prev) = match prev with Some p -> vMap.[v] <- p | None -> vMap.Remove v |> ignore
    let restoreK (k, prev) = match prev with Some p -> kMap.[k] <- p | None -> kMap.Remove k |> ignore
    let st = Stack<Choice<CpsExpr, int * CpsExpr, unit -> unit>>()
    let results = ResizeArray<CpsExpr>()
    let pushRestore fn = st.Push(Choice3Of3 fn)
    let pushExpr (e: CpsExpr) = st.Push(Choice1Of3 e)
    pushExpr root
    while st.Count > 0 do
        match st.Pop() with
        | Choice3Of3 restore -> restore ()
        | Choice2Of3 (f0, head) ->
            let mutable idx = f0
            let next () = let c = results.[idx] in idx <- idx + 1; c
            let rebuilt = rebuildNode next head
            results.RemoveRange(f0, results.Count - f0)
            results.Add rebuilt
        | Choice1Of3 node ->
            let f0 = results.Count
            match node with
            | CpsLetVal (v, rhs, b) ->
                let rhs' = substV rhs
                let v', undo = bindV v
                pushRestore (fun () -> restoreV undo)
                st.Push(Choice2Of3 (f0, CpsLetVal(v', rhs', b)))
                pushExpr b
            | CpsLetPrim (v, p, args, b) ->
                let args' = substVs args
                let v', undo = bindV v
                pushRestore (fun () -> restoreV undo)
                st.Push(Choice2Of3 (f0, CpsLetPrim(v', p, args', b)))
                pushExpr b
            | CpsLetLoad (v, w, k, ptr, b) ->
                let ptr' = substV ptr
                let v', undo = bindV v
                pushRestore (fun () -> restoreV undo)
                st.Push(Choice2Of3 (f0, CpsLetLoad(v', w, k, ptr', b)))
                pushExpr b
            | CpsStore (w, ptr, v, b) ->
                st.Push(Choice2Of3 (f0, CpsStore(w, substV ptr, substV v, b)))
                pushExpr b
            | CpsLetAllocBox (v, init, b) ->
                let init' = substV init
                let v', undo = bindV v
                pushRestore (fun () -> restoreV undo)
                st.Push(Choice2Of3 (f0, CpsLetAllocBox(v', init', b)))
                pushExpr b
            | CpsLetLoadBox (v, bx, b) ->
                let bx' = substV bx
                let v', undo = bindV v
                pushRestore (fun () -> restoreV undo)
                st.Push(Choice2Of3 (f0, CpsLetLoadBox(v', bx', b)))
                pushExpr b
            | CpsStoreBox (bx, v, b) ->
                st.Push(Choice2Of3 (f0, CpsStoreBox(substV bx, substV v, b)))
                pushExpr b
            | CpsLetMakeClosure (v, fn, caps, b) ->
                let caps' = substVs caps
                let fn' = match vMap.TryGetValue fn with true, r -> r | false, _ -> fn
                let v', undo = bindV v
                pushRestore (fun () -> restoreV undo)
                st.Push(Choice2Of3 (f0, CpsLetMakeClosure(v', fn', caps', b)))
                pushExpr b
            | CpsLetEnvGet (v, slot, b) ->
                let v', undo = bindV v
                pushRestore (fun () -> restoreV undo)
                st.Push(Choice2Of3 (f0, CpsLetEnvGet(v', slot, b)))
                pushExpr b
            | CpsLetJsPropGet (v, o, prop, b) ->
                let o' = substV o
                let v', undo = bindV v
                pushRestore (fun () -> restoreV undo)
                st.Push(Choice2Of3 (f0, CpsLetJsPropGet(v', o', prop, b)))
                pushExpr b
            | CpsJsPropSet (o, prop, v, b) ->
                st.Push(Choice2Of3 (f0, CpsJsPropSet(substV o, prop, substV v, b)))
                pushExpr b
            | CpsLetJsPropGetDyn (v, o, k, b) ->
                let o', k' = substV o, substV k
                let v', undo = bindV v
                pushRestore (fun () -> restoreV undo)
                st.Push(Choice2Of3 (f0, CpsLetJsPropGetDyn(v', o', k', b)))
                pushExpr b
            | CpsJsPropSetDyn (o, k, v, b) ->
                st.Push(Choice2Of3 (f0, CpsJsPropSetDyn(substV o, substV k, substV v, b)))
                pushExpr b
            | CpsLetJsNewArray (v, es, b) ->
                let es' = substVs es
                let v', undo = bindV v
                pushRestore (fun () -> restoreV undo)
                st.Push(Choice2Of3 (f0, CpsLetJsNewArray(v', es', b)))
                pushExpr b
            | CpsLetFuncAddr (v, fn, b) ->
                let fn' = match vMap.TryGetValue fn with true, r -> r | false, _ -> fn
                let v', undo = bindV v
                pushRestore (fun () -> restoreV undo)
                st.Push(Choice2Of3 (f0, CpsLetFuncAddr(v', fn', b)))
                pushExpr b
            | CpsLetICGet (v, o, ph, addr, b) ->
                let o' = substV o
                let v', undo = bindV v
                pushRestore (fun () -> restoreV undo)
                st.Push(Choice2Of3 (f0, CpsLetICGet(v', o', ph, addr, b)))
                pushExpr b
            | CpsPushCatch (h, b) ->
                st.Push(Choice2Of3 (f0, CpsPushCatch(substK h, b)))
                pushExpr b
            | CpsPopCatch b ->
                st.Push(Choice2Of3 (f0, CpsPopCatch b))
                pushExpr b
            | CpsGuard (c, sid, la, b) ->
                st.Push(Choice2Of3 (f0, CpsGuard(substV c, sid, substVs la, b)))
                pushExpr b
            | CpsLetCont (k, ps, kd, cb, b) ->
                let k', undoKOpt =
                    if pushCatchHandlers.Contains k then
                        match kMap.TryGetValue k with
                        | true, existing -> existing, None
                        | false, _ ->
                            let kNew, u = bindK k
                            kNew, Some u
                    else
                        let kNew, u = bindK k
                        kNew, Some u
                let ps', undosP = ps |> List.map bindV |> List.unzip
                undoKOpt |> Option.iter (fun undoK -> pushRestore (fun () -> restoreK undoK))
                st.Push(Choice2Of3 (f0, CpsLetCont(k', ps', kd, cb, b)))
                pushExpr b
                pushRestore (fun () -> for u in List.rev undosP do restoreV u)
                pushExpr cb
            | CpsIfRawBool (c, t, f) ->
                st.Push(Choice2Of3 (f0, CpsIfRawBool(substV c, t, f)))
                pushExpr f
                pushExpr t
            | CpsIfTaggedBool (c, t, f) ->
                st.Push(Choice2Of3 (f0, CpsIfTaggedBool(substV c, t, f)))
                pushExpr f
                pushExpr t
            | CpsTry (b, cs, ca) ->
                // Pre-allocate fresh catch param names WITHOUT mutating vMap before `b` runs.
                let csHeader =
                    cs |> List.map (fun (t, ps, h) ->
                        let ps' = ps |> List.map freshV
                        t, ps, ps', h)
                let headCs = csHeader |> List.map (fun (t, _, ps', h) -> t, ps', h)
                st.Push(Choice2Of3 (f0, CpsTry(b, headCs, ca)))
                ca |> Option.iter pushExpr
                for _, ps, ps', h in List.rev csHeader do
                    let mutable undos : (Ident * Ident option) list = []
                    pushRestore (fun () -> for u in List.rev undos do restoreV u)
                    pushExpr h
                    pushRestore (fun () -> undos <- List.map2 bindVTo ps ps')
                pushExpr b
            | CpsLetRec (fs, b) ->
                let fsHeader =
                    fs |> List.map (fun f ->
                        let n', undoN = bindV f.Name
                        let ps' = f.Params |> List.map freshV
                        { f with Name = n'; Params = ps' }, f.Params, ps', undoN)
                let headFs = fsHeader |> List.map (fun (f, _, _, _) -> f)
                pushRestore (fun () ->
                    for _, _, _, undoN in List.rev fsHeader do
                        restoreV undoN)
                st.Push(Choice2Of3 (f0, CpsLetRec(headFs, b)))
                pushExpr b
                for f, origPs, newPs, _ in List.rev fsHeader do
                    let mutable undosP : (Ident * Ident option) list = []
                    pushRestore (fun () -> for u in List.rev undosP do restoreV u)
                    pushExpr f.Body
                    pushRestore (fun () -> undosP <- List.map2 bindVTo origPs newPs)
            | CpsAppCont (k, args) -> results.Add(CpsAppCont(substK k, substVs args))
            | CpsAppFun (fn, args, k) ->
                let fn' = match vMap.TryGetValue fn with true, r -> r | false, _ -> fn
                results.Add(CpsAppFun(fn', substVs args, substK k))
            | CpsAppFunIndirect (a, args, k) -> results.Add(CpsAppFunIndirect(substV a, substVs args, substK k))
            | CpsAppJsFun (fn, args, k) -> results.Add(CpsAppJsFun(fn, substVs args, substK k))
            | CpsAppJsFunIndirect (a, args, k) -> results.Add(CpsAppJsFunIndirect(substV a, substVs args, substK k))
            | CpsAppJsClosure (cl, args, k) -> results.Add(CpsAppJsClosure(substV cl, substVs args, substK k))
            | CpsAppInternalClosure (cl, args, k) -> results.Add(CpsAppInternalClosure(substV cl, substVs args, substK k))
            | CpsThrow (t, ps) -> results.Add(CpsThrow(t, substVs ps))
            | CpsTransfer (sid, la) -> results.Add(CpsTransfer(sid, substVs la))
            | CpsHalt v -> results.Add(CpsHalt(substV v))
    results.[0]

// ============================================================================
// F# Aggregate Metadata Helpers
// ============================================================================

let private tryParseGcMask (ctorName: string) : uint64 option =
    let idx = ctorName.IndexOf(":gc=", StringComparison.Ordinal)
    if idx < 0 then None
    else
        let rest = ctorName.Substring(idx + 4)
        let stop =
            let c = rest.IndexOf(':')
            if c < 0 then rest.Length else c
        let slice = rest.Substring(0, stop)
        match UInt64.TryParse(slice) with
        | true, m -> Some m
        | false, _ ->
            if slice.StartsWith("0x", StringComparison.OrdinalIgnoreCase) then
                match UInt64.TryParse(slice.Substring(2), Globalization.NumberStyles.HexNumber, Globalization.CultureInfo.InvariantCulture) with
                | true, m -> Some m
                | false, _ -> None
            else None

let private isTupleCtor (name: string) =
    name = "fsharp_tuple_new" || name.StartsWith("fsharp_tuple_new:", StringComparison.Ordinal)

let private isRecordCtor (name: string) =
    name.StartsWith("fsharp_record_new:", StringComparison.Ordinal)

let private isUnionCtor (name: string) =
    name.StartsWith("fsharp_union_new:", StringComparison.Ordinal)

let private isListConsCtor (name: string) =
    name = "fsharp_list_cons" || name.StartsWith("fsharp_list_cons:", StringComparison.Ordinal)

let private isAnyCtor (name: string) =
    isTupleCtor name || isRecordCtor name || isUnionCtor name || isListConsCtor name

/// For `fsharp_union_new:<U>:<C>:gc=<mask>`, extract `<U>`.
let private tryUnionTypePrefix (name: string) : string option =
    if not (isUnionCtor name) then None
    else
        let after = name.Substring("fsharp_union_new:".Length)
        let gcIdx = after.IndexOf(":gc=", StringComparison.Ordinal)
        let core = if gcIdx >= 0 then after.Substring(0, gcIdx) else after
        let lastColon = core.LastIndexOf(':')
        if lastColon <= 0 then None
        else Some (core.Substring(0, lastColon))

let private tryProjectionSlot (primName: string) (args: CpsValue list) : (Ident * int) option =
    match primName, args with
    | ("fsharp_union_tag" | "fsharp_private_union_tag"), [CpsVar agg] -> Some (agg, 0)
    | "fsharp_list_head", [CpsVar agg] -> Some (agg, 0)
    | "fsharp_list_tail", [CpsVar agg] -> Some (agg, 1)
    | ("fsharp_compact_field_get"
      | "fsharp_compact_field_get_smi"
      | "fsharp_private_field_get_smi"
      | "fsharp_private_field_get_smi_unchecked"
      | "fsharp_private_immutable_field_get"
      | "fsharp_private_immutable_field_get_unchecked"
      | "fsharp_private_immutable_field_get_raw"
      | "fsharp_private_immutable_field_get_smi"), [CpsVar agg; CpsConst slot]
        when slot >= 0L && slot <= 7L ->
        Some (agg, int slot)
    | _ -> None

let private isPureRecordSafeProjection (primName: string) (args: CpsValue list) =
    (tryProjectionSlot primName args).IsSome

let private inferSlotKindFromCtor (ctorName: string) (slot: int) (elem: CpsValue) : ValueKind =
    if isUnionCtor ctorName && slot = 0 then ValueKind.Int
    else
        match tryParseGcMask ctorName with
        | Some mask when slot >= 0 && slot < 64 ->
            if (mask &&& (1UL <<< slot)) <> 0UL then ValueKind.Value else ValueKind.Int
        | _ ->
            match elem with
            | CpsConst _ -> ValueKind.Int
            | CpsVar v -> identKindOr ValueKind.Value v

let private inferValueKindFromProjection (dst: Ident) (primName: string) : ValueKind =
    match dst.Kind with
    | ValueSome k -> k
    | ValueNone ->
        match primName with
        | "fsharp_union_tag" | "fsharp_private_union_tag"
        | "fsharp_compact_field_get_smi"
        | "fsharp_private_field_get_smi"
        | "fsharp_private_field_get_smi_unchecked"
        | "fsharp_private_immutable_field_get_smi"
        | "fsharp_private_immutable_field_get_raw" -> ValueKind.Int
        | _ -> ValueKind.Value

let private mergeKinds (a: ValueKind) (b: ValueKind) : ValueKind =
    if a = b then a
    else
        match a, b with
        | (ValueKind.Value | ValueKind.Ref), _ | _, (ValueKind.Value | ValueKind.Ref) -> ValueKind.Value
        | ValueKind.Int, ValueKind.Int -> ValueKind.Int
        | _ -> ValueKind.Value

let private isGcRootKind = function
    | ValueKind.Value | ValueKind.Ref -> true
    | ValueKind.Int | ValueKind.RawAddr | ValueKind.Float -> false

let private slotIsGcRootFromCtor (ctorName: string) (slotCount: int) (slot: int) : bool =
    if isUnionCtor ctorName && slot = 0 then false
    else
        match tryParseGcMask ctorName with
        | Some mask ->
            if slotCount >= 32 && mask = 0xFFFFFFFFUL then true
            elif slot >= 0 && slot < 32 then (mask &&& (1UL <<< slot)) <> 0UL
            else false
        | None -> true

let private projectionRootReq (primName: string) (boundVar: Ident) : Result<bool option, unit> =
    let varReq =
        match boundVar.Kind with
        | ValueSome (ValueKind.Value | ValueKind.Ref) -> Some true
        | ValueSome (ValueKind.Int | ValueKind.RawAddr | ValueKind.Float) -> Some false
        | ValueNone -> None
    let builtinReq =
        match Js.IR.BuiltinMetadata.resultRootKind primName with
        | Js.IR.BuiltinMetadata.ResultIsRoot -> Some true
        | Js.IR.BuiltinMetadata.ResultIsNonRoot
        | Js.IR.BuiltinMetadata.ResultIsRawAddress -> Some false
        | Js.IR.BuiltinMetadata.ResultRootUnknown -> None
    match varReq, builtinReq with
    | Some a, Some b when a <> b -> Error ()
    | Some a, _ -> Ok (Some a)
    | None, Some b -> Ok (Some b)
    | None, None -> Ok None

let private mergeRootReq (a: bool option) (b: bool option) : Result<bool option, unit> =
    match a, b with
    | None, x | x, None -> Ok x
    | Some x, Some y when x = y -> Ok (Some x)
    | _ -> Error ()

/// Preserve 32-bit RecordSlots load semantics (Masm.load W32 signed/unsigned) when forwarding
/// a non-root scalar slot directly without going through the heap object.
let private emitProjectedSlot (dst: Ident) (primName: string) (src: Ident) (srcIsRoot: bool) (tail: CpsExpr) : CpsExpr =
    if srcIsRoot then
        CpsLetVal(dst, CpsVar src, tail)
    else
        match primName with
        | "fsharp_compact_field_get_smi"
        | "fsharp_private_field_get_smi"
        | "fsharp_private_field_get_smi_unchecked"
        | "fsharp_private_immutable_field_get_smi" ->
            let tmp = freshWpIdent "sext" ValueKind.Int
            CpsLetPrim(tmp, CpsOp (IShl W64), [ CpsVar src; CpsConst 32L ],
                CpsLetPrim(dst, CpsOp (IShr W64), [ CpsVar tmp; CpsConst 32L ], tail))
        | "fsharp_union_tag"
        | "fsharp_private_union_tag"
        | "fsharp_private_immutable_field_get_raw" ->
            CpsLetPrim(dst, CpsOp (IAnd W64), [ CpsVar src; CpsConst 0xFFFFFFFFL ], tail)
        | _ ->
            CpsLetVal(dst, CpsVar src, tail)

/// Record local 0-cap/multi-cap closures, func addrs, and aliases for an expression (explicit stack).
type private LocalValueInfo =
    | LocalClosure of targetFun: Ident * caps: CpsValue list
    | LocalFuncAddr of targetFun: Ident
    | LocalCtor of ctorName: string * elems: CpsValue list

let private collectLocalValueInfos (root: CpsExpr) : Dictionary<Ident, LocalValueInfo> * HashSet<Ident> =
    let info = Dictionary<Ident, LocalValueInfo>()
    let aliasOrigin = Dictionary<Ident, Ident>()
    let resolveOrigin (id: Ident) =
        let mutable cur = id
        let mutable steps = 0
        let mutable found = true
        while found && steps < 32 do
            match aliasOrigin.TryGetValue cur with
            | true, prev when prev <> cur ->
                cur <- prev
                steps <- steps + 1
            | _ -> found <- false
        cur
    let seen = HashSet<Ident>()
    let dups = HashSet<Ident>()
    let mutated = HashSet<Ident>()
    let note v = if not (seen.Add v) then dups.Add v |> ignore
    let markMut = function CpsVar v -> mutated.Add v |> ignore | CpsConst _ -> ()
    let st = Stack<CpsExpr>()
    st.Push root
    while st.Count > 0 do
        let node = st.Pop()
        match node with
        | CpsLetVal (v, CpsVar src, _) ->
            note v
            if not (dups.Contains v) && not (dups.Contains src) then
                aliasOrigin.[v] <- resolveOrigin src
                match info.TryGetValue src with
                | true, li -> info.[v] <- li
                | false, _ -> ()
        | CpsLetMakeClosure (v, fn, caps, _) ->
            note v
            if not (dups.Contains v) then info.[v] <- LocalClosure(fn, caps)
        | CpsLetFuncAddr (v, fn, _) ->
            note v
            if not (dups.Contains v) then info.[v] <- LocalFuncAddr fn
        | CpsLetPrim (v, CpsSemanticBuiltin sb, args, _) ->
            note v
            if isAnyCtor sb.Name && not (dups.Contains v) then
                info.[v] <- LocalCtor(sb.Name, args)
            if not (isPureRecordSafeProjection sb.Name args) then
                for a in args do markMut a
        | CpsLetPrim (v, _, args, _) ->
            note v
            for a in args do markMut a
        | CpsLetLoad (v, _, _, ptr, _) -> note v; markMut ptr
        | CpsLetAllocBox (v, init, _) -> note v; markMut init
        | CpsLetLoadBox (v, _, _) -> note v
        | CpsLetEnvGet (v, _, _) -> note v
        | CpsLetJsPropGet (v, o, _, _) | CpsLetICGet (v, o, _, _, _) -> note v; markMut o
        | CpsLetJsPropGetDyn (v, o, k, _) -> note v; markMut o; markMut k
        | CpsLetJsNewArray (v, es, _) -> note v; for e in es do markMut e
        | CpsStore (_, ptr, v, _) -> markMut ptr; markMut v
        | CpsStoreBox (bx, v, _) -> markMut bx; markMut v
        | CpsJsPropSet (o, _, v, _) -> markMut o; markMut v
        | CpsJsPropSetDyn (o, k, v, _) -> markMut o; markMut k; markMut v
        | CpsAppFun (_, args, _) | CpsAppJsFun (_, args, _) | CpsAppCont (_, args)
        | CpsThrow (_, args) | CpsTransfer (_, args) ->
            for a in args do markMut a
        | CpsAppFunIndirect (a, args, _) | CpsAppJsFunIndirect (a, args, _)
        | CpsAppJsClosure (a, args, _) | CpsAppInternalClosure (a, args, _) ->
            markMut a
            for a in args do markMut a
        | CpsGuard (c, _, la, _) -> markMut c; for a in la do markMut a
        | CpsLetCont (_, ps, _, _, _) -> for p in ps do note p
        | CpsTry (_, cs, _) -> for _, ps, _ in cs do for p in ps do note p
        | CpsLetRec (fs, _) ->
            for f in fs do
                note f.Name
                for p in f.Params do note p
        | _ -> ()
        pushChildren st.Push node
    // Remove duplicated binders, mutated records (including mutations through aliases),
    // and closures/constructors that capture or store a shadowed (dup) variable.
    for d in dups do info.Remove d |> ignore
    let mutatedOrigins = HashSet<Ident>()
    for m in mutated do
        mutatedOrigins.Add m |> ignore
        mutatedOrigins.Add (resolveOrigin m) |> ignore
    let refsDup (vals: CpsValue list) =
        vals |> List.exists (function CpsVar e -> dups.Contains e | CpsConst _ -> false)
    let toDrop = ResizeArray<Ident>()
    for KeyValue(k, v) in info do
        match v with
        | LocalCtor (cn, _) when isRecordCtor cn && (mutatedOrigins.Contains k || mutatedOrigins.Contains (resolveOrigin k)) ->
            toDrop.Add k
        | LocalClosure (_, caps) when refsDup caps ->
            toDrop.Add k
        | LocalCtor (_, elems) when refsDup elems ->
            toDrop.Add k
        | _ -> ()
    for k in toDrop do info.Remove k |> ignore
    info, dups

// ============================================================================
// WP1: Closed-World Devirtualization
// ============================================================================

let private devirtualizeClosedWorld (keepOutOfLine: Ident -> bool) (program: CpsProgram) : CpsProgram * int64 =
    let funMap = Dictionary<Ident, CpsFunDef>()
    for f in program.Functions do
        if not (funMap.ContainsKey f.Name) then funMap.[f.Name] <- f
    let mutable count = 0L

    let rewriteBody (expr: CpsExpr) =
        let info, _ = collectLocalValueInfos expr
        rewriteTopDown (function
            | CpsAppInternalClosure (CpsVar cl, args, k) ->
                match info.TryGetValue cl with
                | true, LocalClosure (targetFun, []) ->
                    match funMap.TryGetValue targetFun with
                    | true, tf when isPlainFun tf && tf.Params.Length = args.Length ->
                        count <- count + 1L
                        Some (CpsAppFun(targetFun, args, k))
                    | _ -> None
                | true, LocalFuncAddr targetFun ->
                    match funMap.TryGetValue targetFun with
                    | true, tf when isPlainFun tf && tf.Params.Length = args.Length ->
                        count <- count + 1L
                        Some (CpsAppFun(targetFun, args, k))
                    | _ -> None
                | _ -> None
            | _ -> None) expr

    let mutable changed = false
    let funs' =
        program.Functions |> List.map (fun f ->
            let b2, c2 = rewriteBody f.Body
            if c2 then
                changed <- true
                { f with Body = b2 }
            else f)
    let main', mc = rewriteBody program.Main
    if not changed && not mc then program, 0L
    else { Functions = funs'; Main = main' }, count

// ============================================================================
// WP2: Higher-Order Function & Closure Specialization
// ============================================================================

let private analyzeHofParams (f: CpsFunDef) : Dictionary<int, int> =
    let eligible = Dictionary<int, int>()
    if not (isPlainFun f) || f.Params.IsEmpty || countNodes 200L f.Body > 200L then eligible
    elif hasDuplicateBinders f.Params f.Body then eligible
    else
        let paramIdx = Dictionary<Ident, int>()
        f.Params |> List.iteri (fun i p -> paramIdx.[p] <- i)
        let bad = HashSet<int>()
        let arityByParam = Dictionary<int, int>()
        let noteBad = function
            | CpsVar id -> match paramIdx.TryGetValue id with true, i -> bad.Add i |> ignore | false, _ -> ()
            | CpsConst _ -> ()
        let st = Stack<CpsExpr>()
        st.Push f.Body
        while st.Count > 0 do
            let node = st.Pop()
            match node with
            | CpsAppInternalClosure (CpsVar cl, args, _)
            | CpsAppFunIndirect (CpsVar cl, args, _) ->
                match paramIdx.TryGetValue cl with
                | true, i ->
                    match arityByParam.TryGetValue i with
                    | true, prev when prev <> args.Length -> bad.Add i |> ignore
                    | false, _ -> arityByParam.[i] <- args.Length
                    | _ -> ()
                | false, _ -> ()
                for a in args do noteBad a
            | other ->
                exprValueUses (fun id -> match paramIdx.TryGetValue id with true, i -> bad.Add i |> ignore | false, _ -> ()) other
            pushChildren st.Push node
        for KeyValue(i, arity) in arityByParam do
            if not (bad.Contains i) then eligible.[i] <- arity
        eligible

let private tryBuildEnvFreeClone (target: CpsFunDef) (capCount: int) : (CpsFunDef * ValueKind list) option =
    if target.Conv.HasThis || not target.Conv.HasEnv then None
    elif hasDuplicateBinders target.Params target.Body then None
    else
        // Verify all CpsLetEnvGet slots are in [0, capCount) and no nested CpsLetRec exists.
        // LowerToLowIR always loads LLetEnvGet as W32 ValueKind.Value, so keep capture params Value.
        let mutable ok = true
        let st = Stack<CpsExpr>()
        st.Push target.Body
        while ok && st.Count > 0 do
            match st.Pop() with
            | CpsLetEnvGet (_, slot, b) ->
                if slot < 0 || slot >= capCount then ok <- false
                else st.Push b
            | CpsLetRec _ -> ok <- false
            | node -> pushChildren st.Push node
        if not ok then None
        else
            let capKinds = List.replicate capCount ValueKind.Value
            let capParams = capKinds |> List.mapi (fun i k -> freshWpIdent (sprintf "cap%d" i) k)
            let paramMap =
                target.Params |> List.map (fun p -> p, freshWpIdent (Ident.name p) (identKindOr ValueKind.Value p))
            let subst = paramMap |> Map.ofList
            let cloned0 = alphaCloneSafe subst target.Body
            let body', _ =
                rewriteTopDown (function
                    | CpsLetEnvGet (v, slot, b) ->
                        Some (CpsLetVal(v, CpsVar capParams.[slot], b))
                    | _ -> None) cloned0
            let clonedFun : CpsFunDef =
                { Name = freshWpIdent (Ident.name target.Name + "_ef") ValueKind.Value
                  Params = (paramMap |> List.map snd) @ capParams
                  Conv = FunConv.plain
                  Body = body' }
            Some (clonedFun, capKinds)

let private specializeHigherOrderFunctions (keepOutOfLine: Ident -> bool) (program: CpsProgram) : CpsProgram * int64 =
    let funMap = Dictionary<Ident, CpsFunDef>()
    for f in program.Functions do
        if not (funMap.ContainsKey f.Name) then funMap.[f.Name] <- f
    let hofParams = Dictionary<Ident, Dictionary<int, int>>()
    for f in program.Functions do
        if not (keepOutOfLine f.Name) then
            let ps = analyzeHofParams f
            if ps.Count > 0 then hofParams.[f.Name] <- ps
    if hofParams.Count = 0 then program, 0L
    else
        let newFuncs = ResizeArray<CpsFunDef>()
        let envFreeCache = Dictionary<Ident * int, CpsFunDef * ValueKind list>()
        let specCache = Dictionary<Ident * int * Ident * int, Ident * ValueKind list>()
        let specsPerFun = Dictionary<Ident, int>()
        let mutable specialized = 0L

        let getDirectTarget (targetId: Ident) (expectedArity: int) (capCount: int) : (Ident * ValueKind list) option =
            match funMap.TryGetValue targetId with
            | false, _ -> None
            | true, tf when tf.Params.Length <> expectedArity -> None
            | true, tf ->
                if tf.Conv.HasThis then None
                elif not tf.Conv.HasEnv then
                    if capCount = 0 then Some (tf.Name, []) else None
                else
                    match envFreeCache.TryGetValue((targetId, capCount)) with
                    | true, (cf, cks) -> Some (cf.Name, cks)
                    | false, _ ->
                        match tryBuildEnvFreeClone tf capCount with
                        | Some (cf, cks) ->
                            envFreeCache.[(targetId, capCount)] <- (cf, cks)
                            newFuncs.Add cf
                            Some (cf.Name, cks)
                        | None -> None

        let getOrCreateSpec (f: CpsFunDef) (pIdx: int) (expectedArity: int) (targetId: Ident) (capCount: int) : Ident option =
            let key = (f.Name, pIdx, targetId, capCount)
            match specCache.TryGetValue key with
            | true, (specName, _) -> Some specName
            | false, _ ->
                let usedCount = match specsPerFun.TryGetValue f.Name with true, c -> c | false, _ -> 0
                if usedCount >= 4 then None
                else
                    match getDirectTarget targetId expectedArity capCount with
                    | None -> None
                    | Some (directName, capKinds) ->
                        let origParam = f.Params.[pIdx]
                        let paramCopies =
                            f.Params |> List.mapi (fun i p ->
                                if i = pIdx then None
                                else Some (p, freshWpIdent (Ident.name p) (identKindOr ValueKind.Value p)))
                        let subst =
                            paramCopies |> List.choose id |> Map.ofList
                        let capParams =
                            capKinds |> List.mapi (fun i k -> freshWpIdent (sprintf "hcap%d" i) k)
                        let newParams =
                            (paramCopies |> List.choose (Option.map snd)) @ capParams
                        let cloned0 = alphaCloneSafe subst f.Body
                        let capArgs = capParams |> List.map CpsVar
                        let body', _ =
                            rewriteTopDown (function
                                | CpsAppInternalClosure (CpsVar cl, args, k) when cl = origParam ->
                                    Some (CpsAppFun(directName, args @ capArgs, k))
                                | CpsAppFunIndirect (CpsVar cl, args, k) when cl = origParam ->
                                    Some (CpsAppFun(directName, args @ capArgs, k))
                                | _ -> None) cloned0
                        let specName = freshWpIdent (Ident.name f.Name + "_hof") ValueKind.Value
                        let specFun = { Name = specName; Params = newParams; Conv = FunConv.plain; Body = body' }
                        specCache.[key] <- (specName, capKinds)
                        specsPerFun.[f.Name] <- usedCount + 1
                        newFuncs.Add specFun
                        specialized <- specialized + 1L
                        Some specName

        let rewriteCalls (expr: CpsExpr) =
            let info, _ = collectLocalValueInfos expr
            rewriteTopDown (function
                | CpsAppFun (fn, args, k) ->
                    match hofParams.TryGetValue fn, funMap.TryGetValue fn with
                    | (true, elig), (true, fdef) when args.Length = fdef.Params.Length ->
                        let candidate =
                            elig |> Seq.tryPick (fun (KeyValue(pIdx, expectedArity)) ->
                                match args.[pIdx] with
                                | CpsVar argId ->
                                    match info.TryGetValue argId with
                                    | true, LocalClosure (targetFun, caps) when caps.Length <= 4 ->
                                        Some (pIdx, expectedArity, targetFun, caps)
                                    | true, LocalFuncAddr targetFun ->
                                        Some (pIdx, expectedArity, targetFun, [])
                                    | _ -> None
                                | CpsConst _ -> None)
                        match candidate with
                        | Some (pIdx, expectedArity, targetFun, caps) ->
                            match getOrCreateSpec fdef pIdx expectedArity targetFun caps.Length with
                            | Some specName ->
                                let keptArgs = args |> List.mapi (fun i a -> i, a) |> List.filter (fun (i, _) -> i <> pIdx) |> List.map snd
                                Some (CpsAppFun(specName, keptArgs @ caps, k))
                            | None -> None
                        | None -> None
                    | _ -> None
                | _ -> None) expr

        let mutable changed = false
        let funs' =
            program.Functions |> List.map (fun f ->
                let b', c = rewriteCalls f.Body
                if c then changed <- true; { f with Body = b' } else f)
        let main', mc = rewriteCalls program.Main
        if not changed && not mc && newFuncs.Count = 0 then program, 0L
        else { Functions = funs' @ Seq.toList newFuncs; Main = main' }, specialized

// ============================================================================
// WP3a: Tuple, Immutable Record, List & Tagged-DU Parameter Unboxing in CPS
// ============================================================================

let private analyzeUnboxableParam (p: Ident) (body: CpsExpr) : Map<int, ValueKind * bool option> option =
    let slots = Dictionary<int, ValueKind * bool option>()
    let mutable ok = true
    let st = Stack<CpsExpr>()
    st.Push body
    while ok && st.Count > 0 do
        let node = st.Pop()
        match node with
        | CpsLetVal (_, CpsVar src, _) when src = p ->
            // Reject aliases of `p` so rewriting `agg = p` never leaves an unbound alias.
            ok <- false
        | CpsLetPrim (v, CpsSemanticBuiltin sb, args, b) ->
            match tryProjectionSlot sb.Name args with
            | Some (agg, slot) when agg = p ->
                match projectionRootReq sb.Name v with
                | Error () -> ok <- false
                | Ok req ->
                    let rk = inferValueKindFromProjection v sb.Name
                    match slots.TryGetValue slot with
                    | true, (prevK, prevReq) ->
                        match mergeRootReq prevReq req with
                        | Error () -> ok <- false
                        | Ok mergedReq -> slots.[slot] <- (mergeKinds prevK rk, mergedReq)
                    | false, _ -> slots.[slot] <- (rk, req)
                    if ok then st.Push b
            | _ ->
                if args |> List.exists (function CpsVar id -> id = p | CpsConst _ -> false) then
                    ok <- false
                else st.Push b
        | other ->
            let mutable leaked = false
            exprValueUses (fun id -> if id = p then leaked <- true) other
            if leaked then ok <- false
            else pushChildren st.Push other
    if not ok || slots.Count = 0 then None
    else
        Some (slots |> Seq.map (fun kv -> kv.Key, kv.Value) |> Map.ofSeq)

let private unboxAggregateParamsCps (keepOutOfLine: Ident -> bool) (program: CpsProgram) : CpsProgram * int64 =
    let funMap = Dictionary<Ident, CpsFunDef>()
    for f in program.Functions do
        if not (funMap.ContainsKey f.Name) then funMap.[f.Name] <- f
    // Collect escaped functions and all direct calls per function.
    let escaped = HashSet<Ident>()
    let callSites = Dictionary<Ident, ResizeArray<CpsValue list>>()
    let localInfosByFun = Dictionary<Ident, Dictionary<Ident, LocalValueInfo>>()
    let callerInfosOf = ResizeArray<Dictionary<Ident, LocalValueInfo> * CpsExpr>()

    let scanExpr (expr: CpsExpr) =
        let infos, _ = collectLocalValueInfos expr
        let st = Stack<CpsExpr>()
        st.Push expr
        while st.Count > 0 do
            let node = st.Pop()
            match node with
            | CpsLetFuncAddr (_, fn, _) | CpsLetMakeClosure (_, fn, _, _) | CpsAppJsFun (fn, _, _) ->
                if funMap.ContainsKey fn then escaped.Add fn |> ignore
            | CpsAppFun (fn, args, _) ->
                if funMap.ContainsKey fn then
                    let list =
                        match callSites.TryGetValue fn with
                        | true, l -> l
                        | false, _ -> let l = ResizeArray() in callSites.[fn] <- l; l
                    list.Add args
                    callerInfosOf.Add(infos, node)
            | _ -> ()
            pushChildren st.Push node
        infos

    for f in program.Functions do
        localInfosByFun.[f.Name] <- scanExpr f.Body
    let mainInfos = scanExpr program.Main

    // Build plans for eligible functions where ALL call sites pass locally constructed aggregates.
    // Map: funName -> (paramIndex, sortedSlotList, workerName)
    let plans = Dictionary<Ident, int * (int * ValueKind) list * Ident>()
    let workers = ResizeArray<CpsFunDef>()
    let mutable unboxedCount = 0L

    // Also map each callSite arg list -> its caller LocalValueInfo table.
    let callInfoMap = Dictionary<Ident, ResizeArray<Dictionary<Ident, LocalValueInfo> * CpsValue list>>()
    let recordCallInfo (infos: Dictionary<Ident, LocalValueInfo>) (expr: CpsExpr) =
        let st = Stack<CpsExpr>()
        st.Push expr
        while st.Count > 0 do
            match st.Pop() with
            | CpsAppFun (fn, args, _) when funMap.ContainsKey fn ->
                let l =
                    match callInfoMap.TryGetValue fn with
                    | true, x -> x
                    | false, _ -> let x = ResizeArray() in callInfoMap.[fn] <- x; x
                l.Add(infos, args)
            | node -> pushChildren st.Push node
    for f in program.Functions do recordCallInfo localInfosByFun.[f.Name] f.Body
    recordCallInfo mainInfos program.Main

    for f in program.Functions do
        if isPlainFun f && not (keepOutOfLine f.Name) && not (escaped.Contains f.Name)
           && not (hasDuplicateBinders f.Params f.Body) then
            match callInfoMap.TryGetValue f.Name with
            | true, sites when sites.Count > 0 && sites |> Seq.forall (fun (_, args) -> args.Length = f.Params.Length) ->
                let mutable picked = false
                f.Params |> List.iteri (fun pIdx p ->
                    if not picked then
                        match analyzeUnboxableParam p f.Body with
                        | Some slotMap ->
                            let slotList = slotMap |> Map.toList
                            let totalAfter = f.Params.Length - 1 + slotList.Length
                            let slotRootAgreement =
                                slotList |> List.map (fun (s, (_, req)) ->
                                    let mutable agreed = req
                                    let mutable okSlot = true
                                    for (infos, args) in sites do
                                        if okSlot then
                                            match args.[pIdx] with
                                            | CpsVar aid ->
                                                match infos.TryGetValue aid with
                                                | true, LocalCtor (cn, elems) when s >= 0 && s < elems.Length ->
                                                    let r = slotIsGcRootFromCtor cn elems.Length s
                                                    match agreed with
                                                    | None -> agreed <- Some r
                                                    | Some prev when prev <> r -> okSlot <- false
                                                    | _ -> ()
                                                | _ -> okSlot <- false
                                            | _ -> okSlot <- false
                                    if okSlot then Some (s, defaultArg agreed true) else None)
                            if totalAfter <= 6 && (slotRootAgreement |> List.forall Option.isSome) then
                                let finalSlotKinds =
                                    slotRootAgreement
                                    |> List.choose id
                                    |> List.map (fun (s, isRoot) -> s, (if isRoot then ValueKind.Value else ValueKind.Int))
                                let slotParams =
                                    finalSlotKinds |> List.map (fun (s, k) -> s, freshWpIdent (sprintf "ww_%d" s) k)
                                let slotParamMap = slotParams |> Map.ofList
                                let newParams =
                                    (f.Params |> List.mapi (fun i pp -> i, pp) |> List.filter (fun (i, _) -> i <> pIdx) |> List.map snd)
                                    @ (slotParams |> List.map snd)
                                let newBody, _ =
                                    rewriteTopDown (function
                                        | CpsLetPrim (v, CpsSemanticBuiltin sb, args, b) ->
                                            match tryProjectionSlot sb.Name args with
                                            | Some (agg, slot) when agg = p ->
                                                match Map.tryFind slot slotParamMap with
                                                | Some sp ->
                                                    let spIsRoot = isGcRootKind (identKindOr ValueKind.Value sp)
                                                    Some (emitProjectedSlot v sb.Name sp spIsRoot b)
                                                | None -> None
                                            | _ -> None
                                        | _ -> None) f.Body
                                let workerName = freshWpIdent (Ident.name f.Name + "_ww") ValueKind.Value
                                workers.Add { Name = workerName; Params = newParams; Conv = FunConv.plain; Body = newBody }
                                plans.[f.Name] <- (pIdx, finalSlotKinds, workerName)
                                unboxedCount <- unboxedCount + 1L
                                picked <- true
                        | None -> ())
            | _ -> ()

    if plans.Count = 0 then program, 0L
    else
        let rewriteCalls (infos: Dictionary<Ident, LocalValueInfo>) (expr: CpsExpr) =
            rewriteTopDown (function
                | CpsAppFun (fn, args, k) ->
                    match plans.TryGetValue fn with
                    | true, (pIdx, slotList, workerName) ->
                        match args.[pIdx] with
                        | CpsVar aid ->
                            match infos.TryGetValue aid with
                            | true, LocalCtor (_, elems) ->
                                let kept = args |> List.mapi (fun i a -> i, a) |> List.filter (fun (i, _) -> i <> pIdx) |> List.map snd
                                let unboxed = slotList |> List.map (fun (s, _) -> elems.[s])
                                Some (CpsAppFun(workerName, kept @ unboxed, k))
                            | _ -> None
                        | _ -> None
                    | false, _ -> None
                | _ -> None) expr
        let funs' =
            program.Functions |> List.map (fun f ->
                let b', c = rewriteCalls localInfosByFun.[f.Name] f.Body
                if c then { f with Body = b' } else f)
        let main', _ = rewriteCalls mainInfos program.Main
        { Functions = funs' @ Seq.toList workers; Main = main' }, unboxedCount

// ============================================================================
// WP3b: Tuple & Tagged-DU Return Unboxing via Stack Out-Buffer (GC-Safe!)
// ============================================================================

type private RetFamily =
    | RetTuple of arity: int
    | RetUnion of unionPrefix: string * maxArity: int

type private RetPlan = {
    OrigFun: CpsFunDef
    WorkerName: Ident
    Family: RetFamily
    Arity: int          // >= 1 (1 = pure tag/nullary DU, no out-buffer needed)
    SlotKinds: ValueKind array // length = Arity
}

let private hasForbiddenReturnConstruct (root: CpsExpr) : bool =
    let mutable bad = false
    let st = Stack<CpsExpr>()
    st.Push root
    while not bad && st.Count > 0 do
        match st.Pop() with
        | CpsTry _ | CpsThrow _ | CpsTransfer _ | CpsPushCatch _ | CpsPopCatch _
        | CpsLetRec _ -> bad <- true
        | node -> pushChildren st.Push node
    bad

let private analyzeReturnPlan (f: CpsFunDef) : RetPlan option =
    if not (isPlainFun f) || hasForbiddenReturnConstruct f.Body || hasDuplicateBinders f.Params f.Body then None
    else
        let info, _ = collectLocalValueInfos f.Body
        let halts = ResizeArray<string * CpsValue list>()
        let mutable ok = true
        let st = Stack<CpsExpr>()
        st.Push f.Body
        while ok && st.Count > 0 do
            match st.Pop() with
            | CpsHalt (CpsVar v) ->
                match info.TryGetValue v with
                | true, LocalCtor (cn, elems) when (isTupleCtor cn || isUnionCtor cn) && elems.Length >= 1 && elems.Length <= 5 ->
                    halts.Add(cn, elems)
                | _ -> ok <- false
            | CpsHalt (CpsConst _) -> ok <- false
            | CpsAppFun (_, _, _) | CpsAppFunIndirect _ | CpsAppJsFun _ | CpsAppJsFunIndirect _
            | CpsAppJsClosure _ | CpsAppInternalClosure _ ->
                // Non-halt tail calls are fine only if they invoke a continuation; `CpsLetCont`
                // handles that. We still verify every `CpsHalt` in the function.
                ()
            | node -> pushChildren st.Push node
        if not ok || halts.Count = 0 then None
        else
            let firstName, firstElems = halts.[0]
            let familyOpt =
                if isTupleCtor firstName && firstElems.Length >= 2 then
                    if halts |> Seq.forall (fun (cn, es) -> isTupleCtor cn && es.Length = firstElems.Length) then
                        Some (RetTuple firstElems.Length, firstElems.Length)
                    else None
                elif isUnionCtor firstName then
                    match tryUnionTypePrefix firstName with
                    | Some up ->
                        let mutable maxA = firstElems.Length
                        let allSame =
                            halts |> Seq.forall (fun (cn, es) ->
                                match tryUnionTypePrefix cn with
                                | Some up2 when up2 = up ->
                                    if es.Length > maxA then maxA <- es.Length
                                    true
                                | _ -> false)
                        if allSame && maxA <= 5 then Some (RetUnion(up, maxA), maxA) else None
                    | None -> None
                else None
            match familyOpt with
            | None -> None
            | Some (fam, arity) ->
                let slotRoot = Array.create arity (None: bool option)
                let mutable mixedRoot = false
                for (cn, elems) in halts do
                    for s = 0 to arity - 1 do
                        if s < elems.Length then
                            let r = slotIsGcRootFromCtor cn elems.Length s
                            match slotRoot.[s] with
                            | None -> slotRoot.[s] <- Some r
                            | Some prev when prev <> r -> mixedRoot <- true
                            | _ -> ()
                if mixedRoot then None
                else
                    let slotKinds =
                        Array.init arity (fun s ->
                            if s = 0 && (match fam with RetUnion _ -> true | _ -> false) then ValueKind.Int
                            else
                                match slotRoot.[s] with
                                | Some true -> ValueKind.Value
                                | Some false -> ValueKind.Int
                                | None -> ValueKind.Int)
                    Some {
                        OrigFun = f
                        WorkerName = freshWpIdent (Ident.name f.Name + "_uret") slotKinds.[0]
                        Family = fam
                        Arity = arity
                        SlotKinds = slotKinds
                    }

/// Check if `res` in a single-use `OneShot` `CpsLetCont(kAfter, [res], OneShot, kBody, ...)`
/// is ONLY used via fixed-slot projections (`0 <= s < maxArity`) and never escapes.
/// Returns `Some usedSlots` if eligible.
let private analyzeCallContinuation (res: Ident) (slotKinds: ValueKind array) (kBody: CpsExpr) : Set<int> option =
    let maxArity = slotKinds.Length
    let usedSlots = HashSet<int>()
    let mutable ok = true
    let st = Stack<Set<Ident> * CpsExpr>()
    st.Push(Set.singleton res, kBody)
    while ok && st.Count > 0 do
        let curAliases, node = st.Pop()
        let isA id = curAliases.Contains id
        match node with
        | CpsLetVal (v, CpsVar src, b) when isA src ->
            st.Push(Set.add v curAliases, b)
        | CpsLetPrim (v, CpsSemanticBuiltin sb, args, b) ->
            match tryProjectionSlot sb.Name args with
            | Some (agg, slot) when isA agg && slot >= 0 && slot < maxArity ->
                match projectionRootReq sb.Name v with
                | Error () -> ok <- false
                | Ok (Some wantRoot) when wantRoot <> isGcRootKind slotKinds.[slot] -> ok <- false
                | Ok _ ->
                    usedSlots.Add slot |> ignore
                    st.Push(Set.remove v curAliases, b)
            | _ ->
                if args |> List.exists (function CpsVar id -> isA id | CpsConst _ -> false) then
                    ok <- false
                else st.Push(curAliases, b)
        | other ->
            let mutable leaked = false
            exprValueUses (fun id -> if isA id then leaked <- true) other
            if leaked then ok <- false
            else pushChildren (fun ch -> st.Push(curAliases, ch)) other
    if not ok then None
    else Some (Set.ofSeq usedSlots)

let private countContRefs (target: Ident) (root: CpsExpr) : int =
    let mutable c = 0
    let st = Stack<CpsExpr>()
    st.Push root
    while st.Count > 0 do
        match st.Pop() with
        | CpsAppCont (k, _) when k = target -> c <- c + 1
        | CpsAppFun (_, _, k) | CpsAppFunIndirect (_, _, k)
        | CpsAppJsFun (_, _, k) | CpsAppJsFunIndirect (_, _, k)
        | CpsAppJsClosure (_, _, k) | CpsAppInternalClosure (_, _, k) when k = target -> c <- c + 1
        | CpsPushCatch (h, b) -> if h = target then c <- c + 1; st.Push b
        | node -> pushChildren st.Push node
    c

let private buildOutStoreChain (outPtr: Ident) (slotKinds: ValueKind array) (elems: CpsValue list) (tail: CpsExpr) : CpsExpr =
    let mutable acc = tail
    let arr = List.toArray elems
    for s = slotKinds.Length - 1 downto 1 do
        let v = if s < arr.Length then arr.[s] else CpsConst 0L
        let byteOff = int64 ((s - 1) * 8)
        if byteOff = 0L then
            acc <- CpsStore(W64, CpsVar outPtr, v, acc)
        else
            let ptr = freshWpIdent (sprintf "up%d" s) ValueKind.RawAddr
            acc <- CpsLetPrim(ptr, CpsOp (IAdd W64), [CpsVar outPtr; CpsConst byteOff],
                    CpsStore(W64, CpsVar ptr, v, acc))
    acc

let private buildOutLoadChain (outPtr: Ident) (slotKinds: ValueKind array) (usedSlots: Set<int>) (tail: CpsExpr) : Map<int, Ident> * CpsExpr =
    let mutable acc = tail
    let mutable slotVars = Map.empty<int, Ident>
    for s = slotKinds.Length - 1 downto 1 do
        if usedSlots.Contains s then
            let k = slotKinds.[s]
            let sv = freshWpIdent (sprintf "ur%d" s) k
            slotVars <- Map.add s sv slotVars
            let byteOff = int64 ((s - 1) * 8)
            if byteOff = 0L then
                acc <- CpsLetLoad(sv, W64, LoadKind.stated k, CpsVar outPtr, acc)
            else
                let ptr = freshWpIdent (sprintf "ul%d" s) ValueKind.RawAddr
                acc <- CpsLetPrim(ptr, CpsOp (IAdd W64), [CpsVar outPtr; CpsConst byteOff],
                        CpsLetLoad(sv, W64, LoadKind.stated k, CpsVar ptr, acc))
    slotVars, acc

let private unboxAggregateReturnsCps (keepOutOfLine: Ident -> bool) (program: CpsProgram) : CpsProgram * int64 =
    let plans = Dictionary<Ident, RetPlan>()
    for f in program.Functions do
        if not (keepOutOfLine f.Name) then
            match analyzeReturnPlan f with
            | Some p -> plans.[f.Name] <- p
            | None -> ()
    if plans.Count = 0 then program, 0L
    else
        let usedPlans = HashSet<Ident>()
        let mutable unboxedSites = 0L

        let rewriteExpr (expr: CpsExpr) : CpsExpr * bool =
            rewriteTopDown (function
                | CpsLetCont (kAfter, [res], OneShot, kBody, scope) when countContRefs kAfter scope = 1 && countContRefs kAfter kBody = 0 ->
                    // Check if the single call to kAfter is `CpsAppFun(f, args, kAfter)` with `f` in `plans`.
                    let mutable matched : (Ident * CpsValue list * RetPlan) option = None
                    let st = Stack<CpsExpr>()
                    st.Push scope
                    while matched.IsNone && st.Count > 0 do
                        match st.Pop() with
                        | CpsAppFun (fn, args, k) when k = kAfter ->
                            match plans.TryGetValue fn with
                            | true, plan when args.Length = plan.OrigFun.Params.Length ->
                                matched <- Some (fn, args, plan)
                            | _ -> ()
                        | node -> pushChildren st.Push node
                    match matched with
                    | None -> None
                    | Some (fn, _args, plan) ->
                        match analyzeCallContinuation res plan.SlotKinds kBody with
                        | None -> None
                        | Some usedSlots ->
                            usedPlans.Add fn |> ignore
                            unboxedSites <- unboxedSites + 1L
                            if plan.Arity = 1 then
                                let resTag = Ident.withKind plan.SlotKinds.[0] res
                                let slot0IsRoot = isGcRootKind plan.SlotKinds.[0]
                                let resAliases = HashSet<Ident>([ res ])
                                let collectAliases = Stack<CpsExpr>()
                                collectAliases.Push kBody
                                while collectAliases.Count > 0 do
                                    match collectAliases.Pop() with
                                    | CpsLetVal (v, CpsVar src, b) ->
                                        if resAliases.Contains src then resAliases.Add v |> ignore
                                        collectAliases.Push b
                                    | node -> pushChildren collectAliases.Push node
                                let kBody', _ =
                                    rewriteTopDown (function
                                        | CpsLetVal (v, CpsVar src, b) when resAliases.Contains src ->
                                            Some (CpsLetVal(v, CpsVar resTag, b))
                                        | CpsLetPrim (v, CpsSemanticBuiltin sb, args, b) ->
                                            match tryProjectionSlot sb.Name args with
                                            | Some (agg, 0) when resAliases.Contains agg ->
                                                Some (emitProjectedSlot v sb.Name resTag slot0IsRoot b)
                                            | _ -> None
                                        | _ -> None) kBody
                                let scope', _ =
                                    rewriteTopDown (function
                                        | CpsAppFun (cfn, cargs, ck) when cfn = fn && ck = kAfter ->
                                            Some (CpsAppFun(plan.WorkerName, cargs, kAfter))
                                        | _ -> None) scope
                                Some (CpsLetCont(kAfter, [resTag], OneShot, kBody', scope'))
                            else
                                let outBuf = freshWpIdent "outbuf" ValueKind.RawAddr
                                let resTag = freshWpIdent (Ident.name res + "_tag") plan.SlotKinds.[0]
                                let preSlotVars =
                                    [ for s = 1 to plan.Arity - 1 do
                                        if usedSlots.Contains s then
                                            yield s, freshWpIdent (sprintf "ur%d" s) plan.SlotKinds.[s] ]
                                    |> Map.ofList
                                let resAliases = HashSet<Ident>([ res ])
                                let collectAliases = Stack<CpsExpr>()
                                collectAliases.Push kBody
                                while collectAliases.Count > 0 do
                                    match collectAliases.Pop() with
                                    | CpsLetVal (v, CpsVar src, b) ->
                                        if resAliases.Contains src then resAliases.Add v |> ignore
                                        collectAliases.Push b
                                    | node -> pushChildren collectAliases.Push node
                                let slot0IsRoot = isGcRootKind plan.SlotKinds.[0]
                                let kBodyProjected, _ =
                                    rewriteTopDown (function
                                        | CpsLetVal (v, CpsVar src, b) when resAliases.Contains src ->
                                            Some (CpsLetVal(v, CpsVar resTag, b))
                                        | CpsLetPrim (v, CpsSemanticBuiltin sb, args, b) ->
                                            match tryProjectionSlot sb.Name args with
                                            | Some (agg, 0) when resAliases.Contains agg ->
                                                Some (emitProjectedSlot v sb.Name resTag slot0IsRoot b)
                                            | Some (agg, s) when resAliases.Contains agg ->
                                                match Map.tryFind s preSlotVars with
                                                | Some svId ->
                                                    let svIsRoot = isGcRootKind plan.SlotKinds.[s]
                                                    Some (emitProjectedSlot v sb.Name svId svIsRoot b)
                                                | None -> None
                                            | _ -> None
                                        | _ -> None) kBody
                                let mutable kBodyWithLoads = kBodyProjected
                                for s = plan.Arity - 1 downto 1 do
                                    match Map.tryFind s preSlotVars with
                                    | Some svId ->
                                        let byteOff = int64 ((s - 1) * 8)
                                        if byteOff = 0L then
                                            kBodyWithLoads <- CpsLetLoad(svId, W64, LoadKind.stated plan.SlotKinds.[s], CpsVar outBuf, kBodyWithLoads)
                                        else
                                            let ptr = freshWpIdent (sprintf "ul%d" s) ValueKind.RawAddr
                                            kBodyWithLoads <-
                                                CpsLetPrim(ptr, CpsOp (IAdd W64), [CpsVar outBuf; CpsConst byteOff],
                                                    CpsLetLoad(svId, W64, LoadKind.stated plan.SlotKinds.[s], CpsVar ptr, kBodyWithLoads))
                                    | None -> ()
                                let scope', _ =
                                    rewriteTopDown (function
                                        | CpsAppFun (cfn, cargs, ck) when cfn = fn && ck = kAfter ->
                                            Some (CpsAppFun(plan.WorkerName, cargs @ [CpsVar outBuf], kAfter))
                                        | _ -> None) scope
                                let bufBytes = int64 ((plan.Arity - 1) * 8)
                                Some (
                                    CpsLetPrim(outBuf, CpsSemanticBuiltin { Domain = RuntimeSemantics; Name = "__stack_alloc_bytes" }, [CpsConst bufBytes],
                                        CpsLetCont(kAfter, [resTag], OneShot, kBodyWithLoads, scope')))
                | _ -> None) expr

        let funs' =
            program.Functions |> List.map (fun f ->
                let b', c = rewriteExpr f.Body
                if c then { f with Body = b' } else f)
        let main', mc = rewriteExpr program.Main
        if usedPlans.Count = 0 && not mc then program, 0L
        else
            // Build worker functions for every plan that had at least one rewritten call site.
            let workers = ResizeArray<CpsFunDef>()
            for fn in usedPlans do
                let plan = plans.[fn]
                let f = plan.OrigFun
                let info, _ = collectLocalValueInfos f.Body
                if plan.Arity = 1 then
                    let wBody, _ =
                        rewriteTopDown (function
                            | CpsHalt (CpsVar v) ->
                                match info.TryGetValue v with
                                | true, LocalCtor (_, elems) when elems.Length >= 1 ->
                                    Some (CpsHalt elems.[0])
                                | _ -> None
                            | _ -> None) f.Body
                    workers.Add { Name = plan.WorkerName; Params = f.Params; Conv = FunConv.plain; Body = wBody }
                else
                    let outPtr = freshWpIdent "outptr" ValueKind.RawAddr
                    let wBody, _ =
                        rewriteTopDown (function
                            | CpsHalt (CpsVar v) ->
                                match info.TryGetValue v with
                                | true, LocalCtor (_, elems) when elems.Length >= 1 ->
                                    Some (buildOutStoreChain outPtr plan.SlotKinds elems (CpsHalt elems.[0]))
                                | _ -> None
                            | _ -> None) f.Body
                    workers.Add { Name = plan.WorkerName; Params = f.Params @ [outPtr]; Conv = FunConv.plain; Body = wBody }
            { Functions = funs' @ Seq.toList workers; Main = main' }, unboxedSites

// ============================================================================
// WP4a: Immutable Constant-Thunk Propagation
// ============================================================================

let private propagateWholeProgramConstants (keepOutOfLine: Ident -> bool) (program: CpsProgram) : CpsProgram * int64 =
    let constThunks = Dictionary<Ident, int64>()
    for f in program.Functions do
        if isPlainFun f && f.Params.IsEmpty && not (keepOutOfLine f.Name) then
            match f.Body with
            | CpsHalt (CpsConst c) -> constThunks.[f.Name] <- c
            | _ -> ()
    if constThunks.Count = 0 then program, 0L
    else
        let mutable folded = 0L
        let rw expr =
            rewriteTopDown (function
                | CpsAppFun (fn, [], k) ->
                    match constThunks.TryGetValue fn with
                    | true, c ->
                        folded <- folded + 1L
                        Some (CpsAppCont(k, [CpsConst c]))
                    | false, _ -> None
                | _ -> None) expr
        let funs' =
            program.Functions |> List.map (fun f ->
                let b', ch = rw f.Body
                if ch then { f with Body = b' } else f)
        let main', _ = rw program.Main
        { Functions = funs'; Main = main' }, folded

/// Drop top-level functions unreachable from `Main` and `keepLive` roots (BFS over direct calls,
/// `CpsLetFuncAddr`, and `CpsLetMakeClosure` references). Preserves original order.
let dropUnreachableFunctions (keepLive: Ident -> bool) (program: CpsProgram) : CpsProgram * int64 =
    let funIndex = Dictionary<Ident, int>()
    let funsArr = List.toArray program.Functions
    for i = 0 to funsArr.Length - 1 do
        if not (funIndex.ContainsKey funsArr.[i].Name) then
            funIndex.[funsArr.[i].Name] <- i
    let reachable = Array.create funsArr.Length false
    let q = Queue<int>()
    let mark fn =
        match funIndex.TryGetValue fn with
        | true, idx when not reachable.[idx] ->
            reachable.[idx] <- true
            q.Enqueue idx
        | _ -> ()
    let scanRefs root =
        let st = Stack<CpsExpr>()
        st.Push root
        while st.Count > 0 do
            let node = st.Pop()
            match node with
            | CpsAppFun (fn, _, _) | CpsAppJsFun (fn, _, _)
            | CpsLetFuncAddr (_, fn, _) | CpsLetMakeClosure (_, fn, _, _) -> mark fn
            | _ -> ()
            pushChildren st.Push node
    scanRefs program.Main
    for i = 0 to funsArr.Length - 1 do
        if keepLive funsArr.[i].Name && not reachable.[i] then
            reachable.[i] <- true
            q.Enqueue i
    while q.Count > 0 do
        let idx = q.Dequeue()
        scanRefs funsArr.[idx].Body
    let kept = ResizeArray<CpsFunDef>(funsArr.Length)
    let mutable dropped = 0L
    for i = 0 to funsArr.Length - 1 do
        if reachable.[i] then kept.Add funsArr.[i]
        else dropped <- dropped + 1L
    if dropped = 0L then program, 0L
    else { program with Functions = Seq.toList kept }, dropped

// ============================================================================
// Driver
// ============================================================================

let private wpEnabled (envName: string) =
    System.Environment.GetEnvironmentVariable(envName) <> "0"

let runWholeProgramPasses
    (keepLive: Ident -> bool)
    (keepOutOfLine: Ident -> bool)
    (program: CpsProgram)
    : CpsProgram * WholeProgramStats =
    let p1, d1 = if wpEnabled "JS_CPS_WP_DEVIRT" then devirtualizeClosedWorld keepOutOfLine program else program, 0L
    let p2, h2 = if wpEnabled "JS_CPS_WP_HOF" then specializeHigherOrderFunctions keepOutOfLine p1 else p1, 0L
    let p3, up3 = if wpEnabled "JS_CPS_WP_UNBOX_PARAM" then unboxAggregateParamsCps keepOutOfLine p2 else p2, 0L
    let p4, ur4 = if wpEnabled "JS_CPS_WP_UNBOX_RET" then unboxAggregateReturnsCps keepOutOfLine p3 else p3, 0L
    let p5, cp5 = if wpEnabled "JS_CPS_WP_CONST" then propagateWholeProgramConstants keepOutOfLine p4 else p4, 0L
    let p6, _ = dropUnreachableFunctions keepLive p5
    if System.Environment.GetEnvironmentVariable("JS_CPS_WP_STATS") = "1" then
        eprintfn "[cps-wp] devirt=%d hof=%d wwP=%d wwR=%d const=%d" d1 h2 up3 ur4 cp5
    p6,
    { Devirtualized = d1
      HofsSpecialized = h2
      ParamsUnboxed = up3
      ReturnsUnboxed = ur4
      ConstantsPropagated = cp5 }
