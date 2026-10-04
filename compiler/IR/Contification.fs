/// Contification: convert non-escaping letrec-bound functions to continuations
///
/// Operates on CpsLetRec groups. For each group:
///   1. Escape analysis (function used as value = escapes)
///   2. SCC decomposition of the call graph
///   3. Contifiability: non-escaping, all calls are tail calls, callers also contified
///   4. Rewrite: contifiable functions → CpsLetCont, calls → CpsAppCont
///
/// A contified function becomes a join point (OneShot continuation) compiled as a goto.
module Js.IR.Contification

open Js.IR.Ident
open Js.IR.CpsConvert

// ============================================================================
// Tarjan's SCC algorithm
// ============================================================================

/// Compute strongly connected components in topological order (dependencies first).
let private computeSCCs (nodes: Ident list) (successors: Ident -> Ident list) : Ident list list =
    let mutable indexCounter = 0
    let indices = System.Collections.Generic.Dictionary<Ident, int>()
    let lowlinks = System.Collections.Generic.Dictionary<Ident, int>()
    let onStack = System.Collections.Generic.HashSet<Ident>()
    let stack = System.Collections.Generic.Stack<Ident>()
    let result = ResizeArray<Ident list>()
    let nodeSet = System.Collections.Generic.HashSet<Ident>(nodes)

    let rec strongconnect v =
        indices.[v] <- indexCounter
        lowlinks.[v] <- indexCounter
        indexCounter <- indexCounter + 1
        stack.Push(v)
        onStack.Add(v) |> ignore

        for w in successors v do
            if nodeSet.Contains(w) then
                if not (indices.ContainsKey(w)) then
                    strongconnect w
                    lowlinks.[v] <- min lowlinks.[v] lowlinks.[w]
                elif onStack.Contains(w) then
                    lowlinks.[v] <- min lowlinks.[v] indices.[w]

        if lowlinks.[v] = indices.[v] then
            let scc = ResizeArray<Ident>()
            let mutable popping = true
            while popping do
                let w = stack.Pop()
                onStack.Remove(w) |> ignore
                scc.Add(w)
                if w = v then popping <- false
            result.Add(Seq.toList scc)

    for v in nodes do
        if not (indices.ContainsKey(v)) then
            strongconnect v

    // Tarjan's returns reverse topological order; we want topological
    result |> Seq.toList |> List.rev

// ============================================================================
// Analysis: per-function info for a CpsLetRec group
// ============================================================================

type private FunInfo = {
    Escapes: bool
    AllCallsTail: bool
    HasCalls: bool
    CalleeSet: Set<Ident>
    /// Who calls this function: None = body, Some name = function in group
    Callers: Set<Ident option>
}

/// Collect continuations that are a direct "halt with param" shape.
let private collectHaltConts (expr: CpsExpr) : Set<Ident> =
    let mutable haltConts = Set.empty
    let worklist = System.Collections.Generic.Stack<CpsExpr>()
    worklist.Push(expr)
    while worklist.Count > 0 do
        let mutable cur = worklist.Pop()
        let mutable linear = true
        while linear do
            match cur with
            | CpsLetCont(name, [p], _, CpsHalt(CpsVar v), body) when v = p ->
                haltConts <- Set.add name haltConts
                cur <- body
            | CpsLetCont(_, _, _, contBody, body) ->
                worklist.Push(contBody)
                cur <- body
            | CpsLetVal(_, _, body) | CpsLetPrim(_, _, _, body)
            | CpsLetLoad(_, _, _, body) | CpsStore(_, _, _, body)
            | CpsLetAllocBox(_, _, body) | CpsLetLoadBox(_, _, body) | CpsStoreBox(_, _, body)
            | CpsLetMakeClosure(_, _, _, body) | CpsLetEnvGet(_, _, body)
            | CpsLetJsPropGet(_, _, _, body) | CpsJsPropSet(_, _, _, body)
            | CpsLetJsPropGetDyn(_, _, _, body) | CpsJsPropSetDyn(_, _, _, body)
            | CpsLetJsArrayGet(_, _, _, body) | CpsJsArraySet(_, _, _, body)
            | CpsLetJsNewArray(_, _, body) | CpsLetJsNewObject(_, _, body)
            | CpsLetFuncAddr(_, _, body) | CpsLetICGet(_, _, _, _, body)
            | CpsPushCatch(_, body) | CpsPopCatch body ->
                cur <- body
            | CpsIfJsBool(_, thn, els)
            | CpsIfRawBool(_, thn, els) ->
                worklist.Push(els)
                cur <- thn
            | CpsTry(body, catches, catchAll) ->
                for (_, _, h) in catches do worklist.Push(h)
                match catchAll with Some c -> worklist.Push(c) | None -> ()
                cur <- body
            | CpsLetRec(funs, body) ->
                for f in funs do worklist.Push(f.Body)
                cur <- body
            | CpsAppCont _ | CpsAppFun _ | CpsAppFunIndirect _ | CpsAppJsFun _ | CpsAppJsFunIndirect _ | CpsAppJsClosure _ | CpsAppInternalClosure _ | CpsAppFSharpClosure _
            | CpsThrow _ | CpsRethrow _ | CpsHalt _ ->
                linear <- false
    haltConts

/// Analyze a CpsLetRec group for escape, tail-call, and call-graph information.
let private analyzeGroup (haltConts: Set<Ident>) (funs: CpsFunDef list) (body: CpsExpr) : Map<Ident, FunInfo> =
    let names = funs |> List.map (fun f -> f.Name) |> Set.ofList
    let paramCounts = funs |> List.map (fun f -> f.Name, f.Params.Length) |> Map.ofList
    let escaped = System.Collections.Generic.HashSet<Ident>()
    let nonTail = System.Collections.Generic.HashSet<Ident>()
    let called = System.Collections.Generic.HashSet<Ident>()
    let callGraph = System.Collections.Generic.Dictionary<Ident, Set<Ident>>()
    let callers = System.Collections.Generic.Dictionary<Ident, Set<Ident option>>()

    for f in funs do
        callGraph.[f.Name] <- Set.empty
        callers.[f.Name] <- Set.empty

    let checkValue (v: CpsValue) =
        match v with
        | CpsVar name when names.Contains(name) -> escaped.Add(name) |> ignore
        | _ -> ()

    let checkValues (vs: CpsValue list) = for v in vs do checkValue v

    let addCaller (f: Ident) (source: Ident option) =
        if callers.ContainsKey(f) then
            callers.[f] <- callers.[f] |> Set.add source

    let rec walk (enclosing: Ident option) (e: CpsExpr) =
        match e with
        | CpsAppFun(f, args, cont) ->
            checkValues args
            if names.Contains(f) then
                called.Add(f) |> ignore
                addCaller f enclosing
                if not (haltConts.Contains(cont)) then
                    nonTail.Add(f) |> ignore
                // Arg count check
                match Map.tryFind f paramCounts with
                | Some pc when pc <> args.Length -> nonTail.Add(f) |> ignore
                | _ -> ()
                // Call graph edge
                match enclosing with
                | Some caller when callGraph.ContainsKey(caller) ->
                    callGraph.[caller] <- callGraph.[caller] |> Set.add f
                | _ -> ()
        | CpsLetVal(_, v, body) -> checkValue v; walk enclosing body
        | CpsLetPrim(_, _, args, body) -> checkValues args; walk enclosing body
        | CpsLetLoad(_, _, ptr, body) -> checkValue ptr; walk enclosing body
        | CpsStore(_, ptr, value, body) -> checkValue ptr; checkValue value; walk enclosing body
        | CpsLetAllocBox(_, initial, body) -> checkValue initial; walk enclosing body
        | CpsLetLoadBox(_, box, body) -> checkValue box; walk enclosing body
        | CpsStoreBox(box, value, body) -> checkValue box; checkValue value; walk enclosing body
        | CpsLetMakeClosure(_, funcName, caps, body) ->
            if names.Contains(funcName) then escaped.Add(funcName) |> ignore
            checkValues caps; walk enclosing body
        | CpsLetEnvGet(_, _, body) -> walk enclosing body
        | CpsLetJsPropGet(_, obj, _, body) -> checkValue obj; walk enclosing body
        | CpsJsPropSet(obj, _, value, body) -> checkValue obj; checkValue value; walk enclosing body
        | CpsLetJsPropGetDyn(_, obj, key, body) -> checkValue obj; checkValue key; walk enclosing body
        | CpsJsPropSetDyn(obj, key, value, body) ->
            checkValue obj; checkValue key; checkValue value; walk enclosing body
        | CpsLetJsArrayGet(_, arr, idx, body) -> checkValue arr; checkValue idx; walk enclosing body
        | CpsJsArraySet(arr, idx, value, body) ->
            checkValue arr; checkValue idx; checkValue value; walk enclosing body
        | CpsLetJsNewArray(_, elems, body) -> checkValues elems; walk enclosing body
        | CpsLetJsNewObject(_, props, body) ->
            for (_, v) in props do checkValue v
            walk enclosing body
        | CpsLetFuncAddr(_, funcName, body) ->
            if names.Contains(funcName) then escaped.Add(funcName) |> ignore
            walk enclosing body
        | CpsLetICGet(_, obj, _, _, body) -> checkValue obj; walk enclosing body
        | CpsPushCatch(_, body) -> walk enclosing body
        | CpsPopCatch body -> walk enclosing body
        | CpsLetCont(_, _, _, contBody, body) ->
            walk enclosing contBody; walk enclosing body
        | CpsAppCont(_, args) -> checkValues args
        | CpsIfJsBool(cond, thn, els)
        | CpsIfRawBool(cond, thn, els) ->
            checkValue cond; walk enclosing thn; walk enclosing els
        | CpsAppFunIndirect(addr, args, _) ->
            checkValue addr; checkValues args
        | CpsAppJsFun(_, args, _) ->
            checkValues args
        | CpsAppJsFunIndirect(addr, args, _) ->
            checkValue addr; checkValues args
        | CpsAppJsClosure(closure, args, _) ->
            checkValue closure; checkValues args
        | CpsAppInternalClosure(closure, args, _) ->
            checkValue closure; checkValues args
        | CpsAppFSharpClosure(closure, args, _) ->
            checkValue closure; checkValues args
        | CpsTry(body', catches, catchAll) ->
            walk enclosing body'
            for (_, _, h) in catches do walk enclosing h
            catchAll |> Option.iter (walk enclosing)
        | CpsThrow(_, payload) -> checkValues payload
        | CpsRethrow _ -> ()
        | CpsLetRec(innerFuns, innerBody) ->
            for f in innerFuns do walk enclosing f.Body
            walk enclosing innerBody
        | CpsHalt v -> checkValue v

    for f in funs do walk (Some f.Name) f.Body
    walk None body

    funs |> List.map (fun f ->
        f.Name,
        { Escapes = escaped.Contains(f.Name)
          AllCallsTail = not (nonTail.Contains(f.Name))
          HasCalls = called.Contains(f.Name)
          CalleeSet = if callGraph.ContainsKey(f.Name) then callGraph.[f.Name] else Set.empty
          Callers = if callers.ContainsKey(f.Name) then callers.[f.Name] else Set.empty })
    |> Map.ofList

// ============================================================================
// Alpha-rename bound variables in a function body
// ============================================================================

// Each function is compiled with its own FreshGen, so SSA names (r_1, k_1, etc.)
// may collide when function bodies are moved into a shared scope via CpsLetCont.
// Rename all bindings to fresh names to avoid clashes.

let mutable private freshCounter = 0
let private fresh (prefix: string) : Ident =
    freshCounter <- freshCounter + 1
    Ident.gen (sprintf "%s$%d" prefix freshCounter)

let private renameBody (pars: Ident list) (body: CpsExpr) : Ident list * CpsExpr =
    let rename env (v: Ident) =
        env |> Map.tryFind v |> Option.defaultValue v

    let renameVal env (v: CpsValue) =
        match v with CpsVar n -> CpsVar(rename env n) | c -> c

    let renameVals env vs = vs |> List.map (renameVal env)

    let bind env (v: Ident) =
        let n = fresh (Ident.name v)
        n, Map.add v n env

    let bindMany env values =
        let names, env' =
            (([], env), values)
            ||> List.fold (fun (acc, envAcc) value ->
                let name', envNext = bind envAcc value
                (name' :: acc, envNext))
        List.rev names, env'

    let newPars, initialEnv = bindMany Map.empty pars

    let rec walk env (e: CpsExpr) =
        match e with
        | CpsLetVal(v, value, body) ->
            let value' = renameVal env value
            let v', env' = bind env v
            CpsLetVal(v', value', walk env' body)
        | CpsLetPrim(v, prim, args, body) ->
            let args' = renameVals env args
            let v', env' = bind env v
            CpsLetPrim(v', prim, args', walk env' body)
        | CpsLetLoad(v, w, ptr, body) ->
            let ptr' = renameVal env ptr
            let v', env' = bind env v
            CpsLetLoad(v', w, ptr', walk env' body)
        | CpsStore(w, ptr, value, body) ->
            CpsStore(w, renameVal env ptr, renameVal env value, walk env body)
        | CpsLetAllocBox(v, initial, body) ->
            let i' = renameVal env initial
            let v', env' = bind env v
            CpsLetAllocBox(v', i', walk env' body)
        | CpsLetLoadBox(v, box, body) ->
            let b' = renameVal env box
            let v', env' = bind env v
            CpsLetLoadBox(v', b', walk env' body)
        | CpsStoreBox(box, value, body) ->
            CpsStoreBox(renameVal env box, renameVal env value, walk env body)
        | CpsLetMakeClosure(v, fn, caps, body) ->
            let caps' = renameVals env caps
            let v', env' = bind env v
            CpsLetMakeClosure(v', rename env fn, caps', walk env' body)
        | CpsLetEnvGet(v, slot, body) ->
            let v', env' = bind env v
            CpsLetEnvGet(v', slot, walk env' body)
        | CpsLetJsPropGet(v, obj, prop, body) ->
            let obj' = renameVal env obj
            let v', env' = bind env v
            CpsLetJsPropGet(v', obj', prop, walk env' body)
        | CpsJsPropSet(obj, prop, value, body) ->
            CpsJsPropSet(renameVal env obj, prop, renameVal env value, walk env body)
        | CpsLetJsPropGetDyn(v, obj, key, body) ->
            let obj' = renameVal env obj
            let key' = renameVal env key
            let v', env' = bind env v
            CpsLetJsPropGetDyn(v', obj', key', walk env' body)
        | CpsJsPropSetDyn(obj, key, value, body) ->
            CpsJsPropSetDyn(renameVal env obj, renameVal env key, renameVal env value, walk env body)
        | CpsLetJsArrayGet(v, arr, idx, body) ->
            let arr' = renameVal env arr
            let idx' = renameVal env idx
            let v', env' = bind env v
            CpsLetJsArrayGet(v', arr', idx', walk env' body)
        | CpsJsArraySet(arr, idx, value, body) ->
            CpsJsArraySet(renameVal env arr, renameVal env idx, renameVal env value, walk env body)
        | CpsLetJsNewArray(v, elems, body) ->
            let elems' = renameVals env elems
            let v', env' = bind env v
            CpsLetJsNewArray(v', elems', walk env' body)
        | CpsLetJsNewObject(v, props, body) ->
            let props' = props |> List.map (fun (k, pv) -> (k, renameVal env pv))
            let v', env' = bind env v
            CpsLetJsNewObject(v', props', walk env' body)
        | CpsLetFuncAddr(v, fn, body) ->
            let v', env' = bind env v
            CpsLetFuncAddr(v', rename env fn, walk env' body)
        | CpsLetICGet(v, obj, ph, ic, body) ->
            let obj' = renameVal env obj
            let v', env' = bind env v
            CpsLetICGet(v', obj', ph, ic, walk env' body)
        | CpsPushCatch(handler, body) ->
            CpsPushCatch(rename env handler, walk env body)
        | CpsPopCatch body ->
            CpsPopCatch(walk env body)
        | CpsLetCont(name, ps, kind, contBody, body) ->
            let name', envWithName = bind env name
            let ps', envWithParams = bindMany envWithName ps
            CpsLetCont(name', ps', kind, walk envWithParams contBody, walk envWithName body)
        | CpsAppCont(cont, args) ->
            CpsAppCont(rename env cont, renameVals env args)
        | CpsIfJsBool(cond, thn, els) ->
            CpsIfJsBool(renameVal env cond, walk env thn, walk env els)
        | CpsIfRawBool(cond, thn, els) ->
            CpsIfRawBool(renameVal env cond, walk env thn, walk env els)
        | CpsAppFun(f, args, cont) ->
            let args' = renameVals env args
            CpsAppFun(rename env f, args', rename env cont)
        | CpsAppFunIndirect(addr, args, cont) ->
            let addr' = renameVal env addr
            let args' = renameVals env args
            CpsAppFunIndirect(addr', args', rename env cont)
        | CpsAppJsFun(f, args, cont) ->
            let args' = renameVals env args
            CpsAppJsFun(rename env f, args', rename env cont)
        | CpsAppJsFunIndirect(addr, args, cont) ->
            let addr' = renameVal env addr
            let args' = renameVals env args
            CpsAppJsFunIndirect(addr', args', rename env cont)
        | CpsAppJsClosure(clo, args, cont) ->
            let clo' = renameVal env clo
            let args' = renameVals env args
            CpsAppJsClosure(clo', args', rename env cont)
        | CpsAppInternalClosure(clo, args, cont) ->
            let clo' = renameVal env clo
            let args' = renameVals env args
            CpsAppInternalClosure(clo', args', rename env cont)
        | CpsAppFSharpClosure(clo, args, cont) ->
            let clo' = renameVal env clo
            let args' = renameVals env args
            CpsAppFSharpClosure(clo', args', rename env cont)
        | CpsTry(body', catches, catchAll) ->
            CpsTry(walk env body',
                   catches |> List.map (fun (tag, binds, h) ->
                       let binds', envWithBinds = bindMany env binds
                       (tag, binds', walk envWithBinds h)),
                   catchAll |> Option.map (walk env))
        | CpsThrow(tag, payload) -> CpsThrow(tag, renameVals env payload)
        | CpsRethrow d -> CpsRethrow d
        | CpsLetRec(funs, body) ->
            let funNames, envWithFuns = bindMany env (funs |> List.map _.Name)
            let funs' =
                (funs, funNames)
                ||> List.map2 (fun f n' ->
                    let ps', envWithParams = bindMany envWithFuns f.Params
                    { Name = n'; Params = ps'; Conv = f.Conv; Body = walk envWithParams f.Body })
            CpsLetRec(funs', walk envWithFuns body)
        | CpsHalt v -> CpsHalt(renameVal env v)

    (newPars, walk initialEnv body)

// ============================================================================
// Rewrite: tail calls to contified functions → CpsAppCont
// ============================================================================

/// Replace CpsAppFun(f, args, k) → CpsAppCont(f, args)
/// for all f in the contifiable set, but only when k is a halt continuation.
let private rewriteCalls (haltConts: Set<Ident>) (contifiable: Set<Ident>) (expr: CpsExpr) : CpsExpr =
    let rec walk (e: CpsExpr) =
        match e with
        | CpsAppFun(f, args, k) when contifiable.Contains(f) && haltConts.Contains(k) ->
            CpsAppCont(f, args)
        | CpsAppFun(f, args, k) -> CpsAppFun(f, args, k)
        | CpsAppJsFun(f, args, k) -> CpsAppJsFun(f, args, k)
        | CpsLetVal(v, value, body) -> CpsLetVal(v, value, walk body)
        | CpsLetPrim(v, prim, args, body) -> CpsLetPrim(v, prim, args, walk body)
        | CpsLetLoad(v, w, ptr, body) -> CpsLetLoad(v, w, ptr, walk body)
        | CpsStore(w, ptr, value, body) -> CpsStore(w, ptr, value, walk body)
        | CpsLetAllocBox(v, initial, body) -> CpsLetAllocBox(v, initial, walk body)
        | CpsLetLoadBox(v, box, body) -> CpsLetLoadBox(v, box, walk body)
        | CpsStoreBox(box, value, body) -> CpsStoreBox(box, value, walk body)
        | CpsLetMakeClosure(v, fn, caps, body) -> CpsLetMakeClosure(v, fn, caps, walk body)
        | CpsLetEnvGet(v, slot, body) -> CpsLetEnvGet(v, slot, walk body)
        | CpsLetJsPropGet(v, obj, prop, body) -> CpsLetJsPropGet(v, obj, prop, walk body)
        | CpsJsPropSet(obj, prop, value, body) -> CpsJsPropSet(obj, prop, value, walk body)
        | CpsLetJsPropGetDyn(v, obj, key, body) -> CpsLetJsPropGetDyn(v, obj, key, walk body)
        | CpsJsPropSetDyn(obj, key, value, body) -> CpsJsPropSetDyn(obj, key, value, walk body)
        | CpsLetJsArrayGet(v, arr, idx, body) -> CpsLetJsArrayGet(v, arr, idx, walk body)
        | CpsJsArraySet(arr, idx, value, body) -> CpsJsArraySet(arr, idx, value, walk body)
        | CpsLetJsNewArray(v, elems, body) -> CpsLetJsNewArray(v, elems, walk body)
        | CpsLetJsNewObject(v, props, body) -> CpsLetJsNewObject(v, props, walk body)
        | CpsLetFuncAddr(v, fn, body) -> CpsLetFuncAddr(v, fn, walk body)
        | CpsLetICGet(v, obj, ph, ic, body) -> CpsLetICGet(v, obj, ph, ic, walk body)
        | CpsPushCatch(handler, body) -> CpsPushCatch(handler, walk body)
        | CpsPopCatch body -> CpsPopCatch(walk body)
        | CpsLetCont(name, pars, kind, contBody, body) ->
            CpsLetCont(name, pars, kind, walk contBody, walk body)
        | CpsAppCont _ -> e
        | CpsIfJsBool(cond, thn, els) -> CpsIfJsBool(cond, walk thn, walk els)
        | CpsIfRawBool(cond, thn, els) -> CpsIfRawBool(cond, walk thn, walk els)
        | CpsAppFunIndirect(addr, args, k) -> CpsAppFunIndirect(addr, args, k)
        | CpsAppJsFunIndirect(addr, args, k) -> CpsAppJsFunIndirect(addr, args, k)
        | CpsAppJsClosure(clo, args, k) -> CpsAppJsClosure(clo, args, k)
        | CpsAppInternalClosure(clo, args, k) -> CpsAppInternalClosure(clo, args, k)
        | CpsAppFSharpClosure(clo, args, k) -> CpsAppFSharpClosure(clo, args, k)
        | CpsTry(body', catches, catchAll) ->
            CpsTry(walk body',
                   catches |> List.map (fun (tag, binds, h) -> (tag, binds, walk h)),
                   catchAll |> Option.map walk)
        | CpsThrow _ -> e
        | CpsRethrow _ -> e
        | CpsLetRec(funs, body) ->
            CpsLetRec(funs |> List.map (fun f -> { f with Body = walk f.Body }), walk body)
        | CpsHalt _ -> e
    walk expr

// ============================================================================
// Process a single CpsLetRec group
// ============================================================================

let private processLetRec (funs: CpsFunDef list) (body: CpsExpr) : CpsExpr =
    if funs.IsEmpty then body
    else

    let haltConts = collectHaltConts (CpsLetRec(funs, body))
    let info = analyzeGroup haltConts funs body
    let names = funs |> List.map (fun f -> f.Name)

    // SCC decomposition
    let sccs = computeSCCs names (fun f ->
        match Map.tryFind f info with
        | Some fi -> Set.toList fi.CalleeSet
        | None -> [])

    // Initial candidates: non-escaping, all-calls-tail, has calls, SCC size 1
    let mutable candidates =
        sccs |> List.collect (fun scc ->
            match scc with
            | [f] ->
                match Map.tryFind f info with
                | Some fi when not fi.Escapes && fi.AllCallsTail && fi.HasCalls -> [f]
                | _ -> []
            | _ -> [])
        |> Set.ofList

    // Fixed point: remove candidates whose callers include non-candidates
    let mutable changed = true
    while changed do
        changed <- false
        for f in Set.toList candidates do
            match Map.tryFind f info with
            | Some fi ->
                let ok = fi.Callers |> Set.forall (fun c ->
                    match c with
                    | None -> true
                    | Some g -> candidates.Contains(g))
                if not ok then
                    candidates <- Set.remove f candidates
                    changed <- true
            | None ->
                candidates <- Set.remove f candidates
                changed <- true

    if candidates.IsEmpty then
        CpsLetRec(funs, body)
    else

    let funMap = funs |> List.map (fun f -> f.Name, f) |> Map.ofList
    let remaining = funs |> List.filter (fun f -> not (candidates.Contains f.Name))

    // Rewrite tail calls → CpsAppCont in all bodies
    let rewrite = rewriteCalls haltConts candidates
    let remaining' = remaining |> List.map (fun f -> { f with Body = rewrite f.Body })
    let body' = rewrite body

    // Collect contified functions in topological order (from SCCs)
    // Rename bound variables to avoid SSA name clashes with the surrounding scope
    let contifiedOrdered =
        sccs |> List.collect (fun scc ->
            match scc with
            | [f] when candidates.Contains(f) ->
                match Map.tryFind f funMap with
                | Some fd ->
                    let rewritten = rewrite fd.Body
                    let newPars, newBody = renameBody fd.Params rewritten
                    [{ Name = fd.Name; Params = newPars; Conv = fd.Conv; Body = newBody }]
                | None -> []
            | _ -> [])

    // Build result: CpsLetRec for remaining, CpsLetCont chain for contified
    // Topological order ensures each CpsLetCont is visible to inner ones
    let innerBody =
        (contifiedOrdered, body') ||> List.foldBack (fun f acc ->
            CpsLetCont(f.Name, f.Params, OneShot, f.Body, acc))

    if remaining'.IsEmpty then innerBody
    else CpsLetRec(remaining', innerBody)

// ============================================================================
// Top-level: walk CpsExpr, process each CpsLetRec group
// ============================================================================

let contify (expr: CpsExpr) : CpsExpr =
    let rec contifyBranch (expr: CpsExpr) : CpsExpr =
        // For sub-trees (function bodies, cont bodies, branches) — bounded depth
        contifyChain expr
    and contifyChain (expr: CpsExpr) : CpsExpr =
        // Iterate down the linear body chain, collecting wrapper frames
        let frames = ResizeArray<CpsExpr -> CpsExpr>()
        let mutable cur = expr
        let mutable keepGoing = true
        while keepGoing do
            match cur with
            | CpsLetVal(v, value, body) ->
                frames.Add(fun b -> CpsLetVal(v, value, b)); cur <- body
            | CpsLetPrim(v, prim, args, body) ->
                frames.Add(fun b -> CpsLetPrim(v, prim, args, b)); cur <- body
            | CpsLetLoad(v, w, ptr, body) ->
                frames.Add(fun b -> CpsLetLoad(v, w, ptr, b)); cur <- body
            | CpsStore(w, ptr, value, body) ->
                frames.Add(fun b -> CpsStore(w, ptr, value, b)); cur <- body
            | CpsLetAllocBox(v, initial, body) ->
                frames.Add(fun b -> CpsLetAllocBox(v, initial, b)); cur <- body
            | CpsLetLoadBox(v, box, body) ->
                frames.Add(fun b -> CpsLetLoadBox(v, box, b)); cur <- body
            | CpsStoreBox(box, value, body) ->
                frames.Add(fun b -> CpsStoreBox(box, value, b)); cur <- body
            | CpsLetMakeClosure(v, fn, caps, body) ->
                frames.Add(fun b -> CpsLetMakeClosure(v, fn, caps, b)); cur <- body
            | CpsLetEnvGet(v, slot, body) ->
                frames.Add(fun b -> CpsLetEnvGet(v, slot, b)); cur <- body
            | CpsLetJsPropGet(v, obj, prop, body) ->
                frames.Add(fun b -> CpsLetJsPropGet(v, obj, prop, b)); cur <- body
            | CpsJsPropSet(obj, prop, value, body) ->
                frames.Add(fun b -> CpsJsPropSet(obj, prop, value, b)); cur <- body
            | CpsLetJsPropGetDyn(v, obj, key, body) ->
                frames.Add(fun b -> CpsLetJsPropGetDyn(v, obj, key, b)); cur <- body
            | CpsJsPropSetDyn(obj, key, value, body) ->
                frames.Add(fun b -> CpsJsPropSetDyn(obj, key, value, b)); cur <- body
            | CpsLetJsArrayGet(v, arr, idx, body) ->
                frames.Add(fun b -> CpsLetJsArrayGet(v, arr, idx, b)); cur <- body
            | CpsJsArraySet(arr, idx, value, body) ->
                frames.Add(fun b -> CpsJsArraySet(arr, idx, value, b)); cur <- body
            | CpsLetJsNewArray(v, elems, body) ->
                frames.Add(fun b -> CpsLetJsNewArray(v, elems, b)); cur <- body
            | CpsLetJsNewObject(v, props, body) ->
                frames.Add(fun b -> CpsLetJsNewObject(v, props, b)); cur <- body
            | CpsLetFuncAddr(v, fn, body) ->
                frames.Add(fun b -> CpsLetFuncAddr(v, fn, b)); cur <- body
            | CpsLetICGet(v, obj, ph, ic, body) ->
                frames.Add(fun b -> CpsLetICGet(v, obj, ph, ic, b)); cur <- body
            | CpsPushCatch(handler, body) ->
                frames.Add(fun b -> CpsPushCatch(handler, b)); cur <- body
            | CpsPopCatch body ->
                frames.Add(fun b -> CpsPopCatch b); cur <- body
            | CpsAppFun _ | CpsAppFunIndirect _ | CpsAppJsFun _ | CpsAppJsFunIndirect _ | CpsAppJsClosure _ | CpsAppInternalClosure _ | CpsAppFSharpClosure _ ->
                keepGoing <- false
            | CpsLetRec(funs, body) ->
                let funs' = funs |> List.map (fun f -> { f with Body = contifyBranch f.Body })
                frames.Add(fun b -> processLetRec funs' b); cur <- body
            | CpsLetCont(name, pars, kind, contBody, body) ->
                let contBody' = contifyBranch contBody
                frames.Add(fun b -> CpsLetCont(name, pars, kind, contBody', b)); cur <- body
            // Branching / terminal nodes — stop iteration
            | CpsIfJsBool(cond, thn, els) ->
                cur <- CpsIfJsBool(cond, contifyBranch thn, contifyBranch els)
                keepGoing <- false
            | CpsIfRawBool(cond, thn, els) ->
                cur <- CpsIfRawBool(cond, contifyBranch thn, contifyBranch els)
                keepGoing <- false
            | CpsTry(body', catches, catchAll) ->
                cur <- CpsTry(contifyBranch body',
                              catches |> List.map (fun (tag, binds, h) -> (tag, binds, contifyBranch h)),
                              catchAll |> Option.map contifyBranch)
                keepGoing <- false
            | CpsAppCont _ | CpsAppFun _ | CpsAppFunIndirect _ | CpsAppJsFun _ | CpsAppJsFunIndirect _ | CpsAppJsClosure _ | CpsAppInternalClosure _ | CpsAppFSharpClosure _
            | CpsThrow _ | CpsRethrow _ | CpsHalt _ ->
                keepGoing <- false
        // Rebuild chain from bottom up
        let mutable result = cur
        for i = frames.Count - 1 downto 0 do
            result <- frames.[i] result
        result
    contifyChain expr
