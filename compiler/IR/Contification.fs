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

open Js.IR.CpsConvert

// ============================================================================
// Tarjan's SCC algorithm
// ============================================================================

/// Compute strongly connected components in topological order (dependencies first).
let private computeSCCs (nodes: string list) (successors: string -> string list) : string list list =
    let mutable indexCounter = 0
    let indices = System.Collections.Generic.Dictionary<string, int>()
    let lowlinks = System.Collections.Generic.Dictionary<string, int>()
    let onStack = System.Collections.Generic.HashSet<string>()
    let stack = System.Collections.Generic.Stack<string>()
    let result = ResizeArray<string list>()
    let nodeSet = System.Collections.Generic.HashSet<string>(nodes)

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
            let scc = ResizeArray<string>()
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
    CalleeSet: Set<string>
    /// Who calls this function: None = body, Some name = function in group
    Callers: Set<string option>
}

/// Analyze a CpsLetRec group for escape, tail-call, and call-graph information.
let private analyzeGroup (funs: CpsFunDef list) (body: CpsExpr) : Map<string, FunInfo> =
    let names = funs |> List.map (fun f -> f.Name) |> Set.ofList
    let paramCounts = funs |> List.map (fun f -> f.Name, f.Params.Length) |> Map.ofList
    let escaped = System.Collections.Generic.HashSet<string>()
    let nonTail = System.Collections.Generic.HashSet<string>()
    let called = System.Collections.Generic.HashSet<string>()
    let callGraph = System.Collections.Generic.Dictionary<string, Set<string>>()
    let callers = System.Collections.Generic.Dictionary<string, Set<string option>>()

    for f in funs do
        callGraph.[f.Name] <- Set.empty
        callers.[f.Name] <- Set.empty

    let checkValue (v: CpsValue) =
        match v with
        | CpsVar name when names.Contains(name) -> escaped.Add(name) |> ignore
        | _ -> ()

    let checkValues (vs: CpsValue list) = for v in vs do checkValue v

    let addCaller (f: string) (source: string option) =
        if callers.ContainsKey(f) then
            callers.[f] <- callers.[f] |> Set.add source

    let rec walk (enclosing: string option) (e: CpsExpr) =
        match e with
        | CpsCall(r, f, args, callBody) ->
            checkValues args
            if names.Contains(f) then
                called.Add(f) |> ignore
                addCaller f enclosing
                // Tail call check: body must be CpsHalt(CpsVar r)
                match callBody with
                | CpsHalt(CpsVar v) when v = r -> ()
                | _ -> nonTail.Add(f) |> ignore
                // Arg count check
                match Map.tryFind f paramCounts with
                | Some pc when pc <> args.Length -> nonTail.Add(f) |> ignore
                | _ -> ()
                // Call graph edge
                match enclosing with
                | Some caller when callGraph.ContainsKey(caller) ->
                    callGraph.[caller] <- callGraph.[caller] |> Set.add f
                | _ -> ()
            walk enclosing callBody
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
        | CpsLetThis(_, body) | CpsLetJsArgCount(_, body) | CpsLetJsArgsBase(_, body) -> walk enclosing body
        | CpsLetFuncAddr(_, funcName, body) ->
            if names.Contains(funcName) then escaped.Add(funcName) |> ignore
            walk enclosing body
        | CpsLetICGet(_, obj, _, _, body) -> checkValue obj; walk enclosing body
        | CpsLetCont(_, _, _, contBody, body) ->
            walk enclosing contBody; walk enclosing body
        | CpsAppCont(_, args) -> checkValues args
        | CpsIf(cond, thn, els) ->
            checkValue cond; walk enclosing thn; walk enclosing els
        | CpsCallIndirect(_, addr, args, body) ->
            checkValue addr; checkValues args; walk enclosing body
        | CpsClosureCall(_, closure, args, body) ->
            checkValue closure; checkValues args; walk enclosing body
        | CpsJsCall(_, _, thisArg, args, body) ->
            checkValue thisArg; checkValues args; walk enclosing body
        | CpsJsCallIndirect(_, addr, thisArg, args, body) ->
            checkValue addr; checkValue thisArg; checkValues args; walk enclosing body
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
let private fresh (prefix: string) =
    freshCounter <- freshCounter + 1
    sprintf "%s$%d" prefix freshCounter

let private renameBody (pars: string list) (body: CpsExpr) : string list * CpsExpr =
    let m = System.Collections.Generic.Dictionary<string, string>()

    let rename (v: string) = match m.TryGetValue(v) with true, n -> n | _ -> v

    let renameVal (v: CpsValue) =
        match v with CpsVar n -> CpsVar(rename n) | c -> c

    let renameVals vs = vs |> List.map renameVal

    let bind (v: string) = let n = fresh v in m.[v] <- n; n

    let newPars = pars |> List.map bind

    let rec walk (e: CpsExpr) =
        match e with
        | CpsLetVal(v, value, body) ->
            let value' = renameVal value in let v' = bind v
            CpsLetVal(v', value', walk body)
        | CpsLetPrim(v, prim, args, body) ->
            let args' = renameVals args in let v' = bind v
            CpsLetPrim(v', prim, args', walk body)
        | CpsLetLoad(v, w, ptr, body) ->
            let ptr' = renameVal ptr in let v' = bind v
            CpsLetLoad(v', w, ptr', walk body)
        | CpsStore(w, ptr, value, body) ->
            CpsStore(w, renameVal ptr, renameVal value, walk body)
        | CpsLetAllocBox(v, initial, body) ->
            let i' = renameVal initial in let v' = bind v
            CpsLetAllocBox(v', i', walk body)
        | CpsLetLoadBox(v, box, body) ->
            let b' = renameVal box in let v' = bind v
            CpsLetLoadBox(v', b', walk body)
        | CpsStoreBox(box, value, body) ->
            CpsStoreBox(renameVal box, renameVal value, walk body)
        | CpsLetMakeClosure(v, fn, caps, body) ->
            let caps' = renameVals caps in let v' = bind v
            CpsLetMakeClosure(v', fn, caps', walk body)
        | CpsLetEnvGet(v, slot, body) ->
            let v' = bind v in CpsLetEnvGet(v', slot, walk body)
        | CpsLetJsPropGet(v, obj, prop, body) ->
            let obj' = renameVal obj in let v' = bind v
            CpsLetJsPropGet(v', obj', prop, walk body)
        | CpsJsPropSet(obj, prop, value, body) ->
            CpsJsPropSet(renameVal obj, prop, renameVal value, walk body)
        | CpsLetJsPropGetDyn(v, obj, key, body) ->
            let obj' = renameVal obj in let key' = renameVal key in let v' = bind v
            CpsLetJsPropGetDyn(v', obj', key', walk body)
        | CpsJsPropSetDyn(obj, key, value, body) ->
            CpsJsPropSetDyn(renameVal obj, renameVal key, renameVal value, walk body)
        | CpsLetJsArrayGet(v, arr, idx, body) ->
            let arr' = renameVal arr in let idx' = renameVal idx in let v' = bind v
            CpsLetJsArrayGet(v', arr', idx', walk body)
        | CpsJsArraySet(arr, idx, value, body) ->
            CpsJsArraySet(renameVal arr, renameVal idx, renameVal value, walk body)
        | CpsLetJsNewArray(v, elems, body) ->
            let elems' = renameVals elems in let v' = bind v
            CpsLetJsNewArray(v', elems', walk body)
        | CpsLetJsNewObject(v, props, body) ->
            let props' = props |> List.map (fun (k, pv) -> (k, renameVal pv))
            let v' = bind v
            CpsLetJsNewObject(v', props', walk body)
        | CpsLetThis(v, body) ->
            let v' = bind v in CpsLetThis(v', walk body)
        | CpsLetJsArgCount(v, body) ->
            let v' = bind v in CpsLetJsArgCount(v', walk body)
        | CpsLetJsArgsBase(v, body) ->
            let v' = bind v in CpsLetJsArgsBase(v', walk body)
        | CpsLetFuncAddr(v, fn, body) ->
            let v' = bind v in CpsLetFuncAddr(v', fn, walk body)
        | CpsLetICGet(v, obj, ph, ic, body) ->
            let obj' = renameVal obj in let v' = bind v
            CpsLetICGet(v', obj', ph, ic, walk body)
        | CpsLetCont(name, ps, kind, contBody, body) ->
            let name' = bind name
            let ps' = ps |> List.map bind
            CpsLetCont(name', ps', kind, walk contBody, walk body)
        | CpsAppCont(cont, args) ->
            CpsAppCont(rename cont, renameVals args)
        | CpsIf(cond, thn, els) ->
            CpsIf(renameVal cond, walk thn, walk els)
        | CpsCall(v, f, args, body) ->
            // f is a global function name — don't rename it
            let args' = renameVals args in let v' = bind v
            CpsCall(v', f, args', walk body)
        | CpsCallIndirect(v, addr, args, body) ->
            let addr' = renameVal addr in let args' = renameVals args in let v' = bind v
            CpsCallIndirect(v', addr', args', walk body)
        | CpsClosureCall(v, clo, args, body) ->
            let clo' = renameVal clo in let args' = renameVals args in let v' = bind v
            CpsClosureCall(v', clo', args', walk body)
        | CpsJsCall(v, f, thisArg, args, body) ->
            let t' = renameVal thisArg in let args' = renameVals args in let v' = bind v
            CpsJsCall(v', f, t', args', walk body)
        | CpsJsCallIndirect(v, addr, thisArg, args, body) ->
            let a' = renameVal addr in let t' = renameVal thisArg
            let args' = renameVals args in let v' = bind v
            CpsJsCallIndirect(v', a', t', args', walk body)
        | CpsTry(body', catches, catchAll) ->
            CpsTry(walk body',
                   catches |> List.map (fun (tag, binds, h) ->
                       let binds' = binds |> List.map bind
                       (tag, binds', walk h)),
                   catchAll |> Option.map walk)
        | CpsThrow(tag, payload) -> CpsThrow(tag, renameVals payload)
        | CpsRethrow d -> CpsRethrow d
        | CpsLetRec(funs, body) ->
            let funs' = funs |> List.map (fun f ->
                let n' = bind f.Name
                let ps' = f.Params |> List.map bind
                { Name = n'; Params = ps'; Body = walk f.Body })
            CpsLetRec(funs', walk body)
        | CpsHalt v -> CpsHalt(renameVal v)

    (newPars, walk body)

// ============================================================================
// Rewrite: tail calls to contified functions → CpsAppCont
// ============================================================================

/// Replace CpsCall(r, f, args, CpsHalt(CpsVar r)) → CpsAppCont(f, args)
/// for all f in the contifiable set.
let private rewriteCalls (contifiable: Set<string>) (expr: CpsExpr) : CpsExpr =
    let rec walk (e: CpsExpr) =
        match e with
        | CpsCall(r, f, args, CpsHalt(CpsVar v)) when contifiable.Contains(f) && v = r ->
            CpsAppCont(f, args)
        | CpsCall(v, f, args, body) -> CpsCall(v, f, args, walk body)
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
        | CpsLetThis(v, body) -> CpsLetThis(v, walk body)
        | CpsLetJsArgCount(v, body) -> CpsLetJsArgCount(v, walk body)
        | CpsLetJsArgsBase(v, body) -> CpsLetJsArgsBase(v, walk body)
        | CpsLetFuncAddr(v, fn, body) -> CpsLetFuncAddr(v, fn, walk body)
        | CpsLetICGet(v, obj, ph, ic, body) -> CpsLetICGet(v, obj, ph, ic, walk body)
        | CpsLetCont(name, pars, kind, contBody, body) ->
            CpsLetCont(name, pars, kind, walk contBody, walk body)
        | CpsAppCont _ -> e
        | CpsIf(cond, thn, els) -> CpsIf(cond, walk thn, walk els)
        | CpsCallIndirect(v, addr, args, body) -> CpsCallIndirect(v, addr, args, walk body)
        | CpsClosureCall(v, clo, args, body) -> CpsClosureCall(v, clo, args, walk body)
        | CpsJsCall(v, f, thisArg, args, body) -> CpsJsCall(v, f, thisArg, args, walk body)
        | CpsJsCallIndirect(v, addr, thisArg, args, body) ->
            CpsJsCallIndirect(v, addr, thisArg, args, walk body)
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

    let info = analyzeGroup funs body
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
    let rewrite = rewriteCalls candidates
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
                    [{ Name = fd.Name; Params = newPars; Body = newBody }]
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
            | CpsLetThis(v, body) ->
                frames.Add(fun b -> CpsLetThis(v, b)); cur <- body
            | CpsLetJsArgCount(v, body) ->
                frames.Add(fun b -> CpsLetJsArgCount(v, b)); cur <- body
            | CpsLetJsArgsBase(v, body) ->
                frames.Add(fun b -> CpsLetJsArgsBase(v, b)); cur <- body
            | CpsLetFuncAddr(v, fn, body) ->
                frames.Add(fun b -> CpsLetFuncAddr(v, fn, b)); cur <- body
            | CpsLetICGet(v, obj, ph, ic, body) ->
                frames.Add(fun b -> CpsLetICGet(v, obj, ph, ic, b)); cur <- body
            | CpsCall(v, f, args, body) ->
                frames.Add(fun b -> CpsCall(v, f, args, b)); cur <- body
            | CpsCallIndirect(v, addr, args, body) ->
                frames.Add(fun b -> CpsCallIndirect(v, addr, args, b)); cur <- body
            | CpsClosureCall(v, clo, args, body) ->
                frames.Add(fun b -> CpsClosureCall(v, clo, args, b)); cur <- body
            | CpsJsCall(v, f, thisArg, args, body) ->
                frames.Add(fun b -> CpsJsCall(v, f, thisArg, args, b)); cur <- body
            | CpsJsCallIndirect(v, addr, thisArg, args, body) ->
                frames.Add(fun b -> CpsJsCallIndirect(v, addr, thisArg, args, b)); cur <- body
            | CpsLetRec(funs, body) ->
                let funs' = funs |> List.map (fun f -> { f with Body = contifyBranch f.Body })
                frames.Add(fun b -> processLetRec funs' b); cur <- body
            | CpsLetCont(name, pars, kind, contBody, body) ->
                let contBody' = contifyBranch contBody
                frames.Add(fun b -> CpsLetCont(name, pars, kind, contBody', b)); cur <- body
            // Branching / terminal nodes — stop iteration
            | CpsIf(cond, thn, els) ->
                cur <- CpsIf(cond, contifyBranch thn, contifyBranch els)
                keepGoing <- false
            | CpsTry(body', catches, catchAll) ->
                cur <- CpsTry(contifyBranch body',
                              catches |> List.map (fun (tag, binds, h) -> (tag, binds, contifyBranch h)),
                              catchAll |> Option.map contifyBranch)
                keepGoing <- false
            | CpsAppCont _ | CpsThrow _ | CpsRethrow _ | CpsHalt _ ->
                keepGoing <- false
        // Rebuild chain from bottom up
        let mutable result = cur
        for i = frames.Count - 1 downto 0 do
            result <- frames.[i] result
        result
    contifyChain expr
