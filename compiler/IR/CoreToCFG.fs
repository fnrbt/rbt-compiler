/// Core → CfgIR lowering
/// Takes tree-structured Core IR and lowers to flat CFG blocks.
/// Handles: Block/Loop/Break/Continue → labeled blocks with gotos,
/// LetRec → inline blocks with dispatch, Try → handler blocks with flow-based throws.
module Js.IR.CoreToCFG

open Js.IR.Types
open Js.IR.CfgIR
open Js.IR.Ident
open Js.IR.SemanticDomains

/// Maps function label → number of lambda-lifted capture params.
/// Set during CoreToCFG conversion, read by LowerToLowIR to adjust js_arg_count/js_args_base.
let mutable captureParamCounts: System.Collections.Generic.Dictionary<string, int> = System.Collections.Generic.Dictionary()

module C = Js.IR.Core

type LambdaLiftedInfo = {
    Captures: Ident list
    OriginalParamCount: int
    HasThisParam: bool
}

/// A function's convention and parameters, with an env parameter added (and
/// recorded) if it does not already declare one: a function that reads its
/// closure environment (extra captures) needs one even when closure conversion
/// did not give it one.
let private ensureEnvParam (conv: FunConv) (ps: Ident list) : FunConv * Ident list =
    if conv.HasEnv then conv, ps
    else FunConv.addEnv Ident.closureEnv conv ps

// ============================================================================
// Fresh name / block ID generator
// ============================================================================

type FreshGen() =
    let mutable varCounter = 0
    let mutable blockCounter = 0
    member _.FreshVar(prefix: string) : Ident =
        varCounter <- varCounter + 1
        Ident.gen (sprintf "%s_%d" prefix varCounter)
    member _.FreshBlock() =
        let id = blockCounter
        blockCounter <- blockCounter + 1
        id

// ============================================================================
// Block builder
// ============================================================================

type BlockBuilder(gen: FreshGen) =
    let blocks = ResizeArray<CoreBlock>()
    let mutable currentId = gen.FreshBlock()
    let mutable currentStmts = ResizeArray<Stmt>()

    member _.NewBlock() = gen.FreshBlock()
    member _.Emit(s: Stmt) = currentStmts.Add(s)

    member _.Finish(term: Term) : BlockId =
        let id = currentId
        blocks.Add({ Id = id; Stmts = Seq.toList currentStmts; Term = term })
        currentStmts <- ResizeArray()
        currentId <- gen.FreshBlock()
        id

    member this.FinishAndStartBlock(term: Term, targetId: BlockId) =
        let _ = this.Finish(term)
        currentId <- targetId
        currentStmts <- ResizeArray()

    member _.StartBlock(id: BlockId) =
        currentId <- id
        currentStmts <- ResizeArray()

    member _.CurrentBlockId = currentId
    member _.GetBlocks() = Seq.toList blocks
    member _.FreshVar(prefix) = gen.FreshVar(prefix)

// ============================================================================
// Free variable computation for Core terms
// ============================================================================

/// Walk expression trees without using the managed call stack. Set/max collectors
/// below are order-independent; each child is visited exactly once.
let private isExprLeaf = function
    | C.ELit _ | C.EFloat _ | C.EString _ | C.EBool _ | C.ENull
    | C.EUndefined | C.EVar _ | C.EFuncAddr _ | C.EEnvGet _ -> true
    | _ -> false

let private foldExpr (visit: 'a -> C.Expr -> 'a) (initial: 'a) (expr: C.Expr) : 'a =
    match expr with
    | _ when isExprLeaf expr -> visit initial expr
    | C.EPrim(_, args) | C.EJsPrim(_, args) | C.EJsNewArray args
    | C.EBuiltin(_, args) | C.ESemanticBuiltin(_, args)
    | C.EIntrinsic(_, args) | C.EMakeClosure(_, args)
        when List.forall isExprLeaf args ->
        let mutable result = visit initial expr
        for child in args do result <- visit result child
        result
    | C.ECall(f, args) | C.ERuntimeCall(f, args) | C.EJsCall(f, args)
    | C.EJsClosureCall(f, args) | C.EInternalClosureCall(f, args, _)
    | C.EPlainClosureCall(f, args, _)
        when isExprLeaf f && List.forall isExprLeaf args ->
        let mutable result = visit (visit initial expr) f
        for child in args do result <- visit result child
        result
    | C.ELoad(_, _, child) | C.EJsPropGet(child, _) | C.EICGet(child, _, _)
    | C.EAllocBox child | C.ELoadBox child when isExprLeaf child ->
        visit (visit initial expr) child
    | C.EJsPropGetDyn(obj, key) when isExprLeaf obj && isExprLeaf key ->
        visit (visit (visit initial expr) obj) key
    | _ ->
        let work = System.Collections.Generic.Stack<C.Expr>()
        work.Push expr
        let mutable result = initial
        while work.Count > 0 do
            let node = work.Pop()
            result <- visit result node
            match node with
            | C.EPrim(_, args) | C.EJsPrim(_, args) | C.EJsNewArray args
            | C.EBuiltin(_, args) | C.ESemanticBuiltin(_, args)
            | C.EIntrinsic(_, args) | C.EMakeClosure(_, args) ->
                for child in args do work.Push child
            | C.ECall(f, args) | C.ERuntimeCall(f, args) | C.EJsCall(f, args)
            | C.EJsClosureCall(f, args) | C.EInternalClosureCall(f, args, _)
            | C.EPlainClosureCall(f, args, _) ->
                work.Push f
                for child in args do work.Push child
            | C.ELoad(_, _, child) | C.EJsPropGet(child, _) | C.EICGet(child, _, _)
            | C.EAllocBox child | C.ELoadBox child -> work.Push child
            | C.EJsPropGetDyn(obj, key) ->
                work.Push obj
                work.Push key
            | C.ELit _ | C.EFloat _ | C.EString _ | C.EBool _ | C.ENull
            | C.EUndefined | C.EVar _ | C.EFuncAddr _ | C.EEnvGet _ -> ()
        result

/// The journal records only additions, so restoring a branch/function/loop
/// scope costs its own definitions rather than copying the entire bound set.
type private FreeVarStep =
    | Visit of C.Term
    | Restore of int
    | OtherBranch of C.Term * Ident option * int
    | JoinBranches of ResizeArray<Ident> * int
    | LetRecFunctions of C.FunDef array * ResizeArray<Ident>
    | EndLetRec of ResizeArray<Ident>
    | VisitFunction of C.FunDef

/// Collect free variables and definite definitions in one traversal. The bound
/// set carries incoming bindings, definite predecessors, and scoped binders;
/// the definite set distinguishes body definitions from letrec names.
let private freeVarsTerm (term: C.Term) (initialBound: Set<Ident>) : Set<Ident> =
    let bound = System.Collections.Generic.HashSet<Ident>(initialBound)
    let defined = System.Collections.Generic.HashSet<Ident>()
    let free = System.Collections.Generic.HashSet<Ident>()
    // false = a bound addition, true = a definite-definition addition.
    let journal = ResizeArray<struct (Ident * bool)>()
    let addBound v =
        if bound.Add v then journal.Add(struct (v, false))
    let addDefinition v =
        if defined.Add v then journal.Add(struct (v, true))
        addBound v
    let restore mark =
        for i = journal.Count - 1 downto mark do
            let struct (v, isDefinition) = journal.[i]
            if isDefinition then defined.Remove v |> ignore
            else bound.Remove v |> ignore
        journal.RemoveRange(mark, journal.Count - mark)
    let visitExpr e =
        foldExpr (fun () -> function
            | C.EVar v when not (bound.Contains v) -> free.Add v |> ignore
            | _ -> ()) () e
    let visitExprs es =
        for e in es do visitExpr e
    let visitStmt = function
        | C.SLet(v, e) ->
            visitExpr e
            addDefinition v
        | C.SSet(v, e) ->
            if not (bound.Contains v) then free.Add v |> ignore
            visitExpr e
        | C.SDo e -> visitExpr e
        | C.SStore(_, ptr, v) -> visitExpr ptr; visitExpr v
        | C.SJsPropSet(obj, _, v) -> visitExpr obj; visitExpr v
        | C.SJsPropSetDyn(obj, key, v) -> visitExpr obj; visitExpr key; visitExpr v
        | C.SStoreBox(b, v) -> visitExpr b; visitExpr v
    let work = System.Collections.Generic.Stack<FreeVarStep>()
    work.Push(Visit term)
    while work.Count > 0 do
        match work.Pop() with
        | Restore mark -> restore mark
        | Visit t ->
            match t with
            | C.THalt e -> visitExpr e
            | C.TSeq(stmts, body) ->
                for stmt in stmts do visitStmt stmt
                work.Push(Visit body)
            | C.TSeqTerm(first, next) ->
                work.Push(Visit next)
                work.Push(Visit first)
            | C.TIfTaggedBool(cond, thn, els)
            | C.TIfRawBool(cond, thn, els) ->
                visitExpr cond
                let mark = journal.Count
                work.Push(OtherBranch(els, None, mark))
                work.Push(Visit thn)
            | C.TBlock body -> work.Push(Visit body)
            | C.TLoop body ->
                let mark = journal.Count
                work.Push(Restore mark)
                work.Push(Visit body)
            | C.TBreak(_, es) | C.TContinue(_, es) | C.TReturn es ->
                visitExprs es
            | C.TLetRec(funs, body) ->
                let functions = List.toArray funs
                let newNames = ResizeArray<Ident>()
                for f in functions do
                    if bound.Add f.Name then
                        journal.Add(struct (f.Name, false))
                        newNames.Add f.Name
                work.Push(LetRecFunctions(functions, newNames))
                work.Push(Visit body)
            | C.TTry(body, exnVar, handler) ->
                let mark = journal.Count
                work.Push(OtherBranch(handler, Some exnVar, mark))
                work.Push(Visit body)
            | C.TThrow(_, payload) -> visitExprs payload
        | OtherBranch(other, binder, mark) ->
            // Only definitions added by this arm can change the outgoing set.
            let firstDefs = ResizeArray<Ident>()
            for i = mark to journal.Count - 1 do
                let struct (v, isDefinition) = journal.[i]
                if isDefinition then firstDefs.Add v
            restore mark
            match binder with
            | Some v -> addBound v
            | None -> ()
            work.Push(JoinBranches(firstDefs, mark))
            work.Push(Visit other)
        | JoinBranches(firstDefs, mark) ->
            // Compact in place before restoring the second arm's facts.
            let mutable sharedCount = 0
            for i = 0 to firstDefs.Count - 1 do
                let v = firstDefs.[i]
                if defined.Contains v then
                    firstDefs.[sharedCount] <- v
                    sharedCount <- sharedCount + 1
            restore mark
            for i = 0 to sharedCount - 1 do addDefinition firstDefs.[i]
        | LetRecFunctions(functions, newNames) ->
            // Body definitions remain live for every function. Names remain
            // bound for the functions, but not for the outgoing continuation.
            work.Push(EndLetRec newNames)
            for i = functions.Length - 1 downto 0 do
                work.Push(VisitFunction functions.[i])
        | VisitFunction f ->
            let mark = journal.Count
            for param in f.Params do addBound param
            match f.Rest with Some r -> addBound r | None -> ()
            work.Push(Restore mark)
            work.Push(Visit f.Body)
        | EndLetRec newNames ->
            for name in newNames do
                if not (defined.Contains name) then bound.Remove name |> ignore
    Set.ofSeq free

/// Collect all EFuncAddr name references in a Core.Expr
let private collectFuncAddrsExpr (e: C.Expr) (acc: Set<Ident>) : Set<Ident> =
    foldExpr (fun names -> function
        | C.EFuncAddr name | C.EMakeClosure(name, _) -> Set.add name names
        | _ -> names) acc e

/// Collect all EFuncAddr name references in a Core.Stmt
let private collectFuncAddrsStmt (s: C.Stmt) (acc: Set<Ident>) : Set<Ident> =
    match s with
    | C.SLet(_, e) | C.SSet(_, e) | C.SDo e -> collectFuncAddrsExpr e acc
    | C.SStore(_, p, v) -> collectFuncAddrsExpr v (collectFuncAddrsExpr p acc)
    | C.SJsPropSet(o, _, v) -> collectFuncAddrsExpr v (collectFuncAddrsExpr o acc)
    | C.SJsPropSetDyn(o, k, v) -> collectFuncAddrsExpr v (collectFuncAddrsExpr k (collectFuncAddrsExpr o acc))
    | C.SStoreBox(b, v) -> collectFuncAddrsExpr v (collectFuncAddrsExpr b acc)

/// Collect all EFuncAddr name references in a Core.Term
let rec private collectFuncAddrsTerm (t: C.Term) (acc: Set<Ident>) : Set<Ident> =
    match t with
    | C.THalt e -> collectFuncAddrsExpr e acc
    | C.TSeq(stmts, term) ->
        let acc' = stmts |> List.fold (fun a s -> collectFuncAddrsStmt s a) acc
        collectFuncAddrsTerm term acc'
    | C.TSeqTerm(t1, t2) -> collectFuncAddrsTerm t2 (collectFuncAddrsTerm t1 acc)
    | C.TIfTaggedBool(c, t, e)
    | C.TIfRawBool(c, t, e) -> collectFuncAddrsTerm e (collectFuncAddrsTerm t (collectFuncAddrsExpr c acc))
    | C.TBlock b | C.TLoop b -> collectFuncAddrsTerm b acc
    | C.TLetRec(fs, b) ->
        let acc' = fs |> List.fold (fun a f -> collectFuncAddrsTerm f.Body a) acc
        collectFuncAddrsTerm b acc'
    | C.TTry(b, _, h) -> collectFuncAddrsTerm h (collectFuncAddrsTerm b acc)
    | C.TReturn vs | C.TBreak(_, vs) | C.TContinue(_, vs) ->
        vs |> List.fold (fun a e -> collectFuncAddrsExpr e a) acc
    | C.TThrow(_, ps) -> ps |> List.fold (fun a e -> collectFuncAddrsExpr e a) acc

let rec private collectShallowFuncAddrsTerm (t: C.Term) (acc: Set<Ident>) : Set<Ident> =
    match t with
    | C.THalt e -> collectFuncAddrsExpr e acc
    | C.TSeq(stmts, term) ->
        let acc' = stmts |> List.fold (fun a s -> collectFuncAddrsStmt s a) acc
        collectShallowFuncAddrsTerm term acc'
    | C.TSeqTerm(t1, t2) -> collectShallowFuncAddrsTerm t2 (collectShallowFuncAddrsTerm t1 acc)
    | C.TIfTaggedBool(c, t, e)
    | C.TIfRawBool(c, t, e) -> collectShallowFuncAddrsTerm e (collectShallowFuncAddrsTerm t (collectFuncAddrsExpr c acc))
    | C.TBlock b | C.TLoop b -> collectShallowFuncAddrsTerm b acc
    | C.TLetRec(_, b) -> collectShallowFuncAddrsTerm b acc
    | C.TTry(b, _, h) -> collectShallowFuncAddrsTerm h (collectShallowFuncAddrsTerm b acc)
    | C.TReturn vs | C.TBreak(_, vs) | C.TContinue(_, vs) ->
        vs |> List.fold (fun a e -> collectFuncAddrsExpr e a) acc
    | C.TThrow(_, ps) -> ps |> List.fold (fun a e -> collectFuncAddrsExpr e a) acc

/// Compute direct captures once, then propagate them only along affected call edges.
/// A full sweep for each newly discovered capture makes a reverse-ordered call chain
/// quadratic even when every function has just one capture.
let private funDefFreeVars (funs: C.FunDef list) (outerLambdaLifted: Map<Ident, LambdaLiftedInfo>) : Map<Ident, Set<Ident>> =
    let functions = List.toArray funs
    let count = functions.Length
    let funNames = funs |> List.map (fun f -> f.Name) |> Set.ofList
    let indices = System.Collections.Generic.Dictionary<Ident, int>(count)
    for i = 0 to count - 1 do
        indices.Add(functions.[i].Name, i)
    let bound = Array.init count (fun i ->
        let f = functions.[i]
        let locals = match f.Rest with Some r -> Set.add r (Set.ofList f.Params) | None -> Set.ofList f.Params
        if Set.isEmpty locals then funNames else Set.union funNames locals)
    let captures = Array.init count (fun i -> freeVarsTerm functions.[i].Body bound.[i])
    let callers = Array.init count (fun _ -> ResizeArray<int>())
    // A lone function cannot acquire any new captures from its own calls.
    // Only scan for callees if a sibling or an outer lifted function exists.
    if count > 1 || not outerLambdaLifted.IsEmpty then
        for i = 0 to count - 1 do
            for callee in collectFuncAddrsTerm functions.[i].Body Set.empty do
                match indices.TryGetValue callee with
                | true, calleeIndex -> callers.[calleeIndex].Add i
                | _ ->
                    match Map.tryFind callee outerLambdaLifted with
                    | Some info ->
                        let extra = info.Captures |> List.fold (fun acc c ->
                            if Set.contains c bound.[i] then acc else Set.add c acc) Set.empty
                        captures.[i] <- Set.union captures.[i] extra
                    | None -> ()
    let queue = System.Collections.Generic.Queue<int>()
    let queued = Array.create count true
    for i = 0 to count - 1 do queue.Enqueue i
    while queue.Count > 0 do
        let callee = queue.Dequeue()
        queued.[callee] <- false
        if not (Set.isEmpty captures.[callee]) then
            for caller in callers.[callee] do
                let current = captures.[caller]
                // Iterate the callee's captures, not the (often much larger) set
                // of all sibling names plus caller parameters.
                let extra = captures.[callee] |> Set.filter (fun v -> not (Set.contains v bound.[caller]))
                let next = Set.union current extra
                if next <> current then
                    captures.[caller] <- next
                    if not queued.[caller] then
                        queued.[caller] <- true
                        queue.Enqueue caller
    functions |> Array.mapi (fun i f -> f.Name, captures.[i]) |> Map.ofArray

// ============================================================================
// Variable renaming for extracted function bodies
// ============================================================================

/// Collect all SLet-defined variable names in a Core.Term
let rec private collectSLetVarsTerm (t: C.Term) : Set<Ident> =
    match t with
    | C.THalt _ | C.TBreak _ | C.TContinue _ | C.TThrow _ | C.TReturn _ -> Set.empty
    | C.TSeq(stmts, term) ->
        let defs =
            stmts |> List.fold (fun a s ->
                match s with
                | C.SLet(v, _) -> Set.add v a
                | _ -> a) Set.empty
        Set.union defs (collectSLetVarsTerm term)
    | C.TSeqTerm(t1, t2) -> Set.union (collectSLetVarsTerm t1) (collectSLetVarsTerm t2)
    | C.TIfTaggedBool(_, thn, els)
    | C.TIfRawBool(_, thn, els) -> Set.union (collectSLetVarsTerm thn) (collectSLetVarsTerm els)
    | C.TBlock body | C.TLoop body -> collectSLetVarsTerm body
    | C.TLetRec(_, body) ->
        // Only recurse into the body continuation, NOT into function bodies.
        // Variables SLet-defined inside nested function bodies are locals of THOSE
        // functions, not of the current scope. Renaming them via prefixLocalVars
        // would break free variable references in the outer scope.
        collectSLetVarsTerm body
    | C.TTry(body, exnVar, handler) ->
        Set.add exnVar (Set.union (collectSLetVarsTerm body) (collectSLetVarsTerm handler))

/// Rename variables in a Core.Expr according to a renaming map
let rec private renameExpr (m: Map<Ident, Ident>) (e: C.Expr) : C.Expr =
    let re = renameExpr m
    match e with
    | C.EVar v -> C.EVar(Map.tryFind v m |> Option.defaultValue v)
    | C.ELit _ | C.EFloat _ | C.EString _ | C.EBool _ | C.ENull | C.EUndefined
    | C.EFuncAddr _ | C.EEnvGet _ -> e
    | C.EPrim(op, args) -> C.EPrim(op, List.map re args)
    | C.EJsPrim(op, args) -> C.EJsPrim(op, List.map re args)
    | C.ELoad(w, k, ptr) -> C.ELoad(w, k, re ptr)
    | C.EJsPropGet(obj, prop) -> C.EJsPropGet(re obj, prop)
    | C.EJsPropGetDyn(obj, key) -> C.EJsPropGetDyn(re obj, re key)
    | C.EJsNewArray elems -> C.EJsNewArray(List.map re elems)
    | C.EICGet(obj, h, ic) -> C.EICGet(re obj, h, ic)
    | C.ECall(f, args) -> C.ECall(re f, List.map re args)
    | C.ERuntimeCall(f, args) -> C.ERuntimeCall(re f, List.map re args)
    | C.EJsCall(f, args) -> C.EJsCall(re f, List.map re args)
    | C.EJsClosureCall(f, args) -> C.EJsClosureCall(re f, List.map re args)
    | C.EInternalClosureCall(f, args, result) -> C.EInternalClosureCall(re f, List.map re args, result)
    | C.EPlainClosureCall(f, args, result) -> C.EPlainClosureCall(re f, List.map re args, result)
    | C.EBuiltin(name, args) -> C.EBuiltin(name, List.map re args)
    | C.ESemanticBuiltin(builtin, args) -> C.ESemanticBuiltin(builtin, List.map re args)
    | C.EIntrinsic(intr, args) -> C.EIntrinsic(intr, List.map re args)
    | C.EMakeClosure(f, caps) -> C.EMakeClosure(f, List.map re caps)
    | C.EAllocBox v -> C.EAllocBox(re v)
    | C.ELoadBox v -> C.ELoadBox(re v)

/// Rename variables in a Core.Stmt
let private renameStmt (m: Map<Ident, Ident>) (s: C.Stmt) : C.Stmt =
    let re = renameExpr m
    let rv v = Map.tryFind v m |> Option.defaultValue v
    match s with
    | C.SLet(v, e) -> C.SLet(rv v, re e)
    | C.SSet(v, e) -> C.SSet(rv v, re e)
    | C.SDo e -> C.SDo(re e)
    | C.SStore(w, p, v) -> C.SStore(w, re p, re v)
    | C.SJsPropSet(obj, prop, v) -> C.SJsPropSet(re obj, prop, re v)
    | C.SJsPropSetDyn(obj, key, v) -> C.SJsPropSetDyn(re obj, re key, re v)
    | C.SStoreBox(b, v) -> C.SStoreBox(re b, re v)

/// Rename variables in a Core.Term
let rec private renameTerm (m: Map<Ident, Ident>) (t: C.Term) : C.Term =
    let re = renameExpr m
    let rt = renameTerm m
    let rv v = Map.tryFind v m |> Option.defaultValue v
    match t with
    | C.THalt e -> C.THalt(re e)
    | C.TSeq(stmts, term) -> C.TSeq(List.map (renameStmt m) stmts, rt term)
    | C.TSeqTerm(t1, t2) -> C.TSeqTerm(rt t1, rt t2)
    | C.TIfTaggedBool(cond, thn, els) -> C.TIfTaggedBool(re cond, rt thn, rt els)
    | C.TIfRawBool(cond, thn, els) -> C.TIfRawBool(re cond, rt thn, rt els)
    | C.TBlock body -> C.TBlock(rt body)
    | C.TLoop body -> C.TLoop(rt body)
    | C.TBreak(d, vs) -> C.TBreak(d, List.map re vs)
    | C.TContinue(d, vs) -> C.TContinue(d, List.map re vs)
    | C.TReturn vs -> C.TReturn(List.map re vs)
    | C.TLetRec(funs, body) ->
        let funs' = funs |> List.map (fun f ->
            { f with C.FunDef.Body = rt f.Body })
        C.TLetRec(funs', rt body)
    | C.TTry(body, exnVar, handler) -> C.TTry(rt body, rv exnVar, renameTerm (Map.add exnVar (rv exnVar) m) handler)
    | C.TThrow(tag, payload) -> C.TThrow(tag, List.map re payload)

/// A fresh variable renaming `v`: it holds what `v` holds.
let private renamedVar (gen: FreshGen) (v: Ident) : Ident =
    let fresh = gen.FreshVar(Ident.name v)
    Ident.renamed v (Ident.name fresh) (Ident.ns fresh)

/// Prefix locally-defined variables in an extracted function body so its
/// binders cannot collide with captures or outer-scope names.
/// `excludeVars` become parameters and must keep their names.
let private prefixLocalVars (gen: FreshGen) (excludeVars: Set<Ident>) (body: C.Term) : C.Term =
    let locals = Set.difference (collectSLetVarsTerm body) excludeVars
    if Set.isEmpty locals then body
    else
        let m = locals |> Set.fold (fun acc v -> Map.add v (renamedVar gen v) acc) Map.empty
        renameTerm m body

/// Find the maximum EEnvGet slot index used in a Core.Expr (-1 if none)
let private maxEnvGetExpr (e: C.Expr) : int =
    foldExpr (fun maximum -> function C.EEnvGet slot -> max maximum slot | _ -> maximum) -1 e

let private maxEnvGetStmt (s: C.Stmt) : int =
    match s with
    | C.SLet(_, e) | C.SSet(_, e) | C.SDo e -> maxEnvGetExpr e
    | C.SStore(_, p, v) -> max (maxEnvGetExpr p) (maxEnvGetExpr v)
    | C.SJsPropSet(o, _, v) -> max (maxEnvGetExpr o) (maxEnvGetExpr v)
    | C.SJsPropSetDyn(o, k, v) -> max (maxEnvGetExpr o) (max (maxEnvGetExpr k) (maxEnvGetExpr v))
    | C.SStoreBox(b, v) -> max (maxEnvGetExpr b) (maxEnvGetExpr v)

let rec private maxEnvGetTerm (t: C.Term) : int =
    match t with
    | C.THalt e -> maxEnvGetExpr e
    | C.TSeq(stmts, term) ->
        let sMax = stmts |> List.fold (fun a s -> max a (maxEnvGetStmt s)) -1
        max sMax (maxEnvGetTerm term)
    | C.TSeqTerm(t1, t2) -> max (maxEnvGetTerm t1) (maxEnvGetTerm t2)
    | C.TIfTaggedBool(c, t, e)
    | C.TIfRawBool(c, t, e) -> max (maxEnvGetExpr c) (max (maxEnvGetTerm t) (maxEnvGetTerm e))
    | C.TBlock b | C.TLoop b -> maxEnvGetTerm b
    | C.TLetRec(fs, b) ->
        let fMax = fs |> List.fold (fun a f -> max a (maxEnvGetTerm f.Body)) -1
        max fMax (maxEnvGetTerm b)
    | C.TTry(b, _, h) -> max (maxEnvGetTerm b) (maxEnvGetTerm h)
    | C.TReturn vs | C.TBreak(_, vs) | C.TContinue(_, vs) ->
        vs |> List.fold (fun a e -> max a (maxEnvGetExpr e)) -1
    | C.TThrow(_, ps) -> ps |> List.fold (fun a e -> max a (maxEnvGetExpr e)) -1

/// Find the max EMakeClosure capture count for any function in the given names set.
/// This gives the shared env size from ClosureConvert.
let rec private maxMakeClosureCapsExpr (names: Set<Ident>) (e: C.Expr) : int =
    match e with
    | C.EMakeClosure(name, caps) when Set.contains name names -> List.length caps
    | C.EMakeClosure(_, caps) ->
        caps |> List.fold (fun a c -> max a (maxMakeClosureCapsExpr names c)) 0
    | C.ECall(f, args) | C.ERuntimeCall(f, args) | C.EJsCall(f, args) | C.EJsClosureCall(f, args) | C.EInternalClosureCall(f, args, _) | C.EPlainClosureCall(f, args, _) ->
        args |> List.fold (fun a x -> max a (maxMakeClosureCapsExpr names x)) (maxMakeClosureCapsExpr names f)
    | C.EPrim(_, args) | C.EJsPrim(_, args) | C.EJsNewArray args
    | C.EBuiltin(_, args) | C.ESemanticBuiltin(_, args) | C.EIntrinsic(_, args) ->
        args |> List.fold (fun a x -> max a (maxMakeClosureCapsExpr names x)) 0
    | C.ELoad(_, _, ptr) | C.EAllocBox ptr | C.ELoadBox ptr -> maxMakeClosureCapsExpr names ptr
    | _ -> 0
let private maxMakeClosureCapsStmt (names: Set<Ident>) (s: C.Stmt) : int =
    match s with
    | C.SLet(_, e) | C.SSet(_, e) | C.SDo e -> maxMakeClosureCapsExpr names e
    | C.SStore(_, p, v) -> max (maxMakeClosureCapsExpr names p) (maxMakeClosureCapsExpr names v)
    | C.SJsPropSet(o, _, v) -> max (maxMakeClosureCapsExpr names o) (maxMakeClosureCapsExpr names v)
    | C.SJsPropSetDyn(o, k, v) -> max (maxMakeClosureCapsExpr names o) (max (maxMakeClosureCapsExpr names k) (maxMakeClosureCapsExpr names v))
    | C.SStoreBox(b, v) -> max (maxMakeClosureCapsExpr names b) (maxMakeClosureCapsExpr names v)
let rec private maxMakeClosureCapsTerm (names: Set<Ident>) (t: C.Term) : int =
    match t with
    | C.THalt e -> maxMakeClosureCapsExpr names e
    | C.TSeq(stmts, term) ->
        let sMax = stmts |> List.fold (fun a s -> max a (maxMakeClosureCapsStmt names s)) 0
        max sMax (maxMakeClosureCapsTerm names term)
    | C.TSeqTerm(t1, t2) -> max (maxMakeClosureCapsTerm names t1) (maxMakeClosureCapsTerm names t2)
    | C.TIfTaggedBool(c, t, e)
    | C.TIfRawBool(c, t, e) -> max (maxMakeClosureCapsExpr names c) (max (maxMakeClosureCapsTerm names t) (maxMakeClosureCapsTerm names e))
    | C.TLetRec(fs, b) ->
        let fMax = fs |> List.fold (fun a f -> max a (maxMakeClosureCapsTerm names f.Body)) 0
        max fMax (maxMakeClosureCapsTerm names b)
    | _ -> 0

let private blocksContainEnvGet (blocks: CoreBlock list) : bool =
    blocks
    |> List.exists (fun b ->
        b.Stmts
        |> List.exists (function
            | SLet(_, EEnvGet _) -> true
            | _ -> false))

let private formatCoreExpr (e: C.Expr) : string =
    match e with
    | C.EVar v -> sprintf "EVar(%s)" (Ident.toLabel v)
    | C.EEnvGet slot -> sprintf "EEnvGet(%d)" slot
    | C.EFuncAddr f -> sprintf "EFuncAddr(%s)" (Ident.toLabel f)
    | C.EMakeClosure(f, caps) -> sprintf "EMakeClosure(%s,%d caps)" (Ident.toLabel f) caps.Length
    | C.ECall(C.EFuncAddr f, args) -> sprintf "ECall(EFuncAddr(%s),%d args)" (Ident.toLabel f) args.Length
    | C.ECall(_, args) -> sprintf "ECall(%d args)" args.Length
    | C.ERuntimeCall(C.EFuncAddr f, args) -> sprintf "ERuntimeCall(EFuncAddr(%s),%d args)" (Ident.toLabel f) args.Length
    | C.ERuntimeCall(_, args) -> sprintf "ERuntimeCall(%d args)" args.Length
    | C.EJsCall(C.EFuncAddr f, args) -> sprintf "EJsCall(EFuncAddr(%s),%d args)" (Ident.toLabel f) args.Length
    | C.EJsCall(_, args) -> sprintf "EJsCall(%d args)" args.Length
    | C.EJsClosureCall(_, args) -> sprintf "EJsClosureCall(%d args)" args.Length
    | C.EInternalClosureCall(_, args, _) -> sprintf "EInternalClosureCall(%d args)" args.Length
    | C.EPlainClosureCall(_, args, _) -> sprintf "EPlainClosureCall(%d args)" args.Length
    | C.EJsPropGet(_, p) -> sprintf "EJsPropGet(%s)" p
    | C.EICGet(_, _, _) -> "EICGet"
    | C.EBuiltin(name, args) -> sprintf "EBuiltin(%s,%d args)" name args.Length
    | C.ESemanticBuiltin(builtin, args) -> sprintf "ESemanticBuiltin(%s,%s,%d args)" (HighLang.semanticDomainName builtin.Domain) builtin.Name args.Length
    | C.EIntrinsic(_, args) -> sprintf "EIntrinsic(%d args)" args.Length
    | C.EPrim(_, args) -> sprintf "EPrim(%d args)" args.Length
    | C.EJsPrim(_, args) -> sprintf "EJsPrim(%d args)" args.Length
    | C.EJsNewArray elems -> sprintf "EJsNewArray(%d elems)" elems.Length
    | C.ELoad(_, _, _) -> "ELoad"
    | C.EAllocBox _ -> "EAllocBox"
    | C.ELoadBox _ -> "ELoadBox"
    | C.EJsPropGetDyn(_, _) -> "EJsPropGetDyn"
    | C.ELit n -> sprintf "ELit(%d)" n
    | C.EFloat _ -> "EFloat"
    | C.EString s -> sprintf "EString(%d)" s.Length
    | C.EBool b -> sprintf "EBool(%b)" b
    | C.ENull -> "ENull"
    | C.EUndefined -> "EUndefined"

let private formatCoreStmt (s: C.Stmt) : string =
    match s with
    | C.SLet(v, e) -> sprintf "SLet(%s,%s)" (Ident.toLabel v) (formatCoreExpr e)
    | C.SSet(v, e) -> sprintf "SSet(%s,%s)" (Ident.toLabel v) (formatCoreExpr e)
    | C.SDo e -> sprintf "SDo(%s)" (formatCoreExpr e)
    | C.SStore(_, _, v) -> sprintf "SStore(%s)" (formatCoreExpr v)
    | C.SJsPropSet(_, p, v) -> sprintf "SJsPropSet(%s,%s)" p (formatCoreExpr v)
    | C.SJsPropSetDyn(_, _, v) -> sprintf "SJsPropSetDyn(%s)" (formatCoreExpr v)
    | C.SStoreBox(_, v) -> sprintf "SStoreBox(%s)" (formatCoreExpr v)

let private dumpCoreTermEnvGetStmts (prefix: string) (t: C.Term) =
    let rec loop term =
        match term with
        | C.THalt _ | C.TBreak _ | C.TContinue _ | C.TReturn _ | C.TThrow _ -> ()
        | C.TSeq(stmts, next) ->
            for s in stmts do
                match s with
                | C.SLet(_, C.EEnvGet _)
                | C.SSet(_, C.EEnvGet _)
                | C.SDo(C.EEnvGet _) ->
                    eprintfn "%s %s" prefix (formatCoreStmt s)
                | _ -> ()
            loop next
        | C.TSeqTerm(t1, t2) -> loop t1; loop t2
        | C.TIfTaggedBool(_, thn, els)
        | C.TIfRawBool(_, thn, els) -> loop thn; loop els
        | C.TBlock body | C.TLoop body -> loop body
        | C.TLetRec(funs, body) ->
            for f in funs do loop f.Body
            loop body
        | C.TTry(body, _, handler) -> loop body; loop handler
    loop t

/// Collect all EMakeClosure target names in a Core.Expr
let private collectClosureTargetsExpr (e: C.Expr) (acc: Set<Ident>) : Set<Ident> =
    foldExpr (fun names -> function C.EMakeClosure(name, _) -> Set.add name names | _ -> names) acc e

/// Collect all EMakeClosure target names in a Core.Stmt
let private collectClosureTargetsStmt (s: C.Stmt) (acc: Set<Ident>) : Set<Ident> =
    match s with
    | C.SLet(_, e) | C.SSet(_, e) | C.SDo e -> collectClosureTargetsExpr e acc
    | C.SStore(_, p, v) -> collectClosureTargetsExpr v (collectClosureTargetsExpr p acc)
    | C.SJsPropSet(o, _, v) -> collectClosureTargetsExpr v (collectClosureTargetsExpr o acc)
    | C.SJsPropSetDyn(o, k, v) -> collectClosureTargetsExpr v (collectClosureTargetsExpr k (collectClosureTargetsExpr o acc))
    | C.SStoreBox(b, v) -> collectClosureTargetsExpr v (collectClosureTargetsExpr b acc)

/// Collect all EMakeClosure target names in a Core.Term
let rec private collectClosureTargetsTerm (t: C.Term) (acc: Set<Ident>) : Set<Ident> =
    match t with
    | C.THalt e -> collectClosureTargetsExpr e acc
    | C.TSeq(stmts, term) ->
        let acc' = stmts |> List.fold (fun a s -> collectClosureTargetsStmt s a) acc
        collectClosureTargetsTerm term acc'
    | C.TSeqTerm(t1, t2) -> collectClosureTargetsTerm t2 (collectClosureTargetsTerm t1 acc)
    | C.TIfTaggedBool(c, t, e)
    | C.TIfRawBool(c, t, e) -> collectClosureTargetsTerm e (collectClosureTargetsTerm t (collectClosureTargetsExpr c acc))
    | C.TBlock b | C.TLoop b -> collectClosureTargetsTerm b acc
    | C.TLetRec(fs, b) ->
        let acc' = fs |> List.fold (fun a f -> collectClosureTargetsTerm f.Body a) acc
        collectClosureTargetsTerm b acc'
    | C.TTry(b, _, h) -> collectClosureTargetsTerm h (collectClosureTargetsTerm b acc)
    | C.TReturn vs | C.TBreak(_, vs) | C.TContinue(_, vs) ->
        vs |> List.fold (fun a e -> collectClosureTargetsExpr e a) acc
    | C.TThrow(_, ps) -> ps |> List.fold (fun a e -> collectClosureTargetsExpr e a) acc

let rec private collectShallowClosureTargetsTerm (t: C.Term) (acc: Set<Ident>) : Set<Ident> =
    match t with
    | C.THalt e -> collectClosureTargetsExpr e acc
    | C.TSeq(stmts, term) ->
        let acc' = stmts |> List.fold (fun a s -> collectClosureTargetsStmt s a) acc
        collectShallowClosureTargetsTerm term acc'
    | C.TSeqTerm(t1, t2) -> collectShallowClosureTargetsTerm t2 (collectShallowClosureTargetsTerm t1 acc)
    | C.TIfTaggedBool(c, t, e)
    | C.TIfRawBool(c, t, e) -> collectShallowClosureTargetsTerm e (collectShallowClosureTargetsTerm t (collectClosureTargetsExpr c acc))
    | C.TBlock b | C.TLoop b -> collectShallowClosureTargetsTerm b acc
    | C.TLetRec(_, b) -> collectShallowClosureTargetsTerm b acc
    | C.TTry(b, _, h) -> collectShallowClosureTargetsTerm h (collectShallowClosureTargetsTerm b acc)
    | C.TReturn vs | C.TBreak(_, vs) | C.TContinue(_, vs) ->
        vs |> List.fold (fun a e -> collectClosureTargetsExpr e a) acc
    | C.TThrow(_, ps) -> ps |> List.fold (fun a e -> collectClosureTargetsExpr e a) acc

/// Collect direct label calls that use an explicit function address.
let private collectDirectCallsExpr (e: C.Expr) (acc: Set<Ident>) : Set<Ident> =
    foldExpr (fun names -> function
        | C.ECall(C.EFuncAddr name, _)
        | C.ERuntimeCall(C.EFuncAddr name, _)
        | C.EJsCall(C.EFuncAddr name, _) -> Set.add name names
        | _ -> names) acc e

let private collectDirectCallsStmt (s: C.Stmt) (acc: Set<Ident>) : Set<Ident> =
    match s with
    | C.SLet(_, e) | C.SSet(_, e) | C.SDo e -> collectDirectCallsExpr e acc
    | C.SStore(_, p, v) -> collectDirectCallsExpr v (collectDirectCallsExpr p acc)
    | C.SJsPropSet(o, _, v) -> collectDirectCallsExpr v (collectDirectCallsExpr o acc)
    | C.SJsPropSetDyn(o, k, v) -> collectDirectCallsExpr v (collectDirectCallsExpr k (collectDirectCallsExpr o acc))
    | C.SStoreBox(b, v) -> collectDirectCallsExpr v (collectDirectCallsExpr b acc)

let rec private collectDirectCallsTerm (t: C.Term) (acc: Set<Ident>) : Set<Ident> =
    match t with
    | C.THalt e -> collectDirectCallsExpr e acc
    | C.TSeq(stmts, term) ->
        let acc' = stmts |> List.fold (fun a s -> collectDirectCallsStmt s a) acc
        collectDirectCallsTerm term acc'
    | C.TSeqTerm(t1, t2) -> collectDirectCallsTerm t2 (collectDirectCallsTerm t1 acc)
    | C.TIfTaggedBool(c, t, e)
    | C.TIfRawBool(c, t, e) -> collectDirectCallsTerm e (collectDirectCallsTerm t (collectDirectCallsExpr c acc))
    | C.TBlock b | C.TLoop b -> collectDirectCallsTerm b acc
    | C.TLetRec(fs, b) ->
        let acc' = fs |> List.fold (fun a f -> collectDirectCallsTerm f.Body a) acc
        collectDirectCallsTerm b acc'
    | C.TTry(b, _, h) -> collectDirectCallsTerm h (collectDirectCallsTerm b acc)
    | C.TReturn vs | C.TBreak(_, vs) | C.TContinue(_, vs) ->
        vs |> List.fold (fun a e -> collectDirectCallsExpr e a) acc
    | C.TThrow(_, ps) -> ps |> List.fold (fun a e -> collectDirectCallsExpr e a) acc

/// Unlike collectDirectCallsTerm, ignore nested LetRec function bodies. They
/// compile separately, so their calls are not direct calls from this CFG.
let rec private collectShallowDirectCallsTerm (t: C.Term) (acc: Set<Ident>) : Set<Ident> =
    match t with
    | C.THalt e -> collectDirectCallsExpr e acc
    | C.TSeq(stmts, term) ->
        let acc' = stmts |> List.fold (fun a s -> collectDirectCallsStmt s a) acc
        collectShallowDirectCallsTerm term acc'
    | C.TSeqTerm(t1, t2) -> collectShallowDirectCallsTerm t2 (collectShallowDirectCallsTerm t1 acc)
    | C.TIfTaggedBool(c, t, e)
    | C.TIfRawBool(c, t, e) -> collectShallowDirectCallsTerm e (collectShallowDirectCallsTerm t (collectDirectCallsExpr c acc))
    | C.TBlock b | C.TLoop b -> collectShallowDirectCallsTerm b acc
    | C.TLetRec(_, b) ->
        // Only recurse into the continuation body, NOT into function bodies.
        collectShallowDirectCallsTerm b acc
    | C.TTry(b, _, h) -> collectShallowDirectCallsTerm h (collectShallowDirectCallsTerm b acc)
    | C.TReturn vs | C.TBreak(_, vs) | C.TContinue(_, vs) ->
        vs |> List.fold (fun a e -> collectDirectCallsExpr e a) acc
    | C.TThrow(_, ps) -> ps |> List.fold (fun a e -> collectDirectCallsExpr e a) acc

// ============================================================================
// Control frame stack for Block/Loop
// ============================================================================

type CtrlFrame =
    // `tryDepth` is the number of enclosing try regions (ConvertCtx.TryStack length)
    // at the frame: a jump to the frame from deeper inside pops the catch frames of
    // the try regions it leaves.
    | BlockFrame of breakTarget: BlockId * resultVar: Ident * tryDepth: int
    | LoopFrame of loopHead: BlockId * breakTarget: BlockId * resultVar: Ident * tryDepth: int

// ============================================================================
// Try region tracking
// ============================================================================

type TryInfo = {
    HandlerBlock: BlockId
}


type ConvertCtx = {
    Gen: FreshGen
    Builder: BlockBuilder
    CtrlStack: CtrlFrame list
    CtrlDepth: int
    TryStack: TryInfo list
    TryDepth: int
    ExtraFunctions: ResizeArray<CoreFunDef>
    /// Lambda-lifted functions: name → capture params and original call-shape metadata.
    LambdaLifted: Map<Ident, LambdaLiftedInfo>
    /// Extra captures to append to EMakeClosure for closure-only functions
    /// that call lambda-lifted siblings. Maps function name → captures list.
    ClosureExtraCaptures: Map<Ident, Ident list>
    /// Renamed extracted functions: original name → unique name (prevents label collisions
    /// when multiple LetRec scopes define functions with the same name, e.g. inner "get")
    FuncRenames: Map<Ident, Ident>
    /// Track all function names already used as code labels to detect collisions
    UsedFuncNames: System.Collections.Generic.HashSet<Ident>
}

/// Resolve a function name through the rename map
let private resolveFunc (ctx: ConvertCtx) (name: Ident) =
    match Map.tryFind name ctx.FuncRenames with Some n -> n | None -> name

/// Get a unique label name for an extracted function, renaming only on collision
let private uniqueFuncLabel (ctx: ConvertCtx) (name: Ident) : Ident =
    if ctx.UsedFuncNames.Add(name) then name  // first use — no collision
    else  // collision — generate unique name
        let fresh = ctx.Gen.FreshVar(Ident.name name + "$u")
        let unique = Ident.renamed name (Ident.name fresh) (Ident.ns fresh)
        ctx.UsedFuncNames.Add(unique) |> ignore
        unique

// ============================================================================
// Core.Expr → CfgIR.Atom
// ============================================================================

/// The temporary for the result of `e` when the call states what it returns: a call of a function
/// by name (a renaming of the name, which states what calls of it return), or a closure call whose
/// node carries the called function's result kind (closure conversion puts it there).
let private callResultTemp (ctx: ConvertCtx) (e: C.Expr) : Ident option =
    match e with
    | C.ECall(C.EFuncAddr f, _) | C.ERuntimeCall(C.EFuncAddr f, _) -> Some (renamedVar ctx.Gen f)
    | C.EPlainClosureCall(_, _, ValueSome kind) | C.EInternalClosureCall(_, _, ValueSome kind) ->
        Some (ctx.Builder.FreshVar "r" |> Ident.withKind kind)
    | _ -> None

let private atomicExpr = function
    | C.ELit _ | C.EFloat _ | C.EString _ | C.EBool _ | C.ENull | C.EUndefined | C.EVar _ -> true
    | _ -> false

let private atomExpr = function
    | AInt n -> C.ELit n
    | AFloat f -> C.EFloat f
    | AString s -> C.EString s
    | ABool b -> C.EBool b
    | ANull -> C.ENull
    | AUndefined -> C.EUndefined
    | AVar v -> C.EVar v

/// The direct-call address is syntax, not an evaluated argument: preserve it
/// while evaluating the remaining children in source order.
let private exprChildren = function
    | C.EPrim(_, args) | C.EJsPrim(_, args) | C.EJsNewArray args
    | C.ESemanticBuiltin(_, args) | C.EIntrinsic(_, args) | C.EMakeClosure(_, args) -> args
    | C.ECall(C.EFuncAddr _, args) | C.ERuntimeCall(C.EFuncAddr _, args)
    | C.EJsCall(C.EFuncAddr _, args) -> args
    | C.ECall(f, args) | C.ERuntimeCall(f, args) | C.EJsCall(f, args)
    | C.EJsClosureCall(f, args) | C.EInternalClosureCall(f, args, _)
    | C.EPlainClosureCall(f, args, _) -> f :: args
    | C.ELoad(_, _, ptr) | C.EJsPropGet(ptr, _) | C.EICGet(ptr, _, _)
    | C.EAllocBox ptr | C.ELoadBox ptr -> [ptr]
    | C.EJsPropGetDyn(obj, key) -> [obj; key]
    | _ -> []

let private withAtomicChildren (e: C.Expr) (atoms: Atom list) : C.Expr =
    let xs = List.map atomExpr atoms
    match e with
    | C.EPrim(op, _) -> C.EPrim(op, xs)
    | C.EJsPrim(op, _) -> C.EJsPrim(op, xs)
    | C.EJsNewArray _ -> C.EJsNewArray xs
    | C.ESemanticBuiltin(b, _) -> C.ESemanticBuiltin(b, xs)
    | C.EIntrinsic(intr, _) -> C.EIntrinsic(intr, xs)
    | C.EMakeClosure(f, _) -> C.EMakeClosure(f, xs)
    | C.ECall(C.EFuncAddr f, _) -> C.ECall(C.EFuncAddr f, xs)
    | C.ERuntimeCall(C.EFuncAddr f, _) -> C.ERuntimeCall(C.EFuncAddr f, xs)
    | C.EJsCall(C.EFuncAddr f, _) -> C.EJsCall(C.EFuncAddr f, xs)
    | C.ECall _ -> C.ECall(List.head xs, List.tail xs)
    | C.ERuntimeCall _ -> C.ERuntimeCall(List.head xs, List.tail xs)
    | C.EJsCall _ -> C.EJsCall(List.head xs, List.tail xs)
    | C.EJsClosureCall _ -> C.EJsClosureCall(List.head xs, List.tail xs)
    | C.EInternalClosureCall(_, _, kind) -> C.EInternalClosureCall(List.head xs, List.tail xs, kind)
    | C.EPlainClosureCall(_, _, kind) -> C.EPlainClosureCall(List.head xs, List.tail xs, kind)
    | C.ELoad(w, k, _) -> C.ELoad(w, k, List.head xs)
    | C.EJsPropGet(_, prop) -> C.EJsPropGet(List.head xs, prop)
    | C.EICGet(_, h, ic) -> C.EICGet(List.head xs, h, ic)
    | C.EAllocBox _ -> C.EAllocBox(List.head xs)
    | C.ELoadBox _ -> C.ELoadBox(List.head xs)
    | C.EJsPropGetDyn _ -> C.EJsPropGetDyn(List.head xs, List.head (List.tail xs))
    | _ -> invalidOp "Expected a complex Core expression with children"

type private ExprStep =
    | EvaluateExpr of C.Expr
    | FinishExpr of Ident * C.Expr * int

let rec exprToAtom (ctx: ConvertCtx) (e: C.Expr) : Atom =
    let bb = ctx.Builder
    let simple = function
        | C.ELit n -> AInt n
        | C.EFloat f -> AFloat f
        | C.EString s -> AString s
        | C.EBool b -> ABool b
        | C.ENull -> ANull
        | C.EUndefined -> AUndefined
        | C.EVar v -> AVar v
        | _ -> invalidOp "Expected an atomic Core expression"
    if atomicExpr e then simple e
    else
        let children = exprChildren e
        if List.forall atomicExpr children then
            let r = defaultArg (callResultTemp ctx e) (bb.FreshVar "r")
            emitExprAsStmt ctx r e
            AVar r
        else
            // Only nested expressions need this work stack. Flat calls/argument
            // lists keep the direct path without rebuilding their operands.
            let work = System.Collections.Generic.Stack<ExprStep>()
            let values = System.Collections.Generic.Stack<Atom>()
            work.Push(EvaluateExpr e)
            while work.Count > 0 do
                match work.Pop() with
                | EvaluateExpr child when atomicExpr child -> values.Push(simple child)
                | EvaluateExpr child ->
                    match child with
                    | C.EBuiltin(name, _) ->
                        failwithf "CoreToCFG requires explicit ESemanticBuiltin nodes before lowering; found legacy builtin '%s'" name
                    | _ ->
                        let r = defaultArg (callResultTemp ctx child) (bb.FreshVar "r")
                        let children = exprChildren child
                        if List.forall atomicExpr children then
                            emitExprAsStmt ctx r child
                            values.Push(AVar r)
                        else
                            work.Push(FinishExpr(r, child, children.Length))
                            for operand in List.rev children do work.Push(EvaluateExpr operand)
                | FinishExpr(r, child, count) ->
                    let mutable atoms = []
                    for _ in 1 .. count do atoms <- values.Pop() :: atoms
                    emitExprAsStmt ctx r (withAtomicChildren child atoms)
                    values.Push(AVar r)
            values.Pop()

/// Emit a Core.Expr as a CfgIR statement that binds the result to `r`.
and emitExprAsStmt (ctx: ConvertCtx) (r: Ident) (e: C.Expr) : unit =
    let bb = ctx.Builder
    match e with
    | C.ELit _ | C.EFloat _ | C.EString _ | C.EBool _ | C.ENull | C.EUndefined | C.EVar _ ->
        bb.Emit(SLet([r], EAtom(exprToAtom ctx e)))
    | C.EPrim(op, args) ->
        let argAtoms = args |> List.map (exprToAtom ctx)
        bb.Emit(SLet([r], EOp(op, argAtoms)))
    | C.EJsPrim(op, args) ->
        let argAtoms = args |> List.map (exprToAtom ctx)
        bb.Emit(SLet([r], EJsOp(op, argAtoms)))
    | C.ELoad(w, k, ptr) ->
        let p = exprToAtom ctx ptr
        bb.Emit(SLet([r], ELoad(w, k, p)))
    | C.EJsPropGet(obj, prop) ->
        let o = exprToAtom ctx obj
        bb.Emit(SLet([r], EJsPropGet(o, prop)))
    | C.EJsPropGetDyn(obj, key) ->
        let o = exprToAtom ctx obj
        let k = exprToAtom ctx key
        bb.Emit(SLet([r], EJsPropGetDyn(o, k)))
    | C.EJsNewArray elems ->
        let es = elems |> List.map (exprToAtom ctx)
        bb.Emit(SLet([r], EJsNewArray es))
    | C.EFuncAddr name ->
        bb.Emit(SLet([r], EFuncAddr(resolveFunc ctx name)))
    | C.EICGet(obj, h, ic) ->
        let o = exprToAtom ctx obj
        bb.Emit(SLet([r], EICGet(o, h, ic)))
    | C.ECall(C.EFuncAddr func, args)
    | C.ERuntimeCall(C.EFuncAddr func, args) ->
        let resolvedFunc = resolveFunc ctx func
        let argAtoms = args |> List.map (exprToAtom ctx)
        // Lambda-lifted functions have captures appended after original params.
        // For JS-shaped functions the first original param is this; F#-shaped
        // functions have only user params. Padding keeps captures in their
        // trailing positions when a call supplies fewer args than the callee has.
        match Map.tryFind func ctx.LambdaLifted with
        | Some info ->
            let captureAtoms = info.Captures |> List.map (fun c -> AVar c)
            let padTo expected filler (supplied: Atom list) =
                if supplied.Length >= expected then
                    supplied
                else
                    supplied @ List.replicate (expected - supplied.Length) filler
            let paddedArgs =
                if info.HasThisParam then
                    let thisAtom, userArgs =
                        match argAtoms with
                        | thisAtom :: userArgs -> thisAtom, userArgs
                        | [] -> AUndefined, []
                    let userParamCount = max 0 (info.OriginalParamCount - 1)
                    thisAtom :: (padTo userParamCount AUndefined userArgs @ captureAtoms)
                else
                    padTo info.OriginalParamCount (AInt 0L) argAtoms @ captureAtoms
            bb.Emit(SCall(r, resolvedFunc, paddedArgs))
        | None ->
            bb.Emit(SCall(r, resolvedFunc, argAtoms))
    | C.ECall(addr, args)
    | C.ERuntimeCall(addr, args) ->
        let a = exprToAtom ctx addr
        let argAtoms = args |> List.map (exprToAtom ctx)
        bb.Emit(SCallIndirect(r, a, argAtoms))
    | C.EJsCall(C.EFuncAddr func, args) ->
        let resolvedFunc = resolveFunc ctx func
        let argAtoms = args |> List.map (exprToAtom ctx)
        match Map.tryFind func ctx.LambdaLifted with
        | Some info ->
            let captureAtoms = info.Captures |> List.map (fun c -> AVar c)
            let padTo expected filler (supplied: Atom list) =
                if supplied.Length >= expected then
                    supplied
                else
                    supplied @ List.replicate (expected - supplied.Length) filler
            let paddedArgs =
                if info.HasThisParam then
                    let thisAtom, userArgs =
                        match argAtoms with
                        | thisAtom :: userArgs -> thisAtom, userArgs
                        | [] -> AUndefined, []
                    let userParamCount = max 0 (info.OriginalParamCount - 1)
                    thisAtom :: (padTo userParamCount AUndefined userArgs @ captureAtoms)
                else
                    AUndefined :: (padTo info.OriginalParamCount AUndefined argAtoms @ captureAtoms)
            bb.Emit(SJsCall(r, resolvedFunc, paddedArgs))
        | None ->
            bb.Emit(SJsCall(r, resolvedFunc, argAtoms))
    | C.EJsCall(addr, args) ->
        let a = exprToAtom ctx addr
        let argAtoms = args |> List.map (exprToAtom ctx)
        bb.Emit(SJsCallIndirect(r, a, argAtoms))
    | C.EJsClosureCall(clo, args) ->
        let c = exprToAtom ctx clo
        let argAtoms = args |> List.map (exprToAtom ctx)
        bb.Emit(SJsClosureCall(r, c, argAtoms))
    | C.EInternalClosureCall(clo, args, _) ->
        let c = exprToAtom ctx clo
        let argAtoms = args |> List.map (exprToAtom ctx)
        bb.Emit(SInternalClosureCall(r, c, argAtoms))
    | C.EPlainClosureCall(clo, args, _) ->
        let c = exprToAtom ctx clo
        let argAtoms = args |> List.map (exprToAtom ctx)
        bb.Emit(SInternalClosureCall(r, c, argAtoms))
    | C.EBuiltin(name, _) ->
        failwithf
            "CoreToCFG requires explicit ESemanticBuiltin nodes before lowering; found legacy builtin '%s'"
            name
    | C.ESemanticBuiltin(builtin, args) ->
        C.requireExprSemanticDomain "CoreToCFG.exprToAtom" e |> ignore
        let argAtoms = args |> List.map (exprToAtom ctx)
        bb.Emit(SSemanticBuiltin(r, builtin, argAtoms))
    | C.EIntrinsic(intr, args) ->
        let argAtoms = args |> List.map (exprToAtom ctx)
        bb.Emit(SIntrinsic(r, intr, argAtoms))
    | C.EMakeClosure(f, caps) ->
        let capAtoms = caps |> List.map (exprToAtom ctx)
        // Closure-only functions that call lambda-lifted siblings need extra captures
        // appended to the closure env (alongside ClosureConvert captures).
        let extraCapAtoms =
            match Map.tryFind f ctx.ClosureExtraCaptures with
            | Some extraCaps -> extraCaps |> List.map (fun c -> AVar c)
            | None -> []
        bb.Emit(SLet([r], EMakeClosure(resolveFunc ctx f, capAtoms @ extraCapAtoms)))
    | C.EEnvGet slot ->
        bb.Emit(SLet([r], EEnvGet slot))
    | C.EAllocBox e ->
        let a = exprToAtom ctx e
        bb.Emit(SLet([r], EAllocBox a))
    | C.ELoadBox e ->
        let a = exprToAtom ctx e
        bb.Emit(SLet([r], ELoadBox a))

// ============================================================================
// Core.Stmt → CfgIR.Stmt(s)
// ============================================================================

let emitStmt (ctx: ConvertCtx) (s: C.Stmt) : unit =
    let bb = ctx.Builder
    match s with
    | C.SLet(name, expr) ->
        match Ident.kind name, callResultTemp ctx expr with
        | ValueNone, Some t ->
            // A binder that states nothing, of a call of a known function: the call's result goes
            // to a temporary stating what the function returns, which the binder then holds.
            emitExprAsStmt ctx t expr
            bb.Emit(SLet([name], EAtom(AVar t)))
        | _ -> emitExprAsStmt ctx name expr
    | C.SSet(name, expr) ->
        let v =
            match expr with
            | C.ELit _ | C.EFloat _ | C.EString _ | C.EBool _ | C.ENull | C.EUndefined | C.EVar _ -> exprToAtom ctx expr
            | _ ->
                // The value assigned to `name`, computed into a temporary: the call's own (above),
                // else a renaming of `name` (it holds what `name` holds).
                let t = defaultArg (callResultTemp ctx expr) (renamedVar ctx.Gen name)
                emitExprAsStmt ctx t expr
                AVar t
        bb.Emit(SSet(name, v))
    | C.SDo expr ->
        // The result of an expression evaluated for its effects: nothing reads it (Int: a
        // register no one reads is in no stack map whatever it holds).
        let r = bb.FreshVar("_do") |> Ident.withKind ValueKind.Int
        emitExprAsStmt ctx r expr
    | C.SStore(w, ptr, value) ->
        let p = exprToAtom ctx ptr
        let v = exprToAtom ctx value
        bb.Emit(SStore(w, p, v))
    | C.SJsPropSet(obj, prop, value) ->
        let o = exprToAtom ctx obj
        let v = exprToAtom ctx value
        bb.Emit(SJsPropSet(o, prop, v))
    | C.SJsPropSetDyn(obj, key, value) ->
        let o = exprToAtom ctx obj
        let k = exprToAtom ctx key
        let v = exprToAtom ctx value
        bb.Emit(SJsPropSetDyn(o, k, v))
    | C.SStoreBox(b, v) ->
        let bAtom = exprToAtom ctx b
        let vAtom = exprToAtom ctx v
        bb.Emit(SStoreBox(bAtom, vAtom))

/// A jump (break / continue / return) that leaves try regions without throwing must
/// unlink their catch frames first: one SPopCatch per region between the jump and its
/// target. (A lexical throw pops its own region's frame at the throw site; a normal
/// fall-through pops it at the end of the try body.)
let private popCatchFramesDownTo (ctx: ConvertCtx) (targetTryDepth: int) =
    for _ in 1 .. ctx.TryDepth - targetTryDepth do
        ctx.Builder.Emit(SPopCatch)

type private ConvertStep =
    | VisitTerm of ConvertCtx * C.Term
    | FinishArm of Ident * BlockId * BlockId
    | FinishBlock of Ident * BlockId
    | FinishLoop of Ident * BlockId * BlockId
    | FinishTryBody of ConvertCtx * Ident * Ident * Ident * BlockId * BlockId * C.Term
    | FinishTryHandler of Ident * Ident * BlockId

let rec convertTerm (ctx: ConvertCtx) (t: C.Term) : Atom =
    let bb = ctx.Builder
    let work = System.Collections.Generic.Stack<ConvertStep>()
    let mutable result = AUndefined
    work.Push(VisitTerm(ctx, t))
    // A valueless break within the same try region has no edge work:
    // branch directly to its existing block instead of building a trampoline.
    // Value-carrying and catch-unwinding edges use normal term conversion.
    let directArm branchCtx = function
        | C.TBreak(depth, []) when uint depth < uint branchCtx.CtrlDepth ->
            match branchCtx.CtrlStack.[depth] with
            | BlockFrame(target, _, td) | LoopFrame(_, target, _, td) when td = branchCtx.TryDepth ->
                ValueSome target
            | _ -> ValueNone
        | _ -> ValueNone
    let visitBranch branchCtx test cond yes no =
        let value = exprToAtom branchCtx cond
        match directArm branchCtx yes, directArm branchCtx no with
        | ValueSome y, ValueSome n ->
            bb.FinishAndStartBlock(test(value, y, n), bb.NewBlock())
            result <- AUndefined
        | ValueSome y, ValueNone ->
            let n = bb.NewBlock()
            bb.FinishAndStartBlock(test(value, y, n), n)
            work.Push(VisitTerm(branchCtx, no))
        | ValueNone, ValueSome n ->
            let y = bb.NewBlock()
            bb.FinishAndStartBlock(test(value, y, n), y)
            work.Push(VisitTerm(branchCtx, yes))
        | ValueNone, ValueNone ->
            let join = bb.NewBlock()
            let yesId = bb.NewBlock()
            let noId = bb.NewBlock()
            let dest = bb.FreshVar("if_r")
            bb.FinishAndStartBlock(test(value, yesId, noId), yesId)
            work.Push(FinishArm(dest, join, join))
            work.Push(VisitTerm(branchCtx, no))
            work.Push(FinishArm(dest, join, noId))
            work.Push(VisitTerm(branchCtx, yes))
    while work.Count > 0 do
        match work.Pop() with
        | VisitTerm(ctx, C.TSeq(stmts, tail)) ->
            for stmt in stmts do emitStmt ctx stmt
            work.Push(VisitTerm(ctx, tail))
        | VisitTerm(ctx, C.TSeqTerm(first, next)) ->
            work.Push(VisitTerm(ctx, next))
            work.Push(VisitTerm(ctx, first))
        | VisitTerm(branchCtx, C.TIfTaggedBool(cond, yes, no)) ->
            visitBranch branchCtx TIfTaggedBool cond yes no
        | VisitTerm(branchCtx, C.TIfRawBool(cond, yes, no)) ->
            visitBranch branchCtx TIfRawBool cond yes no
        | VisitTerm(ctx, C.TBlock body) ->
            let target = bb.NewBlock()
            let dest = bb.FreshVar("block_r")
            bb.Emit(SLet([dest], EAtom AUndefined))
            let frame = BlockFrame(target, dest, ctx.TryDepth)
            work.Push(FinishBlock(dest, target))
            work.Push(VisitTerm({ ctx with CtrlStack = frame :: ctx.CtrlStack; CtrlDepth = ctx.CtrlDepth + 1 }, body))
        | VisitTerm(ctx, C.TLoop body) ->
            let head = bb.NewBlock()
            let target = bb.NewBlock()
            let dest = bb.FreshVar("loop_r")
            bb.Emit(SLet([dest], EAtom AUndefined))
            bb.FinishAndStartBlock(TGoto head, head)
            let frame = LoopFrame(head, target, dest, ctx.TryDepth)
            work.Push(FinishLoop(dest, head, target))
            work.Push(VisitTerm({ ctx with CtrlStack = frame :: ctx.CtrlStack; CtrlDepth = ctx.CtrlDepth + 1 }, body))
        | VisitTerm(ctx, C.TTry(body, exnVar, handler)) ->
            let join = bb.NewBlock()
            let dest = bb.FreshVar("try_r")
            let box = bb.FreshVar("try_r_box")
            let handlerId = bb.NewBlock()
            bb.Emit(SLet([box], EAllocBox AUndefined))
            bb.Emit(SPushCatch handlerId)
            let bodyCtx = { ctx with TryStack = { HandlerBlock = handlerId } :: ctx.TryStack; TryDepth = ctx.TryDepth + 1 }
            work.Push(FinishTryBody(ctx, exnVar, dest, box, join, handlerId, handler))
            work.Push(VisitTerm(bodyCtx, body))
        | FinishArm(dest, join, next) ->
            bb.Emit(SSet(dest, result))
            bb.FinishAndStartBlock(TGoto join, next)
            result <- AVar dest
        | FinishBlock(dest, target) ->
            bb.Emit(SSet(dest, result))
            bb.FinishAndStartBlock(TGoto target, target)
            result <- AVar dest
        | FinishLoop(dest, head, target) ->
            bb.Emit(SSet(dest, result))
            bb.FinishAndStartBlock(TGoto head, target)
            result <- AVar dest
        | FinishTryBody(ctx, exnVar, dest, box, join, handlerId, handler) ->
            bb.Emit(SStoreBox(AVar box, result))
            bb.Emit(SPopCatch)
            bb.FinishAndStartBlock(TGoto join, handlerId)
            bb.Emit(SSemanticBuiltin(exnVar, HighLang.semanticBuiltinRef RuntimeSemantics "load_exn_value", []))
            work.Push(FinishTryHandler(dest, box, join))
            work.Push(VisitTerm(ctx, handler))
        | FinishTryHandler(dest, box, join) ->
            bb.Emit(SStoreBox(AVar box, result))
            bb.FinishAndStartBlock(TGoto join, join)
            bb.Emit(SLet([dest], ELoadBox(AVar box)))
            result <- AVar dest
        | VisitTerm(ctx, term) -> result <- convertOtherTerm ctx term
    result

and private convertOtherTerm (ctx: ConvertCtx) (t: C.Term) : Atom =
    let bb = ctx.Builder
    match t with
    | C.TSeq _ | C.TSeqTerm _ | C.TIfTaggedBool _ | C.TIfRawBool _
    | C.TBlock _ | C.TLoop _ | C.TTry _ ->
        invalidOp "Structured control terms are handled by the work stack"


    | C.THalt e ->
        exprToAtom ctx e


    | C.TBreak(depth, values) ->
        if depth >= ctx.CtrlDepth then
            // Defensive fallback: keep compilation moving even if an upstream pass
            // emitted an out-of-scope break.
            AUndefined
        else
            let frame = ctx.CtrlStack.[depth]
            let (target, resultVar, tryDepth) =
                match frame with
                | BlockFrame(bt, rv, td) -> (bt, rv, td)
                | LoopFrame(_, bt, rv, td) -> (bt, rv, td)
            if not values.IsEmpty then
                let v = exprToAtom ctx (List.head values)
                bb.Emit(SSet(resultVar, v))
            popCatchFramesDownTo ctx tryDepth
            bb.FinishAndStartBlock(TGoto target, bb.NewBlock())
            AUndefined

    | C.TContinue(depth, _) ->
        if depth >= ctx.CtrlDepth then
            // Defensive fallback: keep compilation moving even if an upstream pass
            // emitted an out-of-scope continue.
            AUndefined
        else
            let frame = ctx.CtrlStack.[depth]
            let loopHead, tryDepth =
                           match frame with
                           | LoopFrame(lh, _, _, td) -> lh, td
                           | BlockFrame _ ->
                               // Continue targeting a Block — search for nearest Loop instead (safety fallback)
                               let rec findLoop d =
                                   if d >= ctx.CtrlDepth then bb.NewBlock(), ctx.TryDepth
                                   else match ctx.CtrlStack.[d] with
                                        | LoopFrame(lh, _, _, td) -> lh, td
                                        | BlockFrame _ -> findLoop (d + 1)
                               findLoop (depth + 1)
            popCatchFramesDownTo ctx tryDepth
            bb.FinishAndStartBlock(TGoto loopHead, bb.NewBlock())
            AUndefined

    | C.TReturn(values) ->
        let v = if values.IsEmpty then AUndefined
                else exprToAtom ctx (List.head values)
        popCatchFramesDownTo ctx 0
        bb.FinishAndStartBlock(TReturn v, bb.NewBlock())
        AUndefined

    | C.TLetRec(funs, body) ->
        // Compute free variables for each binding.
        let freeVarsMap = funDefFreeVars funs ctx.LambdaLifted
        // Split extractable functions from functions that need captures.
        // Call-edge propagation in funDefFreeVars already makes every caller
        // of a capturable sibling capturable, even through transitive calls.
        let extractable, capturable =
            funs |> List.partition (fun f ->
                Set.isEmpty (Map.find f.Name freeVarsMap))

        // A closure entry can also have direct callers, including a recursive call from a
        // nested function. Its indirect callers pass only the closure and declared arguments:
        // lambda-lifting it would append capture parameters that those callers cannot supply.
        // Keep it on the closure path, which loads any additional captures from its environment.
        let closureEntries, directCandidates =
            capturable |> List.partition (fun f -> f.Conv.HasEnv)
        // Functions directly called from same-CFG code → capturableInline candidates
        let capturableInlineCandidates, capturableRest =
            if directCandidates.IsEmpty then [], []
            else
                let shallow = collectShallowDirectCallsTerm body Set.empty
                directCandidates |> List.partition (fun f -> Set.contains f.Name shallow)

        // Functions called from separately-compiled code → lambda-lift
        // Functions not directly called at all → standalone (captures via closure env)
        let extraLambdaLifted, closureOnly =
            if capturableRest.IsEmpty then [], []
            else
                let deep = funs |> List.fold (fun a f -> collectDirectCallsTerm f.Body a) (collectDirectCallsTerm body Set.empty)
                capturableRest |> List.partition (fun f -> Set.contains f.Name deep)
        // An unreferenced non-closure function still needs a valid standalone
        // body: it has no environment from which to load its free variables.
        // Reachability, rather than a raw reference count, also handles dead
        // recursive helper groups.
        let unusedLifted, closureOnly =
            if List.isEmpty closureOnly then [], []
            else
                let names = funs |> List.map (fun f -> f.Name) |> Set.ofList
                let refs t =
                    Set.intersect names (Set.union (collectFuncAddrsTerm t Set.empty) (freeVarsTerm t Set.empty))
                let dependencies = funs |> List.map (fun f -> f.Name, refs f.Body) |> Map.ofList
                let reachable = System.Collections.Generic.HashSet<Ident>(refs body)
                let queue = System.Collections.Generic.Queue<Ident>(reachable)
                while queue.Count > 0 do
                    let name = queue.Dequeue()
                    for dependency in Map.find name dependencies do
                        if reachable.Add dependency then queue.Enqueue dependency
                closureOnly |> List.partition (fun f -> not (reachable.Contains f.Name))
        let capturableExtractable = closureEntries @ closureOnly

        // Inline dispatch is disabled: every directly called capturable function
        // is emitted as a standalone lambda-lifted function. Do not build a call
        // graph or search for cycles in candidates that will never be inlined.
        let lambdaLifted = extraLambdaLifted @ unusedLifted @ capturableInlineCandidates
        // Lambda-lifted functions: extract as standalone with captures as extra params
        let lambdaLiftedRenames =
            lambdaLifted |> List.fold (fun acc (f: C.FunDef) ->
                let unique = uniqueFuncLabel ctx f.Name
                if unique = f.Name then acc
                else Map.add f.Name unique acc) Map.empty
        let lambdaLiftedMap0 =
            lambdaLifted |> List.map (fun f ->
                let captures = Map.find f.Name freeVarsMap |> Set.toList
                (f.Name,
                 { Captures = captures
                   OriginalParamCount = f.Params.Length
                   HasThisParam = f.Conv.HasThis })) |> Map.ofList

        // ClosureConvert permits a direct call between escaping siblings to reuse the caller's
        // environment. Their base captures already share a layout; extra captures needed by
        // lambda-lifted callees must therefore also have one shared layout, even on siblings
        // that do not themselves read any extra capture.
        let sharedClosureEntries =
            capturableExtractable @ (extractable |> List.filter (fun f -> f.Conv.HasEnv))
        let computeCapExtExtraCaps merged =
            let needed =
                capturableExtractable
                |> List.fold (fun acc (f: C.FunDef) ->
                    let paramSet = Set.ofList f.Params
                    collectShallowFuncAddrsTerm f.Body Set.empty
                    |> Set.fold (fun vars callee ->
                        match Map.tryFind callee merged with
                        | Some info ->
                            info.Captures |> List.fold (fun s c ->
                                if Set.contains c paramSet then s else Set.add c s) vars
                        | None -> vars) acc) Set.empty
            if Set.isEmpty needed then Map.empty
            else
                let captures = Set.toList needed
                sharedClosureEntries |> List.map (fun f -> f.Name, captures) |> Map.ofList

        let appendDistinct (existing: Ident list) (extras: Ident list) : Ident list =
            let seen = System.Collections.Generic.HashSet<Ident>(existing)
            let result = ResizeArray<Ident>(existing)
            for v in extras do
                if seen.Add v then result.Add v
            Seq.toList result

        let augmentLambdaLiftedCaptures capExtExtraCaps (map: Map<Ident, LambdaLiftedInfo>) =
            lambdaLifted
            |> List.fold (fun acc f ->
                let requiredByAllocatedClosures =
                    collectShallowClosureTargetsTerm f.Body Set.empty
                    |> Set.toList
                    |> List.collect (fun target -> Map.tryFind target capExtExtraCaps |> Option.defaultValue [])
                match Map.tryFind f.Name acc with
                | Some info when not requiredByAllocatedClosures.IsEmpty ->
                    let paramSet = Set.ofList f.Params
                    let extras =
                        requiredByAllocatedClosures
                        |> List.filter (fun v -> not (Set.contains v paramSet))
                    Map.add f.Name { info with Captures = appendDistinct info.Captures extras } acc
                | _ -> acc) map

        let mutable lambdaLiftedMapFixed = lambdaLiftedMap0
        let mutable capExtExtraCapsFixed = Map.empty
        let mutable changed = true
        while changed do
            let merged = Map.foldBack Map.add lambdaLiftedMapFixed ctx.LambdaLifted
            let capExt = computeCapExtExtraCaps merged
            let augmented = augmentLambdaLiftedCaptures capExt lambdaLiftedMapFixed
            changed <- augmented <> lambdaLiftedMapFixed || capExt <> capExtExtraCapsFixed
            lambdaLiftedMapFixed <- augmented
            capExtExtraCapsFixed <- capExt

        let lambdaLiftedMap = lambdaLiftedMapFixed
        let mergedLambdaLifted = Map.foldBack Map.add lambdaLiftedMap ctx.LambdaLifted
        let capExtExtraCaps = computeCapExtExtraCaps mergedLambdaLifted
        let mergedClosureExtraCaps = Map.foldBack Map.add capExtExtraCaps ctx.ClosureExtraCaptures

        // Merge all renames so far
        let allRenames = Map.foldBack Map.add lambdaLiftedRenames ctx.FuncRenames

        // Diagnostic: log lambda-lifted functions
        for f in lambdaLifted do
            let uniqueName = match Map.tryFind f.Name lambdaLiftedRenames with Some n -> n | None -> f.Name
            let info = Map.find f.Name lambdaLiftedMap
            let captures = info.Captures
            let renamedBody = prefixLocalVars ctx.Gen (Set.ofList captures) f.Body
            let innerBb = BlockBuilder(ctx.Gen)
            let entryId = innerBb.CurrentBlockId
            let innerCtx = {
                Gen = ctx.Gen
                Builder = innerBb
                CtrlStack = []
                CtrlDepth = 0
                TryStack = []
                TryDepth = 0
                ExtraFunctions = ctx.ExtraFunctions
                LambdaLifted = mergedLambdaLifted
                ClosureExtraCaptures = mergedClosureExtraCaps
                FuncRenames = allRenames
                UsedFuncNames = ctx.UsedFuncNames
            }
            let result = convertTerm innerCtx renamedBody
            let _ = innerBb.Finish(THalt result)
            let blocks = innerBb.GetBlocks()
            if blocksContainEnvGet blocks && not f.Conv.HasEnv then
                eprintfn "[coretocfg-diag] site=lambdaLifted orig=%s name=%s params=%A captures=%A envget=%b"
                    (Ident.toLabel f.Name) (Ident.toLabel uniqueName) (f.Params |> List.map Ident.toLabel) (captures |> List.map Ident.toLabel) (blocksContainEnvGet blocks)
                dumpCoreTermEnvGetStmts "[coretocfg-diag] lambdaLifted-core-envget" renamedBody
            ctx.ExtraFunctions.Add({
                Name = uniqueName
                Params = f.Params @ captures
                Conv = f.Conv
                Blocks = blocks
                Entry = entryId
                CaptureCount = captures.Length
            })
            if captures.Length > 0 then
                captureParamCounts.[Ident.toLabel uniqueName] <- captures.Length

        // Compile extractable functions (no captures). Done AFTER lambda-lifting
        // so that extractable functions calling lambda-lifted siblings can see the
        // captures via mergedLambdaLifted.
        // Recompute extractRenames: some functions may have been promoted from
        // extractable to lambda-lifted by transitive capture propagation.
        let extractRenames =
            extractable |> List.fold (fun acc (f: C.FunDef) ->
                let unique = uniqueFuncLabel ctx f.Name
                if unique = f.Name then acc
                else Map.add f.Name unique acc) Map.empty
        let extractCtxRenames = Map.foldBack Map.add extractRenames ctx.FuncRenames
        for f in extractable do
            let uniqueName = match Map.tryFind f.Name extractRenames with Some n -> n | None -> f.Name
            let innerBb = BlockBuilder(ctx.Gen)
            let entryId = innerBb.CurrentBlockId
            let innerCtx = {
                Gen = ctx.Gen
                Builder = innerBb
                CtrlStack = []
                CtrlDepth = 0
                TryStack = []
                TryDepth = 0
                ExtraFunctions = ctx.ExtraFunctions
                LambdaLifted = mergedLambdaLifted
                ClosureExtraCaptures = mergedClosureExtraCaps
                FuncRenames = Map.foldBack Map.add lambdaLiftedRenames extractCtxRenames
                UsedFuncNames = ctx.UsedFuncNames
            }
            let result = convertTerm innerCtx f.Body
            let _ = innerBb.Finish(THalt result)
            let blocks = innerBb.GetBlocks()
            if (blocksContainEnvGet blocks && not f.Conv.HasEnv) then
                eprintfn "[coretocfg-diag] site=extractable name=%s params=%A envget=%b" (Ident.toLabel uniqueName) (f.Params |> List.map Ident.toLabel) (blocksContainEnvGet blocks)
            ctx.ExtraFunctions.Add({
                Name = uniqueName
                Params = f.Params
                Conv = f.Conv
                Blocks = blocks
                Entry = entryId
                CaptureCount = 0
            })

        // Merge extractRenames into allRenames so downstream code sees all renames
        let allRenames = Map.foldBack Map.add extractRenames allRenames

        let capExtRenames =
            capturableExtractable |> List.fold (fun acc (f: C.FunDef) ->
                let unique = uniqueFuncLabel ctx f.Name
                if unique = f.Name then acc
                else Map.add f.Name unique acc) Map.empty
        let allRenames = Map.foldBack Map.add capExtRenames allRenames
        // Compute the shared env size from ClosureConvert.
        // ClosureConvert gives all escaping siblings the same env layout (shared capture list).
        // We find the number of captures by scanning the body for EMakeClosure
        // targeting any function in this group and counting the captures.
        // This is the base env size; extra captures go after it.
        let allFunNames = funs |> List.map (fun f -> f.Name) |> Set.ofList
        let sharedEnvSize = maxMakeClosureCapsTerm allFunNames body

        for f in capturableExtractable do
            let uniqueName = match Map.tryFind f.Name capExtRenames with Some n -> n | None -> f.Name
            let innerBb = BlockBuilder(ctx.Gen)
            let entryId = innerBb.CurrentBlockId
            // Emit EEnvGet loads for extra captures at entry
            let extraCaps = match Map.tryFind f.Name capExtExtraCaps with Some c -> c | None -> []
            let convWithEnv, paramsWithEnv =
                if List.isEmpty extraCaps && maxEnvGetTerm f.Body < 0 then f.Conv, f.Params
                else ensureEnvParam f.Conv f.Params
            if not extraCaps.IsEmpty then
                for i, c in List.indexed extraCaps do
                    innerBb.Emit(SLet([c], EEnvGet (sharedEnvSize + i)))
            let innerCtx = {
                Gen = ctx.Gen
                Builder = innerBb
                CtrlStack = []
                CtrlDepth = 0
                TryStack = []
                TryDepth = 0
                ExtraFunctions = ctx.ExtraFunctions
                LambdaLifted = mergedLambdaLifted
                ClosureExtraCaptures = mergedClosureExtraCaps
                FuncRenames = allRenames
                UsedFuncNames = ctx.UsedFuncNames
            }
            let result = convertTerm innerCtx f.Body
            let _ = innerBb.Finish(THalt result)
            let blocks = innerBb.GetBlocks()
            if blocksContainEnvGet blocks && not convWithEnv.HasEnv then
                eprintfn "[coretocfg-diag] site=capturableExtractable name=%s params=%A extraCaps=%A envget=%b" (Ident.toLabel uniqueName) (paramsWithEnv |> List.map Ident.toLabel) (extraCaps |> List.map Ident.toLabel) (blocksContainEnvGet blocks)
            ctx.ExtraFunctions.Add({
                Name = uniqueName
                Params = paramsWithEnv
                Conv = convWithEnv
                Blocks = blocks
                Entry = entryId
                CaptureCount = 0
            })

        let bodyCtx = { ctx with
                          LambdaLifted = mergedLambdaLifted
                          ClosureExtraCaptures = mergedClosureExtraCaps
                          FuncRenames = allRenames }
        convertTerm bodyCtx body


    | C.TThrow(tag, payload) ->
        match ctx.TryStack with
        | tryInfo :: _ ->
            let payloadVal =
                if payload.IsEmpty then AInt 0L
                else exprToAtom ctx (List.head payload)
            // Store exception value to context field for handler to read
            bb.Emit(SSemanticBuiltin(Ident.genStated "_exn_store" ValueKind.Int, HighLang.semanticBuiltinRef RuntimeSemantics "store_exn_value", [payloadVal]))
            // Pop catch frame before jumping to handler (lexical throw bypasses ThrowWithUnwind)
            bb.Emit(SPopCatch)
            bb.FinishAndStartBlock(TGoto tryInfo.HandlerBlock, bb.NewBlock())
            AUndefined
        | [] ->
            let payloadAtoms = payload |> List.map (exprToAtom ctx)
            bb.FinishAndStartBlock(TThrow(tag, payloadAtoms), bb.NewBlock())
            AUndefined


// ============================================================================
// Entry points
// ============================================================================

let convertFunction (gen: FreshGen) (extras: ResizeArray<CoreFunDef>) (f: C.FunDef) : CoreFunDef =
    let bb = BlockBuilder(gen)
    let entryId = bb.CurrentBlockId
    let ctx = {
        Gen = gen
        Builder = bb
        CtrlStack = []
        CtrlDepth = 0
        TryStack = []
        TryDepth = 0
        ExtraFunctions = extras
        LambdaLifted = Map.empty
        ClosureExtraCaptures = Map.empty
        FuncRenames = Map.empty
        UsedFuncNames = System.Collections.Generic.HashSet<Ident>()
    }
    let result = convertTerm ctx f.Body
    let _ = bb.Finish(THalt result)
    let blocks = bb.GetBlocks()
    if (blocksContainEnvGet blocks && not f.Conv.HasEnv) then
        eprintfn "[coretocfg-diag] site=convertFunction name=%s params=%A envget=%b" (Ident.toLabel f.Name) (f.Params |> List.map Ident.toLabel) (blocksContainEnvGet blocks)
    { Name = f.Name
      Params = f.Params
      Conv = f.Conv
      Blocks = blocks
      Entry = entryId
      CaptureCount = 0 }

let convert (m: C.Module) : CoreModule =
    captureParamCounts <- System.Collections.Generic.Dictionary()
    let gen = FreshGen()
    let extras = ResizeArray<CoreFunDef>()
    let bb = BlockBuilder(gen)
    let ctx = {
        Gen = gen
        Builder = bb
        CtrlStack = []
        CtrlDepth = 0
        TryStack = []
        TryDepth = 0
        ExtraFunctions = extras
        LambdaLifted = Map.empty
        ClosureExtraCaptures = Map.empty
        FuncRenames = Map.empty
        UsedFuncNames = System.Collections.Generic.HashSet<Ident>()
    }
    let mainResult = convertTerm ctx m.Main
    let _ = bb.Finish(THalt mainResult)

    // Diagnostic: check for duplicate function names
    let funcs = Seq.toList extras
    let nameGroups = funcs |> List.groupBy (fun f -> Ident.toLabel f.Name)
    for (label, group) in nameGroups do
        if group.Length > 1 then
            eprintfn "[CoreToCFG-DUP] DUPLICATE function label '%s' (%d occurrences)" label group.Length

    { Functions = funcs
      MainBlocks = bb.GetBlocks()
      MainEntry = 0 }
