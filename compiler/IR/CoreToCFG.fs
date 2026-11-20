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

/// Collect all variable references in a Core.Expr
let rec private freeVarsExpr (e: C.Expr) (acc: Set<Ident>) : Set<Ident> =
    match e with
    | C.EVar v -> Set.add v acc
    | C.ELit _ | C.EFloat _ | C.EString _ | C.EBool _ | C.ENull | C.EUndefined -> acc
    | C.EPrim(_, args) | C.EJsPrim(_, args) | C.EJsNewArray args
    | C.EBuiltin(_, args) | C.ESemanticBuiltin(_, args) | C.EIntrinsic(_, args) ->
        args |> List.fold (fun a e -> freeVarsExpr e a) acc
    | C.ELoad(_, _, ptr) | C.EAllocBox ptr | C.ELoadBox ptr -> freeVarsExpr ptr acc
    | C.EJsPropGet(obj, _) -> freeVarsExpr obj acc
    | C.EJsPropGetDyn(obj, key) -> freeVarsExpr key (freeVarsExpr obj acc)
    | C.EFuncAddr _ | C.EEnvGet _ -> acc
    | C.EICGet(obj, _, _) -> freeVarsExpr obj acc
    | C.ECall(f, args)
    | C.ERuntimeCall(f, args)
    | C.EJsCall(f, args)
    | C.EJsClosureCall(f, args)
    | C.EInternalClosureCall(f, args)
    | C.EPlainClosureCall(f, args) -> args |> List.fold (fun a e -> freeVarsExpr e a) (freeVarsExpr f acc)
    | C.EMakeClosure(_, caps) -> caps |> List.fold (fun a e -> freeVarsExpr e a) acc

/// Collect free variables in a Core.Stmt, returning (freeVars, definedVars)
let private freeVarsStmt (s: C.Stmt) (acc: Set<Ident>) : Set<Ident> * Set<Ident> =
    match s with
    | C.SLet(v, e) ->
        (freeVarsExpr e acc, Set.singleton v)
    | C.SSet(v, e) ->
        // SSet mutates an existing variable — v is a reference (free var), not a new definition
        (freeVarsExpr e (Set.add v acc), Set.empty)
    | C.SDo e -> (freeVarsExpr e acc, Set.empty)
    | C.SStore(_, ptr, v) -> (freeVarsExpr v (freeVarsExpr ptr acc), Set.empty)
    | C.SJsPropSet(obj, _, v) -> (freeVarsExpr v (freeVarsExpr obj acc), Set.empty)
    | C.SJsPropSetDyn(obj, key, v) -> (freeVarsExpr v (freeVarsExpr key (freeVarsExpr obj acc)), Set.empty)
    | C.SStoreBox(b, v) -> (freeVarsExpr v (freeVarsExpr b acc), Set.empty)

/// Collect all variables defined (SLet/SSet targets) in a term (conservative over-approximation)
let rec private definedVarsTerm (t: C.Term) : Set<Ident> =
    match t with
    | C.THalt _ -> Set.empty
    | C.TSeq(stmts, term) ->
        let mutable defs = Set.empty
        for s in stmts do
            match s with
            | C.SLet(v, _) -> defs <- Set.add v defs
            | _ -> ()
        Set.union defs (definedVarsTerm term)
    | C.TSeqTerm(t1, t2) -> Set.union (definedVarsTerm t1) (definedVarsTerm t2)
    | C.TIfTaggedBool(_, thn, els)
    | C.TIfRawBool(_, thn, els) -> Set.union (definedVarsTerm thn) (definedVarsTerm els)
    | C.TBlock body | C.TLoop body -> definedVarsTerm body
    | C.TLetRec(_, body) -> definedVarsTerm body
    | C.TTry(body, _, handler) -> Set.union (definedVarsTerm body) (definedVarsTerm handler)
    | _ -> Set.empty

/// Variables defined on every normal path through a term. This is deliberately
/// an under-approximation for sequence binding: branch-local definitions must
/// not hide real free variables from lambda-lift capture analysis.
let rec private definitelyDefinedVarsTerm (t: C.Term) : Set<Ident> =
    match t with
    | C.THalt _ -> Set.empty
    | C.TSeq(stmts, term) ->
        let mutable defs = Set.empty
        for s in stmts do
            match s with
            | C.SLet(v, _) -> defs <- Set.add v defs
            | _ -> ()
        Set.union defs (definitelyDefinedVarsTerm term)
    | C.TSeqTerm(t1, t2) ->
        Set.union (definitelyDefinedVarsTerm t1) (definitelyDefinedVarsTerm t2)
    | C.TIfTaggedBool(_, thn, els)
    | C.TIfRawBool(_, thn, els) ->
        Set.intersect (definitelyDefinedVarsTerm thn) (definitelyDefinedVarsTerm els)
    | C.TBlock body -> definitelyDefinedVarsTerm body
    | C.TLoop _ -> Set.empty
    | C.TLetRec(_, body) -> definitelyDefinedVarsTerm body
    | C.TTry(body, _, handler) ->
        Set.intersect (definitelyDefinedVarsTerm body) (definitelyDefinedVarsTerm handler)
    | _ -> Set.empty

/// Collect free variables in a Core.Term (variables used but not bound locally)
let rec private freeVarsTerm (t: C.Term) (bound: Set<Ident>) : Set<Ident> =
    match t with
    | C.THalt e -> freeVarsExpr e Set.empty |> Set.filter (fun v -> not (Set.contains v bound))
    | C.TSeq(stmts, term) ->
        let mutable b = bound
        let mutable free = Set.empty
        for s in stmts do
            let (refs, defs) = freeVarsStmt s Set.empty
            free <- Set.union free (refs |> Set.filter (fun v -> not (Set.contains v b)))
            b <- Set.union b defs
        Set.union free (freeVarsTerm term b)
    | C.TSeqTerm(t1, t2) ->
        let t1Defs = definitelyDefinedVarsTerm t1
        let t1Free = freeVarsTerm t1 bound
        let t2Free = freeVarsTerm t2 (Set.union bound t1Defs)
        Set.union t1Free t2Free
    | C.TIfTaggedBool(cond, thn, els)
    | C.TIfRawBool(cond, thn, els) ->
        let condFree = freeVarsExpr cond Set.empty |> Set.filter (fun v -> not (Set.contains v bound))
        Set.union condFree (Set.union (freeVarsTerm thn bound) (freeVarsTerm els bound))
    | C.TBlock body | C.TLoop body -> freeVarsTerm body bound
    | C.TBreak(_, vs) | C.TContinue(_, vs) | C.TReturn vs ->
        vs |> List.fold (fun a e -> Set.union a (freeVarsExpr e Set.empty)) Set.empty
        |> Set.filter (fun v -> not (Set.contains v bound))
    | C.TLetRec(funs, body) ->
        // Function names are bound in the body and in each other's bodies
        let funNames = funs |> List.map (fun f -> f.Name) |> Set.ofList
        let b = Set.union bound funNames
        // Variables defined in the body continuation are accessible to functions
        // because CC hoists closure allocations before the body. Subtract body-defined
        // vars from function free vars to avoid false positives in capture analysis.
        let bodyDefined = definitelyDefinedVarsTerm body
        let bodyBound = Set.union b bodyDefined
        let funFree =
            funs |> List.fold (fun acc f ->
                let paramBound = Set.union bodyBound (Set.ofList f.Params)
                let restBound = match f.Rest with Some r -> Set.add r paramBound | None -> paramBound
                let fFree = freeVarsTerm f.Body restBound
                Set.union acc fFree) Set.empty
        Set.union funFree (freeVarsTerm body b)
    | C.TTry(body, exnVar, handler) ->
        Set.union (freeVarsTerm body bound) (freeVarsTerm handler (Set.add exnVar bound))
    | C.TThrow(_, payload) ->
        payload |> List.fold (fun a e -> Set.union a (freeVarsExpr e Set.empty)) Set.empty
        |> Set.filter (fun v -> not (Set.contains v bound))

/// Collect all EFuncAddr name references in a Core.Expr
let rec private collectFuncAddrsExpr (e: C.Expr) (acc: Set<Ident>) : Set<Ident> =
    match e with
    | C.EFuncAddr name -> Set.add name acc
    | C.ECall(f, args) | C.ERuntimeCall(f, args) | C.EJsCall(f, args) | C.EJsClosureCall(f, args) | C.EInternalClosureCall(f, args) | C.EPlainClosureCall(f, args) ->
        args |> List.fold (fun a e -> collectFuncAddrsExpr e a) (collectFuncAddrsExpr f acc)
    | C.EPrim(_, args) | C.EJsPrim(_, args) | C.EJsNewArray args
    | C.EBuiltin(_, args) | C.ESemanticBuiltin(_, args) | C.EIntrinsic(_, args) ->
        args |> List.fold (fun a e -> collectFuncAddrsExpr e a) acc
    | C.ELoad(_, _, ptr) | C.EAllocBox ptr | C.ELoadBox ptr -> collectFuncAddrsExpr ptr acc
    | C.EJsPropGet(obj, _) | C.EICGet(obj, _, _) -> collectFuncAddrsExpr obj acc
    | C.EJsPropGetDyn(obj, key) -> collectFuncAddrsExpr key (collectFuncAddrsExpr obj acc)
    | C.EMakeClosure(name, caps) -> caps |> List.fold (fun a e -> collectFuncAddrsExpr e a) (Set.add name acc)
    | _ -> acc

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

/// Compute free variables of a Core.FunDef (vars used in body but not in params).
let private funDefFreeVars (funs: C.FunDef list) (outerLambdaLifted: Map<Ident, LambdaLiftedInfo>) : Map<Ident, Set<Ident>> =
    let funNames = funs |> List.map (fun f -> f.Name) |> Set.ofList
    let directFreeVars =
        funs |> List.map (fun f ->
            let restBound = match f.Rest with Some r -> Set.singleton r | None -> Set.empty
            let bound = Set.union funNames (Set.union (Set.ofList f.Params) restBound)
            let fv = freeVarsTerm f.Body bound
            (f.Name, fv))
        |> Map.ofList
    // Transitive capture propagation: if function A calls function B (via EFuncAddr)
    // and B has free vars, A will need those vars at B's call site (lambda-lifting
    // appends captures as extra arguments). Propagate transitively to fixpoint.
    // Also propagate captures from outer lambda-lifted functions — when A calls
    // an outer lambda-lifted function C, A needs C's captures available at the call site.
    let funcAddrsMap =
        funs |> List.map (fun f -> (f.Name, collectFuncAddrsTerm f.Body Set.empty)) |> Map.ofList
    let mutable fvMap = directFreeVars
    let mutable changed = true
    while changed do
        changed <- false
        for f in funs do
            let callees = Map.find f.Name funcAddrsMap
            let mutable extra = Set.empty
            for callee in callees do
                // Check sibling (same TLetRec) captures
                match Map.tryFind callee fvMap with
                | Some calleeFv when not (Set.isEmpty calleeFv) ->
                    extra <- Set.union extra calleeFv
                | _ ->
                // Check outer lambda-lifted captures
                match Map.tryFind callee outerLambdaLifted with
                | Some info -> extra <- info.Captures |> List.fold (fun s c -> Set.add c s) extra
                | None -> ()
            if not (Set.isEmpty extra) then
                let bound = Set.union funNames (Set.union (Set.ofList f.Params) (match f.Rest with Some r -> Set.singleton r | None -> Set.empty))
                let extra = Set.difference extra bound
                let cur = Map.find f.Name fvMap
                let newFv = Set.union cur extra
                if Set.count newFv > Set.count cur then
                    fvMap <- Map.add f.Name newFv fvMap
                    changed <- true
    fvMap

// ============================================================================
// Variable renaming for inline dispatch bodies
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
    | C.EInternalClosureCall(f, args) -> C.EInternalClosureCall(re f, List.map re args)
    | C.EPlainClosureCall(f, args) -> C.EPlainClosureCall(re f, List.map re args)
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

/// Prefix all locally-defined variables in a function body to avoid name collisions
/// when multiple inline dispatch bodies share the same CFG.
/// `excludeVars` are variables that must NOT be renamed (e.g., capture variables that
/// become params — renaming them would break the param/body reference link).
let private prefixLocalVars (gen: FreshGen) (excludeVars: Set<Ident>) (body: C.Term) : C.Term =
    let locals = Set.difference (collectSLetVarsTerm body) excludeVars
    if Set.isEmpty locals then body
    else
        let m = locals |> Set.fold (fun acc v -> Map.add v (renamedVar gen v) acc) Map.empty
        renameTerm m body

/// Find the maximum EEnvGet slot index used in a Core.Expr (-1 if none)
let rec private maxEnvGetExpr (e: C.Expr) : int =
    match e with
    | C.EEnvGet slot -> slot
    | C.ECall(f, args) | C.ERuntimeCall(f, args) | C.EJsCall(f, args) | C.EJsClosureCall(f, args) | C.EPlainClosureCall(f, args) | C.EInternalClosureCall(f, args) ->
        args |> List.fold (fun a x -> max a (maxEnvGetExpr x)) (maxEnvGetExpr f)
    | C.EPrim(_, args) | C.EJsPrim(_, args) | C.EJsNewArray args
    | C.EBuiltin(_, args) | C.ESemanticBuiltin(_, args) | C.EIntrinsic(_, args) ->
        args |> List.fold (fun a x -> max a (maxEnvGetExpr x)) -1
    | C.ELoad(_, _, ptr) | C.EAllocBox ptr | C.ELoadBox ptr -> maxEnvGetExpr ptr
    | C.EJsPropGet(obj, _) | C.EICGet(obj, _, _) -> maxEnvGetExpr obj
    | C.EJsPropGetDyn(obj, key) -> max (maxEnvGetExpr obj) (maxEnvGetExpr key)
    | C.EMakeClosure(_, caps) -> caps |> List.fold (fun a x -> max a (maxEnvGetExpr x)) -1
    | _ -> -1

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
    | C.ECall(f, args) | C.ERuntimeCall(f, args) | C.EJsCall(f, args) | C.EJsClosureCall(f, args) | C.EInternalClosureCall(f, args) | C.EPlainClosureCall(f, args) ->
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
    | C.EInternalClosureCall(_, args) -> sprintf "EInternalClosureCall(%d args)" args.Length
    | C.EPlainClosureCall(_, args) -> sprintf "EPlainClosureCall(%d args)" args.Length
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
let rec private collectClosureTargetsExpr (e: C.Expr) (acc: Set<Ident>) : Set<Ident> =
    match e with
    | C.EMakeClosure(name, caps) ->
        caps |> List.fold (fun a x -> collectClosureTargetsExpr x a) (Set.add name acc)
    | C.ECall(f, args) | C.ERuntimeCall(f, args) | C.EJsCall(f, args) | C.EJsClosureCall(f, args) | C.EInternalClosureCall(f, args) | C.EPlainClosureCall(f, args) ->
        args |> List.fold (fun a x -> collectClosureTargetsExpr x a) (collectClosureTargetsExpr f acc)
    | C.EPrim(_, args) | C.EJsPrim(_, args) | C.EJsNewArray args
    | C.EBuiltin(_, args) | C.ESemanticBuiltin(_, args) | C.EIntrinsic(_, args) ->
        args |> List.fold (fun a x -> collectClosureTargetsExpr x a) acc
    | C.ELoad(_, _, ptr) | C.EAllocBox ptr | C.ELoadBox ptr -> collectClosureTargetsExpr ptr acc
    | C.EJsPropGet(obj, _) | C.EICGet(obj, _, _) -> collectClosureTargetsExpr obj acc
    | C.EJsPropGetDyn(obj, key) -> collectClosureTargetsExpr key (collectClosureTargetsExpr obj acc)
    | C.ELit _ | C.EFloat _ | C.EString _ | C.EBool _ | C.ENull | C.EUndefined
    | C.EVar _ | C.EFuncAddr _ | C.EEnvGet _ -> acc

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

/// What the program says about the variables that may name a function: what each is bound to (a
/// function's own name - a function captured by another is called through its name as a
/// variable -, a closure `EMakeClosure(f, ..)`, a copy, a box of one, a load from such a box), and
/// the captures of each function's closures (slot i of its environment holds capture i).
/// `functionOf` follows these to the function's defining name, which states what a call returns.
type FunctionBindings = {
    BoundTo: System.Collections.Generic.Dictionary<Ident, C.Expr>
    ClosureCaptures: System.Collections.Generic.Dictionary<Ident, C.Expr list>
}

let rec private collectFunctionBindings (t: C.Term) (found: FunctionBindings) : unit =
    // The captures of every closure the term makes, wherever it makes one.
    let rec captures (e: C.Expr) =
        match e with
        | C.EMakeClosure(f, caps) ->
            if not (found.ClosureCaptures.ContainsKey f) then found.ClosureCaptures.[f] <- caps
            List.iter captures caps
        | C.ECall(f, args) | C.ERuntimeCall(f, args) | C.EJsCall(f, args) | C.EJsClosureCall(f, args)
        | C.EInternalClosureCall(f, args) | C.EPlainClosureCall(f, args) -> captures f; List.iter captures args
        | C.EPrim(_, args) | C.EJsPrim(_, args) | C.EJsNewArray args
        | C.EBuiltin(_, args) | C.ESemanticBuiltin(_, args) | C.EIntrinsic(_, args) -> List.iter captures args
        | C.ELoad(_, _, e) | C.EAllocBox e | C.ELoadBox e | C.EJsPropGet(e, _) | C.EICGet(e, _, _) -> captures e
        | C.EJsPropGetDyn(a, b) -> captures a; captures b
        | C.ELit _ | C.EFloat _ | C.EString _ | C.EBool _ | C.ENull | C.EUndefined
        | C.EVar _ | C.EFuncAddr _ | C.EEnvGet _ -> ()
    let stmt (s: C.Stmt) =
        (match s with
         | C.SLet(_, e) | C.SSet(_, e) | C.SDo e -> captures e
         | C.SStore(_, a, b) | C.SJsPropSet(a, _, b) | C.SStoreBox(a, b) -> captures a; captures b
         | C.SJsPropSetDyn(a, b, c) -> captures a; captures b; captures c)
        match s with
        | C.SLet(v, (C.EMakeClosure _ | C.EVar _ | C.EAllocBox _ | C.ELoadBox _ as e)) -> found.BoundTo.[v] <- e
        | C.SStoreBox(C.EVar b, e) -> found.BoundTo.[b] <- C.EAllocBox e
        | _ -> ()
    match t with
    | C.THalt e -> captures e
    | C.TIfTaggedBool(c, _, _) | C.TIfRawBool(c, _, _) -> captures c
    | _ -> ()
    match t with
    | C.TSeq(stmts, term) -> List.iter stmt stmts; collectFunctionBindings term found
    | C.TSeqTerm(t1, t2) -> collectFunctionBindings t1 found; collectFunctionBindings t2 found
    | C.TIfTaggedBool(_, a, b) | C.TIfRawBool(_, a, b) | C.TTry(a, _, b) ->
        collectFunctionBindings a found; collectFunctionBindings b found
    | C.TBlock b | C.TLoop b -> collectFunctionBindings b found
    | C.TLetRec(fs, b) ->
        for f in fs do
            found.BoundTo.[f.Name] <- C.EFuncAddr f.Name
            collectFunctionBindings f.Body found
        collectFunctionBindings b found
    | C.THalt _ | C.TReturn _ | C.TBreak _ | C.TContinue _ | C.TThrow _ -> ()

let private functionBindingsOf (t: C.Term) : FunctionBindings =
    let found = { BoundTo = System.Collections.Generic.Dictionary(); ClosureCaptures = System.Collections.Generic.Dictionary() }
    collectFunctionBindings t found
    found

/// The function `callee` calls, when the program says which. `owner` is the function whose body
/// the call is in (its environment slots are its closures' captures).
let private functionOf (bindings: FunctionBindings) (extraCaptures: Map<Ident, Ident list>) (owner: Ident option) (callee: C.Expr) : Ident option =
    let rec go depth e =
        if depth > 16 then None
        else
            match e with
            | C.EFuncAddr f | C.EMakeClosure(f, _) -> Some f
            | C.EVar v ->
                match bindings.BoundTo.TryGetValue v with
                | true, bound -> go (depth + 1) bound
                | false, _ -> None
            | C.EAllocBox inner | C.ELoadBox inner -> go (depth + 1) inner
            | C.EEnvGet slot ->
                // The environment of the owner's closures: their captures, then the extra captures
                // CoreToCFG appends (ClosureExtraCaptures).
                let environment =
                    owner |> Option.map (fun f ->
                        (match bindings.ClosureCaptures.TryGetValue f with | true, caps -> caps | _ -> [])
                        @ (Map.tryFind f extraCaptures |> Option.defaultValue [] |> List.map C.EVar))
                match environment with
                | Some env when slot < env.Length -> go (depth + 1) env.[slot]
                | _ -> None
            | _ -> None
    go 0 callee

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
let rec private collectDirectCallsExpr (e: C.Expr) (acc: Set<Ident>) : Set<Ident> =
    match e with
    | C.ECall(C.EFuncAddr name, args)
    | C.ERuntimeCall(C.EFuncAddr name, args)
    | C.EJsCall(C.EFuncAddr name, args) ->
        args |> List.fold (fun a x -> collectDirectCallsExpr x a) (Set.add name acc)
    | C.ECall(f, args) | C.ERuntimeCall(f, args) | C.EJsCall(f, args) | C.EJsClosureCall(f, args) | C.EInternalClosureCall(f, args) | C.EPlainClosureCall(f, args) ->
        args |> List.fold (fun a x -> collectDirectCallsExpr x a) (collectDirectCallsExpr f acc)
    | C.EPrim(_, args) | C.EJsPrim(_, args) | C.EJsNewArray args
    | C.EBuiltin(_, args) | C.ESemanticBuiltin(_, args) | C.EIntrinsic(_, args) ->
        args |> List.fold (fun a x -> collectDirectCallsExpr x a) acc
    | C.ELoad(_, _, ptr) | C.EAllocBox ptr | C.ELoadBox ptr -> collectDirectCallsExpr ptr acc
    | C.EJsPropGet(obj, _) | C.EICGet(obj, _, _) -> collectDirectCallsExpr obj acc
    | C.EJsPropGetDyn(obj, key) -> collectDirectCallsExpr key (collectDirectCallsExpr obj acc)
    | C.EMakeClosure(_, caps) -> caps |> List.fold (fun a x -> collectDirectCallsExpr x a) acc
    | C.ELit _ | C.EFloat _ | C.EString _ | C.EBool _ | C.ENull | C.EUndefined
    | C.EVar _ | C.EFuncAddr _ | C.EEnvGet _ -> acc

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

/// Like collectDirectCallsTerm but does NOT recurse into nested LetRec function
/// bodies. Those functions get compiled separately and can't reach inline
/// dispatch blocks, so their calls shouldn't influence the inline classification.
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

// ============================================================================
// LetRec binding info
// ============================================================================

type LetRecBinding = {
    EntryBlock: BlockId
    DispatchBlock: BlockId
    RetAddrVar: Ident
    RetValVar: Ident
    Params: Ident list
    CallSites: ResizeArray<int64 * BlockId>
}

// ============================================================================
// Conversion context
// ============================================================================

/// When inside a LetRec function body, Return should set the return value
/// variable and jump to the dispatch block instead of emitting TReturn.
type LetRecReturnInfo = {
    RetValVar: Ident
    DispatchBlock: BlockId
    /// Try regions enclosing the inlined function body (not entered by it).
    TryDepth: int
}

type ConvertCtx = {
    Gen: FreshGen
    Builder: BlockBuilder
    CtrlStack: CtrlFrame list
    TryStack: TryInfo list
    ExtraFunctions: ResizeArray<CoreFunDef>
    LetRecBindings: Map<Ident, LetRecBinding>
    /// Lambda-lifted functions: name → capture params and original call-shape metadata.
    LambdaLifted: Map<Ident, LambdaLiftedInfo>
    /// Extra captures to append to EMakeClosure for closure-only functions
    /// that call lambda-lifted siblings. Maps function name → captures list.
    ClosureExtraCaptures: Map<Ident, Ident list>
    /// When set, we're inside a LetRec function body — Return redirects here
    LetRecReturn: LetRecReturnInfo option
    /// Renamed extracted functions: original name → unique name (prevents label collisions
    /// when multiple LetRec scopes define functions with the same name, e.g. inner "get")
    FuncRenames: Map<Ident, Ident>
    /// Track all function names already used as code labels to detect collisions
    UsedFuncNames: System.Collections.Generic.HashSet<Ident>
    /// What the program says about the variables that name functions (collectFunctionBindings).
    FunctionBindings: FunctionBindings
    /// The function being converted (None: main).
    CurrentFunction: Ident option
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

/// The temporary for the result of `e` when it is a call of a known function (by name, through a
/// closure of it, or through a variable that names it): a renaming of the function's name, which
/// states what calls of it return.
let private callResultTemp (ctx: ConvertCtx) (e: C.Expr) : Ident option =
    match e with
    | C.ECall(callee, _) | C.ERuntimeCall(callee, _) | C.EPlainClosureCall(callee, _)
    | C.EInternalClosureCall(callee, _) ->
        functionOf ctx.FunctionBindings ctx.ClosureExtraCaptures ctx.CurrentFunction callee
        |> Option.map (renamedVar ctx.Gen)
    | _ -> None

let rec exprToAtom (ctx: ConvertCtx) (e: C.Expr) : Atom =
    let bb = ctx.Builder
    match e with
    | C.ELit n -> AInt n
    | C.EFloat f -> AFloat f
    | C.EString s -> AString s
    | C.EBool b -> ABool b
    | C.ENull -> ANull
    | C.EUndefined -> AUndefined
    | C.EVar v -> AVar v
    | _ ->
        // Complex expression: evaluate to a temp.
        let r = defaultArg (callResultTemp ctx e) (bb.FreshVar("r"))
        emitExprAsStmt ctx r e
        AVar r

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
        match Map.tryFind func ctx.LetRecBindings with
        | Some info ->
            let argAtoms = args |> List.map (exprToAtom ctx)
            for param, arg in List.zip info.Params argAtoms do
                bb.Emit(SSet(param, arg))
            let callSiteId = int64 info.CallSites.Count
            bb.Emit(SSet(info.RetAddrVar, AInt callSiteId))
            let contBlock = bb.NewBlock()
            info.CallSites.Add(callSiteId, contBlock)
            bb.FinishAndStartBlock(TGoto info.EntryBlock, contBlock)
            bb.Emit(SLet([r], EAtom(AVar info.RetValVar)))
        | None ->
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
        match Map.tryFind func ctx.LetRecBindings with
        | Some info ->
            let argAtoms = args |> List.map (exprToAtom ctx)
            for param, arg in List.zip info.Params argAtoms do
                bb.Emit(SSet(param, arg))
            let callSiteId = int64 info.CallSites.Count
            bb.Emit(SSet(info.RetAddrVar, AInt callSiteId))
            let contBlock = bb.NewBlock()
            info.CallSites.Add(callSiteId, contBlock)
            bb.FinishAndStartBlock(TGoto info.EntryBlock, contBlock)
            bb.Emit(SLet([r], EAtom(AVar info.RetValVar)))
        | None ->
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
    | C.EInternalClosureCall(clo, args) ->
        let c = exprToAtom ctx clo
        let argAtoms = args |> List.map (exprToAtom ctx)
        bb.Emit(SInternalClosureCall(r, c, argAtoms))
    | C.EPlainClosureCall(clo, args) ->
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
    for _ in 1 .. ctx.TryStack.Length - targetTryDepth do
        ctx.Builder.Emit(SPopCatch)

let rec convertTerm (ctx: ConvertCtx) (t: C.Term) : Atom =
    let bb = ctx.Builder
    match t with
    | C.TSeq(stmts, term) ->
        for s in stmts do
            emitStmt ctx s
        convertTerm ctx term

    | C.TSeqTerm(t1, t2) ->
        // Run t1 for its effects (discard result), then t2 for its result
        convertTerm ctx t1 |> ignore
        convertTerm ctx t2

    | C.THalt(C.ECall(C.EFuncAddr func, args))
    | C.THalt(C.ERuntimeCall(C.EFuncAddr func, args)) when ctx.LetRecReturn.IsSome && Map.containsKey func ctx.LetRecBindings ->
        // Tail call to LetRec binding from inside a LetRec body:
        // Set params and jump directly to entry (no return-address dispatch)
        let info = Map.find func ctx.LetRecBindings
        let argAtoms = args |> List.map (exprToAtom ctx)
        for param, arg in List.zip info.Params argAtoms do
            bb.Emit(SSet(param, arg))
        bb.FinishAndStartBlock(TGoto info.EntryBlock, bb.NewBlock())
        AUndefined

    | C.THalt e ->
        exprToAtom ctx e

    | C.TIfTaggedBool(cond, thn, els) ->
        let cv = exprToAtom ctx cond
        let joinBlock = bb.NewBlock()
        let thenBlock = bb.NewBlock()
        let elseBlock = bb.NewBlock()
        let resultVar = bb.FreshVar("if_r")

        bb.FinishAndStartBlock(TIfTaggedBool(cv, thenBlock, elseBlock), thenBlock)

        let thenVal = convertTerm ctx thn
        bb.Emit(SSet(resultVar, thenVal))
        bb.FinishAndStartBlock(TGoto joinBlock, elseBlock)

        let elseVal = convertTerm ctx els
        bb.Emit(SSet(resultVar, elseVal))
        bb.FinishAndStartBlock(TGoto joinBlock, joinBlock)

        AVar resultVar

    | C.TIfRawBool(cond, thn, els) ->
        let cv = exprToAtom ctx cond
        let joinBlock = bb.NewBlock()
        let thenBlock = bb.NewBlock()
        let elseBlock = bb.NewBlock()
        let resultVar = bb.FreshVar("if_r")

        bb.FinishAndStartBlock(TIfRawBool(cv, thenBlock, elseBlock), thenBlock)

        let thenVal = convertTerm ctx thn
        bb.Emit(SSet(resultVar, thenVal))
        bb.FinishAndStartBlock(TGoto joinBlock, elseBlock)

        let elseVal = convertTerm ctx els
        bb.Emit(SSet(resultVar, elseVal))
        bb.FinishAndStartBlock(TGoto joinBlock, joinBlock)

        AVar resultVar

    | C.TBlock(body) ->
        let breakTarget = bb.NewBlock()
        let resultVar = bb.FreshVar("block_r")
        let frame = BlockFrame(breakTarget, resultVar, ctx.TryStack.Length)
        let ctx' = { ctx with CtrlStack = frame :: ctx.CtrlStack }
        // Initialize result var before body (for SSA: ensures definition dominates use
        // even when body always exits via Break without carrying a value)
        bb.Emit(SLet([resultVar], EAtom AUndefined))
        let bodyVal = convertTerm ctx' body
        bb.Emit(SSet(resultVar, bodyVal))
        bb.FinishAndStartBlock(TGoto breakTarget, breakTarget)
        AVar resultVar

    | C.TLoop(body) ->
        let loopHead = bb.NewBlock()
        let breakTarget = bb.NewBlock()
        let resultVar = bb.FreshVar("loop_r")
        let frame = LoopFrame(loopHead, breakTarget, resultVar, ctx.TryStack.Length)
        // Initialize result var before loop (for SSA: ensures definition dominates use)
        bb.Emit(SLet([resultVar], EAtom AUndefined))
        // Jump to loop header
        bb.FinishAndStartBlock(TGoto loopHead, loopHead)
        let ctx' = { ctx with CtrlStack = frame :: ctx.CtrlStack }
        let bodyVal = convertTerm ctx' body
        // Fall-through at end of body: go back to loop head (implicit continue)
        bb.Emit(SSet(resultVar, bodyVal))
        bb.FinishAndStartBlock(TGoto loopHead, breakTarget)
        AVar resultVar

    | C.TBreak(depth, values) ->
        if depth >= ctx.CtrlStack.Length then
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
        if depth >= ctx.CtrlStack.Length then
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
                                   if d >= ctx.CtrlStack.Length then bb.NewBlock(), ctx.TryStack.Length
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
        match ctx.LetRecReturn with
        | Some info ->
            // Inside LetRec function body: set return value and jump to dispatch
            bb.Emit(SSet(info.RetValVar, v))
            popCatchFramesDownTo ctx info.TryDepth
            bb.FinishAndStartBlock(TGoto info.DispatchBlock, bb.NewBlock())
            AUndefined
        | None ->
            popCatchFramesDownTo ctx 0
            bb.FinishAndStartBlock(TReturn v, bb.NewBlock())
            AUndefined

    | C.TLetRec(funs, body) ->
        // Compute free variables for each binding.
        let freeVarsMap = funDefFreeVars funs ctx.LambdaLifted
        // Split: extractable (no free vars) → separate CoreFunDef
        //        capturable (has free vars) → inline dispatch
        let initialExtractable, initialCapturable =
            funs |> List.partition (fun f ->
                Set.isEmpty (Map.find f.Name freeVarsMap))
        // Promote extractable → capturable if they call capturable siblings by label.
        // EFuncAddr references aren't counted as free vars, but extracted functions
        // can't do inline dispatch to capturable siblings (they lack LetRecBindings).
        // Must iterate to fixpoint: if A calls B and B calls C (capturable), then
        // promoting B to capturable means A must also be promoted.
        let extractable, capturable =
            if initialCapturable.IsEmpty then
                initialExtractable, initialCapturable
            else
                // Pre-compute func addr references for each function body
                let funcAddrsMap =
                    funs |> List.map (fun f -> (f.Name, collectFuncAddrsTerm f.Body Set.empty)) |> Map.ofList
                let mutable capNames = initialCapturable |> List.map (fun f -> f.Name) |> Set.ofList
                let mutable changed = true
                while changed do
                    changed <- false
                    for f in funs do
                        if not (Set.contains f.Name capNames) then
                            let addrs = Map.find f.Name funcAddrsMap
                            if not (Set.isEmpty (Set.intersect addrs capNames)) then
                                capNames <- Set.add f.Name capNames
                                changed <- true
                let ext = initialExtractable |> List.filter (fun f -> not (Set.contains f.Name capNames))
                let cap = funs |> List.filter (fun f -> Set.contains f.Name capNames)
                ext, cap
        // Determine which capturable functions can be inlined as dispatch blocks.
        // Use shallow collection for the body: don't recurse into nested LetRec
        // function bodies, because those get compiled separately and can't reach
        // inline dispatch blocks via CallLabel.
        let directCallNamesShallow =
            collectShallowDirectCallsTerm body Set.empty
        // Deep collection to find ALL direct calls (including from nested LetRec bodies).
        // Functions called deeply but not shallowly need lambda-lifting.
        let directCallNamesDeep =
            funs |> List.fold (fun a f -> collectDirectCallsTerm f.Body a) (collectDirectCallsTerm body Set.empty)

        // A closure entry can also have direct callers, including a recursive call from a
        // nested function. Its indirect callers pass only the closure and declared arguments:
        // lambda-lifting it would append capture parameters that those callers cannot supply.
        // Keep it on the closure path, which loads any additional captures from its environment.
        let closureEntries, directCandidates =
            capturable |> List.partition (fun f -> f.Conv.HasEnv)
        // Functions directly called from same-CFG code → capturableInline candidates
        let capturableInlineCandidates, capturableRest =
            directCandidates |> List.partition (fun f -> Set.contains f.Name directCallNamesShallow)

        // Functions called from separately-compiled code → lambda-lift
        // Functions not directly called at all → standalone (captures via closure env)
        let extraLambdaLifted, closureOnly =
            capturableRest |> List.partition (fun f -> Set.contains f.Name directCallNamesDeep)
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
                let mutable reachable = refs body
                let mutable changed = true
                while changed do
                    let next = reachable |> Set.fold (fun acc name -> Set.union acc (Map.find name dependencies)) reachable
                    changed <- next <> reachable
                    reachable <- next
                closureOnly |> List.partition (fun f -> not (Set.contains f.Name reachable))
        let capturableExtractable = closureEntries @ closureOnly

        // Detect cycles among capturableInline functions.
        // Inline dispatch uses a single retAddr per function, so re-entrant calls
        // (mutual recursion) would corrupt the return address. Lambda-lift cyclic
        // functions instead: pass captures as extra params, emit as standalone functions.
        let cyclicLifted, capturableInline =
            if capturableInlineCandidates.Length <= 1 then
                [], capturableInlineCandidates
            else
                let inlineNames = capturableInlineCandidates |> List.map (fun f -> f.Name) |> Set.ofList
                let callGraph =
                    capturableInlineCandidates |> List.map (fun f ->
                        let callees = collectFuncAddrsTerm f.Body Set.empty |> Set.intersect inlineNames
                        (f.Name, callees)) |> Map.ofList
                let rec reachable (visited: Set<Ident>) (node: Ident) : Set<Ident> =
                    if Set.contains node visited then visited
                    else
                        let visited = Set.add node visited
                        match Map.tryFind node callGraph with
                        | Some callees -> Set.fold reachable visited callees
                        | None -> visited
                let cyclic =
                    inlineNames |> Set.filter (fun name ->
                        match Map.tryFind name callGraph with
                        | Some callees -> callees |> Set.exists (fun c -> Set.contains name (reachable Set.empty c))
                        | None -> false)
                if Set.isEmpty cyclic then
                    [], capturableInlineCandidates
                else
                    let lifted = capturableInlineCandidates |> List.filter (fun f -> Set.contains f.Name cyclic)
                    let kept = capturableInlineCandidates |> List.filter (fun f -> not (Set.contains f.Name cyclic))
                    lifted, kept

        // Functions with rest params can't use inline dispatch because
        // the body reads args from the call frame (js_arg_count/js_args_base),
        // but inline dispatch passes args via SSet — no call frame exists.
        let restLifted, capturableInline =
            capturableInline |> List.partition (fun f -> f.Rest.IsSome)

        // Lambda-lift ALL capturable functions instead of inline dispatch.
        // Inline dispatch has variable renaming bugs that cause "used but not defined"
        // warnings and runtime crashes with complex code (e.g., Vue 3).
        let allInlineLifted = capturableInline
        let capturableInline : C.FunDef list = []

        // Merge lambda-lifted functions that are called directly from compiled code.
        // capturableExtractable functions are compiled separately below because they are
        // reached via closures and still need env-based capture access.
        let lambdaLifted = cyclicLifted @ extraLambdaLifted @ unusedLifted @ restLifted @ allInlineLifted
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

        let appendDistinct existing extras =
            extras |> List.fold (fun acc v -> if List.contains v acc then acc else acc @ [v]) existing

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
            // Its renamed variables say what they are bound to as the originals did.
            collectFunctionBindings renamedBody ctx.FunctionBindings
            let innerBb = BlockBuilder(ctx.Gen)
            let entryId = innerBb.CurrentBlockId
            let innerCtx = {
                Gen = ctx.Gen
                FunctionBindings = ctx.FunctionBindings
                CurrentFunction = Some f.Name
                Builder = innerBb
                CtrlStack = []
                TryStack = []
                ExtraFunctions = ctx.ExtraFunctions
                LetRecBindings = Map.empty
                LambdaLifted = mergedLambdaLifted
                ClosureExtraCaptures = mergedClosureExtraCaps
                LetRecReturn = None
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
                FunctionBindings = ctx.FunctionBindings
                CurrentFunction = Some f.Name
                Builder = innerBb
                CtrlStack = []
                TryStack = []
                ExtraFunctions = ctx.ExtraFunctions
                LetRecBindings = Map.empty
                LambdaLifted = mergedLambdaLifted
                ClosureExtraCaptures = mergedClosureExtraCaps
                LetRecReturn = None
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
                FunctionBindings = ctx.FunctionBindings
                CurrentFunction = Some f.Name
                Builder = innerBb
                CtrlStack = []
                TryStack = []
                ExtraFunctions = ctx.ExtraFunctions
                LetRecBindings = Map.empty
                LambdaLifted = mergedLambdaLifted
                ClosureExtraCaptures = mergedClosureExtraCaps
                LetRecReturn = None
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

        // Handle remaining capturable functions with inline dispatch
        let ctx = { ctx with
                        LambdaLifted = if lambdaLiftedMap.IsEmpty then ctx.LambdaLifted
                                       else Map.foldBack Map.add lambdaLiftedMap ctx.LambdaLifted
                        ClosureExtraCaptures = mergedClosureExtraCaps
                        FuncRenames = allRenames }
        if capturableInline.IsEmpty then
            convertTerm ctx body
        else
            // Generate fresh names for inline dispatch parameters to avoid
            // collisions with hoisted variables in the enclosing function.
            // E.g. function push(val) { ... } where the enclosing function
            // also has var val — both produce SSet("val", ...) in the CFG.
            let paramRenameMap = System.Collections.Generic.Dictionary<Ident, Map<Ident, Ident>>()
            let bindingInfos =
                capturableInline |> List.map (fun f ->
                    let fName = Ident.name f.Name
                    let freshParams =
                        f.Params |> List.map (fun p ->
                            let fresh = bb.FreshVar(fName + "_p_" + Ident.name p)
                            Ident.renamed p (Ident.name fresh) (Ident.ns fresh))
                    let renameMap = List.zip f.Params freshParams |> Map.ofList
                    paramRenameMap.[f.Name] <- renameMap
                    let info = {
                        EntryBlock = bb.NewBlock()
                        DispatchBlock = bb.NewBlock()
                        // The call site's number, and what the function returns (its name states it).
                        RetAddrVar = bb.FreshVar(fName + "_ra") |> Ident.withKind ValueKind.Int
                        RetValVar =
                            let rv = bb.FreshVar(fName + "_rv")
                            Ident.renamed f.Name (Ident.name rv) (Ident.ns rv)
                        Params = freshParams
                        CallSites = ResizeArray()
                    }
                    (f.Name, info))
            let bindingMap = bindingInfos |> Map.ofList
            let mergedLifted = Map.foldBack Map.add lambdaLiftedMap ctx.LambdaLifted
            let innerCtx = { ctx with LetRecBindings = Map.foldBack Map.add bindingMap ctx.LetRecBindings; LambdaLifted = mergedLifted }

            // Jump past binding bodies
            let mainBlock = bb.NewBlock()
            bb.FinishAndStartBlock(TGoto mainBlock, bb.NewBlock())

            // Emit each binding body — TReturn inside redirects to dispatch block
            // Rename local variables AND parameters in each body to avoid collisions
            // between inline dispatch functions sharing the same CFG, and between
            // inline function parameters and enclosing function variables.
            for f in capturableInline do
                let info = Map.find f.Name bindingMap
                let bodyCtx = { innerCtx with LetRecReturn = Some { RetValVar = info.RetValVar; DispatchBlock = info.DispatchBlock; TryDepth = innerCtx.TryStack.Length } }
                bb.FinishAndStartBlock(TGoto info.EntryBlock, info.EntryBlock)
                // Rename both parameters and SLet-defined locals in the body
                let paramRename = paramRenameMap.[f.Name]
                let localVars = collectSLetVarsTerm f.Body
                let localRename = localVars |> Set.fold (fun acc v ->
                    if Map.containsKey v paramRename then acc  // param already renamed
                    else Map.add v (renamedVar ctx.Gen v) acc) paramRename
                let renamedBody = if Map.isEmpty localRename then f.Body else renameTerm localRename f.Body
                collectFunctionBindings renamedBody ctx.FunctionBindings
                let result = convertTerm bodyCtx renamedBody
                bb.Emit(SSet(info.RetValVar, result))
                bb.FinishAndStartBlock(TGoto info.DispatchBlock, bb.NewBlock())

            // Emit main body
            bb.FinishAndStartBlock(TGoto mainBlock, mainBlock)
            let mainResult = convertTerm innerCtx body

            // Build dispatch blocks
            let afterBlock = bb.NewBlock()
            bb.FinishAndStartBlock(TGoto afterBlock, bb.NewBlock())
            for (_, info) in bindingInfos do
                let sites = Seq.toList info.CallSites
                bb.FinishAndStartBlock(TGoto info.DispatchBlock, info.DispatchBlock)
                match sites with
                | [] ->
                    bb.FinishAndStartBlock(TGoto afterBlock, bb.NewBlock())
                | [(_, cont)] ->
                    bb.FinishAndStartBlock(TGoto cont, bb.NewBlock())
                | _ ->
                    let rec emitChain = function
                        | [(_, cont)] ->
                            bb.FinishAndStartBlock(TGoto cont, bb.NewBlock())
                        | (id, cont) :: rest ->
                            let cmpVar = bb.FreshVar("_racmp") |> Ident.withKind ValueKind.Int
                            bb.Emit(SLet([cmpVar], EOp(ICmp(W64, Eq), [AVar info.RetAddrVar; AInt id])))
                            let nextBlock = bb.NewBlock()
                            bb.FinishAndStartBlock(TIfRawBool(AVar cmpVar, cont, nextBlock), nextBlock)
                            emitChain rest
                        | [] -> ()
                    emitChain sites

            bb.FinishAndStartBlock(TGoto afterBlock, afterBlock)
            mainResult

    | C.TTry(body, exnVar, handler) ->
        let joinBlock = bb.NewBlock()
        let resultVar = bb.FreshVar("try_r")
        let resultBoxVar = bb.FreshVar("try_r_box")
        let handlerBlock = bb.NewBlock()

        // Allocate box for try result (needed because both try body and handler assign it,
        // and the try block has an exception edge — manual boxing bypasses BoxingDecision)
        bb.Emit(SLet([resultBoxVar], EAllocBox(AUndefined)))

        let tryInfo = { HandlerBlock = handlerBlock }
        let bodyCtx = { ctx with TryStack = tryInfo :: ctx.TryStack }
        // Emit SPushCatch before try body (for runtime throws like IC TypeError)
        bb.Emit(SPushCatch(handlerBlock))
        let bodyVal = convertTerm bodyCtx body
        bb.Emit(SStoreBox(AVar resultBoxVar, bodyVal))
        // Emit SPopCatch after try body (normal exit)
        bb.Emit(SPopCatch)
        bb.FinishAndStartBlock(TGoto joinBlock, handlerBlock)

        // Load exception from context field (written by ThrowWithUnwind or store_exn_value)
        bb.Emit(SSemanticBuiltin(exnVar, HighLang.semanticBuiltinRef RuntimeSemantics "load_exn_value", []))
        let hVal = convertTerm ctx handler
        bb.Emit(SStoreBox(AVar resultBoxVar, hVal))
        bb.FinishAndStartBlock(TGoto joinBlock, joinBlock)

        // In join block, load result from box
        bb.Emit(SLet([resultVar], ELoadBox(AVar resultBoxVar)))
        AVar resultVar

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
        FunctionBindings = functionBindingsOf f.Body
        CurrentFunction = Some f.Name
        Builder = bb
        CtrlStack = []
        TryStack = []
        ExtraFunctions = extras
        LetRecBindings = Map.empty
        LambdaLifted = Map.empty
        ClosureExtraCaptures = Map.empty
        LetRecReturn = None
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
        FunctionBindings = functionBindingsOf m.Main
        CurrentFunction = None
        Builder = bb
        CtrlStack = []
        TryStack = []
        ExtraFunctions = extras
        LetRecBindings = Map.empty
        LambdaLifted = Map.empty
        ClosureExtraCaptures = Map.empty
        LetRecReturn = None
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
