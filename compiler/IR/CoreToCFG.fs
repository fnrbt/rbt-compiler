/// Core → CfgIR lowering
/// Takes tree-structured Core IR and lowers to flat CFG blocks.
/// Handles: Block/Loop/Break/Continue → labeled blocks with gotos,
/// LetRec → inline blocks with dispatch, Try → handler blocks with flow-based throws.
module Js.IR.CoreToCFG

open Js.IR.Types
open Js.IR.CfgIR

module C = Js.IR.Core

// ============================================================================
// Fresh name / block ID generator
// ============================================================================

type FreshGen() =
    let mutable varCounter = 0
    let mutable blockCounter = 0
    member _.FreshVar(prefix: string) =
        varCounter <- varCounter + 1
        sprintf "%s_%d" prefix varCounter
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
let rec private freeVarsExpr (e: C.Expr) (acc: Set<string>) : Set<string> =
    match e with
    | C.EVar v -> Set.add v acc
    | C.ELit _ | C.EFloat _ | C.EString _ | C.EBool _ | C.ENull | C.EUndefined -> acc
    | C.EPrim(_, args) | C.EJsPrim(_, args) | C.EJsNewArray args
    | C.EBuiltin(_, args) | C.EIntrinsic(_, args) ->
        args |> List.fold (fun a e -> freeVarsExpr e a) acc
    | C.ELoad(_, ptr) | C.EAllocBox ptr | C.ELoadBox ptr -> freeVarsExpr ptr acc
    | C.EJsPropGet(obj, _) -> freeVarsExpr obj acc
    | C.EJsPropGetDyn(obj, key) -> freeVarsExpr key (freeVarsExpr obj acc)
    | C.EJsArrayGet(arr, idx) -> freeVarsExpr idx (freeVarsExpr arr acc)
    | C.EJsNewObject props -> props |> List.fold (fun a (_, v) -> freeVarsExpr v a) acc
    | C.EFuncAddr _ | C.EEnvGet _ -> acc
    | C.EICGet(obj, _, _) -> freeVarsExpr obj acc
    | C.ECall(f, args) -> args |> List.fold (fun a e -> freeVarsExpr e a) (freeVarsExpr f acc)
    | C.EClosureCall(clo, args) -> args |> List.fold (fun a e -> freeVarsExpr e a) (freeVarsExpr clo acc)
    | C.EMakeClosure(_, caps) -> caps |> List.fold (fun a e -> freeVarsExpr e a) acc

/// Collect free variables in a Core.Stmt, returning (freeVars, definedVars)
let private freeVarsStmt (s: C.Stmt) (acc: Set<string>) : Set<string> * Set<string> =
    match s with
    | C.SLet(v, e) ->
        (freeVarsExpr e acc, Set.singleton v)
    | C.SSet(v, e) ->
        (freeVarsExpr e acc, Set.singleton v)
    | C.SDo e -> (freeVarsExpr e acc, Set.empty)
    | C.SStore(_, ptr, v) -> (freeVarsExpr v (freeVarsExpr ptr acc), Set.empty)
    | C.SJsPropSet(obj, _, v) -> (freeVarsExpr v (freeVarsExpr obj acc), Set.empty)
    | C.SJsPropSetDyn(obj, key, v) -> (freeVarsExpr v (freeVarsExpr key (freeVarsExpr obj acc)), Set.empty)
    | C.SJsArraySet(arr, idx, v) -> (freeVarsExpr v (freeVarsExpr idx (freeVarsExpr arr acc)), Set.empty)
    | C.SStoreBox(b, v) -> (freeVarsExpr v (freeVarsExpr b acc), Set.empty)

/// Collect all variables defined (SLet/SSet targets) in a term (conservative over-approximation)
let rec private definedVarsTerm (t: C.Term) : Set<string> =
    match t with
    | C.THalt _ -> Set.empty
    | C.TSeq(stmts, term) ->
        let mutable defs = Set.empty
        for s in stmts do
            match s with
            | C.SLet(v, _) | C.SSet(v, _) -> defs <- Set.add v defs
            | _ -> ()
        Set.union defs (definedVarsTerm term)
    | C.TSeqTerm(t1, t2) -> Set.union (definedVarsTerm t1) (definedVarsTerm t2)
    | C.TIf(_, thn, els) -> Set.union (definedVarsTerm thn) (definedVarsTerm els)
    | C.TBlock body | C.TLoop body -> definedVarsTerm body
    | C.TLetRec(_, body) -> definedVarsTerm body
    | C.TTry(body, _, handler) -> Set.union (definedVarsTerm body) (definedVarsTerm handler)
    | C.TAwait(_, _, rv, cont) -> Set.add rv (definedVarsTerm cont)
    | C.TYield(_, _, rv, cont) -> Set.add rv (definedVarsTerm cont)
    | _ -> Set.empty

/// Collect free variables in a Core.Term (variables used but not bound locally)
let rec private freeVarsTerm (t: C.Term) (bound: Set<string>) : Set<string> =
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
        // Variables defined in t1 (even inside branches) are visible in t2
        let t1Defs = definedVarsTerm t1
        let t1Free = freeVarsTerm t1 bound
        let t2Free = freeVarsTerm t2 (Set.union bound t1Defs)
        Set.union t1Free t2Free
    | C.TIf(cond, thn, els) ->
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
        let funFree =
            funs |> List.fold (fun acc f ->
                let paramBound = Set.union b (Set.ofList f.Params)
                let fFree = freeVarsTerm f.Body paramBound
                Set.union acc fFree) Set.empty
        Set.union funFree (freeVarsTerm body b)
    | C.TTry(body, exnVar, handler) ->
        Set.union (freeVarsTerm body bound) (freeVarsTerm handler (Set.add exnVar bound))
    | C.TThrow(_, payload) ->
        payload |> List.fold (fun a e -> Set.union a (freeVarsExpr e Set.empty)) Set.empty
        |> Set.filter (fun v -> not (Set.contains v bound))
    | C.TAwait(e, _, rv, cont) ->
        let eFree = freeVarsExpr e Set.empty |> Set.filter (fun v -> not (Set.contains v bound))
        Set.union eFree (freeVarsTerm cont (Set.add rv bound))
    | C.TYield(e, _, rv, cont) ->
        let eFree = freeVarsExpr e Set.empty |> Set.filter (fun v -> not (Set.contains v bound))
        Set.union eFree (freeVarsTerm cont (Set.add rv bound))

/// Compute free variables of a Core.FunDef (vars used in body but not in params)
let private funDefFreeVars (funs: C.FunDef list) : Map<string, Set<string>> =
    // Only SLet introduces a local binding. SSet mutates an existing binding
    // and must not be treated as a local definition when computing captures.
    let rec letDefinedVarsTerm (t: C.Term) : Set<string> =
        match t with
        | C.THalt _ | C.TBreak _ | C.TContinue _ | C.TThrow _ | C.TReturn _ -> Set.empty
        | C.TSeq(stmts, term) ->
            let defs =
                stmts |> List.fold (fun a s ->
                    match s with
                    | C.SLet(v, _) -> Set.add v a
                    | _ -> a) Set.empty
            Set.union defs (letDefinedVarsTerm term)
        | C.TSeqTerm(t1, t2) -> Set.union (letDefinedVarsTerm t1) (letDefinedVarsTerm t2)
        | C.TIf(_, thn, els) -> Set.union (letDefinedVarsTerm thn) (letDefinedVarsTerm els)
        | C.TBlock body | C.TLoop body -> letDefinedVarsTerm body
        | C.TLetRec(_, body) -> letDefinedVarsTerm body
        | C.TTry(body, _, handler) -> Set.union (letDefinedVarsTerm body) (letDefinedVarsTerm handler)
        | C.TAwait(_, _, rv, cont) | C.TYield(_, _, rv, cont) ->
            Set.add rv (letDefinedVarsTerm cont)

    let funNames = funs |> List.map (fun f -> f.Name) |> Set.ofList
    funs |> List.map (fun f ->
        let bound = Set.union funNames (Set.ofList f.Params)
        let fv = freeVarsTerm f.Body bound
        // Remove only lexical let-bindings from free vars; do not remove SSet
        // targets, since those are often captured outer variables.
        let bodyDefined = letDefinedVarsTerm f.Body
        let fv = Set.difference fv bodyDefined
        (f.Name, fv))
    |> Map.ofList

/// Collect all EFuncAddr name references in a Core.Expr
let rec private collectFuncAddrsExpr (e: C.Expr) (acc: Set<string>) : Set<string> =
    match e with
    | C.EFuncAddr name -> Set.add name acc
    | C.ECall(f, args) | C.EClosureCall(f, args) ->
        args |> List.fold (fun a e -> collectFuncAddrsExpr e a) (collectFuncAddrsExpr f acc)
    | C.EPrim(_, args) | C.EJsPrim(_, args) | C.EJsNewArray args
    | C.EBuiltin(_, args) | C.EIntrinsic(_, args) ->
        args |> List.fold (fun a e -> collectFuncAddrsExpr e a) acc
    | C.ELoad(_, ptr) | C.EAllocBox ptr | C.ELoadBox ptr -> collectFuncAddrsExpr ptr acc
    | C.EJsPropGet(obj, _) | C.EICGet(obj, _, _) -> collectFuncAddrsExpr obj acc
    | C.EJsPropGetDyn(obj, key) -> collectFuncAddrsExpr key (collectFuncAddrsExpr obj acc)
    | C.EJsArrayGet(arr, idx) -> collectFuncAddrsExpr idx (collectFuncAddrsExpr arr acc)
    | C.EJsNewObject props -> props |> List.fold (fun a (_, v) -> collectFuncAddrsExpr v a) acc
    | C.EMakeClosure(name, caps) -> caps |> List.fold (fun a e -> collectFuncAddrsExpr e a) (Set.add name acc)
    | _ -> acc

/// Collect all EFuncAddr name references in a Core.Stmt
let private collectFuncAddrsStmt (s: C.Stmt) (acc: Set<string>) : Set<string> =
    match s with
    | C.SLet(_, e) | C.SSet(_, e) | C.SDo e -> collectFuncAddrsExpr e acc
    | C.SStore(_, p, v) -> collectFuncAddrsExpr v (collectFuncAddrsExpr p acc)
    | C.SJsPropSet(o, _, v) -> collectFuncAddrsExpr v (collectFuncAddrsExpr o acc)
    | C.SJsPropSetDyn(o, k, v) -> collectFuncAddrsExpr v (collectFuncAddrsExpr k (collectFuncAddrsExpr o acc))
    | C.SJsArraySet(arr, i, v) -> collectFuncAddrsExpr v (collectFuncAddrsExpr i (collectFuncAddrsExpr arr acc))
    | C.SStoreBox(b, v) -> collectFuncAddrsExpr v (collectFuncAddrsExpr b acc)

/// Collect all EFuncAddr name references in a Core.Term
let rec private collectFuncAddrsTerm (t: C.Term) (acc: Set<string>) : Set<string> =
    match t with
    | C.THalt e -> collectFuncAddrsExpr e acc
    | C.TSeq(stmts, term) ->
        let acc' = stmts |> List.fold (fun a s -> collectFuncAddrsStmt s a) acc
        collectFuncAddrsTerm term acc'
    | C.TSeqTerm(t1, t2) -> collectFuncAddrsTerm t2 (collectFuncAddrsTerm t1 acc)
    | C.TIf(c, t, e) -> collectFuncAddrsTerm e (collectFuncAddrsTerm t (collectFuncAddrsExpr c acc))
    | C.TBlock b | C.TLoop b -> collectFuncAddrsTerm b acc
    | C.TLetRec(fs, b) ->
        let acc' = fs |> List.fold (fun a f -> collectFuncAddrsTerm f.Body a) acc
        collectFuncAddrsTerm b acc'
    | C.TTry(b, _, h) -> collectFuncAddrsTerm h (collectFuncAddrsTerm b acc)
    | C.TReturn vs | C.TBreak(_, vs) | C.TContinue(_, vs) ->
        vs |> List.fold (fun a e -> collectFuncAddrsExpr e a) acc
    | C.TThrow(_, ps) -> ps |> List.fold (fun a e -> collectFuncAddrsExpr e a) acc
    | C.TAwait(e, _, _, k) -> collectFuncAddrsTerm k (collectFuncAddrsExpr e acc)
    | C.TYield(e, _, _, k) -> collectFuncAddrsTerm k (collectFuncAddrsExpr e acc)

/// Collect all EMakeClosure target names in a Core.Expr
let rec private collectClosureTargetsExpr (e: C.Expr) (acc: Set<string>) : Set<string> =
    match e with
    | C.EMakeClosure(name, caps) ->
        caps |> List.fold (fun a x -> collectClosureTargetsExpr x a) (Set.add name acc)
    | C.ECall(f, args) | C.EClosureCall(f, args) ->
        args |> List.fold (fun a x -> collectClosureTargetsExpr x a) (collectClosureTargetsExpr f acc)
    | C.EPrim(_, args) | C.EJsPrim(_, args) | C.EJsNewArray args
    | C.EBuiltin(_, args) | C.EIntrinsic(_, args) ->
        args |> List.fold (fun a x -> collectClosureTargetsExpr x a) acc
    | C.ELoad(_, ptr) | C.EAllocBox ptr | C.ELoadBox ptr -> collectClosureTargetsExpr ptr acc
    | C.EJsPropGet(obj, _) | C.EICGet(obj, _, _) -> collectClosureTargetsExpr obj acc
    | C.EJsPropGetDyn(obj, key) -> collectClosureTargetsExpr key (collectClosureTargetsExpr obj acc)
    | C.EJsArrayGet(arr, idx) -> collectClosureTargetsExpr idx (collectClosureTargetsExpr arr acc)
    | C.EJsNewObject props -> props |> List.fold (fun a (_, v) -> collectClosureTargetsExpr v a) acc
    | C.ELit _ | C.EFloat _ | C.EString _ | C.EBool _ | C.ENull | C.EUndefined
    | C.EVar _ | C.EFuncAddr _ | C.EEnvGet _ -> acc

/// Collect all EMakeClosure target names in a Core.Stmt
let private collectClosureTargetsStmt (s: C.Stmt) (acc: Set<string>) : Set<string> =
    match s with
    | C.SLet(_, e) | C.SSet(_, e) | C.SDo e -> collectClosureTargetsExpr e acc
    | C.SStore(_, p, v) -> collectClosureTargetsExpr v (collectClosureTargetsExpr p acc)
    | C.SJsPropSet(o, _, v) -> collectClosureTargetsExpr v (collectClosureTargetsExpr o acc)
    | C.SJsPropSetDyn(o, k, v) -> collectClosureTargetsExpr v (collectClosureTargetsExpr k (collectClosureTargetsExpr o acc))
    | C.SJsArraySet(arr, i, v) -> collectClosureTargetsExpr v (collectClosureTargetsExpr i (collectClosureTargetsExpr arr acc))
    | C.SStoreBox(b, v) -> collectClosureTargetsExpr v (collectClosureTargetsExpr b acc)

/// Collect all EMakeClosure target names in a Core.Term
let rec private collectClosureTargetsTerm (t: C.Term) (acc: Set<string>) : Set<string> =
    match t with
    | C.THalt e -> collectClosureTargetsExpr e acc
    | C.TSeq(stmts, term) ->
        let acc' = stmts |> List.fold (fun a s -> collectClosureTargetsStmt s a) acc
        collectClosureTargetsTerm term acc'
    | C.TSeqTerm(t1, t2) -> collectClosureTargetsTerm t2 (collectClosureTargetsTerm t1 acc)
    | C.TIf(c, t, e) -> collectClosureTargetsTerm e (collectClosureTargetsTerm t (collectClosureTargetsExpr c acc))
    | C.TBlock b | C.TLoop b -> collectClosureTargetsTerm b acc
    | C.TLetRec(fs, b) ->
        let acc' = fs |> List.fold (fun a f -> collectClosureTargetsTerm f.Body a) acc
        collectClosureTargetsTerm b acc'
    | C.TTry(b, _, h) -> collectClosureTargetsTerm h (collectClosureTargetsTerm b acc)
    | C.TReturn vs | C.TBreak(_, vs) | C.TContinue(_, vs) ->
        vs |> List.fold (fun a e -> collectClosureTargetsExpr e a) acc
    | C.TThrow(_, ps) -> ps |> List.fold (fun a e -> collectClosureTargetsExpr e a) acc
    | C.TAwait(e, _, _, k) -> collectClosureTargetsTerm k (collectClosureTargetsExpr e acc)
    | C.TYield(e, _, _, k) -> collectClosureTargetsTerm k (collectClosureTargetsExpr e acc)

/// Collect direct label calls ECall(EFuncAddr name, ...)
let rec private collectDirectCallsExpr (e: C.Expr) (acc: Set<string>) : Set<string> =
    match e with
    | C.ECall(C.EFuncAddr name, args) ->
        args |> List.fold (fun a x -> collectDirectCallsExpr x a) (Set.add name acc)
    | C.ECall(f, args) | C.EClosureCall(f, args) ->
        args |> List.fold (fun a x -> collectDirectCallsExpr x a) (collectDirectCallsExpr f acc)
    | C.EPrim(_, args) | C.EJsPrim(_, args) | C.EJsNewArray args
    | C.EBuiltin(_, args) | C.EIntrinsic(_, args) ->
        args |> List.fold (fun a x -> collectDirectCallsExpr x a) acc
    | C.ELoad(_, ptr) | C.EAllocBox ptr | C.ELoadBox ptr -> collectDirectCallsExpr ptr acc
    | C.EJsPropGet(obj, _) | C.EICGet(obj, _, _) -> collectDirectCallsExpr obj acc
    | C.EJsPropGetDyn(obj, key) -> collectDirectCallsExpr key (collectDirectCallsExpr obj acc)
    | C.EJsArrayGet(arr, idx) -> collectDirectCallsExpr idx (collectDirectCallsExpr arr acc)
    | C.EJsNewObject props -> props |> List.fold (fun a (_, v) -> collectDirectCallsExpr v a) acc
    | C.EMakeClosure(_, caps) -> caps |> List.fold (fun a x -> collectDirectCallsExpr x a) acc
    | C.ELit _ | C.EFloat _ | C.EString _ | C.EBool _ | C.ENull | C.EUndefined
    | C.EVar _ | C.EFuncAddr _ | C.EEnvGet _ -> acc

let private collectDirectCallsStmt (s: C.Stmt) (acc: Set<string>) : Set<string> =
    match s with
    | C.SLet(_, e) | C.SSet(_, e) | C.SDo e -> collectDirectCallsExpr e acc
    | C.SStore(_, p, v) -> collectDirectCallsExpr v (collectDirectCallsExpr p acc)
    | C.SJsPropSet(o, _, v) -> collectDirectCallsExpr v (collectDirectCallsExpr o acc)
    | C.SJsPropSetDyn(o, k, v) -> collectDirectCallsExpr v (collectDirectCallsExpr k (collectDirectCallsExpr o acc))
    | C.SJsArraySet(arr, i, v) -> collectDirectCallsExpr v (collectDirectCallsExpr i (collectDirectCallsExpr arr acc))
    | C.SStoreBox(b, v) -> collectDirectCallsExpr v (collectDirectCallsExpr b acc)

let rec private collectDirectCallsTerm (t: C.Term) (acc: Set<string>) : Set<string> =
    match t with
    | C.THalt e -> collectDirectCallsExpr e acc
    | C.TSeq(stmts, term) ->
        let acc' = stmts |> List.fold (fun a s -> collectDirectCallsStmt s a) acc
        collectDirectCallsTerm term acc'
    | C.TSeqTerm(t1, t2) -> collectDirectCallsTerm t2 (collectDirectCallsTerm t1 acc)
    | C.TIf(c, t, e) -> collectDirectCallsTerm e (collectDirectCallsTerm t (collectDirectCallsExpr c acc))
    | C.TBlock b | C.TLoop b -> collectDirectCallsTerm b acc
    | C.TLetRec(fs, b) ->
        let acc' = fs |> List.fold (fun a f -> collectDirectCallsTerm f.Body a) acc
        collectDirectCallsTerm b acc'
    | C.TTry(b, _, h) -> collectDirectCallsTerm h (collectDirectCallsTerm b acc)
    | C.TReturn vs | C.TBreak(_, vs) | C.TContinue(_, vs) ->
        vs |> List.fold (fun a e -> collectDirectCallsExpr e a) acc
    | C.TThrow(_, ps) -> ps |> List.fold (fun a e -> collectDirectCallsExpr e a) acc
    | C.TAwait(e, _, _, k) -> collectDirectCallsTerm k (collectDirectCallsExpr e acc)
    | C.TYield(e, _, _, k) -> collectDirectCallsTerm k (collectDirectCallsExpr e acc)

// ============================================================================
// Control frame stack for Block/Loop
// ============================================================================

type CtrlFrame =
    | BlockFrame of breakTarget: BlockId * resultVar: string
    | LoopFrame of loopHead: BlockId * breakTarget: BlockId * resultVar: string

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
    RetAddrVar: string
    RetValVar: string
    Params: string list
    CallSites: ResizeArray<int64 * BlockId>
}

// ============================================================================
// Conversion context
// ============================================================================

/// When inside a LetRec function body, Return should set the return value
/// variable and jump to the dispatch block instead of emitting TReturn.
type LetRecReturnInfo = {
    RetValVar: string
    DispatchBlock: BlockId
}

type ConvertCtx = {
    Gen: FreshGen
    Builder: BlockBuilder
    CtrlStack: CtrlFrame list
    TryStack: TryInfo list
    ExtraFunctions: ResizeArray<CoreFunDef>
    LetRecBindings: Map<string, LetRecBinding>
    /// When set, we're inside a LetRec function body — Return redirects here
    LetRecReturn: LetRecReturnInfo option
}

// ============================================================================
// Core.Expr → CfgIR.Atom
// ============================================================================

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
        // Complex expression: evaluate to a temp
        let r = bb.FreshVar("r")
        emitExprAsStmt ctx r e
        AVar r

and exprToAtomSimple (e: C.Expr) : Atom option =
    match e with
    | C.ELit n -> Some(AInt n)
    | C.EFloat f -> Some(AFloat f)
    | C.EString s -> Some(AString s)
    | C.EBool b -> Some(ABool b)
    | C.ENull -> Some ANull
    | C.EUndefined -> Some AUndefined
    | C.EVar v -> Some(AVar v)
    | _ -> None

/// Emit a Core.Expr as a CfgIR statement that binds the result to `r`.
and emitExprAsStmt (ctx: ConvertCtx) (r: string) (e: C.Expr) : unit =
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
    | C.ELoad(w, ptr) ->
        let p = exprToAtom ctx ptr
        bb.Emit(SLet([r], ELoad(w, p)))
    | C.EJsPropGet(obj, prop) ->
        let o = exprToAtom ctx obj
        bb.Emit(SLet([r], EJsPropGet(o, prop)))
    | C.EJsPropGetDyn(obj, key) ->
        let o = exprToAtom ctx obj
        let k = exprToAtom ctx key
        bb.Emit(SLet([r], EJsPropGetDyn(o, k)))
    | C.EJsArrayGet(arr, idx) ->
        let a = exprToAtom ctx arr
        let i = exprToAtom ctx idx
        bb.Emit(SLet([r], EJsArrayGet(a, i)))
    | C.EJsNewArray elems ->
        let es = elems |> List.map (exprToAtom ctx)
        bb.Emit(SLet([r], EJsNewArray es))
    | C.EJsNewObject props ->
        let ps = props |> List.map (fun (k, v) -> (k, exprToAtom ctx v))
        bb.Emit(SLet([r], EJsNewObject ps))
    | C.EFuncAddr name ->
        bb.Emit(SLet([r], EFuncAddr name))
    | C.EICGet(obj, h, ic) ->
        let o = exprToAtom ctx obj
        bb.Emit(SLet([r], EICGet(o, h, ic)))
    | C.ECall(C.EFuncAddr func, args) ->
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
            let argAtoms = args |> List.map (exprToAtom ctx)
            bb.Emit(SCall(r, func, argAtoms))
    | C.ECall(addr, args) ->
        let a = exprToAtom ctx addr
        let argAtoms = args |> List.map (exprToAtom ctx)
        bb.Emit(SCallIndirect(r, a, argAtoms))
    | C.EClosureCall(clo, args) ->
        let c = exprToAtom ctx clo
        let argAtoms = args |> List.map (exprToAtom ctx)
        bb.Emit(SClosureCall(r, c, argAtoms))
    | C.EBuiltin(name, args) ->
        let argAtoms = args |> List.map (exprToAtom ctx)
        bb.Emit(SBuiltin(r, name, argAtoms))
    | C.EIntrinsic(intr, args) ->
        let argAtoms = args |> List.map (exprToAtom ctx)
        bb.Emit(SIntrinsic(r, intr, argAtoms))
    | C.EMakeClosure(f, caps) ->
        let capAtoms = caps |> List.map (exprToAtom ctx)
        bb.Emit(SLet([r], EMakeClosure(f, capAtoms)))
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
        emitExprAsStmt ctx name expr
    | C.SSet(name, expr) ->
        let v = exprToAtom ctx expr
        bb.Emit(SSet(name, v))
    | C.SDo expr ->
        let r = bb.FreshVar("_do")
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
    | C.SJsArraySet(arr, idx, value) ->
        let a = exprToAtom ctx arr
        let i = exprToAtom ctx idx
        let v = exprToAtom ctx value
        bb.Emit(SJsArraySet(a, i, v))
    | C.SStoreBox(b, v) ->
        let bAtom = exprToAtom ctx b
        let vAtom = exprToAtom ctx v
        bb.Emit(SStoreBox(bAtom, vAtom))

// ============================================================================
// Core.Term → CfgIR blocks
// ============================================================================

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

    | C.THalt(C.ECall(C.EFuncAddr func, args)) when ctx.LetRecReturn.IsSome && Map.containsKey func ctx.LetRecBindings ->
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

    | C.TIf(cond, thn, els) ->
        let cv = exprToAtom ctx cond
        let joinBlock = bb.NewBlock()
        let thenBlock = bb.NewBlock()
        let elseBlock = bb.NewBlock()
        let resultVar = bb.FreshVar("if_r")

        bb.FinishAndStartBlock(TIf(cv, thenBlock, elseBlock), thenBlock)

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
        let frame = BlockFrame(breakTarget, resultVar)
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
        let frame = LoopFrame(loopHead, breakTarget, resultVar)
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
            let (target, resultVar) =
                match frame with
                | BlockFrame(bt, rv) -> (bt, rv)
                | LoopFrame(_, bt, rv) -> (bt, rv)
            if not values.IsEmpty then
                let v = exprToAtom ctx (List.head values)
                bb.Emit(SSet(resultVar, v))
            bb.FinishAndStartBlock(TGoto target, bb.NewBlock())
            AUndefined

    | C.TContinue(depth, _) ->
        if depth >= ctx.CtrlStack.Length then
            // Defensive fallback: keep compilation moving even if an upstream pass
            // emitted an out-of-scope continue.
            AUndefined
        else
            let frame = ctx.CtrlStack.[depth]
            let loopHead = match frame with
                           | LoopFrame(lh, _, _) -> lh
                           | BlockFrame _ -> failwith "Continue targets Block, not Loop"
            bb.FinishAndStartBlock(TGoto loopHead, bb.NewBlock())
            AUndefined

    | C.TReturn(values) ->
        let v = if values.IsEmpty then AUndefined
                else exprToAtom ctx (List.head values)
        match ctx.LetRecReturn with
        | Some info ->
            // Inside LetRec function body: set return value and jump to dispatch
            bb.Emit(SSet(info.RetValVar, v))
            bb.FinishAndStartBlock(TGoto info.DispatchBlock, bb.NewBlock())
            AUndefined
        | None ->
            bb.FinishAndStartBlock(TReturn v, bb.NewBlock())
            AUndefined

    | C.TLetRec(funs, body) ->
        // Compute free variables for each binding
        let freeVarsMap = funDefFreeVars funs
        // Split: extractable (no free vars) → separate CoreFunDef
        //        capturable (has free vars) → inline dispatch
        let initialExtractable, initialCapturable =
            funs |> List.partition (fun f ->
                Set.isEmpty (Map.find f.Name freeVarsMap))
        // Promote extractable → capturable if they call capturable siblings by label.
        // EFuncAddr references aren't counted as free vars, but extracted functions
        // can't do inline dispatch to capturable siblings (they lack LetRecBindings).
        let capturableNames = initialCapturable |> List.map (fun f -> f.Name) |> Set.ofList
        let extractable, capturable =
            if capturableNames.IsEmpty then
                initialExtractable, initialCapturable
            else
                let promoted, kept =
                    initialExtractable |> List.partition (fun f ->
                        let addrs = collectFuncAddrsTerm f.Body Set.empty
                        not (Set.isEmpty (Set.intersect addrs capturableNames)))
                kept, initialCapturable @ promoted
        // Extract functions with no free variables as separate CoreFunDef
        for f in extractable do
            let innerBb = BlockBuilder(ctx.Gen)
            let entryId = innerBb.CurrentBlockId
            let innerCtx = {
                Gen = ctx.Gen
                Builder = innerBb
                CtrlStack = []
                TryStack = []
                ExtraFunctions = ctx.ExtraFunctions
                LetRecBindings = Map.empty
                LetRecReturn = None
            }
            let result = convertTerm innerCtx f.Body
            let _ = innerBb.Finish(THalt result)
            ctx.ExtraFunctions.Add({
                Name = f.Name
                Params = f.Params
                Blocks = innerBb.GetBlocks()
                Entry = entryId
            })

        // Capturable bindings that are never directly called via label can still be
        // emitted as standalone functions. This preserves entries that are only
        // reached indirectly (e.g. through preassigned function-table slots).
        let directCallNames =
            funs |> List.fold (fun a f -> collectDirectCallsTerm f.Body a) (collectDirectCallsTerm body Set.empty)
        let capturableExtractable, capturableInline =
            capturable |> List.partition (fun f -> not (Set.contains f.Name directCallNames))

        for f in capturableExtractable do
            let innerBb = BlockBuilder(ctx.Gen)
            let entryId = innerBb.CurrentBlockId
            let innerCtx = {
                Gen = ctx.Gen
                Builder = innerBb
                CtrlStack = []
                TryStack = []
                ExtraFunctions = ctx.ExtraFunctions
                LetRecBindings = Map.empty
                LetRecReturn = None
            }
            let result = convertTerm innerCtx f.Body
            let _ = innerBb.Finish(THalt result)
            ctx.ExtraFunctions.Add({
                Name = f.Name
                Params = f.Params
                Blocks = innerBb.GetBlocks()
                Entry = entryId
            })

        // Handle remaining capturable functions with inline dispatch
        if capturableInline.IsEmpty then
            convertTerm ctx body
        else
            let bindingInfos =
                capturableInline |> List.map (fun f ->
                    let info = {
                        EntryBlock = bb.NewBlock()
                        DispatchBlock = bb.NewBlock()
                        RetAddrVar = bb.FreshVar(f.Name + "_ra")
                        RetValVar = bb.FreshVar(f.Name + "_rv")
                        Params = f.Params
                        CallSites = ResizeArray()
                    }
                    (f.Name, info))
            let bindingMap = bindingInfos |> Map.ofList
            let innerCtx = { ctx with LetRecBindings = Map.foldBack Map.add bindingMap ctx.LetRecBindings }

            // Jump past binding bodies
            let mainBlock = bb.NewBlock()
            bb.FinishAndStartBlock(TGoto mainBlock, bb.NewBlock())

            // Emit each binding body — TReturn inside redirects to dispatch block
            for f in capturableInline do
                let info = Map.find f.Name bindingMap
                let bodyCtx = { innerCtx with LetRecReturn = Some { RetValVar = info.RetValVar; DispatchBlock = info.DispatchBlock } }
                bb.FinishAndStartBlock(TGoto info.EntryBlock, info.EntryBlock)
                let result = convertTerm bodyCtx f.Body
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
                            let cmpVar = bb.FreshVar("_racmp")
                            bb.Emit(SLet([cmpVar], EOp(ICmp(W64, Eq), [AVar info.RetAddrVar; AInt id])))
                            let nextBlock = bb.NewBlock()
                            bb.FinishAndStartBlock(TIf(AVar cmpVar, cont, nextBlock), nextBlock)
                            emitChain rest
                        | [] -> ()
                    emitChain sites

            bb.FinishAndStartBlock(TGoto afterBlock, afterBlock)
            mainResult

    | C.TTry(body, exnVar, handler) ->
        let joinBlock = bb.NewBlock()
        let resultVar = bb.FreshVar("try_r")
        let resultBoxVar = resultVar + "_box"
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
        bb.Emit(SBuiltin(exnVar, "load_exn_value", []))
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
            bb.Emit(SBuiltin("_exn_store", "store_exn_value", [payloadVal]))
            // Pop catch frame before jumping to handler (lexical throw bypasses ThrowWithUnwind)
            bb.Emit(SPopCatch)
            bb.FinishAndStartBlock(TGoto tryInfo.HandlerBlock, bb.NewBlock())
            AUndefined
        | [] ->
            let payloadAtoms = payload |> List.map (exprToAtom ctx)
            bb.FinishAndStartBlock(TThrow(tag, payloadAtoms), bb.NewBlock())
            AUndefined

    | C.TAwait(promise, asyncPromise, resultVar, cont) ->
        let p = exprToAtom ctx promise
        bb.Emit(SAwait(resultVar, p, asyncPromise))
        convertTerm ctx cont

    | C.TYield(value, genState, resultVar, cont) ->
        let v = exprToAtom ctx value
        bb.Emit(SYield(resultVar, v, genState))
        convertTerm ctx cont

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
        TryStack = []
        ExtraFunctions = extras
        LetRecBindings = Map.empty
        LetRecReturn = None
    }
    let result = convertTerm ctx f.Body
    let _ = bb.Finish(THalt result)
    { Name = f.Name
      Params = f.Params
      Blocks = bb.GetBlocks()
      Entry = entryId }

let convert (m: C.Module) : CoreModule =
    let gen = FreshGen()
    let extras = ResizeArray<CoreFunDef>()
    let bb = BlockBuilder(gen)
    let ctx = {
        Gen = gen
        Builder = bb
        CtrlStack = []
        TryStack = []
        ExtraFunctions = extras
        LetRecBindings = Map.empty
        LetRecReturn = None
    }
    let mainResult = convertTerm ctx m.Main
    let _ = bb.Finish(THalt mainResult)

    { Functions = Seq.toList extras
      MainBlocks = bb.GetBlocks()
      MainEntry = 0 }
