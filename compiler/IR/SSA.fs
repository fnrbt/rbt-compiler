/// SSA construction: phi placement via dominance frontiers + variable rename along dom tree.
/// After this pass, every variable is single-assignment (no SSet for unboxed vars).
module Js.IR.SSA

open Js.IR.CfgIR
open Js.IR.CFG
open Js.IR.Dominators
open Js.IR.Ident
module FrameState = Js.IR.FrameState

let private legacyBuiltinError pass name =
    failwithf "%s requires explicit SSemanticBuiltin nodes; found legacy builtin '%s'" pass name

// ============================================================================
// SSA types
// ============================================================================

/// A phi function at a join point
type Phi = {
    Var: Var                         // original variable
    Result: Var                      // SSA name (v_N)
    mutable Args: Map<BlockId, Atom>  // predecessor block → value from that pred
}

/// SSA-transformed block
type SSABlock = {
    Id: BlockId
    Phis: Phi list
    Stmts: Stmt list        // SSA-renamed
    Term: Term               // SSA-renamed
    Succs: BlockId list
    ExnSucc: BlockId option
    Preds: BlockId list
}

/// SSA-transformed function CFG
type SSACFG = {
    Name: Ident
    Params: Var list
    Entry: BlockId
    Blocks: Map<BlockId, SSABlock>
}

// ============================================================================
// SSA use collection
// ============================================================================

let private atomVars = function
    | AVar v -> Set.singleton v
    | AInt _ | AFloat _ | ABool _ | AString _ | ANull | AUndefined -> Set.empty

let private atomsVars atoms =
    atoms |> List.fold (fun acc atom -> Set.union acc (atomVars atom)) Set.empty

let private exprVars = function
    | EAtom atom -> atomVars atom
    | EOp(_, args)
    | EJsOp(_, args)
    | EJsNewArray args
    | EMakeClosure(_, args) -> atomsVars args
    | ELoad(_, ptr)
    | EJsPropGet(ptr, _)
    | EICGet(ptr, _, _)
    | EAllocBox ptr
    | ELoadBox ptr -> atomVars ptr
    | EJsPropGetDyn(obj, key)
    | EJsArrayGet(obj, key) -> atomsVars [obj; key]
    | EJsNewObject props -> props |> List.map snd |> atomsVars
    | EFuncAddr _
    | EEnvGet _ -> Set.empty

let private stmtUseVars = function
    | SLet(_, expr) -> exprVars expr
    | SSet(_, atom) -> atomVars atom
    | SStore(_, ptr, value)
    | SStoreBox(ptr, value) -> atomsVars [ptr; value]
    | SJsArraySet(arr, idx, value) -> atomsVars [arr; idx; value]
    | SJsPropSet(obj, _, value) -> atomsVars [obj; value]
    | SJsPropSetDyn(obj, key, value) -> atomsVars [obj; key; value]
    | SCall(_, _, args)
    | SJsCall(_, _, args)
    | SSemanticBuiltin(_, _, args)
    | SIntrinsic(_, _, args) -> atomsVars args
    | SBuiltin(_, name, _) ->
        legacyBuiltinError "SSA.stmtUseVars" name
    | SCallIndirect(_, addr, args)
    | SJsCallIndirect(_, addr, args)
    | SJsClosureCall(_, addr, args)
    | SInternalClosureCall(_, addr, args)
    | SFSharpClosureCall(_, addr, args) -> Set.union (atomVars addr) (atomsVars args)
    | SAwait(_, promise, site, _) -> Set.add site.AsyncPromise (atomVars promise)
    | SYield(_, value, genState) -> Set.add genState (atomVars value)
    | SPushCatch _
    | SPopCatch -> Set.empty

let private termVars = function
    | TGoto _ -> Set.empty
    | TIfJsBool(cond, _, _)
    | TIfRawBool(cond, _, _) -> atomVars cond
    | TReturn atom
    | THalt atom -> atomVars atom
    | TThrow(_, payload) -> atomsVars payload

let private stmtDefVars = function
    | SLet(vars, _) -> Set.ofList vars
    | SSet(v, _) -> Set.singleton v
    | SCall(r, _, _)
    | SCallIndirect(r, _, _)
    | SJsCall(r, _, _)
    | SJsCallIndirect(r, _, _)
    | SJsClosureCall(r, _, _)
    | SInternalClosureCall(r, _, _)
    | SFSharpClosureCall(r, _, _)
    | SSemanticBuiltin(r, _, _)
    | SIntrinsic(r, _, _)
    | SAwait(r, _, _, _)
    | SYield(r, _, _) -> Set.singleton r
    | SBuiltin(_, name, _) ->
        legacyBuiltinError "SSA.stmtDefVars" name
    | SStore _
    | SStoreBox _
    | SJsArraySet _
    | SJsPropSet _
    | SJsPropSetDyn _
    | SPushCatch _
    | SPopCatch -> Set.empty

let private phiArgVars (phi: Phi) =
    phi.Args
    |> Seq.fold (fun acc kv -> Set.union acc (atomVars kv.Value)) Set.empty

let private livenessPrunedPhiMinBlocks () =
    match System.Int32.TryParse(System.Environment.GetEnvironmentVariable("JS_SSA_LIVE_PHI_MIN_BLOCKS")) with
    | true, value when value >= 0 -> value
    | _ -> 20000

let private computeIsLiveIn (cfg: FunCFG) : Var -> BlockId -> bool =
    let blockUseDef (block: Block) =
        let mutable defs = Set.empty
        let mutable uses = Set.empty

        let addUses vars =
            for v in vars do
                if not (Set.contains v defs) then
                    uses <- Set.add v uses

        for stmt in block.Stmts do
            addUses (stmtUseVars stmt)
            defs <- Set.union defs (stmtDefVars stmt)

        addUses (termVars block.Term)
        uses, defs

    let useDef =
        cfg.Blocks
        |> Map.map (fun _ block -> blockUseDef block)

    let successors (block: Block) =
        match block.ExnSucc with
        | Some exnSucc when not (List.contains exnSucc block.Succs) -> exnSucc :: block.Succs
        | _ -> block.Succs

    let memo = System.Collections.Generic.Dictionary<Var * BlockId, bool>()

    let rec search (v: Var) (visited: System.Collections.Generic.HashSet<BlockId>) (bid: BlockId) =
        match memo.TryGetValue((v, bid)) with
        | true, result -> result
        | false, _ ->
            if visited.Contains bid then
                false
            else
                visited.Add bid |> ignore
                let result =
                    match Map.tryFind bid useDef, Map.tryFind bid cfg.Blocks with
                    | Some (uses, defs), Some block ->
                        if Set.contains v uses then
                            true
                        elif Set.contains v defs then
                            false
                        else
                            successors block
                            |> List.exists (search v visited)
                    | _ -> false
                memo.[(v, bid)] <- result
                result

    fun v bid ->
        search v (System.Collections.Generic.HashSet<BlockId>()) bid

// ============================================================================
// Phi placement (Cytron et al.)
// ============================================================================

/// Place phi functions using dominance frontiers.
/// For each variable v, collect blocks where v is defined (including SSet),
/// then for each def block B, for each D in B's dominance frontier,
/// insert phi for v at D if not already there, add D to worklist.
let placePhis (cfg: FunCFG) (dom: DomInfo) : Map<BlockId, Phi list> =
    let mutable phis: Map<BlockId, Map<Var, Phi>> = Map.empty
    let useLivenessPruning = cfg.Blocks.Count >= livenessPrunedPhiMinBlocks ()
    let isLiveIn =
        if useLivenessPruning then
            computeIsLiveIn cfg
        else
            fun _ _ -> true
    for KeyValue(id, _) in cfg.Blocks do
        phis <- Map.add id Map.empty phis

    let mutable counter = 0
    let freshSSA (v: Var) =
        counter <- counter + 1
        let n = Ident.gen (Ident.name v + "_phi" + string counter)
        match FrameState.tryGet v with
        | Some _ -> FrameState.copy n v
        | None -> ()
        n

    // Collect all variables that have definitions (SLet or SSet)
    // Also include function parameters as definitions at the entry block
    let allDefs =
        let paramDefs = cfg.Params |> List.map (fun p -> (p, [cfg.Entry]))
        let blockDefs =
            cfg.Blocks |> Map.toList |> List.collect (fun (bid, block) ->
                block.Stmts |> List.collect (fun s ->
                    match s with
                    | SLet(vars, _) -> vars |> List.map (fun v -> (v, [bid]))
                    | SSet(v, _) -> [(v, [bid])]
                    | SCall(r, _, _) | SCallIndirect(r, _, _)
                    | SJsCall(r, _, _) | SJsCallIndirect(r, _, _)
                    | SJsClosureCall(r, _, _)
                    | SInternalClosureCall(r, _, _) | SFSharpClosureCall(r, _, _) | SSemanticBuiltin(r, _, _)
                    | SIntrinsic(r, _, _) | SAwait(r, _, _, _) | SYield(r, _, _) -> [(r, [bid])]
                    | SBuiltin(_, name, _) ->
                        legacyBuiltinError "SSA.defBlocks" name
                    | _ -> []))
        (paramDefs @ blockDefs)
        |> List.groupBy fst
        |> List.map (fun (v, pairs) -> (v, pairs |> List.collect snd |> List.distinct))
        |> Map.ofList

    // For each variable, place phis at dominance frontiers.
    // Even single-def variables need phis when defined inside loops,
    // since their dominance frontier includes the loop header.
    for KeyValue(v, defBlocks) in allDefs do
        let mutable worklist = defBlocks
        let mutable processed = Set.ofList defBlocks
        let mutable hasPhiAt = Set.empty

        while not worklist.IsEmpty do
            let b = List.head worklist
            worklist <- List.tail worklist

            let df = Map.tryFind b dom.DomFrontier |> Option.defaultValue Set.empty
            for d in df do
                if isLiveIn v d && not (Set.contains d hasPhiAt) then
                    hasPhiAt <- Set.add d hasPhiAt
                    let phiName = freshSSA v
                    let phi = { Var = v; Result = phiName; Args = Map.empty }
                    let blockPhis = Map.find d phis
                    phis <- Map.add d (Map.add v phi blockPhis) phis

                    if not (Set.contains d processed) then
                        processed <- Set.add d processed
                        worklist <- d :: worklist

    // Convert to lists
    phis |> Map.map (fun _ phiMap -> phiMap |> Map.toList |> List.map snd)

// ============================================================================
// Variable rename (dom tree walk)
// ============================================================================

/// Rename variables in SSA form by walking the dominator tree.
/// Maintains a per-variable stack of the current SSA name.
let rename (cfg: FunCFG) (dom: DomInfo) (phiMap: Map<BlockId, Phi list>) : SSACFG =
    let mutable counter = 0
    let freshSSA (v: Var) =
        counter <- counter + 1
        let n = Ident.gen (Ident.name v + "_" + string counter)
        if Ident.isSource v then
            FrameState.set n (FrameState.FrameLocal(Ident.name v))
        else
            FrameState.copy n v
        n

    // Per-variable stack of current SSA name
    let stacks = System.Collections.Generic.Dictionary<Ident, Ident list>()
    let pushVar (v: Ident) (ssaName: Ident) =
        if stacks.ContainsKey(v) then
            stacks.[v] <- ssaName :: stacks.[v]
        else
            stacks.[v] <- [ssaName]
    let popVar (v: Ident) =
        if stacks.ContainsKey(v) && not stacks.[v].IsEmpty then
            stacks.[v] <- List.tail stacks.[v]
    let currentName (v: Ident) : Ident =
        if stacks.ContainsKey(v) && not stacks.[v].IsEmpty then
            List.head stacks.[v]
        else
            v  // If not renamed, use original (may be external/parameter)

    // Initialize parameter names
    for p in cfg.Params do
        pushVar p p  // params keep their original name

    // Result blocks
    let resultBlocks = System.Collections.Generic.Dictionary<BlockId, SSABlock>()

    // Rename atom
    let renameAtom (a: Atom) : Atom =
        match a with
        | AVar v -> AVar(currentName v)
        | _ -> a

    // Rename atoms in expression
    let renameExpr (e: Expr) : Expr =
        match e with
        | EAtom a -> EAtom(renameAtom a)
        | EOp(op, args) -> EOp(op, args |> List.map renameAtom)
        | EJsOp(op, args) -> EJsOp(op, args |> List.map renameAtom)
        | ELoad(w, a) -> ELoad(w, renameAtom a)
        | EJsPropGet(a, p) -> EJsPropGet(renameAtom a, p)
        | EJsPropGetDyn(a, b) -> EJsPropGetDyn(renameAtom a, renameAtom b)
        | EJsArrayGet(a, b) -> EJsArrayGet(renameAtom a, renameAtom b)
        | EJsNewArray args -> EJsNewArray(args |> List.map renameAtom)
        | EJsNewObject props -> EJsNewObject(props |> List.map (fun (k, v) -> (k, renameAtom v)))
        | EFuncAddr _ | EEnvGet _ -> e
        | EICGet(a, h, ic) -> EICGet(renameAtom a, h, ic)
        | EAllocBox a -> EAllocBox(renameAtom a)
        | ELoadBox a -> ELoadBox(renameAtom a)
        | EMakeClosure(f, caps) -> EMakeClosure(f, caps |> List.map renameAtom)

    // Rename statement: rename uses, then define new SSA name for defs
    let renameStmt (s: Stmt) : Stmt * Var list =
        match s with
        | SLet(vars, expr) ->
            let expr' = renameExpr expr
            let ssaNames = vars |> List.map (fun v ->
                let n = freshSSA v
                pushVar v n
                n)
            SLet(ssaNames, expr'), ssaNames
        | SSet(v, a) ->
            let a' = renameAtom a
            let n = freshSSA v
            pushVar v n
            // SSA: SSet becomes SLet (single assignment)
            SLet([n], EAtom a'), [n]
        | SStore(w, p, v) -> SStore(w, renameAtom p, renameAtom v), []
        | SJsPropSet(o, p, v) -> SJsPropSet(renameAtom o, p, renameAtom v), []
        | SJsPropSetDyn(o, k, v) -> SJsPropSetDyn(renameAtom o, renameAtom k, renameAtom v), []
        | SJsArraySet(a, i, v) -> SJsArraySet(renameAtom a, renameAtom i, renameAtom v), []
        | SStoreBox(b, v) -> SStoreBox(renameAtom b, renameAtom v), []
        | SCall(r, f, args) ->
            let args' = args |> List.map renameAtom
            let n = freshSSA r
            pushVar r n
            SCall(n, f, args'), [n]
        | SCallIndirect(r, addr, args) ->
            let addr' = renameAtom addr
            let args' = args |> List.map renameAtom
            let n = freshSSA r
            pushVar r n
            SCallIndirect(n, addr', args'), [n]
        | SJsCall(r, f, args) ->
            let args' = args |> List.map renameAtom
            let n = freshSSA r
            pushVar r n
            SJsCall(n, f, args'), [n]
        | SJsCallIndirect(r, addr, args) ->
            let addr' = renameAtom addr
            let args' = args |> List.map renameAtom
            let n = freshSSA r
            pushVar r n
            SJsCallIndirect(n, addr', args'), [n]
        | SJsClosureCall(r, clo, args) ->
            let clo' = renameAtom clo
            let args' = args |> List.map renameAtom
            let n = freshSSA r
            pushVar r n
            SJsClosureCall(n, clo', args'), [n]
        | SInternalClosureCall(r, clo, args) ->
            let clo' = renameAtom clo
            let args' = args |> List.map renameAtom
            let n = freshSSA r
            pushVar r n
            SInternalClosureCall(n, clo', args'), [n]
        | SFSharpClosureCall(r, clo, args) ->
            let clo' = renameAtom clo
            let args' = args |> List.map renameAtom
            let n = freshSSA r
            pushVar r n
            SFSharpClosureCall(n, clo', args'), [n]
        | SBuiltin(_, name, _) ->
            legacyBuiltinError "SSA" name
        | SSemanticBuiltin(r, builtin, args) ->
            let args' = args |> List.map renameAtom
            let n = freshSSA r
            pushVar r n
            SSemanticBuiltin(n, builtin, args'), [n]
        | SIntrinsic(r, intr, args) ->
            let args' = args |> List.map renameAtom
            let n = freshSSA r
            pushVar r n
            SIntrinsic(n, intr, args'), [n]
        | SAwait(r, p, site, rejectedHandler) ->
            let p' = renameAtom p
            // SSA renames the asyncPromise binding; the JsIR SiteId is identity and never changes.
            let site' = { site with AsyncPromise = currentName site.AsyncPromise }
            let n = freshSSA r
            pushVar r n
            SAwait(n, p', site', rejectedHandler), [n]
        | SYield(r, v, gs) ->
            let v' = renameAtom v
            let gs' = currentName gs
            let n = freshSSA r
            pushVar r n
            SYield(n, v', gs'), [n]
        | SPushCatch(hb) -> SPushCatch(hb), []
        | SPopCatch -> SPopCatch, []

    // Rename terminator
    let renameTerm (t: Term) : Term =
        match t with
        | TGoto bid -> TGoto bid
        | TIfJsBool(c, tb, eb) -> TIfJsBool(renameAtom c, tb, eb)
        | TIfRawBool(c, tb, eb) -> TIfRawBool(renameAtom c, tb, eb)
        | TReturn a -> TReturn(renameAtom a)
        | TThrow(tag, payload) -> TThrow(tag, payload |> List.map renameAtom)
        | THalt a -> THalt(renameAtom a)

    // Walk dominator tree
    let rec walkBlock (bid: BlockId) =
        let block = Map.find bid cfg.Blocks
        let blockPhis = Map.tryFind bid phiMap |> Option.defaultValue []

        // Track pushes for cleanup
        let pushed = System.Collections.Generic.Dictionary<Var, int>()
        let trackPush (v: Var) =
            match pushed.TryGetValue(v) with
            | true, n -> pushed.[v] <- n + 1
            | false, _ -> pushed.[v] <- 1

        // Process phis: define new SSA names for phi results
        let phis' = blockPhis |> List.map (fun phi ->
            pushVar phi.Var phi.Result
            trackPush phi.Var
            phi)

        // Process statements
        let stmts' = block.Stmts |> List.map (fun s ->
            let (s', defs) = renameStmt s
            for _ in defs do
                // renameStmt already pushed; we just track for cleanup
                ()
            s')

        // Track stmt defs for cleanup
        let stmtDefs = block.Stmts |> List.collect (fun s ->
            match s with
            | SLet(vars, _) -> vars
            | SSet(v, _) -> [v]
            | SCall(r, _, _) | SCallIndirect(r, _, _)
            | SJsCall(r, _, _) | SJsCallIndirect(r, _, _)
            | SJsClosureCall(r, _, _)
            | SInternalClosureCall(r, _, _) | SFSharpClosureCall(r, _, _) | SSemanticBuiltin(r, _, _)
            | SIntrinsic(r, _, _) | SAwait(r, _, _, _) | SYield(r, _, _) -> [r]
            | SBuiltin(_, name, _) ->
                legacyBuiltinError "SSA.stmtDefs" name
            | _ -> [])
        for v in stmtDefs do
            trackPush v

        // Rename terminator
        let term' = renameTerm block.Term

        // Fill phi args in successor blocks
        // When a variable has no definition on the current path (empty stack),
        // use AUndefined instead of the raw name. This happens with nested
        // if-expressions where inner result variables are only defined in
        // inner branches but phis propagate to outer join points.
        for succ in block.Succs do
            let succPhis = Map.tryFind succ phiMap |> Option.defaultValue []
            for phi in succPhis do
                let value =
                    if stacks.ContainsKey(phi.Var) && not stacks.[phi.Var].IsEmpty then
                        AVar(List.head stacks.[phi.Var])
                    else
                        AUndefined
                phi.Args <- Map.add bid value phi.Args

        // Also fill for exception successor
        match block.ExnSucc with
        | Some handler ->
            let handlerPhis = Map.tryFind handler phiMap |> Option.defaultValue []
            for phi in handlerPhis do
                let value =
                    if stacks.ContainsKey(phi.Var) && not stacks.[phi.Var].IsEmpty then
                        AVar(List.head stacks.[phi.Var])
                    else
                        AUndefined
                phi.Args <- Map.add bid value phi.Args
        | None -> ()

        // Store result block
        resultBlocks.[bid] <- {
            Id = bid
            Phis = phis'
            Stmts = stmts'
            Term = term'
            Succs = block.Succs
            ExnSucc = block.ExnSucc
            Preds = block.Preds
        }

        // Recurse into dominator tree children
        let children = Map.tryFind bid dom.DomChildren |> Option.defaultValue []
        for child in children do
            walkBlock child

        // Pop all pushed names
        for KeyValue(v, count) in pushed do
            for _ in 1..count do popVar v

    walkBlock cfg.Entry

    { Name = cfg.Name
      Params = cfg.Params
      Entry = cfg.Entry
      Blocks = resultBlocks |> Seq.map (fun kv -> (kv.Key, kv.Value)) |> Map.ofSeq }

// ============================================================================
// Dead phi pruning
// ============================================================================

/// Remove SSA phis whose results are only used by other dead phis.
///
/// Cytron placement creates loop-header phis for variables defined in loop bodies,
/// even when those variables are block-local temporaries. CPS read-off turns every
/// block phi into a continuation parameter, so dead phi cycles become large
/// self-sustaining continuation argument lists unless they are removed here.
let private pruneDeadPhis (ssa: SSACFG) : SSACFG =
    let phiByResult = System.Collections.Generic.Dictionary<Ident, Phi>()

    for KeyValue(_, block) in ssa.Blocks do
        for phi in block.Phis do
            phiByResult.[phi.Result] <- phi

    if phiByResult.Count = 0 then
        ssa
    else
        let work = System.Collections.Generic.Stack<Ident>()
        let mutable live = Set.empty

        let addLive v =
            if not (Set.contains v live) then
                live <- Set.add v live
                work.Push v

        for KeyValue(_, block) in ssa.Blocks do
            for stmt in block.Stmts do
                for v in stmtUseVars stmt do addLive v
            for v in termVars block.Term do addLive v

        while work.Count > 0 do
            let v = work.Pop()
            match phiByResult.TryGetValue v with
            | true, phi ->
                for argVar in phiArgVars phi do
                    addLive argVar
            | false, _ -> ()

        let blocks' =
            ssa.Blocks
            |> Map.map (fun _ block ->
                { block with Phis = block.Phis |> List.filter (fun phi -> Set.contains phi.Result live) })

        { ssa with Blocks = blocks' }

// ============================================================================
// Combined: place phis + rename
// ============================================================================

/// Run full SSA construction: phi placement followed by rename
let constructSSA (cfg: FunCFG) (dom: DomInfo) : SSACFG =
    let phiMap = placePhis cfg dom
    rename cfg dom phiMap |> pruneDeadPhis

// ============================================================================
// Pretty printing
// ============================================================================

let prettyPhi (phi: Phi) : string =
    let args = phi.Args |> Map.toList |> List.map (fun (bid, a) ->
        sprintf "B%d: %s" bid (CfgIR.prettyAtom a)) |> String.concat ", "
    sprintf "%s = phi(%s)" (Ident.toLabel phi.Result) args

let prettySSABlock (b: SSABlock) : string =
    let phis = b.Phis |> List.map (fun p -> "    " + prettyPhi p) |> String.concat "\n"
    let stmts = b.Stmts |> List.map (fun s -> "    " + CfgIR.prettyStmt s) |> String.concat "\n"
    let term = "    " + CfgIR.prettyTerm b.Term
    let preds = sprintf "    ; preds: %s" (b.Preds |> List.map (sprintf "B%d") |> String.concat ", ")
    let header = sprintf "  B%d:" b.Id
    let parts = [header; preds]
                @ (if phis <> "" then [phis] else [])
                @ (if stmts <> "" then [stmts] else [])
                @ [term]
    String.concat "\n" parts

let prettySSACFG (ssa: SSACFG) : string =
    let blocks = ssa.Blocks |> Map.toList |> List.sortBy fst
                 |> List.map (snd >> prettySSABlock) |> String.concat "\n\n"
    sprintf "fun %s(%s) entry=B%d\n%s" (Ident.toLabel ssa.Name) (ssa.Params |> List.map Ident.toLabel |> String.concat ", ") ssa.Entry blocks
