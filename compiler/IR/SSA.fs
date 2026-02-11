/// SSA construction: phi placement via dominance frontiers + variable rename along dom tree.
/// After this pass, every variable is single-assignment (no SSet for unboxed vars).
module Js.IR.SSA

open Js.IR.CfgIR
open Js.IR.CFG
open Js.IR.Dominators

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
    Name: string
    Params: Var list
    Entry: BlockId
    Blocks: Map<BlockId, SSABlock>
}

// ============================================================================
// Phi placement (Cytron et al.)
// ============================================================================

/// Place phi functions using dominance frontiers.
/// For each variable v, collect blocks where v is defined (including SSet),
/// then for each def block B, for each D in B's dominance frontier,
/// insert phi for v at D if not already there, add D to worklist.
let placePhis (cfg: FunCFG) (dom: DomInfo) : Map<BlockId, Phi list> =
    let mutable phis: Map<BlockId, Map<Var, Phi>> = Map.empty
    for KeyValue(id, _) in cfg.Blocks do
        phis <- Map.add id Map.empty phis

    let mutable counter = 0
    let freshSSA (v: Var) =
        counter <- counter + 1
        sprintf "%s_phi%d" v counter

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
                    | SJsCall(r, _, _, _) | SJsCallIndirect(r, _, _, _)
                    | SClosureCall(r, _, _) | SBuiltin(r, _, _)
                    | SIntrinsic(r, _, _) | SAwait(r, _, _) | SYield(r, _, _) -> [(r, [bid])]
                    | _ -> []))
        (paramDefs @ blockDefs)
        |> List.groupBy fst
        |> List.map (fun (v, pairs) -> (v, pairs |> List.collect snd |> List.distinct))
        |> Map.ofList

    // Only place phis for variables defined in more than one block.
    // Single-block definitions are already in SSA form (no merging needed).
    let multiDefVars = allDefs |> Map.filter (fun _ blocks -> blocks.Length > 1)

    // For each multi-def variable, place phis at dominance frontiers
    for KeyValue(v, defBlocks) in multiDefVars do
        let mutable worklist = defBlocks
        let mutable processed = Set.ofList defBlocks
        let mutable hasPhiAt = Set.empty

        while not worklist.IsEmpty do
            let b = List.head worklist
            worklist <- List.tail worklist

            let df = Map.tryFind b dom.DomFrontier |> Option.defaultValue Set.empty
            for d in df do
                if not (Set.contains d hasPhiAt) then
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
        sprintf "%s_%d" v counter

    // Per-variable stack of current SSA name
    let stacks = System.Collections.Generic.Dictionary<Var, Var list>()
    let pushVar (v: Var) (ssaName: Var) =
        if stacks.ContainsKey(v) then
            stacks.[v] <- ssaName :: stacks.[v]
        else
            stacks.[v] <- [ssaName]
    let popVar (v: Var) =
        if stacks.ContainsKey(v) && not stacks.[v].IsEmpty then
            stacks.[v] <- List.tail stacks.[v]
    let currentName (v: Var) : Var =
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
        | EFuncAddr _ | EThis | EJsArgCount | EJsArgsBase | EEnvGet _ -> e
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
        | SJsCall(r, f, this', args) ->
            let this'' = renameAtom this'
            let args' = args |> List.map renameAtom
            let n = freshSSA r
            pushVar r n
            SJsCall(n, f, this'', args'), [n]
        | SJsCallIndirect(r, addr, this', args) ->
            let addr' = renameAtom addr
            let this'' = renameAtom this'
            let args' = args |> List.map renameAtom
            let n = freshSSA r
            pushVar r n
            SJsCallIndirect(n, addr', this'', args'), [n]
        | SClosureCall(r, clo, args) ->
            let clo' = renameAtom clo
            let args' = args |> List.map renameAtom
            let n = freshSSA r
            pushVar r n
            SClosureCall(n, clo', args'), [n]
        | SBuiltin(r, name, args) ->
            let args' = args |> List.map renameAtom
            let n = freshSSA r
            pushVar r n
            SBuiltin(n, name, args'), [n]
        | SIntrinsic(r, intr, args) ->
            let args' = args |> List.map renameAtom
            let n = freshSSA r
            pushVar r n
            SIntrinsic(n, intr, args'), [n]
        | SAwait(r, p, ap) ->
            let p' = renameAtom p
            let ap' = currentName ap
            let n = freshSSA r
            pushVar r n
            SAwait(n, p', ap'), [n]
        | SYield(r, v, gs) ->
            let v' = renameAtom v
            let gs' = currentName gs
            let n = freshSSA r
            pushVar r n
            SYield(n, v', gs'), [n]

    // Rename terminator
    let renameTerm (t: Term) : Term =
        match t with
        | TGoto bid -> TGoto bid
        | TIf(c, tb, eb) -> TIf(renameAtom c, tb, eb)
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
            | SJsCall(r, _, _, _) | SJsCallIndirect(r, _, _, _)
            | SClosureCall(r, _, _) | SBuiltin(r, _, _)
            | SIntrinsic(r, _, _) | SAwait(r, _, _) | SYield(r, _, _) -> [r]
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
// Combined: place phis + rename
// ============================================================================

/// Run full SSA construction: phi placement followed by rename
let constructSSA (cfg: FunCFG) (dom: DomInfo) : SSACFG =
    let phiMap = placePhis cfg dom
    rename cfg dom phiMap

// ============================================================================
// Pretty printing
// ============================================================================

let prettyPhi (phi: Phi) : string =
    let args = phi.Args |> Map.toList |> List.map (fun (bid, a) ->
        sprintf "B%d: %s" bid (CfgIR.prettyAtom a)) |> String.concat ", "
    sprintf "%s = phi(%s)" phi.Result args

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
    sprintf "fun %s(%s) entry=B%d\n%s" ssa.Name (String.concat ", " ssa.Params) ssa.Entry blocks
