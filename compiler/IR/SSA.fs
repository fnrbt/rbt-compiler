/// SSA construction: phi placement via dominance frontiers + variable rename along dom tree.
/// After this pass, every variable is single-assignment (no SSet for unboxed vars).
module Js.IR.SSA

open Js.IR.CfgIR
open Js.IR.CFG
open Js.IR.Dominators
open Js.IR.Ident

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
    /// Which leading parameters are the receiver / the closure environment.
    Conv: FunConv
    Entry: BlockId
    Blocks: Map<BlockId, SSABlock>
}

// ============================================================================
// SSA use collection
// ============================================================================

let private iterAtomVars f = function
    | AVar v -> f v
    | AInt _ | AFloat _ | ABool _ | AString _ | ANull | AUndefined -> ()

let private iterAtomsVars f atoms =
    for atom in atoms do iterAtomVars f atom

let private iterExprVars f = function
    | EAtom atom -> iterAtomVars f atom
    | EOp(_, args)
    | EJsOp(_, args)
    | EJsNewArray args
    | EMakeClosure(_, args) -> iterAtomsVars f args
    | ELoad(_, _, ptr)
    | EJsPropGet(ptr, _)
    | EICGet(ptr, _, _)
    | EAllocBox ptr
    | ELoadBox ptr -> iterAtomVars f ptr
    | EJsPropGetDyn(obj, key) ->
        iterAtomVars f obj
        iterAtomVars f key
    | EFuncAddr _
    | EEnvGet _ -> ()

let private iterStmtUseVars f = function
    | SLet(_, expr) -> iterExprVars f expr
    | SSet(_, atom) -> iterAtomVars f atom
    | SStore(_, ptr, value)
    | SStoreBox(ptr, value) ->
        iterAtomVars f ptr
        iterAtomVars f value
    | SJsPropSet(obj, _, value) ->
        iterAtomVars f obj
        iterAtomVars f value
    | SJsPropSetDyn(obj, key, value) ->
        iterAtomVars f obj
        iterAtomVars f key
        iterAtomVars f value
    | SCall(_, _, args)
    | SJsCall(_, _, args)
    | SSemanticBuiltin(_, _, args)
    | SIntrinsic(_, _, args) -> iterAtomsVars f args
    | SBuiltin(_, name, _) ->
        legacyBuiltinError "SSA.iterStmtUseVars" name
    | SCallIndirect(_, addr, args)
    | SJsCallIndirect(_, addr, args)
    | SJsClosureCall(_, addr, args)
    | SInternalClosureCall(_, addr, args) ->
        iterAtomVars f addr
        iterAtomsVars f args
    | SPushCatch _
    | SPopCatch -> ()

let private iterTermVars f = function
    | TGoto _ -> ()
    | TIfTaggedBool(cond, _, _)
    | TIfRawBool(cond, _, _) -> iterAtomVars f cond
    | TReturn atom
    | THalt atom -> iterAtomVars f atom
    | TThrow(_, payload) -> iterAtomsVars f payload

let private iterStmtDefVars f = function
    | SLet(vars, _) -> for v in vars do f v
    | SSet(v, _) -> f v
    | SCall(r, _, _)
    | SCallIndirect(r, _, _)
    | SJsCall(r, _, _)
    | SJsCallIndirect(r, _, _)
    | SJsClosureCall(r, _, _)
    | SInternalClosureCall(r, _, _)
    | SSemanticBuiltin(r, _, _)
    | SIntrinsic(r, _, _) -> f r
    | SBuiltin(_, name, _) ->
        legacyBuiltinError "SSA.iterStmtDefVars" name
    | SStore _
    | SStoreBox _
    | SJsPropSet _
    | SJsPropSetDyn _
    | SPushCatch _
    | SPopCatch -> ()

// Index definitions and upward-exposed uses in the same pass. For each
// variable with a frontier, walk backwards until a definition kills its
// incoming value. Keep only the current variable's live blocks.
let private indexVariables (cfg: FunCFG) =
    let uses = System.Collections.Generic.Dictionary<Var, ResizeArray<BlockId>>()
    let allDefs = System.Collections.Generic.Dictionary<Var, ResizeArray<BlockId>>()
    let addDef bid v =
        match allDefs.TryGetValue v with
        | true, blocks when blocks.[0] <> bid && blocks.[blocks.Count - 1] <> bid ->
            blocks.Add bid
        | true, _ -> ()
        | false, _ ->
            let blocks = ResizeArray<BlockId>()
            blocks.Add bid
            allDefs.Add(v, blocks)
    for p in cfg.Params do addDef cfg.Entry p

    let defined = System.Collections.Generic.HashSet<Var>()
    let seen = System.Collections.Generic.HashSet<Var>()
    for KeyValue(bid, block) in cfg.Blocks do
        defined.Clear()
        seen.Clear()
        let note var =
            if not (defined.Contains var) && seen.Add var then
                match uses.TryGetValue var with
                | true, blocks -> blocks.Add bid
                | _ ->
                    let blocks = ResizeArray<BlockId>()
                    blocks.Add bid
                    uses.Add(var, blocks)
        for stmt in block.Stmts do
            iterStmtUseVars note stmt
            iterStmtDefVars (fun v ->
                defined.Add v |> ignore
                addDef bid v) stmt
        iterTermVars note block.Term

    let live = System.Collections.Generic.HashSet<BlockId>()
    let kills = System.Collections.Generic.HashSet<BlockId>()
    let pending = System.Collections.Generic.Stack<BlockId>()
    allDefs,
    uses,
    (fun v definitions ->
        live.Clear()
        match uses.TryGetValue v with
        | false, _ -> ()
        | true, seeds ->
            kills.Clear()
            for b in definitions do kills.Add b |> ignore
            for b in seeds do
                live.Add b |> ignore
                pending.Push b
            while pending.Count > 0 do
                for p in cfg.Blocks.[pending.Pop()].Preds do
                    if not (kills.Contains p) && live.Add p then pending.Push p
        live)

// ============================================================================
// Phi placement (Cytron et al.)
// ============================================================================

/// Place phi functions using dominance frontiers.
/// For each variable v, collect blocks where v is defined (including SSet),
/// then for each def block B, for each D in B's dominance frontier,
/// insert phi for v at D if not already there, add D to worklist.
let placePhis (cfg: FunCFG) (dom: DomInfo) : Map<BlockId, Phi list> =
    let mutable phis: Map<BlockId, Map<Var, Phi>> =
        cfg.Blocks |> Map.map (fun _ _ -> Map.empty)
    let allDefs, uses, liveIn = indexVariables cfg

    let mutable counter = 0
    let freshSSA (v: Var) =
        counter <- counter + 1
        Ident.renamed v (Ident.name v + "_phi" + string counter) Ident.Gen

    let lowerBound (times: int array) point =
        let i = System.Array.BinarySearch(times, point)
        if i < 0 then ~~~i else i

    // Single-def variables can need loop-header phis. Preserve the parameter-
    // first, block-order definition worklist while sorting variable keys for
    // deterministic generated names.
    for v in allDefs.Keys |> Seq.sort do
        if uses.ContainsKey v then
            let defBlocks = allDefs.[v] |> Seq.toList
            let mutable worklist = defBlocks
            let processed = System.Collections.Generic.HashSet<BlockId>(defBlocks)
            let hasPhiAt = System.Collections.Generic.HashSet<BlockId>()
            // A variable with no frontier needs no liveness walk. Dominance
            // intervals prove two common cases without walking a shared tail:
            // a read reachable without any downstream definition (live), or
            // every read strictly dominated by a downstream definition (dead).
            // Otherwise retain the exact predecessor walk below.
            let mutable intervals: (int array * int array) option = None
            let getIntervals () =
                match intervals with
                | Some cached -> cached
                | None ->
                    let times bids =
                        let result =
                            bids |> Seq.choose (fun b -> Map.tryFind b dom.DomIn) |> Seq.toArray
                        Array.sortInPlace result
                        result
                    let result = times defBlocks, times uses.[v]
                    intervals <- Some result
                    result
            let definitelyLive d =
                match Map.tryFind d dom.DomIn, Map.tryFind d dom.DomOut with
                | Some first, Some last ->
                    let defTimes, useTimes = getIntervals ()
                    let useIndex = lowerBound useTimes first
                    if defTimes.Length <> defBlocks.Length || useTimes.Length <> uses.[v].Count
                       || useIndex >= useTimes.Length || useTimes.[useIndex] >= last then false
                    elif useTimes.[useIndex] = first then true // read before a local definition
                    else
                        let defIndex = lowerBound defTimes first
                        defIndex >= defTimes.Length || defTimes.[defIndex] >= last
                | _ -> false
            let mutable nearestStrictKill: int option = None
            let definitelyDead d =
                match Map.tryFind d dom.DomIn, Map.tryFind d dom.DomOut with
                | Some first, Some last ->
                    let _, useTimes = getIntervals ()
                    if useTimes.Length <> uses.[v].Count || useTimes.Length = 0
                       || useTimes.[0] < first || useTimes.[useTimes.Length - 1] >= last then false
                    else
                        let nearest =
                            match nearestStrictKill with
                            | Some cached -> cached
                            | None ->
                                let defs =
                                    defBlocks
                                    |> List.choose (fun b ->
                                        match Map.tryFind b dom.DomIn, Map.tryFind b dom.DomOut with
                                        | Some start, Some finish -> Some(start, finish)
                                        | _ -> None)
                                    |> List.toArray
                                Array.sortInPlaceBy fst defs
                                let mutable minimum = System.Int32.MaxValue
                                if defs.Length <> defBlocks.Length then minimum <- -1
                                else
                                    let active = System.Collections.Generic.Stack<int * int>()
                                    let mutable next = 0
                                    for seed in useTimes do
                                        while next < defs.Length && fst defs.[next] < seed do
                                            let start, finish = defs.[next]
                                            while active.Count > 0 && snd (active.Peek()) <= start do
                                                active.Pop() |> ignore
                                            active.Push((start, finish))
                                            next <- next + 1
                                        while active.Count > 0 && snd (active.Peek()) <= seed do
                                            active.Pop() |> ignore
                                        if active.Count = 0 then minimum <- -1
                                        else minimum <- min minimum (fst (active.Peek()))
                                nearestStrictKill <- Some minimum
                                minimum
                        nearest >= first
                | _ -> false
            let mutable live: System.Collections.Generic.HashSet<BlockId> = null

            while not worklist.IsEmpty do
                let b = List.head worklist
                worklist <- List.tail worklist

                let df = Map.tryFind b dom.DomFrontier |> Option.defaultValue Set.empty
                for d in df do
                    let needed =
                        if definitelyLive d then true
                        elif definitelyDead d then false
                        else
                            if isNull live then live <- liveIn v defBlocks
                            live.Contains d
                    if needed && hasPhiAt.Add d then
                        let phiName = freshSSA v
                        let phi = { Var = v; Result = phiName; Args = Map.empty }
                        let blockPhis = Map.find d phis
                        phis <- Map.add d (Map.add v phi blockPhis) phis

                        if processed.Add d then
                            worklist <- d :: worklist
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
        Ident.renamed v (Ident.name v + "_" + string counter) Ident.Gen

    // Per-variable stack of current SSA name
    let stacks = System.Collections.Generic.Dictionary<Ident, Ident list>()
    let pushVar (v: Ident) (ssaName: Ident) =
        match stacks.TryGetValue v with
        | true, names -> stacks.[v] <- ssaName :: names
        | false, _ -> stacks.[v] <- [ssaName]
    let popVar (v: Ident) =
        match stacks.TryGetValue v with
        | true, _ :: tail when tail.IsEmpty -> stacks.Remove v |> ignore
        | true, _ :: tail -> stacks.[v] <- tail
        | _ -> ()
    let currentName (v: Ident) : Ident =
        match stacks.TryGetValue v with
        | true, name :: _ -> name
        | _ -> v  // If not renamed, use original (may be external/parameter)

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
        | ELoad(w, k, a) -> ELoad(w, k, renameAtom a)
        | EJsPropGet(a, p) -> EJsPropGet(renameAtom a, p)
        | EJsPropGetDyn(a, b) -> EJsPropGetDyn(renameAtom a, renameAtom b)
        | EJsNewArray args -> EJsNewArray(args |> List.map renameAtom)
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
            SLet(ssaNames, expr'), vars
        | SSet(v, a) ->
            let a' = renameAtom a
            let n = freshSSA v
            pushVar v n
            // SSA: SSet becomes SLet (single assignment)
            SLet([n], EAtom a'), [v]
        | SStore(w, p, v) -> SStore(w, renameAtom p, renameAtom v), []
        | SJsPropSet(o, p, v) -> SJsPropSet(renameAtom o, p, renameAtom v), []
        | SJsPropSetDyn(o, k, v) -> SJsPropSetDyn(renameAtom o, renameAtom k, renameAtom v), []
        | SStoreBox(b, v) -> SStoreBox(renameAtom b, renameAtom v), []
        | SCall(r, f, args) ->
            let args' = args |> List.map renameAtom
            let n = freshSSA r
            pushVar r n
            SCall(n, f, args'), [r]
        | SCallIndirect(r, addr, args) ->
            let addr' = renameAtom addr
            let args' = args |> List.map renameAtom
            let n = freshSSA r
            pushVar r n
            SCallIndirect(n, addr', args'), [r]
        | SJsCall(r, f, args) ->
            let args' = args |> List.map renameAtom
            let n = freshSSA r
            pushVar r n
            SJsCall(n, f, args'), [r]
        | SJsCallIndirect(r, addr, args) ->
            let addr' = renameAtom addr
            let args' = args |> List.map renameAtom
            let n = freshSSA r
            pushVar r n
            SJsCallIndirect(n, addr', args'), [r]
        | SJsClosureCall(r, clo, args) ->
            let clo' = renameAtom clo
            let args' = args |> List.map renameAtom
            let n = freshSSA r
            pushVar r n
            SJsClosureCall(n, clo', args'), [r]
        | SInternalClosureCall(r, clo, args) ->
            let clo' = renameAtom clo
            let args' = args |> List.map renameAtom
            let n = freshSSA r
            pushVar r n
            SInternalClosureCall(n, clo', args'), [r]
        | SBuiltin(_, name, _) ->
            legacyBuiltinError "SSA" name
        | SSemanticBuiltin(r, builtin, args) ->
            let args' = args |> List.map renameAtom
            let n = freshSSA r
            pushVar r n
            SSemanticBuiltin(n, builtin, args'), [r]
        | SIntrinsic(r, intr, args) ->
            let args' = args |> List.map renameAtom
            let n = freshSSA r
            pushVar r n
            SIntrinsic(n, intr, args'), [r]
        | SPushCatch(hb) -> SPushCatch(hb), []
        | SPopCatch -> SPopCatch, []

    // Rename terminator
    let renameTerm (t: Term) : Term =
        match t with
        | TGoto bid -> TGoto bid
        | TIfTaggedBool(c, tb, eb) -> TIfTaggedBool(renameAtom c, tb, eb)
        | TIfRawBool(c, tb, eb) -> TIfRawBool(renameAtom c, tb, eb)
        | TReturn a -> TReturn(renameAtom a)
        | TThrow(tag, payload) -> TThrow(tag, payload |> List.map renameAtom)
        | THalt a -> THalt(renameAtom a)

    // Enter/exit events avoid consuming the managed stack for deep dominator
    // trees. The exit event restores precisely the definitions made here.
    let pending = System.Collections.Generic.Stack<BlockId * ResizeArray<Var> option>()
    pending.Push((cfg.Entry, None))
    while pending.Count > 0 do
        let bid, cleanup = pending.Pop()
        match cleanup with
        | Some pushed ->
            for i = pushed.Count - 1 downto 0 do popVar pushed.[i]
        | None ->
            let block = Map.find bid cfg.Blocks
            let blockPhis = Map.tryFind bid phiMap |> Option.defaultValue []
            let pushed = ResizeArray<Var>()

            for phi in blockPhis do
                pushVar phi.Var phi.Result
                pushed.Add phi.Var

            let stmts' = block.Stmts |> List.map (fun s ->
                let s', defs = renameStmt s
                for v in defs do pushed.Add v
                s')

            let term' = renameTerm block.Term

            let fillArgs succ =
                let succPhis = Map.tryFind succ phiMap |> Option.defaultValue []
                for phi in succPhis do
                    let value =
                        match stacks.TryGetValue phi.Var with
                        | true, name :: _ -> AVar name
                        | _ -> AUndefined
                    phi.Args <- Map.add bid value phi.Args
            for succ in block.Succs do fillArgs succ
            match block.ExnSucc with
            | Some handler -> fillArgs handler
            | None -> ()

            resultBlocks.[bid] <- {
                Id = bid
                Phis = blockPhis
                Stmts = stmts'
                Term = term'
                Succs = block.Succs
                ExnSucc = block.ExnSucc
                Preds = block.Preds
            }

            pending.Push((bid, Some pushed))
            let children = Map.tryFind bid dom.DomChildren |> Option.defaultValue []
            for child in List.rev children do pending.Push((child, None))


    { Name = cfg.Name
      Params = cfg.Params
      Conv = cfg.Conv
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
        let live = System.Collections.Generic.HashSet<Ident>()

        let addLive v =
            if phiByResult.ContainsKey v && live.Add v then work.Push v

        for KeyValue(_, block) in ssa.Blocks do
            for stmt in block.Stmts do iterStmtUseVars addLive stmt
            iterTermVars addLive block.Term

        while work.Count > 0 do
            let phi = phiByResult.[work.Pop()]
            for KeyValue(_, arg) in phi.Args do iterAtomVars addLive arg

        let blocks' =
            ssa.Blocks
            |> Map.map (fun _ block ->
                { block with Phis = block.Phis |> List.filter (fun phi -> live.Contains phi.Result) })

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
