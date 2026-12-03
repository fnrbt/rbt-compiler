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

// Index upward-exposed uses first. A variable used only after its definition
// in the same block can never need a phi: do not index or sort its definitions.
// A block with both a use and a definition is a use seed only when the use
// precedes the definition; its own definition still kills paths from below.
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

    // Per block: the variables it defined so far and those it already noted.
    // Emptied by removing what the last block added: Clear costs the largest
    // capacity a set ever had, once per block, quadratic on large functions.
    let defined = System.Collections.Generic.HashSet<Var>()
    let seen = System.Collections.Generic.HashSet<Var>()
    let definedList = ResizeArray<Var>()
    let seenList = ResizeArray<Var>()
    for KeyValue(bid, block) in cfg.Blocks do
        for v in definedList do defined.Remove v |> ignore
        for v in seenList do seen.Remove v |> ignore
        definedList.Clear()
        seenList.Clear()
        let note var =
            if not (defined.Contains var) && seen.Add var then
                seenList.Add var
                match uses.TryGetValue var with
                | true, blocks -> blocks.Add bid
                | _ ->
                    let blocks = ResizeArray<BlockId>()
                    blocks.Add bid
                    uses.Add(var, blocks)
        for stmt in block.Stmts do
            iterStmtUseVars note stmt
            iterStmtDefVars (fun v -> if defined.Add v then definedList.Add v) stmt
        iterTermVars note block.Term
    let noteDef bid v = if uses.ContainsKey v then addDef bid v
    for p in cfg.Params do noteDef cfg.Entry p
    for KeyValue(bid, block) in cfg.Blocks do
        let note = noteDef bid
        for stmt in block.Stmts do iterStmtDefVars note stmt

    allDefs, uses

// Contract maximal single-predecessor/single-successor paths. Their interior
// cannot branch, so a backwards liveness walk only needs to visit their
// endpoints and the (sparse, variable-specific) uses/definitions on the path.
type private LiveSegment = { Preds: BlockId list }

type private LiveGraph = {
    Segments: LiveSegment array
    Position: System.Collections.Generic.Dictionary<BlockId, struct (int * int)>
    FirstDef: int array
    DefEpoch: int array
    LiveEpoch: int array
    Pending: System.Collections.Generic.Stack<int>
    mutable Epoch: int
}

let private liveSegments (cfg: FunCFG) =
    let next = System.Collections.Generic.Dictionary<BlockId, BlockId>()
    for KeyValue(bid, block) in cfg.Blocks do
        match block.Succs, block.ExnSucc with
        | [succ], None
        | [], Some succ -> next.Add(bid, succ)
        | _ -> ()

    let starts = System.Collections.Generic.HashSet<BlockId>()
    for KeyValue(bid, block) in cfg.Blocks do
        let insidePath =
            if bid = cfg.Entry then false
            else
                match block.Preds with
                | [pred] ->
                    match next.TryGetValue pred with
                    | true, succ -> succ = bid
                    | _ -> false
                | _ -> false
        if not insidePath then starts.Add bid |> ignore

    let segments = ResizeArray<LiveSegment>()
    let position = System.Collections.Generic.Dictionary<BlockId, struct (int * int)>()
    let addSegment start =
        let id = segments.Count
        let mutable length = 0
        let mutable current = start
        let mutable following = true
        while following do
            position.Add(current, struct (id, length))
            length <- length + 1
            match next.TryGetValue current with
            | true, succ when not (starts.Contains succ) && not (position.ContainsKey succ) ->
                current <- succ
            | _ -> following <- false
        segments.Add { Preds = cfg.Blocks.[start].Preds }

    for KeyValue(bid, _) in cfg.Blocks do
        if starts.Contains bid && not (position.ContainsKey bid) then addSegment bid
    // A disconnected single-predecessor cycle has no natural start. Start
    // each remaining component arbitrarily and stop before revisiting it.
    for KeyValue(bid, _) in cfg.Blocks do
        if not (position.ContainsKey bid) then
            starts.Add bid |> ignore
            addSegment bid
    let count = segments.Count
    { Segments = segments.ToArray()
      Position = position
      FirstDef = Array.zeroCreate count
      DefEpoch = Array.zeroCreate count
      LiveEpoch = Array.zeroCreate count
      Pending = System.Collections.Generic.Stack<int>()
      Epoch = 0 }

// Only join blocks occur in dominance frontiers; each has >= 2 predecessors
// and therefore starts a segment. We need liveness at segment starts, not at
// every interior block. A local upward-exposed use at offset i makes the
// start live exactly when i <= the first definition offset (the use wins when
// both occur in one block). Liveness arriving from a successor reaches the
// segment start exactly when the segment has no definition at all.
//
// Proof: a corridor has one path from start to end, so a definition before
// the use kills it, and any definition kills an incoming live edge. Once its
// start is live, each predecessor segment receives a live edge at its end.
// The worklist computes the least fixed point even on cycles. Epoch-marked
// starts are expanded once, independent of the order of variable footprints.
// Per variable: O(D + U + S + E_S + Q), with D/U def/use occurrences,
// S/E_S reached compressed segments/edges, and Q frontier queries.
// Contraction scans the graph once, with one CFG map lookup per segment.
// A corridor's length is not multiplied by the number of variables.
let private sparseLiveIn (graph: LiveGraph) (definitions: BlockId list)
                         (seeds: ResizeArray<BlockId>) =
    if graph.Epoch = System.Int32.MaxValue then
        System.Array.Clear(graph.DefEpoch, 0, graph.DefEpoch.Length)
        System.Array.Clear(graph.LiveEpoch, 0, graph.LiveEpoch.Length)
        graph.Epoch <- 0
    graph.Epoch <- graph.Epoch + 1
    let epoch = graph.Epoch
    for bid in definitions do
        let struct (sid, offset) = graph.Position.[bid]
        if graph.DefEpoch.[sid] <> epoch then
            graph.DefEpoch.[sid] <- epoch
            graph.FirstDef.[sid] <- offset
        elif offset < graph.FirstDef.[sid] then
            graph.FirstDef.[sid] <- offset

    let activate sid =
        if graph.LiveEpoch.[sid] <> epoch then
            graph.LiveEpoch.[sid] <- epoch
            for pred in graph.Segments.[sid].Preds do
                let struct (predSegment, _) = graph.Position.[pred]
                graph.Pending.Push predSegment

    for bid in seeds do
        let struct (sid, offset) = graph.Position.[bid]
        if graph.DefEpoch.[sid] <> epoch || offset <= graph.FirstDef.[sid] then
            activate sid
    while graph.Pending.Count > 0 do
        let sid = graph.Pending.Pop()
        if graph.DefEpoch.[sid] <> epoch then activate sid
    epoch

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
    let allDefs, uses = indexVariables cfg
    let mutable compressed: LiveGraph option = None
    let getSegments () =
        match compressed with
        | Some cached -> cached
        | None ->
            let graph = liveSegments cfg
            compressed <- Some graph
            graph

    let mutable counter = 0
    let freshSSA (v: Var) =
        counter <- counter + 1
        Ident.renamed v (Ident.name v + "_phi" + string counter) Ident.Gen

    // Single-def variables can need loop-header phis. Preserve the parameter-
    // first, block-order definition worklist while sorting variable keys for
    // deterministic generated names.
    for v in allDefs.Keys |> Seq.sort do
        let defBlocks = allDefs.[v] |> Seq.toList
        let mutable worklist = defBlocks
        let processed = System.Collections.Generic.HashSet<BlockId>(defBlocks)
        let hasPhiAt = System.Collections.Generic.HashSet<BlockId>()
        let mutable live: (LiveGraph * int) option = None

        while not worklist.IsEmpty do
            let b = List.head worklist
            worklist <- List.tail worklist
            let df =
                match dom.DomFrontier.TryGetValue b with
                | true, frontier -> frontier
                | false, _ -> Set.empty
            for d in df do
                let graph, epoch =
                    match live with
                    | Some cached -> cached
                    | None ->
                        let graph = getSegments ()
                        let cached = graph, sparseLiveIn graph defBlocks uses.[v]
                        live <- Some cached
                        cached
                let struct (sid, _) = graph.Position.[d]
                if graph.LiveEpoch.[sid] = epoch && hasPhiAt.Add d then
                    let phi = { Var = v; Result = freshSSA v; Args = Map.empty }
                    let blockPhis = Map.find d phis
                    phis <- Map.add d (Map.add v phi blockPhis) phis
                    if processed.Add d then worklist <- d :: worklist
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

    // A copy must capture the version visible at the copy instruction, not
    // follow the source variable through a later write. Only names already
    // bound in this dominator scope are eligible: an unresolved/external name
    // must retain its explicit binding and its ordinary lookup behavior.
    let tryForwardCopy (target: Var) (source: Var) =
        match stacks.TryGetValue source with
        | true, canonical :: _ ->
            // A stated binder kind must not be lost by redirecting its uses
            // to an SSA name of another (or unstated) kind. An unstated binder
            // takes its source's kind, just as an ordinary CPS alias does.
            match Ident.kind target with
            | ValueSome kind when Ident.kind canonical <> ValueSome kind -> false
            | _ ->
                pushVar target canonical
                true
        | _ -> false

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

            // Forwarded copies capture the version visible here and need no
            // emitted binder, but must still be popped on dominator exit.
            let stmts' =
                [ for s in block.Stmts do
                    match s with
                    | SLet([v], EAtom(AVar source))
                    | SSet(v, AVar source) when tryForwardCopy v source ->
                        pushed.Add v
                    | _ ->
                        let s', defs = renameStmt s
                        for v in defs do pushed.Add v
                        yield s' ]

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
            let children =
                match dom.DomChildren.TryGetValue bid with
                | true, kids -> kids
                | false, _ -> []
            for child in List.rev children do pending.Push((child, None))


    { Name = cfg.Name
      Params = cfg.Params
      Conv = cfg.Conv
      Entry = cfg.Entry
      Blocks = resultBlocks |> Seq.map (fun kv -> (kv.Key, kv.Value)) |> Map.ofSeq }

// ============================================================================
// Dead phi and closure-slot load pruning
// ============================================================================

/// Remove SSA phis whose results are only used by other dead phis.
///
/// Cytron placement creates loop-header phis for variables defined in loop bodies,
/// even when those variables are block-local temporaries. CPS read-off turns every
/// block phi into a continuation parameter, so dead phi cycles become large
/// self-sustaining continuation argument lists unless they are removed here.
/// A closure-slot read is pure. After lambda lifting, even transitive sibling
/// captures appear as operands, so the same walk can discard unused reads.
let private pruneDeadBindings (ssa: SSACFG) : SSACFG =
    let phiByResult = System.Collections.Generic.Dictionary<Ident, Phi>()
    let unread = System.Collections.Generic.HashSet<Ident>()

    for KeyValue(_, block) in ssa.Blocks do
        for phi in block.Phis do
            phiByResult.[phi.Result] <- phi
        if ssa.Conv.HasEnv then
            for stmt in block.Stmts do
                match stmt with
                | SLet([v], EEnvGet _) -> unread.Add v |> ignore
                | _ -> ()

    if phiByResult.Count = 0 && unread.Count = 0 then
        ssa
    else
        let work = System.Collections.Generic.Stack<Ident>()
        let live = System.Collections.Generic.HashSet<Ident>()

        let addLive v =
            if unread.Count <> 0 then unread.Remove v |> ignore
            if phiByResult.ContainsKey v && live.Add v then work.Push v

        for KeyValue(_, block) in ssa.Blocks do
            for stmt in block.Stmts do iterStmtUseVars addLive stmt
            iterTermVars addLive block.Term

        while work.Count > 0 do
            let phi = phiByResult.[work.Pop()]
            for KeyValue(_, arg) in phi.Args do iterAtomVars addLive arg

        if live.Count = phiByResult.Count && unread.Count = 0 then
            ssa
        else
            let deadLoad = function
                | SLet([v], EEnvGet _) -> unread.Contains v
                | _ -> false
            let mutable blocks' = ssa.Blocks
            for KeyValue(bid, block) in ssa.Blocks do
                let phis =
                    if block.Phis |> List.exists (fun phi -> not (live.Contains phi.Result)) then
                        block.Phis |> List.filter (fun phi -> live.Contains phi.Result)
                    else block.Phis
                let stmts =
                    if unread.Count <> 0 && List.exists deadLoad block.Stmts then
                        block.Stmts |> List.filter (deadLoad >> not)
                    else block.Stmts
                if not (obj.ReferenceEquals(phis, block.Phis) && obj.ReferenceEquals(stmts, block.Stmts)) then
                    blocks' <- Map.add bid { block with Phis = phis; Stmts = stmts } blocks'
            { ssa with Blocks = blocks' }

// ============================================================================
// Combined: place phis + rename
// ============================================================================

/// Run full SSA construction: phi placement followed by rename
let constructSSA (cfg: FunCFG) (dom: DomInfo) : SSACFG =
    let phiMap = placePhis cfg dom
    rename cfg dom phiMap |> pruneDeadBindings

// ============================================================================
// Pretty printing
// ============================================================================
