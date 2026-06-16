/// Boxing decision: determine which variables need heap boxing for exception safety.
/// A variable needs boxing if it is assigned (SSet) in a block with an exception edge
/// AND is read in the handler or blocks reachable from it.
/// After deciding, rewrite the CFG: initial def → AllocBox, reads → LoadBox, writes → StoreBox.
module Js.IR.BoxingDecision

open Js.IR.CfgIR
open Js.IR.CFG
open Js.IR.Ident

// ============================================================================
// Analysis: collect reads and writes
// ============================================================================

/// Variables read in an atom
let atomReads (a: Atom) : Set<Var> =
    match a with
    | AVar v -> Set.singleton v
    | _ -> Set.empty

/// Variables read in an expression
let exprReads (e: Expr) : Set<Var> =
    match e with
    | EAtom a -> atomReads a
    | EOp(_, args) | EJsOp(_, args) | EJsNewArray args -> args |> List.map atomReads |> Set.unionMany
    | ELoad(_, a) | EAllocBox a | ELoadBox a -> atomReads a
    | EJsPropGet(a, _) -> atomReads a
    | EJsPropGetDyn(a, b) | EJsArrayGet(a, b) -> Set.union (atomReads a) (atomReads b)
    | EJsNewObject props -> props |> List.map (snd >> atomReads) |> Set.unionMany
    | EFuncAddr _ | EEnvGet _ -> Set.empty
    | EICGet(a, _, _) -> atomReads a
    | EMakeClosure(_, caps) -> caps |> List.map atomReads |> Set.unionMany

/// Variables read in a statement (excluding the variable it defines)
let stmtReads (s: Stmt) : Set<Var> =
    match s with
    | SLet(_, e) -> exprReads e
    | SSet(_, a) -> atomReads a
    | SStore(_, p, v) -> Set.union (atomReads p) (atomReads v)
    | SJsPropSet(o, _, v) -> Set.union (atomReads o) (atomReads v)
    | SJsPropSetDyn(o, k, v) -> Set.unionMany [atomReads o; atomReads k; atomReads v]
    | SJsArraySet(a, i, v) -> Set.unionMany [atomReads a; atomReads i; atomReads v]
    | SStoreBox(b, v) -> Set.union (atomReads b) (atomReads v)
    | SCall(_, _, args) -> args |> List.map atomReads |> Set.unionMany
    | SCallIndirect(_, addr, args) -> Set.union (atomReads addr) (args |> List.map atomReads |> Set.unionMany)
    | SClosureCall(_, clo, args) -> Set.union (atomReads clo) (args |> List.map atomReads |> Set.unionMany)
    | SBuiltin(_, _, args) -> args |> List.map atomReads |> Set.unionMany
    | SIntrinsic(_, _, args) -> args |> List.map atomReads |> Set.unionMany
    | SAwait(_, p, _, _) -> atomReads p
    | SYield(_, v, _) -> atomReads v
    | SPushCatch _ | SPopCatch -> Set.empty

/// Variables written (defined via SSet) in a block
let blockSets (block: Block) : Set<Var> =
    block.Stmts |> List.choose (fun s ->
        match s with
        | SSet(v, _) -> Some v
        | _ -> None)
    |> Set.ofList

/// Variables read in a block (all statements + terminator)
let blockReads (block: Block) : Set<Var> =
    let stmtR = block.Stmts |> List.map stmtReads |> Set.unionMany
    let termR =
        match block.Term with
        | TGoto _ -> Set.empty
        | TIfJsBool(c, _, _)
        | TIfRawBool(c, _, _) -> atomReads c
        | TReturn a | THalt a -> atomReads a
        | TThrow(_, payload) -> payload |> List.map atomReads |> Set.unionMany
    Set.union stmtR termR

// ============================================================================
// Reachability from handlers
// ============================================================================

/// Compute the set of variables read in any block reachable from a handler block
let reachableReads (cfg: FunCFG) (handlerId: BlockId) : Set<Var> =
    let visited = System.Collections.Generic.HashSet<BlockId>()
    let mutable reads = Set.empty
    let rec dfs bid =
        if visited.Add(bid) then
            match Map.tryFind bid cfg.Blocks with
            | Some block ->
                reads <- Set.union reads (blockReads block)
                for succ in block.Succs do dfs succ
                match block.ExnSucc with
                | Some h -> dfs h
                | None -> ()
            | None -> ()
    dfs handlerId
    reads

// ============================================================================
// Boxing decision
// ============================================================================

/// Decide which variables need to be boxed.
/// BoxSet = { v | exists block B where v has SSet AND B.ExnSucc = Some H
///              AND v is read in H or blocks reachable from H }
let decideBoxing (cfg: FunCFG) : Set<Var> =
    // Collect all (handler -> reachable reads) pairs
    let handlerReads = System.Collections.Generic.Dictionary<BlockId, Set<Var>>()
    let getHandlerReads hid =
        if not (handlerReads.ContainsKey(hid)) then
            handlerReads.[hid] <- reachableReads cfg hid
        handlerReads.[hid]

    let mutable boxSet = Set.empty

    for KeyValue(_, block) in cfg.Blocks do
        match block.ExnSucc with
        | Some handler ->
            let setsInBlock = blockSets block
            if not (Set.isEmpty setsInBlock) then
                let reads = getHandlerReads handler
                let overlap = Set.intersect setsInBlock reads
                boxSet <- Set.union boxSet overlap
        | None -> ()

    boxSet

// ============================================================================
// Rewrite CFG to use boxing
// ============================================================================

/// Rewrite atom: if it reads a boxed var, load from box
let rewriteAtom (boxed: Set<Var>) (v: Var) (a: Atom) (acc: Stmt list) : Atom * Stmt list =
    match a with
    | AVar x when Set.contains x boxed ->
        let tmp = Ident.gen (Ident.name x + "_unbox")
        let boxVar = Ident.gen (Ident.name x + "_box")
        (AVar tmp, SLet([tmp], ELoadBox(AVar boxVar)) :: acc)
    | _ -> (a, acc)

/// Rewrite the CFG: for each boxed variable:
/// - At initial definition: SLet([v_box], EAllocBox(initial))
/// - At read: SLet([v_tmp], ELoadBox(v_box))
/// - At SSet: SStoreBox(v_box, new_value)
let rewrite (cfg: FunCFG) (boxed: Set<Var>) : FunCFG =
    if Set.isEmpty boxed then cfg
    else
        let rewriteStmt (s: Stmt) : Stmt list =
            match s with
            | SSet(v, a) when Set.contains v boxed ->
                // Mutation → store into box
                let boxVar = Ident.gen (Ident.name v + "_box")
                [SStoreBox(AVar boxVar, a)]
            | SLet([v], expr) when Set.contains v boxed ->
                // Initial definition → allocate box
                // First emit the original let to get the value, then box it
                let initVar = Ident.gen (Ident.name v + "_init")
                let boxVar = Ident.gen (Ident.name v + "_box")
                [SLet([initVar], expr)
                 SLet([boxVar], EAllocBox(AVar initVar))]
            | _ -> [s]

        let blocks' =
            cfg.Blocks |> Map.map (fun _ block ->
                let stmts' = block.Stmts |> List.collect rewriteStmt
                { block with Stmts = stmts' })

        { cfg with Blocks = blocks' }

/// Run boxing analysis and rewrite in one step
let analyzeAndRewrite (cfg: FunCFG) : FunCFG =
    // TODO: re-enable after boxed-read/write rewrite is made sound for SSet-only defs.
    // Current rewrite can introduce unbound *_box vars for variables first defined via SSet.
    cfg
