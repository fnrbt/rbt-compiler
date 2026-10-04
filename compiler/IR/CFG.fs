/// Control Flow Graph construction from Core IR
/// Builds CFG with exception edges, predecessor computation, and unreachable pruning
module Js.IR.CFG

open Js.IR.Types
open Js.IR.Ident
open Js.IR.CfgIR

let private legacyBuiltinError pass name =
    failwithf "%s requires explicit SSemanticBuiltin nodes; found legacy builtin '%s'" pass name

// ============================================================================
// CFG Block — extends Core.Block with graph edges
// ============================================================================

type Block = {
    Id: BlockId
    Stmts: Stmt list
    Term: Term
    Succs: BlockId list           // successor blocks (from terminator)
    ExnSucc: BlockId option       // exception edge to handler block
    mutable Preds: BlockId list   // predecessor blocks (computed)
}

// ============================================================================
// Per-function CFG
// ============================================================================

type FunCFG = {
    Name: Ident
    Params: Var list
    /// Which leading parameters are the receiver / the closure environment.
    Conv: FunConv
    Entry: BlockId
    Blocks: Map<BlockId, Block>
    /// Where each variable is defined (block IDs)
    Defs: Map<Var, BlockId list>
}

// ============================================================================
// May-throw classification for exception edges
// ============================================================================

/// Does an expression potentially throw?
let exprMayThrow (e: Expr) : bool =
    match e with
    | EAtom _ | EOp _ | EFuncAddr _ | EEnvGet _ -> false
    | EJsOp _ -> true  // type coercion may throw
    | ELoad _ -> false
    | EJsPropGet _ | EJsPropGetDyn _ -> true  // getters may throw
    | EJsArrayGet _ -> true
    | EJsNewArray _ | EJsNewObject _ -> true  // allocation may OOM
    | EICGet _ -> true
    | EAllocBox _ -> false
    | ELoadBox _ -> false
    | EMakeClosure _ -> false

// ============================================================================
// Compute successors from terminator
// ============================================================================

let termSuccs (t: Term) : BlockId list =
    match t with
    | TGoto bid -> [bid]
    | TIfJsBool(_, t, e)
    | TIfRawBool(_, t, e) -> [t; e]
    | TReturn _ | THalt _ | TThrow _ -> []

// ============================================================================
// Collect variable definitions from a block
// ============================================================================

let blockDefs (b: CoreBlock) : Var list =
    b.Stmts |> List.collect (fun s ->
        match s with
        | SLet(vars, _) -> vars
        | SSet(v, _) -> [v]
        | SCall(r, _, _) | SCallIndirect(r, _, _)
        | SJsCall(r, _, _) | SJsCallIndirect(r, _, _)
        | SJsClosureCall(r, _, _)
        | SInternalClosureCall(r, _, _) | SFSharpClosureCall(r, _, _) | SSemanticBuiltin(r, _, _)
        | SIntrinsic(r, _, _) -> [r]
        | SBuiltin(_, name, _) ->
            legacyBuiltinError "CFG.blockDefs" name
        | SStore _ | SJsPropSet _ | SJsPropSetDyn _
        | SJsArraySet _ | SStoreBox _
        | SPushCatch _ | SPopCatch -> [])

// ============================================================================
// Build CFG from Core blocks
// ============================================================================

/// Build a FunCFG from a list of CoreBlocks.
/// handlerStack: maps block IDs to their active exception handler (if inside a try).
/// For now, exception edges are set to None (populated by addExnEdges).
let buildCFG (name: Ident) (params: Var list) (conv: FunConv) (entry: BlockId)
             (coreBlocks: CoreBlock list) : FunCFG =
    let blocks =
        coreBlocks |> List.map (fun cb ->
            let succs = termSuccs cb.Term
            cb.Id, {
                Id = cb.Id
                Stmts = cb.Stmts
                Term = cb.Term
                Succs = succs
                ExnSucc = None
                Preds = []
            })
        |> Map.ofList

    // Compute variable definitions
    let defs =
        coreBlocks |> List.collect (fun cb ->
            let vars = blockDefs cb
            vars |> List.map (fun v -> (v, cb.Id)))
        |> List.groupBy fst
        |> List.map (fun (v, pairs) -> (v, pairs |> List.map snd))
        |> Map.ofList

    { Name = name; Params = params; Conv = conv; Entry = entry; Blocks = blocks; Defs = defs }

// ============================================================================
// Predecessor computation
// ============================================================================

/// Compute predecessor lists from successor edges
let computePreds (cfg: FunCFG) : FunCFG =
    let preds = System.Collections.Generic.Dictionary<BlockId, BlockId list>()
    for KeyValue(id, _) in cfg.Blocks do
        preds.[id] <- []

    // Add predecessor for each successor edge
    for KeyValue(id, block) in cfg.Blocks do
        for succ in block.Succs do
            match preds.TryGetValue(succ) with
            | true, ps -> preds.[succ] <- id :: ps
            | false, _ -> preds.[succ] <- [id]
        match block.ExnSucc with
        | Some handler ->
            match preds.TryGetValue(handler) with
            | true, ps -> preds.[handler] <- id :: ps
            | false, _ -> preds.[handler] <- [id]
        | None -> ()

    // Update blocks
    let blocks' =
        cfg.Blocks |> Map.map (fun id block ->
            match preds.TryGetValue(id) with
            | true, ps -> block.Preds <- ps
            | false, _ -> block.Preds <- []
            block)
    { cfg with Blocks = blocks' }

// ============================================================================
// Unreachable block pruning
// ============================================================================

/// Remove blocks not reachable from entry via DFS
let pruneUnreachable (cfg: FunCFG) : FunCFG =
    let visited = System.Collections.Generic.HashSet<BlockId>()
    let rec dfs bid =
        if visited.Add(bid) then
            match Map.tryFind bid cfg.Blocks with
            | Some block ->
                for succ in block.Succs do dfs succ
                match block.ExnSucc with
                | Some h -> dfs h
                | None -> ()
            | None -> ()
    dfs cfg.Entry
    let blocks' = cfg.Blocks |> Map.filter (fun id _ -> visited.Contains(id))
    // Rebuild defs with only reachable blocks
    let defs' =
        cfg.Defs |> Map.map (fun _ blockIds ->
            blockIds |> List.filter (fun bid -> visited.Contains(bid)))
        |> Map.filter (fun _ blockIds -> not blockIds.IsEmpty)
    { cfg with Blocks = blocks'; Defs = defs' }

// ============================================================================
// Exception edge insertion
// ============================================================================

// ============================================================================
// Block splitting for precise exception edges
// ============================================================================

// ============================================================================
// Pretty printing
// ============================================================================

let prettyBlock (b: Block) : string =
    let stmts = b.Stmts |> List.map (fun s -> "    " + CfgIR.prettyStmt s) |> String.concat "\n"
    let term = "    " + CfgIR.prettyTerm b.Term
    let preds = sprintf "    ; preds: %s" (b.Preds |> List.map (sprintf "B%d") |> String.concat ", ")
    let succs = sprintf "    ; succs: %s" (b.Succs |> List.map (sprintf "B%d") |> String.concat ", ")
    let exn = match b.ExnSucc with Some h -> sprintf "    ; exn -> B%d" h | None -> ""
    let header = sprintf "  B%d:" b.Id
    let parts = [header; preds; succs] @ (if exn <> "" then [exn] else [])
                @ (if stmts <> "" then [stmts] else []) @ [term]
    String.concat "\n" parts
