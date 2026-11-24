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
}

// ============================================================================
// May-throw classification for exception edges
// ============================================================================

// ============================================================================
// Compute successors from terminator
// ============================================================================

let termSuccs (t: Term) : BlockId list =
    match t with
    | TGoto bid -> [bid]
    | TIfTaggedBool(_, t, e)
    | TIfRawBool(_, t, e) -> [t; e]
    | TReturn _ | THalt _ | TThrow _ -> []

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
            for stmt in cb.Stmts do
                match stmt with
                | SBuiltin(_, name, _) -> legacyBuiltinError "CFG.blockDefs" name
                | _ -> ()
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


    { Name = name; Params = params; Conv = conv; Entry = entry; Blocks = blocks }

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

    // Update blocks in place (Preds is mutable): the map keeps the same blocks,
    // so it is not rebuilt.
    for KeyValue(id, block) in cfg.Blocks do
        match preds.TryGetValue(id) with
        | true, ps -> block.Preds <- ps
        | false, _ -> block.Preds <- []
    cfg

// ============================================================================
// Unreachable block pruning
// ============================================================================

/// Remove blocks not reachable from entry via DFS
let pruneUnreachable (cfg: FunCFG) : FunCFG =
    let visited = System.Collections.Generic.HashSet<BlockId>()
    let pending = System.Collections.Generic.Stack<BlockId>()
    let mutable reachedBlocks = 0
    pending.Push(cfg.Entry)
    while pending.Count > 0 do
        let bid = pending.Pop()
        if visited.Add(bid) then
            match Map.tryFind bid cfg.Blocks with
            | Some block ->
                reachedBlocks <- reachedBlocks + 1
                for succ in block.Succs do pending.Push(succ)
                match block.ExnSucc with
                | Some h -> pending.Push(h)
                | None -> ()
            | None -> ()
    // Every block reachable (the usual case): the filtered map would equal this one.
    if reachedBlocks = cfg.Blocks.Count then cfg
    else
        let blocks' = cfg.Blocks |> Map.filter (fun id _ -> visited.Contains(id))
        { cfg with Blocks = blocks' }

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
