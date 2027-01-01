/// Structured assembly - proper port of dinah-dart design
/// AST → CFG → Passes → Emit
/// Use for hand-written intrinsics/GC, not JIT code generation
module Js.Asm.StructuredAsm

open System.Collections.Generic
open Js.Asm.Machine
open Js.Asm.BackendInterface

// ============================================================================
// AST - High-level structured assembly
// ============================================================================

/// Assembly statement
type S =
    | Nil
    | Seq of S * S
    | Instr of byte[]
    /// JIT frame spill accesses, encoded only when emitted.
    | SpillLoad of Reg * int
    | SpillStore of int * Reg
    | Goto of string
    | Br of Cond * tLabel:string * fLabel:string
    /// PIC-safe indirect jump table: `indexReg` holds 0-based index (bounds-checked by caller),
    /// `tableReg` and `tmpReg` are distinct scratch registers, and `targets` are label names.
    | JumpTable of indexReg: Reg * tableReg: Reg * tmpReg: Reg * targets: string[]
    | Ret
    | LabelBlock of (string * S) list
    | CallSym of string
    | CallLabel of string  // Call internal function by label
    | CallLeaf of byte[]   // Shared, position-independent leaf body (without its ret)
    | CallAddr of int64    // Load the target into R0 and call through it
    | CallRelative of int64  // PC-relative external call; linker supplies a veneer if needed
    | MovAddrSlot of Reg * int64  // Fixed-size movabs slot, optionally rewritten to RIP-relative LEA
    | LeaLabel of Reg * string  // Load address of label into register (LEA with RIP-relative)
    | CallExternalSym of string
    | LeaExternalSym of Reg * string
    | MovSymAddr of Reg * string
    | SafepointMark of int

/// Encode the JIT's RBP-relative spill accesses at the point of emission.
let spillLoadBytes (dst: Reg) (offset: int) = Masm.load W64 false dst (Mem.at Reg.FP offset)

let spillStoreBytes (offset: int) (src: Reg) = Masm.store W64 (Mem.at Reg.FP offset) src

/// Helper: sequence statements, dropping Nil
let seqList (stmts: S list) : S =
    match stmts with
    | [] -> Nil
    | [s] -> s
    | _ ->
        List.foldBack (fun s rest ->
            match s, rest with
            | Nil, _ -> rest
            | _, Nil -> s
            | _ -> Seq(s, rest)) stmts Nil

// ============================================================================
// CFG IR - Control flow graph
// ============================================================================

type CInstr =
    | CRaw of byte[]
    | CCallSym of string
    | CCallLabel of int     // Call internal function by block index (resolved during lowering)
    | CCallAddr of int64
    | CCallRelative of int64
    | CMovAddrSlot of Reg * int64  // Fixed-size movabs slot, optionally rewritten to RIP-relative LEA
    | CLeaLabel of Reg * int  // LEA reg, [rip + block] (resolved during lowering)
    | CCallExternalSym of string
    | CLeaExternalSym of Reg * string
    | CMovSymAddr of Reg * string
    | CSafepointMark of int

type CTerm =
    | CJmp of int               // Jump to block index
    | CJcc of Cond * t:int * f:int  // Conditional: true block, false block
    /// PIC-safe inline int32 PC-relative jump table (0 .text relocs; works on x64/ARM64/PPC64/PPC32).
    | CJumpTable of indexReg: Reg * tableReg: Reg * tmpReg: Reg * targets: int[]
    | CRet

type CBlock = {
    Insns: ResizeArray<CInstr>
    mutable BlockRefs: int list // Reverse insertion order
    mutable Term: CTerm option
}

type CFunc = {
    Blocks: CBlock[]
    Entry: int
    LabelMap: IReadOnlyDictionary<string, int>  // Owned label name -> block index; read-only during emission
    PlacementRoots: Set<int>    // Additional blocks to force into placement
}

/// Combine adjacent raw encodings once a block has been generated. Calls and
/// address slots remain separate so their relocation and placement semantics
/// are unchanged. Compacting in place also releases excess list capacity.
let private copyByteSlice (src: byte[]) (srcOff: int) (dst: byte[]) (dstOff: int) (len: int) =
#if RBT
    for i = 0 to len - 1 do
        dst.[dstOff + i] <- src.[srcOff + i]
#else
    System.Array.Copy(src, srcOff, dst, dstOff, len)
#endif

let compactBlockInstructions (block: CBlock) =
    let insns = block.Insns
    let mutable i = 0
    let mutable written = 0
    while i < insns.Count do
        match insns.[i] with
        | CRaw first ->
            let start = i
            let mutable length = first.Length
            i <- i + 1
            let mutable scanning = true
            while scanning && i < insns.Count do
                match insns.[i] with
                | CRaw bytes ->
                    if length > System.Int32.MaxValue - bytes.Length then
                        failwith "Structured assembly code size overflow"
                    length <- length + bytes.Length
                    i <- i + 1
                | _ -> scanning <- false
            if i = start + 1 then
                insns.[written] <- insns.[start]
            else
                let bytes = Array.zeroCreate<byte> length
                let mutable pos = 0
                for j = start to i - 1 do
                    match insns.[j] with
                    | CRaw part ->
                        copyByteSlice part 0 bytes pos part.Length
                        pos <- pos + part.Length
                    | _ -> failwith "Invalid raw instruction run"
                insns.[written] <- CRaw bytes
        | instr ->
            insns.[written] <- instr
            i <- i + 1
        written <- written + 1
#if !RBT
    if written < insns.Count then
        insns.RemoveRange(written, insns.Count - written)
    insns.TrimExcess()
#else
    if written < insns.Count then
        let kept = Array.init written (fun k -> insns.[k])
        insns.Clear()
        for k = 0 to kept.Length - 1 do insns.Add(kept.[k])
#endif

/// Intern leaf bodies by identity within this compilation, not by a global
/// name or executable address. The call and its target move together even
/// when a snapshot's code segments are relocated independently.
type LeafBlocks() =
#if RBT
    let calls = ResizeArray<byte[] * CInstr>()

    member _.Call(blocks: ResizeArray<CBlock>, body: byte[]) =
        let mutable found = ValueNone
        let mutable i = 0
        while found.IsNone && i < calls.Count do
            let (k, c) = calls.[i]
            if obj.ReferenceEquals(k, body) then found <- ValueSome c
            i <- i + 1
        match found with
        | ValueSome call -> call
        | ValueNone ->
            let call = CCallLabel blocks.Count
            let insns = ResizeArray<CInstr>(1)
            insns.Add(CRaw body)
            blocks.Add({ Insns = insns; BlockRefs = []; Term = Some CRet })
            calls.Add(body, call)
            call
#else
    let calls = Dictionary<byte[], CInstr>(HashIdentity.Reference)

    member _.Call(blocks: ResizeArray<CBlock>, body: byte[]) =
        match calls.TryGetValue body with
        | true, call -> call
        | false, _ ->
            let call = CCallLabel blocks.Count
            let insns = ResizeArray<CInstr>(1)
            insns.Add(CRaw body)
            blocks.Add({ Insns = insns; BlockRefs = []; Term = Some CRet })
            calls.Add(body, call)
            call
#endif

// ============================================================================
// Lowering - AST → CFG
// ============================================================================

type private LowerCtx = {
    FuncName: string
    ModuleFuncs: Map<string, CFunc>  // Module-level functions for CallSym resolution
    Blocks: ResizeArray<CBlock>
    Leaves: LeafBlocks
#if RBT
    LabelScopes: ResizeArray<Dictionary<string, int>>
#else
    LabelScopes: Stack<Dictionary<string, int>>
#endif
    TopLevelLabels: Dictionary<string, int>  // Top-level labels for function calls
    PendingForwardJoinLabels: HashSet<string>
}

let private newBlock (ctx: LowerCtx) =
    let idx = ctx.Blocks.Count
    ctx.Blocks.Add({ Insns = ResizeArray(); BlockRefs = []; Term = None })
    idx

let private newDeadBlock (ctx: LowerCtx) = newBlock ctx

let private appendInstr (ctx: LowerCtx) (blockIdx: int) (instr: CInstr) =
    let block = ctx.Blocks.[blockIdx]
    if block.Term.IsSome then
        failwithf "Cannot emit after block terminated in %s" ctx.FuncName
    match instr with
    | CCallLabel target
    | CLeaLabel(_, target) ->
        block.BlockRefs <- target :: block.BlockRefs
    | _ -> ()
    block.Insns.Add(instr)

let private setTerm (ctx: LowerCtx) (blockIdx: int) (term: CTerm) =
    let block = ctx.Blocks.[blockIdx]
    if block.Term.IsSome then
        failwithf "Block already terminated in %s" ctx.FuncName
    block.Term <- Some term

let private resolveLabel (ctx: LowerCtx) (name: string) : int =
    // Walk scope stack from innermost to outermost, take first (innermost) match
    let mutable result = None
#if RBT
    let mutable si = ctx.LabelScopes.Count - 1
    while result.IsNone && si >= 0 do
        match ctx.LabelScopes.[si].TryGetValue(name) with
        | true, idx -> result <- Some idx
        | false, _ -> ()
        si <- si - 1
#else
    let mutable scopes = ctx.LabelScopes.GetEnumerator()
    while result.IsNone && scopes.MoveNext() do
        match scopes.Current.TryGetValue(name) with
        | true, idx -> result <- Some idx
        | false, _ -> ()
#endif
    match result with
    | Some idx -> idx
    | None ->
        // Fallback: check global labels (for cross-scope jumps like exception handlers)
        match ctx.TopLevelLabels.TryGetValue(name) with
        | true, idx -> idx
        | false, _ when name.StartsWith("join_K_") ->
            // Forward-reference support for generated labels that may be emitted
            // before their defining LabelBlock.
            let idx = newBlock ctx
            ctx.TopLevelLabels.[name] <- idx
            ctx.PendingForwardJoinLabels.Add(name) |> ignore
            idx
        | false, _ -> failwithf "Undefined label '%s' in %s" name ctx.FuncName

[<Struct>]
type private LowerWork =
    | Statement of stmt: S
    | StartBody of entry: int * body: S
    | EndBody of topLevel: bool * next: int

let private lowerStmt (ctx: LowerCtx) (stmt: S) (cur: int) : int =
    let work = Stack<LowerWork>()
    let mutable c = cur
    work.Push(Statement stmt)
    while work.Count <> 0 do
        match work.Pop() with
        | StartBody(entry, body) ->
            c <- entry
            work.Push(Statement body)
        | EndBody(topLevel, next) ->
            if ctx.Blocks.[c].Term.IsNone then
                if topLevel then
                    setTerm ctx c CRet
                    c <- newDeadBlock ctx
                elif next >= 0 then
                    setTerm ctx c (CJmp next)
                    c <- newDeadBlock ctx
            elif next < 0 then
                c <- newDeadBlock ctx
            if next < 0 then
#if RBT
                ctx.LabelScopes.RemoveAt(ctx.LabelScopes.Count - 1)
#else
                ctx.LabelScopes.Pop() |> ignore
#endif
        | Statement s ->
            match s with
            | Nil -> ()
            | Seq(left, right) ->
                work.Push(Statement right)
                work.Push(Statement left)
            | Instr bytes -> appendInstr ctx c (CRaw bytes)
            | SpillLoad(reg, offset) -> appendInstr ctx c (CRaw (spillLoadBytes reg offset))
            | SpillStore(offset, reg) -> appendInstr ctx c (CRaw (spillStoreBytes offset reg))
            | CallSym name ->
                if not (ctx.ModuleFuncs.ContainsKey(name)) then
                    failwithf "Undefined CallSym '%s' in %s" name ctx.FuncName
                appendInstr ctx c (CCallSym name)
            | CallLabel label -> appendInstr ctx c (CCallLabel (resolveLabel ctx label))
            | CallLeaf body -> appendInstr ctx c (ctx.Leaves.Call(ctx.Blocks, body))
            | CallAddr addr -> appendInstr ctx c (CCallAddr addr)
            | CallRelative addr -> appendInstr ctx c (CCallRelative addr)
            | MovAddrSlot(reg, addr) -> appendInstr ctx c (CMovAddrSlot(reg, addr))
            | LeaLabel(reg, label) -> appendInstr ctx c (CLeaLabel(reg, resolveLabel ctx label))
            | CallExternalSym sym -> appendInstr ctx c (CCallExternalSym sym)
            | LeaExternalSym(reg, sym) -> appendInstr ctx c (CLeaExternalSym(reg, sym))
            | MovSymAddr(reg, sym) -> appendInstr ctx c (CMovSymAddr(reg, sym))
            | SafepointMark id -> appendInstr ctx c (CSafepointMark id)
            | Ret ->
                setTerm ctx c CRet
                c <- newDeadBlock ctx
            | Goto label ->
                setTerm ctx c (CJmp (resolveLabel ctx label))
                c <- newDeadBlock ctx
            | Br(cond, tLabel, fLabel) ->
                let t = resolveLabel ctx tLabel
                let f = resolveLabel ctx fLabel
                setTerm ctx c (CJcc(cond, t, f))
                c <- newDeadBlock ctx
            | JumpTable(indexReg, tableReg, tmpReg, targets) ->
                let resolved = Array.init targets.Length (fun i -> resolveLabel ctx targets.[i])
                setTerm ctx c (CJumpTable(indexReg, tableReg, tmpReg, resolved))
                c <- newDeadBlock ctx
            | LabelBlock [] -> ()
            | LabelBlock items ->
                let items = List.toArray items
                let scope = Dictionary<string, int>(items.Length)
                let topLevel = ctx.LabelScopes.Count = 0
                for label, _ in items do
                    if scope.ContainsKey(label) then
                        failwithf "Duplicate label '%s' in %s" label ctx.FuncName
                    let entry =
                        match ctx.TopLevelLabels.TryGetValue(label) with
                        | true, idx when label.StartsWith("join_K_") ->
                            ctx.PendingForwardJoinLabels.Remove(label) |> ignore
                            idx
                        | _ -> newBlock ctx
                    scope.[label] <- entry
                    ctx.TopLevelLabels.[label] <- entry
#if RBT
                ctx.LabelScopes.Add(scope)
#else
                ctx.LabelScopes.Push(scope)
#endif
                if ctx.Blocks.[c].Term.IsNone then
                    setTerm ctx c (CJmp scope.[fst items.[0]])
                // Keep the group's reserved continuation in block numbering order.
                newDeadBlock ctx |> ignore
                let mutable next = -1
                for i = items.Length - 1 downto 0 do
                    let label, body = items.[i]
                    let entry = scope.[label]
                    work.Push(EndBody(topLevel, next))
                    work.Push(StartBody(entry, body))
                    next <- entry
    c

let lowerToCfg (funcName: string) (moduleFuncs: Map<string, CFunc>) (body: S) : CFunc =
    // Count S tree size for diagnostics
    let mutable sNodeCount = 0
    let mutable sLabelBlockCount = 0
    let mutable sLabelItemCount = 0
    let countStack = Stack<S>()
    countStack.Push(body)
    while countStack.Count > 0 do
        sNodeCount <- sNodeCount + 1
        match countStack.Pop() with
        | Nil | Instr _ | SpillLoad _ | SpillStore _ | Goto _ | Ret | CallSym _ | CallLabel _ | CallLeaf _ | CallAddr _ | CallRelative _ | MovAddrSlot _ | LeaLabel _
        | CallExternalSym _ | LeaExternalSym _ | MovSymAddr _ | SafepointMark _ -> ()
        | Br _ | JumpTable _ -> ()
        | Seq(a, b) -> countStack.Push(a); countStack.Push(b)
        | LabelBlock items ->
            sLabelBlockCount <- sLabelBlockCount + 1
            sLabelItemCount <- sLabelItemCount + items.Length
            for (_, s) in items do countStack.Push(s)
#if !RBT
    if sNodeCount > 100000 then
        eprintfn "[lowerToCfg] S tree: %d nodes, %d LabelBlocks, %d label items" sNodeCount sLabelBlockCount sLabelItemCount
#endif

    // Pre-allocate based on S tree size (each label item + deadblocks ≈ 2.5 blocks)
    let estimatedBlocks = sLabelItemCount * 3 + 100
    let ctx = {
        FuncName = funcName
        ModuleFuncs = moduleFuncs
        Blocks = ResizeArray<CBlock>(estimatedBlocks)
        Leaves = LeafBlocks()
#if RBT
        LabelScopes = ResizeArray<Dictionary<string, int>>()
#else
        LabelScopes = Stack<Dictionary<string, int>>()
#endif
        TopLevelLabels = Dictionary<string, int>(sLabelItemCount)
        PendingForwardJoinLabels = HashSet<string>()
    }

    // Create entry block
#if !RBT
    let swLower = System.Diagnostics.Stopwatch.StartNew()
#endif
    let entry = newBlock ctx
    let cur = lowerStmt ctx body entry
#if !RBT
    if sNodeCount > 100000 then
        eprintfn "[lowerToCfg] lowerStmt took %dms for %d blocks" swLower.ElapsedMilliseconds ctx.Blocks.Count
#endif

    // Implicit ret if unterminated
    let lastBlock = ctx.Blocks.[cur]
    if lastBlock.Term.IsNone then
        setTerm ctx cur CRet

    if ctx.PendingForwardJoinLabels.Count > 0 then
        let mutable missing = ""
        for s in ctx.PendingForwardJoinLabels do
            if missing = "" then missing <- s
        failwithf "Undefined label '%s' in %s" missing ctx.FuncName

    // A TopLevelLabels block is a separate placement root only if it is NOT targeted by
    // an intra-function jump/branch (e.g., an independent entry stub in NativeHostStubs),
    // OR if it is explicitly referenced via CallLabel / LeaLabel.
    // Intra-function blocks jumped to via CJmp/CJcc/CJumpTable stay under their enclosing
    // root so Hot/Cold block layout keeps hot loops contiguous and sinks cold tails!
    let blocksArr = ctx.Blocks.ToArray()
    let hasIncomingJump = Array.zeroCreate<bool> blocksArr.Length
    let isCallOrAddrTarget = Array.zeroCreate<bool> blocksArr.Length
    for bi = 0 to blocksArr.Length - 1 do
        let blk = blocksArr.[bi]
        for k = 0 to blk.Insns.Count - 1 do
            match blk.Insns.[k] with
            | CCallLabel t | CLeaLabel(_, t) when t >= 0 && t < blocksArr.Length ->
                isCallOrAddrTarget.[t] <- true
            | _ -> ()
        match blk.Term with
        | Some (CJmp t) when t >= 0 && t < blocksArr.Length -> hasIncomingJump.[t] <- true
        | Some (CJcc(_, t, f)) ->
            if t >= 0 && t < blocksArr.Length then hasIncomingJump.[t] <- true
            if f >= 0 && f < blocksArr.Length then hasIncomingJump.[f] <- true
        | Some (CJumpTable(_, _, _, tgts)) ->
            for k = 0 to tgts.Length - 1 do
                let t = tgts.[k]
                if t >= 0 && t < blocksArr.Length then hasIncomingJump.[t] <- true
        | _ -> ()
    let mutable roots = Set.empty
    for v in ctx.TopLevelLabels.Values do
        if v >= 0 && v < blocksArr.Length && (not hasIncomingJump.[v] || isCallOrAddrTarget.[v]) then
            roots <- Set.add v roots
    let labelMap: IReadOnlyDictionary<string, int> = ctx.TopLevelLabels
    { Blocks = blocksArr
      Entry = entry
      LabelMap = labelMap
      PlacementRoots = roots }

// ============================================================================
// Passes - Optimization and placement
// ============================================================================

/// P1: Branch folding — single pass with path compression
let private runBranchFolding (func: CFunc) (isRoot: bool[]) =
    let blocks = func.Blocks
    let n = blocks.Length

    // Resolve target through chains of empty forwarders (path compression)
    // resolved.[i] = ultimate target of block i (if empty forwarder chain), or -1
    let resolved = Array.create n -1  // -1 = not computed

    let path = Stack<int>()
    for i = 0 to n - 1 do
        let mutable target = i
        while resolved.[target] < 0 do
            // An edge back into this path resolves to its first revisited node,
            // exactly like a lookup of an in-progress self mark.
            resolved.[target] <- target
            match blocks.[target].Term with
            // Threading through another entry would make its private blocks
            // reachable during placement of the caller.
            | Some (CJmp next) when blocks.[target].Insns.Count = 0 && not isRoot.[target] ->
                path.Push target
                target <- next
            | _ -> ()
        let r = resolved.[target]
        while path.Count <> 0 do resolved.[path.Pop()] <- r

    // Apply resolutions: redirect all jump targets through resolved chains
    for i = 0 to n - 1 do
        match blocks.[i].Term with
        | Some (CJmp tgt) ->
            let r = resolved.[tgt]
            if r <> tgt then blocks.[i].Term <- Some (CJmp r)
            // Jump-to-ret: if resolved target is empty CRet block, inline the ret
            if blocks.[r].Insns.Count = 0 then
                match blocks.[r].Term with
                | Some CRet -> blocks.[i].Term <- Some CRet
                | _ -> ()
        | Some (CJcc(cond, t, f)) ->
            let rt = resolved.[t]
            let rf = resolved.[f]
            // Check if both arms resolve to ret
            let tIsRet = blocks.[rt].Insns.Count = 0 && blocks.[rt].Term = Some CRet
            let fIsRet = blocks.[rf].Insns.Count = 0 && blocks.[rf].Term = Some CRet
            if tIsRet && fIsRet then
                blocks.[i].Term <- Some CRet
            elif rt <> t || rf <> f then
                blocks.[i].Term <- Some (CJcc(cond, rt, rf))
        | Some (CJumpTable(idxReg, tblReg, tmpReg, targets)) ->
            let mutable changed = false
            for k = 0 to targets.Length - 1 do
                let r = resolved.[targets.[k]]
                if r <> targets.[k] then
                    targets.[k] <- r
                    changed <- true
            if changed then
                blocks.[i].Term <- Some (CJumpTable(idxReg, tblReg, tmpReg, targets))
        | _ -> ()

/// P2: Block placement, Hot/Cold Splitting, and fall-through formation
let mutable hotColdLayoutEnabled : bool =
#if RBT
    true
#else
    match System.Environment.GetEnvironmentVariable("RBT_HOT_COLD_LAYOUT") with
    | "0" | "false" | "FALSE" -> false
    | _ -> true
#endif

let mutable arm64PeepholeEnabled : bool =
#if RBT
    true
#else
    match System.Environment.GetEnvironmentVariable("RBT_ARM64_PEEPHOLE") with
    | "0" | "false" | "FALSE" -> false
    | _ -> true
#endif

let mutable diagColdBlocksSunk : int64 = 0L
let mutable diagHotFallthroughInversions : int64 = 0L
let mutable diagArm64PeepholeBytesSaved : int64 = 0L

let private containsAsciiCI (haystack: string) (needle: string) : bool =
    let hLen = haystack.Length
    let nLen = needle.Length
    if nLen = 0 then true
    elif nLen > hLen then false
    else
        let mutable found = false
        let mutable i = 0
        while not found && i <= hLen - nLen do
            let mutable eq = true
            let mutable j = 0
            while eq && j < nLen do
                let hc = int haystack.[i + j]
                let nc = int needle.[j]
                let hl = if hc >= int 'A' && hc <= int 'Z' then hc + 32 else hc
                let nl = if nc >= int 'A' && nc <= int 'Z' then nc + 32 else nc
                if hl <> nl then eq <- false
                j <- j + 1
            if eq then found <- true
            i <- i + 1
        found

let private isColdName (name: string) : bool =
    containsAsciiCI name "gc_trig"
    || containsAsciiCI name "rt_gc"
    || containsAsciiCI name "rt_oom"
    || containsAsciiCI name "oom"
    || containsAsciiCI name "panic"
    || containsAsciiCI name "bounds"
    || containsAsciiCI name "throw"
    || containsAsciiCI name "unwind"
    || containsAsciiCI name "overflow"
    || containsAsciiCI name "undef"
    || containsAsciiCI name "slow"
    || containsAsciiCI name "trap"
    || containsAsciiCI name "cold"
    || containsAsciiCI name "fail"
    || containsAsciiCI name "err_"
    || containsAsciiCI name "_err"
    || containsAsciiCI name "bad"

let private isNegatableCond (c: Cond) : bool =
    match Cond.normalize c with
    | CAddOverflows _ | CSubOverflows _ | CMulOverflows _ -> false
    | _ -> true

type private BlockOrder = {
    Order: int[]           // Block indices in emission order
    FallsThrough: bool[]   // FallsThrough.[i] = true if block i falls into i+1
}

let private blockPlacement (func: CFunc) (isRoot: bool[]) : BlockOrder =
    let n = func.Blocks.Length
    let calls index =
        let insns = func.Blocks.[index].Insns
        let mutable found = false
        let mutable i = 0
        while not found && i < insns.Count do
            match insns.[i] with
            | CCallAddr _ | CCallLabel _ | CCallRelative _ | CCallExternalSym _ | CCallSym _ | CSafepointMark _ -> found <- true
            | _ -> ()
            i <- i + 1
        found

    // Classify cold blocks (rt_gc, rt_oom, panic, bounds-fail, throw, slow paths)
    let isCold = Array.zeroCreate<bool> n
    if hotColdLayoutEnabled then
        for kv in func.LabelMap do
            let bi = kv.Value
            if bi >= 0 && bi < n && not isRoot.[bi] && isColdName kv.Key then
                isCold.[bi] <- true
        for bi = 0 to n - 1 do
            if not isRoot.[bi] && not isCold.[bi] then
                let insns = func.Blocks.[bi].Insns
                let mutable i = 0
                while not isCold.[bi] && i < insns.Count do
                    match insns.[i] with
                    | CCallExternalSym sym when isColdName sym -> isCold.[bi] <- true
                    | CCallSym sym when isColdName sym -> isCold.[bi] <- true
                    | CSafepointMark _ ->
                        // Only treat safepoint-only slow paths (not loop headers/normal call blocks)
                        // as cold if their label already suggested cold OR they have no back-edges;
                        // handled below via sibling branch call asymmetry!
                        ()
                    | _ -> ()
                    i <- i + 1
        // Also identify sibling-call cold arms: if a conditional branch has one arm that calls
        // (or has a safepoint) and the other arm does NOT call, and the calling arm doesn't jump
        // to itself, mark the calling arm cold ONLY if it's a single-predecessor slow path
        // (e.g., inline GC trigger / bounds-fail / IC miss).
        let inDeg = Array.zeroCreate<int> n
        for bi = 0 to n - 1 do
            match func.Blocks.[bi].Term with
            | Some (CJmp t) when t >= 0 && t < n -> inDeg.[t] <- inDeg.[t] + 1
            | Some (CJcc(_, t, f)) ->
                if t >= 0 && t < n then inDeg.[t] <- inDeg.[t] + 1
                if f >= 0 && f < n then inDeg.[f] <- inDeg.[f] + 1
            | Some (CJumpTable(_, _, _, tgts)) ->
                for k = 0 to tgts.Length - 1 do
                    let t = tgts.[k]
                    if t >= 0 && t < n then inDeg.[t] <- inDeg.[t] + 1
            | _ -> ()
        for bi = 0 to n - 1 do
            match func.Blocks.[bi].Term with
            | Some (CJcc(_, t, f)) when t >= 0 && t < n && f >= 0 && f < n && t <> f ->
                let tc = calls t
                let fc = calls f
                if fc && not tc && not isRoot.[f] && inDeg.[f] = 1 then
                    isCold.[f] <- true
                elif tc && not fc && not isRoot.[t] && inDeg.[t] = 1 then
                    isCold.[t] <- true
            | _ -> ()

    // Iterative Hot-First / Cold-Tail DFS ordering per placement root!
    // Keeping hot blocks contiguous per root (including hot loop bodies) and
    // deferring cold blocks to the cold tail of that same function root preserves
    // symbol extents / return PCs while guaranteeing 0 cold blocks inside hot loops!
    let visited = Array.zeroCreate<bool> n
    let order = ResizeArray<int>(n)
    let hotStack = Stack<int>(256)
    let coldQueue = ResizeArray<int>(32)
    let succs = ResizeArray<int>(8)

    let enqueueTarget (tgt: int) =
        if tgt >= 0 && tgt < n && not isRoot.[tgt] && not visited.[tgt] then
            if hotColdLayoutEnabled && isCold.[tgt] then
                coldQueue.Add(tgt)
            else
                hotStack.Push(tgt)

    let processRoot (rootIdx: int) =
        coldQueue.Clear()
        hotStack.Push(rootIdx)

        let drainHot (allowColdPush: bool) =
            while hotStack.Count > 0 do
                let idx = hotStack.Pop()
                if idx < n && not visited.[idx] then
                    visited.[idx] <- true
                    order.Add(idx)

                    succs.Clear()
                    for tgt in func.Blocks.[idx].BlockRefs do
                        succs.Add(tgt)
                    let mutable lo = 0
                    let mutable hi = succs.Count - 1
                    while lo < hi do
                        let tmp = succs.[lo]
                        succs.[lo] <- succs.[hi]
                        succs.[hi] <- tmp
                        lo <- lo + 1
                        hi <- hi - 1

                    match func.Blocks.[idx].Term with
                    | Some (CJmp tgt) -> succs.Add(tgt)
                    | Some (CJcc(cond, t, f))
                        when hotColdLayoutEnabled && not visited.[t] && not isRoot.[t]
                             && isNegatableCond cond
                             && ((isCold.[f] && not isCold.[t]) || (calls f && not (calls t))) ->
                        // Invert branch so the HOT arm `t` becomes the fall-through (`f` slot)!
                        func.Blocks.[idx].Term <- Some(CJcc(Cond.negate cond, f, t))
                        diagHotFallthroughInversions <- diagHotFallthroughInversions + 1L
                        succs.Add(t)
                        succs.Add(f)
                    | Some (CJcc(((CCmp _ | CMemEq _ | CTest _) as cond), t, f))
                        when not visited.[t] && not isRoot.[t] && calls f && not (calls t) ->
                        // Keep a call-free path contiguous past a slow call.
                        func.Blocks.[idx].Term <- Some(CJcc(Cond.negate cond, f, t))
                        succs.Add(t)
                        succs.Add(f)
                    | Some (CJcc(_, t, f)) ->
                        // Prefer the false arm next so conditional branches can
                        // fall through on the common path.
                        succs.Add(f)
                        succs.Add(t)
                    | Some (CJumpTable(_, _, _, targets)) ->
                        for k = 0 to targets.Length - 1 do
                            succs.Add(targets.[k])
                    | Some CRet | None -> ()

                    for i = succs.Count - 1 downto 0 do
                        let tgt = succs.[i]
                        if tgt >= 0 && tgt < n && not isRoot.[tgt] && not visited.[tgt] then
                            if allowColdPush && hotColdLayoutEnabled && isCold.[tgt] then
                                coldQueue.Add(tgt)
                            else
                                hotStack.Push(tgt)

        // Phase A: emit ALL hot blocks of this function root contiguously first!
        drainHot true

        // Phase B: emit ALL cold blocks of this function root at the cold tail!
        let mutable ci = 0
        while ci < coldQueue.Count do
            let cIdx = coldQueue.[ci]
            ci <- ci + 1
            if cIdx >= 0 && cIdx < n && not visited.[cIdx] && not isRoot.[cIdx] then
                diagColdBlocksSunk <- diagColdBlocksSunk + 1L
                hotStack.Push(cIdx)
                drainHot false

    processRoot func.Entry

    // Also visit placement roots such as top-level functions that might only be
    // called, not jumped to. Diagnostic labels are intentionally not roots.
    for blockIdx in func.PlacementRoots do
        if blockIdx >= n || not visited.[blockIdx] then
            processRoot blockIdx

    ignore enqueueTarget

    // Mark fall-through opportunities
    let orderArr = order.ToArray()
    let fallsThrough = Array.create orderArr.Length false

    for i = 0 to orderArr.Length - 2 do
        let blockIdx = orderArr.[i]
        let nextBlockIdx = orderArr.[i + 1]

        match func.Blocks.[blockIdx].Term with
        | Some (CJmp tgt) when tgt = nextBlockIdx && not isRoot.[tgt] ->
            // Jump to next block => can eliminate jump
            fallsThrough.[i] <- true
        | Some (CJcc(_, t, f)) ->
            if f = nextBlockIdx then
                fallsThrough.[i] <- true
        | _ -> ()

    { Order = orderArr; FallsThrough = fallsThrough }

/// P3: Jump relaxation (short vs long reach)
[<Struct>]
type private JumpSize = Short | Near

[<Struct>]
type private BranchJumpSizes = {
    Primary: JumpSize
    Secondary: JumpSize
}

/// One encoded control transfer: bytes plus its site (Pos relative to the bytes).
[<Struct>]
type private Encoded = { Bytes: byte[]; Site: Site }

let private encoded (bytes: byte[], site: Site) = { Bytes = bytes; Site = site }

/// Short and long encodings of a block's conditional branch (sizes never change).
[<Struct>]
type private BranchForms = { ShortForm: Encoded; LongForm: Encoded }

let private checkedCodeSize size length =
    if length < 0 || size > System.Int32.MaxValue - length then
        failwith "Structured assembly code size overflow"
    size + length

/// Register receiving the absolute call target in a `CallAddr` slot (the
/// callee may rely on it holding its own address).
let private callAddrReg = Reg.R0

let private instrSize (masm: IMasm) instr =
    match instr with
    | CRaw bytes -> bytes.Length
    | CCallSym _ -> masm.InstrAlign
    | CCallLabel _ | CCallRelative _ -> (fst (masm.CallRel())).Length
    | CCallAddr _ -> (fst (masm.MovImm64Fixed(callAddrReg, 0UL))).Length + (masm.CallReg callAddrReg).Length
    | CMovAddrSlot(reg, _) -> (fst (masm.MovImm64Fixed(reg, 0UL))).Length
    | CLeaLabel(reg, _) -> (fst (masm.LeaRel reg)).Length
    | CCallExternalSym _ -> (fst (masm.CallRel())).Length
    | CLeaExternalSym(reg, _) -> (fst (masm.LeaRel reg)).Length
    | CMovSymAddr(reg, _) -> (fst (masm.MovImm64Fixed(reg, 0UL))).Length
    | CSafepointMark _ -> 0

let private blockInsnSize (masm: IMasm) (block: CBlock) =
    let mutable size = 0
    for instr in block.Insns do
        size <- checkedCodeSize size (instrSize masm instr)
    size

let private getJumpSizes (sizes: BranchJumpSizes[]) blockIdx =
    sizes.[blockIdx]

let private setJumpSizes (sizes: BranchJumpSizes[]) blockIdx next =
    if sizes.[blockIdx] <> next then
        sizes.[blockIdx] <- next
        true
    else
        false

/// Does `enc` placed at `start` reach `target` (backend-defined reach)?
let private reaches (masm: IMasm) (enc: Encoded) (start: int) (target: int) =
    masm.SiteReaches(enc.Site, int64 (start + enc.Site.Pos), int64 target)

/// Pre-encoded PIC jump-table dispatch code (position-independent size; table offsets
/// are filled once final block offsets are known).
type private JumpTableForm = {
    Lea: Encoded
    DispatchTail: byte[]
    EntryCount: int
}

let private buildJumpTableForm (masm: IMasm) (indexReg: Reg) (tableReg: Reg) (tmpReg: Reg) (entryCount: int) : JumpTableForm =
    let lea = encoded (masm.LeaRel tableReg)
    let shl = masm.Alu(AluOp.Shl, W64, tmpReg, indexReg, Imm 2L)
    let add1 = masm.Alu(AluOp.Add, W64, tmpReg, tableReg, Rg tmpReg)
    let load = masm.Load(W32, true, tmpReg, Mem.at tmpReg 0)
    let add2 = masm.Alu(AluOp.Add, W64, tmpReg, tableReg, Rg tmpReg)
    let jmp = masm.JumpReg tmpReg
    let tailLen = shl.Length + add1.Length + load.Length + add2.Length + jmp.Length
    let tail = Array.zeroCreate<byte> tailLen
    let mutable p = 0
    copyByteSlice shl 0 tail p shl.Length; p <- p + shl.Length
    copyByteSlice add1 0 tail p add1.Length; p <- p + add1.Length
    copyByteSlice load 0 tail p load.Length; p <- p + load.Length
    copyByteSlice add2 0 tail p add2.Length; p <- p + add2.Length
    copyByteSlice jmp 0 tail p jmp.Length
    { Lea = lea; DispatchTail = tail; EntryCount = entryCount }

let private jumpTableTotalSize (jt: JumpTableForm) : int =
    checkedCodeSize (checkedCodeSize jt.Lea.Bytes.Length jt.DispatchTail.Length) (jt.EntryCount * 4)

type private Forms =
    { Masm: IMasm
      Ret: byte[]
      JmpShort: Encoded
      JmpLong: Encoded
      Branches: BranchForms voption[]
      JumpTables: JumpTableForm voption[] }

let private jmpForm (forms: Forms) size = match size with Short -> forms.JmpShort | Near -> forms.JmpLong
let private branchForm (forms: Forms) idx size =
    let b = forms.Branches.[idx].Value
    match size with Short -> b.ShortForm | Near -> b.LongForm

let private computeBlockOffsets
    (forms: Forms)
    (func: CFunc)
    (ordering: BlockOrder)
    (sizes: BranchJumpSizes[])
    (bodySizes: int[])
    =
    let blockOffsets = Array.create func.Blocks.Length -1
    let mutable pos = 0
    for i = 0 to ordering.Order.Length - 1 do
        let idx = ordering.Order.[i]
        let block = func.Blocks.[idx]
        blockOffsets.[idx] <- pos
        pos <- checkedCodeSize pos bodySizes.[idx]
        let canFallThrough = i < ordering.Order.Length - 1
        let nextBlock = if canFallThrough then Some ordering.Order.[i + 1] else None
        let j = getJumpSizes sizes idx
        let termSize =
            match block.Term with
            | Some CRet -> forms.Ret.Length
            | Some (CJmp tgt) ->
                if ordering.FallsThrough.[i] && Some tgt = nextBlock then 0
                else (jmpForm forms j.Primary).Bytes.Length
            | Some (CJcc(_, _, f)) ->
                let useFallThrough = ordering.FallsThrough.[i] && Some f = nextBlock
                let falseJumpSize = if useFallThrough then 0 else (jmpForm forms j.Secondary).Bytes.Length
                checkedCodeSize (branchForm forms idx j.Primary).Bytes.Length falseJumpSize
            | Some (CJumpTable _) ->
                jumpTableTotalSize forms.JumpTables.[idx].Value
            | None -> forms.Ret.Length
        pos <- checkedCodeSize pos termSize
    blockOffsets, pos

let private jumpRelaxation (forms: Forms) (func: CFunc) (ordering: BlockOrder) (bodySizes: int[]) =
    let masm = forms.Masm
    let sizes = Array.create func.Blocks.Length { Primary = Near; Secondary = Near }

    let mutable changed = true
    let mutable pass = 0
    while changed && pass < 20 do
        pass <- pass + 1
        changed <- false
        let blockOffsets, _ = computeBlockOffsets forms func ordering sizes bodySizes
        for i = 0 to ordering.Order.Length - 1 do
            let idx = ordering.Order.[i]
            let block = func.Blocks.[idx]
            let blockStart = blockOffsets.[idx]
            let termStart = checkedCodeSize blockStart bodySizes.[idx]
            let canFallThrough = i < ordering.Order.Length - 1
            let nextBlock = if canFallThrough then Some ordering.Order.[i + 1] else None
            match block.Term with
            | Some (CJmp tgt) ->
                if not (ordering.FallsThrough.[i] && Some tgt = nextBlock) then
                    let primary = if reaches masm forms.JmpShort termStart blockOffsets.[tgt] then Short else Near
                    if setJumpSizes sizes idx { Primary = primary; Secondary = Near } then
                        changed <- true
            | Some (CJcc(_, t, f)) ->
                let primary = if reaches masm (branchForm forms idx Short) termStart blockOffsets.[t] then Short else Near
                let useFallThrough = ordering.FallsThrough.[i] && Some f = nextBlock
                let secondary =
                    if useFallThrough then Near
                    else
                        let falseJmpStart = termStart + (branchForm forms idx primary).Bytes.Length
                        if reaches masm forms.JmpShort falseJmpStart blockOffsets.[f] then Short else Near
                if setJumpSizes sizes idx { Primary = primary; Secondary = secondary } then
                    changed <- true
            | _ -> ()
    sizes

// ============================================================================
// Emitter - CFG → bytes through the current target's IMasm
// ============================================================================

let private emitCore (backend: IBackend) (func: CFunc) : byte[] * ResizeArray<Masm.ExternalSite> * ResizeArray<AotObject.SymbolReloc> * Map<string, int> * Map<int, int> =
    let masm = Backend.masmOf backend
    // Run optimization passes
#if !RBT
    let sw = System.Diagnostics.Stopwatch.StartNew()
#endif
    let isRoot = Array.zeroCreate<bool> func.Blocks.Length
    isRoot.[func.Entry] <- true
    for idx in func.PlacementRoots do isRoot.[idx] <- true
    runBranchFolding func isRoot
#if !RBT
    let t0 = sw.ElapsedMilliseconds
#endif
    let ordering = blockPlacement func isRoot
    // Run shared freestanding ARM64 Peephole pass on compacted CRaw instruction runs
    // BEFORE sizing & jump relaxation (preserves exact internal PC-rel branch targets!).
    if arm64PeepholeEnabled && Js.Asm.Target.isArm64 () then
        for idx in ordering.Order do
            let block = func.Blocks.[idx]
            compactBlockInstructions block
            let insns = block.Insns
            for k = 0 to insns.Count - 1 do
                match insns.[k] with
                | CRaw bytes when bytes.Length >= 8 && (bytes.Length &&& 3) = 0 ->
                    let opt = Rbt.Compiler.Core.Arm64Peephole.optimizeBytes bytes
                    if opt.Length < bytes.Length then
                        diagArm64PeepholeBytesSaved <- diagArm64PeepholeBytesSaved + int64 (bytes.Length - opt.Length)
                        insns.[k] <- CRaw opt
                    elif not (obj.ReferenceEquals(opt, bytes)) then
                        insns.[k] <- CRaw opt
                | _ -> ()
    // The instructions and branch encodings do not change during relaxation.
    // Encode/size each block once instead of rescanning it on every pass.
    let bodySizes = Array.zeroCreate<int> func.Blocks.Length
    let branches = Array.create func.Blocks.Length ValueNone
    let jumpTables = Array.create func.Blocks.Length ValueNone
    for idx in ordering.Order do
        let block = func.Blocks.[idx]
        bodySizes.[idx] <- blockInsnSize masm block
        match block.Term with
        | Some (CJcc(cond, _, _)) ->
            branches.[idx] <- ValueSome { ShortForm = encoded (masm.Branch(cond, false)); LongForm = encoded (masm.Branch(cond, true)) }
        | Some (CJumpTable(idxReg, tblReg, tmpReg, targets)) ->
            jumpTables.[idx] <- ValueSome (buildJumpTableForm masm idxReg tblReg tmpReg targets.Length)
        | _ -> ()
    let forms =
        { Masm = masm
          Ret = masm.Ret()
          JmpShort = encoded (masm.Jump false)
          JmpLong = encoded (masm.Jump true)
          Branches = branches
          JumpTables = jumpTables }
    let jumpSizes = jumpRelaxation forms func ordering bodySizes
    let blockOffsets, estimatedCodeSize = computeBlockOffsets forms func ordering jumpSizes bodySizes
    let externals = ResizeArray<Masm.ExternalSite>()
    let relocs = ResizeArray<AotObject.SymbolReloc>()
    let safepointOffsets = Dictionary<int, int>()

#if !RBT
    let t1 = sw.ElapsedMilliseconds
#endif
    let code = Array.zeroCreate<byte> estimatedCodeSize
    let mutable cursor = 0
    let reserveBytes length =
        let next = checkedCodeSize cursor length
        if next > code.Length then
            failwithf "Structured assembly emitted beyond sized buffer of %d bytes" code.Length
        let pos = cursor
        cursor <- next
        pos
    let appendBytes (bytes: byte[]) =
        let pos = reserveBytes bytes.Length
        copyByteSlice bytes 0 code pos bytes.Length
        pos

    /// Place an encoded transfer and point its site at `target` (a block).
    let placeTo (bytes: byte[], site: Site) (target: int) =
        let targetOffset = blockOffsets.[target]
        if targetOffset < 0 then failwithf "Branch/call/LEA to unreachable block %d" target
        let start = appendBytes bytes
        let pos = start + site.Pos
        masm.PatchSite(code, 0, { site with Pos = pos }, int64 pos, int64 targetOffset)
    let placeExternal (bytes: byte[], site: Site) (target: int64) =
        let start = appendBytes bytes
        externals.Add({ Site = { site with Pos = start + site.Pos }; Target = target } : Masm.ExternalSite)
        start
    let placeReloc (bytes: byte[], site: Site) (kind: AotObject.RelocKind) (symbol: string) =
        let start = appendBytes bytes
        relocs.Add({ Offset = start; Site = { site with Pos = start + site.Pos }; Kind = kind; Symbol = symbol; Addend = 0L } : AotObject.SymbolReloc)
    let place (enc: Encoded) target = placeTo (enc.Bytes, enc.Site) target

    // Emit blocks in optimized order
    for i = 0 to ordering.Order.Length - 1 do
        let idx = ordering.Order.[i]
        if cursor <> blockOffsets.[idx] then
            failwithf "Structured assembly block %d starts at %d, expected %d" idx cursor blockOffsets.[idx]
        let block = func.Blocks.[idx]

        // Emit instructions
        for instr in block.Insns do
            match instr with
            | CRaw bytes -> appendBytes bytes |> ignore
            | CCallSym _ ->
                // Unresolved symbol call: placeholder padding.
                appendBytes (masm.Nops masm.InstrAlign) |> ignore
            | CCallLabel blockIdx -> placeTo (masm.CallRel()) blockIdx
            | CCallRelative addr -> placeExternal (masm.CallRel()) addr |> ignore
            | CCallAddr addr ->
                // Fixed-size slot: callAddrReg := addr (patchable); call callAddrReg.
                placeExternal (masm.MovImm64Fixed(callAddrReg, uint64 addr)) addr |> ignore
                appendBytes (masm.CallReg callAddrReg) |> ignore
            | CMovAddrSlot(reg, addr) ->
                placeExternal (masm.MovImm64Fixed(reg, uint64 addr)) addr |> ignore
            | CLeaLabel(reg, blockIdx) -> placeTo (masm.LeaRel reg) blockIdx
            | CCallExternalSym sym -> placeReloc (masm.CallRel()) AotObject.CallRel sym
            | CLeaExternalSym(reg, sym) -> placeReloc (masm.LeaRel reg) AotObject.LeaRel sym
            | CMovSymAddr(reg, sym) -> placeReloc (masm.MovImm64Fixed(reg, 0UL)) AotObject.Abs64 sym
            | CSafepointMark id -> safepointOffsets.[id] <- cursor

        // Emit terminator
        let canFallThrough = i < ordering.Order.Length - 1
        let nextBlock = if canFallThrough then Some ordering.Order.[i + 1] else None

        match block.Term with
        | Some CRet -> appendBytes forms.Ret |> ignore
        | Some (CJmp tgt) ->
            // Skip jump if falling through to target
            if not (ordering.FallsThrough.[i] && Some tgt = nextBlock) then
                place (jmpForm forms (getJumpSizes jumpSizes idx).Primary) tgt
        | Some (CJcc(_, t, f)) ->
            let useFallThrough = ordering.FallsThrough.[i] && Some f = nextBlock
            let sizes = getJumpSizes jumpSizes idx
            place (branchForm forms idx sizes.Primary) t
            if not useFallThrough then
                place (jmpForm forms sizes.Secondary) f
        | Some (CJumpTable(_, _, _, targets)) ->
            let jt = forms.JumpTables.[idx].Value
            let leaStart = appendBytes jt.Lea.Bytes
            appendBytes jt.DispatchTail |> ignore
            let tableStart = cursor
            let leaPos = leaStart + jt.Lea.Site.Pos
            masm.PatchSite(code, 0, { jt.Lea.Site with Pos = leaPos }, int64 leaPos, int64 tableStart)
            let isBig = Js.Asm.Target.isBigEndian ()
            for k = 0 to targets.Length - 1 do
                let targetOff = blockOffsets.[targets.[k]]
                if targetOff < 0 then failwithf "JumpTable target block %d is unreachable" targets.[k]
                let delta = targetOff - tableStart
                let p = reserveBytes 4
                if isBig then
                    code.[p]     <- byte ((delta >>> 24) &&& 0xFF)
                    code.[p + 1] <- byte ((delta >>> 16) &&& 0xFF)
                    code.[p + 2] <- byte ((delta >>> 8) &&& 0xFF)
                    code.[p + 3] <- byte (delta &&& 0xFF)
                else
                    code.[p]     <- byte (delta &&& 0xFF)
                    code.[p + 1] <- byte ((delta >>> 8) &&& 0xFF)
                    code.[p + 2] <- byte ((delta >>> 16) &&& 0xFF)
                    code.[p + 3] <- byte ((delta >>> 24) &&& 0xFF)
        | None ->
#if !RBT
            eprintfn "[structured-asm] block %d reached without terminator; emitting implicit ret" idx
#endif
            appendBytes forms.Ret |> ignore

    if cursor <> code.Length then
        failwithf "Structured assembly emitted %d bytes, expected %d" cursor code.Length

#if !RBT
    let t2 = sw.ElapsedMilliseconds
    if t2 > 1000L then
        eprintfn "      [emit] blocks=%d branchFold=%dms placement=%dms emitCode=%dms codeSize=%d" func.Blocks.Length t0 (t1-t0) (t2-t1) code.Length
#endif
    // Materialize the independent output map only after final block offsets are known.
    let mutable labelOffsets = Map.empty
    for kv in func.LabelMap do
        labelOffsets <- Map.add kv.Key blockOffsets.[kv.Value] labelOffsets
    let mutable safepoints = Map.empty
    for kv in safepointOffsets do
        safepoints <- Map.add kv.Key kv.Value safepoints
    (code, externals, relocs, labelOffsets, safepoints)

/// Emit a CFG with symbolic relocations and safepoint code offsets in addition to external sites.
let emitWithRelocations
    (backend: IBackend)
    (func: CFunc)
    : byte[] * Masm.ExternalSite list * AotObject.SymbolReloc list * Map<string, int> * Map<int, int> =
    let code, externals, relocs, labels, safepoints = emitCore backend func
    code, List.ofSeq externals, List.ofSeq relocs, labels, safepoints

/// Emit a CFG: code, its out-of-buffer sites (absolute call targets and
/// address slots; write with `JitCompiler.WriteCodeWithSites`), label offsets.
let emitWithSites (backend: IBackend) (func: CFunc) : byte[] * Masm.ExternalSite list * Map<string, int> =
    let code, externals, _, labels, _ = emitCore backend func
    code, List.ofSeq externals, labels

/// Emit a CFG: code, its out-of-buffer sites (absolute call targets and
/// address slots; write with `JitCompiler.WriteCodeWithSites`), label offsets,
/// and safepoint code offsets (`SafepointMark` id -> byte offset in `code`).
let emitWithSitesAndSafepoints
    (backend: IBackend)
    (func: CFunc)
    : byte[] * Masm.ExternalSite list * Map<string, int> * Map<int, int> =
    let code, externals, _, labels, safepoints = emitCore backend func
    code, List.ofSeq externals, labels, safepoints

let emit (backend: IBackend) (func: CFunc) : byte[] =
    let (code, _, _, _, _) = emitCore backend func
    code

// ============================================================================
// Public API
// ============================================================================

/// Compile structured assembly to machine code (single function)
let compile (backend: IBackend) (funcName: string) (body: S) : byte[] =
#if RBT
    let cfg = lowerToCfg funcName Map.empty body
    emit backend cfg
#else
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let cfg = lowerToCfg funcName Map.empty body
    let t0 = sw.ElapsedMilliseconds
    let code = emit backend cfg
    let t1 = sw.ElapsedMilliseconds
    if t1 > 1000L then
        eprintfn "    [asm] %s: blocks=%d lowerCfg=%dms emit=%dms codeSize=%d" funcName cfg.Blocks.Length t0 (t1-t0) code.Length
    code
#endif
