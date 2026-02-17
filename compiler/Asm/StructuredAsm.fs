/// Structured assembly - proper port of dinah-dart design
/// AST → CFG → Passes → Emit
/// Use for hand-written intrinsics/GC, not JIT code generation
module Js.Asm.StructuredAsm

open System.Collections.Generic
open Js.Asm.Encoding
open Js.Asm.BackendInterface

// ============================================================================
// AST - High-level structured assembly
// ============================================================================

/// Assembly statement
type S =
    | Nil
    | Seq of S * S
    | Instr of byte[]
    | Goto of string
    | Br of Cond * tLabel:string * fLabel:string
    | Ret
    | LabelBlock of (string * S) list
    | CallSym of string
    | CallLabel of string  // Call internal function by label
    | CallAddr of int64    // Direct call to absolute address (uses rel32)
    | LeaLabel of Reg * string  // Load address of label into register (LEA with RIP-relative)

/// Helper: sequence statements, dropping Nil
let rec seqList (stmts: S list) : S =
    match stmts with
    | [] -> Nil
    | [s] -> s
    | s :: rest ->
        match s with
        | Nil -> seqList rest
        | _ ->
            match seqList rest with
            | Nil -> s
            | rest' -> Seq(s, rest')

// ============================================================================
// CFG IR - Control flow graph
// ============================================================================

type CInstr =
    | CRaw of byte[]
    | CCallSym of string
    | CCallLabel of int     // Call internal function by block index (resolved during lowering)
    | CCallAddr of int64    // Direct call to absolute address
    | CLeaLabel of Reg * int  // LEA reg, [rip + block] (resolved during lowering)

type CTerm =
    | CJmp of int               // Jump to block index
    | CJcc of Cond * t:int * f:int  // Conditional: true block, false block
    | CRet

type CBlock = {
    Insns: ResizeArray<CInstr>
    mutable Term: CTerm option
}

type CFunc = {
    Blocks: CBlock[]
    Entry: int
    LabelMap: Map<string, int>  // Top-level label name -> block index
}

// ============================================================================
// Lowering - AST → CFG
// ============================================================================

type private LowerCtx = {
    FuncName: string
    ModuleFuncs: Map<string, CFunc>  // Module-level functions for CallSym resolution
    Blocks: ResizeArray<CBlock>
    LabelScopes: Stack<Dictionary<string, int>>
    mutable TopLevelLabels: Map<string, int>  // Top-level labels for function calls
    PendingForwardJoinLabels: HashSet<string>
}

let private newBlock (ctx: LowerCtx) =
    let idx = ctx.Blocks.Count
    ctx.Blocks.Add({ Insns = ResizeArray(); Term = None })
    idx

let private newDeadBlock (ctx: LowerCtx) = newBlock ctx

let private appendInstr (ctx: LowerCtx) (blockIdx: int) (instr: CInstr) =
    let block = ctx.Blocks.[blockIdx]
    if block.Term.IsSome then
        failwithf "Cannot emit after block terminated in %s" ctx.FuncName
    block.Insns.Add(instr)

let private setTerm (ctx: LowerCtx) (blockIdx: int) (term: CTerm) =
    let block = ctx.Blocks.[blockIdx]
    if block.Term.IsSome then
        failwithf "Block already terminated in %s" ctx.FuncName
    block.Term <- Some term

let private resolveLabel (ctx: LowerCtx) (name: string) : int =
    // Walk scope stack from innermost to outermost, take first (innermost) match
    let mutable result = None
    for scope in ctx.LabelScopes do
        if result.IsNone then
            match scope.TryGetValue(name) with
            | true, idx ->
                result <- Some idx
            | false, _ -> ()
    match result with
    | Some idx -> idx
    | None ->
        // Fallback: check global labels (for cross-scope jumps like exception handlers)
        match ctx.TopLevelLabels.TryFind(name) with
        | Some idx -> idx
        | None when name.StartsWith("join_K_") ->
            // Forward-reference support for generated labels that may be emitted
            // before their defining LabelBlock.
            let idx = newBlock ctx
            ctx.TopLevelLabels <- ctx.TopLevelLabels |> Map.add name idx
            ctx.PendingForwardJoinLabels.Add(name) |> ignore
            idx
        | None -> failwithf "Undefined label '%s' in %s" name ctx.FuncName

let rec private lowerStmt (ctx: LowerCtx) (stmt: S) (cur: int) : int =
    // Flatten right-nested Seq chains iteratively to avoid stack overflow
    let mutable s = stmt
    let mutable c = cur
    let mutable running = true
    while running do
        match s with
        | Nil -> running <- false

        | Seq(left, right) ->
            c <- lowerStmt ctx left c
            s <- right  // continue loop with right (tail position)

        | Instr bytes ->
            appendInstr ctx c (CRaw bytes)
            running <- false

        | CallSym name ->
            if not (ctx.ModuleFuncs.ContainsKey(name)) then
                failwithf "Undefined CallSym '%s' in %s" name ctx.FuncName
            appendInstr ctx c (CCallSym name)
            running <- false

        | CallLabel label ->
            let blockIdx = resolveLabel ctx label
            appendInstr ctx c (CCallLabel blockIdx)
            running <- false

        | CallAddr addr ->
            appendInstr ctx c (CCallAddr addr)
            running <- false

        | LeaLabel(reg, label) ->
            let blockIdx = resolveLabel ctx label
            appendInstr ctx c (CLeaLabel(reg, blockIdx))
            running <- false

        | Ret ->
            setTerm ctx c CRet
            c <- newDeadBlock ctx
            running <- false

        | Goto label ->
            let tgt = resolveLabel ctx label
            setTerm ctx c (CJmp tgt)
            c <- newDeadBlock ctx
            running <- false

        | Br(cond, tLabel, fLabel) ->
            let t = resolveLabel ctx tLabel
            let f = resolveLabel ctx fLabel
            setTerm ctx c (CJcc(cond, t, f))
            c <- newDeadBlock ctx
            running <- false

        | LabelBlock items ->
            c <- lowerLabelBlock ctx items c
            running <- false
    c

and private lowerLabelBlock (ctx: LowerCtx) (items: (string * S) list) (cur: int) : int =
    if items.IsEmpty then cur
    else
        // Create scope and pre-allocate blocks (letrec)
        let scope = Dictionary<string, int>()
        let created = ResizeArray<int>()
        let isTopLevel = ctx.LabelScopes.Count = 0  // No parent scopes

        for (label, _) in items do
            if scope.ContainsKey(label) then
                failwithf "Duplicate label '%s' in %s" label ctx.FuncName
            let blockIdx =
                match ctx.TopLevelLabels.TryFind(label) with
                | Some idx when label.StartsWith("join_K_") ->
                    ctx.PendingForwardJoinLabels.Remove(label) |> ignore
                    idx
                | _ -> newBlock ctx
            scope.[label] <- blockIdx
            created.Add(blockIdx)

            // Record all labels for cross-scope Goto/Br fallback resolution
            ctx.TopLevelLabels <- ctx.TopLevelLabels |> Map.add label blockIdx

        // Push scope
        ctx.LabelScopes.Push(scope)

        // If current block not terminated, jump to entry (first label)
        let block = ctx.Blocks.[cur]
        if block.Term.IsNone then
            setTerm ctx cur (CJmp created.[0])
        let mutable continuation = newDeadBlock ctx

        // Lower each label body
        for i = 0 to items.Length - 1 do
            let (label, body) = items.[i]
            let blockIdx = scope.[label]
            let mutable bodyCur = lowerStmt ctx body blockIdx
            let bodyBlock = ctx.Blocks.[bodyCur]
            let isLast = i = items.Length - 1

            // Unterminated bodies fall through
            if bodyBlock.Term.IsNone then
                if not isLast then
                    // Fall through to next label
                    setTerm ctx bodyCur (CJmp created.[i + 1])
                    bodyCur <- newDeadBlock ctx
                else
                    // Last body: continuation falls through to caller
                    continuation <- bodyCur
            elif isLast then
                continuation <- newDeadBlock ctx

        // Pop scope
        ctx.LabelScopes.Pop() |> ignore
        continuation

let lowerToCfg (funcName: string) (moduleFuncs: Map<string, CFunc>) (body: S) : CFunc =
    let ctx = {
        FuncName = funcName
        ModuleFuncs = moduleFuncs
        Blocks = ResizeArray<CBlock>()
        LabelScopes = Stack<Dictionary<string, int>>()
        TopLevelLabels = Map.empty
        PendingForwardJoinLabels = HashSet<string>()
    }

    // Create entry block
    let entry = newBlock ctx
    let cur = lowerStmt ctx body entry

    // Implicit ret if unterminated
    let lastBlock = ctx.Blocks.[cur]
    if lastBlock.Term.IsNone then
        setTerm ctx cur CRet

    if ctx.PendingForwardJoinLabels.Count > 0 then
        let missing = ctx.PendingForwardJoinLabels |> Seq.head
        failwithf "Undefined label '%s' in %s" missing ctx.FuncName

    { Blocks = ctx.Blocks.ToArray(); Entry = entry; LabelMap = ctx.TopLevelLabels }

// ============================================================================
// Passes - Optimization and placement
// ============================================================================

/// P1: Branch folding (iterate to fixpoint)
let private branchFolding (func: CFunc) : bool =
    let mutable changed = false
    let blocks = func.Blocks

    // Build predecessor map
    let preds = Array.create blocks.Length []
    for i = 0 to blocks.Length - 1 do
        match blocks.[i].Term with
        | Some (CJmp tgt) ->
            preds.[tgt] <- i :: preds.[tgt]
        | Some (CJcc(_, t, f)) ->
            preds.[t] <- i :: preds.[t]
            preds.[f] <- i :: preds.[f]
        | _ -> ()

    // Helper: is block an empty forwarder? (no insns, just CJmp)
    let isEmptyForwarder idx =
        blocks.[idx].Insns.Count = 0 &&
        match blocks.[idx].Term with
        | Some (CJmp _) -> true
        | _ -> false

    // Helper: is block just a ret? (no insns, CRet)
    let isJustRet idx =
        blocks.[idx].Insns.Count = 0 &&
        match blocks.[idx].Term with
        | Some CRet -> true
        | _ -> false

    // Helper: redirect block's term to new target
    let redirect fromIdx oldTgt newTgt =
        let block = blocks.[fromIdx]
        match block.Term with
        | Some (CJmp tgt) when tgt = oldTgt ->
            block.Term <- Some (CJmp newTgt)
            changed <- true
        | Some (CJcc(cond, t, f)) ->
            let newT = if t = oldTgt then newTgt else t
            let newF = if f = oldTgt then newTgt else f
            if newT <> t || newF <> f then
                block.Term <- Some (CJcc(cond, newT, newF))
                changed <- true
        | _ -> ()

    // 1. Remove empty forwarders: [] ; CJmp(T) => redirect preds to T
    for idx = 0 to blocks.Length - 1 do
        if isEmptyForwarder idx then
            match blocks.[idx].Term with
            | Some (CJmp target) ->
                for predIdx in preds.[idx] do
                    redirect predIdx idx target
            | _ -> ()

    // 2. Jump-to-ret: [...] CJmp(B) where B is just CRet => replace with CRet
    for idx = 0 to blocks.Length - 1 do
        match blocks.[idx].Term with
        | Some (CJmp target) when isJustRet target ->
            blocks.[idx].Term <- Some CRet
            changed <- true
        | _ -> ()

    // 3. Ret back-propagation: if B is just CRet, propagate to preds
    for idx = 0 to blocks.Length - 1 do
        if isJustRet idx then
            for predIdx in preds.[idx] do
                match blocks.[predIdx].Term with
                | Some (CJmp tgt) when tgt = idx ->
                    blocks.[predIdx].Term <- Some CRet
                    changed <- true
                | Some (CJcc(cond, t, f)) ->
                    // If both arms go to ret, replace with ret
                    if (t = idx || isJustRet t) && (f = idx || isJustRet f) then
                        blocks.[predIdx].Term <- Some CRet
                        changed <- true
                | _ -> ()

    // 4. Chain jump→jump: A→B and B→C => A→C
    for idx = 0 to blocks.Length - 1 do
        match blocks.[idx].Term with
        | Some (CJmp target) ->
            if isEmptyForwarder target then
                match blocks.[target].Term with
                | Some (CJmp finalTarget) ->
                    blocks.[idx].Term <- Some (CJmp finalTarget)
                    changed <- true
                | _ -> ()
        | Some (CJcc(cond, t, f)) ->
            let newT =
                if isEmptyForwarder t then
                    match blocks.[t].Term with
                    | Some (CJmp finalT) -> finalT
                    | _ -> t
                else t
            let newF =
                if isEmptyForwarder f then
                    match blocks.[f].Term with
                    | Some (CJmp finalF) -> finalF
                    | _ -> f
                else f
            if newT <> t || newF <> f then
                blocks.[idx].Term <- Some (CJcc(cond, newT, newF))
                changed <- true
        | _ -> ()

    changed

/// Run branch folding to fixpoint
let private runBranchFolding (func: CFunc) =
    let mutable iterations = 0
    let mutable keepGoing = true
    while keepGoing && iterations < 100 do
        keepGoing <- branchFolding func
        iterations <- iterations + 1

/// P2: Block placement and fall-through formation
type private BlockOrder = {
    Order: int[]           // Block indices in emission order
    FallsThrough: bool[]   // FallsThrough.[i] = true if block i falls into i+1
}

let private blockPlacement (func: CFunc) : BlockOrder =
    // Simple DFS ordering from entry
    let visited = HashSet<int>()
    let order = ResizeArray<int>()

    let rec visit idx =
        if not (visited.Contains(idx)) && idx < func.Blocks.Length then
            visited.Add(idx) |> ignore
            order.Add(idx)

            // Call/LEA targets are code references that must be emitted even if
            // they are not reachable via CFG jump edges.
            for insn in func.Blocks.[idx].Insns do
                match insn with
                | CCallLabel tgt | CLeaLabel(_, tgt) -> visit tgt
                | _ -> ()

            match func.Blocks.[idx].Term with
            | Some (CJmp tgt) -> visit tgt
            | Some (CJcc(_, t, f)) ->
                // Visit true branch first (hot path)
                visit t
                visit f
            | Some CRet | None -> ()

    // Visit from entry point
    visit func.Entry

    // Also visit all top-level labels (functions) that might only be called, not jumped to
    for (KeyValue(label, blockIdx)) in func.LabelMap do
        visit blockIdx

    // Mark fall-through opportunities
    let orderArr = order.ToArray()
    let fallsThrough = Array.create orderArr.Length false

    for i = 0 to orderArr.Length - 2 do
        let blockIdx = orderArr.[i]
        let nextBlockIdx = orderArr.[i + 1]

        match func.Blocks.[blockIdx].Term with
        | Some (CJmp tgt) when tgt = nextBlockIdx ->
            // Jump to next block => can eliminate jump
            fallsThrough.[i] <- true
        | Some (CJcc(_, t, f)) ->
            // TODO: Prefer false branch as fall-through, invert condition if needed
            if f = nextBlockIdx then
                fallsThrough.[i] <- true
        | _ -> ()

    { Order = orderArr; FallsThrough = fallsThrough }

/// P3: Jump relaxation (rel8 vs rel32)
type private JumpSize = Short | Near

let private jumpRelaxation (func: CFunc) (ordering: BlockOrder) : Map<int, JumpSize> =
    // For now, use Near (rel32) for all jumps
    // TODO: Compute actual distances and use Short (rel8) when possible
    // This requires iterating to fixpoint as sizes affect offsets

    let jumpSizes = Dictionary<int, JumpSize>()
    for i = 0 to ordering.Order.Length - 1 do
        let blockIdx = ordering.Order.[i]
        match func.Blocks.[blockIdx].Term with
        | Some (CJmp _) -> jumpSizes.[blockIdx] <- Near
        | Some (CJcc _) -> jumpSizes.[blockIdx] <- Near
        | _ -> ()

    jumpSizes |> Seq.map (fun kvp -> kvp.Key, kvp.Value) |> Map.ofSeq

// ============================================================================
// Emitter - CFG → bytes using X64 encoder
// ============================================================================

type private JumpPatch = {
    Pos: int      // Position in code buffer
    Target: int   // Target block index
    IsRel32: bool // true = rel32, false = rel8
}

type private CallPatch = {
    Pos: int          // Position in code buffer (after E8 opcode)
    TargetBlock: int  // Target block index (resolved during lowering)
}

type private AddrCallPatch = {
    Pos: int          // Position in code buffer (after E8 opcode)
    TargetAddr: int64 // Absolute target address
}

/// Address patch to be applied after loading code
type AddrPatch = {
    Offset: int      // Offset in code where to patch
    Target: int64    // Absolute target address
}

let emitWithAddrPatches (backend: IBackend) (func: CFunc) : byte[] * AddrPatch list * Map<string, int> =
    // Run optimization passes
    let sw = System.Diagnostics.Stopwatch.StartNew()
    runBranchFolding func
    let t0 = sw.ElapsedMilliseconds
    let ordering = blockPlacement func
    let t1 = sw.ElapsedMilliseconds
    let jumpSizes = jumpRelaxation func ordering

    let code = ResizeArray<byte>()
    let blockOffsets = Array.create func.Blocks.Length -1
    let jumpPatches = ResizeArray<JumpPatch>()
    let callPatches = ResizeArray<CallPatch>()
    let addrPatches = ResizeArray<AddrCallPatch>()

    // Emit blocks in optimized order
    for i = 0 to ordering.Order.Length - 1 do
        let idx = ordering.Order.[i]
        blockOffsets.[idx] <- code.Count
        let block = func.Blocks.[idx]

        // Emit instructions
        for instr in block.Insns do
            match instr with
            | CRaw bytes -> code.AddRange(bytes)
            | CCallSym name ->
                // TODO: Resolve symbol and emit call rel32
                // For now, just emit nop
                code.AddRange(X64.nop())
            | CCallLabel blockIdx ->
                // Emit call rel32 with placeholder - will patch later
                code.Add(0xE8uy)  // call opcode
                let patchPos = code.Count
                callPatches.Add({ Pos = patchPos; TargetBlock = blockIdx })
                code.AddRange([| 0uy; 0uy; 0uy; 0uy |])  // Placeholder offset
            | CCallAddr addr ->
                // Use indirect call to avoid patching: mov rax, imm64; call rax
                // This is larger but doesn't require post-load patching
                code.Add(0x48uy)  // REX.W
                code.Add(0xB8uy)  // mov rax, imm64
                let addrBytes = System.BitConverter.GetBytes(addr)
                code.AddRange(addrBytes)
                code.Add(0xFFuy)  // call r/m64
                code.Add(0xD0uy)  // ModRM: call rax
            | CLeaLabel(reg, blockIdx) ->
                // LEA reg, [RIP + disp32]
                // Encoding: REX.W + 8D /r (ModRM with RIP-relative)
                // REX.W = 0x48 (or 0x4C for R8-R15)
                let (rex, regBits) =
                    match reg with
                    | Reg.RAX -> (0x48uy, 0uy)
                    | Reg.RCX -> (0x48uy, 1uy)
                    | Reg.RDX -> (0x48uy, 2uy)
                    | Reg.RBX -> (0x48uy, 3uy)
                    | Reg.RSP -> (0x48uy, 4uy)
                    | Reg.RBP -> (0x48uy, 5uy)
                    | Reg.RSI -> (0x48uy, 6uy)
                    | Reg.RDI -> (0x48uy, 7uy)
                    | Reg.R8 -> (0x4Cuy, 0uy)
                    | Reg.R9 -> (0x4Cuy, 1uy)
                    | Reg.R10 -> (0x4Cuy, 2uy)
                    | Reg.R11 -> (0x4Cuy, 3uy)
                    | Reg.R12 -> (0x4Cuy, 4uy)
                    | Reg.R13 -> (0x4Cuy, 5uy)
                    | Reg.R14 -> (0x4Cuy, 6uy)
                    | Reg.R15 -> (0x4Cuy, 7uy)
                // ModRM: mod=00, reg=regBits, rm=101 (RIP-relative)
                let modRM = (regBits <<< 3) ||| 0b101uy
                code.Add(rex)
                code.Add(0x8Duy)  // LEA opcode
                code.Add(modRM)
                // disp32 placeholder - add to call patches (same mechanism)
                let patchPos = code.Count
                callPatches.Add({ Pos = patchPos; TargetBlock = blockIdx })
                code.AddRange([| 0uy; 0uy; 0uy; 0uy |])  // Placeholder offset

        // Emit terminator
        let canFallThrough = i < ordering.Order.Length - 1
        let nextBlock = if canFallThrough then Some ordering.Order.[i + 1] else None

        match block.Term with
        | Some CRet ->
            code.AddRange(backend.EncodeRet())

        | Some (CJmp tgt) ->
            // Skip jump if falling through to target
            if ordering.FallsThrough.[i] && Some tgt = nextBlock then
                () // Fall through, no jump needed
            else
                // Emit jump - will be patched later
                let patchPos = code.Count + 1  // After 0xE9 opcode
                jumpPatches.Add({ Pos = patchPos; Target = tgt; IsRel32 = true })
                code.AddRange(backend.EncodeJmpRel32 0)

        | Some (CJcc(cond, t, f)) ->
            // Check if we can use fall-through for false branch
            let useFallThrough = ordering.FallsThrough.[i] && Some f = nextBlock

            // Emit condition test
            code.AddRange(backend.EncodeCondTest cond)

            // Emit conditional jump to true branch - will be patched later
            let condPatchPos = code.Count + 2  // After 0F 8x opcodes
            jumpPatches.Add({ Pos = condPatchPos; Target = t; IsRel32 = true })
            code.AddRange(backend.EncodeJccRel32 cond 0)

            // Emit unconditional jump to false branch (unless falling through)
            if not useFallThrough then
                let uncondPatchPos = code.Count + 1
                jumpPatches.Add({ Pos = uncondPatchPos; Target = f; IsRel32 = true })
                code.AddRange(backend.EncodeJmpRel32 0)

        | None ->
            failwithf "Reachable block %d has no terminator" idx

    // Patch all jumps
    for patch in jumpPatches do
        let targetOffset = blockOffsets.[patch.Target]
        if targetOffset < 0 then
            failwithf "Jump to unreachable block %d" patch.Target

        if patch.IsRel32 then
            // rel32: offset from end of instruction (patch.Pos + 4)
            let offset = targetOffset - (patch.Pos + 4)
            code.[patch.Pos] <- byte offset
            code.[patch.Pos + 1] <- byte (offset >>> 8)
            code.[patch.Pos + 2] <- byte (offset >>> 16)
            code.[patch.Pos + 3] <- byte (offset >>> 24)
        else
            // rel8: offset from end of instruction (patch.Pos + 1)
            let offset = targetOffset - (patch.Pos + 1)
            if offset < -128 || offset > 127 then
                failwith "Jump too far for rel8"
            code.[patch.Pos] <- byte offset

    // Patch calls and LEA labels (block indices resolved during lowering)
    for patch in callPatches do
        let targetOffset = blockOffsets.[patch.TargetBlock]
        if targetOffset < 0 then failwithf "Call/LEA to unreachable block %d" patch.TargetBlock
        let offset = targetOffset - (patch.Pos + 4)
        code.[patch.Pos] <- byte offset
        code.[patch.Pos + 1] <- byte (offset >>> 8)
        code.[patch.Pos + 2] <- byte (offset >>> 16)
        code.[patch.Pos + 3] <- byte (offset >>> 24)

    // Return code and address patches
    let t2 = sw.ElapsedMilliseconds
    if t2 > 1000L then
        eprintfn "      [emit] blocks=%d branchFold=%dms placement=%dms emitCode=%dms codeSize=%d" func.Blocks.Length t0 (t1-t0) (t2-t1) code.Count
    let resultPatches = addrPatches |> Seq.map (fun p -> { Offset = p.Pos; Target = p.TargetAddr }) |> List.ofSeq
    // Build label → byte-offset map from func.LabelMap and blockOffsets
    let labelOffsets =
        func.LabelMap
        |> Map.map (fun _ blockIdx -> blockOffsets.[blockIdx])
    (code.ToArray(), resultPatches, labelOffsets)

let emit (backend: IBackend) (func: CFunc) : byte[] =
    let (code, _, _) = emitWithAddrPatches backend func
    code


// ============================================================================
// Public API
// ============================================================================

/// Compile structured assembly to machine code (single function)
/// Returns (code bytes, list of address patches)
let compileWithPatches (backend: IBackend) (funcName: string) (body: S) : byte[] * AddrPatch list =
    let cfg = lowerToCfg funcName Map.empty body
    let (code, patches, _) = emitWithAddrPatches backend cfg
    (code, patches)

/// Compile structured assembly to machine code (single function)
let compile (backend: IBackend) (funcName: string) (body: S) : byte[] =
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let cfg = lowerToCfg funcName Map.empty body
    let t0 = sw.ElapsedMilliseconds
    let code = emit backend cfg
    let t1 = sw.ElapsedMilliseconds
    if t1 > 1000L then
        eprintfn "    [asm] %s: blocks=%d lowerCfg=%dms emit=%dms codeSize=%d" funcName cfg.Blocks.Length t0 (t1-t0) code.Length
    code
