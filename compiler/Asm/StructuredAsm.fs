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
    /// JIT frame spill accesses, encoded only when emitted.
    | SpillLoad of Reg * int
    | SpillStore of int * Reg
    | Goto of string
    | Br of Cond * tLabel:string * fLabel:string
    | Ret
    | LabelBlock of (string * S) list
    | CallSym of string
    | CallLabel of string  // Call internal function by label
    | CallAddr of int64    // Direct call to absolute address
    | MovAddrSlot of Reg * int64  // Fixed-size movabs slot, optionally rewritten to RIP-relative LEA
    | LeaLabel of Reg * string  // Load address of label into register (LEA with RIP-relative)

/// Encode the JIT's RBP-relative spill accesses at the point of emission.
let spillLoadBytes (dst: Reg) (offset: int) =
    if offset >= -128 && offset <= 127 then
        Js.Asm.X64Codec.movRegMemDisp8 dst Reg.RBP (int8 offset)
    else
        Js.Asm.X64Codec.movRegMemDisp32 dst Reg.RBP offset

let spillStoreBytes (offset: int) (src: Reg) =
    if offset >= -128 && offset <= 127 then
        Js.Asm.X64Codec.movMemDisp8Reg Reg.RBP (int8 offset) src
    else
        Js.Asm.X64Codec.movMemDisp32Reg Reg.RBP offset src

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
    | CMovAddrSlot of Reg * int64  // Fixed-size movabs slot, optionally rewritten to RIP-relative LEA
    | CLeaLabel of Reg * int  // LEA reg, [rip + block] (resolved during lowering)

type CTerm =
    | CJmp of int               // Jump to block index
    | CJcc of Cond * t:int * f:int  // Conditional: true block, false block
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
                        System.Array.Copy(part, 0, bytes, pos, part.Length)
                        pos <- pos + part.Length
                    | _ -> failwith "Invalid raw instruction run"
                insns.[written] <- CRaw bytes
        | instr ->
            insns.[written] <- instr
            i <- i + 1
        written <- written + 1
    if written < insns.Count then
        insns.RemoveRange(written, insns.Count - written)
    insns.TrimExcess()

// ============================================================================
// Lowering - AST → CFG
// ============================================================================

type private LowerCtx = {
    FuncName: string
    ModuleFuncs: Map<string, CFunc>  // Module-level functions for CallSym resolution
    Blocks: ResizeArray<CBlock>
    LabelScopes: Stack<Dictionary<string, int>>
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
        | SpillLoad(reg, offset) ->
            appendInstr ctx c (CRaw (spillLoadBytes reg offset))
            running <- false
        | SpillStore(offset, reg) ->
            appendInstr ctx c (CRaw (spillStoreBytes offset reg))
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

        | MovAddrSlot(reg, addr) ->
            appendInstr ctx c (CMovAddrSlot(reg, addr))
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
        // Bodies are addressed by index below; index the group in constant time.
        let items = List.toArray items
        let scope = Dictionary<string, int>(items.Length)
        let created = ResizeArray<int>()
        let isTopLevel = ctx.LabelScopes.Count = 0  // No parent scopes

        for (label, _) in items do
            if scope.ContainsKey(label) then
                failwithf "Duplicate label '%s' in %s" label ctx.FuncName
            let blockIdx =
                match ctx.TopLevelLabels.TryGetValue(label) with
                | true, idx when label.StartsWith("join_K_") ->
                    ctx.PendingForwardJoinLabels.Remove(label) |> ignore
                    idx
                | _ -> newBlock ctx
            scope.[label] <- blockIdx
            created.Add(blockIdx)

            // Record all labels for cross-scope Goto/Br fallback resolution
            ctx.TopLevelLabels.[label] <- blockIdx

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

            // Unterminated bodies fall through only inside nested label scopes.
            // At top level, each label is an independent entrypoint/function.
            if bodyBlock.Term.IsNone then
                if isTopLevel then
                    setTerm ctx bodyCur CRet
                    bodyCur <- newDeadBlock ctx
                    if isLast then
                        continuation <- bodyCur
                elif not isLast then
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
    // Count S tree size for diagnostics
    let mutable sNodeCount = 0
    let mutable sLabelBlockCount = 0
    let mutable sLabelItemCount = 0
    let countStack = Stack<S>()
    countStack.Push(body)
    while countStack.Count > 0 do
        sNodeCount <- sNodeCount + 1
        match countStack.Pop() with
        | Nil | Instr _ | SpillLoad _ | SpillStore _ | Goto _ | Ret | CallSym _ | CallLabel _ | CallAddr _ | MovAddrSlot _ | LeaLabel _ -> ()
        | Br _ -> ()
        | Seq(a, b) -> countStack.Push(a); countStack.Push(b)
        | LabelBlock items ->
            sLabelBlockCount <- sLabelBlockCount + 1
            sLabelItemCount <- sLabelItemCount + items.Length
            for (_, s) in items do countStack.Push(s)
    if sNodeCount > 100000 then
        eprintfn "[lowerToCfg] S tree: %d nodes, %d LabelBlocks, %d label items" sNodeCount sLabelBlockCount sLabelItemCount

    // Pre-allocate based on S tree size (each label item + deadblocks ≈ 2.5 blocks)
    let estimatedBlocks = sLabelItemCount * 3 + 100
    let ctx = {
        FuncName = funcName
        ModuleFuncs = moduleFuncs
        Blocks = ResizeArray<CBlock>(estimatedBlocks)
        LabelScopes = Stack<Dictionary<string, int>>()
        TopLevelLabels = Dictionary<string, int>(sLabelItemCount)
        PendingForwardJoinLabels = HashSet<string>()
    }

    // Create entry block
    let swLower = System.Diagnostics.Stopwatch.StartNew()
    let entry = newBlock ctx
    let cur = lowerStmt ctx body entry
    if sNodeCount > 100000 then
        eprintfn "[lowerToCfg] lowerStmt took %dms for %d blocks" swLower.ElapsedMilliseconds ctx.Blocks.Count

    // Implicit ret if unterminated
    let lastBlock = ctx.Blocks.[cur]
    if lastBlock.Term.IsNone then
        setTerm ctx cur CRet

    if ctx.PendingForwardJoinLabels.Count > 0 then
        let missing = ctx.PendingForwardJoinLabels |> Seq.head
        failwithf "Undefined label '%s' in %s" missing ctx.FuncName

    let labelMap: IReadOnlyDictionary<string, int> = ctx.TopLevelLabels
    { Blocks = ctx.Blocks.ToArray()
      Entry = entry
      LabelMap = labelMap
      PlacementRoots = ctx.TopLevelLabels.Values |> Set.ofSeq }

// ============================================================================
// Passes - Optimization and placement
// ============================================================================

/// P1: Branch folding — single pass with path compression
let private runBranchFolding (func: CFunc) =
    let blocks = func.Blocks
    let n = blocks.Length

    // Resolve target through chains of empty forwarders (path compression)
    // resolved.[i] = ultimate target of block i (if empty forwarder chain), or -1
    let resolved = Array.create n -1  // -1 = not computed

    let rec resolve idx =
        if resolved.[idx] >= 0 then resolved.[idx]
        elif blocks.[idx].Insns.Count = 0 then
            match blocks.[idx].Term with
            | Some (CJmp tgt) ->
                resolved.[idx] <- idx  // Mark in-progress to break cycles
                let r = resolve tgt
                resolved.[idx] <- r
                r
            | Some CRet ->
                resolved.[idx] <- idx
                idx
            | _ ->
                resolved.[idx] <- idx
                idx
        else
            resolved.[idx] <- idx
            idx

    // Resolve all blocks
    for i = 0 to n - 1 do
        resolve i |> ignore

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
        | _ -> ()

/// P2: Block placement and fall-through formation
type private BlockOrder = {
    Order: int[]           // Block indices in emission order
    FallsThrough: bool[]   // FallsThrough.[i] = true if block i falls into i+1
}

let private blockPlacement (func: CFunc) : BlockOrder =
    // Iterative DFS ordering from entry
    let n = func.Blocks.Length
    let visited = Array.zeroCreate<bool> n
    let order = ResizeArray<int>(n)
    let stack = Stack<int>(256)
    // Reusable successor buffer to avoid per-iteration allocation
    let succs = ResizeArray<int>(8)

    let inline processBlock () =
        while stack.Count > 0 do
            let idx = stack.Pop()
            if idx < n && not visited.[idx] then
                visited.[idx] <- true
                order.Add(idx)

                succs.Clear()
                for tgt in func.Blocks.[idx].BlockRefs do
                    succs.Add(tgt)
                succs.Reverse()

                match func.Blocks.[idx].Term with
                | Some (CJmp tgt) -> succs.Add(tgt)
                | Some (CJcc(_, t, f)) ->
                    // Prefer the false arm next so conditional branches can
                    // fall through on the common miss path in test chains.
                    succs.Add(f)
                    succs.Add(t)
                | Some CRet | None -> ()

                // Push in reverse order so first successor is popped first
                for i = succs.Count - 1 downto 0 do
                    stack.Push(succs.[i])

    stack.Push(func.Entry)
    processBlock()

    // Also visit placement roots such as top-level functions that might only be
    // called, not jumped to. Diagnostic labels are intentionally not roots.
    for blockIdx in func.PlacementRoots do
        if blockIdx >= n || not visited.[blockIdx] then
            stack.Push(blockIdx)
            processBlock()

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
            if f = nextBlockIdx then
                fallsThrough.[i] <- true
        | _ -> ()

    { Order = orderArr; FallsThrough = fallsThrough }

/// P3: Jump relaxation (rel8 vs rel32)
[<Struct>]
type private JumpSize = Short | Near

[<Struct>]
type private BranchJumpSizes = {
    Primary: JumpSize
    Secondary: JumpSize
}

let private jumpSizeBytes (backend: IBackend) size =
    match size with
    | Short -> backend.JmpRel8Size
    | Near -> backend.JmpRel32Size

let private jccSizeBytes (backend: IBackend) size =
    match size with
    | Short -> backend.JccRel8Size
    | Near -> backend.JccRel32Size

let private checkedCodeSize size length =
    if length < 0 || size > System.Int32.MaxValue - length then
        failwith "Structured assembly code size overflow"
    size + length

let private instrSize instr =
    match instr with
    | CRaw bytes -> bytes.Length
    | CCallSym _ -> 1
    | CCallLabel _ -> 5
    | CCallAddr _ -> 12
    | CMovAddrSlot _ -> 10
    | CLeaLabel _ -> 7

let private blockInsnSize (block: CBlock) =
    let mutable size = 0
    for instr in block.Insns do
        size <- checkedCodeSize size (instrSize instr)
    size

let private getJumpSizes (sizes: BranchJumpSizes[]) blockIdx =
    sizes.[blockIdx]

let private setJumpSizes (sizes: BranchJumpSizes[]) blockIdx next =
    if sizes.[blockIdx] <> next then
        sizes.[blockIdx] <- next
        true
    else
        false

let private rel8Fits offset =
    offset >= -128 && offset <= 127

let private computeBlockOffsets
    (backend: IBackend)
    (retSize: int)
    (func: CFunc)
    (ordering: BlockOrder)
    (sizes: BranchJumpSizes[])
    (bodySizes: int[])
    (condSizes: int[])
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
            | Some CRet -> retSize
            | Some (CJmp tgt) ->
                if ordering.FallsThrough.[i] && Some tgt = nextBlock then 0
                else jumpSizeBytes backend j.Primary
            | Some (CJcc(_, _, f)) ->
                let useFallThrough = ordering.FallsThrough.[i] && Some f = nextBlock
                let falseJumpSize = if useFallThrough then 0 else jumpSizeBytes backend j.Secondary
                checkedCodeSize (checkedCodeSize condSizes.[idx] (jccSizeBytes backend j.Primary)) falseJumpSize
            | None -> retSize
        pos <- checkedCodeSize pos termSize
    blockOffsets, pos

let private jumpRelaxation (backend: IBackend) (retSize: int) (func: CFunc) (ordering: BlockOrder) (bodySizes: int[]) (condSizes: int[]) =
    let sizes = Array.create func.Blocks.Length { Primary = Near; Secondary = Near }

    let mutable changed = true
    let mutable pass = 0
    while changed && pass < 20 do
        pass <- pass + 1
        changed <- false
        let blockOffsets, _ = computeBlockOffsets backend retSize func ordering sizes bodySizes condSizes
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
                    let targetOffset = blockOffsets.[tgt]
                    let shortOffset = targetOffset - (termStart + backend.JmpRel8Size)
                    let primary = if rel8Fits shortOffset then Short else Near
                    if setJumpSizes sizes idx { Primary = primary; Secondary = Near } then
                        changed <- true
            | Some (CJcc(_, t, f)) ->
                let jccStart = checkedCodeSize termStart condSizes.[idx]
                let trueTarget = blockOffsets.[t]
                let trueShortOffset = trueTarget - (jccStart + backend.JccRel8Size)
                let primary = if rel8Fits trueShortOffset then Short else Near
                let useFallThrough = ordering.FallsThrough.[i] && Some f = nextBlock
                let secondary =
                    if useFallThrough then Near
                    else
                        let falseJmpStart = jccStart + jccSizeBytes backend primary
                        let falseTarget = blockOffsets.[f]
                        let falseShortOffset = falseTarget - (falseJmpStart + backend.JmpRel8Size)
                        if rel8Fits falseShortOffset then Short else Near
                if setJumpSizes sizes idx { Primary = primary; Secondary = secondary } then
                    changed <- true
            | _ -> ()
    sizes

// ============================================================================
// Emitter - CFG → bytes using X64 encoder
// ============================================================================

type private AddrCallPatch = {
    Pos: int          // Position in code buffer (after E8 opcode)
    TargetAddr: int64 // Absolute target address
    TargetReg: Reg option
}

/// Address patch to be applied after loading code
type AddrPatchKind =
    | Rel32Operand
    | CallRaxSlot
    | MovRegSlot of Reg

type AddrPatch = {
    Offset: int      // Offset in code where to patch
    Target: int64    // Absolute target address
    Kind: AddrPatchKind
}

let emitWithAddrPatches (backend: IBackend) (func: CFunc) : byte[] * AddrPatch list * Map<string, int> =
    // Run optimization passes
    let sw = System.Diagnostics.Stopwatch.StartNew()
    runBranchFolding func
    let t0 = sw.ElapsedMilliseconds
    let retBytes = backend.EncodeRet()
    let ordering = blockPlacement func
    // The instructions and condition tests do not change during relaxation.
    // Encode/size each block once instead of rescanning it on every pass.
    let bodySizes = Array.zeroCreate<int> func.Blocks.Length
    let condSizes = Array.zeroCreate<int> func.Blocks.Length
    for idx in ordering.Order do
        let block = func.Blocks.[idx]
        bodySizes.[idx] <- blockInsnSize block
        match block.Term with
        | Some (CJcc(cond, _, _)) -> condSizes.[idx] <- (backend.EncodeCondTest cond).Length
        | _ -> ()
    let jumpSizes = jumpRelaxation backend retBytes.Length func ordering bodySizes condSizes
    let blockOffsets, estimatedCodeSize =
        computeBlockOffsets backend retBytes.Length func ordering jumpSizes bodySizes condSizes
    let addrPatches = ResizeArray<AddrCallPatch>()

    let t1 = sw.ElapsedMilliseconds
    let code = Array.zeroCreate<byte> estimatedCodeSize
    let mutable cursor = 0
    let reserveBytes length =
        let next = checkedCodeSize cursor length
        if next > code.Length then
            failwithf "Structured assembly emitted beyond sized buffer of %d bytes" code.Length
        let pos = cursor
        cursor <- next
        pos
    let appendByte value =
        code.[reserveBytes 1] <- value
    let appendBytes (bytes: byte[]) =
        let pos = reserveBytes bytes.Length
        System.Array.Copy(bytes, 0, code, pos, bytes.Length)
    let appendSizedBytes size (bytes: byte[]) =
        if bytes.Length <> size then
            failwithf "Structured assembly encoding length %d differs from sized length %d" bytes.Length size
        appendBytes bytes

    // Internal targets already have their final offsets. Patch each operand
    // immediately after emitting its placeholder instead of retaining fixups.
    let patchRel32 pos targetOffset =
        let offset = targetOffset - (pos + 4)
        code.[pos] <- byte offset
        code.[pos + 1] <- byte (offset >>> 8)
        code.[pos + 2] <- byte (offset >>> 16)
        code.[pos + 3] <- byte (offset >>> 24)
    let patchCall pos target =
        let targetOffset = blockOffsets.[target]
        if targetOffset < 0 then failwithf "Call/LEA to unreachable block %d" target
        patchRel32 pos targetOffset
    let patchJump pos target isRel32 =
        let targetOffset = blockOffsets.[target]
        if targetOffset < 0 then failwithf "Jump to unreachable block %d" target
        if isRel32 then
            patchRel32 pos targetOffset
        else
            let offset = targetOffset - (pos + 1)
            if not (rel8Fits offset) then failwith "Jump too far for rel8"
            code.[pos] <- byte offset

    // Emit blocks in optimized order
    for i = 0 to ordering.Order.Length - 1 do
        let idx = ordering.Order.[i]
        if cursor <> blockOffsets.[idx] then
            failwithf "Structured assembly block %d starts at %d, expected %d" idx cursor blockOffsets.[idx]
        let block = func.Blocks.[idx]

        // Emit instructions
        for instr in block.Insns do
            match instr with
            | CRaw bytes -> appendBytes bytes
            | CCallSym name ->
                // TODO: Resolve symbol and emit call rel32
                // For now, just emit nop
                appendByte 0x90uy
            | CCallLabel blockIdx ->
                appendByte 0xE8uy  // call opcode
                let patchPos = reserveBytes 4
                patchCall patchPos blockIdx
            | CCallAddr addr ->
                // Fixed-size call slot. The writer rewrites this to
                // LEA RAX,[RIP+disp32]; CALL RAX; NOP*3 when the target is
                // near, preserving the old RAX=target convention without a
                // relocatable movabs immediate. Far process-local targets keep
                // the movabs form and are handled by the external patch path.
                let patchPos = cursor
                appendSizedBytes 10 (X64.movImm64 Reg.RAX (uint64 addr))
                appendSizedBytes 2 (X64.callReg Reg.RAX)
                addrPatches.Add({ Pos = patchPos; TargetAddr = addr; TargetReg = None })
            | CMovAddrSlot(reg, addr) ->
                let patchPos = cursor
                appendSizedBytes 10 (X64.movImm64 reg (uint64 addr))
                addrPatches.Add({ Pos = patchPos; TargetAddr = addr; TargetReg = Some reg })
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
                appendByte rex
                appendByte 0x8Duy  // LEA opcode
                appendByte modRM
                let patchPos = reserveBytes 4
                patchCall patchPos blockIdx

        // Emit terminator
        let canFallThrough = i < ordering.Order.Length - 1
        let nextBlock = if canFallThrough then Some ordering.Order.[i + 1] else None

        match block.Term with
        | Some CRet ->
            appendBytes retBytes

        | Some (CJmp tgt) ->
            // Skip jump if falling through to target
            if ordering.FallsThrough.[i] && Some tgt = nextBlock then
                () // Fall through, no jump needed
            else
                match (getJumpSizes jumpSizes idx).Primary with
                | Short ->
                    let patchPos = checkedCodeSize cursor 1  // After EB opcode
                    appendSizedBytes backend.JmpRel8Size (backend.EncodeJmpRel8 0y)
                    patchJump patchPos tgt false
                | Near ->
                    let patchPos = checkedCodeSize cursor 1  // After E9 opcode
                    appendSizedBytes backend.JmpRel32Size (backend.EncodeJmpRel32 0)
                    patchJump patchPos tgt true

        | Some (CJcc(cond, t, f)) ->
            // Check if we can use fall-through for false branch
            let useFallThrough = ordering.FallsThrough.[i] && Some f = nextBlock
            let sizes = getJumpSizes jumpSizes idx

            // Emit condition test
            appendBytes (backend.EncodeCondTest cond)

            // Emit conditional jump to true branch
            match sizes.Primary with
            | Short ->
                let condPatchPos = checkedCodeSize cursor 1  // After 7x opcode
                appendSizedBytes backend.JccRel8Size (backend.EncodeJccRel8 cond 0y)
                patchJump condPatchPos t false
            | Near ->
                let condPatchPos = checkedCodeSize cursor 2  // After 0F 8x opcodes
                appendSizedBytes backend.JccRel32Size (backend.EncodeJccRel32 cond 0)
                patchJump condPatchPos t true

            // Emit unconditional jump to false branch (unless falling through)
            if not useFallThrough then
                match sizes.Secondary with
                | Short ->
                    let uncondPatchPos = checkedCodeSize cursor 1
                    appendSizedBytes backend.JmpRel8Size (backend.EncodeJmpRel8 0y)
                    patchJump uncondPatchPos f false
                | Near ->
                    let uncondPatchPos = checkedCodeSize cursor 1
                    appendSizedBytes backend.JmpRel32Size (backend.EncodeJmpRel32 0)
                    patchJump uncondPatchPos f true

        | None ->
            eprintfn "[structured-asm] block %d reached without terminator; emitting implicit ret" idx
            appendBytes retBytes

    if cursor <> code.Length then
        failwithf "Structured assembly emitted %d bytes, expected %d" cursor code.Length

    // Return code and address patches
    let t2 = sw.ElapsedMilliseconds
    if t2 > 1000L then
        eprintfn "      [emit] blocks=%d branchFold=%dms placement=%dms emitCode=%dms codeSize=%d" func.Blocks.Length t0 (t1-t0) (t2-t1) code.Length
    let resultPatches =
        addrPatches
        |> Seq.map (fun p ->
            match p.TargetReg with
            | Some reg -> { Offset = p.Pos; Target = p.TargetAddr; Kind = MovRegSlot reg }
            | None -> { Offset = p.Pos; Target = p.TargetAddr; Kind = CallRaxSlot })
        |> List.ofSeq
    // Materialize the independent output map only after final block offsets are known.
    let labelOffsets =
        func.LabelMap
        |> Seq.map (fun kv -> kv.Key, blockOffsets.[kv.Value])
        |> Map.ofSeq
    (code, resultPatches, labelOffsets)

let emit (backend: IBackend) (func: CFunc) : byte[] =
    let (code, _, _) = emitWithAddrPatches backend func
    code


// ============================================================================
// Public API
// ============================================================================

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
