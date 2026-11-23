/// Bounded, direct x64 baseline emitter for validated Wasm.
///
/// This is deliberately a small, self-contained cut. It admits functions
/// whose parameters are all i32 (any arity) and whose result is empty or a
/// single i32, with only integer (i32) locals, and lowers structured control
/// (block / loop / if-else / br / br_if / br_table / return / unreachable),
/// locals, `drop`, i32 comparisons, the wrapping integer
/// arithmetic/bitwise/shift families and checked direct calls to defined
/// functions directly to x64. A direct call uses the module descriptor slot
/// of its (exported or private) target; imports and indirect calls are
/// rejected. Anything else is rejected by name; there is no lowering through
/// IR, CPS or the optimizing code generator, and no fallback to those tiers.
///
/// Loop headers consume the validated loop-site metadata produced by
/// WasmEngine.Validation (stable per-function site ids plus the operand-stack
/// height at the header). Emission is one linear walk over the validated body
/// plus one linear pre-pass for bounds; operand values live in fixed frame
/// slots indexed by their absolute stack depth, so no code or stack is copied
/// per node.
module WasmEngine.Baseline

open System
open System.Collections.Generic
open System.Buffers.Binary
open Js.Asm.Encoding
open Js.Asm.X64Codec
open WasmEngine.Ast
open WasmEngine.Validation

/// Compiler tier selected for this process. The default (no selection) keeps
/// the existing checked CPS pipeline.
type Tier =
    | Baseline
    | Cps

/// Unsupported input under a forced baseline compilation. This is raised from
/// CompiledModule construction, never from Instantiate, and is not a
/// Validation failure: the module validated, but this emitter does not admit it.
type BaselineUnsupported(message: string) =
    inherit Exception(message)

let private reject reason = raise (BaselineUnsupported ("WASM baseline unsupported: " + reason))

/// The validator rejects a 257th open control frame, so 256 indexed slots cover
/// every body that can reach this emitter. Active frames are kept in a fixed
/// array with a top index: push/pop and target lookup are O(1) per branch.
[<Literal>]
let private MaxControlNesting = 256

/// Read once per compilation. An invalid non-empty value is a configuration
/// error, not a silent fallback to the default tier.
let forcedTier () : Tier voption =
    match Environment.GetEnvironmentVariable "WASM_TIER" with
    | null | "" -> ValueNone
    | "baseline" -> ValueSome Tier.Baseline
    | "cps" -> ValueSome Tier.Cps
    | value -> invalidOp (sprintf "Unsupported WASM_TIER value '%s' (expected 'baseline' or 'cps')" value)

// ============================================================================
// Chunk assembly
// ============================================================================

/// A tiny rel32 assembler. All branches are intra-chunk; the resulting unit
/// contains no external relocation and therefore needs no adapter patches.
type private Chunk() =
    let code = ResizeArray<byte>(256)
    let labels = Dictionary<string, int>(StringComparer.Ordinal)
    let mutable fixups: (int * string) list = []

    member _.Position = code.Count
    member _.Emit(bytes: byte[]) = code.AddRange bytes

    member _.Label(name: string) =
        if labels.ContainsKey name then failwithf "Duplicate baseline label %s" name
        labels.[name] <- code.Count

    /// Emit a rel32 branch whose four displacement bytes are patched later.
    member _.Jump(encoding: byte[], target: string) =
        code.AddRange encoding
        fixups <- (code.Count - 4, target) :: fixups

    member _.Finish() =
        let bytes = code.ToArray()
        for position, target in fixups do
            match labels.TryGetValue target with
            | true, label ->
                let relative = label - (position + 4)
                BinaryPrimitives.WriteInt32LittleEndian(bytes.AsSpan(position, 4), int32 relative)
            | _ -> failwithf "Unresolved baseline label %s" target
        labels, bytes

// ============================================================================
// Admission and body analysis
// ============================================================================

/// A loop site this emitter will use: the validated stable id and the operand
/// stack height recorded at the header (after the normal loop charge).
type private LoopSiteUse =
    { SiteId: int
      HeaderDepth: int
      HasResult: bool }

/// Static shape of one direct-call target, taken from its validated type.
type private CallInfo =
    { Arity: int
      HasResult: bool }

type private Analysis =
    { MaxDepth: int
      DeclaredLocals: int
      // Keyed by reference identity of the validated Loop node.
      Loops: Dictionary<Instr, LoopSiteUse>
      // Keyed by reference identity of a Block/Loop/If node.
      Exits: Dictionary<Instr, bool> }

/// Only empty or single-i32 block types are admitted; the baseline emitter has
/// no parameterised or multi-value control signatures yet.
let private blockResult = function
    | BlockEmpty -> false
    | BlockVal I32 -> true
    | BlockVal other -> reject (sprintf "block result type %A is not admitted" other)
    | BlockTypeIdx _ -> reject "type-index block types are not admitted"

let private noteLocal (paramCount: int) (declared: int) index =
    if index < 0 || index >= paramCount + declared then
        reject (sprintf "local index %d is out of range" index)

type private FrameKind =
    | FBlock
    | FLoop
    | FIf

/// Mutable per-construct scan record. `ExitTaken` becomes true when a branch
/// anywhere lexically inside targets this construct's end label. A branch to a
/// loop label is a backedge, not an exit, so it never sets it.
type private ScanFrame =
    { Kind: FrameKind
      mutable ExitTaken: bool }

type private ScanState =
    { mutable MaxDepth: int
      mutable SiteCursor: int
      Sites: LoopSite[]
      /// Shape of every defined function, indexed by module function index.
      Calls: CallInfo[]
      Loops: Dictionary<Instr, LoopSiteUse>
      /// Keyed by reference identity of a Block/Loop/If node: whether control
      /// can reach the code just after that construct (fallthrough or a branch
      /// to its own end label).
      Exits: Dictionary<Instr, bool>
      /// Active construct frames; innermost at Frames.[top-1].
      Frames: ScanFrame[] }

let private bumpDepth (state: ScanState) (depth: int) =
    if depth > state.MaxDepth then state.MaxDepth <- depth

/// Consume the next validated loop site. Site order is the per-function
/// pre-order ordinal over *all* Loop nodes, reachable or not; a mismatch is a
/// hard failure rather than a silent guess.
let private recordLoop (state: ScanState) (instr: Instr) (reachable: bool) (floor: int) (hasResult: bool) =
    if state.SiteCursor >= state.Sites.Length then
        reject "validated loop-site metadata is missing a loop"
    let site = state.Sites.[state.SiteCursor]
    if site.SiteId <> state.SiteCursor then
        reject "validated loop-site metadata is out of order"
    if reachable <> site.Reachable then
        reject (sprintf "loop site %d reachability disagrees with validation" site.SiteId)
    if reachable then
        if site.StackHeight <> floor then
            reject (sprintf "loop site %d header height %d disagrees with %d" site.SiteId site.StackHeight floor)
        match site.Result, hasResult with
        | ValueSome I32, true
        | ValueNone, false -> ()
        | _ -> reject (sprintf "loop site %d result type disagrees with the body" site.SiteId)
    state.Loops.[instr] <-
        { SiteId = site.SiteId
          HeaderDepth = (if reachable then floor else -1)
          HasResult = hasResult }
    state.SiteCursor <- state.SiteCursor + 1

/// Resolve a direct-call target's validated shape.
let private callInfo (state: ScanState) target =
    if target < 0 || target >= state.Calls.Length then
        reject (sprintf "call target %d is out of range" target)
    state.Calls.[target]

/// Reject any instruction outside the admitted surface. Runs once for the whole
/// body, including stack-polymorphic dead code (validated but never executed).
let rec private scanDead (state: ScanState) (paramCount: int) (declared: int) (instr: Instr) =
    match instr with
    | Nop | I32Const _ | Drop | I32Eqz
    | I32Eq | I32Ne | I32LtS | I32LtU | I32GtS | I32GtU | I32LeS | I32LeU | I32GeS | I32GeU
    | I32Add | I32Sub | I32Mul | I32And | I32Or | I32Xor | I32Shl | I32ShrS | I32ShrU
    | Br _ | BrIf _ | BrTable _ | Return | Unreachable -> ()
    | LocalGet index | LocalSet index | LocalTee index -> noteLocal paramCount declared index
    | Call target -> callInfo state target |> ignore
    | Block(bt, body) ->
        blockResult bt |> ignore
        for nested in body do scanDead state paramCount declared nested
    | Loop(bt, body) ->
        let hasResult = blockResult bt
        recordLoop state instr false -1 hasResult
        for nested in body do scanDead state paramCount declared nested
    | If(bt, yes, no) ->
        blockResult bt |> ignore
        for nested in yes do scanDead state paramCount declared nested
        for nested in no do scanDead state paramCount declared nested
    | other -> reject (sprintf "instruction %A is not admitted by the baseline emitter" other)

/// A branch to a control frame's end label makes code after that construct
/// reachable. A branch to a loop label is a backedge (it names the header), so
/// it is not an exit.
let private markExit (state: ScanState) (top: int) (depth: int) =
    if depth >= 0 && depth < top then
        let frame = state.Frames.[top - 1 - depth]
        if frame.Kind <> FLoop then frame.ExitTaken <- true

/// Push one construct frame; constant time and no allocation per node beyond
/// the single frame record for the construct itself.
let private pushFrame (state: ScanState) (top: int) (frame: ScanFrame) =
    if top >= state.Frames.Length then reject "control nesting exceeds the baseline frame table"
    state.Frames.[top] <- frame

/// Linear structured walk: validates admissibility, records the maximum
/// operand depth and the declared-local bound, matches every Loop node to its
/// validated site metadata in pre-order, and computes whether each construct
/// can reach its continuation. Reachability is the join the validator uses:
/// - block: body falls through, or a branch targets the block's end;
/// - if: either arm falls through, or a branch targets the if's end;
/// - loop: the body falls through (a branch to the label is a backedge).
let rec private scanSeq (state: ScanState) (paramCount: int) (declared: int) (incoming: bool) (depth: int)
                        (top: int) (instrs: Instr list) : int * bool =
    let mutable d = depth
    let mutable live = incoming
    for instr in instrs do
        if live then
            match instr with
            | Nop -> ()
            | I32Const _ ->
                d <- d + 1
                bumpDepth state d
            | LocalGet index ->
                noteLocal paramCount declared index
                d <- d + 1
                bumpDepth state d
            | LocalSet index ->
                noteLocal paramCount declared index
                d <- d - 1
            | LocalTee index ->
                noteLocal paramCount declared index
            | Drop -> d <- d - 1
            | I32Eqz -> ()
            | I32Eq | I32Ne | I32LtS | I32LtU | I32GtS | I32GtU | I32LeS | I32LeU | I32GeS | I32GeU ->
                d <- d - 1
            | I32Add | I32Sub | I32Mul | I32And | I32Or | I32Xor | I32Shl | I32ShrS | I32ShrU ->
                d <- d - 1
            | Block(bt, body) ->
                let hasResult = blockResult bt
                let floor = d
                let frame = { Kind = FBlock; ExitTaken = false }
                pushFrame state top frame
                let _, bodyLive = scanSeq state paramCount declared true floor (top + 1) body
                let exitLive = bodyLive || frame.ExitTaken
                state.Exits.[instr] <- exitLive
                d <- floor + (if hasResult then 1 else 0)
                bumpDepth state d
                live <- exitLive
            | Loop(bt, body) ->
                let hasResult = blockResult bt
                let floor = d
                recordLoop state instr true floor hasResult
                let frame = { Kind = FLoop; ExitTaken = false }
                pushFrame state top frame
                let _, bodyLive = scanSeq state paramCount declared true floor (top + 1) body
                state.Exits.[instr] <- bodyLive
                d <- floor + (if hasResult then 1 else 0)
                bumpDepth state d
                live <- bodyLive
            | If(bt, yes, no) ->
                let hasResult = blockResult bt
                let floor = d - 1
                let frame = { Kind = FIf; ExitTaken = false }
                pushFrame state top frame
                let _, thenLive = scanSeq state paramCount declared true floor (top + 1) yes
                let _, elseLive = scanSeq state paramCount declared true floor (top + 1) no
                let exitLive = thenLive || elseLive || frame.ExitTaken
                state.Exits.[instr] <- exitLive
                d <- floor + (if hasResult then 1 else 0)
                bumpDepth state d
                live <- exitLive
            | Br depth ->
                markExit state top depth
                live <- false
            | BrIf depth ->
                markExit state top depth
                d <- d - 1
            | BrTable(targets, fallback) ->
                for target in targets do markExit state top target
                markExit state top fallback
                d <- d - 1
                live <- false
            | Call target ->
                let info = callInfo state target
                d <- d - info.Arity
                if info.HasResult then
                    d <- d + 1
                    bumpDepth state d
            | Return -> live <- false
            | Unreachable -> live <- false
            | other -> reject (sprintf "instruction %A is not admitted by the baseline emitter" other)
        else
            scanDead state paramCount declared instr
    d, live

let private analyzeBody (paramCount: int) (declared: int) (sites: LoopSite[]) (calls: CallInfo[]) (hasResult: bool) (body: Instr list) : Analysis =
    let state =
        { MaxDepth = 0
          SiteCursor = 0
          Sites = sites
          Calls = calls
          Loops = Dictionary<Instr, LoopSiteUse>(HashIdentity.Reference)
          Exits = Dictionary<Instr, bool>(HashIdentity.Reference)
          Frames = Array.zeroCreate<ScanFrame> MaxControlNesting }
    let finalDepth, live = scanSeq state paramCount declared true 0 0 body
    let expected = if hasResult then 1 else 0
    if live && finalDepth <> expected then
        reject (sprintf "body leaves %d operand values, expected exactly %d" finalDepth expected)
    if state.SiteCursor <> sites.Length then
        reject "validated loop-site metadata did not cover every loop"
    { MaxDepth = max 1 state.MaxDepth
      DeclaredLocals = declared
      Loops = state.Loops
      Exits = state.Exits }

// ============================================================================
// Emission
// ============================================================================

let private contextRegister () =
    // Managed -> native boundary, not our internal convention.
    if OperatingSystem.IsWindows() then Reg.RCX else Reg.RDI

/// Operand slot i, and declared local j (locals are numbered after all
/// parameters in Wasm local index space).
let private slotOffset (index: int) = -16 - 8 * index
let private localOffset (maxDepth: int) (index: int) = -(16 + 8 * maxDepth + 8 * index)
/// Parameter i of this body, at the checked internal calling-convention slot.
let private paramOffset (index: int) = 40 + 8 * index

type private FrameInfo =
    { Kind: FrameKind
      Floor: int
      HasResult: bool
      EndLabel: string
      StartLabel: string }

type private EmitState =
    { Chunk: Chunk
      MaxDepth: int
      ParamCount: int
      /// Shape of every defined function, indexed by module function index.
      Calls: CallInfo[]
      /// Whether this body's function returns one i32 (false for void).
      HasResult: bool
      Loops: Dictionary<Instr, LoopSiteUse>
      Exits: Dictionary<Instr, bool>
      /// Active construct frames; innermost at Frames.[top-1].
      Frames: FrameInfo[]
      mutable Depth: int
      mutable NextLabel: int }

let private pushEmitFrame (state: EmitState) (top: int) (frame: FrameInfo) =
    if top >= state.Frames.Length then reject "control nesting exceeds the baseline frame table"
    state.Frames.[top] <- frame

let private constructExit (state: EmitState) (instr: Instr) =
    match state.Exits.TryGetValue instr with
    | true, exitLive -> exitLive
    | _ -> reject "construct reachability metadata is missing"

let private newLabel (state: EmitState) (prefix: string) =
    state.NextLabel <- state.NextLabel + 1
    sprintf "%s_%d" prefix state.NextLabel

let private loadSlot (state: EmitState) (reg: Reg) (index: int) =
    state.Chunk.Emit(mov32RegMemDisp32 reg Reg.RBP (slotOffset index))

let private storeSlot (state: EmitState) (reg: Reg) (index: int) =
    state.Chunk.Emit(movMemDisp32Reg32 Reg.RBP (slotOffset index) reg)

let private pushValue (state: EmitState) =
    storeSlot state Reg.RAX state.Depth
    state.Depth <- state.Depth + 1

let private storeLocal (state: EmitState) (index: int) =
    let target =
        if index < state.ParamCount then paramOffset index
        else localOffset state.MaxDepth (index - state.ParamCount)
    state.Chunk.Emit(movMemDisp32Reg32 Reg.RBP target Reg.RAX)

let private emitLocalGet (state: EmitState) index =
    let target =
        if index < state.ParamCount then paramOffset index
        else localOffset state.MaxDepth (index - state.ParamCount)
    state.Chunk.Emit(mov32RegMemDisp32 Reg.RAX Reg.RBP target)
    pushValue state

let private emitLocalSet (state: EmitState) index =
    state.Depth <- state.Depth - 1
    loadSlot state Reg.RAX state.Depth
    storeLocal state index

let private emitLocalTee (state: EmitState) index =
    loadSlot state Reg.RAX (state.Depth - 1)
    storeLocal state index

let private emitComparison (state: EmitState) (instr: Instr) =
    loadSlot state Reg.RCX (state.Depth - 2)
    loadSlot state Reg.RDX (state.Depth - 1)
    state.Chunk.Emit(xorRegReg32 Reg.RAX Reg.RAX)
    state.Chunk.Emit(cmpRegReg32 Reg.RCX Reg.RDX)
    let condition =
        match instr with
        | I32Eq -> sete
        | I32Ne -> setne
        | I32LtS -> setl
        | I32LtU -> setb
        | I32GtS -> setg
        | I32GtU -> seta
        | I32LeS -> setle
        | I32LeU -> setbe
        | I32GeS -> setge
        | I32GeU -> setae
        | _ -> failwith "unreachable"
    state.Chunk.Emit(condition Reg.RAX)
    state.Depth <- state.Depth - 1
    storeSlot state Reg.RAX (state.Depth - 1)

let private emitArithmetic (state: EmitState) (instr: Instr) =
    // Stack order is [a; b] with b on top: RAX = a, RCX = b.
    loadSlot state Reg.RCX (state.Depth - 1)
    loadSlot state Reg.RAX (state.Depth - 2)
    match instr with
    | I32Add -> state.Chunk.Emit(X64.addRegReg32 Reg.RAX Reg.RCX)
    | I32Sub -> state.Chunk.Emit(subRegReg32 Reg.RAX Reg.RCX)
    | I32Mul -> state.Chunk.Emit(imulRegReg32 Reg.RAX Reg.RCX)
    | I32And -> state.Chunk.Emit(andRegReg32 Reg.RAX Reg.RCX)
    | I32Or -> state.Chunk.Emit(orRegReg32 Reg.RAX Reg.RCX)
    | I32Xor -> state.Chunk.Emit(xorRegReg32 Reg.RAX Reg.RCX)
    | I32Shl -> state.Chunk.Emit(shlRegCl32 Reg.RAX)
    | I32ShrS -> state.Chunk.Emit(sarRegCl32 Reg.RAX)
    | I32ShrU -> state.Chunk.Emit(shrRegCl32 Reg.RAX)
    | _ -> failwith "unreachable"
    state.Depth <- state.Depth - 1
    storeSlot state Reg.RAX (state.Depth - 1)

/// Body entry prologue. Arguments are the checked internal call shape on the
/// stack: [rbp+24]=instance, [rbp+32]=logical depth, [rbp+40+8i]=parameter i.
/// The saved RBX lives at [rbp-8]; operand slots start at [rbp-16].
let private emitBodyPrologue (chunk: Chunk) (frameBytes: int) =
    chunk.Emit(X64.push Reg.RBP)
    chunk.Emit(X64.movRegReg Reg.RBP Reg.RSP)
    chunk.Emit(X64.push Reg.RBX)
    if frameBytes > 0 then chunk.Emit(X64.subImm32 Reg.RSP (int32 frameBytes))
    // Keep the instance in a callee-saved register: trap handlers also need it.
    chunk.Emit(movRegMemDisp8 Reg.RBX Reg.RBP 24y)

let private emitEpilogue (chunk: Chunk) =
    chunk.Emit(movRegMemDisp8 Reg.RBX Reg.RBP -8y)
    chunk.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    chunk.Emit(X64.pop Reg.RBP)
    chunk.Emit(X64.ret ())

let private emitTrap (chunk: Chunk) (label: string) (reason: int64) =
    chunk.Label label
    // InstanceLayout.TrapOffset holds the invocation's trap-cell pointer, not
    // the reason. Load it and store through it like the checked trap helper.
    chunk.Emit(movRegMemDisp8 Reg.R10 Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.TrapOffset))
    chunk.Emit(movMemDisp8Imm32_32 Reg.R10 0y (int32 reason))
    chunk.Emit(xorRegReg32 Reg.RAX Reg.RAX)
    emitEpilogue chunk

/// Charge one function entry exactly as the checked pipeline's guardEntry:
/// depth first, then work (including its exhaustion trap), then fuel, then the
/// body. On failure store the shared trap word and return 0.
let private emitEntryGuard (chunk: Chunk) (charge: int) =
    // depth is the caller-supplied logical depth, not a context slot.
    chunk.Emit(movRegMemDisp8 Reg.R8 Reg.RBP 32y)
    chunk.Emit(X64.testRegReg Reg.R8 Reg.R8)
    chunk.Jump(X64.jeRel32 0, "trapDepth")

    chunk.Emit(movRegMemDisp8 Reg.R8 Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.WorkOffset))
    chunk.Emit(X64.cmpImm32 Reg.R8 (int32 charge))
    chunk.Jump(X64.jlRel32 0, "trapFuel")
    chunk.Emit(X64.subImmBest Reg.R8 (int32 charge))
    chunk.Emit(movMemDisp8Reg Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.WorkOffset) Reg.R8)

    chunk.Emit(movRegMemDisp8 Reg.R8 Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.FuelOffset))
    chunk.Emit(X64.testRegReg Reg.R8 Reg.R8)
    chunk.Jump(X64.jeRel32 0, "trapFuel")
    chunk.Emit(X64.subImmBest Reg.R8 1)
    chunk.Emit(movMemDisp8Reg Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.FuelOffset) Reg.R8)

/// Host entry: a thin adapter over the checked internal calling convention.
/// It reads the instance, logical depth and parameters from the invocation
/// context and transfers to the same `body` entry published in the descriptor
/// table. It owns no arithmetic and no guard of its own. Only exposed
/// functions (CallableSignature.Arity >= 0) get one; private callees are
/// reached through the descriptor table and never through this packet.
let private emitHostEntry (chunk: Chunk) (arity: int) =
    let context = contextRegister ()
    chunk.Emit(X64.push Reg.RBX)
    chunk.Emit(X64.movRegReg Reg.RBX context)
    chunk.Emit(movRegMemDisp8 Reg.R9 Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.ArgsOffset))
    chunk.Emit(movRegMemDisp8 Reg.R8 Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.DepthOffset))
    // Push in reverse so parameter 0 lands at [rbp+40] and the unused target
    // slot at [rbp+16]: target, instance, depth, parameter 0 .. arity-1.
    for index in arity - 1 .. -1 .. 0 do
        chunk.Emit(movRegMemDisp32 Reg.R10 Reg.R9 (int32 (8 * (index + 1))))
        chunk.Emit(X64.push Reg.R10)
    chunk.Emit(X64.push Reg.R8)
    chunk.Emit(X64.push Reg.RBX)
    chunk.Emit(pushImm8 0y)
    chunk.Jump(X64.callRel32 0, "body")
    chunk.Emit(X64.addImm32 Reg.RSP (int32 (8 * (arity + 3))))
    chunk.Emit(X64.pop Reg.RBX)
    chunk.Emit(X64.ret ())

let private emitFuelGuard (chunk: Chunk) =
    // The same shape as the checked tier's chargeFuel: charge once per loop
    // iteration (including the first) and trap on exhaustion.
    chunk.Emit(movRegMemDisp8 Reg.R8 Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.FuelOffset))
    chunk.Emit(testRegReg Reg.R8 Reg.R8)
    chunk.Jump(X64.jeRel32 0, "trapFuel")
    chunk.Emit(X64.subImmBest Reg.R8 1)
    chunk.Emit(movMemDisp8Reg Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.FuelOffset) Reg.R8)

/// Emit the transfer for a branch to `depth` (0 = innermost control frame).
/// `valueSlot` is the slot holding the carried i32, when the target accepts one.
let private emitBranchAction (state: EmitState) (top: int) (depth: int) (valueSlot: int) =
    if depth = top then
        // The outermost label names the function return; a void function
        // labels no value.
        if state.HasResult && valueSlot >= 0 then loadSlot state Reg.RAX valueSlot
        emitEpilogue state.Chunk
    else
        if depth < 0 || depth > top then reject "invalid branch depth in the baseline emitter"
        let frame = state.Frames.[top - 1 - depth]
        match frame.Kind with
        | FLoop ->
            // A loop label names its header, so it carries no value.
            state.Chunk.Jump(X64.jmpRel32 0, frame.StartLabel)
        | _ ->
            if frame.HasResult && valueSlot >= 0 && valueSlot <> frame.Floor then
                loadSlot state Reg.RAX valueSlot
                storeSlot state Reg.RAX frame.Floor
            state.Chunk.Jump(X64.jmpRel32 0, frame.EndLabel)

/// Checked direct call to a *defined* function (imports are rejected at
/// admission, indirect calls are not lowered). The callee's native body entry
/// is read from the module descriptor table -- 16-byte slots of (body pointer,
/// canonical type id) published at [instance + LinkTableOffset] -- and entered
/// with the checked internal convention: unused target slot, instance,
/// depth-1, then the arguments. Entry work/fuel are charged by the callee's
/// own guard, which is the same accounting as the checked tier's guardEntry.
///
/// Arguments are pushed straight from this frame's operand slots; there is no
/// scratch area, so a recursive caller's operands stay in its own frame. After
/// return the invocation's trap cell is checked *before* any following
/// instruction; a callee trap jumps to the function's `trapPropagate` stub,
/// which returns 0 without rewriting the reason (the callee already stored it).
let private emitCall (state: EmitState) (target: int) =
    let info =
        if target < 0 || target >= state.Calls.Length then
            reject (sprintf "call target %d is out of range" target)
        state.Calls.[target]
    let baseDepth = state.Depth - info.Arity
    // Reverse order matches the body's [rbp+40+8i] parameter slots.
    for index in info.Arity - 1 .. -1 .. 0 do
        state.Chunk.Emit(mov32RegMemDisp32 Reg.R10 Reg.RBP (slotOffset (baseDepth + index)))
        state.Chunk.Emit(X64.push Reg.R10)
    // Depth belongs to the call chain: the callee receives depth-1 and its
    // own entry guard traps CallDepth when that reaches zero.
    state.Chunk.Emit(movRegMemDisp8 Reg.R10 Reg.RBP 32y)
    state.Chunk.Emit(X64.subImmBest Reg.R10 1)
    state.Chunk.Emit(X64.push Reg.R10)
    state.Chunk.Emit(X64.push Reg.RBX)
    // The callee never reads its target slot; the descriptor pointer is only
    // used here to find the body entry.
    state.Chunk.Emit(pushImm8 0y)
    state.Chunk.Emit(movRegMemDisp32 Reg.RAX Reg.RBX (int32 WasmEngine.ToIR.InstanceLayout.LinkTableOffset))
    state.Chunk.Emit(movRegMemDisp32 Reg.RAX Reg.RAX (int32 (target * 16)))
    state.Chunk.Emit(X64.callReg Reg.RAX)
    // Skipping the rsp cleanup on the trap path is safe: emitEpilogue resets
    // RSP from RBP, so the pushed argument area is discarded.
    let ok = newLabel state "call_ok"
    state.Chunk.Emit(movRegMemDisp8 Reg.R10 Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.TrapOffset))
    state.Chunk.Emit(movReg32MemDisp8 Reg.R11 Reg.R10 0y)
    state.Chunk.Emit(testRegReg Reg.R11 Reg.R11)
    state.Chunk.Jump(X64.jeRel32 0, ok)
    state.Chunk.Jump(X64.jmpRel32 0, "trapPropagate")
    state.Chunk.Label ok
    state.Chunk.Emit(X64.addImm32 Reg.RSP (int32 (8 * (info.Arity + 3))))
    state.Depth <- baseDepth
    if info.HasResult then
        storeSlot state Reg.RAX baseDepth
        state.Depth <- baseDepth + 1

let rec private emitSeq (state: EmitState) (top: int) (instrs: Instr list) : bool =
    let mutable live = true
    for instr in instrs do
        if live then
            match instr with
            | Nop -> ()
            | I32Const value ->
                state.Chunk.Emit(X64.movImm32 Reg.RAX (uint32 value))
                pushValue state
            | LocalGet index -> emitLocalGet state index
            | LocalSet index -> emitLocalSet state index
            | LocalTee index -> emitLocalTee state index
            | Drop -> state.Depth <- state.Depth - 1
            | I32Eqz ->
                loadSlot state Reg.RCX (state.Depth - 1)
                state.Chunk.Emit(xorRegReg32 Reg.RAX Reg.RAX)
                state.Chunk.Emit(testRegReg Reg.RCX Reg.RCX)
                state.Chunk.Emit(sete Reg.RAX)
                storeSlot state Reg.RAX (state.Depth - 1)
            | I32Eq | I32Ne | I32LtS | I32LtU | I32GtS | I32GtU
            | I32LeS | I32LeU | I32GeS | I32GeU -> emitComparison state instr
            | I32Add | I32Sub | I32Mul | I32And | I32Or | I32Xor
            | I32Shl | I32ShrS | I32ShrU -> emitArithmetic state instr
            | Block(bt, body) ->
                emitBlock state top bt body
                live <- constructExit state instr
            | Loop(bt, body) ->
                emitLoop state top instr bt body
                live <- constructExit state instr
            | If(bt, yes, no) ->
                emitIf state top bt yes no
                live <- constructExit state instr
            | Br depth ->
                emitBranchAction state top depth (state.Depth - 1)
                live <- false
            | BrIf depth ->
                let skip = newLabel state "br_if_skip"
                loadSlot state Reg.RAX (state.Depth - 1)
                state.Chunk.Emit(testRegReg Reg.RAX Reg.RAX)
                state.Chunk.Jump(X64.jeRel32 0, skip)
                emitBranchAction state top depth (state.Depth - 2)
                state.Chunk.Label skip
                state.Depth <- state.Depth - 1
            | BrTable(targets, fallback) ->
                emitBrTable state top targets fallback
                live <- false
            | Call target ->
                emitCall state target
            | Return ->
                if state.HasResult then loadSlot state Reg.RAX (state.Depth - 1)
                emitEpilogue state.Chunk
                live <- false
            | Unreachable ->
                state.Chunk.Jump(X64.jmpRel32 0, "trapUnreachable")
                live <- false
            | other -> reject (sprintf "instruction %A is not admitted by the baseline emitter" other)
    live

and private emitBlock (state: EmitState) (top: int) (bt: BlockType) (body: Instr list) =
    let hasResult = blockResult bt
    let floor = state.Depth
    let endLabel = newLabel state "block_end"
    let frame = { Kind = FBlock; Floor = floor; HasResult = hasResult; EndLabel = endLabel; StartLabel = "" }
    pushEmitFrame state top frame
    emitSeq state (top + 1) body |> ignore
    // Normal fallthrough has left the result (if any) in the floor slot; every
    // branch here moved it there before jumping.
    state.Chunk.Label endLabel
    state.Depth <- floor + (if hasResult then 1 else 0)

and private emitLoop (state: EmitState) (top: int) (instr: Instr) (bt: BlockType) (body: Instr list) =
    let hasResult = blockResult bt
    let floor = state.Depth
    let site =
        match state.Loops.TryGetValue instr with
        | true, site -> site
        | _ -> reject "loop-site metadata is missing for an emitted loop"
    if site.HeaderDepth <> floor then
        reject (sprintf "loop site %d header height %d disagrees with emission depth %d"
                    site.SiteId site.HeaderDepth floor)
    if site.HasResult <> hasResult then
        reject (sprintf "loop site %d result type disagrees with the body" site.SiteId)
    let startLabel = sprintf "loop_%d" site.SiteId
    let endLabel = newLabel state "loop_end"
    let frame = { Kind = FLoop; Floor = floor; HasResult = hasResult; EndLabel = endLabel; StartLabel = startLabel }
    pushEmitFrame state top frame
    state.Chunk.Label startLabel
    emitFuelGuard state.Chunk
    emitSeq state (top + 1) body |> ignore
    // A loop falls out to after the loop; only an explicit branch to its label
    // (or a nested branch) repeats the body.
    state.Chunk.Label endLabel
    state.Depth <- floor + (if hasResult then 1 else 0)

and private emitIf (state: EmitState) (top: int) (bt: BlockType) (yes: Instr list) (no: Instr list) =
    let hasResult = blockResult bt
    let floor = state.Depth - 1
    let elseLabel = newLabel state "if_else"
    let endLabel = newLabel state "if_end"
    loadSlot state Reg.RAX (state.Depth - 1)
    state.Chunk.Emit(testRegReg Reg.RAX Reg.RAX)
    state.Chunk.Jump(X64.jeRel32 0, elseLabel)
    state.Depth <- floor
    let frame = { Kind = FIf; Floor = floor; HasResult = hasResult; EndLabel = endLabel; StartLabel = "" }
    pushEmitFrame state top frame
    let thenLive = emitSeq state (top + 1) yes
    if thenLive then state.Chunk.Jump(X64.jmpRel32 0, endLabel)
    state.Chunk.Label elseLabel
    state.Depth <- floor
    emitSeq state (top + 1) no |> ignore
    state.Chunk.Label endLabel
    state.Depth <- floor + (if hasResult then 1 else 0)

and private emitBrTable (state: EmitState) (top: int) (targets: int list) (fallback: int) =
    let valueSlot = state.Depth - 2
    loadSlot state Reg.RAX (state.Depth - 1)
    let handlers = Dictionary<int, string>()
    let handlerFor depth =
        match handlers.TryGetValue depth with
        | true, label -> label
        | _ ->
            let label = newLabel state "br_table_case"
            handlers.[depth] <- label
            label
    for index, depth in List.indexed targets do
        state.Chunk.Emit(X64.cmpImm32 Reg.RAX (int32 index))
        state.Chunk.Jump(X64.jeRel32 0, handlerFor depth)
    state.Chunk.Jump(X64.jmpRel32 0, handlerFor fallback)
    // One transfer per distinct target, reached only through the dispatch above.
    for KeyValue(depth, label) in handlers do
        state.Chunk.Label label
        emitBranchAction state top depth valueSlot

let private emitFunction (maxFrameBytes: int) (charge: int) (paramCount: int) (hasResult: bool)
                         (hostArity: int voption) (calls: CallInfo[]) (analysis: Analysis)
                         (body: Instr list) : byte[] * int * int =
    let frameBytes = ((8 * (analysis.MaxDepth + analysis.DeclaredLocals) + 15) / 16) * 16
    if frameBytes > maxFrameBytes then
        reject (sprintf "native frame of %d bytes exceeds the %d byte limit" frameBytes maxFrameBytes)
    let chunk = Chunk()
    // One real body, under the checked internal convention. Host callers and
    // every direct caller reach this same code through the descriptor table.
    chunk.Label "body"
    emitBodyPrologue chunk frameBytes
    emitEntryGuard chunk charge
    // The checked tier initialises declared locals to zero after its guard.
    for index in 0 .. analysis.DeclaredLocals - 1 do
        chunk.Emit(movMemDisp32Imm32_32 Reg.RBP (localOffset analysis.MaxDepth index) 0)
    let state =
        { Chunk = chunk
          MaxDepth = analysis.MaxDepth
          ParamCount = paramCount
          Calls = calls
          HasResult = hasResult
          Loops = analysis.Loops
          Exits = analysis.Exits
          Frames = Array.zeroCreate<FrameInfo> MaxControlNesting
          Depth = 0
          NextLabel = 0 }
    emitSeq state 0 body |> ignore
    // A reachable fallthrough has exactly the declared result in slot 0.
    if hasResult then loadSlot state Reg.RAX 0
    else chunk.Emit(xorRegReg32 Reg.RAX Reg.RAX)
    emitEpilogue chunk
    match hostArity with
    | ValueSome arity ->
        chunk.Label "main"
        emitHostEntry chunk arity
    | ValueNone -> ()
    emitTrap chunk "trapDepth" WasmEngine.ToIR.TrapReason.CallDepth
    emitTrap chunk "trapFuel" WasmEngine.ToIR.TrapReason.FuelExhausted
    emitTrap chunk "trapUnreachable" WasmEngine.ToIR.TrapReason.Unreachable
    // Callee traps are propagated, never rewritten: the failing body already
    // stored the reason in the invocation's shared trap cell.
    chunk.Label "trapPropagate"
    chunk.Emit(xorRegReg32 Reg.RAX Reg.RAX)
    emitEpilogue chunk
    let labels, bytes = chunk.Finish()
    if not (labels.ContainsKey "body") then reject "baseline body label was not emitted"
    let main =
        match hostArity with
        | ValueSome _ ->
            if not (labels.ContainsKey "main") then reject "baseline entry labels were not emitted"
            labels.["main"]
        | ValueNone -> labels.["body"]
    bytes, labels.["body"], main

// ============================================================================
// Module admission
// ============================================================================

/// Compile every defined function as one checked unit. The returned tuples are
/// (native bytes, body entry offset, host entry offset), matching the CPS chunk
/// shape consumed by CompiledModule.
let compileValidated (validated: ValidatedModule) (maxFrameBytes: int) (maxEmittedBytes: int) =
    if isNull (box validated) then nullArg (nameof validated)
    let module' = WasmEngine.Validation.moduleAst validated
    if not module'.Imports.IsEmpty then reject "function imports are not admitted by the baseline emitter"
    if not module'.Tables.IsEmpty || not module'.Elements.IsEmpty then
        reject "tables and element segments are not admitted by the baseline emitter"
    let signatures = validated.CallableSignatures
    let charges = WasmEngine.Validation.functionCharges validated
    let code = module'.Code
    let types = List.toArray module'.Types
    let count = code.Length
    if signatures.Length <> count then
        reject "baseline unit count does not match defined function count"
    let chunks = Array.zeroCreate<struct (byte[] * int * int)> count
    // A direct call names its target by module function index. Imports are
    // rejected above, so every index is a defined function of this module.
    let calls =
        code
        |> List.map (fun func ->
            let signature = types.[func.TypeIdx]
            { Arity = signature.Params.Length
              HasResult = not signature.Results.IsEmpty })
        |> List.toArray
    let mutable total = 0
    let mutable index = 0
    for func in code do
        let signature = types.[func.TypeIdx]
        if not (List.forall ((=) I32) signature.Params) then
            reject (sprintf "function %d declares a non-i32 parameter" index)
        match signature.Results with
        | [] | [I32] -> ()
        | _ -> reject (sprintf "function %d must return nothing or a single i32" index)
        let paramCount = signature.Params.Length
        if paramCount <> calls.[index].Arity then
            reject (sprintf "function %d call shape disagrees with its type" index)
        let declared =
            func.Locals
            |> List.sumBy (fun local ->
                if local.Type <> I32 then
                    reject (sprintf "function %d declares a non-i32 local" index)
                if local.Count < 0 then
                    reject (sprintf "function %d declares a negative local count" index)
                local.Count)
        let callable = signatures.[index]
        // Arity < 0 means not exposed to the host: a private helper reached
        // only through direct calls, which needs no host packet entry.
        let hostArity =
            if callable.Arity < 0 then ValueNone
            else
                if callable.Arity <> paramCount || callable.F64ParameterMask <> 0
                   || callable.I64ParameterMask <> 0
                   || (match callable.Result with ValueNone -> false | ValueSome I32 -> false | _ -> true) then
                    reject (sprintf "function %d host signature disagrees with its i32 type" index)
                ValueSome paramCount
        let charge = charges.[index]
        if charge <= 0 then reject (sprintf "function %d has no entry charge" index)
        let hasResult = not signature.Results.IsEmpty
        let sites = WasmEngine.Validation.functionLoopSites validated index
        let analysis = analyzeBody paramCount declared sites calls hasResult func.Body
        let bytes, body, main =
            emitFunction maxFrameBytes charge paramCount hasResult hostArity calls analysis func.Body
        total <- total + bytes.Length
        if total > maxEmittedBytes then
            reject (sprintf "native code exceeds the %d byte limit" maxEmittedBytes)
        chunks.[index] <- struct (bytes, body, main)
        index <- index + 1
    chunks, total
