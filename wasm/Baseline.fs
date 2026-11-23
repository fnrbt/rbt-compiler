/// Bounded, direct x64 baseline emitter for validated Wasm.
///
/// This is deliberately a small, self-contained cut. It admits functions
/// whose parameters are all i32 (any arity) and whose result is empty or a
/// single i32, with only integer (i32) locals, and lowers structured control
/// (block / loop / if-else / br / br_if / br_table / return / unreachable),
/// locals, `drop`, i32 comparisons, the wrapping integer
/// arithmetic/bitwise/shift families, checked direct calls to defined
/// functions directly to x64. It also lowers i32 `global.get`/`global.set`
/// (i32 globals only; writes require a mutable global), `memory.size` (private
/// or exported) and `memory.grow` (private only; validation already rejects a
/// grow of exported memory), and the checked i32 linear-memory loads/stores at
/// widths 1, 2 and 4, signed or unsigned. Each access proves
/// `u32 address + u32 offset + width <= memory length` in 64-bit before
/// touching memory; an exported memory is addressed through its tagged byte
/// backing. Both memory instructions read the instance's current byte length,
/// and grow publishes a new length only when the unsigned page request is
/// within this module's checked maximum, so the reserved backing (the same
/// policy the checked tier relies on) is never addressed past its allocation.
/// A direct call uses the module descriptor slot of its (exported or private)
/// target. Function imports share that index space and descriptor table: an
/// imported function is one unit whose body runs the same entry guard and then
/// calls the instance's existing native host bridge through the per-invocation
/// packet, so direct calls, `call_indirect` table slots and re-exports all
/// reach an import the way they reach a defined body. A fixed table (one
/// funcref table, active constant-offset element segments of defined or
/// imported functions) is admitted too: `call_indirect` checks the u32 table
/// index against the fixed length, reads the slot as a 32-bit module function
/// index, rejects -1, then compares the target descriptor's canonical
/// structural type id with the site's before entering the same body entry a
/// direct call uses. Only all-i32-parameter imports returning nothing or a
/// single i32 are admitted; a wider or non-function import is rejected by name.
/// Anything else is rejected by name; there is no lowering through IR, CPS or
/// the optimizing code generator, and no fallback to those tiers.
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

/// Compile-time facts of one type entry. `Admitted` is false for a signature
/// this emitter cannot call indirectly; it is not a module-level rejection, so
/// a wide type that no `call_indirect` names never blocks admission.
type private TypeShape =
    { Arity: int
      HasResult: bool
      Admitted: bool }

/// Module-wide data an indirect call needs at compile time: the validated type
/// list (for named rejection messages), one precomputed shape per type entry,
/// its canonical structural ids (`WasmEngine.ToIR.canonicalTypeIds`, the same
/// mapping the descriptor table carries) and the fixed table length. Shapes and
/// canonical ids are resolved once per module, so an indirect site walks no
/// parameter list and bakes one imm32; no search happens per call.
type private ModuleShape =
    { Types: FuncType[]
      Canonical: int[]
      Shapes: TypeShape[]
      TableLength: int }

let private resultAdmitted (results: ValType list) =
    match results with
    | [] | [ I32 ] -> true
    | _ -> false

let private typeShapes (types: FuncType[]) : TypeShape[] =
    types
    |> Array.map (fun signature ->
        { Arity = signature.Params.Length
          HasResult = not signature.Results.IsEmpty
          Admitted =
            List.forall ((=) I32) signature.Params
            && resultAdmitted signature.Results })

/// Resolve and admit the static signature of a `call_indirect` site. Runs for
/// dead code too, so a wide signature named only by an unreachable indirect
/// call fails closed instead of being silently dropped.
let private indirectSignature (shape: ModuleShape) (typeIdx: int) (tableIdx: int) : TypeShape =
    if tableIdx <> 0 then
        reject (sprintf "call_indirect table index %d is not admitted" tableIdx)
    if typeIdx < 0 || typeIdx >= shape.Shapes.Length then
        reject (sprintf "call_indirect type index %d is out of range" typeIdx)
    let target = shape.Shapes.[typeIdx]
    if not target.Admitted then
        let signature = shape.Types.[typeIdx]
        if not (List.forall ((=) I32) signature.Params) then
            reject "call_indirect signature declares a non-i32 parameter"
        reject "call_indirect signature must return nothing or a single i32"
    target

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
      /// Types, canonical ids and fixed table length for indirect calls.
      Shape: ModuleShape
      /// Declared globals in module index order; only function imports are
      /// admitted, so they never shift this index space.
      Globals: GlobalType[]
      /// Whether the module declares linear memory.
      HasMemory: bool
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

/// A global access is admitted only for an in-range i32 global, and a write
/// only when the global is mutable. This runs for dead code too, so a global
/// whose type this emitter cannot honour fails the whole body.
let private checkGlobal (state: ScanState) (index: int) (writing: bool) =
    if index < 0 || index >= state.Globals.Length then
        reject (sprintf "global index %d is out of range" index)
    let global' = state.Globals.[index]
    if global'.ValType <> I32 then
        reject (sprintf "global %d has type %A; the baseline emitter admits only i32" index global'.ValType)
    if writing && not global'.Mutable then
        reject (sprintf "global %d is immutable and cannot be written" index)

/// A linear-memory access (a load, store, `memory.size` or `memory.grow`)
/// requires a declared memory. The validated AST keeps the u32 static offset as
/// an int32 bit pattern (Validation.memarg), so `emitCheckedBase` consumes it
/// with `uint32` exactly as the checked tier does; 0x80000000 must stay 2^31
/// rather than become -2^31.
let private checkMemory (state: ScanState) =
    if not state.HasMemory then
        reject "a linear-memory access requires a declared memory"

/// Reject any instruction outside the admitted surface. Runs once for the whole
/// body, including stack-polymorphic dead code (validated but never executed).
let rec private scanDead (state: ScanState) (paramCount: int) (declared: int) (instr: Instr) =
    match instr with
    | Nop | I32Const _ | Drop | I32Eqz
    | I32Eq | I32Ne | I32LtS | I32LtU | I32GtS | I32GtU | I32LeS | I32LeU | I32GeS | I32GeU
    | I32Add | I32Sub | I32Mul | I32And | I32Or | I32Xor | I32Shl | I32ShrS | I32ShrU
    | Br _ | BrIf _ | BrTable _ | Return | Unreachable -> ()
    | LocalGet index | LocalSet index | LocalTee index -> noteLocal paramCount declared index
    | GlobalGet index -> checkGlobal state index false
    | GlobalSet index -> checkGlobal state index true
    | I32Load _ | I32Load8S _ | I32Load8U _
    | I32Load16S _ | I32Load16U _ -> checkMemory state
    | I32Store _ | I32Store8 _ | I32Store16 _ -> checkMemory state
    | MemorySize | MemoryGrow -> checkMemory state
    | Call target -> callInfo state target |> ignore
    | CallIndirect(typeIdx, tableIdx) -> indirectSignature state.Shape typeIdx tableIdx |> ignore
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
            | GlobalGet index ->
                checkGlobal state index false
                d <- d + 1
                bumpDepth state d
            | GlobalSet index ->
                checkGlobal state index true
                d <- d - 1
            | I32Load _ | I32Load8S _ | I32Load8U _
            | I32Load16S _ | I32Load16U _ -> checkMemory state
            | I32Store _ | I32Store8 _ | I32Store16 _ ->
                checkMemory state
                d <- d - 2
            | MemorySize ->
                checkMemory state
                d <- d + 1
                bumpDepth state d
            | MemoryGrow ->
                checkMemory state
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
            | CallIndirect(typeIdx, tableIdx) ->
                let target = indirectSignature state.Shape typeIdx tableIdx
                d <- d - target.Arity - 1
                if target.HasResult then
                    d <- d + 1
                    bumpDepth state d
            | Return -> live <- false
            | Unreachable -> live <- false
            | other -> reject (sprintf "instruction %A is not admitted by the baseline emitter" other)
        else
            scanDead state paramCount declared instr
    d, live

let private analyzeBody (paramCount: int) (declared: int) (sites: LoopSite[]) (calls: CallInfo[])
                        (shape: ModuleShape) (globals: GlobalType[]) (hasMemory: bool) (hasResult: bool)
                        (body: Instr list) : Analysis =
    let state =
        { MaxDepth = 0
          SiteCursor = 0
          Sites = sites
          Calls = calls
          Shape = shape
          Globals = globals
          HasMemory = hasMemory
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
      /// Types, canonical ids and fixed table length for indirect calls.
      Shape: ModuleShape
      /// Whether this body's function returns one i32 (false for void).
      HasResult: bool
      /// An exported memory backs each logical byte with a tagged Smi slot.
      Tagged: bool
      /// This module's checked page maximum (Validation.memoryMaxPages): the
      /// declared maximum clamped to the page policy cap. Private memory is
      /// reserved for exactly this many pages, so a grow never exceeds it.
      MaxPages: int
      Loops: Dictionary<Instr, LoopSiteUse>
      Exits: Dictionary<Instr, bool>
      /// Active construct frames; innermost at Frames.[top-1].
      Frames: FrameInfo[]
      mutable Depth: int
      mutable NextLabel: int
      /// Set when this body actually enters a `call_indirect`; gating keeps the
      /// three indirect trap stubs out of bodies that cannot reach them.
      mutable IndirectUsed: bool }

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

/// JB rel32. The shared encoder exposes signed branches only; a linear-memory
/// bound is unsigned, so the condition is encoded here (same 6-byte shape the
/// Chunk patches).
let private jbRel32 () = [| 0x0Fuy; 0x82uy; 0uy; 0uy; 0uy; 0uy |]

/// JA rel32 (unsigned above). Used for the grow page bound, which is unsigned
/// like the load/store address bound above.
let private jaRel32 () = [| 0x0Fuy; 0x87uy; 0uy; 0uy; 0uy; 0uy |]

/// Global slots live at [instance + GlobalsOffset + index*8] as the checked
/// tier addresses them; the emitter reads and writes the low i32 word.
let private emitGlobalGet (state: EmitState) index =
    state.Chunk.Emit(movRegMemDisp8 Reg.R11 Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.GlobalsOffset))
    state.Chunk.Emit(mov32RegMemDisp32 Reg.RAX Reg.R11 (int32 (index * 8)))
    pushValue state

let private emitGlobalSet (state: EmitState) index =
    state.Depth <- state.Depth - 1
    loadSlot state Reg.RAX state.Depth
    state.Chunk.Emit(movRegMemDisp8 Reg.R11 Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.GlobalsOffset))
    state.Chunk.Emit(movMemDisp32Reg32 Reg.R11 (int32 (index * 8)) Reg.RAX)

/// Load the instance's current page count into RAX: length in bytes, shifted.
/// Kept in one place for `memory.size` and `memory.grow`.
let private emitCurrentPages (chunk: Chunk) =
    chunk.Emit(movRegMemDisp8 Reg.RAX Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.MemoryLengthOffset))
    chunk.Emit(shrRegImm8 Reg.RAX 16uy)

/// `memory.size`. The page count is read per instruction, so a grow earlier in
/// the same invocation is visible to the very next size and the length is
/// always the one published for *this* instance.
let private emitMemorySize (state: EmitState) =
    emitCurrentPages state.Chunk
    pushValue state

/// `memory.grow`. The delta operand is an i32 whose WebAssembly meaning is an
/// unsigned page count, so it is loaded with a 32-bit move (zero-extending the
/// upper half) rather than sign-extended. `old + delta` is a 64-bit sum of two
/// values at most 2^32-1, so it cannot wrap; the unsigned comparison against
/// this module's checked maximum rejects -1 (0xFFFFFFFF), any high-bit delta
/// and every overflow with -1. A rejected grow changes neither the published
/// length nor any byte. A successful grow publishes `requested << 16` bytes and
/// returns the previous page count; the reserved backing was zeroed once at
/// instantiation, so the newly visible suffix is zero even if a later access in
/// this same invocation traps.
let private emitMemoryGrow (state: EmitState) =
    if state.Tagged then reject "memory.grow on exported Wasm memory is not admitted"
    let fail = newLabel state "grow_fail"
    let doneLabel = newLabel state "grow_done"
    // RAX keeps the previous page count to return on success.
    emitCurrentPages state.Chunk
    loadSlot state Reg.RCX (state.Depth - 1)
    state.Chunk.Emit(X64.movRegReg Reg.RDX Reg.RAX)
    state.Chunk.Emit(X64.addRegReg Reg.RDX Reg.RCX)
    state.Chunk.Emit(X64.cmpImm32 Reg.RDX (int32 state.MaxPages))
    state.Chunk.Jump(jaRel32 (), fail)
    state.Chunk.Emit(X64.shlImm Reg.RDX 16)
    state.Chunk.Emit(movMemDisp8Reg Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.MemoryLengthOffset) Reg.RDX)
    state.Chunk.Jump(X64.jmpRel32 0, doneLabel)
    state.Chunk.Label fail
    state.Chunk.Emit(X64.movImm32 Reg.RAX 0xFFFFFFFFu)
    state.Chunk.Label doneLabel
    // One result store at the join: success has the old count in RAX, failure -1.
    storeSlot state Reg.RAX (state.Depth - 1)

/// Compute the effective logical address and prove it before touching memory.
/// RAX = zero-extended u32 address + full unsigned static offset + width. The
/// offset cannot use ADD r64,imm32: that sign-extends its immediate, so
/// 0x80000000 would add -2^31. MOV r32,imm32 zero-extends instead. Every sum
/// is 64-bit and every operand is at most 2^32-1, so address + offset + width
/// never wraps. The current length is read from the instance for this access
/// (memory can be grown between accesses), and only after the unsigned check
/// `effective + width <= length` passes is the current base loaded. On tagged
/// backing the logical address is scaled by four only after the check.
let private emitCheckedBase (state: EmitState) (memArg: MemArg) (addressSlot: int) (widthBytes: int) =
    loadSlot state Reg.RAX addressSlot
    if memArg.Offset <> 0 then
        state.Chunk.Emit(X64.movImm32 Reg.R11 (uint32 memArg.Offset))
        state.Chunk.Emit(X64.addRegReg Reg.RAX Reg.R11)
    // RCX = last byte exclusive; RAX stays the logical address for the access.
    state.Chunk.Emit(X64.movRegReg Reg.RCX Reg.RAX)
    state.Chunk.Emit(X64.addImmBest Reg.RCX (int32 widthBytes))
    state.Chunk.Emit(movRegMemDisp8 Reg.R10 Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.MemoryLengthOffset))
    state.Chunk.Emit(X64.cmpRegReg Reg.R10 Reg.RCX)
    state.Chunk.Jump(jbRel32 (), "trapOutOfBounds")
    if state.Tagged then state.Chunk.Emit(shlRegImm8 Reg.RAX 2uy)
    state.Chunk.Emit(movRegMemDisp8 Reg.R11 Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.MemoryOffset))
    state.Chunk.Emit(X64.addRegReg Reg.R11 Reg.RAX)

/// An exported ArrayBuffer stores each logical byte in a 32-bit Smi slot:
/// (byte << 3) | 1. Decode low byte first, then OR each higher byte in place;
/// sign-extend the i32 result by a shift pair (32-bit ops zero the upper half).
let private emitTaggedLoad (state: EmitState) (widthBytes: int) (signed: bool) =
    state.Chunk.Emit(mov32RegMemDisp32 Reg.RAX Reg.R11 0)
    state.Chunk.Emit(shrRegImm8_32 Reg.RAX 3uy)
    for i in 1 .. widthBytes - 1 do
        state.Chunk.Emit(mov32RegMemDisp32 Reg.RCX Reg.R11 (int32 (i * 4)))
        state.Chunk.Emit(shrRegImm8_32 Reg.RCX 3uy)
        state.Chunk.Emit(shlRegImm8_32 Reg.RCX (byte (i * 8)))
        state.Chunk.Emit(orRegReg32 Reg.RAX Reg.RCX)
    if signed then
        let shift = byte (32 - 8 * widthBytes)
        state.Chunk.Emit(shlRegImm8_32 Reg.RAX shift)
        state.Chunk.Emit(sarRegImm8_32 Reg.RAX shift)

/// RDX holds the value. Write high byte first so a partial overwrite of RAX
/// cannot damage a byte not yet stored.
let private emitTaggedStore (state: EmitState) (widthBytes: int) =
    for i in widthBytes - 1 .. -1 .. 0 do
        state.Chunk.Emit(X64.movRegReg Reg.RAX Reg.RDX)
        if i <> 0 then state.Chunk.Emit(shrRegImm8_32 Reg.RAX (byte (i * 8)))
        state.Chunk.Emit(andImm32 Reg.RAX 255)
        state.Chunk.Emit(shlRegImm8_32 Reg.RAX 3uy)
        state.Chunk.Emit(X64.orImm32 Reg.RAX 1)
        state.Chunk.Emit(movMemDisp32Reg32 Reg.R11 (int32 (i * 4)) Reg.RAX)

/// Private memory is native bytes: the requested width at the checked base.
let private emitNativeLoad (state: EmitState) (widthBytes: int) (signed: bool) =
    match widthBytes, signed with
    | 4, _ -> state.Chunk.Emit(movReg32Mem Reg.RAX Reg.R11)
    | 1, false -> state.Chunk.Emit(movzxRegMemByte Reg.RAX Reg.R11)
    | 1, true -> state.Chunk.Emit(movsxRegMemByte Reg.RAX Reg.R11)
    | 2, false -> state.Chunk.Emit(movzxRegMemWord Reg.RAX Reg.R11)
    | 2, true -> state.Chunk.Emit(movsxRegMemWord Reg.RAX Reg.R11)
    | _ -> failwith "unreachable memory width"

/// Load: pop the address, leave the (extended) i32. The operand slot is reused.
let private emitMemoryLoad (state: EmitState) (memArg: MemArg) (widthBytes: int) (signed: bool) =
    emitCheckedBase state memArg (state.Depth - 1) widthBytes
    if state.Tagged then emitTaggedLoad state widthBytes signed
    else emitNativeLoad state widthBytes signed
    storeSlot state Reg.RAX (state.Depth - 1)

/// Store: value at Depth-1, address at Depth-2. Read the value first, prove the
/// full width, and only then write any byte.
let private emitMemoryStore (state: EmitState) (memArg: MemArg) (widthBytes: int) =
    loadSlot state Reg.RDX (state.Depth - 1)
    emitCheckedBase state memArg (state.Depth - 2) widthBytes
    if state.Tagged then emitTaggedStore state widthBytes
    else
        match widthBytes with
        | 4 -> state.Chunk.Emit(movMemReg32 Reg.R11 Reg.RDX)
        | 2 -> state.Chunk.Emit(movMemReg16 Reg.R11 Reg.RDX)
        | 1 -> state.Chunk.Emit(movMemReg8 Reg.R11 Reg.RDX)
        | _ -> failwith "unreachable memory width"
    state.Depth <- state.Depth - 2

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

/// The checked internal call frame, shared by direct and indirect calls:
/// arguments pushed in reverse (so parameter 0 lands at [rbp+40]), then
/// depth-1, the instance and the unused target slot. Arguments come straight
/// from this frame's operand slots; there is no scratch area, so a recursive
/// caller's operands stay in its own frame. Entry work/fuel are charged by the
/// callee's own guard, which is the same accounting as the checked tier's
/// guardEntry.
let private emitCallArguments (state: EmitState) (baseDepth: int) (arity: int) =
    for index in arity - 1 .. -1 .. 0 do
        state.Chunk.Emit(mov32RegMemDisp32 Reg.R10 Reg.RBP (slotOffset (baseDepth + index)))
        state.Chunk.Emit(X64.push Reg.R10)
    // Depth belongs to the call chain: the callee receives depth-1 and its
    // own entry guard traps CallDepth when that reaches zero.
    state.Chunk.Emit(movRegMemDisp8 Reg.R10 Reg.RBP 32y)
    state.Chunk.Emit(X64.subImmBest Reg.R10 1)
    state.Chunk.Emit(X64.push Reg.R10)
    state.Chunk.Emit(X64.push Reg.RBX)
    // The callee never reads its target slot.
    state.Chunk.Emit(pushImm8 0y)

/// Complete a call after the `call` instruction: check the invocation's trap
/// cell before any following instruction, propagate a callee trap, otherwise
/// discard the argument area and leave the result (if any) in its slot.
/// Skipping the rsp cleanup on the trap path is safe: emitEpilogue resets RSP
/// from RBP, so the pushed argument area is discarded.
let private emitCallResult (state: EmitState) (baseDepth: int) (arity: int) (hasResult: bool) =
    let ok = newLabel state "call_ok"
    state.Chunk.Emit(movRegMemDisp8 Reg.R10 Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.TrapOffset))
    state.Chunk.Emit(movReg32MemDisp8 Reg.R11 Reg.R10 0y)
    state.Chunk.Emit(testRegReg Reg.R11 Reg.R11)
    state.Chunk.Jump(X64.jeRel32 0, ok)
    state.Chunk.Jump(X64.jmpRel32 0, "trapPropagate")
    state.Chunk.Label ok
    state.Chunk.Emit(X64.addImm32 Reg.RSP (int32 (8 * (arity + 3))))
    state.Depth <- baseDepth
    if hasResult then
        storeSlot state Reg.RAX baseDepth
        state.Depth <- baseDepth + 1

/// Checked direct call to a function of this module, imported or defined. The
/// callee's body entry is read from the module descriptor table at
/// [instance + LinkTableOffset], 16-byte slots of (body pointer, canonical type
/// id), and entered with the shared call frame; an import's body then hands the
/// call to the host bridge.
let private emitCall (state: EmitState) (target: int) =
    let info =
        if target < 0 || target >= state.Calls.Length then
            reject (sprintf "call target %d is out of range" target)
        state.Calls.[target]
    let baseDepth = state.Depth - info.Arity
    emitCallArguments state baseDepth info.Arity
    state.Chunk.Emit(movRegMemDisp32 Reg.RAX Reg.RBX (int32 WasmEngine.ToIR.InstanceLayout.LinkTableOffset))
    state.Chunk.Emit(movRegMemDisp32 Reg.RAX Reg.RAX (int32 (target * 16)))
    state.Chunk.Emit(X64.callReg Reg.RAX)
    emitCallResult state baseDepth info.Arity info.HasResult

/// Checked indirect call through the fixed instance table. The table holds
/// 32-bit module function indices (-1 for null); the descriptor table holds
/// 16-byte (body entry, canonical type id) slots indexed by that function
/// index. Checks run before the value they guard touches: u32 bounds before
/// the table read, null before the descriptor, the canonical signature id
/// before the target entry is loaded. Traps use the same shared cell as a
/// callee trap and propagate exactly like a direct call.
let private emitCallIndirect (state: EmitState) (typeIdx: int) (tableIdx: int) =
    let target = indirectSignature state.Shape typeIdx tableIdx
    let arity = target.Arity
    let hasResult = target.HasResult
    let baseDepth = state.Depth - arity - 1
    state.IndirectUsed <- true
    // The table index is the top operand and its bit pattern is a u32: one
    // unsigned compare rejects 0xFFFFFFFF and every index at or past the end
    // of a zero-length table.
    loadSlot state Reg.RAX (state.Depth - 1)
    state.Chunk.Emit(X64.cmpImm32 Reg.RAX (int32 state.Shape.TableLength))
    state.Chunk.Jump(X64.jaeRel32 0, "trapTableBounds")
    state.Chunk.Emit(movRegMemDisp32 Reg.RCX Reg.RBX (int32 WasmEngine.ToIR.InstanceLayout.TableOffset))
    state.Chunk.Emit(movsxdRegMemSibDisp8 Reg.R10 Reg.RCX Reg.RAX 4 0y)
    // -1 is the null element; any real entry is a small non-negative index.
    state.Chunk.Emit(X64.cmpImm32 Reg.R10 -1)
    state.Chunk.Jump(X64.jeRel32 0, "trapNullElement")
    // descriptor = link table base + target*16
    state.Chunk.Emit(X64.shlImm Reg.R10 4)
    state.Chunk.Emit(movRegMemDisp32 Reg.RDX Reg.RBX (int32 WasmEngine.ToIR.InstanceLayout.LinkTableOffset))
    state.Chunk.Emit(X64.addRegReg Reg.RDX Reg.R10)
    // The stored id is the callee's canonical structural type, so duplicate
    // equal type entries match; the static id is this site's canonical index.
    state.Chunk.Emit(mov32RegMemDisp32 Reg.R11 Reg.RDX 8)
    state.Chunk.Emit(X64.cmpImm32 Reg.R11 (int32 state.Shape.Canonical.[typeIdx]))
    state.Chunk.Jump(X64.jneRel32 0, "trapSignatureMismatch")
    emitCallArguments state baseDepth arity
    state.Chunk.Emit(movRegMemDisp32 Reg.RAX Reg.RDX 0)
    state.Chunk.Emit(X64.callReg Reg.RAX)
    emitCallResult state baseDepth arity hasResult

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
            | GlobalGet index -> emitGlobalGet state index
            | GlobalSet index -> emitGlobalSet state index
            | I32Load memArg -> emitMemoryLoad state memArg 4 false
            | I32Load8S memArg -> emitMemoryLoad state memArg 1 true
            | I32Load8U memArg -> emitMemoryLoad state memArg 1 false
            | I32Load16S memArg -> emitMemoryLoad state memArg 2 true
            | I32Load16U memArg -> emitMemoryLoad state memArg 2 false
            | I32Store memArg -> emitMemoryStore state memArg 4
            | I32Store8 memArg -> emitMemoryStore state memArg 1
            | I32Store16 memArg -> emitMemoryStore state memArg 2
            | MemorySize -> emitMemorySize state
            | MemoryGrow -> emitMemoryGrow state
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
            | CallIndirect(typeIdx, tableIdx) ->
                emitCallIndirect state typeIdx tableIdx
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

/// An imported function is one unit in the same module index space and
/// descriptor table as a defined body, so a direct call, a fixed-table slot or
/// a re-export reaches it through the same descriptor. It runs the same entry
/// guard order as the checked pipeline (depth, work, then fuel) and then hands
/// the call to the instance's existing native host bridge through the
/// per-invocation packet: slot 0 names the import, slots 1..n carry its i32
/// arguments, and the published depth is this call's depth minus one, exactly
/// as the checked import unit does. The transfer uses the *same* hand-assembled
/// import trampoline the checked tier uses (`checkedBuiltins` in Compile.fs):
/// the instance is pushed as its single stack argument and the trampoline loads
/// the per-instance callback pointer, aligns the stack (adding the Windows
/// shadow space) and calls it. Reusing that adapter keeps one definition of the
/// boundary; this unit never re-implements or duplicates its prologue. The
/// bridge copies the arguments before entering user code and refreshes the
/// borrowed memory backing before it returns; every later linear-memory access
/// re-reads the instance, so a host `memory.grow` is visible. A host error or
/// trap sets the shared trap cell; this unit returns 0 without rewriting the
/// reason, so the entry that reaches managed code rethrows the original error.
/// No CPS unit or new host field is introduced.
let private emitImportUnit (charge: int) (index: int) (paramCount: int) (hasResult: bool)
                           (hostArity: int voption) (importAddr: int64) : byte[] * int * int =
    let chunk = Chunk()
    chunk.Label "body"
    emitBodyPrologue chunk 0
    emitEntryGuard chunk charge
    // args points at the invocation's packet; slot 0 is the import index.
    // A 64-bit store keeps the index whole when the packet slot is reused.
    chunk.Emit(movRegMemDisp8 Reg.R9 Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.ArgsOffset))
    chunk.Emit(X64.movImm32 Reg.RAX (uint32 index))
    chunk.Emit(movMemDisp32Reg Reg.R9 0 Reg.RAX)
    for argument in 0 .. paramCount - 1 do
        chunk.Emit(mov32RegMemDisp32 Reg.R10 Reg.RBP (paramOffset argument))
        chunk.Emit(movMemDisp32Reg32 Reg.R9 (int32 (8 * (argument + 1))) Reg.R10)
    // A call passes depth-1 and an import publishes depth-1 again, so an
    // import hop costs two levels of the shared depth allowance just as it
    // does on the checked tier.
    chunk.Emit(movRegMemDisp8 Reg.R10 Reg.RBP 32y)
    chunk.Emit(X64.subImmBest Reg.R10 1)
    chunk.Emit(movMemDisp8Reg Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.DepthOffset) Reg.R10)
    // Enter the shared hand-assembled import trampoline with the instance as
    // its single stack argument. The trampoline owns the callback-pointer load,
    // stack alignment and Windows shadow space; the epilogue restores RSP.
    chunk.Emit(X64.push Reg.RBX)
    chunk.Emit(X64.movImm64 Reg.RAX (uint64 importAddr))
    chunk.Emit(X64.callReg Reg.RAX)
    chunk.Emit(X64.addImm32 Reg.RSP 8)
    let returned = "importReturned"
    chunk.Emit(movRegMemDisp8 Reg.R10 Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.TrapOffset))
    chunk.Emit(movReg32MemDisp8 Reg.R11 Reg.R10 0y)
    chunk.Emit(testRegReg Reg.R11 Reg.R11)
    chunk.Jump(X64.jeRel32 0, returned)
    chunk.Jump(X64.jmpRel32 0, "trapPropagate")
    chunk.Label returned
    if not hasResult then chunk.Emit(xorRegReg32 Reg.RAX Reg.RAX)
    emitEpilogue chunk
    match hostArity with
    | ValueSome arity ->
        chunk.Label "main"
        emitHostEntry chunk arity
    | ValueNone -> ()
    emitTrap chunk "trapDepth" WasmEngine.ToIR.TrapReason.CallDepth
    emitTrap chunk "trapFuel" WasmEngine.ToIR.TrapReason.FuelExhausted
    chunk.Label "trapPropagate"
    chunk.Emit(xorRegReg32 Reg.RAX Reg.RAX)
    emitEpilogue chunk
    let labels, bytes = chunk.Finish()
    if not (labels.ContainsKey "body") then reject "baseline import body label was not emitted"
    let main =
        match hostArity with
        | ValueSome _ ->
            if not (labels.ContainsKey "main") then reject "baseline import entry labels were not emitted"
            labels.["main"]
        | ValueNone -> labels.["body"]
    bytes, labels.["body"], main

let private emitFunction (maxFrameBytes: int) (charge: int) (paramCount: int) (hasResult: bool)
                         (hostArity: int voption) (calls: CallInfo[]) (shape: ModuleShape)
                         (tagged: bool) (maxPages: int)
                         (analysis: Analysis) (body: Instr list) : byte[] * int * int =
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
          Shape = shape
          HasResult = hasResult
          Tagged = tagged
          MaxPages = maxPages
          Loops = analysis.Loops
          Exits = analysis.Exits
          Frames = Array.zeroCreate<FrameInfo> MaxControlNesting
          Depth = 0
          NextLabel = 0
          IndirectUsed = false }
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
    emitTrap chunk "trapOutOfBounds" WasmEngine.ToIR.TrapReason.OutOfBounds
    if state.IndirectUsed then
        emitTrap chunk "trapTableBounds" WasmEngine.ToIR.TrapReason.TableBounds
        emitTrap chunk "trapNullElement" WasmEngine.ToIR.TrapReason.NullElement
        emitTrap chunk "trapSignatureMismatch" WasmEngine.ToIR.TrapReason.SignatureMismatch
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

/// Compile every function (imports first, then defined bodies) as one checked
/// unit. The returned tuples are (native bytes, body entry offset, host entry
/// offset), matching the CPS chunk shape consumed by CompiledModule. A module
/// with imports needs the address of the shared import trampoline; it is read
/// only by import units, so a module without imports never has to materialize
/// it.
let compileValidated (validated: ValidatedModule) (maxFrameBytes: int) (maxEmittedBytes: int)
                     (importAddr: int64) =
    if isNull (box validated) then nullArg (nameof validated)
    let module' = WasmEngine.Validation.moduleAst validated
    let types = List.toArray module'.Types
    // Function imports populate the front of the module function index space
    // and the descriptor table. Only all-i32 parameters with no result or a
    // single i32 are admitted; a non-function import, a wide result (f64 and
    // friends) or a bad type index fails closed here rather than at runtime.
    let importSignatures =
        module'.Imports
        |> List.map (fun import ->
            match import.Desc with
            | ImportFunc typeIdx ->
                if typeIdx < 0 || typeIdx >= types.Length then
                    reject (sprintf "import %s.%s names type index %d out of range" import.Module import.Name typeIdx)
                let signature = types.[typeIdx]
                if not (List.forall ((=) I32) signature.Params) then
                    reject (sprintf "import %s.%s declares a non-i32 parameter" import.Module import.Name)
                match signature.Results with
                | [] | [ I32 ] -> signature
                | [ other ] -> reject (sprintf "import %s.%s result type %A is not admitted" import.Module import.Name other)
                | _ -> reject (sprintf "import %s.%s declares a multi-value result" import.Module import.Name)
            | _ -> reject (sprintf "import %s.%s is not a function" import.Module import.Name))
        |> List.toArray
    // MVP has at most one funcref table, already enforced by the decoder. The
    // instance table is fixed for its lifetime (no table.grow), so its length
    // is a compile-time constant carried in ModuleShape. Active element
    // segments are admitted as validated: constant i32 offsets into table 0 of
    // defined function indices. An element range past the declared minimum
    // leaves initialTable None; instantiation then raises TableBounds before
    // any body runs, exactly as the checked tier does.
    if module'.Tables.Length > 1 then
        reject "multiple tables are not admitted by the baseline emitter"
    for element in module'.Elements do
        if element.TableIdx <> 0 then
            reject (sprintf "element segment for table %d is not admitted" element.TableIdx)
        match element.Offset with
        | [ I32Const _ ] -> ()
        | _ -> reject "only constant element segment offsets are admitted"
    // MVP allows at most one memory; a second would make every access ambiguous.
    if module'.Memories.Length > 1 then
        reject "multiple memories are not admitted by the baseline emitter"
    let hasMemory = not module'.Memories.IsEmpty
    // An exported memory is the JS ArrayBuffer: one tagged Smi slot per byte.
    let tagged = module'.Exports |> List.exists (fun export -> export.Desc = ExportMem 0)
    // The same page maximum the checked tier uses, and the same one Compile
    // reserves backing for when the module grows: the declared maximum clamped
    // to the page policy cap. A grow that passes this bound stays inside the
    // reservation.
    let maxPages = WasmEngine.Validation.memoryMaxPages validated
    let globals = module'.Globals |> List.map (fun global' -> global'.Type) |> List.toArray
    for index, global' in Array.indexed globals do
        if global'.ValType <> I32 then
            reject (sprintf "global %d has type %A; the baseline emitter admits only i32" index global'.ValType)
    let signatures = validated.CallableSignatures
    let charges = WasmEngine.Validation.functionCharges validated
    let code = module'.Code
    let importCount = importSignatures.Length
    let tableLength =
        match WasmEngine.Validation.initialTable validated with
        | Some slots -> slots.Length
        | None -> 0
    // Canonical structural ids, computed once per module by the same helper
    // the descriptor table uses (first index of each equal signature).
    let shape : ModuleShape =
        { Types = types
          Canonical = WasmEngine.ToIR.canonicalTypeIds types
          Shapes = typeShapes types
          TableLength = tableLength }
    let count = importCount + code.Length
    if signatures.Length <> count then
        reject "baseline unit count does not match the module function index space"
    let chunks = Array.zeroCreate<struct (byte[] * int * int)> count
    // A direct call names its target by module function index, where imports
    // occupy the front exactly as they do in the descriptor table.
    let calls = Array.zeroCreate<CallInfo> count
    for importIndex, signature in Array.indexed importSignatures do
        calls.[importIndex] <-
            { Arity = signature.Params.Length
              HasResult = not signature.Results.IsEmpty }
    for definedIndex, func in List.indexed code do
        let signature = types.[func.TypeIdx]
        calls.[importCount + definedIndex] <-
            { Arity = signature.Params.Length
              HasResult = not signature.Results.IsEmpty }
    // A host entry is emitted only for a function exposed to the host (or to an
    // exported table); arity < 0 is a private caller-only index. The exposed
    // boundary must agree with the all-i32 type or it fails closed.
    let hostArityOf (signature: FuncType) (moduleIndex: int) =
        let callable = signatures.[moduleIndex]
        let paramCount = signature.Params.Length
        if callable.Arity < 0 then ValueNone
        else
            if callable.Arity <> paramCount || callable.F64ParameterMask <> 0
               || callable.I64ParameterMask <> 0
               || (match callable.Result with ValueNone -> false | ValueSome I32 -> false | _ -> true) then
                reject (sprintf "function %d host signature disagrees with its i32 type" moduleIndex)
            ValueSome paramCount
    if importCount > 0 && importAddr = 0L then
        reject "function imports require the host import trampoline"
    let mutable total = 0
    for importIndex, signature in Array.indexed importSignatures do
        let paramCount = signature.Params.Length
        let hostArity = hostArityOf signature importIndex
        let charge = charges.[importIndex]
        if charge <= 0 then reject (sprintf "import %d has no entry charge" importIndex)
        let bytes, body, main =
            emitImportUnit charge importIndex paramCount (not signature.Results.IsEmpty) hostArity importAddr
        total <- total + bytes.Length
        if total > maxEmittedBytes then
            reject (sprintf "native code exceeds the %d byte limit" maxEmittedBytes)
        chunks.[importIndex] <- struct (bytes, body, main)
    let mutable definedIndex = 0
    for func in code do
        let moduleIndex = importCount + definedIndex
        let signature = types.[func.TypeIdx]
        if not (List.forall ((=) I32) signature.Params) then
            reject (sprintf "function %d declares a non-i32 parameter" moduleIndex)
        match signature.Results with
        | [] | [I32] -> ()
        | _ -> reject (sprintf "function %d must return nothing or a single i32" moduleIndex)
        let paramCount = signature.Params.Length
        if paramCount <> calls.[moduleIndex].Arity then
            reject (sprintf "function %d call shape disagrees with its type" moduleIndex)
        let declared =
            func.Locals
            |> List.sumBy (fun local ->
                if local.Type <> I32 then
                    reject (sprintf "function %d declares a non-i32 local" moduleIndex)
                if local.Count < 0 then
                    reject (sprintf "function %d declares a negative local count" moduleIndex)
                local.Count)
        let hostArity = hostArityOf signature moduleIndex
        let charge = charges.[moduleIndex]
        if charge <= 0 then reject (sprintf "function %d has no entry charge" moduleIndex)
        let hasResult = not signature.Results.IsEmpty
        let sites = WasmEngine.Validation.functionLoopSites validated moduleIndex
        let analysis = analyzeBody paramCount declared sites calls shape globals hasMemory hasResult func.Body
        let bytes, body, main =
            emitFunction maxFrameBytes charge paramCount hasResult hostArity calls shape tagged maxPages analysis func.Body
        total <- total + bytes.Length
        if total > maxEmittedBytes then
            reject (sprintf "native code exceeds the %d byte limit" maxEmittedBytes)
        chunks.[moduleIndex] <- struct (bytes, body, main)
        definedIndex <- definedIndex + 1
    chunks, total
