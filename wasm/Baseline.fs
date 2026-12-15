/// Bounded, direct x64 baseline emitter for validated Wasm.
///
/// This is a deliberately small, self-contained cut: it lowers structured
/// control (block / loop / if-else / br / br_if / br_table / return /
/// unreachable), locals, `drop`, `select`, direct and fixed-table indirect
/// calls, function imports, i32/i64/f32/f64 constants, globals and typed
/// `global.get`/`global.set`, `memory.size`/`memory.grow`, and the typed
/// value transport every one of those needs directly to x64.
///
/// Numeric, conversion and memory instruction families are emitted by the
/// opcode-family helpers (`BaselineInteger`, `BaselineFloat`, `BaselineMemory`)
/// over the shared raw 64-bit slot context in `BaselineCore`. This file owns
/// admission, the scan, the frame, all value movement, and every entry:
///
/// * Every operand slot, parameter and local is eight bytes. A value is raw
///   bits; a 32-bit value occupies the low 32 bits and its upper half is never
///   treated as part of the value (all 32-bit transfers use 32-bit moves).
///   That makes i32 and i64/f32/f64 transport symmetric through locals, the
///   operand stack, branch arguments, call arguments/results, import packets,
///   and the host entry packet.
/// * Direct calls use the module descriptor slot of their (exported or
///   private) target and pass each argument at its declared width in the
///   checked internal frame. `call_indirect` checks a u32 table index against
///   the fixed length, reads the slot as a module function index, rejects -1,
///   then compares the target descriptor's canonical structural type id with
///   the site's before entering the same body entry a direct call uses.
/// * Function imports share that index space and descriptor table. An import
///   unit runs the same entry guard and hands the call to the instance's
///   native host bridge through the per-invocation packet, using the *same*
///   hand-assembled import trampoline as the checked tier. The call word is
///   symbolic (`mov rax, imm64` carrying the import symbol, then `call rax`)
///   so a cold artifact carries a relocatable slot, never a compiler-process
///   address.
/// * Only empty or single-value block types are admitted, and every block
///   type is a value type (the validating decoder never produces a type-index
///   block type). Multi-value results are rejected by name.
///
/// Anything else is rejected by name; there is no lowering through IR, CPS or
/// the optimizing code generator, and no fallback to those tiers.
///
/// Loop headers consume the validated loop-site metadata produced by
/// WasmEngine.Validation (stable per-function site ids plus the operand-stack
/// height at the header). Emission is one linear walk over the validated body
/// plus one linear pre-pass for bounds; operand values live in fixed frame
/// slots indexed by their absolute stack depth, so no code or stack is copied
/// per node.
///
/// Opt-in tier-up: when `WasmEngine.TierUp.HotOptions` asks for it, a body
/// gains a pre-prologue published-entry check (hot call), an entry countdown
/// after the prologue and before the baseline guard (so entry k+1 publishes
/// and transfers without running that guard), and a per-loop taken-backedge
/// trampoline that pays the loop's fuel charge, counts taken edges and can
/// transfer live state to a CPS side entry. The baseline route keeps no enter
/// count or trace: the published CPS entry observes its own entries.
/// Everything else - exports, table wrappers, direct and indirect descriptors
/// - reaches the same `body`, so the published entry is the single stable
/// dispatch point. With no options those bytes are not emitted at all: forced
/// baseline is unchanged.
module WasmEngine.Baseline

open System
open System.Collections.Generic
open System.Buffers.Binary
open Js.Asm.Encoding
open Js.Asm.X64Codec
open WasmEngine.Ast
open WasmEngine.BaselineCore
open WasmEngine.Validation
open WasmEngine.WasmIR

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

/// The validator rejects nesting deeper than its implementation limit
/// (10,000); this bound only fails closed. Active frames are kept in an array
/// with a top index that doubles when full: push/pop and target lookup are
/// O(1) per branch.
[<Literal>]
let private MaxControlNesting = 10000

let private grownFrames (frames: 'a[]) =
    let grown = Array.zeroCreate<'a> (frames.Length * 2)
    Array.blit frames 0 grown 0 frames.Length
    grown

/// Read once per compilation. An invalid non-empty value is a configuration
/// error, not a silent fallback to the default tier.
let forcedTier () : Tier voption =
    match Environment.GetEnvironmentVariable "WASM_TIER" with
    | null | "" -> ValueNone
    | "baseline" -> ValueSome Tier.Baseline
    | "cps" -> ValueSome Tier.Cps
    | value -> invalidOp (sprintf "Unsupported WASM_TIER value '%s' (expected 'baseline' or 'cps')" value)

// ============================================================================
// Admission and body analysis
// ============================================================================

/// One symbolic external call site in emitted bytes: `Offset` is the byte
/// offset of the 12-byte `mov rax, imm64; call rax` adapter slot and `Symbol`
/// is 1 (link adapter) or 2 (import trampoline). The baseline imports only ever
/// use symbol 2.
type BaselinePatch = System.ValueTuple<int, int64>

/// One compiled function unit: native bytes, body entry offset, host entry
/// offset (equal to body for a private unit), and the external call sites the
/// artifact writer must relocate.
type BaselineUnit = System.ValueTuple<byte[], int, int, BaselinePatch[]>

/// Opt-in runtime tiering facts carried through baseline emission. The managed
/// tier runtime owns the shared table (pointed to by the instance) and the hook
/// thunk; the emitter only counts in a record, calls the thunk, and transfers
/// to a published entry. With no options the emitted bytes are exactly the
/// ordinary baseline shape and no new instance offset is referenced.
type private HotEmit =
    { /// Process-wide opt-in policy (`WASM_HOT_CALL` / `WASM_HOT_BACKEDGE`).
      Options: WasmEngine.TierUp.HotOptions
      /// This body's module function index (imports first).
      FunctionIndex: int
      /// Module function count, needed to place loop records.
      FunctionCount: int
      /// Module-wide loop ordinal keyed by (functionIndex, validated SiteId).
      LoopOrdinals: Dictionary<struct (int * int), int> }

/// Byte offset of this function's record in the shared tier table. Records are
/// `TierUp.RecordWords` words: +0 countdown, +8 published entry, +16 key,
/// +24 enter count (owned by the published CPS entry, never the baseline).
let private hotFunctionBase (hot: HotEmit) =
    WasmEngine.TierUp.functionRecordWord hot.FunctionIndex * 8
/// Byte offset of a loop record: +0 countdown, +8 published side entry,
/// +16 key, +24 enter count (owned by the published side entry).
let private hotLoopBase (hot: HotEmit) (ordinal: int) =
    WasmEngine.TierUp.loopRecordWord hot.FunctionCount ordinal * 8



/// Static shape of one direct-call target, taken from its validated type.
type private CallInfo =
    { Params: ValType[]
      Result: ValType voption }

/// Compile-time facts of one type entry, used by `call_indirect`.
type private TypeShape =
    { Params: ValType[]
      Result: ValType voption }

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

/// Admit one function result list. The baseline carries exactly one value of
/// any numeric type; multi-value results are rejected by name.
let private resultType (results: ValType list) : ValType voption =
    match results with
    | [] -> ValueNone
    | [ t ] -> ValueSome t
    | _ -> reject "multi-value results are not admitted"

let private typeShapes (types: FuncType[]) : TypeShape[] =
    types
    |> Array.map (fun signature ->
        { Params = List.toArray signature.Params
          Result = resultType signature.Results })

/// Resolve the static signature of a `call_indirect` site. Runs for dead code
/// too, so a wide signature named only by an unreachable indirect call is still
/// type-checked rather than silently dropped.
let private indirectSignature (shape: ModuleShape) (typeIdx: int) (tableIdx: int) : TypeShape =
    if tableIdx <> 0 then
        reject (sprintf "call_indirect table index %d is not admitted" tableIdx)
    if typeIdx < 0 || typeIdx >= shape.Shapes.Length then
        reject (sprintf "call_indirect type index %d is out of range" typeIdx)
    shape.Shapes.[typeIdx]

type private Analysis =
    { MaxDepth: int
      DeclaredLocals: int
      UsesMemory: bool
      // Keyed by reference identity of the loop at the validated code tail.
      Loops: Dictionary<Instr, int>
      Sites: LoopSite[]
      // Keyed by reference identity of a Block/Loop/If node.
      Exits: Dictionary<Instr, bool> }

/// Admit a block type. Every value type is admitted; a type-index block type
/// (which the validating decoder never produces) fails closed.
let private blockResult = function
    | BlockEmpty -> ValueNone
    | BlockVal t -> ValueSome t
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
      mutable LoopsScanned: int
      Sites: LoopSite[]
      /// Shape of every defined function, indexed by module function index.
      Calls: CallInfo[]
      /// Types, canonical ids and fixed table length for indirect calls.
      Shape: ModuleShape
      /// Declared globals in module index order; global imports are not admitted.
      Globals: GlobalType[]
      /// Whether the module declares linear memory.
      HasMemory: bool
      mutable UsesMemory: bool
      Loops: Dictionary<Instr, int>
      /// Keyed by reference identity of a Block/Loop/If node: whether control
      /// can reach the code just after that construct (fallthrough or a branch
      /// to its own end label).
      Exits: Dictionary<Instr, bool>
      /// Active construct frames; innermost at Frames.[top-1]. Grows with nesting.
      mutable Frames: ScanFrame[] }

let private bumpDepth (state: ScanState) (depth: int) =
    if depth > state.MaxDepth then state.MaxDepth <- depth

/// Check this loop against the authoritative site selected by instruction identity.
let private recordLoop (state: ScanState) (instr: Instr) (reachable: bool) (floor: int) (hasResult: ValType voption) =
    let site =
        match state.Loops.TryGetValue instr with
        | true, index -> state.Sites.[index]
        | _ -> reject "validated loop-site metadata is missing a loop"
    if reachable <> site.Reachable then
        reject (sprintf "loop site %d reachability disagrees with validation" site.SiteId)
    if reachable then
        if site.StackHeight <> floor then
            reject (sprintf "loop site %d header height %d disagrees with %d" site.SiteId site.StackHeight floor)
        if site.Result <> hasResult then
            reject (sprintf "loop site %d result type disagrees with the body" site.SiteId)
    state.LoopsScanned <- state.LoopsScanned + 1

/// Resolve a direct-call target's validated shape.
let private callInfo (state: ScanState) target =
    if target < 0 || target >= state.Calls.Length then
        reject (sprintf "call target %d is out of range" target)
    state.Calls.[target]

/// A global access is admitted only for an in-range global, and a write only
/// when the global is mutable. This runs for dead code too, so a global this
/// emitter cannot honour fails the whole body.
let private checkGlobal (state: ScanState) (index: int) (writing: bool) =
    if index < 0 || index >= state.Globals.Length then
        reject (sprintf "global index %d is out of range" index)
    let global' = state.Globals.[index]
    if writing && not global'.Mutable then
        reject (sprintf "global %d is immutable and cannot be written" index)

/// A linear-memory access (a load, store, `memory.size` or `memory.grow`)
/// requires a declared memory. The validated AST keeps the u32 static offset as
/// an int32 bit pattern (Validation.memarg), so the checked base consumes it
/// with `uint32` exactly as the checked tier does; 0x80000000 must stay 2^31
/// rather than become -2^31.
let private checkMemory (state: ScanState) =
    if not state.HasMemory then
        reject "a linear-memory access requires a declared memory"

/// Classify a numeric, conversion or memory instruction by its family helper.
let private opInfo (instr: Instr) : OpInfo voption =
    match BaselineMemory.classify instr with
    | ValueSome info -> ValueSome info
    | ValueNone ->
        match BaselineAtomic.classify instr with
        | ValueSome info -> ValueSome info
        | ValueNone ->
            match BaselineInteger.classify instr with
            | ValueSome info -> ValueSome info
            | ValueNone -> BaselineFloat.classify instr

/// Admissibility of a single dead instruction; the sequence walker still
/// visits every nested dead instruction and records its loops in preorder.
let private scanDead (state: ScanState) (paramCount: int) (declared: int) (instr: Instr) =
    match instr with
    | Nop | Unreachable | Return | Br _ | BrIf _ | BrTable _ | Drop | Select -> ()
    | I32Const _ | I64Const _ | F32Const _ | F64Const _ -> ()
    | LocalGet index | LocalSet index | LocalTee index -> noteLocal paramCount declared index
    | GlobalGet index -> checkGlobal state index false
    | GlobalSet index -> checkGlobal state index true
    | MemorySize | MemoryGrow -> checkMemory state
    | Call target -> callInfo state target |> ignore
    | CallIndirect(typeIdx, tableIdx) -> indirectSignature state.Shape typeIdx tableIdx |> ignore
    | Block(bt, _) | If(bt, _, _) -> blockResult bt |> ignore
    | Loop(bt, _) -> recordLoop state instr false -1 (blockResult bt)
    | other ->
        match opInfo other with
        | ValueSome _ -> ()
        | ValueNone -> reject (sprintf "instruction %A is not admitted by the baseline emitter" other)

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
    if top >= MaxControlNesting then reject "control nesting exceeds the baseline frame table"
    if top >= state.Frames.Length then state.Frames <- grownFrames state.Frames
    state.Frames.[top] <- frame

type private ScanFinish =
    | ScanExit of Instr * int * Instr list
    | ScanOtherArm of int * Instr list
    | ScanJoin of bool

/// Linear structured walk: validates admissibility, records the maximum
/// operand depth and the declared-local bound, matches every Loop node to its
/// validated site metadata in pre-order, and computes whether each construct
/// can reach its continuation. Reachability is the join the validator uses:
/// - block: body falls through, or a branch targets the block's end;
/// - if: either arm falls through, or a branch targets the if's end;
/// - loop: the body falls through (a branch to the label is a backedge).
let private scanSeq (state: ScanState) (paramCount: int) (declared: int) (incoming: bool) (depth: int)
                    (initialTop: int) (instrs: Instr list) : int * bool =
    let pending = Stack<ScanFinish>()
    let mutable top = initialTop
    let mutable code = instrs
    let mutable d = depth
    let mutable live = incoming
    let enter instr kind result floor body =
        pushFrame state top { Kind = kind; ExitTaken = false }
        pending.Push(ScanExit(instr, floor + (if ValueOption.isSome result then 1 else 0), code))
        top <- top + 1
        code <- body
        d <- floor
    while not code.IsEmpty || pending.Count <> 0 do
        match code with
        | [] ->
            match pending.Pop() with
            | ScanOtherArm(floor, no) ->
                pending.Push(ScanJoin live)
                code <- no
                d <- floor
                live <- true
            | ScanJoin thenLive -> live <- thenLive || live
            | ScanExit(instr, afterDepth, rest) ->
                top <- top - 1
                let frame = state.Frames.[top]
                live <- live || (frame.Kind <> FLoop && frame.ExitTaken)
                state.Exits.[instr] <- live
                d <- afterDepth
                bumpDepth state d
                code <- rest
        | _ when not live ->
            iterInstrsWithDepth (fun _ instr -> scanDead state paramCount declared instr) code
            code <- []
        | instr :: rest ->
            code <- rest
            match instr with
            | Nop -> ()
            | I32Const _ | I64Const _ | F32Const _ | F64Const _ ->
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
            | MemorySize ->
                checkMemory state
                state.UsesMemory <- true
                d <- d + 1
                bumpDepth state d
            | MemoryGrow ->
                checkMemory state
                state.UsesMemory <- true
            | Drop -> d <- d - 1
            | Select -> d <- d - 2
            | Block(bt, body) ->
                enter instr FBlock (blockResult bt) d body
            | Loop(bt, body) ->
                let result = blockResult bt
                recordLoop state instr true d result
                enter instr FLoop result d body
            | If(bt, yes, no) ->
                let floor = d - 1
                enter instr FIf (blockResult bt) floor yes
                pending.Push(ScanOtherArm(floor, no))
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
                d <- d - info.Params.Length
                if info.Result.IsSome then
                    d <- d + 1
                    bumpDepth state d
            | CallIndirect(typeIdx, tableIdx) ->
                let target = indirectSignature state.Shape typeIdx tableIdx
                d <- d - target.Params.Length - 1
                if target.Result.IsSome then
                    d <- d + 1
                    bumpDepth state d
            | Return -> live <- false
            | Unreachable -> live <- false
            | other ->
                match BaselineMemory.classify other with
                | ValueSome info ->
                    state.UsesMemory <- true
                    d <- d - info.Pops + info.Pushes
                    if info.Pushes > 0 then bumpDepth state d
                | ValueNone ->
                    match BaselineAtomic.classify other with
                    | ValueSome info ->
                        if BaselineAtomic.usesMemory other then state.UsesMemory <- true
                        d <- d - info.Pops + info.Pushes
                        if info.Pushes > 0 then bumpDepth state d
                    | ValueNone ->
                        match opInfo other with
                        | ValueSome info ->
                            d <- d - info.Pops + info.Pushes
                            if info.Pushes > 0 then bumpDepth state d
                        | ValueNone -> reject (sprintf "instruction %A is not admitted by the baseline emitter" other)
    d, live

let private analyzeBody (paramCount: int) (declared: int) (sites: LoopSite[]) (calls: CallInfo[])
                        (shape: ModuleShape) (globals: GlobalType[]) (hasMemory: bool) (hasResult: ValType voption)
                        (body: Instr list) : Analysis =
    let loops = Dictionary<Instr, int>(HashIdentity.Reference)
    for index in 0 .. sites.Length - 1 do
        let site = sites.[index]
        if site.SiteId <> index then
            reject "validated loop-site metadata is out of order"
        match site.Code with
        | (Loop _ as instr) :: _ when loops.TryAdd(instr, index) -> ()
        | _ -> reject "validated loop-site code is invalid or duplicated"
    let state =
        { MaxDepth = 0
          LoopsScanned = 0
          Sites = sites
          Calls = calls
          Shape = shape
          Globals = globals
          HasMemory = hasMemory
          UsesMemory = false
          Loops = loops
          Exits = Dictionary<Instr, bool>(HashIdentity.Reference)
          Frames = Array.zeroCreate<ScanFrame> 16 }
    let finalDepth, live = scanSeq state paramCount declared true 0 0 body
    let expected = if hasResult.IsSome then 1 else 0
    if live && finalDepth <> expected then
        reject (sprintf "body leaves %d operand values, expected exactly %d" finalDepth expected)
    if state.LoopsScanned <> sites.Length then
        reject "validated loop-site metadata did not cover every loop"
    { MaxDepth = max 1 state.MaxDepth
      DeclaredLocals = declared
      UsesMemory = state.UsesMemory
      Loops = state.Loops
      Sites = sites
      Exits = state.Exits }

// ============================================================================
// Emission
// ============================================================================

let private contextRegister () =
    // Managed -> native boundary, not our internal convention.
    if OperatingSystem.IsWindows() then Reg.RCX else Reg.RDI

/// Parameter i of this body, at the checked internal calling-convention slot.
let private paramOffset (index: int) = 40 + 8 * index
/// Declared local j (after all parameters in Wasm local index space).
let private localOffset (maxDepth: int) (index: int) = -(16 + 8 * maxDepth + 8 * index)

type private FrameInfo =
    { Kind: FrameKind
      Floor: int
      Result: ValType voption
      EndLabel: string
      /// Branch target. For a loop with an opt-in taken-backedge transfer this
      /// is the per-loop backedge trampoline, not the header label.
      StartLabel: string }

type private EmitState =
    { Ctx: EmitContext
      MaxDepth: int
      ParamCount: int
      CacheMem: bool
      FrameBytes: int
      /// Parameter types followed by declared-local types.
      LocalTypes: ValType[]
      /// Shape of every defined function, indexed by module function index.
      Calls: CallInfo[]
      /// Types, canonical ids and fixed table length for indirect calls.
      Shape: ModuleShape
      /// Declared global types in module index order.
      Globals: GlobalType[]
      /// This body's result type (ValueNone for void).
      ResultType: ValType voption
      Loops: Dictionary<Instr, int>
      Sites: LoopSite[]
      Exits: Dictionary<Instr, bool>
      /// Active construct frames; innermost at Frames.[top-1]. Grows with nesting.
      mutable Frames: FrameInfo[]
      mutable NextLabel: int
      /// Set when this body actually enters a `call_indirect`; gating keeps the
      /// three indirect trap stubs out of bodies that cannot reach them.
      mutable IndirectUsed: bool
      /// Import-trampoline call sites emitted inside this body (host memory.grow).
      Patches: ResizeArray<BaselinePatch>
      /// Opt-in tiering plan for this body; ValueNone emits ordinary bytes.
      Hot: HotEmit voption }

let private newLabel (state: EmitState) (prefix: string) =
    state.NextLabel <- state.NextLabel + 1
    sprintf "%s_%d" prefix state.NextLabel

let private loadSlot (state: EmitState) (reg: Reg) (index: int) = loadValue state.Ctx reg index

let private localType (state: EmitState) (index: int) =
    if index < 0 || index >= state.LocalTypes.Length then
        reject (sprintf "local index %d is out of range" index)
    state.LocalTypes.[index]

let private localOffsetOf (paramCount: int) (maxDepth: int) (index: int) =
    if index < paramCount then paramOffset index
    else localOffset maxDepth (index - paramCount)

let private storeLocalFromReg (chunk: Chunk) (target: int) (t: ValType) (reg: Reg) =
    if widthOf t = 4 then chunk.Emit(movMemRbpReg32 target reg)
    else chunk.Emit(movMemRbpReg target reg)

let private emitLocalGet (state: EmitState) index =
    let t = localType state index
    pushLocalRef state.Ctx t index

let private emitStoreTopToLocal (state: EmitState) (index: int) (t: ValType) (slot: int) =
    let target = localOffsetOf state.ParamCount state.MaxDepth index
    let chunk = state.Ctx.Chunk
    let is64 = widthOf t = 8
    match state.Ctx.Locs.[slot] with
    | InGp r -> storeLocalFromReg chunk target t r
    | InXmm x -> chunk.Emit(if is64 then movsdRbpXmm target x else movssRbpXmm target x)
    | Const32 u when not is64 ->
        if target >= -128 && target <= 127 then
            chunk.Emit(movMemDisp8Imm32_32 Reg.RBP (int8 target) (int32 u))
        else
            chunk.Emit(movMemDisp32Imm32_32 Reg.RBP target (int32 u))
    | _ ->
        if is64 then loadRaw state.Ctx Reg.RAX slot else loadRaw32 state.Ctx Reg.RAX slot
        storeLocalFromReg chunk target t Reg.RAX

let private emitLocalSet (state: EmitState) index =
    let t = localType state index
    let slot = state.Ctx.Depth - 1
    if state.Ctx.Locs.[slot] = LocalRef index then
        popN state.Ctx 1
    else
        flushLocalRefs state.Ctx index slot
        emitStoreTopToLocal state index t slot
        popN state.Ctx 1

let private emitLocalTee (state: EmitState) index =
    let t = localType state index
    let slot = state.Ctx.Depth - 1
    if state.Ctx.Locs.[slot] <> LocalRef index then
        flushLocalRefs state.Ctx index slot
        emitStoreTopToLocal state index t slot

/// JB rel32. The shared encoder exposes signed branches only; a linear-memory
/// bound is unsigned, so the condition is encoded here (same 6-byte shape the
/// Chunk patches).
let private jbRel32 () = [| 0x0Fuy; 0x82uy; 0uy; 0uy; 0uy; 0uy |]

/// JA rel32 (unsigned above). Used for the grow page bound, which is unsigned
/// like the load/store address bound above.
let private jaRel32 () = [| 0x0Fuy; 0x87uy; 0uy; 0uy; 0uy; 0uy |]

/// Global slots live at [instance + GlobalsOffset + index*8] as the checked
/// tier addresses them; the emitter moves the declared width.
let private emitGlobalGet (state: EmitState) index =
    let t = state.Globals.[index].ValType
    state.Ctx.Chunk.Emit(movRegMemDisp8 Reg.R11 Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.GlobalsOffset))
    if widthOf t = 4 then
        state.Ctx.Chunk.Emit(mov32RegMemDisp32 Reg.RAX Reg.R11 (int32 (index * 8)))
    else
        state.Ctx.Chunk.Emit(movRegMemDisp32 Reg.RAX Reg.R11 (int32 (index * 8)))
    pushRax state.Ctx t

let private emitGlobalSet (state: EmitState) index =
    let t = state.Globals.[index].ValType
    let slot = state.Ctx.Depth - 1
    (if widthOf t = 4 then loadRaw32 state.Ctx Reg.RAX slot else loadRaw state.Ctx Reg.RAX slot)
    state.Ctx.Chunk.Emit(movRegMemDisp8 Reg.R11 Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.GlobalsOffset))
    if widthOf t = 4 then
        state.Ctx.Chunk.Emit(movMemDisp32Reg32 Reg.R11 (int32 (index * 8)) Reg.RAX)
    else
        state.Ctx.Chunk.Emit(movMemDisp32Reg Reg.R11 (int32 (index * 8)) Reg.RAX)
    popN state.Ctx 1

/// Load the instance's current page count into RAX: length in bytes, shifted.
/// Kept in one place for `memory.size` and `memory.grow`.
let private emitCurrentPages (chunk: Chunk) (cacheMem: bool) (isShared: bool) =
    if isShared then
        chunk.Emit(movRegMemDisp8 Reg.RAX Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.SharedLengthPtrOffset))
        chunk.Emit(movRegMem Reg.RAX Reg.RAX)
    elif cacheMem then
        chunk.Emit(X64.movRegReg Reg.RAX Reg.R13)
    else
        chunk.Emit(movRegMemDisp8 Reg.RAX Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.MemoryLengthOffset))
    chunk.Emit(shrRegImm8 Reg.RAX 16uy)

/// `memory.size`. The page count is read per instruction, so a grow earlier in
/// the same invocation is visible to the very next size and the length is
/// always the one published for *this* instance.
let private emitMemorySize (state: EmitState) =
    emitCurrentPages state.Ctx.Chunk state.CacheMem state.Ctx.Memory.IsShared
    pushRax state.Ctx I32

let private emitReloadMemCache (chunk: Chunk) (cacheMem: bool) =
    if cacheMem then
        chunk.Emit(movRegMemDisp8 Reg.R12 Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.MemoryOffset))
        chunk.Emit(movRegMemDisp8 Reg.R13 Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.MemoryLengthOffset))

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
    if state.Ctx.Memory.IsShared then
        let maxPages = state.Ctx.Memory.MaxPages
        let retry = newLabel state "grow_cas_retry"
        let fail = newLabel state "grow_fail"
        let doneLabel = newLabel state "grow_done"
        let chunk = state.Ctx.Chunk
        flushAll state.Ctx
        loadRaw32 state.Ctx Reg.RCX (state.Ctx.Depth - 1)
        chunk.Emit(movRegMemDisp8 Reg.R11 Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.SharedLengthPtrOffset))
        chunk.Emit(movRegMem Reg.RAX Reg.R11)
        chunk.Label retry
        chunk.Emit(X64.movRegReg Reg.R10 Reg.RAX)
        chunk.Emit(X64.shrImm Reg.R10 16)
        chunk.Emit(X64.movRegReg Reg.RDX Reg.R10)
        chunk.Emit(X64.addRegReg Reg.RDX Reg.RCX)
        chunk.Emit(X64.cmpImm32 Reg.RDX (int32 maxPages))
        chunk.Jump(jaRel32 (), fail)
        chunk.Emit(X64.shlImm Reg.RDX 16)
        chunk.Emit(lockCmpxchgMemReg 8 Reg.R11 Reg.RDX)
        chunk.Jump(X64.jneRel32 0, retry)
        chunk.Emit(X64.movRegReg Reg.RAX Reg.R10)
        chunk.Emit(movMemDisp8Reg Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.MemoryLengthOffset) Reg.RDX)
        chunk.Jump(X64.jmpRel32 0, doneLabel)
        chunk.Label fail
        chunk.Emit(X64.movImm32 Reg.RAX 0xFFFFFFFFu)
        chunk.Label doneLabel
        popN state.Ctx 1
        pushRax state.Ctx I32
    elif state.Ctx.Memory.HostMemory then
        let chunk = state.Ctx.Chunk
        flushAll state.Ctx
        chunk.Emit(movRegMemDisp8 Reg.R9 Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.ArgsOffset))
        chunk.Emit(X64.movImm64 Reg.RAX 0xFFFFFFFFFFFFFFFFUL)
        chunk.Emit(movMemDisp32Reg Reg.R9 0 Reg.RAX)
        loadRaw32 state.Ctx Reg.R10 (state.Ctx.Depth - 1)
        chunk.Emit(movMemDisp32Reg Reg.R9 8 Reg.R10)
        chunk.Emit(movRegMemDisp8 Reg.R10 Reg.RBP 32y)
        chunk.Emit(X64.subImmBest Reg.R10 1)
        chunk.Emit(movMemDisp8Reg Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.DepthOffset) Reg.R10)
        chunk.Emit(X64.push Reg.RBX)
        let patchOffset = chunk.Position
        chunk.Emit(X64.movImm64 Reg.RAX 2UL)
        chunk.Emit(X64.callReg Reg.RAX)
        chunk.Emit(X64.addImm32 Reg.RSP 8)
        state.Patches.Add(struct (patchOffset, 2L))
        chunk.Emit(movRegMemDisp8 Reg.R10 Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.TrapOffset))
        chunk.Emit(movReg32MemDisp8 Reg.R11 Reg.R10 0y)
        chunk.Emit(testRegReg Reg.R11 Reg.R11)
        chunk.Jump(X64.jneRel32 0, "trapPropagate")
        emitReloadMemCache chunk state.CacheMem
        popN state.Ctx 1
        pushRax state.Ctx I32
    else
        let maxPages = state.Ctx.Memory.MaxPages
        let fail = newLabel state "grow_fail"
        let doneLabel = newLabel state "grow_done"
        let chunk = state.Ctx.Chunk
        flushAll state.Ctx
        // RAX keeps the previous page count to return on success.
        emitCurrentPages chunk state.CacheMem false
        loadRaw32 state.Ctx Reg.RCX (state.Ctx.Depth - 1)
        chunk.Emit(X64.movRegReg Reg.RDX Reg.RAX)
        chunk.Emit(X64.addRegReg Reg.RDX Reg.RCX)
        chunk.Emit(X64.cmpImm32 Reg.RDX (int32 maxPages))
        chunk.Jump(jaRel32 (), fail)
        chunk.Emit(X64.shlImm Reg.RDX 16)
        chunk.Emit(movMemDisp8Reg Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.MemoryLengthOffset) Reg.RDX)
        if state.CacheMem then chunk.Emit(X64.movRegReg Reg.R13 Reg.RDX)
        chunk.Jump(X64.jmpRel32 0, doneLabel)
        chunk.Label fail
        chunk.Emit(X64.movImm32 Reg.RAX 0xFFFFFFFFu)
        chunk.Label doneLabel
        popN state.Ctx 1
        pushRax state.Ctx I32

// The address stays in RAX for the successful access. Compare the length
// in memory against the exclusive end in RCX, so JB still takes the trap.
let private lengthAgainstEnd =
    [| 0x48uy; 0x39uy; 0x4Buy; byte (int8 WasmEngine.ToIR.InstanceLayout.MemoryLengthOffset) |] // cmp [rbx+disp8],rcx
let private leaRcxRaxWidth =
    Array.init 9 (fun width -> [| 0x48uy; 0x8Duy; 0x48uy; byte width |])
let private taggedBaseAddress = leaRegSib Reg.RAX Reg.R11 Reg.RAX 4
let private checkedEndAndLength =
    Array.init 9 (fun width -> Array.append [| 0x48uy; 0x8Duy; 0x48uy; byte width |] lengthAgainstEnd) // lea rcx,[rax+width]; cmp

/// Compute the effective logical address and prove it before touching memory.
let private emitCheckedBaseCore (ctx: EmitContext) (cacheMem: bool) (tagged: bool) (isShared: bool) (checkAlign: bool)
                                (memArg: MemArg) (addressSlot: int) (widthBytes: int) =
    let chunk = ctx.Chunk
    match ctx.Locs.[addressSlot] with
    | Const32 c ->
        let effective = uint64 c + uint64 (uint32 memArg.Offset)
        if effective <= 0xFFFFFFFFUL then chunk.Emit(X64.movImm32 Reg.RAX (uint32 effective))
        else chunk.Emit(X64.movImm64 Reg.RAX effective)
    | _ ->
        loadRaw32 ctx Reg.RAX addressSlot
        if memArg.Offset > 0 then chunk.Emit(X64.addImmBest Reg.RAX (int32 memArg.Offset))
        elif memArg.Offset <> 0 then
            chunk.Emit(X64.movImm32 Reg.R11 (uint32 memArg.Offset))
            chunk.Emit(X64.addRegReg Reg.RAX Reg.R11)
    if checkAlign && widthBytes > 1 then
        chunk.Emit [| 0xA8uy; byte (widthBytes - 1) |] // test al, (width - 1)
        chunk.Jump(X64.jneRel32 0, Traps.UnalignedAtomic)
    // RCX = last byte exclusive; RAX stays the logical address for the access.
    if isShared then
        chunk.Emit leaRcxRaxWidth.[widthBytes]
        chunk.Emit(movRegMemDisp8 Reg.R11 Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.SharedLengthPtrOffset))
        chunk.Emit [| 0x49uy; 0x39uy; 0x0Buy |] // cmp [r11], rcx
        chunk.Jump(jbRel32 (), Traps.OutOfBounds)
        if cacheMem then
            chunk.Emit(X64.movRegReg Reg.R11 Reg.R12)
        else
            chunk.Emit(movRegMemDisp8 Reg.R11 Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.MemoryOffset))
        chunk.Emit(X64.addRegReg Reg.R11 Reg.RAX)
    elif cacheMem then
        chunk.Emit leaRcxRaxWidth.[widthBytes]
        chunk.Emit(X64.cmpRegReg Reg.R13 Reg.RCX)
        chunk.Jump(jbRel32 (), Traps.OutOfBounds)
        chunk.Emit(X64.movRegReg Reg.R11 Reg.R12)
        chunk.Emit(X64.addRegReg Reg.R11 Reg.RAX)
    else
        chunk.Emit checkedEndAndLength.[widthBytes]
        chunk.Jump(jbRel32 (), Traps.OutOfBounds)
        chunk.Emit(movRegMemDisp8 Reg.R11 Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.MemoryOffset))
        if tagged then chunk.Emit taggedBaseAddress
        else chunk.Emit(X64.addRegReg Reg.R11 Reg.RAX)

let private emitRestoreMemCache (chunk: Chunk) (cacheMem: bool) (frameBytes: int) =
    if cacheMem then
        chunk.Emit(movRegMemRbp Reg.R12 -(8 + frameBytes))
        chunk.Emit(movRegMemRbp Reg.R13 -frameBytes)

let private emitTrap (chunk: Chunk) (cacheMem: bool) (frameBytes: int) (label: string) (reason: int64) =
    chunk.Label label
    // InstanceLayout.TrapOffset holds the invocation's trap-cell pointer, not
    // the reason. Load it and store through it like the checked trap helper.
    chunk.Emit(movRegMemDisp8 Reg.R10 Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.TrapOffset))
    chunk.Emit(movMemDisp8Imm32_32 Reg.R10 0y (int32 reason))
    chunk.Emit(xorRegReg32 Reg.RAX Reg.RAX)
    emitRestoreMemCache chunk cacheMem frameBytes
    chunk.Emit(movRegMemDisp8 Reg.RBX Reg.RBP -8y)
    chunk.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    chunk.Emit(X64.pop Reg.RBP)
    chunk.Emit(X64.ret ())

/// Body entry prologue. Arguments are the checked internal call shape on the
/// stack: [rbp+24]=instance, [rbp+32]=logical depth, [rbp+40+8i]=parameter i.
/// The saved RBX lives at [rbp-8]; operand slots start at [rbp-16].
let private emitBodyPrologue (chunk: Chunk) (cacheMem: bool) (frameBytes: int) =
    chunk.Emit(X64.push Reg.RBP)
    chunk.Emit(X64.movRegReg Reg.RBP Reg.RSP)
    chunk.Emit(X64.push Reg.RBX)
    if frameBytes > 0 then chunk.Emit(X64.subImm32 Reg.RSP (int32 frameBytes))
    // Keep the instance in a callee-saved register: trap handlers also need it.
    chunk.Emit(movRegMemDisp8 Reg.RBX Reg.RBP 24y)
    if cacheMem then
        chunk.Emit(movMemRbpReg -(8 + frameBytes) Reg.R12)
        chunk.Emit(movMemRbpReg -frameBytes Reg.R13)
        emitReloadMemCache chunk true

let private emitEpilogue (chunk: Chunk) (cacheMem: bool) (frameBytes: int) =
    emitRestoreMemCache chunk cacheMem frameBytes
    chunk.Emit(movRegMemDisp8 Reg.RBX Reg.RBP -8y)
    chunk.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    chunk.Emit(X64.pop Reg.RBP)
    chunk.Emit(X64.ret ())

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
/// table. The packet holds one raw 64-bit word per parameter, so i64 and f64
/// values cross the JS boundary as their exact bits. It owns no arithmetic and
/// no guard of its own. Only exposed functions (CallableSignature.Arity >= 0)
/// get one; private callees are reached through the descriptor table.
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

// ----------------------------------------------------------------------------
// Opt-in tiering hooks
// ----------------------------------------------------------------------------
// All of this is emitted only when the compile-time policy asks for it, so a
// forced baseline module with no hot options is byte-for-byte the ordinary
// shape. Every site re-reads the instance: no table or entry pointer is carried
// across a call, so a frame can never outlive the code/table it used.

/// First two integer argument registers of the hook thunk: arg0 is the
/// instance, arg1 the packed request word. The thunk owns stack alignment and
/// shadow space, exactly like the import trampoline; it hands those two values
/// straight to the managed `TierHook` delegate.
let private hookArgumentRegisters () =
    if OperatingSystem.IsWindows() then Reg.RCX, Reg.RDX
    else Reg.RDI, Reg.RSI

/// Call the installed hook thunk with (instance, request). The request word is
/// `kind & 3`, function index in bits 2..31, global loop ordinal in bits 32..63
/// (the same packing `TierUp.HotOptions` consumers read). `instanceReg` holds
/// the instance; it is still live afterwards because the platform boundary
/// preserves callee-saved registers. Jumps to `skip` when no thunk is
/// installed. Returns nothing: the hook's status word is ignored.
let private emitHookInvoke (chunk: Chunk) (instanceReg: Reg) (kind: int) (functionIndex: int)
                           (ordinal: int) (skip: string) =
    let arg0, arg1 = hookArgumentRegisters ()
    chunk.Emit(movRegMemDisp8 Reg.RAX instanceReg (int8 WasmEngine.ToIR.InstanceLayout.HotHookOffset))
    chunk.Emit(testRegReg Reg.RAX Reg.RAX)
    chunk.Jump(X64.jeRel32 0, skip)
    if instanceReg <> arg0 then chunk.Emit(X64.movRegReg arg0 instanceReg)
    let request =
        (int64 (kind &&& 3))
        ||| (int64 (functionIndex &&& 0x3FFFFFFF) <<< 2)
        ||| (int64 ordinal <<< 32)
    chunk.Emit(X64.movImm64 arg1 (uint64 request))
    chunk.Emit(X64.callReg Reg.RAX)

/// Tail transfer into a published entry held in R9. The original call frame
/// ([target][instance][depth] above the return address) is left intact, so the
/// published entry returns straight to the original Invoke/host caller. Shared
/// by the hot-call counter and the loop-backedge trampoline.
let private emitHotTransferTail (chunk: Chunk) (cacheMem: bool) (frameBytes: int) =
    emitRestoreMemCache chunk cacheMem frameBytes
    chunk.Emit(movRegMemDisp8 Reg.RBX Reg.RBP -8y)
    chunk.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    chunk.Emit(X64.pop Reg.RBP)
    chunk.Emit(jmpReg Reg.R9)

/// Body-entry hook, emitted at the `body` label *before* the prologue. At that
/// point the call frame is [rsp]=return address, [rsp+8]=target and
/// [rsp+16]=instance, so no frame register exists yet. A published entry is
/// entered with the untouched frame, which is exactly a checked-tier function
/// entry: it performs its own depth/work/fuel guard exactly once. The baseline
/// route keeps no enter count or trace; the published CPS entry observes its
/// own entries.
let private emitHotEntry (chunk: Chunk) (hot: HotEmit) =
    let none = "hotentry_none"
    let record = hotFunctionBase hot
    chunk.Emit(movRegMemDisp8 Reg.R10 Reg.RSP 16y)
    chunk.Emit(movRegMemDisp8 Reg.R10 Reg.R10 (int8 WasmEngine.ToIR.InstanceLayout.HotOffset))
    chunk.Emit(testRegReg Reg.R10 Reg.R10)
    chunk.Jump(X64.jeRel32 0, none)
    chunk.Emit(movRegMemDisp32 Reg.RAX Reg.R10 (int32 (record + 8)))
    chunk.Emit(testRegReg Reg.RAX Reg.RAX)
    chunk.Jump(X64.jeRel32 0, none)
    chunk.Emit(jmpReg Reg.RAX)
    chunk.Label none

/// Hot-call counter, emitted after the prologue and before the entry guard.
/// The countdown lives in the shared record (managed code initialises it to the
/// threshold): the first k entries decrement it and stay baseline; entry k+1
/// finds zero, calls the hook to publish, and transfers on that same call.
/// Transferring here, before the baseline guard, means the CPS entry pays the
/// only entry guard; the pre-prologue check then covers every later entry.
/// The baseline route keeps no enter count or trace: the published CPS entry
/// observes its own entries.
let private emitHotCallCounter (chunk: Chunk) (hot: HotEmit) (cacheMem: bool) (frameBytes: int) =
    let skip = "hotcall_skip"
    let fire = "hotcall_fire"
    let transfer = "hotcall_transfer"
    let record = hotFunctionBase hot
    chunk.Emit(movRegMemDisp8 Reg.R10 Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.HotOffset))
    chunk.Emit(testRegReg Reg.R10 Reg.R10)
    chunk.Jump(X64.jeRel32 0, skip)
    // A published entry already transferred at the pre-prologue check; take it
    // here too so a concurrent publication on another thread still transfers.
    chunk.Emit(movRegMemDisp32 Reg.R9 Reg.R10 (int32 (record + 8)))
    chunk.Emit(testRegReg Reg.R9 Reg.R9)
    chunk.Jump(X64.jneRel32 0, transfer)
    chunk.Emit(movRegMemDisp32 Reg.RAX Reg.R10 (int32 record))
    chunk.Emit(testRegReg Reg.RAX Reg.RAX)
    chunk.Jump(X64.jlRel32 0, skip)
    chunk.Jump(X64.jeRel32 0, fire)
    chunk.Emit(X64.subImmBest Reg.RAX 1)
    chunk.Emit(movMemDisp32Reg Reg.R10 (int32 record) Reg.RAX)
    chunk.Jump(X64.jmpRel32 0, skip)
    chunk.Label fire
    emitHookInvoke chunk Reg.RBX 0 hot.FunctionIndex 0 skip
    emitReloadMemCache chunk cacheMem
    // The hook clobbers caller-saved registers: reload table and entry.
    chunk.Emit(movRegMemDisp8 Reg.R10 Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.HotOffset))
    chunk.Emit(testRegReg Reg.R10 Reg.R10)
    chunk.Jump(X64.jeRel32 0, skip)
    chunk.Emit(movRegMemDisp32 Reg.R9 Reg.R10 (int32 (record + 8)))
    chunk.Emit(testRegReg Reg.R9 Reg.R9)
    chunk.Jump(X64.jeRel32 0, skip)
    chunk.Label transfer
    emitHotTransferTail chunk cacheMem frameBytes
    chunk.Label skip

/// Write the OSR snapshot the side entry reads from [instance+ArgsOffset]:
/// p[0]=function index, p[1]=global loop ordinal, then the parameters and
/// declared locals in Wasm local-index order, then the loop header operand
/// prefix bottom-to-top. One raw 64-bit word each; 32-bit values are
/// zero-extended so the reader masks by type. Uses R10/R11 only, so the
/// caller's entry pointer in R9 survives.
let private emitHotSnapshot (state: EmitState) (hot: HotEmit) (ordinal: int) (floor: int)
                            (floorTypes: ValType[]) =
    let chunk = state.Ctx.Chunk
    chunk.Emit(movRegMemDisp8 Reg.R11 Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.ArgsOffset))
    chunk.Emit(X64.movImm32 Reg.R10 (uint32 hot.FunctionIndex))
    chunk.Emit(movMemDisp32Reg Reg.R11 0 Reg.R10)
    chunk.Emit(X64.movImm32 Reg.R10 (uint32 ordinal))
    chunk.Emit(movMemDisp32Reg Reg.R11 8 Reg.R10)
    let mutable offset = 16
    for index in 0 .. state.LocalTypes.Length - 1 do
        let t = state.LocalTypes.[index]
        let slot =
            if index < state.ParamCount then paramOffset index
            else localOffset state.MaxDepth (index - state.ParamCount)
        if widthOf t = 4 then chunk.Emit(mov32RegMemDisp32 Reg.R10 Reg.RBP (int32 slot))
        else chunk.Emit(movRegMemDisp32 Reg.R10 Reg.RBP (int32 slot))
        chunk.Emit(movMemDisp32Reg Reg.R11 (int32 offset) Reg.R10)
        offset <- offset + 8
    for index in floor - 1 .. -1 .. 0 do
        let t = floorTypes.[index]
        if widthOf t = 4 then chunk.Emit(mov32RegMemDisp32 Reg.R10 Reg.RBP (int32 (slotOffset index)))
        else chunk.Emit(movRegMemDisp32 Reg.R10 Reg.RBP (int32 (slotOffset index)))
        chunk.Emit(movMemDisp32Reg Reg.R11 (int32 offset) Reg.R10)
        offset <- offset + 8

/// Per-loop taken-backedge trampoline. Branches to a loop label target this
/// block instead of the header. Every taken edge pays exactly one loop-header
/// fuel charge first, so no transfer leaves before the charge and a declined
/// attempt resumes at the loop body (never the header) with that charge
/// already paid. A published side entry transfers on every later edge;
/// otherwise the countdown decrements once per taken edge and the hook
/// publishes on the k-th, transferring on that same edge when it succeeds.
/// The baseline route keeps no enter count or trace: the published side entry
/// observes its own entries.
let private emitHotBackedge (state: EmitState) (hot: HotEmit) (ordinal: int) (bodyLabel: string)
                            (floor: int) (floorTypes: ValType[]) =
    let chunk = state.Ctx.Chunk
    let record = hotLoopBase hot ordinal
    let count = newLabel state "hotback_count"
    // Pay this iteration's loop charge exactly once, before any decision or
    // transfer. Every path below resumes at the post-charge body label.
    emitFuelGuard chunk
    // Already published: transfer on this edge.
    chunk.Emit(movRegMemDisp8 Reg.R10 Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.HotOffset))
    chunk.Emit(testRegReg Reg.R10 Reg.R10)
    chunk.Jump(X64.jeRel32 0, bodyLabel)
    chunk.Emit(movRegMemDisp32 Reg.R9 Reg.R10 (int32 (record + 8)))
    chunk.Emit(testRegReg Reg.R9 Reg.R9)
    chunk.Jump(X64.jeRel32 0, count)
    emitHotSnapshot state hot ordinal floor floorTypes
    emitHotTransferTail chunk state.CacheMem state.FrameBytes
    // Not published yet: count this taken edge. R10 still holds the table.
    chunk.Label count
    chunk.Emit(movRegMemDisp32 Reg.RAX Reg.R10 (int32 record))
    chunk.Emit(testRegReg Reg.RAX Reg.RAX)
    chunk.Jump(X64.jlRel32 0, bodyLabel)
    chunk.Emit(X64.subImmBest Reg.RAX 1)
    chunk.Emit(movMemDisp32Reg Reg.R10 (int32 record) Reg.RAX)
    chunk.Emit(testRegReg Reg.RAX Reg.RAX)
    chunk.Jump(X64.jneRel32 0, bodyLabel)
    // The k-th taken edge: ask the hook, then transfer only if it published.
    emitHookInvoke chunk Reg.RBX 1 hot.FunctionIndex ordinal bodyLabel
    emitReloadMemCache chunk state.CacheMem
    chunk.Emit(movRegMemDisp8 Reg.R10 Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.HotOffset))
    chunk.Emit(testRegReg Reg.R10 Reg.R10)
    chunk.Jump(X64.jeRel32 0, bodyLabel)
    chunk.Emit(movRegMemDisp32 Reg.R9 Reg.R10 (int32 (record + 8)))
    chunk.Emit(testRegReg Reg.R9 Reg.R9)
    chunk.Jump(X64.jeRel32 0, bodyLabel)
    emitHotSnapshot state hot ordinal floor floorTypes
    emitHotTransferTail chunk state.CacheMem state.FrameBytes


/// Emit the transfer for a branch to `depth` (0 = innermost control frame).
/// `valueSlot` is the slot holding the carried value, when the target accepts
/// one. The value's recorded type fixes both the load and the store width.
let private emitBranchAction (state: EmitState) (top: int) (depth: int) (valueSlot: int) =
    if depth = top then
        // The outermost label names the function return; a void function
        // labels no value.
        if state.ResultType.IsSome && valueSlot >= 0 then loadSlot state Reg.RAX valueSlot
        emitEpilogue state.Ctx.Chunk state.CacheMem state.FrameBytes
    else
        if depth < 0 || depth > top then reject "invalid branch depth in the baseline emitter"
        let frame = state.Frames.[top - 1 - depth]
        match frame.Kind with
        | FLoop ->
            flushBelow state.Ctx frame.Floor
            // A loop label names its header, so it carries no value.
            state.Ctx.Chunk.Jump(X64.jmpRel32 0, frame.StartLabel)
        | _ ->
            flushBelow state.Ctx frame.Floor
            if frame.Result.IsSome && valueSlot >= 0 then
                if valueSlot = frame.Floor then
                    if state.Ctx.Locs.[frame.Floor] <> OnSlot then
                        materializeSlot state.Ctx frame.Floor
                else
                    let t = state.Ctx.Types.[valueSlot]
                    loadSlot state Reg.RAX valueSlot
                    if widthOf t = 4 then storeRaw32 state.Ctx Reg.RAX frame.Floor
                    else storeRaw state.Ctx Reg.RAX frame.Floor
            state.Ctx.Chunk.Jump(X64.jmpRel32 0, frame.EndLabel)

/// The checked internal call frame, shared by direct and indirect calls:
/// arguments pushed in reverse at their declared widths (so parameter 0 lands
/// at [rbp+40]), then depth-1, the instance and the unused target slot.
/// Arguments come straight from this frame's virtual operand slots; there is no
/// scratch area, so a recursive caller's operands stay in its own frame.
let private emitCallArguments (state: EmitState) (baseDepth: int) (parameters: ValType[]) =
    for index in parameters.Length - 1 .. -1 .. 0 do
        let slot = baseDepth + index
        if widthOf parameters.[index] = 4 then loadRaw32 state.Ctx Reg.R10 slot
        else loadRaw state.Ctx Reg.R10 slot
        state.Ctx.Chunk.Emit(X64.push Reg.R10)
    // Depth belongs to the call chain: the callee receives depth-1 and its
    // own entry guard traps CallDepth when that reaches zero.
    state.Ctx.Chunk.Emit(movRegMemDisp8 Reg.R10 Reg.RBP 32y)
    state.Ctx.Chunk.Emit(X64.subImmBest Reg.R10 1)
    state.Ctx.Chunk.Emit(X64.push Reg.R10)
    state.Ctx.Chunk.Emit(X64.push Reg.RBX)
    // The callee never reads its target slot.
    state.Ctx.Chunk.Emit(pushImm8 0y)

/// Complete a call after the `call` instruction: check the invocation's trap
/// cell before any following instruction, propagate a callee trap, otherwise
/// discard the argument area, reload cached memory pointers if used, and leave
/// the result (if any) on the virtual stack.
let private emitCallResult (state: EmitState) (baseDepth: int) (arity: int) (result: ValType voption) =
    state.Ctx.Chunk.Emit(movRegMemDisp8 Reg.R10 Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.TrapOffset))
    state.Ctx.Chunk.Emit(movReg32MemDisp8 Reg.R11 Reg.R10 0y)
    state.Ctx.Chunk.Emit(testRegReg Reg.R11 Reg.R11)
    state.Ctx.Chunk.Jump(X64.jneRel32 0, "trapPropagate")
    state.Ctx.Chunk.Emit(X64.addImm32 Reg.RSP (int32 (8 * (arity + 3))))
    emitReloadMemCache state.Ctx.Chunk state.CacheMem
    state.Ctx.Depth <- baseDepth
    match result with
    | ValueSome t -> pushRax state.Ctx t
    | ValueNone -> ()

/// Checked direct call to a function of this module, imported or defined.
let private emitCall (state: EmitState) (target: int) =
    let info =
        if target < 0 || target >= state.Calls.Length then
            reject (sprintf "call target %d is out of range" target)
        state.Calls.[target]
    let baseDepth = state.Ctx.Depth - info.Params.Length
    flushBelow state.Ctx baseDepth
    emitCallArguments state baseDepth info.Params
    popN state.Ctx info.Params.Length
    state.Ctx.Chunk.Emit(movRegMemDisp32 Reg.RAX Reg.RBX (int32 WasmEngine.ToIR.InstanceLayout.LinkTableOffset))
    state.Ctx.Chunk.Emit(movRegMemDisp32 Reg.RAX Reg.RAX (int32 (target * 16)))
    state.Ctx.Chunk.Emit(X64.callReg Reg.RAX)
    emitCallResult state baseDepth info.Params.Length info.Result

/// Checked indirect call through the fixed instance table.
let private emitCallIndirect (state: EmitState) (typeIdx: int) (tableIdx: int) =
    let target = indirectSignature state.Shape typeIdx tableIdx
    let arity = target.Params.Length
    let baseDepth = state.Ctx.Depth - arity - 1
    state.IndirectUsed <- true
    flushBelow state.Ctx baseDepth
    // The table index is the top operand and its bit pattern is a u32: one
    // unsigned compare rejects 0xFFFFFFFF and every index at or past the end
    // of a zero-length table.
    loadRaw32 state.Ctx Reg.RAX (state.Ctx.Depth - 1)
    state.Ctx.Chunk.Emit(mov32RegMemDisp32 Reg.RCX Reg.RBX (int32 WasmEngine.ToIR.InstanceLayout.TableLengthOffset))
    state.Ctx.Chunk.Emit(X64.cmpRegReg32 Reg.RAX Reg.RCX)
    state.Ctx.Chunk.Jump(X64.jaeRel32 0, "trapTableBounds")
    state.Ctx.Chunk.Emit(movRegMemDisp32 Reg.RCX Reg.RBX (int32 WasmEngine.ToIR.InstanceLayout.TableOffset))
    state.Ctx.Chunk.Emit(movsxdRegMemSibDisp8 Reg.R10 Reg.RCX Reg.RAX 4 0y)
    // -1 is the null element; any real entry is a small non-negative index.
    state.Ctx.Chunk.Emit(X64.cmpImm32 Reg.R10 -1)
    state.Ctx.Chunk.Jump(X64.jeRel32 0, "trapNullElement")
    // descriptor = link table base + target*16
    state.Ctx.Chunk.Emit(X64.shlImm Reg.R10 4)
    state.Ctx.Chunk.Emit(movRegMemDisp32 Reg.RDX Reg.RBX (int32 WasmEngine.ToIR.InstanceLayout.LinkTableOffset))
    state.Ctx.Chunk.Emit(X64.addRegReg Reg.RDX Reg.R10)
    // The stored id is the callee's canonical structural type, so duplicate
    // equal type entries match; the static id is this site's canonical index.
    state.Ctx.Chunk.Emit(mov32RegMemDisp32 Reg.R11 Reg.RDX 8)
    state.Ctx.Chunk.Emit(X64.cmpImm32 Reg.R11 (int32 state.Shape.Canonical.[typeIdx]))
    state.Ctx.Chunk.Jump(X64.jneRel32 0, "trapSignatureMismatch")
    emitCallArguments state baseDepth target.Params
    popN state.Ctx (arity + 1)
    state.Ctx.Chunk.Emit(movRegMemDisp32 Reg.RAX Reg.RDX 0)
    state.Ctx.Chunk.Emit(X64.callReg Reg.RAX)
    emitCallResult state baseDepth arity target.Result

let private constructExit (state: EmitState) (instr: Instr) =
    match state.Exits.TryGetValue instr with
    | true, exitLive -> exitLive
    | _ -> reject "construct reachability metadata is missing"

let private enterBlock (state: EmitState) (top: int) (bt: BlockType) =
    flushAll state.Ctx
    let result = blockResult bt
    let floor = state.Ctx.Depth
    let endLabel = newLabel state "block_end"
    let frame = { Kind = FBlock; Floor = floor; Result = result; EndLabel = endLabel; StartLabel = "" }
    if top >= MaxControlNesting then reject "control nesting exceeds the baseline frame table"
    if top >= state.Frames.Length then state.Frames <- grownFrames state.Frames
    state.Frames.[top] <- frame

type private EmitFinish =
    | EmitExit of Instr * Instr list
    | EmitOtherArm of string * Instr list
    | EmitBackedge of HotEmit * int * string * ValType[]

let private enterLoop (state: EmitState) (top: int) (instr: Instr) (bt: BlockType) =
    flushAll state.Ctx
    let result = blockResult bt
    let floor = state.Ctx.Depth
    let site =
        match state.Loops.TryGetValue instr with
        | true, index -> state.Sites.[index]
        | _ -> reject "loop-site metadata is missing for an emitted loop"
    if not site.Reachable || site.StackHeight <> floor then
        reject (sprintf "loop site %d header height %d disagrees with emission depth %d"
                    site.SiteId site.StackHeight floor)
    if site.Result <> result then
        reject (sprintf "loop site %d result type disagrees with the body" site.SiteId)
    let startLabel = sprintf "loop_%d" site.SiteId
    let endLabel = newLabel state "loop_end"
    // A taken-backedge transfer is only admitted with an enabled policy and a
    // module-wide ordinal for this validated site.
    let hotBackedge =
        match state.Hot with
        | ValueSome hot when hot.Options.BackedgeEnabled ->
            match hot.LoopOrdinals.TryGetValue(struct (hot.FunctionIndex, site.SiteId)) with
            | true, ordinal -> ValueSome (hot, ordinal)
            | _ -> reject (sprintf "loop site %d has no module-wide tiering ordinal" site.SiteId)
        | _ -> ValueNone
    // Capture the header's operand prefix before the body mutates the emitter's
    // depth/types: a branch to this label keeps exactly those slots intact.
    let floorTypes =
        match hotBackedge with
        | ValueSome _ -> Array.init floor (fun index -> state.Ctx.Types.[index])
        | ValueNone -> Array.empty
    let bodyLabel =
        match hotBackedge with
        | ValueSome _ -> newLabel state "loop_body"
        | ValueNone -> startLabel
    let branchLabel =
        match hotBackedge with
        | ValueSome _ -> newLabel state "loop_backedge"
        | ValueNone -> startLabel
    let frame =
        { Kind = FLoop
          Floor = floor
          Result = result
          EndLabel = endLabel
          StartLabel = branchLabel }
    if top >= MaxControlNesting then reject "control nesting exceeds the baseline frame table"
    if top >= state.Frames.Length then state.Frames <- grownFrames state.Frames
    state.Frames.[top] <- frame
    state.Ctx.Chunk.Label startLabel
    emitFuelGuard state.Ctx.Chunk
    if hotBackedge.IsSome then state.Ctx.Chunk.Label bodyLabel
    match hotBackedge with
    | ValueSome (hot, ordinal) -> ValueSome (EmitBackedge(hot, ordinal, bodyLabel, floorTypes))
    | ValueNone -> ValueNone

let private testRegReg32 (a: Reg) (b: Reg) : byte[] =
    let r = (if int a >= 8 then 0x04uy else 0uy) ||| (if int b >= 8 then 0x01uy else 0uy)
    if r <> 0uy then [| 0x40uy ||| r; 0x85uy; modrm 0b11 (Reg.low3 a) (Reg.low3 b) |]
    else [| 0x85uy; modrm 0b11 (Reg.low3 a) (Reg.low3 b) |]

let private enterIfWithJump (state: EmitState) (top: int) (bt: BlockType) (emitInvJump: string -> unit) =
    let result = blockResult bt
    let floor = state.Ctx.Depth
    let elseLabel = newLabel state "if_else"
    let endLabel = newLabel state "if_end"
    emitInvJump elseLabel
    let frame = { Kind = FIf; Floor = floor; Result = result; EndLabel = endLabel; StartLabel = "" }
    if top >= MaxControlNesting then reject "control nesting exceeds the baseline frame table"
    if top >= state.Frames.Length then state.Frames <- grownFrames state.Frames
    state.Frames.[top] <- frame
    elseLabel

let private enterIf (state: EmitState) (top: int) (bt: BlockType) =
    let condSlot = state.Ctx.Depth - 1
    flushBelow state.Ctx condSlot
    loadRaw32 state.Ctx Reg.RAX condSlot
    popN state.Ctx 1
    enterIfWithJump state top bt (fun elseLabel ->
        state.Ctx.Chunk.Emit(testRegReg32 Reg.RAX Reg.RAX)
        state.Ctx.Chunk.Jump(X64.jeRel32 0, elseLabel))

let private emitBrTable (state: EmitState) (top: int) (targets: int list) (fallback: int) =
    let valueSlot = state.Ctx.Depth - 2
    let idxSlot = state.Ctx.Depth - 1
    flushBelow state.Ctx idxSlot
    loadRaw32 state.Ctx Reg.RAX idxSlot
    popN state.Ctx 1
    let handlers = Dictionary<int, string>()
    let handlerFor depth =
        match handlers.TryGetValue depth with
        | true, label -> label
        | _ ->
            let label = newLabel state "br_table_case"
            handlers.[depth] <- label
            label
    let chunk = state.Ctx.Chunk
    if targets.Length >= 4 then
        let fallbackLabel = handlerFor fallback
        let tableLabel = newLabel state "br_table_data"
        chunk.Emit(aluImm32 7 Reg.RAX targets.Length)
        chunk.Jump(X64.jaeRel32 0, fallbackLabel)
        // lea r11, [rip + tableLabel]
        chunk.Jump([| 0x4Cuy; 0x8Duy; 0x1Duy; 0uy; 0uy; 0uy; 0uy |], tableLabel)
        // movsxd r10, dword [r11 + rax*4]
        chunk.Emit([| 0x4Duy; 0x63uy; 0x14uy; 0x83uy |])
        // add r11, r10
        chunk.Emit([| 0x4Duy; 0x01uy; 0xD3uy |])
        // jmp r11
        chunk.Emit(jmpReg Reg.R11)
        chunk.Label tableLabel
        for depth in targets do
            chunk.TableEntry(tableLabel, handlerFor depth)
    else
        for index, depth in List.indexed targets do
            chunk.Emit(aluImm32 7 Reg.RAX index)
            chunk.Jump(X64.jeRel32 0, handlerFor depth)
        chunk.Jump(X64.jmpRel32 0, handlerFor fallback)
    // One transfer per distinct target, reached only through the dispatch above.
    for KeyValue(depth, label) in handlers do
        chunk.Label label
        emitBranchAction state top depth valueSlot

let private parseIntCmp = function
    | I32Eqz -> ValueSome struct (false, true, 0x84uy, 0x85uy)
    | I64Eqz -> ValueSome struct (true, true, 0x84uy, 0x85uy)
    | I32Eq -> ValueSome struct (false, false, 0x84uy, 0x85uy)
    | I64Eq -> ValueSome struct (true, false, 0x84uy, 0x85uy)
    | I32Ne -> ValueSome struct (false, false, 0x85uy, 0x84uy)
    | I64Ne -> ValueSome struct (true, false, 0x85uy, 0x84uy)
    | I32LtS -> ValueSome struct (false, false, 0x8Cuy, 0x8Duy)
    | I64LtS -> ValueSome struct (true, false, 0x8Cuy, 0x8Duy)
    | I32LtU -> ValueSome struct (false, false, 0x82uy, 0x83uy)
    | I64LtU -> ValueSome struct (true, false, 0x82uy, 0x83uy)
    | I32GtS -> ValueSome struct (false, false, 0x8Fuy, 0x8Euy)
    | I64GtS -> ValueSome struct (true, false, 0x8Fuy, 0x8Euy)
    | I32GtU -> ValueSome struct (false, false, 0x87uy, 0x86uy)
    | I64GtU -> ValueSome struct (true, false, 0x87uy, 0x86uy)
    | I32LeS -> ValueSome struct (false, false, 0x8Euy, 0x8Fuy)
    | I64LeS -> ValueSome struct (true, false, 0x8Euy, 0x8Fuy)
    | I32LeU -> ValueSome struct (false, false, 0x86uy, 0x87uy)
    | I64LeU -> ValueSome struct (true, false, 0x86uy, 0x87uy)
    | I32GeS -> ValueSome struct (false, false, 0x8Duy, 0x8Cuy)
    | I64GeS -> ValueSome struct (true, false, 0x8Duy, 0x8Cuy)
    | I32GeU -> ValueSome struct (false, false, 0x83uy, 0x82uy)
    | I64GeU -> ValueSome struct (true, false, 0x83uy, 0x82uy)
    | _ -> ValueNone

let private emitCmpFlags (ctx: EmitContext) (is64: bool) (isEqz: bool) =
    let chunk = ctx.Chunk
    if isEqz then
        let s = ctx.Depth - 1
        match ctx.Locs.[s] with
        | InGp r -> chunk.Emit(if is64 then testRegReg r r else testRegReg32 r r)
        | _ ->
            if is64 then loadRaw ctx Reg.RAX s else loadRaw32 ctx Reg.RAX s
            chunk.Emit(if is64 then testRegReg Reg.RAX Reg.RAX else testRegReg32 Reg.RAX Reg.RAX)
    else
        let aSlot = ctx.Depth - 2
        let bSlot = ctx.Depth - 1
        match ctx.Locs.[bSlot] with
        | Const32 c when not is64 ->
            loadRaw32 ctx Reg.RDX aSlot
            chunk.Emit(aluImm32 7 Reg.RDX (int32 c))
        | Const64 v when is64 && int64 (int32 v) = int64 v ->
            loadRaw ctx Reg.RDX aSlot
            chunk.Emit(aluImm64 7 Reg.RDX (int32 v))
        | InGp br ->
            if is64 then loadRaw ctx Reg.RDX aSlot else loadRaw32 ctx Reg.RDX aSlot
            chunk.Emit(if is64 then X64.cmpRegReg Reg.RDX br else cmpRegReg32 Reg.RDX br)
        | _ ->
            if is64 then
                loadRaw ctx Reg.RCX bSlot
                loadRaw ctx Reg.RDX aSlot
                chunk.Emit(X64.cmpRegReg Reg.RDX Reg.RCX)
            else
                loadRaw32 ctx Reg.RCX bSlot
                loadRaw32 ctx Reg.RDX aSlot
                chunk.Emit(cmpRegReg32 Reg.RDX Reg.RCX)

let private emitSeq (state: EmitState) (initialTop: int) (instrs: Instr list) : bool =
    let pending = Stack<EmitFinish>()
    let mutable top = initialTop
    let mutable code = instrs
    let mutable live = true
    let enter instr body =
        pending.Push(EmitExit(instr, code))
        top <- top + 1
        code <- body
    while not code.IsEmpty || pending.Count <> 0 do
        match code with
        | [] ->
            let frame = state.Frames.[top - 1]
            match pending.Pop() with
            | EmitOtherArm(elseLabel, no) ->
                if live then
                    flushAll state.Ctx
                    state.Ctx.Chunk.Jump(X64.jmpRel32 0, frame.EndLabel)
                state.Ctx.Chunk.Label elseLabel
                state.Ctx.Depth <- frame.Floor
                resetVirtualState state.Ctx
                live <- true
                code <- no
            | EmitBackedge(hot, ordinal, bodyLabel, floorTypes) ->
                if live then
                    flushAll state.Ctx
                    state.Ctx.Chunk.Jump(X64.jmpRel32 0, frame.EndLabel)
                resetVirtualState state.Ctx
                state.Ctx.Chunk.Label frame.StartLabel
                emitHotBackedge state hot ordinal bodyLabel frame.Floor floorTypes
            | EmitExit(instr, rest) ->
                if live then flushAll state.Ctx
                state.Ctx.Chunk.Label frame.EndLabel
                state.Ctx.Depth <- frame.Floor
                resetVirtualState state.Ctx
                match frame.Result with
                | ValueSome t ->
                    state.Ctx.Types.[frame.Floor] <- t
                    state.Ctx.Locs.[frame.Floor] <- OnSlot
                    state.Ctx.Depth <- frame.Floor + 1
                | ValueNone -> ()
                top <- top - 1
                live <- constructExit state instr
                code <- rest
        | _ when not live -> code <- []
        | instr :: rest ->
            let mutable fused = false
            match parseIntCmp instr, rest with
            | ValueSome struct (is64, isEqz, jccTaken, _), (BrIf depth) :: tail
                when depth >= 0 && depth < top &&
                     (let f = state.Frames.[top - 1 - depth] in f.Kind = FLoop || f.Result.IsNone) ->
                let pops = if isEqz then 1 else 2
                flushBelow state.Ctx (state.Ctx.Depth - pops)
                emitCmpFlags state.Ctx is64 isEqz
                popN state.Ctx pops
                let frame = state.Frames.[top - 1 - depth]
                let targetLabel = match frame.Kind with FLoop -> frame.StartLabel | _ -> frame.EndLabel
                state.Ctx.Chunk.Jump([| 0x0Fuy; jccTaken; 0uy; 0uy; 0uy; 0uy |], targetLabel)
                code <- tail
                fused <- true
            | ValueSome struct (is64, isEqz, _, jccInv), (If(bt, yes, no) as ifInstr) :: tail ->
                let pops = if isEqz then 1 else 2
                flushBelow state.Ctx (state.Ctx.Depth - pops)
                emitCmpFlags state.Ctx is64 isEqz
                popN state.Ctx pops
                let elseLabel = enterIfWithJump state top bt (fun target ->
                    state.Ctx.Chunk.Jump([| 0x0Fuy; jccInv; 0uy; 0uy; 0uy; 0uy |], target))
                code <- tail
                enter ifInstr yes
                pending.Push(EmitOtherArm(elseLabel, no))
                fused <- true
            | _ -> ()
            if not fused then
                code <- rest
                match instr with
                | Nop -> ()
                | I32Const value -> pushConst32 state.Ctx I32 (uint32 value)
                | I64Const value -> pushConst64 state.Ctx I64 (uint64 value)
                | F32Const value -> pushConst32 state.Ctx F32 (BitConverter.SingleToUInt32Bits value)
                | F64Const value -> pushConst64 state.Ctx F64 (BitConverter.DoubleToUInt64Bits value)
                | LocalGet index -> emitLocalGet state index
                | LocalSet index -> emitLocalSet state index
                | LocalTee index -> emitLocalTee state index
                | GlobalGet index -> emitGlobalGet state index
                | GlobalSet index -> emitGlobalSet state index
                | MemorySize -> emitMemorySize state
                | MemoryGrow -> emitMemoryGrow state
                | Drop -> popN state.Ctx 1
                | Select ->
                    // Stack: [a; b; cond]. Leave cond <> 0 ? a : b.
                    let t = state.Ctx.Types.[state.Ctx.Depth - 2]
                    loadRaw32 state.Ctx Reg.RDX (state.Ctx.Depth - 1)
                    loadSlot state Reg.RCX (state.Ctx.Depth - 2)
                    loadSlot state Reg.RAX (state.Ctx.Depth - 3)
                    state.Ctx.Chunk.Emit(testRegReg32 Reg.RDX Reg.RDX)
                    state.Ctx.Chunk.Emit(X64.cmove Reg.RAX Reg.RCX)
                    popN state.Ctx 3
                    pushRax state.Ctx t
                | Block(bt, body) ->
                    enterBlock state top bt
                    enter instr body
                | Loop(bt, body) ->
                    let backedge = enterLoop state top instr bt
                    enter instr body
                    match backedge with
                    | ValueSome finish -> pending.Push finish
                    | ValueNone -> ()
                | If(bt, yes, no) ->
                    let elseLabel = enterIf state top bt
                    enter instr yes
                    pending.Push(EmitOtherArm(elseLabel, no))
                | Br depth ->
                    emitBranchAction state top depth (state.Ctx.Depth - 1)
                    resetVirtualState state.Ctx
                    live <- false
                | BrIf depth ->
                    let condSlot = state.Ctx.Depth - 1
                    flushBelow state.Ctx condSlot
                    loadRaw32 state.Ctx Reg.RAX condSlot
                    popN state.Ctx 1
                    if depth >= 0 && depth < top &&
                       (let f = state.Frames.[top - 1 - depth] in f.Kind = FLoop || f.Result.IsNone) then
                        let frame = state.Frames.[top - 1 - depth]
                        let targetLabel = match frame.Kind with FLoop -> frame.StartLabel | _ -> frame.EndLabel
                        state.Ctx.Chunk.Emit(testRegReg32 Reg.RAX Reg.RAX)
                        state.Ctx.Chunk.Jump(X64.jneRel32 0, targetLabel)
                    else
                        let skip = newLabel state "br_if_skip"
                        state.Ctx.Chunk.Emit(testRegReg32 Reg.RAX Reg.RAX)
                        state.Ctx.Chunk.Jump(X64.jeRel32 0, skip)
                        emitBranchAction state top depth (state.Ctx.Depth - 1)
                        state.Ctx.Chunk.Label skip
                | BrTable(targets, fallback) ->
                    emitBrTable state top targets fallback
                    resetVirtualState state.Ctx
                    live <- false
                | Call target -> emitCall state target
                | CallIndirect(typeIdx, tableIdx) -> emitCallIndirect state typeIdx tableIdx
                | Return ->
                    if state.ResultType.IsSome then loadSlot state Reg.RAX (state.Ctx.Depth - 1)
                    emitEpilogue state.Ctx.Chunk state.CacheMem state.FrameBytes
                    resetVirtualState state.Ctx
                    live <- false
                | Unreachable ->
                    state.Ctx.Chunk.Jump(X64.jmpRel32 0, "trapUnreachable")
                    resetVirtualState state.Ctx
                    live <- false
                | other ->
                    if BaselineMemory.emit state.Ctx other then ()
                    elif BaselineAtomic.emit state.Ctx other then ()
                    elif BaselineInteger.emit state.Ctx other then ()
                    elif BaselineFloat.emit state.Ctx other then ()
                    else reject (sprintf "instruction %A is not admitted by the baseline emitter" other)
    live

/// An imported function is one unit in the same module index space and
/// descriptor table as a defined body, so a direct call, a fixed-table slot or
/// a re-export reaches it through the same descriptor.
let private emitImportUnit (charge: int) (index: int) (parameters: ValType[]) (result: ValType voption)
                           (hostArity: int voption) : BaselineUnit =
    let chunk = Chunk()
    chunk.Label "body"
    emitBodyPrologue chunk false 0
    emitEntryGuard chunk charge
    // args points at the invocation's packet; slot 0 is the import index.
    chunk.Emit(movRegMemDisp8 Reg.R9 Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.ArgsOffset))
    chunk.Emit(X64.movImm32 Reg.RAX (uint32 index))
    chunk.Emit(movMemDisp32Reg Reg.R9 0 Reg.RAX)
    for argument in 0 .. parameters.Length - 1 do
        let src = paramOffset argument
        if widthOf parameters.[argument] = 4 then
            chunk.Emit(mov32RegMemDisp32 Reg.R10 Reg.RBP src)
        else
            chunk.Emit(movRegMemDisp32 Reg.R10 Reg.RBP src)
        chunk.Emit(movMemDisp32Reg Reg.R9 (int32 (8 * (argument + 1))) Reg.R10)
    // A call passes depth-1 and an import publishes depth-1 again, so an
    // import hop costs two levels of the shared depth allowance just as it
    // does on the checked tier.
    chunk.Emit(movRegMemDisp8 Reg.R10 Reg.RBP 32y)
    chunk.Emit(X64.subImmBest Reg.R10 1)
    chunk.Emit(movMemDisp8Reg Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.DepthOffset) Reg.R10)
    // Enter the shared hand-assembled import trampoline with the instance as
    // its single stack argument.
    chunk.Emit(X64.push Reg.RBX)
    let patchOffset = chunk.Position
    chunk.Emit(X64.movImm64 Reg.RAX 2UL)
    chunk.Emit(X64.callReg Reg.RAX)
    chunk.Emit(X64.addImm32 Reg.RSP 8)
    let patches = [| struct (patchOffset, 2L) |]
    let returned = "importReturned"
    chunk.Emit(movRegMemDisp8 Reg.R10 Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.TrapOffset))
    chunk.Emit(movReg32MemDisp8 Reg.R11 Reg.R10 0y)
    chunk.Emit(testRegReg Reg.R11 Reg.R11)
    chunk.Jump(X64.jeRel32 0, returned)
    chunk.Jump(X64.jmpRel32 0, "trapPropagate")
    chunk.Label returned
    if result.IsNone then chunk.Emit(xorRegReg32 Reg.RAX Reg.RAX)
    emitEpilogue chunk false 0
    match hostArity with
    | ValueSome arity ->
        chunk.Label "main"
        emitHostEntry chunk arity
    | ValueNone -> ()
    emitTrap chunk false 0 "trapDepth" WasmEngine.ToIR.TrapReason.CallDepth
    emitTrap chunk false 0 "trapFuel" WasmEngine.ToIR.TrapReason.FuelExhausted
    chunk.Label "trapPropagate"
    chunk.Emit(xorRegReg32 Reg.RAX Reg.RAX)
    emitEpilogue chunk false 0
    let labels, bytes = chunk.Finish()
    if not (labels.ContainsKey "body") then reject "baseline import body label was not emitted"
    let main =
        match hostArity with
        | ValueSome _ ->
            if not (labels.ContainsKey "main") then reject "baseline import entry labels were not emitted"
            labels.["main"]
        | ValueNone -> labels.["body"]
    struct (bytes, labels.["body"], main, patches)

/// Emit a native stub for an external table callback under the checked internal
/// call convention. Writes callbackIndex to args[0], arguments to args[1..arity],
/// publishes depth-1, invokes [RBX + ExternalTableBridgeOffset], checks trap,
/// and returns RAX (or 0 for void).
let internal emitExternalTableStub (charge: int) (callbackIndex: int) (parameters: ValType[]) (result: ValType voption) : byte[] =
    let chunk = Chunk()
    emitBodyPrologue chunk false 0
    emitEntryGuard chunk charge
    chunk.Emit(movRegMemDisp8 Reg.R9 Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.ArgsOffset))
    chunk.Emit(X64.movImm32 Reg.RAX (uint32 callbackIndex))
    chunk.Emit(movMemDisp32Reg Reg.R9 0 Reg.RAX)
    for argument in 0 .. parameters.Length - 1 do
        let src = paramOffset argument
        if widthOf parameters.[argument] = 4 then
            chunk.Emit(mov32RegMemRbp Reg.R10 src)
        else
            chunk.Emit(movRegMemRbp Reg.R10 src)
        chunk.Emit(movMemDisp32Reg Reg.R9 (int32 (8 * (argument + 1))) Reg.R10)
    chunk.Emit(movRegMemDisp8 Reg.R10 Reg.RBP 32y)
    chunk.Emit(X64.subImmBest Reg.R10 1)
    chunk.Emit(movMemDisp8Reg Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.DepthOffset) Reg.R10)
    let argReg = contextRegister ()
    chunk.Emit(X64.movRegReg argReg Reg.RBX)
    chunk.Emit(andImm32 Reg.RSP -16)
    if OperatingSystem.IsWindows() then chunk.Emit(X64.subImmBest Reg.RSP 32)
    chunk.Emit(movRegMemDisp32 Reg.RAX Reg.RBX (int32 WasmEngine.ToIR.InstanceLayout.ExternalTableBridgeOffset))
    chunk.Emit(X64.callReg Reg.RAX)
    chunk.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    chunk.Emit(X64.subImmBest Reg.RSP 8)
    let returned = "extReturned"
    chunk.Emit(movRegMemDisp8 Reg.R10 Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.TrapOffset))
    chunk.Emit(movReg32MemDisp8 Reg.R11 Reg.R10 0y)
    chunk.Emit(testRegReg Reg.R11 Reg.R11)
    chunk.Jump(X64.jeRel32 0, returned)
    chunk.Jump(X64.jmpRel32 0, "trapPropagate")
    chunk.Label returned
    if result.IsNone then chunk.Emit(xorRegReg32 Reg.RAX Reg.RAX)
    emitEpilogue chunk false 0
    emitTrap chunk false 0 "trapDepth" WasmEngine.ToIR.TrapReason.CallDepth
    emitTrap chunk false 0 "trapFuel" WasmEngine.ToIR.TrapReason.FuelExhausted
    chunk.Label "trapPropagate"
    chunk.Emit(xorRegReg32 Reg.RAX Reg.RAX)
    emitEpilogue chunk false 0
    let _, bytes = chunk.Finish()
    bytes

/// The operand, local, and optional R12/R13 memory-cache save slots below saved RBX, 16-byte aligned.
let private frameBytesOf (analysis: Analysis) (cacheMem: bool) =
    ((8 * (analysis.MaxDepth + analysis.DeclaredLocals) + (if cacheMem then 16 else 0) + 15) / 16) * 16

let private emitFunction (maxFrameBytes: int) (charge: int) (paramCount: int) (localTypes: ValType[])
                         (resultType: ValType voption) (hostArity: int voption) (calls: CallInfo[])
                         (shape: ModuleShape) (globals: GlobalType[]) (hasMemory: bool) (hostMemory: bool) (isShared: bool) (tagged: bool) (maxPages: int)
                         (analysis: Analysis) (hot: HotEmit voption) (body: Instr list) : BaselineUnit =
    let cacheMem = analysis.UsesMemory && hasMemory && not tagged
    let frameBytes = frameBytesOf analysis cacheMem
    if frameBytes > maxFrameBytes then
        reject (sprintf "native frame of %d bytes exceeds the %d byte limit" frameBytes maxFrameBytes)
    let chunk = Chunk()
    let rec ctx : EmitContext =
        { Chunk = chunk
          Depth = 0
          Types = Array.zeroCreate<ValType> (analysis.MaxDepth + 2)
          Locs = Array.create (analysis.MaxDepth + 2) OnSlot
          GpInUse = 0
          XmmInUse = 0
          LocalOffset = (fun idx -> localOffsetOf paramCount analysis.MaxDepth idx)
          Instance = Reg.RBX
          Memory = { Tagged = tagged
                     HostMemory = hostMemory
                     IsShared = isShared
                     MaxPages = maxPages
                     CheckedBase = (fun memArg addressSlot width -> emitCheckedBaseCore ctx cacheMem tagged isShared false memArg addressSlot width)
                     CheckedAtomicBase = (fun memArg addressSlot width -> emitCheckedBaseCore ctx cacheMem tagged isShared true memArg addressSlot width) } }
    let state =
        { Ctx = ctx
          MaxDepth = analysis.MaxDepth
          ParamCount = paramCount
          CacheMem = cacheMem
          FrameBytes = frameBytes
          LocalTypes = localTypes
          Calls = calls
          Shape = shape
          Globals = globals
          ResultType = resultType
          Loops = analysis.Loops
          Sites = analysis.Sites
          Exits = analysis.Exits
          Frames = Array.zeroCreate<FrameInfo> 16
          NextLabel = 0
          IndirectUsed = false
          Patches = ResizeArray()
          Hot = hot }
    // One real body, under the checked internal convention. Host callers and
    // every direct caller reach this same code through the descriptor table.
    chunk.Label "body"
    // The published-entry check runs before the prologue, on the untouched call
    // frame, so a promoted entry pays exactly one entry guard (its own).
    match hot with
    | ValueSome hot when hot.Options.CallEnabled -> emitHotEntry chunk hot
    | _ -> ()
    emitBodyPrologue chunk cacheMem frameBytes
    // The entry countdown runs before the baseline guard: the transfer entry
    // pays exactly one entry guard, and that guard is the CPS entry's own.
    match hot with
    | ValueSome hot when hot.Options.CallEnabled -> emitHotCallCounter chunk hot cacheMem frameBytes
    | _ -> ()
    emitEntryGuard chunk charge
    // The checked tier initialises declared locals to zero after its guard.
    // Slots are eight bytes, so zero all eight: an f64/i64 local must not see a
    // stale upper half. Parameters are caller-written and never touched.
    chunk.Emit(xorRegReg32 Reg.RAX Reg.RAX)
    for index in paramCount .. localTypes.Length - 1 do
        let target = localOffset analysis.MaxDepth (index - paramCount)
        chunk.Emit(movMemRbpReg target Reg.RAX)
    emitSeq state 0 body |> ignore
    // A reachable fallthrough has exactly the declared result in slot 0. The
    // value's type is the declared function result even when the emitter took
    // an unreachable tail; record it so the typed load never reads an unset
    // slot type.
    match resultType with
    | ValueSome t ->
        state.Ctx.Types.[0] <- t
        loadSlot state Reg.RAX 0
    | ValueNone -> chunk.Emit(xorRegReg32 Reg.RAX Reg.RAX)
    emitEpilogue chunk cacheMem frameBytes
    match hostArity with
    | ValueSome arity ->
        chunk.Label "main"
        emitHostEntry chunk arity
    | ValueNone -> ()
    emitTrap chunk cacheMem frameBytes "trapDepth" WasmEngine.ToIR.TrapReason.CallDepth
    emitTrap chunk cacheMem frameBytes "trapFuel" WasmEngine.ToIR.TrapReason.FuelExhausted
    emitTrap chunk cacheMem frameBytes "trapUnreachable" WasmEngine.ToIR.TrapReason.Unreachable
    emitTrap chunk cacheMem frameBytes Traps.OutOfBounds WasmEngine.ToIR.TrapReason.OutOfBounds
    emitTrap chunk cacheMem frameBytes Traps.DivideByZero WasmEngine.ToIR.TrapReason.DivideByZero
    emitTrap chunk cacheMem frameBytes Traps.IntegerOverflow WasmEngine.ToIR.TrapReason.IntegerOverflow
    emitTrap chunk cacheMem frameBytes Traps.InvalidConversion WasmEngine.ToIR.TrapReason.InvalidConversion
    emitTrap chunk cacheMem frameBytes Traps.UnalignedAtomic WasmEngine.ToIR.TrapReason.UnalignedAtomic
    emitTrap chunk cacheMem frameBytes Traps.ExpectedSharedMemory WasmEngine.ToIR.TrapReason.ExpectedSharedMemory
    if state.IndirectUsed then
        emitTrap chunk cacheMem frameBytes "trapTableBounds" WasmEngine.ToIR.TrapReason.TableBounds
        emitTrap chunk cacheMem frameBytes "trapNullElement" WasmEngine.ToIR.TrapReason.NullElement
        emitTrap chunk cacheMem frameBytes "trapSignatureMismatch" WasmEngine.ToIR.TrapReason.SignatureMismatch
    // Callee traps are propagated, never rewritten: the failing body already
    // stored the reason in the invocation's shared trap cell.
    chunk.Label "trapPropagate"
    chunk.Emit(xorRegReg32 Reg.RAX Reg.RAX)
    emitEpilogue chunk cacheMem frameBytes
    let labels, bytes = chunk.Finish()
    if not (labels.ContainsKey "body") then reject "baseline body label was not emitted"
    let main =
        match hostArity with
        | ValueSome _ ->
            if not (labels.ContainsKey "main") then reject "baseline entry labels were not emitted"
            labels.["main"]
        | ValueNone -> labels.["body"]
    struct (bytes, labels.["body"], main, state.Patches.ToArray())

// ============================================================================
// Module admission
// ============================================================================

/// Compile every function (imports first, then defined bodies) as one checked
/// unit with symbolic external call sites. The returned tuples are
/// (native bytes, body entry offset, host entry offset, patches), matching the
/// checked unit shape plus relocations. A module with imports needs the
/// checked import trampoline; its call word is emitted as the import symbol and
/// resolved by `relocateUnits` (in process) or by the cold artifact reader.
let private compileUnitsCore (hot: WasmEngine.TierUp.HotOptions voption) (validated: WasmIR.Module)
                             (maxFrameBytes: int) (maxEmittedBytes: int)
                             (sink: int -> BaselineUnit -> unit) : struct (int * int) =
    if isNull (box validated) then nullArg (nameof validated)
    let module' = WasmEngine.Validation.moduleAst validated
    let types = List.toArray module'.Types
    // Function imports populate the front of the module function index space
    // and the descriptor table. Every numeric parameter and single result of
    // any numeric type is admitted. Memory imports have their own index space.
    let importSignatures =
        module'.Imports
        |> List.choose (fun import ->
            match import.Desc with
            | ImportMem _ -> None
            | ImportFunc typeIdx ->
                if typeIdx < 0 || typeIdx >= types.Length then
                    reject (sprintf "import %s.%s names type index %d out of range" import.Module import.Name typeIdx)
                let signature = types.[typeIdx]
                resultType signature.Results |> ignore
                Some signature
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
    let hasMemory = validated.Memory.IsSome
    // Host and private memory both use direct packed bytes in linear memory.
    let tagged = false
    // The same page maximum the checked tier uses, and the same one Compile
    // reserves backing for when the module grows: the declared maximum clamped
    // to the page policy cap.
    let maxPages = WasmEngine.Validation.memoryMaxPages validated
    let globals = module'.Globals |> List.map (fun global' -> global'.Type) |> List.toArray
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
    // Module-wide loop ordinals: the tier table flattens Validation.loopSites in
    // pre-order across functions. Built once per module, only when hooks can be
    // emitted at all.
    let hotEnabled =
        match hot with
        | ValueSome options -> options.Enabled
        | ValueNone -> false
    let loopOrdinals =
        if hotEnabled then
            let ordinals = Dictionary<struct (int * int), int>()
            for ordinal, site in Array.indexed (WasmEngine.Validation.loopSites validated) do
                ordinals.[struct (site.FunctionIndex, site.SiteId)] <- ordinal
            ordinals
        else Dictionary<struct (int * int), int>()
    // A direct call names its target by module function index, where imports
    // occupy the front exactly as they do in the descriptor table.
    let calls = Array.zeroCreate<CallInfo> count
    for importIndex, signature in Array.indexed importSignatures do
        calls.[importIndex] <-
            { Params = List.toArray signature.Params
              Result = resultType signature.Results }
    for definedIndex, func in List.indexed code do
        let signature = types.[func.TypeIdx]
        calls.[importCount + definedIndex] <-
            { Params = List.toArray signature.Params
              Result = resultType signature.Results }
    // A host entry is emitted only for a function exposed to the host (or to an
    // exported table); arity < 0 is a private caller-only index. The exposed
    // boundary must agree with the function's type or it fails closed.
    let hostArityOf (signature: FuncType) (moduleIndex: int) =
        let callable = signatures.[moduleIndex]
        if callable.Arity < 0 then ValueNone
        else
            let expected = resultType signature.Results
            if callable.Arity <> signature.Params.Length || callable.Result <> expected then
                reject (sprintf "function %d host signature disagrees with its type" moduleIndex)
            ValueSome signature.Params.Length
    let mutable total = 0
    let mutable largestFrame = 0
    for importIndex, signature in Array.indexed importSignatures do
        let parameters = List.toArray signature.Params
        let result = resultType signature.Results
        let hostArity = hostArityOf signature importIndex
        let charge = charges.[importIndex]
        if charge <= 0 then reject (sprintf "import %d has no entry charge" importIndex)
        let unit = emitImportUnit charge importIndex parameters result hostArity
        let struct (bytes, _, _, _) = unit
        total <- total + bytes.Length
        if total > maxEmittedBytes then
            reject (sprintf "native code exceeds the %d byte limit" maxEmittedBytes)
        sink importIndex unit
    let mutable definedIndex = 0
    for func in code do
        let moduleIndex = importCount + definedIndex
        let signature = types.[func.TypeIdx]
        let result = resultType signature.Results
        let parameters = List.toArray signature.Params
        let paramCount = parameters.Length
        let declared =
            func.Locals
            |> List.sumBy (fun local ->
                if local.Count < 0 then
                    reject (sprintf "function %d declares a negative local count" moduleIndex)
                local.Count)
        let localTypes = WasmEngine.Validation.functionLocalTypes validated moduleIndex
        if localTypes.Length <> paramCount + declared then
            reject (sprintf "function %d local types disagree with its declaration" moduleIndex)
        let hostArity = hostArityOf signature moduleIndex
        let charge = charges.[moduleIndex]
        if charge <= 0 then reject (sprintf "function %d has no entry charge" moduleIndex)
        let sites = WasmEngine.Validation.functionLoopSites validated moduleIndex
        let analysis = analyzeBody paramCount declared sites calls shape globals hasMemory result func.Body
        let hotFor =
            match hot with
            | ValueSome options when hotEnabled ->
                ValueSome
                    { Options = options
                      FunctionIndex = moduleIndex
                      FunctionCount = count
                      LoopOrdinals = loopOrdinals }
            | _ -> ValueNone
        largestFrame <- max largestFrame (frameBytesOf analysis (analysis.UsesMemory && hasMemory && not tagged))
        let unit =
            emitFunction maxFrameBytes charge paramCount localTypes result hostArity calls shape globals
                         hasMemory validated.HostMemory validated.IsSharedMemory tagged maxPages analysis hotFor func.Body
        let struct (bytes, _, _, _) = unit
        total <- total + bytes.Length
        if total > maxEmittedBytes then
            reject (sprintf "native code exceeds the %d byte limit" maxEmittedBytes)
        sink moduleIndex unit
        definedIndex <- definedIndex + 1
    struct (total, largestFrame)

/// Compile every function (imports first, then defined bodies) as one checked
/// unit with symbolic external call sites. `hot` selects the opt-in tiering
/// hooks; `ValueNone` is the ordinary, byte-identical baseline emission. The
/// returned tuples are (native bytes, body entry offset, host entry offset,
/// patches), matching the checked unit shape plus relocations. A module with
/// imports needs the checked import trampoline; its call word is emitted as the
/// import symbol and resolved by `relocateUnits` (in process) or by the cold
/// artifact reader.
let compileUnitsToWithHot (validated: WasmIR.Module) (maxFrameBytes: int) (maxEmittedBytes: int)
                          (hot: WasmEngine.TierUp.HotOptions)
                          (sink: int -> BaselineUnit -> unit) : int =
    let struct (total, _) = compileUnitsCore (ValueSome hot) validated maxFrameBytes maxEmittedBytes sink
    total

/// Ordinary emission: no tiering hooks and no reference to any tiering field.
let compileUnitsTo (validated: WasmIR.Module) (maxFrameBytes: int) (maxEmittedBytes: int)
                   (sink: int -> BaselineUnit -> unit) : int =
    let struct (total, _) = compileUnitsCore ValueNone validated maxFrameBytes maxEmittedBytes sink
    total

/// Materialising convenience: compile every unit into one array in module
/// function index order (imports first). The cold writer can instead stream
/// each unit at emission time with `compileUnitsTo`.
let compileUnitsWithHot (validated: WasmIR.Module) (maxFrameBytes: int) (maxEmittedBytes: int)
                        (hot: WasmEngine.TierUp.HotOptions) : BaselineUnit[] * int * int =
    let units = Array.zeroCreate<BaselineUnit> validated.CallableSignatures.Length
    let struct (total, largestFrame) =
        compileUnitsCore (ValueSome hot) validated maxFrameBytes maxEmittedBytes (fun index unit -> units.[index] <- unit)
    units, total, largestFrame

/// Also returns the emitted bytes and the largest native frame of any body.
let compileUnits (validated: WasmIR.Module) (maxFrameBytes: int) (maxEmittedBytes: int) : BaselineUnit[] * int * int =
    let units = Array.zeroCreate<BaselineUnit> validated.CallableSignatures.Length
    let struct (total, largestFrame) =
        compileUnitsCore ValueNone validated maxFrameBytes maxEmittedBytes (fun index unit -> units.[index] <- unit)
    units, total, largestFrame

/// Resolve one unit's symbolic import call words against this process's checked
/// import trampoline and return the concrete chunk shape the loader expects.
let relocateUnit (importAddr: int64) (unit: BaselineUnit) : struct (byte[] * int * int) =
    let struct (bytes, body, main, patches) = unit
    for struct (offset, symbol) in patches do
        if symbol <> 2L then reject (sprintf "unknown baseline relocation symbol %d" symbol)
        if importAddr = 0L then reject "a baseline import call requires the checked import trampoline"
        if offset < 0 || offset > bytes.Length - 12 ||
           bytes.[offset] <> 0x48uy || bytes.[offset + 1] <> 0xB8uy ||
           bytes.[offset + 10] <> 0xFFuy || bytes.[offset + 11] <> 0xD0uy then
            reject "malformed baseline import call slot"
        BinaryPrimitives.WriteInt64LittleEndian(bytes.AsSpan(offset + 2, 8), importAddr)
    struct (bytes, body, main)

let relocateUnits (importAddr: int64) (units: BaselineUnit[]) : struct (byte[] * int * int)[] * int =
    let mutable total = 0
    let chunks =
        units
        |> Array.map (fun unit ->
            let struct (bytes, _, _, _) = unit
            total <- total + bytes.Length
            relocateUnit importAddr unit)
    chunks, total

/// In-process convenience: compile and resolve symbolic import calls against
/// the checked trampoline address. Returns the same chunk shape the checked
/// tier produces.
let compileValidatedWithHot (validated: WasmIR.Module) (maxFrameBytes: int) (maxEmittedBytes: int)
                            (importAddr: int64) (hot: WasmEngine.TierUp.HotOptions) =
    let units, _, _ = compileUnitsWithHot validated maxFrameBytes maxEmittedBytes hot
    relocateUnits importAddr units

let compileValidated (validated: WasmIR.Module) (maxFrameBytes: int) (maxEmittedBytes: int)
                     (importAddr: int64) =
    let units, _, _ = compileUnits validated maxFrameBytes maxEmittedBytes
    relocateUnits importAddr units
