/// Bounded, direct baseline emitter for validated Wasm (target-neutral: Masm).
///
/// This is a deliberately small, self-contained cut: it lowers structured
/// control (block / loop / if-else / br / br_if / br_table / return /
/// unreachable), locals, `drop`, `select`, direct and fixed-table indirect
/// calls, function imports, i32/i64/f32/f64 constants, globals and typed
/// `global.get`/`global.set`, `memory.size`/`memory.grow`, and the typed
/// value transport every one of those needs directly to machine code.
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
///   unit runs the same entry guard and calls the instance's native host
///   bridge (read from the instance, so the unit carries no address at all)
///   through the per-invocation packet, as an ordinary native call per `Abi`.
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
open Js.Asm
open Js.Asm.Machine
open Js.Asm.BackendInterface
open WasmEngine.Ast
open WasmEngine.BaselineCore
open WasmEngine.WasmConvention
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

/// One symbolic external call site in emitted bytes (offset, symbol). Baseline
/// units no longer emit any: every native call reads its target from the
/// instance. The shape is kept for the unit/artifact format.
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

/// Parameter i of this body, at the checked internal calling-convention slot.
let private paramOffset (index: int) = argSlot index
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
      /// SP = FP - Reserve after the prologue.
      Reserve: int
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
    chunk.Emit(storeFp (if widthOf t = 4 then W32 else W64) target reg)

let private emitLocalGet (state: EmitState) index =
    let t = localType state index
    pushLocalRef state.Ctx t index

let private emitStoreTopToLocal (state: EmitState) (index: int) (t: ValType) (slot: int) =
    let target = localOffsetOf state.ParamCount state.MaxDepth index
    let chunk = state.Ctx.Chunk
    let is64 = widthOf t = 8
    match state.Ctx.Locs.[slot] with
    | InGp r -> storeLocalFromReg chunk target t r
    | InFp x -> chunk.Emit(Masm.fStore (precOf is64) (Mem.at Reg.FP target) x)
    | Const32 u when not is64 -> chunk.Emit(Masm.storeImm W32 (Mem.at Reg.FP target) (int64 u))
    | _ ->
        if is64 then loadRaw state.Ctx result slot else loadRaw32 state.Ctx result slot
        storeLocalFromReg chunk target t result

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

/// [instance + disp] as a memory operand.
let private inst (disp: int) = Mem.at instance disp

/// Global slots live at [instance + GlobalsOffset + index*8] as the checked
/// tier addresses them; the emitter moves the declared width.
let private emitGlobalGet (state: EmitState) index =
    let t = state.Globals.[index].ValType
    let chunk = state.Ctx.Chunk
    chunk.Emit(Masm.load W64 false scratch4 (inst WasmEngine.ToIR.InstanceLayout.GlobalsOffset))
    chunk.Emit(Masm.load (if widthOf t = 4 then W32 else W64) false result (Mem.at scratch4 (index * 8)))
    pushResult state.Ctx t

let private emitGlobalSet (state: EmitState) index =
    let t = state.Globals.[index].ValType
    let slot = state.Ctx.Depth - 1
    let chunk = state.Ctx.Chunk
    (if widthOf t = 4 then loadRaw32 state.Ctx result slot else loadRaw state.Ctx result slot)
    chunk.Emit(Masm.load W64 false scratch4 (inst WasmEngine.ToIR.InstanceLayout.GlobalsOffset))
    chunk.Emit(Masm.store (if widthOf t = 4 then W32 else W64) (Mem.at scratch4 (index * 8)) result)
    popN state.Ctx 1

/// Load the instance's current page count into `result`: length in bytes, shifted.
/// Kept in one place for `memory.size` and `memory.grow`.
let private emitCurrentPages (chunk: Chunk) (cacheMem: bool) (isShared: bool) =
    if isShared then
        chunk.Emit(Masm.load W64 false result (inst WasmEngine.ToIR.InstanceLayout.SharedLengthPtrOffset))
        chunk.Emit(Masm.atomicLoad W64 result (Mem.at result 0))
    elif cacheMem then
        chunk.Emit(Masm.mov W64 result memLen)
    else
        chunk.Emit(Masm.load W64 false result (inst WasmEngine.ToIR.InstanceLayout.MemoryLengthOffset))
    chunk.Emit(Masm.alu Shr W64 result result (Imm 16L))

/// `memory.size`. The page count is read per instruction, so a grow earlier in
/// the same invocation is visible to the very next size and the length is
/// always the one published for *this* instance.
let private emitMemorySize (state: EmitState) =
    emitCurrentPages state.Ctx.Chunk state.CacheMem state.Ctx.Memory.IsShared
    pushResult state.Ctx I32

let private emitReloadMemCache (chunk: Chunk) (cacheMem: bool) =
    if cacheMem then
        chunk.Emit(Masm.load W64 false memBase (inst WasmEngine.ToIR.InstanceLayout.MemoryOffset))
        chunk.Emit(Masm.load W64 false memLen (inst WasmEngine.ToIR.InstanceLayout.MemoryLengthOffset))

/// Branch to `trapPropagate` when the invocation's shared trap cell is set.
let private emitTrapCellCheck (chunk: Chunk) =
    chunk.Emit(Masm.load W64 false scratch3 (inst WasmEngine.ToIR.InstanceLayout.TrapOffset))
    chunk.Emit(Masm.load W32 false scratch4 (Mem.at scratch3 0))
    chunk.Branch(CCmp(Ne, W32, scratch4, Imm 0L), "trapPropagate")

/// Call the instance's import bridge, bridge(instance), as a native call from a
/// body frame whose SP is FP - reserve; the result is left in `result`.
let private emitImportBridgeCall (chunk: Chunk) (reserve: int) =
    chunk.Emit(moveToArg 0 instance)
    chunk.Emit(Masm.load W64 false result (inst WasmEngine.ToIR.InstanceLayout.ImportBridgeOffset))
    chunk.Emit(nativeCallInFrame result reserve)
    chunk.Emit(nativeResultToResult ())

/// `memory.grow`. The delta operand is an i32 whose WebAssembly meaning is an
/// unsigned page count, so it is loaded with a 32-bit move (zero-extending the
/// upper half) rather than sign-extended. `old + delta` is a 64-bit sum of two
/// values at most 2^32-1, so it cannot wrap; the unsigned comparison against
/// this module's checked maximum rejects -1 (0xFFFFFFFF), any high-bit delta
/// and every overflow with -1. A rejected grow changes neither the published
/// length nor any byte. A successful grow publishes `requested << 16` bytes and
/// returns the previous page count; the reserved backing was zeroed once at
/// instantiation, so the newly visible suffix is zero even if a later access in
/// this same invocation traps. Shared memory publishes with a seq-cst
/// compare-exchange loop on the shared length word.
let private emitMemoryGrow (state: EmitState) =
    let chunk = state.Ctx.Chunk
    if state.Ctx.Memory.IsShared then
        let retry = newLabel state "grow_cas_retry"
        let success = newLabel state "grow_cas_ok"
        let fail = newLabel state "grow_fail"
        let doneLabel = newLabel state "grow_done"
        flushAll state.Ctx
        loadRaw32 state.Ctx scratch1 (state.Ctx.Depth - 1)
        chunk.Emit(Masm.load W64 false scratch4 (inst WasmEngine.ToIR.InstanceLayout.SharedLengthPtrOffset))
        chunk.Emit(Masm.atomicLoad W64 result (Mem.at scratch4 0))
        chunk.Label retry
        // result = observed length; scratch2 = requested length.
        chunk.Emit(Masm.alu Shr W64 scratch2 result (Imm 16L))
        chunk.Emit(Masm.alu Add W64 scratch2 scratch2 (Rg scratch1))
        chunk.Branch(CCmpMem(GtU, W64, scratch2, inst WasmEngine.ToIR.InstanceLayout.SharedMaxPagesOffset), fail)
        chunk.Emit(Masm.alu Shl W64 scratch2 scratch2 (Imm 16L))
        chunk.Emit(Masm.compareExchange W64 scratch3 (Mem.at scratch4 0) result scratch2)
        chunk.Branch(CCmp(Eq, W64, scratch3, Rg result), success)
        chunk.Emit(Masm.mov W64 result scratch3)
        chunk.Jump retry
        chunk.Label success
        chunk.Emit(Masm.alu Shr W64 result result (Imm 16L))
        chunk.Emit(Masm.store W64 (inst WasmEngine.ToIR.InstanceLayout.MemoryLengthOffset) scratch2)
        chunk.Jump doneLabel
        chunk.Label fail
        chunk.Emit(Masm.movImm W32 result 0xFFFFFFFFL)
        chunk.Label doneLabel
        popN state.Ctx 1
        pushResult state.Ctx I32
    elif state.Ctx.Memory.HostMemory then
        flushAll state.Ctx
        chunk.Emit(Masm.load W64 false scratch4 (inst WasmEngine.ToIR.InstanceLayout.ArgsOffset))
        chunk.Emit(Masm.storeImm W64 (Mem.at scratch4 0) -1L)
        loadRaw32 state.Ctx scratch3 (state.Ctx.Depth - 1)
        chunk.Emit(Masm.store W64 (Mem.at scratch4 8) scratch3)
        chunk.Emit(loadFp W64 scratch3 depthSlot)
        chunk.Emit(Masm.alu Sub W64 scratch3 scratch3 (Imm 1L))
        chunk.Emit(Masm.store W64 (inst WasmEngine.ToIR.InstanceLayout.DepthOffset) scratch3)
        emitImportBridgeCall chunk state.Reserve
        emitTrapCellCheck chunk
        emitReloadMemCache chunk state.CacheMem
        popN state.Ctx 1
        pushResult state.Ctx I32
    else
        let maxPages = state.Ctx.Memory.MaxPages
        let fail = newLabel state "grow_fail"
        let doneLabel = newLabel state "grow_done"
        flushAll state.Ctx
        // `result` keeps the previous page count to return on success.
        emitCurrentPages chunk state.CacheMem false
        loadRaw32 state.Ctx scratch1 (state.Ctx.Depth - 1)
        chunk.Emit(Masm.alu Add W64 scratch2 result (Rg scratch1))
        chunk.Branch(CCmp(GtU, W64, scratch2, Imm(int64 maxPages)), fail)
        chunk.Emit(Masm.alu Shl W64 scratch2 scratch2 (Imm 16L))
        chunk.Emit(Masm.store W64 (inst WasmEngine.ToIR.InstanceLayout.MemoryLengthOffset) scratch2)
        if state.CacheMem then chunk.Emit(Masm.mov W64 memLen scratch2)
        chunk.Jump doneLabel
        chunk.Label fail
        chunk.Emit(Masm.movImm W32 result 0xFFFFFFFFL)
        chunk.Label doneLabel
        popN state.Ctx 1
        pushResult state.Ctx I32

/// Compute the effective logical address and prove it before touching memory.
/// `result` = logical address, `scratch1` = exclusive end; the physical
/// address is left in `addressReg`.
let private emitCheckedBaseCore (ctx: EmitContext) (cacheMem: bool) (tagged: bool) (isShared: bool) (checkAlign: bool)
                                (memArg: MemArg) (addressSlot: int) (widthBytes: int) =
    let chunk = ctx.Chunk
    // The validated offset is a u32 kept as an int32 bit pattern.
    let offset = int64 (uint32 memArg.Offset)
    match ctx.Locs.[addressSlot] with
    | Const32 c -> chunk.Emit(Masm.movImm W64 result (int64 c + offset))
    | _ ->
        loadRaw32 ctx result addressSlot
        if offset <> 0L then chunk.Emit(Masm.alu Add W64 result result (Imm offset))
    if checkAlign && widthBytes > 1 then
        chunk.Branch(CTest(false, W64, result, Imm(int64 (widthBytes - 1))), Traps.UnalignedAtomic)
    chunk.Emit(Masm.lea scratch1 (Mem.at result widthBytes))
    if isShared then
        chunk.Emit(Masm.load W64 false addressReg (inst WasmEngine.ToIR.InstanceLayout.SharedLengthPtrOffset))
        chunk.Branch(CCmpMem(GtU, W64, scratch1, Mem.at addressReg 0), Traps.OutOfBounds)
        if cacheMem then
            chunk.Emit(Masm.alu Add W64 addressReg memBase (Rg result))
        else
            chunk.Emit(Masm.load W64 false addressReg (inst WasmEngine.ToIR.InstanceLayout.MemoryOffset))
            chunk.Emit(Masm.alu Add W64 addressReg addressReg (Rg result))
    elif cacheMem then
        chunk.Branch(CCmp(GtU, W64, scratch1, Rg memLen), Traps.OutOfBounds)
        chunk.Emit(Masm.alu Add W64 addressReg memBase (Rg result))
    else
        chunk.Branch(CCmpMem(GtU, W64, scratch1, inst WasmEngine.ToIR.InstanceLayout.MemoryLengthOffset), Traps.OutOfBounds)
        chunk.Emit(Masm.load W64 false addressReg (inst WasmEngine.ToIR.InstanceLayout.MemoryOffset))
        if tagged then chunk.Emit(Masm.lea addressReg (Mem.idx addressReg result 4 0))
        else chunk.Emit(Masm.alu Add W64 addressReg addressReg (Rg result))

// ----------------------------------------------------------------------------
// Frame
// ----------------------------------------------------------------------------
// After the prologue:
//   [FP + 16 + 8i]           caller's call words (WasmConvention.callerSlot)
//   [FP + 8], [FP]           return address, caller FP (enterFrame)
//   [FP - 8]                 caller's `instance` register
//   [FP - 16 - 8i]           operand slots, then declared locals
//   [FP - frameBytes - 8]    caller's memBase  (cacheMem)
//   [FP - frameBytes]        caller's memLen   (cacheMem)
// SP = FP - reserve, reserve = roundStack(8 + frameBytes).

let private savedInstanceSlot = -8

/// Stack bytes reserved below FP by the body prologue.
let private reserveOf (frameBytes: int) = Abi.roundStack (8 + frameBytes)

let private emitRestoreMemCache (chunk: Chunk) (cacheMem: bool) (frameBytes: int) =
    if cacheMem then
        chunk.Emit(loadFp W64 memBase -(8 + frameBytes))
        chunk.Emit(loadFp W64 memLen -frameBytes)

/// Restore the caller's callee-saved registers and leave the frame (no return).
let private emitLeaveBody (chunk: Chunk) (cacheMem: bool) (frameBytes: int) =
    emitRestoreMemCache chunk cacheMem frameBytes
    chunk.Emit(loadFp W64 instance savedInstanceSlot)
    chunk.Emit(Masm.leaveFrame ())

let private emitTrap (chunk: Chunk) (cacheMem: bool) (frameBytes: int) (label: string) (reason: int64) =
    chunk.Label label
    // InstanceLayout.TrapOffset holds the invocation's trap-cell pointer, not
    // the reason. Load it and store through it like the checked trap helper.
    chunk.Emit(Masm.load W64 false scratch3 (inst WasmEngine.ToIR.InstanceLayout.TrapOffset))
    chunk.Emit(Masm.storeImm W32 (Mem.at scratch3 0) reason)
    chunk.Emit(Masm.movImm W32 result 0L)
    emitLeaveBody chunk cacheMem frameBytes
    chunk.Emit(Masm.ret ())

/// Body entry prologue. Arguments are the checked internal call shape on the
/// stack: [FP+24]=instance, [FP+32]=logical depth, [FP+40+8i]=parameter i.
/// The saved instance register lives at [FP-8]; operand slots start at [FP-16].
let private emitBodyPrologue (chunk: Chunk) (cacheMem: bool) (frameBytes: int) =
    chunk.Emit(Masm.enterFrame ())
    chunk.Emit(Masm.adjustSp -(reserveOf frameBytes))
    chunk.Emit(storeFp W64 savedInstanceSlot instance)
    // Keep the instance in a callee-saved register: trap handlers also need it.
    chunk.Emit(loadFp W64 instance instanceSlot)
    if cacheMem then
        chunk.Emit(storeFp W64 -(8 + frameBytes) memBase)
        chunk.Emit(storeFp W64 -frameBytes memLen)
        emitReloadMemCache chunk true

let private emitEpilogue (chunk: Chunk) (cacheMem: bool) (frameBytes: int) =
    emitLeaveBody chunk cacheMem frameBytes
    chunk.Emit(Masm.ret ())

/// Charge one function entry exactly as the checked pipeline's guardEntry:
/// depth first, then work (including its exhaustion trap), then fuel, then the
/// body. On failure store the shared trap word and return 0.
let private emitEntryGuard (chunk: Chunk) (charge: int) =
    // depth is the caller-supplied logical depth, not a context slot.
    chunk.Emit(loadFp W64 scratch3 depthSlot)
    chunk.Branch(CTest(true, W64, scratch3, Rg scratch3), "trapDepth")

    let work = inst WasmEngine.ToIR.InstanceLayout.WorkOffset
    chunk.Emit(Masm.load W64 false scratch3 work)
    chunk.Branch(CCmp(Lt, W64, scratch3, Imm(int64 charge)), "trapFuel")
    chunk.Emit(Masm.alu Sub W64 scratch3 scratch3 (Imm(int64 charge)))
    chunk.Emit(Masm.store W64 work scratch3)

    let fuel = inst WasmEngine.ToIR.InstanceLayout.FuelOffset
    chunk.Emit(Masm.load W64 false scratch3 fuel)
    chunk.Branch(CTest(true, W64, scratch3, Rg scratch3), "trapFuel")
    chunk.Emit(Masm.alu Sub W64 scratch3 scratch3 (Imm 1L))
    chunk.Emit(Masm.store W64 fuel scratch3)

/// Host entry: an ordinary native function, fn(instance) -> raw result word,
/// over the checked internal calling convention. It saves the native
/// callee-saved registers wasm code may clobber, reads the logical depth and
/// parameters from the invocation context, and calls the same `body` entry
/// published in the descriptor table. The packet holds one raw 64-bit word
/// per parameter, so i64 and f64 values cross the JS boundary as their exact
/// bits. It owns no arithmetic and no guard of its own. Only exposed
/// functions (CallableSignature.Arity >= 0) get one; private callees are
/// reached through the descriptor table.
let private emitHostEntry (chunk: Chunk) (arity: int) =
    let saved = nativeEntrySaved ()
    chunk.Emit(Masm.enterFrame ())
    chunk.Emit(Masm.push saved)
    chunk.Emit(Masm.mov W64 instance (Abi.arg 0))
    chunk.Emit(Masm.load W64 false scratch3 (inst WasmEngine.ToIR.InstanceLayout.ArgsOffset))
    // Call words: target (unused), instance, depth, parameter 0 .. arity-1.
    let words = headerWords + arity
    let bytes = outgoingBytes words
    chunk.Emit(Masm.adjustSp -bytes)
    chunk.Emit(Masm.storeImm W64 (Mem.at Reg.SP 0) 0L)
    chunk.Emit(Masm.store W64 (Mem.at Reg.SP 8) instance)
    chunk.Emit(Masm.load W64 false scratch4 (inst WasmEngine.ToIR.InstanceLayout.DepthOffset))
    chunk.Emit(Masm.store W64 (Mem.at Reg.SP 16) scratch4)
    for index in 0 .. arity - 1 do
        chunk.Emit(Masm.load W64 false scratch4 (Mem.at scratch3 (8 * (index + 1))))
        chunk.Emit(Masm.store W64 (Mem.at Reg.SP (8 * (headerWords + index))) scratch4)
    chunk.Call "body"
    chunk.Emit(Masm.adjustSp bytes)
    chunk.Emit(Masm.pop saved)
    let ret = Abi.ret ()
    if ret <> result then chunk.Emit(Masm.mov W64 ret result)
    chunk.Emit(Masm.leaveFrame ())
    chunk.Emit(Masm.ret ())

let private emitFuelGuard (chunk: Chunk) =
    // The same shape as the checked tier's chargeFuel: charge once per loop
    // iteration (including the first) and trap on exhaustion.
    let fuel = inst WasmEngine.ToIR.InstanceLayout.FuelOffset
    chunk.Emit(Masm.load W64 false scratch3 fuel)
    chunk.Branch(CTest(true, W64, scratch3, Rg scratch3), "trapFuel")
    chunk.Emit(Masm.alu Sub W64 scratch3 scratch3 (Imm 1L))
    chunk.Emit(Masm.store W64 fuel scratch3)

// ----------------------------------------------------------------------------
// Opt-in tiering hooks
// ----------------------------------------------------------------------------
// All of this is emitted only when the compile-time policy asks for it, so a
// forced baseline module with no hot options is the ordinary shape. Every
// site re-reads the instance: no table or entry pointer is carried across a
// call, so a frame can never outlive the code/table it used.

/// Call the managed tier hook, hook(instance, request), as an ordinary native
/// call (the instance holds the hook's native function pointer). The request
/// word is `kind & 3`, function index in bits 2..31, global loop ordinal in
/// bits 32..63 (the same packing `TierUp.HotOptions` consumers read). The
/// instance is still live afterwards (callee-saved). Jumps to `skip` when no
/// hook is installed. The hook's status word is ignored.
let private emitHookInvoke (chunk: Chunk) (reserve: int) (kind: int) (functionIndex: int)
                           (ordinal: int) (skip: string) =
    chunk.Emit(Masm.load W64 false result (inst WasmEngine.ToIR.InstanceLayout.HotHookOffset))
    chunk.Branch(CTest(true, W64, result, Rg result), skip)
    let request =
        (int64 (kind &&& 3))
        ||| (int64 (functionIndex &&& 0x3FFFFFFF) <<< 2)
        ||| (int64 ordinal <<< 32)
    chunk.Emit(moveToArg 0 instance)
    chunk.Emit(Masm.movImm W64 (Abi.arg 1) request)
    chunk.Emit(nativeCallInFrame result reserve)

/// Tail transfer into a published entry held in `scratch1`. The original call
/// frame ([target][instance][depth] above the return address) is left intact,
/// so the published entry returns straight to the original caller. Shared by
/// the hot-call counter and the loop-backedge trampoline.
let private emitHotTransferTail (chunk: Chunk) (cacheMem: bool) (frameBytes: int) =
    emitLeaveBody chunk cacheMem frameBytes
    chunk.Emit(Masm.jumpReg scratch1)

/// Body-entry hook, emitted at the `body` label *before* the prologue. At that
/// point only the caller's call words exist (WasmConvention.entrySpSlot), so no
/// frame register exists yet. A published entry is entered with the untouched
/// frame, which is exactly a checked-tier function entry: it performs its own
/// depth/work/fuel guard exactly once.
let private emitHotEntry (chunk: Chunk) (hot: HotEmit) =
    let none = "hotentry_none"
    let record = hotFunctionBase hot
    chunk.Emit(Masm.load W64 false scratch3 (Mem.at Reg.SP (entrySpSlot 1)))
    chunk.Emit(Masm.load W64 false scratch3 (Mem.at scratch3 WasmEngine.ToIR.InstanceLayout.HotOffset))
    chunk.Branch(CTest(true, W64, scratch3, Rg scratch3), none)
    chunk.Emit(Masm.atomicLoad W64 result (Mem.at scratch3 (record + 8)))
    chunk.Branch(CTest(true, W64, result, Rg result), none)
    chunk.Emit(Masm.jumpReg result)
    chunk.Label none

/// Hot-call counter, emitted after the prologue and before the entry guard.
/// The countdown lives in the shared record (managed code initialises it to the
/// threshold): the first k entries decrement it and stay baseline; entry k+1
/// finds zero, calls the hook to publish, and transfers on that same call.
let private emitHotCallCounter (chunk: Chunk) (hot: HotEmit) (cacheMem: bool) (frameBytes: int) =
    let skip = "hotcall_skip"
    let fire = "hotcall_fire"
    let transfer = "hotcall_transfer"
    let record = hotFunctionBase hot
    let reserve = reserveOf frameBytes
    chunk.Emit(Masm.load W64 false scratch3 (inst WasmEngine.ToIR.InstanceLayout.HotOffset))
    chunk.Branch(CTest(true, W64, scratch3, Rg scratch3), skip)
    // A published entry already transferred at the pre-prologue check; take it
    // here too so a concurrent publication on another thread still transfers.
    chunk.Emit(Masm.atomicLoad W64 scratch1 (Mem.at scratch3 (record + 8)))
    chunk.Branch(CTest(false, W64, scratch1, Rg scratch1), transfer)
    chunk.Emit(Masm.load W64 false result (Mem.at scratch3 record))
    chunk.Branch(CCmp(Lt, W64, result, Imm 0L), skip)
    chunk.Branch(CCmp(Eq, W64, result, Imm 0L), fire)
    chunk.Emit(Masm.alu Sub W64 result result (Imm 1L))
    chunk.Emit(Masm.store W64 (Mem.at scratch3 record) result)
    chunk.Jump skip
    chunk.Label fire
    emitHookInvoke chunk reserve 0 hot.FunctionIndex 0 skip
    emitReloadMemCache chunk cacheMem
    // The hook clobbers caller-saved registers: reload table and entry.
    chunk.Emit(Masm.load W64 false scratch3 (inst WasmEngine.ToIR.InstanceLayout.HotOffset))
    chunk.Branch(CTest(true, W64, scratch3, Rg scratch3), skip)
    chunk.Emit(Masm.atomicLoad W64 scratch1 (Mem.at scratch3 (record + 8)))
    chunk.Branch(CTest(true, W64, scratch1, Rg scratch1), skip)
    chunk.Label transfer
    emitHotTransferTail chunk cacheMem frameBytes
    chunk.Label skip

/// Write the OSR snapshot the side entry reads from [instance+ArgsOffset]:
/// p[0]=function index, p[1]=global loop ordinal, then the parameters and
/// declared locals in Wasm local-index order, then the loop header operand
/// prefix bottom-to-top. One raw 64-bit word each; 32-bit values are
/// zero-extended so the reader masks by type. Uses `result`/`scratch4` only,
/// so the caller's entry pointer in `scratch1` survives.
let private emitHotSnapshot (state: EmitState) (hot: HotEmit) (ordinal: int) (floor: int)
                            (floorTypes: ValType[]) =
    let chunk = state.Ctx.Chunk
    chunk.Emit(Masm.load W64 false scratch4 (inst WasmEngine.ToIR.InstanceLayout.ArgsOffset))
    chunk.Emit(Masm.storeImm W64 (Mem.at scratch4 0) (int64 (uint32 hot.FunctionIndex)))
    chunk.Emit(Masm.storeImm W64 (Mem.at scratch4 8) (int64 (uint32 ordinal)))
    let mutable offset = 16
    for index in 0 .. state.LocalTypes.Length - 1 do
        let t = state.LocalTypes.[index]
        let slot =
            if index < state.ParamCount then paramOffset index
            else localOffset state.MaxDepth (index - state.ParamCount)
        chunk.Emit(loadFp (if widthOf t = 4 then W32 else W64) result slot)
        chunk.Emit(Masm.store W64 (Mem.at scratch4 offset) result)
        offset <- offset + 8
    for index in floor - 1 .. -1 .. 0 do
        let t = floorTypes.[index]
        chunk.Emit(loadFp (if widthOf t = 4 then W32 else W64) result (slotOffset index))
        chunk.Emit(Masm.store W64 (Mem.at scratch4 offset) result)
        offset <- offset + 8

/// Per-loop taken-backedge trampoline. Branches to a loop label target this
/// block instead of the header. Every taken edge pays exactly one loop-header
/// fuel charge first, so no transfer leaves before the charge and a declined
/// attempt resumes at the loop body (never the header) with that charge
/// already paid. A published side entry transfers on every later edge;
/// otherwise the countdown decrements once per taken edge and the hook
/// publishes on the k-th, transferring on that same edge when it succeeds.
let private emitHotBackedge (state: EmitState) (hot: HotEmit) (ordinal: int) (bodyLabel: string)
                            (floor: int) (floorTypes: ValType[]) =
    let chunk = state.Ctx.Chunk
    let record = hotLoopBase hot ordinal
    let count = newLabel state "hotback_count"
    // Pay this iteration's loop charge exactly once, before any decision or
    // transfer. Every path below resumes at the post-charge body label.
    emitFuelGuard chunk
    // Already published: transfer on this edge.
    chunk.Emit(Masm.load W64 false scratch3 (inst WasmEngine.ToIR.InstanceLayout.HotOffset))
    chunk.Branch(CTest(true, W64, scratch3, Rg scratch3), bodyLabel)
    chunk.Emit(Masm.atomicLoad W64 scratch1 (Mem.at scratch3 (record + 8)))
    chunk.Branch(CTest(true, W64, scratch1, Rg scratch1), count)
    emitHotSnapshot state hot ordinal floor floorTypes
    emitHotTransferTail chunk state.CacheMem state.FrameBytes
    // Not published yet: count this taken edge. scratch3 still holds the table.
    chunk.Label count
    chunk.Emit(Masm.load W64 false result (Mem.at scratch3 record))
    chunk.Branch(CCmp(Lt, W64, result, Imm 0L), bodyLabel)
    chunk.Emit(Masm.alu Sub W64 result result (Imm 1L))
    chunk.Emit(Masm.store W64 (Mem.at scratch3 record) result)
    chunk.Branch(CCmp(Ne, W64, result, Imm 0L), bodyLabel)
    // The k-th taken edge: ask the hook, then transfer only if it published.
    emitHookInvoke chunk state.Reserve 1 hot.FunctionIndex ordinal bodyLabel
    emitReloadMemCache chunk state.CacheMem
    chunk.Emit(Masm.load W64 false scratch3 (inst WasmEngine.ToIR.InstanceLayout.HotOffset))
    chunk.Branch(CTest(true, W64, scratch3, Rg scratch3), bodyLabel)
    chunk.Emit(Masm.atomicLoad W64 scratch1 (Mem.at scratch3 (record + 8)))
    chunk.Branch(CTest(true, W64, scratch1, Rg scratch1), bodyLabel)
    emitHotSnapshot state hot ordinal floor floorTypes
    emitHotTransferTail chunk state.CacheMem state.FrameBytes


/// Emit the transfer for a branch to `depth` (0 = innermost control frame).
/// `valueSlot` is the slot holding the carried value, when the target accepts
/// one. The value's recorded type fixes both the load and the store width.
let private emitBranchAction (state: EmitState) (top: int) (depth: int) (valueSlot: int) =
    if depth = top then
        // The outermost label names the function return; a void function
        // labels no value.
        if state.ResultType.IsSome && valueSlot >= 0 then loadSlot state result valueSlot
        emitEpilogue state.Ctx.Chunk state.CacheMem state.FrameBytes
    else
        if depth < 0 || depth > top then reject "invalid branch depth in the baseline emitter"
        let frame = state.Frames.[top - 1 - depth]
        match frame.Kind with
        | FLoop ->
            flushBelow state.Ctx frame.Floor
            // A loop label names its header, so it carries no value.
            state.Ctx.Chunk.Jump frame.StartLabel
        | _ ->
            flushBelow state.Ctx frame.Floor
            if frame.Result.IsSome && valueSlot >= 0 then
                if valueSlot = frame.Floor then
                    if state.Ctx.Locs.[frame.Floor] <> OnSlot then
                        materializeSlot state.Ctx frame.Floor
                else
                    let t = state.Ctx.Types.[valueSlot]
                    loadSlot state result valueSlot
                    if widthOf t = 4 then storeRaw32 state.Ctx result frame.Floor
                    else storeRaw state.Ctx result frame.Floor
            state.Ctx.Chunk.Jump frame.EndLabel

/// The checked internal call frame, shared by direct and indirect calls: the
/// call words are reserved in one stack adjustment and filled at their
/// declared widths (target slot unused, instance, depth-1, parameter i at
/// call word 3+i, so the callee reads parameter 0 at [FP+40]). Arguments come
/// straight from this frame's virtual operand slots; there is no scratch area,
/// so a recursive caller's operands stay in its own frame. Uses `scratch3`.
let private emitCallArguments (state: EmitState) (baseDepth: int) (parameters: ValType[]) =
    let chunk = state.Ctx.Chunk
    chunk.Emit(Masm.adjustSp -(outgoingBytes (headerWords + parameters.Length)))
    for index in 0 .. parameters.Length - 1 do
        let slot = baseDepth + index
        let w = if widthOf parameters.[index] = 4 then W32 else W64
        match state.Ctx.Locs.[slot] with
        | InGp r -> chunk.Emit(Masm.store w (Mem.at Reg.SP (8 * (headerWords + index))) r)
        | _ ->
            if w = W32 then loadRaw32 state.Ctx scratch3 slot else loadRaw state.Ctx scratch3 slot
            chunk.Emit(Masm.store w (Mem.at Reg.SP (8 * (headerWords + index))) scratch3)
    // Depth belongs to the call chain: the callee receives depth-1 and its
    // own entry guard traps CallDepth when that reaches zero.
    chunk.Emit(loadFp W64 scratch3 depthSlot)
    chunk.Emit(Masm.alu Sub W64 scratch3 scratch3 (Imm 1L))
    chunk.Emit(Masm.store W64 (Mem.at Reg.SP 16) scratch3)
    chunk.Emit(Masm.store W64 (Mem.at Reg.SP 8) instance)
    // The callee never reads its target slot.
    chunk.Emit(Masm.storeImm W64 (Mem.at Reg.SP 0) 0L)

/// Complete a call after the call instruction: check the invocation's trap
/// cell before any following instruction, propagate a callee trap, otherwise
/// release the argument area, reload cached memory pointers if used, and leave
/// the result (if any) on the virtual stack.
let private emitCallResult (state: EmitState) (baseDepth: int) (arity: int) (resultType: ValType voption) =
    emitTrapCellCheck state.Ctx.Chunk
    state.Ctx.Chunk.Emit(Masm.adjustSp (outgoingBytes (headerWords + arity)))
    emitReloadMemCache state.Ctx.Chunk state.CacheMem
    state.Ctx.Depth <- baseDepth
    match resultType with
    | ValueSome t -> pushResult state.Ctx t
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
    let chunk = state.Ctx.Chunk
    chunk.Emit(Masm.load W64 false result (inst WasmEngine.ToIR.InstanceLayout.LinkTableOffset))
    chunk.Emit(Masm.load W64 false result (Mem.at result (target * 16)))
    chunk.Emit(Masm.callReg result)
    emitCallResult state baseDepth info.Params.Length info.Result

/// Checked indirect call through the fixed instance table.
let private emitCallIndirect (state: EmitState) (typeIdx: int) (tableIdx: int) =
    let target = indirectSignature state.Shape typeIdx tableIdx
    let arity = target.Params.Length
    let baseDepth = state.Ctx.Depth - arity - 1
    let chunk = state.Ctx.Chunk
    state.IndirectUsed <- true
    flushBelow state.Ctx baseDepth
    // The table index is the top operand and its bit pattern is a u32: one
    // unsigned compare rejects 0xFFFFFFFF and every index at or past the end
    // of a zero-length table.
    loadRaw32 state.Ctx result (state.Ctx.Depth - 1)
    chunk.Branch(CCmpMem(GeU, W32, result, inst WasmEngine.ToIR.InstanceLayout.TableLengthOffset), "trapTableBounds")
    chunk.Emit(Masm.load W64 false scratch1 (inst WasmEngine.ToIR.InstanceLayout.TableOffset))
    chunk.Emit(Masm.load W32 true scratch4 (Mem.idx scratch1 result 4 0))
    // -1 is the null element; any real entry is a small non-negative index.
    chunk.Branch(CCmp(Eq, W64, scratch4, Imm -1L), "trapNullElement")
    // descriptor = link table base + target*16
    chunk.Emit(Masm.alu Shl W64 scratch4 scratch4 (Imm 4L))
    chunk.Emit(Masm.load W64 false scratch2 (inst WasmEngine.ToIR.InstanceLayout.LinkTableOffset))
    chunk.Emit(Masm.alu Add W64 scratch2 scratch2 (Rg scratch4))
    // The stored id is the callee's canonical structural type, so duplicate
    // equal type entries match; the static id is this site's canonical index.
    chunk.Emit(Masm.load W32 false scratch4 (Mem.at scratch2 8))
    chunk.Branch(CCmp(Ne, W32, scratch4, Imm(int64 state.Shape.Canonical.[typeIdx])), "trapSignatureMismatch")
    emitCallArguments state baseDepth target.Params
    popN state.Ctx (arity + 1)
    chunk.Emit(Masm.load W64 false result (Mem.at scratch2 0))
    chunk.Emit(Masm.callReg result)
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
    let cond = BaselineInteger.zeroCond state.Ctx 4 true
    popN state.Ctx 1
    enterIfWithJump state top bt (fun elseLabel -> state.Ctx.Chunk.Branch(cond, elseLabel))

let private emitBrTable (state: EmitState) (top: int) (targets: int list) (fallback: int) =
    let valueSlot = state.Ctx.Depth - 2
    let idxSlot = state.Ctx.Depth - 1
    flushBelow state.Ctx idxSlot
    loadRaw32 state.Ctx result idxSlot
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
        chunk.Branch(CCmp(GeU, W32, result, Imm(int64 targets.Length)), fallbackLabel)
        // Table of int32 offsets from the table start; `result` is a u32 index.
        chunk.LeaLabel(scratch4, tableLabel)
        chunk.Emit(Masm.load W32 true scratch3 (Mem.idx scratch4 result 4 0))
        chunk.Emit(Masm.alu Add W64 scratch4 scratch4 (Rg scratch3))
        chunk.Emit(Masm.jumpReg scratch4)
        chunk.Label tableLabel
        for depth in targets do
            chunk.TableEntry(tableLabel, handlerFor depth)
    else
        for index, depth in List.indexed targets do
            chunk.Branch(CCmp(Eq, W32, result, Imm(int64 index)), handlerFor depth)
        chunk.Jump(handlerFor fallback)
    // One transfer per distinct target, reached only through the dispatch above.
    for KeyValue(depth, label) in handlers do
        chunk.Label label
        emitBranchAction state top depth valueSlot

/// An integer comparison that can fuse with a following br_if / if:
/// (is64, isEqz, comparison).
let private parseIntCmp = function
    | I32Eqz -> ValueSome struct (false, true, Eq)
    | I64Eqz -> ValueSome struct (true, true, Eq)
    | I32Eq -> ValueSome struct (false, false, Eq)
    | I64Eq -> ValueSome struct (true, false, Eq)
    | I32Ne -> ValueSome struct (false, false, Ne)
    | I64Ne -> ValueSome struct (true, false, Ne)
    | I32LtS -> ValueSome struct (false, false, Lt)
    | I64LtS -> ValueSome struct (true, false, Lt)
    | I32LtU -> ValueSome struct (false, false, LtU)
    | I64LtU -> ValueSome struct (true, false, LtU)
    | I32GtS -> ValueSome struct (false, false, Gt)
    | I64GtS -> ValueSome struct (true, false, Gt)
    | I32GtU -> ValueSome struct (false, false, GtU)
    | I64GtU -> ValueSome struct (true, false, GtU)
    | I32LeS -> ValueSome struct (false, false, Le)
    | I64LeS -> ValueSome struct (true, false, Le)
    | I32LeU -> ValueSome struct (false, false, LeU)
    | I64LeU -> ValueSome struct (true, false, LeU)
    | I32GeS -> ValueSome struct (false, false, Ge)
    | I64GeS -> ValueSome struct (true, false, Ge)
    | I32GeU -> ValueSome struct (false, false, GeU)
    | I64GeU -> ValueSome struct (true, false, GeU)
    | _ -> ValueNone

/// The fused condition of a parsed comparison over the top operand(s).
let private cmpCond (ctx: EmitContext) (is64: bool) (isEqz: bool) (cmp: Cmp) : Cond =
    let width = if is64 then 8 else 4
    if isEqz then BaselineInteger.zeroCond ctx width true
    else BaselineInteger.compareCond ctx width cmp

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
                    state.Ctx.Chunk.Jump frame.EndLabel
                state.Ctx.Chunk.Label elseLabel
                state.Ctx.Depth <- frame.Floor
                resetVirtualState state.Ctx
                live <- true
                code <- no
            | EmitBackedge(hot, ordinal, bodyLabel, floorTypes) ->
                if live then
                    flushAll state.Ctx
                    state.Ctx.Chunk.Jump frame.EndLabel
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
            | ValueSome struct (is64, isEqz, cmp), (BrIf depth) :: tail
                when depth >= 0 && depth < top &&
                     (let f = state.Frames.[top - 1 - depth] in f.Kind = FLoop || f.Result.IsNone) ->
                let pops = if isEqz then 1 else 2
                flushBelow state.Ctx (state.Ctx.Depth - pops)
                let cond = cmpCond state.Ctx is64 isEqz cmp
                popN state.Ctx pops
                let frame = state.Frames.[top - 1 - depth]
                let targetLabel = match frame.Kind with FLoop -> frame.StartLabel | _ -> frame.EndLabel
                state.Ctx.Chunk.Branch(cond, targetLabel)
                code <- tail
                fused <- true
            | ValueSome struct (is64, isEqz, cmp), (If(bt, yes, no) as ifInstr) :: tail ->
                let pops = if isEqz then 1 else 2
                flushBelow state.Ctx (state.Ctx.Depth - pops)
                let cond = Cond.negate (cmpCond state.Ctx is64 isEqz cmp)
                popN state.Ctx pops
                let elseLabel = enterIfWithJump state top bt (fun target -> state.Ctx.Chunk.Branch(cond, target))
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
                    loadRaw32 state.Ctx scratch2 (state.Ctx.Depth - 1)
                    loadSlot state scratch1 (state.Ctx.Depth - 2)
                    loadSlot state result (state.Ctx.Depth - 3)
                    state.Ctx.Chunk.Emit(
                        Masm.select (CTest(false, W32, scratch2, Rg scratch2)) W64 result result scratch1)
                    popN state.Ctx 3
                    pushResult state.Ctx t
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
                    let notZero = Cond.negate (BaselineInteger.zeroCond state.Ctx 4 true)
                    popN state.Ctx 1
                    if depth >= 0 && depth < top &&
                       (let f = state.Frames.[top - 1 - depth] in f.Kind = FLoop || f.Result.IsNone) then
                        let frame = state.Frames.[top - 1 - depth]
                        let targetLabel = match frame.Kind with FLoop -> frame.StartLabel | _ -> frame.EndLabel
                        state.Ctx.Chunk.Branch(notZero, targetLabel)
                    else
                        let skip = newLabel state "br_if_skip"
                        state.Ctx.Chunk.Branch(Cond.negate notZero, skip)
                        emitBranchAction state top depth (state.Ctx.Depth - 1)
                        state.Ctx.Chunk.Label skip
                | BrTable(targets, fallback) ->
                    emitBrTable state top targets fallback
                    resetVirtualState state.Ctx
                    live <- false
                | Call target -> emitCall state target
                | CallIndirect(typeIdx, tableIdx) -> emitCallIndirect state typeIdx tableIdx
                | Return ->
                    if state.ResultType.IsSome then loadSlot state result (state.Ctx.Depth - 1)
                    emitEpilogue state.Ctx.Chunk state.CacheMem state.FrameBytes
                    resetVirtualState state.Ctx
                    live <- false
                | Unreachable ->
                    state.Ctx.Chunk.Jump "trapUnreachable"
                    resetVirtualState state.Ctx
                    live <- false
                | other ->
                    if BaselineMemory.emit state.Ctx other then ()
                    elif BaselineAtomic.emit state.Ctx other then ()
                    elif BaselineInteger.emit state.Ctx other then ()
                    elif BaselineFloat.emit state.Ctx other then ()
                    else reject (sprintf "instruction %A is not admitted by the baseline emitter" other)
    live

/// The body of an import unit / external table stub: write `packetIndex` to
/// args[0] and each parameter (one raw word) to args[1..], publish depth-1,
/// call the native bridge stored at [instance + bridgeOffset] with the
/// instance as its argument, propagate a trap, and return the bridge's result
/// (0 for void). A call passes depth-1 and an import publishes depth-1 again,
/// so an import hop costs two levels of the shared depth allowance just as it
/// does on the checked tier.
let private emitPacketCall (chunk: Chunk) (packetIndex: int) (parameters: ValType[]) (bridgeOffset: int)
                           (reserve: int) (resultType: ValType voption) =
    chunk.Emit(Masm.load W64 false scratch4 (inst WasmEngine.ToIR.InstanceLayout.ArgsOffset))
    chunk.Emit(Masm.storeImm W64 (Mem.at scratch4 0) (int64 (uint32 packetIndex)))
    for argument in 0 .. parameters.Length - 1 do
        chunk.Emit(loadFp (if widthOf parameters.[argument] = 4 then W32 else W64) scratch3 (paramOffset argument))
        chunk.Emit(Masm.store W64 (Mem.at scratch4 (8 * (argument + 1))) scratch3)
    chunk.Emit(loadFp W64 scratch3 depthSlot)
    chunk.Emit(Masm.alu Sub W64 scratch3 scratch3 (Imm 1L))
    chunk.Emit(Masm.store W64 (inst WasmEngine.ToIR.InstanceLayout.DepthOffset) scratch3)
    chunk.Emit(moveToArg 0 instance)
    chunk.Emit(Masm.load W64 false result (inst bridgeOffset))
    chunk.Emit(nativeCallInFrame result reserve)
    chunk.Emit(nativeResultToResult ())
    emitTrapCellCheck chunk
    if resultType.IsNone then chunk.Emit(Masm.movImm W32 result 0L)
    emitEpilogue chunk false 0

/// An imported function is one unit in the same module index space and
/// descriptor table as a defined body, so a direct call, a fixed-table slot or
/// a re-export reaches it through the same descriptor.
let private emitImportUnit (charge: int) (index: int) (parameters: ValType[]) (resultType: ValType voption)
                           (hostArity: int voption) : BaselineUnit =
    let chunk = Chunk()
    chunk.Label "body"
    emitBodyPrologue chunk false 0
    emitEntryGuard chunk charge
    emitPacketCall chunk index parameters
        WasmEngine.ToIR.InstanceLayout.ImportBridgeOffset (reserveOf 0) resultType
    match hostArity with
    | ValueSome arity ->
        chunk.Label "main"
        emitHostEntry chunk arity
    | ValueNone -> ()
    emitTrap chunk false 0 "trapDepth" WasmEngine.ToIR.TrapReason.CallDepth
    emitTrap chunk false 0 "trapFuel" WasmEngine.ToIR.TrapReason.FuelExhausted
    chunk.Label "trapPropagate"
    chunk.Emit(Masm.movImm W32 result 0L)
    emitEpilogue chunk false 0
    let labels, bytes = chunk.Finish()
    if not (labels.ContainsKey "body") then reject "baseline import body label was not emitted"
    let main =
        match hostArity with
        | ValueSome _ ->
            if not (labels.ContainsKey "main") then reject "baseline import entry labels were not emitted"
            labels.["main"]
        | ValueNone -> labels.["body"]
    struct (bytes, labels.["body"], main, Array.empty<BaselinePatch>)

/// Emit a native stub for an external table callback under the checked internal
/// call convention. Writes callbackIndex to args[0], arguments to args[1..arity],
/// publishes depth-1, calls the native bridge at [instance + ExternalTableBridgeOffset],
/// checks trap, and returns the result (or 0 for void).
let internal emitExternalTableStub (charge: int) (callbackIndex: int) (parameters: ValType[]) (resultType: ValType voption) : byte[] =
    let chunk = Chunk()
    emitBodyPrologue chunk false 0
    emitEntryGuard chunk charge
    emitPacketCall chunk callbackIndex parameters
        WasmEngine.ToIR.InstanceLayout.ExternalTableBridgeOffset (reserveOf 0) resultType
    emitTrap chunk false 0 "trapDepth" WasmEngine.ToIR.TrapReason.CallDepth
    emitTrap chunk false 0 "trapFuel" WasmEngine.ToIR.TrapReason.FuelExhausted
    chunk.Label "trapPropagate"
    chunk.Emit(Masm.movImm W32 result 0L)
    emitEpilogue chunk false 0
    let _, bytes = chunk.Finish()
    bytes

/// The operand, local, and optional memBase/memLen save slots below the saved instance, 16-byte aligned.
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
          SpBelowFp = reserveOf frameBytes
          Depth = 0
          Types = Array.zeroCreate<ValType> (analysis.MaxDepth + 2)
          Locs = Array.create (analysis.MaxDepth + 2) OnSlot
          GpInUse = 0
          FpInUse = 0
          LocalOffset = (fun idx -> localOffsetOf paramCount analysis.MaxDepth idx)
          Instance = instance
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
          Reserve = reserveOf frameBytes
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
    if localTypes.Length > paramCount then
        chunk.Emit(Masm.movImm W64 result 0L)
        for index in paramCount .. localTypes.Length - 1 do
            chunk.Emit(storeFp W64 (localOffset analysis.MaxDepth (index - paramCount)) result)
    emitSeq state 0 body |> ignore
    // A reachable fallthrough has exactly the declared result in slot 0. The
    // value's type is the declared function result even when the emitter took
    // an unreachable tail; record it so the typed load never reads an unset
    // slot type.
    match resultType with
    | ValueSome t ->
        state.Ctx.Types.[0] <- t
        loadSlot state result 0
    | ValueNone -> chunk.Emit(Masm.movImm W32 result 0L)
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
    chunk.Emit(Masm.movImm W32 result 0L)
    emitEpilogue chunk cacheMem frameBytes
    let labels, bytes = chunk.Finish()
    if not (labels.ContainsKey "body") then reject "baseline body label was not emitted"
    let main =
        match hostArity with
        | ValueSome _ ->
            if not (labels.ContainsKey "main") then reject "baseline entry labels were not emitted"
            labels.["main"]
        | ValueNone -> labels.["body"]
    struct (bytes, labels.["body"], main, Array.empty<BaselinePatch>)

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
            // Omit unusable probes without renumbering later tier records.
            WasmEngine.Validation.loopSites validated
            |> Array.iteri (fun ordinal site ->
                if WasmEngine.TierUp.canPromote validated.CompilationWork.[site.FunctionIndex] then
                    ordinals.[struct (site.FunctionIndex, site.SiteId)] <- ordinal)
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
            | ValueSome options when hotEnabled && WasmEngine.TierUp.canPromote validated.CompilationWork.[moduleIndex] ->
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
/// unit with symbolic external call sites. `hot` selects the tiering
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

/// The concrete chunk shape the loader expects. Baseline units carry no
/// external sites (native targets are read from the instance at run time), so
/// any relocation record is a malformed unit.
let relocateUnit (_importAddr: int64) (unit: BaselineUnit) : struct (byte[] * int * int) =
    let struct (bytes, body, main, patches) = unit
    if patches.Length <> 0 then reject "baseline units carry no external relocations"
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
