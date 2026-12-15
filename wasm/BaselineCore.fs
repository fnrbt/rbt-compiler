/// Shared primitives for the direct Wasm baseline emitter and its
/// opcode-family helpers.
///
/// This module owns exactly two things: the label-based emitter every unit
/// uses (`Chunk`, over `Masm.Asm`), and the raw 64-bit operand-slot view
/// (`EmitContext`) helpers emit against. It knows nothing about any
/// instruction family, any Wasm opcode name, or the module it is compiling: a
/// helper receives a context, reads and writes raw slot words at explicit
/// widths, and records the stack effect it applied.
///
/// Slot convention (identical to the checked tier's frame), FP-relative after
/// `enterFrame`:
///   operand slot i   = [FP - 16 - 8*i]      (8 bytes, low slot is the stack top)
///   parameter i      = [FP + 40 + 8*i]      (`WasmConvention.argSlot i`)
///   declared local j = [FP - (16 + 8*maxDepth) - 8*j]
/// A value is raw bits. A 32-bit value occupies the low 32 bits; its upper
/// half is not part of the value, so every 32-bit operation uses W32 moves
/// (which zero-extend) and never interprets the upper half. A 64-bit value
/// uses all 64 bits. Register roles come from `WasmConvention`.
module WasmEngine.BaselineCore

open System
open System.Collections.Generic
open Js.Asm
open Js.Asm.Machine
open Js.Asm.BackendInterface
open WasmEngine.Ast
open WasmEngine.WasmConvention

// ============================================================================
// Assembler
// ============================================================================

/// A label-based emitter with string label names. All branches are
/// intra-chunk and are resolved by the backend through `Masm.Asm`; the only
/// data this wrapper writes itself are br_table offset words (label
/// differences, not instruction displacements).
type Chunk() =
    let asm = Masm.Asm()
    let labels = Dictionary<string, Masm.Label>(StringComparer.Ordinal)
    let mutable tableFixups: (int * string * string) list = []

    let label (name: string) =
        match labels.TryGetValue name with
        | true, l -> l
        | _ ->
            let l = asm.NewLabel()
            labels.[name] <- l
            l

    member _.Asm = asm
    member _.Position = asm.Position
    member _.Emit(bytes: byte[]) = if bytes.Length > 0 then asm.Emit bytes

    member _.Label(name: string) =
        let l = label name
        if l.IsBound then failwithf "Duplicate baseline label %s" name
        asm.Bind l

    /// Conditional branch to a named label (long reach).
    member _.Branch(cond: Cond, target: string) = asm.Branch(cond, label target)
    /// Unconditional jump to a named label (long reach).
    member _.Jump(target: string) = asm.Jump(label target)
    /// Direct call to a named label.
    member _.Call(target: string) = asm.Call(label target)
    /// dst := address of a named label.
    member _.LeaLabel(dst: Reg, target: string) = asm.LeaLabel(dst, label target)

    /// Emit a 4-byte jump-table entry (labels.[target] - labels.[tableBase]).
    member _.TableEntry(tableBase: string, target: string) =
        label tableBase |> ignore
        label target |> ignore
        tableFixups <- (asm.Position, tableBase, target) :: tableFixups
        asm.Emit [| 0uy; 0uy; 0uy; 0uy |]

    /// Resolve and return (label name -> offset, bytes).
    member _.Finish() =
        asm.CheckResolved()
        let bytes = asm.Buffer.ToArray()
        let positions = Dictionary<string, int>(StringComparer.Ordinal)
        for KeyValue(name, l) in labels do
            if l.IsBound then positions.[name] <- l.Pos
        for position, tableBase, target in tableFixups do
            match positions.TryGetValue tableBase, positions.TryGetValue target with
            | (true, basePos), (true, targetPos) ->
                Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(bytes.AsSpan(position, 4), int32 (targetPos - basePos))
            | _ -> failwithf "Unresolved baseline table entry %s -> %s" tableBase target
        positions, bytes

// ============================================================================
// Frame access
// ============================================================================

let inline private fp (disp: int) = Mem.at Reg.FP disp

/// Load / store `reg` at [FP + disp] (W32 zero-extends).
let loadFp (w: Width) (reg: Reg) (disp: int) = Masm.load w false reg (fp disp)
let storeFp (w: Width) (disp: int) (reg: Reg) = Masm.store w (fp disp) reg

let widthBits (is64: bool) = if is64 then W64 else W32
let precOf (is64: bool) = if is64 then Double else Single

// ============================================================================
// Value transport & virtual operand stack
// ============================================================================

/// Raw width in bytes of one stack word of a Wasm type. A float32 and an
/// i32 both occupy four bytes; a float64 and an i64 eight.
let widthOf (t: ValType) =
    match t with
    | I32 | F32 -> 4
    | I64 | F64 -> 8

let isFloat = function
    | F32 | F64 -> true
    | I32 | I64 -> false

/// Static operand-stack effect of one instruction. This is all the dead-code
/// scan needs; the emitter tracks concrete slot types separately.
[<Struct>]
type OpInfo =
    { Pops: int
      Pushes: int
      Result: ValType voption }

/// Where an active operand-stack slot currently lives.
[<Struct>]
type ValLoc =
    | OnSlot
    | InGp of gp: Reg
    | InFp of fpr: FReg
    | Const32 of u32: uint32
    | Const64 of u64: uint64
    | LocalRef of localIdx: int

let private gpPoolBit (reg: Reg) =
    let i = Array.IndexOf(gpPool, reg)
    if i >= 0 then 1 <<< i else 0

let private fpPoolBit (f: FReg) =
    let i = Array.IndexOf(fpPool, f)
    if i >= 0 then 1 <<< i else 0

/// Fixed trap-stub labels. Baseline emits a stub for each name a body can
/// reach; helpers only ever jump to one of these names.
module Traps =
    [<Literal>]
    let OutOfBounds = "trapOutOfBounds"
    [<Literal>]
    let DivideByZero = "trapDivideByZero"
    [<Literal>]
    let IntegerOverflow = "trapOverflow"
    [<Literal>]
    let InvalidConversion = "trapInvalidConversion"
    [<Literal>]
    let UnalignedAtomic = "trapUnalignedAtomic"
    [<Literal>]
    let ExpectedSharedMemory = "trapExpectedSharedMemory"

/// The register the checked base leaves the physical address of an access in.
let addressReg = scratch4

/// Linear-memory services supplied by the baseline emitter. `CheckedBase`
/// proves `u32 address + u32 static offset + width <= current length` in
/// 64-bit arithmetic, jumps to `Traps.OutOfBounds` when it does not, and on
/// success leaves the first physical byte in `addressReg`, preserving
/// `scratch2` (store value). It clobbers `result` and `scratch1`.
/// `addressSlot` is absolute.
type MemoryContext =
    { Tagged: bool
      HostMemory: bool
      IsShared: bool
      /// This module's checked page maximum (Validation.memoryMaxPages).
      MaxPages: int
      CheckedBase: MemArg -> int -> int -> unit
      CheckedAtomicBase: MemArg -> int -> int -> unit }

/// Mutable per-body emission context. Operand slot types and virtual locations
/// live here so helpers read operands without spilling to stack frames.
type EmitContext =
    { Chunk: Chunk
      /// Current operand-stack height.
      mutable Depth: int
      Types: ValType[]
      Locs: ValLoc[]
      mutable GpInUse: int
      mutable FpInUse: int
      LocalOffset: int -> int
      /// The instance pointer register (`WasmConvention.instance`).
      Instance: Reg
      /// SP = FP - SpBelowFp inside the body (after the prologue); native
      /// calls restore SP from FP with it.
      SpBelowFp: int
      Memory: MemoryContext }

/// Operand slot `index` relative to FP (8 bytes).
let slotOffset (index: int) = -16 - 8 * index

let releaseSlot (ctx: EmitContext) (index: int) =
    match ctx.Locs.[index] with
    | InGp r -> ctx.GpInUse <- ctx.GpInUse &&& ~~~(gpPoolBit r)
    | InFp x -> ctx.FpInUse <- ctx.FpInUse &&& ~~~(fpPoolBit x)
    | _ -> ()
    ctx.Locs.[index] <- OnSlot

let resetVirtualState (ctx: EmitContext) =
    ctx.GpInUse <- 0
    ctx.FpInUse <- 0
    for i in 0 .. ctx.Depth - 1 do
        ctx.Locs.[i] <- OnSlot

let private loadRawWithWidth (ctx: EmitContext) (reg: Reg) (index: int) (is64: bool) =
    let w = widthBits is64
    match ctx.Locs.[index] with
    | OnSlot -> ctx.Chunk.Emit(loadFp w reg (slotOffset index))
    | InGp r -> if r <> reg then ctx.Chunk.Emit(Masm.mov w reg r)
    | InFp x -> ctx.Chunk.Emit(Masm.fBitsToReg (precOf is64) reg x)
    | Const32 u -> ctx.Chunk.Emit(Masm.movImm W32 reg (int64 u))
    | Const64 u ->
        if is64 then ctx.Chunk.Emit(Masm.movImm W64 reg (int64 u))
        else ctx.Chunk.Emit(Masm.movImm W32 reg (int64 (uint32 u)))
    | LocalRef idx -> ctx.Chunk.Emit(loadFp w reg (ctx.LocalOffset idx))

let loadRaw (ctx: EmitContext) (reg: Reg) (index: int) =
    loadRawWithWidth ctx reg index true

let loadRaw32 (ctx: EmitContext) (reg: Reg) (index: int) =
    loadRawWithWidth ctx reg index false

/// Load slot `index` into float register `dst` (Single: low 32 bits). Uses
/// `scratch4` for constants.
let loadToFp (ctx: EmitContext) (dst: FReg) (index: int) (is64: bool) =
    let p = precOf is64
    match ctx.Locs.[index] with
    | InFp x -> if x <> dst then ctx.Chunk.Emit(Masm.fMov p dst x)
    | OnSlot -> ctx.Chunk.Emit(Masm.fLoad p dst (fp (slotOffset index)))
    | LocalRef idx -> ctx.Chunk.Emit(Masm.fLoad p dst (fp (ctx.LocalOffset idx)))
    | InGp r -> ctx.Chunk.Emit(Masm.regToFBits p dst r)
    | Const32 u ->
        ctx.Chunk.Emit(Masm.movImm W32 scratch4 (int64 u))
        ctx.Chunk.Emit(Masm.regToFBits p dst scratch4)
    | Const64 u ->
        ctx.Chunk.Emit(Masm.movImm (widthBits is64) scratch4 (if is64 then int64 u else int64 (uint32 u)))
        ctx.Chunk.Emit(Masm.regToFBits p dst scratch4)

/// Spill slot `index` to its architectural FP stack slot `[FP - 16 - 8*index]`
/// and mark `Locs.[index] <- OnSlot`. Uses `result` as scratch.
let materializeSlot (ctx: EmitContext) (index: int) =
    let is64 = widthOf ctx.Types.[index] = 8
    let w = widthBits is64
    let disp = slotOffset index
    match ctx.Locs.[index] with
    | OnSlot -> ()
    | InGp r ->
        ctx.Chunk.Emit(storeFp w disp r)
        ctx.GpInUse <- ctx.GpInUse &&& ~~~(gpPoolBit r)
        ctx.Locs.[index] <- OnSlot
    | InFp x ->
        ctx.Chunk.Emit(Masm.fStore (precOf is64) (fp disp) x)
        ctx.FpInUse <- ctx.FpInUse &&& ~~~(fpPoolBit x)
        ctx.Locs.[index] <- OnSlot
    | Const32 u ->
        ctx.Chunk.Emit(Masm.storeImm W32 (fp disp) (int64 u))
        ctx.Locs.[index] <- OnSlot
    | Const64 u ->
        if is64 then ctx.Chunk.Emit(Masm.storeImm W64 (fp disp) (int64 u))
        else ctx.Chunk.Emit(Masm.storeImm W32 (fp disp) (int64 (uint32 u)))
        ctx.Locs.[index] <- OnSlot
    | LocalRef idx ->
        ctx.Chunk.Emit(loadFp w result (ctx.LocalOffset idx))
        ctx.Chunk.Emit(storeFp w disp result)
        ctx.Locs.[index] <- OnSlot

let flushBelow (ctx: EmitContext) (limit: int) =
    for i in 0 .. limit - 1 do
        if ctx.Locs.[i] <> OnSlot then materializeSlot ctx i

let flushAll (ctx: EmitContext) =
    flushBelow ctx ctx.Depth

let private tryAllocFreeGp (ctx: EmitContext) : Reg voption =
    let used = ctx.GpInUse
    let mutable found = ValueNone
    let mutable i = 0
    while found.IsNone && i < gpPool.Length do
        let bit = 1 <<< i
        if (used &&& bit) = 0 then
            ctx.GpInUse <- used ||| bit
            found <- ValueSome gpPool.[i]
        i <- i + 1
    found

let private tryAllocFreeFp (ctx: EmitContext) : FReg voption =
    let used = ctx.FpInUse
    let mutable found = ValueNone
    let mutable i = 0
    while found.IsNone && i < fpPool.Length do
        let bit = 1 <<< i
        if (used &&& bit) = 0 then
            ctx.FpInUse <- used ||| bit
            found <- ValueSome fpPool.[i]
        i <- i + 1
    found

/// Ensure no active slot in `0 .. limit - 1` holds `LocalRef localIdx` before
/// overwriting `localIdx`. Prefers moving to a free pool register, falling back
/// to spilling to its FP slot when the pool is full.
let flushLocalRefs (ctx: EmitContext) (localIdx: int) (limit: int) =
    for i in 0 .. limit - 1 do
        if ctx.Locs.[i] = LocalRef localIdx then
            let t = ctx.Types.[i]
            let is64 = widthOf t = 8
            let disp = ctx.LocalOffset localIdx
            if isFloat t then
                match tryAllocFreeFp ctx with
                | ValueSome x ->
                    ctx.Chunk.Emit(Masm.fLoad (precOf is64) x (fp disp))
                    ctx.Locs.[i] <- InFp x
                | ValueNone -> materializeSlot ctx i
            else
                match tryAllocFreeGp ctx with
                | ValueSome r ->
                    ctx.Chunk.Emit(loadFp (widthBits is64) r disp)
                    ctx.Locs.[i] <- InGp r
                | ValueNone -> materializeSlot ctx i

let allocGp (ctx: EmitContext) : Reg =
    match tryAllocFreeGp ctx with
    | ValueSome r -> r
    | ValueNone ->
        let mutable victim = -1
        let mutable i = 0
        while victim < 0 && i < ctx.Depth do
            match ctx.Locs.[i] with
            | InGp _ -> victim <- i
            | _ -> i <- i + 1
        let spillIdx = if victim >= 0 then victim else 0
        materializeSlot ctx spillIdx
        match tryAllocFreeGp ctx with
        | ValueSome r -> r
        | ValueNone -> gpPool.[0]

let allocFp (ctx: EmitContext) : FReg =
    match tryAllocFreeFp ctx with
    | ValueSome x -> x
    | ValueNone ->
        let mutable victim = -1
        let mutable i = 0
        while victim < 0 && i < ctx.Depth do
            match ctx.Locs.[i] with
            | InFp _ -> victim <- i
            | _ -> i <- i + 1
        let spillIdx = if victim >= 0 then victim else 0
        materializeSlot ctx spillIdx
        match tryAllocFreeFp ctx with
        | ValueSome x -> x
        | ValueNone -> fpPool.[0]

let storeRaw (ctx: EmitContext) (reg: Reg) (index: int) =
    releaseSlot ctx index
    ctx.Chunk.Emit(storeFp W64 (slotOffset index) reg)

let storeRaw32 (ctx: EmitContext) (reg: Reg) (index: int) =
    releaseSlot ctx index
    ctx.Chunk.Emit(storeFp W32 (slotOffset index) reg)

/// Width-aware slot load/store driven by the recorded slot type.
let loadValue (ctx: EmitContext) (reg: Reg) (index: int) =
    if widthOf ctx.Types.[index] = 4 then loadRaw32 ctx reg index
    else loadRaw ctx reg index

let storeValue (ctx: EmitContext) (reg: Reg) (index: int) =
    if widthOf ctx.Types.[index] = 4 then storeRaw32 ctx reg index
    else storeRaw ctx reg index

/// Push the value in `result` onto the virtual operand stack as type `t`.
let pushResult (ctx: EmitContext) (t: ValType) =
    let r = allocGp ctx
    ctx.Chunk.Emit(Masm.mov (widthBits (widthOf t = 8)) r result)
    ctx.Types.[ctx.Depth] <- t
    ctx.Locs.[ctx.Depth] <- InGp r
    ctx.Depth <- ctx.Depth + 1

/// Push the float value in `fscratch0` onto the virtual operand stack as type `t`.
let pushFResult (ctx: EmitContext) (t: ValType) =
    let x = allocFp ctx
    ctx.Chunk.Emit(Masm.fMov (precOf (widthOf t = 8)) x fscratch0)
    ctx.Types.[ctx.Depth] <- t
    ctx.Locs.[ctx.Depth] <- InFp x
    ctx.Depth <- ctx.Depth + 1

let pushConst32 (ctx: EmitContext) (t: ValType) (u: uint32) =
    ctx.Types.[ctx.Depth] <- t
    ctx.Locs.[ctx.Depth] <- Const32 u
    ctx.Depth <- ctx.Depth + 1

let pushConst64 (ctx: EmitContext) (t: ValType) (u: uint64) =
    ctx.Types.[ctx.Depth] <- t
    ctx.Locs.[ctx.Depth] <- Const64 u
    ctx.Depth <- ctx.Depth + 1

let pushLocalRef (ctx: EmitContext) (t: ValType) (localIdx: int) =
    ctx.Types.[ctx.Depth] <- t
    ctx.Locs.[ctx.Depth] <- LocalRef localIdx
    ctx.Depth <- ctx.Depth + 1

/// Push a type assuming the caller already wrote `OnSlot` at `Depth`.
let pushType (ctx: EmitContext) (t: ValType) =
    ctx.Types.[ctx.Depth] <- t
    ctx.Locs.[ctx.Depth] <- OnSlot
    ctx.Depth <- ctx.Depth + 1

let reinterpretTop (ctx: EmitContext) (target: ValType) =
    ctx.Types.[ctx.Depth - 1] <- target

let popN (ctx: EmitContext) (count: int) =
    for k in 1 .. count do
        releaseSlot ctx (ctx.Depth - k)
    ctx.Depth <- ctx.Depth - count

/// Emit an unconditional jump to a fixed trap stub.
let trap (ctx: EmitContext) (label: string) =
    ctx.Chunk.Jump label

/// Branch to a fixed trap stub when `cond` holds.
let trapIf (ctx: EmitContext) (cond: Cond) (label: string) =
    ctx.Chunk.Branch(cond, label)
