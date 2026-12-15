/// Shared primitives for the direct x64 Wasm baseline emitter and its
/// opcode-family helpers.
///
/// This module owns exactly two things: the tiny rel32 assembler every unit
/// uses, and the raw 64-bit operand-slot view (`EmitContext`) helpers emit
/// against. It knows nothing about any instruction family, any Wasm opcode
/// name, or the module it is compiling: a helper receives a context, reads
/// and writes raw slot words at explicit widths, and records the stack effect
/// it applied. Names below describe the *x64* operation, not a Wasm one.
///
/// Slot convention (identical to the checked tier's frame):
///   operand slot i   = [rbp - 16 - 8*i]      (8 bytes, low slot is the stack top)
///   parameter i      = [rbp + 40 + 8*i]
///   declared local j = [rbp - (16 + 8*maxDepth) - 8*j]
/// A value is raw bits. A 32-bit value occupies the low 32 bits; its upper
/// half is not part of the value, so every 32-bit operation uses 32-bit
/// moves (which zero-extend) and never interprets the upper half. A 64-bit
/// value uses all 64 bits.
module WasmEngine.BaselineCore

open System
open System.Collections.Generic
open System.Buffers.Binary
open Js.Asm.Encoding
open Js.Asm.X64Codec
open WasmEngine.Ast

// ============================================================================
// Assembler
// ============================================================================

/// A tiny rel32 assembler. All branches are intra-chunk; the resulting unit
/// contains no external relocation and therefore needs no adapter patches.
type Chunk() =
    let code = ResizeArray<byte>(256)
    let labels = Dictionary<string, int>(StringComparer.Ordinal)
    let mutable fixups: (int * string) list = []
    let mutable tableFixups: (int * string * string) list = []

    member _.Position = code.Count
    member _.Emit(bytes: byte[]) = code.AddRange bytes
    member _.EmitByte(b: byte) = code.Add b

    /// Fixed RBP-relative slot moves need no intermediate instruction array.
    member _.EmitSlot(reg: Reg, index: int, is64: bool, isLoad: bool) =
        let high = int reg >= 8
        if is64 then code.Add(if high then 0x4Cuy else 0x48uy)
        elif high then code.Add 0x44uy
        code.Add(if isLoad then 0x8Buy else 0x89uy)
        let disp = -16 - 8 * index
        if disp >= -128 && disp <= 127 then
            code.Add(modrm 0b01 (Reg.low3 reg) 5)
            code.Add(byte disp)
        else
            code.Add(modrm 0b10 (Reg.low3 reg) 5)
            code.Add(byte disp)
            code.Add(byte (disp >>> 8))
            code.Add(byte (disp >>> 16))
            code.Add(byte (disp >>> 24))

    member _.Label(name: string) =
        if labels.ContainsKey name then failwithf "Duplicate baseline label %s" name
        labels.[name] <- code.Count

    /// Emit a rel32 branch whose four displacement bytes are patched later.
    member _.Jump(encoding: byte[], target: string) =
        code.AddRange encoding
        fixups <- (code.Count - 4, target) :: fixups

    /// Emit a 4-byte PC-relative jump-table entry (labels.[target] - labels.[tableBase]).
    member _.TableEntry(tableBase: string, target: string) =
        code.Add 0uy; code.Add 0uy; code.Add 0uy; code.Add 0uy
        tableFixups <- (code.Count - 4, tableBase, target) :: tableFixups

    member _.Finish() =
        let bytes = code.ToArray()
        for position, target in fixups do
            match labels.TryGetValue target with
            | true, label ->
                let relative = label - (position + 4)
                BinaryPrimitives.WriteInt32LittleEndian(bytes.AsSpan(position, 4), int32 relative)
            | _ -> failwithf "Unresolved baseline label %s" target
        for position, tableBase, target in tableFixups do
            match labels.TryGetValue tableBase, labels.TryGetValue target with
            | (true, basePos), (true, targetPos) ->
                let relative = targetPos - basePos
                BinaryPrimitives.WriteInt32LittleEndian(bytes.AsSpan(position, 4), int32 relative)
            | _ -> failwithf "Unresolved baseline table entry %s -> %s" tableBase target
        labels, bytes

// ============================================================================
// Compact x64 & SSE2 encodings
// ============================================================================

/// 32-bit MOV r32, r32 (no REX.W; zeros upper 32 bits).
let movRegReg32 (dst: Reg) (src: Reg) : byte[] =
    let r = (if int src >= 8 then 0x04uy else 0uy) ||| (if int dst >= 8 then 0x01uy else 0uy)
    if r <> 0uy then [| 0x40uy ||| r; 0x89uy; modrm 0b11 (Reg.low3 src) (Reg.low3 dst) |]
    else [| 0x89uy; modrm 0b11 (Reg.low3 src) (Reg.low3 dst) |]

/// 32-bit ALU r32, imm (ADD=0, OR=1, AND=4, SUB=5, XOR=6, CMP=7).
let aluImm32 (ext: int) (dst: Reg) (imm: int32) : byte[] =
    let hasRex = int dst >= 8
    let rm = modrm 0b11 ext (Reg.low3 dst)
    if imm >= -128 && imm <= 127 then
        if hasRex then [| 0x41uy; 0x83uy; rm; byte imm |]
        else [| 0x83uy; rm; byte imm |]
    else
        let b = BitConverter.GetBytes imm
        if hasRex then [| 0x41uy; 0x81uy; rm; b.[0]; b.[1]; b.[2]; b.[3] |]
        else [| 0x81uy; rm; b.[0]; b.[1]; b.[2]; b.[3] |]

/// 64-bit ALU r64, sign-extended imm32 (ADD=0, OR=1, AND=4, SUB=5, XOR=6, CMP=7).
let aluImm64 (ext: int) (dst: Reg) (imm: int32) : byte[] =
    let rexByte = if int dst >= 8 then 0x49uy else 0x48uy
    let rm = modrm 0b11 ext (Reg.low3 dst)
    if imm >= -128 && imm <= 127 then
        [| rexByte; 0x83uy; rm; byte imm |]
    else
        let b = BitConverter.GetBytes imm
        [| rexByte; 0x81uy; rm; b.[0]; b.[1]; b.[2]; b.[3] |]

let private rbpDispModRm (regField: int) (disp: int32) : byte[] =
    if disp >= -128 && disp <= 127 then
        [| modrm 0b01 regField 5; byte disp |]
    else
        let b = BitConverter.GetBytes disp
        [| modrm 0b10 regField 5; b.[0]; b.[1]; b.[2]; b.[3] |]

let movMemRbpReg (disp: int32) (src: Reg) : byte[] =
    let rexByte = if int src >= 8 then 0x4Cuy else 0x48uy
    Array.append [| rexByte; 0x89uy |] (rbpDispModRm (Reg.low3 src) disp)

let movMemRbpReg32 (disp: int32) (src: Reg) : byte[] =
    let tail = Array.append [| 0x89uy |] (rbpDispModRm (Reg.low3 src) disp)
    if int src >= 8 then Array.append [| 0x44uy |] tail else tail

let movRegMemRbp (dst: Reg) (disp: int32) : byte[] =
    let rexByte = if int dst >= 8 then 0x4Cuy else 0x48uy
    Array.append [| rexByte; 0x8Buy |] (rbpDispModRm (Reg.low3 dst) disp)

let mov32RegMemRbp (dst: Reg) (disp: int32) : byte[] =
    let tail = Array.append [| 0x8Buy |] (rbpDispModRm (Reg.low3 dst) disp)
    if int dst >= 8 then Array.append [| 0x44uy |] tail else tail

let movsdXmmXmm (dst: Xmm) (src: Xmm) : byte[] =
    [| 0xF2uy; 0x0Fuy; 0x10uy; modrm 0b11 (int dst) (int src) |]

let movssXmmXmm (dst: Xmm) (src: Xmm) : byte[] =
    [| 0xF3uy; 0x0Fuy; 0x10uy; modrm 0b11 (int dst) (int src) |]

let movsdXmmRbp (xmm: Xmm) (disp: int32) : byte[] =
    Array.append [| 0xF2uy; 0x0Fuy; 0x10uy |] (rbpDispModRm (int xmm) disp)

let movsdRbpXmm (disp: int32) (xmm: Xmm) : byte[] =
    Array.append [| 0xF2uy; 0x0Fuy; 0x11uy |] (rbpDispModRm (int xmm) disp)

let movssXmmRbp (xmm: Xmm) (disp: int32) : byte[] =
    Array.append [| 0xF3uy; 0x0Fuy; 0x10uy |] (rbpDispModRm (int xmm) disp)

let movssRbpXmm (disp: int32) (xmm: Xmm) : byte[] =
    Array.append [| 0xF3uy; 0x0Fuy; 0x11uy |] (rbpDispModRm (int xmm) disp)

let private sseMemReg (prefix: byte) (op: byte) (xmm: Xmm) (baseReg: Reg) : byte[] =
    let rm = Reg.low3 baseReg
    let x = int xmm
    let addr =
        if rm = 4 then [| modrm 0b00 x 4; 0x24uy |]
        elif rm = 5 then [| modrm 0b01 x 5; 0uy |]
        else [| modrm 0b00 x rm |]
    if int baseReg >= 8 then Array.concat [ [| prefix; 0x41uy; 0x0Fuy; op |]; addr ]
    else Array.concat [ [| prefix; 0x0Fuy; op |]; addr ]

let movdXmmReg32R (xmm: Xmm) (src: Reg) : byte[] =
    if int src >= 8 then [| 0x66uy; 0x41uy; 0x0Fuy; 0x6Euy; modrm 0b11 (int xmm &&& 7) (Reg.low3 src) |]
    else movdXmmReg32 xmm src

let movdReg32XmmR (dst: Reg) (xmm: Xmm) : byte[] =
    if int dst >= 8 then [| 0x66uy; 0x41uy; 0x0Fuy; 0x7Euy; modrm 0b11 (int xmm &&& 7) (Reg.low3 dst) |]
    else movdReg32Xmm dst xmm

let movsdXmmMemReg (xmm: Xmm) (baseReg: Reg) : byte[] = sseMemReg 0xF2uy 0x10uy xmm baseReg
let movsdMemRegXmm (baseReg: Reg) (xmm: Xmm) : byte[] = sseMemReg 0xF2uy 0x11uy xmm baseReg
let movssXmmMemReg (xmm: Xmm) (baseReg: Reg) : byte[] = sseMemReg 0xF3uy 0x10uy xmm baseReg
let movssMemRegXmm (baseReg: Reg) (xmm: Xmm) : byte[] = sseMemReg 0xF3uy 0x11uy xmm baseReg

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
    | InXmm of xmm: Xmm
    | Const32 of u32: uint32
    | Const64 of u64: uint64
    | LocalRef of localIdx: int

/// Scratch GP registers reserved strictly for virtual operand caching
/// (completely disjoint from RAX/RCX/RDX/R10/R11/RBX/RBP/RSP/R12/R13).
let gpPool = [| Reg.R8; Reg.R9; Reg.RSI; Reg.RDI |]
/// XMM registers reserved strictly for virtual float caching (disjoint from Xmm0/Xmm1).
let xmmPool = [| for i in 2 .. 7 -> enum<Xmm> i |]

let private gpPoolBit (reg: Reg) =
    match reg with
    | Reg.R8 -> 1
    | Reg.R9 -> 2
    | Reg.RSI -> 4
    | Reg.RDI -> 8
    | _ -> 0

let private xmmPoolBit (xmm: Xmm) =
    let code = int xmm
    if code >= 2 && code <= 7 then 1 <<< (code - 2) else 0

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

/// Linear-memory services supplied by the baseline emitter. `CheckedBase`
/// proves `u32 address + u32 static offset + width <= current length` in
/// 64-bit arithmetic, jumps to `Traps.OutOfBounds` when it does not, and on
/// success returns the first physical byte in RAX for tagged backing or R11
/// for private memory, preserving RDX (store value). `addressSlot` is absolute.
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
      mutable XmmInUse: int
      LocalOffset: int -> int
      /// The instance pointer register (RBX in a baseline body).
      Instance: Reg
      Memory: MemoryContext }

/// Operand slot `index` relative to RBP (8 bytes).
let slotOffset (index: int) = -16 - 8 * index

let releaseSlot (ctx: EmitContext) (index: int) =
    match ctx.Locs.[index] with
    | InGp r -> ctx.GpInUse <- ctx.GpInUse &&& ~~~(gpPoolBit r)
    | InXmm x -> ctx.XmmInUse <- ctx.XmmInUse &&& ~~~(xmmPoolBit x)
    | _ -> ()
    ctx.Locs.[index] <- OnSlot

let resetVirtualState (ctx: EmitContext) =
    ctx.GpInUse <- 0
    ctx.XmmInUse <- 0
    for i in 0 .. ctx.Depth - 1 do
        ctx.Locs.[i] <- OnSlot

let private loadRawWithWidth (ctx: EmitContext) (reg: Reg) (index: int) (is64: bool) =
    match ctx.Locs.[index] with
    | OnSlot -> ctx.Chunk.EmitSlot(reg, index, is64, true)
    | InGp r ->
        if r <> reg then
            ctx.Chunk.Emit(if is64 then X64.movRegReg reg r else movRegReg32 reg r)
    | InXmm x ->
        ctx.Chunk.Emit(if is64 then movqRegXmm reg x else movdReg32XmmR reg x)
    | Const32 u ->
        ctx.Chunk.Emit(X64.movImm32 reg u)
    | Const64 u ->
        if is64 then ctx.Chunk.Emit(X64.movImm64 reg u)
        else ctx.Chunk.Emit(X64.movImm32 reg (uint32 u))
    | LocalRef idx ->
        let disp = ctx.LocalOffset idx
        ctx.Chunk.Emit(if is64 then movRegMemRbp reg disp else mov32RegMemRbp reg disp)

let loadRaw (ctx: EmitContext) (reg: Reg) (index: int) =
    loadRawWithWidth ctx reg index true

let loadRaw32 (ctx: EmitContext) (reg: Reg) (index: int) =
    loadRawWithWidth ctx reg index false

let loadToXmm (ctx: EmitContext) (dst: Xmm) (index: int) (is64: bool) =
    match ctx.Locs.[index] with
    | InXmm x ->
        if x <> dst then
            ctx.Chunk.Emit(if is64 then movsdXmmXmm dst x else movssXmmXmm dst x)
    | OnSlot ->
        let disp = slotOffset index
        ctx.Chunk.Emit(if is64 then movsdXmmRbp dst disp else movssXmmRbp dst disp)
    | LocalRef idx ->
        let disp = ctx.LocalOffset idx
        ctx.Chunk.Emit(if is64 then movsdXmmRbp dst disp else movssXmmRbp dst disp)
    | InGp r ->
        ctx.Chunk.Emit(if is64 then movqXmmReg dst r else movdXmmReg32R dst r)
    | Const32 u ->
        ctx.Chunk.Emit(X64.movImm32 Reg.R11 u)
        ctx.Chunk.Emit(movdXmmReg32R dst Reg.R11)
    | Const64 u ->
        if is64 then
            ctx.Chunk.Emit(X64.movImm64 Reg.R11 u)
            ctx.Chunk.Emit(movqXmmReg dst Reg.R11)
        else
            ctx.Chunk.Emit(X64.movImm32 Reg.R11 (uint32 u))
            ctx.Chunk.Emit(movdXmmReg32R dst Reg.R11)

/// Spill slot `index` to its architectural RBP stack slot `[rbp - 16 - 8*index]`
/// and mark `Locs.[index] <- OnSlot`. Uses RAX as scratch for Const64/LocalRef.
let materializeSlot (ctx: EmitContext) (index: int) =
    let is64 = widthOf ctx.Types.[index] = 8
    match ctx.Locs.[index] with
    | OnSlot -> ()
    | InGp r ->
        ctx.Chunk.EmitSlot(r, index, is64, false)
        ctx.GpInUse <- ctx.GpInUse &&& ~~~(gpPoolBit r)
        ctx.Locs.[index] <- OnSlot
    | InXmm x ->
        let disp = slotOffset index
        ctx.Chunk.Emit(if is64 then movsdRbpXmm disp x else movssRbpXmm disp x)
        ctx.XmmInUse <- ctx.XmmInUse &&& ~~~(xmmPoolBit x)
        ctx.Locs.[index] <- OnSlot
    | Const32 u ->
        let disp = slotOffset index
        if disp >= -128 && disp <= 127 then
            ctx.Chunk.Emit(movMemDisp8Imm32_32 Reg.RBP (int8 disp) (int32 u))
        else
            ctx.Chunk.Emit(movMemDisp32Imm32_32 Reg.RBP disp (int32 u))
        ctx.Locs.[index] <- OnSlot
    | Const64 u ->
        if is64 then
            ctx.Chunk.Emit(X64.movImm64 Reg.RAX u)
            ctx.Chunk.EmitSlot(Reg.RAX, index, true, false)
        else
            let disp = slotOffset index
            if disp >= -128 && disp <= 127 then
                ctx.Chunk.Emit(movMemDisp8Imm32_32 Reg.RBP (int8 disp) (int32 (uint32 u)))
            else
                ctx.Chunk.Emit(movMemDisp32Imm32_32 Reg.RBP disp (int32 (uint32 u)))
        ctx.Locs.[index] <- OnSlot
    | LocalRef idx ->
        let disp = ctx.LocalOffset idx
        ctx.Chunk.Emit(if is64 then movRegMemRbp Reg.RAX disp else mov32RegMemRbp Reg.RAX disp)
        ctx.Chunk.EmitSlot(Reg.RAX, index, is64, false)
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

let private tryAllocFreeXmm (ctx: EmitContext) : Xmm voption =
    let used = ctx.XmmInUse
    let mutable found = ValueNone
    let mutable i = 0
    while found.IsNone && i < xmmPool.Length do
        let bit = 1 <<< i
        if (used &&& bit) = 0 then
            ctx.XmmInUse <- used ||| bit
            found <- ValueSome xmmPool.[i]
        i <- i + 1
    found

/// Ensure no active slot in `0 .. limit - 1` holds `LocalRef localIdx` before
/// overwriting `localIdx`. Prefers moving to a free pool register, falling back
/// to spilling to its RBP slot when the pool is full.
let flushLocalRefs (ctx: EmitContext) (localIdx: int) (limit: int) =
    for i in 0 .. limit - 1 do
        if ctx.Locs.[i] = LocalRef localIdx then
            let t = ctx.Types.[i]
            let is64 = widthOf t = 8
            let disp = ctx.LocalOffset localIdx
            if isFloat t then
                match tryAllocFreeXmm ctx with
                | ValueSome x ->
                    ctx.Chunk.Emit(if is64 then movsdXmmRbp x disp else movssXmmRbp x disp)
                    ctx.Locs.[i] <- InXmm x
                | ValueNone -> materializeSlot ctx i
            else
                match tryAllocFreeGp ctx with
                | ValueSome r ->
                    ctx.Chunk.Emit(if is64 then movRegMemRbp r disp else mov32RegMemRbp r disp)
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

let allocXmm (ctx: EmitContext) : Xmm =
    match tryAllocFreeXmm ctx with
    | ValueSome x -> x
    | ValueNone ->
        let mutable victim = -1
        let mutable i = 0
        while victim < 0 && i < ctx.Depth do
            match ctx.Locs.[i] with
            | InXmm _ -> victim <- i
            | _ -> i <- i + 1
        let spillIdx = if victim >= 0 then victim else 0
        materializeSlot ctx spillIdx
        match tryAllocFreeXmm ctx with
        | ValueSome x -> x
        | ValueNone -> xmmPool.[0]

let storeRaw (ctx: EmitContext) (reg: Reg) (index: int) =
    releaseSlot ctx index
    ctx.Chunk.EmitSlot(reg, index, true, false)

let storeRaw32 (ctx: EmitContext) (reg: Reg) (index: int) =
    releaseSlot ctx index
    ctx.Chunk.EmitSlot(reg, index, false, false)

/// Width-aware slot load/store driven by the recorded slot type.
let loadValue (ctx: EmitContext) (reg: Reg) (index: int) =
    if widthOf ctx.Types.[index] = 4 then loadRaw32 ctx reg index
    else loadRaw ctx reg index

let storeValue (ctx: EmitContext) (reg: Reg) (index: int) =
    if widthOf ctx.Types.[index] = 4 then storeRaw32 ctx reg index
    else storeRaw ctx reg index

/// Push the result in RAX onto the virtual operand stack as type `t`.
let pushRax (ctx: EmitContext) (t: ValType) =
    let r = allocGp ctx
    let is64 = widthOf t = 8
    ctx.Chunk.Emit(if is64 then X64.movRegReg r Reg.RAX else movRegReg32 r Reg.RAX)
    ctx.Types.[ctx.Depth] <- t
    ctx.Locs.[ctx.Depth] <- InGp r
    ctx.Depth <- ctx.Depth + 1

/// Push the float result in XMM0 onto the virtual operand stack as type `t`.
let pushXmm0 (ctx: EmitContext) (t: ValType) =
    let x = allocXmm ctx
    let is64 = widthOf t = 8
    ctx.Chunk.Emit(if is64 then movsdXmmXmm x Xmm.Xmm0 else movssXmmXmm x Xmm.Xmm0)
    ctx.Types.[ctx.Depth] <- t
    ctx.Locs.[ctx.Depth] <- InXmm x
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
    ctx.Chunk.Jump(X64.jmpRel32 0, label)
