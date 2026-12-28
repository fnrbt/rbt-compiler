/// Checked exported Wasm memory uses one 32-bit Smi slot per logical byte.
/// Pack primops guard a full-width logical address and access the current
/// backing from instance/effective operands without an intermediate pointer.
module WasmEngine.WasmPack

open Js.IR
open Js.IR.LowIR
open Js.IR.BuiltinMetadata
open Js.IR.LowCodeGen
open Js.Asm
open Js.Asm.Machine
open Js.Asm.BackendInterface
open Js.Asm.StructuredAsm
open WasmEngine.Ast

// Inline builtins compute in LowCodeGen's inline scratch registers and leave
// their result in the inline result register (JitConvention: R0, R1, R2).
let private rRes = Reg.R0
let private rS1 = Reg.R1
let private rS2 = Reg.R2

let private ins (bytes: byte[]) = Instr bytes

/// Self-contained code with internal labels, as one instruction run.
let private local (build: Masm.Asm -> unit) =
    let a = Masm.Asm()
    build a
    a.CheckResolved()
    Instr(a.Buffer.ToArray())

/// Zero-extend an i32 operand held in `reg` (its upper half is not part of the value).
let private zx32 (reg: Reg) = ins (Masm.mov W32 reg reg)

let effectiveBuiltinName = "wasm_checked_effective"
let inBoundsBuiltinName = "wasm_checked_in_bounds"
let inBoundsSharedBuiltinName = "wasm_checked_in_bounds_shared"
let addressBuiltinName = "wasm_checked_address"
// Zero-offset accesses pass an i32 base directly, avoiding the effective-
// address builtin (and its Let for atomic operands). These separate builtins
// truncate the base to u32 at the use site; an effective address with a
// nonzero static offset can exceed u32 and must not be truncated there.
let inBoundsBaseBuiltinName = "wasm_checked_in_bounds_base"
let inBoundsBaseSharedBuiltinName = "wasm_checked_in_bounds_base_shared"
let addressBaseBuiltinName = "wasm_checked_address_base"
// Leaf functions over non-exported linear memory hoist base/length once at entry.
let inBoundsCachedBuiltinName = "wasm_checked_in_bounds_cached"
let inBoundsBaseCachedBuiltinName = "wasm_checked_in_bounds_base_cached"
let addressCachedBuiltinName = "wasm_checked_address_cached"
let addressBaseCachedBuiltinName = "wasm_checked_address_base_cached"
let chargeFuelBuiltinName = "wasm_charge_fuel"
let sharedMemoryLengthBuiltinName = "wasm_shared_memory_length"
let sharedMemoryGrowBuiltinName = "wasm_shared_memory_grow"
let atomicAlignedBuiltinName = "wasm_atomic_aligned"
let atomicFenceBuiltinName = "wasm_atomic_fence"
let atomicBridgeBuiltinName = "wasm_atomic_bridge"
let bulkBridgeBuiltinName = "wasm_bulk_bridge"

// An i32 operand's upper half is discarded before the 64-bit static offset
// (any u32) is added.
let private emitEffective (args: InlineEmitArgs) =
    match args.Args with
    | [dynamic; Lit offset] when offset >= 0L && offset <= int64 System.UInt32.MaxValue ->
        Some (seqList [
            yield loadAtomTo args.Ctx dynamic rRes
            yield zx32 rRes
            if offset <> 0L then yield ins (Masm.alu Add W64 rRes rRes (Imm offset))
        ])
    | _ -> invalidOp "Invalid Wasm effective-address operands"

// The length field is read for every access, not cached across memory.grow
// or imported calls. The compare against the length in memory is fused into
// the condition: in bounds <=> end <= length (unsigned).
let private emitInBoundsCompare baseIsI32 ctx = function
    | [instance; effective; Lit width; Lit displacement]
        when (width = 1L || width = 2L || width = 4L || width = 8L)
             && displacement >= -128L && displacement <= 127L ->
        Some (seqList [
                loadAtomTo ctx instance rS2
                loadAtomTo ctx effective rS1
                if baseIsI32 then zx32 rS1
                ins (Masm.alu Add W64 rS1 rS1 (Imm width))
              ],
              CCmpMem(LeU, W64, rS1, Mem.at rS2 (int displacement)))
    | _ -> invalidOp "Invalid Wasm bounds-check operands"

/// Value form of a fused predicate: 0/1 in the result register.
let private predicateValue (compare: (S * Cond) option) =
    compare |> Option.map (fun (code, cond) -> seqList [ code; ins (Masm.setCond cond rRes) ])

let private emitInBounds baseIsI32 (args: InlineEmitArgs) =
    predicateValue (emitInBoundsCompare baseIsI32 args.Ctx args.Args)

let private emitInBoundsBranch baseIsI32 ctx args =
    emitInBoundsCompare baseIsI32 ctx args

// Called only on the success arm. Reload the backing pointer after the guard.
let private emitAddress baseIsI32 (args: InlineEmitArgs) =
    match args.Args with
    | [instance; effective; Lit displacement; Lit scale]
        when displacement >= -128L && displacement <= 127L && (scale = 1L || scale = 4L) ->
        Some (seqList [
            loadAtomTo args.Ctx instance rS2
            loadAtomTo args.Ctx effective rRes
            if baseIsI32 then zx32 rRes
            ins (Masm.load W64 false rS2 (Mem.at rS2 (int displacement)))
            ins (Masm.lea rRes (Mem.idx rS2 rRes (int scale) 0))
        ])
    | _ -> invalidOp "Invalid Wasm backing-address operands"

let private checkedInline name emit scalarBool : InlineBuiltin =
    { Name = name
      IsPrefix = false
      Emit = emit
      EmitEffectOnly = emit
      EmitBranch = (fun _ _ -> None)
      IsInlineOnly = (fun _ -> true)
      ReturnsScalarBool = scalarBool
      AsciiPredicate = None
      StringLitPredicate = None
      NeverSafepoints = true
      Allocates = false
      CallSafepoint = (fun _ _ -> Some false) }

let private effective =
    checkedInline effectiveBuiltinName emitEffective false

let private inBounds baseIsI32 =
    { checkedInline
          (if baseIsI32 then inBoundsBaseBuiltinName else inBoundsBuiltinName)
          (emitInBounds baseIsI32) true with
        EmitBranch = emitInBoundsBranch baseIsI32 }

let private address baseIsI32 =
    checkedInline
        (if baseIsI32 then addressBaseBuiltinName else addressBuiltinName)
        (emitAddress baseIsI32) false

let private emitInBoundsCachedCompare baseIsI32 ctx = function
    | [memLen; effective; Lit width]
        when width = 1L || width = 2L || width = 4L || width = 8L ->
        Some (seqList [
                loadAtomTo ctx memLen rS2
                loadAtomTo ctx effective rS1
                if baseIsI32 then zx32 rS1
                ins (Masm.alu Add W64 rS1 rS1 (Imm width))
              ],
              CCmp(LeU, W64, rS1, Rg rS2))
    | _ -> invalidOp "Invalid cached Wasm bounds-check operands"

let private emitInBoundsCached baseIsI32 (args: InlineEmitArgs) =
    predicateValue (emitInBoundsCachedCompare baseIsI32 args.Ctx args.Args)

let private emitInBoundsCachedBranch baseIsI32 ctx args =
    emitInBoundsCachedCompare baseIsI32 ctx args

let private inBoundsCached baseIsI32 =
    { checkedInline
          (if baseIsI32 then inBoundsBaseCachedBuiltinName else inBoundsCachedBuiltinName)
          (emitInBoundsCached baseIsI32) true with
        EmitBranch = emitInBoundsCachedBranch baseIsI32
        IsInlineOnly = (function [_; _; Lit _] -> true | _ -> false) }

let private emitAddressCached baseIsI32 (args: InlineEmitArgs) =
    match args.Args with
    | [memBase; effective] ->
        Some (seqList [
            loadAtomTo args.Ctx memBase rS2
            loadAtomTo args.Ctx effective rRes
            if baseIsI32 then zx32 rRes
            ins (Masm.alu Add W64 rRes rS2 (Rg rRes))
        ])
    | _ -> invalidOp "Invalid cached Wasm backing-address operands"

let private addressCached baseIsI32 =
    { checkedInline
          (if baseIsI32 then addressBaseCachedBuiltinName else addressCachedBuiltinName)
          (emitAddressCached baseIsI32) false with
        IsInlineOnly = (function [_; _] -> true | _ -> false) }

// Fuel: the result register holds the fuel read; a nonzero read is charged
// (stored back decremented), a zero read is stored back unchanged.
let private emitChargeFuelCore ctx instance (displacement: int64) =
    let fuel = Mem.at rS2 (int displacement)
    seqList [
        loadAtomTo ctx instance rS2
        ins (Masm.load W64 false rRes fuel)
        ins (Masm.alu Sub W64 rS1 rRes (Imm 1L))
        ins (Masm.select (CTest(false, W64, rRes, Rg rRes)) W64 rS1 rS1 rRes)
        ins (Masm.store W64 fuel rS1)
    ]

let private emitChargeFuel (args: InlineEmitArgs) =
    match args.Args with
    | [instance; Lit displacement] when displacement >= -128L && displacement <= 127L ->
        Some (seqList [
            emitChargeFuelCore args.Ctx instance displacement
            ins (Masm.setCond (CTest(false, W64, rRes, Rg rRes)) rRes)
        ])
    | _ -> invalidOp "Invalid Wasm fuel-charge operands"

let private emitChargeFuelBranch ctx = function
    | [instance; Lit displacement] when displacement >= -128L && displacement <= 127L ->
        Some (emitChargeFuelCore ctx instance displacement, CTest(false, W64, rRes, Rg rRes))
    | _ -> invalidOp "Invalid Wasm fuel-charge operands"

let private chargeFuelInline : InlineBuiltin =
    { checkedInline chargeFuelBuiltinName emitChargeFuel true with
        EmitBranch = emitChargeFuelBranch
        IsInlineOnly = (function [_; Lit _] -> true | _ -> false) }

let storeCachedBuiltinName widthBytes =
    match widthBytes with
    | 1 -> "wasm_tagged_store_1_cached"
    | 2 -> "wasm_tagged_store_2_cached"
    | 4 -> "wasm_tagged_store_4_cached"
    | 8 -> "wasm_tagged_store_8_cached"
    | _ -> invalidArg (nameof widthBytes) "Unsupported tagged Wasm store width"

let loadCachedBuiltinName widthBytes =
    match widthBytes with
    | 1 -> "wasm_tagged_load_1_cached"
    | 2 -> "wasm_tagged_load_2_cached"
    | 4 -> "wasm_tagged_load_4_cached"
    | 8 -> "wasm_tagged_load_8_cached"
    | _ -> invalidArg (nameof widthBytes) "Unsupported tagged Wasm load width"

let loadBaseCachedBuiltinName widthBytes =
    match widthBytes with
    | 1 -> "wasm_tagged_load_1_base_cached"
    | 2 -> "wasm_tagged_load_2_base_cached"
    | 4 -> "wasm_tagged_load_4_base_cached"
    | 8 -> "wasm_tagged_load_8_base_cached"
    | _ -> invalidArg (nameof widthBytes) "Unsupported tagged Wasm load width"

let storeBaseCachedBuiltinName widthBytes =
    match widthBytes with
    | 1 -> "wasm_tagged_store_1_base_cached"
    | 2 -> "wasm_tagged_store_2_base_cached"
    | 4 -> "wasm_tagged_store_4_base_cached"
    | 8 -> "wasm_tagged_store_8_base_cached"
    | _ -> invalidArg (nameof widthBytes) "Unsupported tagged Wasm store width"

let storeBuiltinName widthBytes =
    match widthBytes with
    | 1 -> "wasm_tagged_store_1"
    | 2 -> "wasm_tagged_store_2"
    | 4 -> "wasm_tagged_store_4"
    | 8 -> "wasm_tagged_store_8"
    | _ -> invalidArg (nameof widthBytes) "Unsupported tagged Wasm store width"

let loadBuiltinName widthBytes =
    match widthBytes with
    | 1 -> "wasm_tagged_load_1"
    | 2 -> "wasm_tagged_load_2"
    | 4 -> "wasm_tagged_load_4"
    | 8 -> "wasm_tagged_load_8"
    | _ -> invalidArg (nameof widthBytes) "Unsupported tagged Wasm load width"

let loadBaseBuiltinName widthBytes =
    match widthBytes with
    | 1 -> "wasm_tagged_load_1_base"
    | 2 -> "wasm_tagged_load_2_base"
    | 4 -> "wasm_tagged_load_4_base"
    | 8 -> "wasm_tagged_load_8_base"
    | _ -> invalidArg (nameof widthBytes) "Unsupported tagged Wasm load width"

let storeBaseBuiltinName widthBytes =
    match widthBytes with
    | 1 -> "wasm_tagged_store_1_base"
    | 2 -> "wasm_tagged_store_2_base"
    | 4 -> "wasm_tagged_store_4_base"
    | 8 -> "wasm_tagged_store_8_base"
    | _ -> invalidArg (nameof widthBytes) "Unsupported tagged Wasm store width"

// ============================================================================
// Tagged (exported) memory: one 32-bit Smi slot `(byte << 3) | 1` per logical
// byte, little-endian byte order. Shared with the baseline emitter.
// ============================================================================

let private checkTaggedWidth (width: int) =
    if width <> 1 && width <> 2 && width <> 4 && width <> 8 then
        invalidArg (nameof width) "Unsupported tagged Wasm width"

/// dst := the `width` logical bytes at the tagged slots [addr], zero-extended.
/// `dst`, `addr` and `tmp` must be distinct.
let taggedLoadBytes (width: int) (addr: Reg) (dst: Reg) (tmp: Reg) : byte[] =
    checkTaggedWidth width
    if dst = addr || tmp = addr || tmp = dst then invalidArg (nameof dst) "tagged load registers must differ"
    Array.concat [
        yield Masm.load W32 false dst (Mem.at addr 0)
        yield Masm.alu Shr W32 dst dst (Imm 3L)
        for i in 1 .. width - 1 do
            yield Masm.load W32 false tmp (Mem.at addr (4 * i))
            yield Masm.alu Shr W32 tmp tmp (Imm 3L)
            yield Masm.alu Shl W64 tmp tmp (Imm(int64 (8 * i)))
            yield Masm.alu Or W64 dst dst (Rg tmp) ]

/// Store the low `width` bytes of `value` to the tagged slots [addr]. Writes
/// exactly the `width` checked slots (all Smis: no GC barrier). `value` is
/// preserved; `tmp` must differ from both.
let taggedStoreBytes (width: int) (addr: Reg) (value: Reg) (tmp: Reg) : byte[] =
    checkTaggedWidth width
    if tmp = addr || tmp = value then invalidArg (nameof tmp) "tagged store registers must differ"
    Array.concat [
        for i in 0 .. width - 1 do
            yield (if i = 0 then Masm.mov W64 tmp value
                   else Masm.alu Shr W64 tmp value (Imm(int64 (8 * i))))
            yield Masm.alu And W32 tmp tmp (Imm 0xFFL)
            yield Masm.alu Shl W32 tmp tmp (Imm 3L)
            yield Masm.alu Or W32 tmp tmp (Imm 1L)
            yield Masm.store W32 (Mem.at addr (4 * i)) tmp ]

let private loadTails = [| for width in [| 1; 2; 4; 8 |] -> taggedLoadBytes width rRes rS2 rS1 |]
let private storeTails = [| for width in [| 1; 2; 4; 8 |] -> taggedStoreBytes width rRes rS2 rS1 |]

/// Inline tails: address in the result register; a load leaves the value in
/// the result register, a store writes the low bytes of R2.
let private taggedLoadTail (width: int) : byte[] =
    checkTaggedWidth width
    Array.append loadTails.[System.Numerics.BitOperations.Log2(uint32 width)] (Masm.mov W64 rRes rS2)

let private taggedStoreTail (width: int) : byte[] =
    checkTaggedWidth width
    storeTails.[System.Numerics.BitOperations.Log2(uint32 width)]

// Called only after the bounds guard. Reload the backing pointer from the
// instance on each access so memory.grow and imported calls cannot stale it.
let private emitTaggedAddress baseIsI32 ctx instance effective displacement =
    seqList [
        loadAtomTo ctx instance rRes
        loadAtomTo ctx effective rS1
        if baseIsI32 then zx32 rS1
        ins (Masm.load W64 false rRes (Mem.at rRes (int displacement)))
        ins (Masm.lea rRes (Mem.idx rRes rS1 4 0))
    ]

let private emitLoad baseIsI32 (tail: byte[]) (args: InlineEmitArgs) =
    match args.Args with
    | [instance; effective; Lit displacement] when displacement >= -128L && displacement <= 127L ->
        Some (seqList [
            emitTaggedAddress baseIsI32 args.Ctx instance effective displacement
            Instr tail
        ])
    | _ -> invalidOp "Invalid tagged Wasm load operands"

let private emitStore baseIsI32 (tail: byte[]) writeResult (args: InlineEmitArgs) =
    match args.Args with
    | [instance; effective; Lit displacement; value] when displacement >= -128L && displacement <= 127L ->
        // R0, R1 and R2 are scratch registers, not allocatable vreg homes.
        // Keep the value in R2 while instance and effective form the address.
        Some (seqList [
            yield loadAtomTo args.Ctx value rS2
            yield emitTaggedAddress baseIsI32 args.Ctx instance effective displacement
            yield Instr tail
            // Defined raw integer result if a caller retains it.
            if writeResult then yield ins (Masm.movImm W64 rRes 0L)
        ])
    | _ -> invalidOp "Invalid tagged Wasm store operands"

let private store baseIsI32 widthBytes : InlineBuiltin =
    let tail = taggedStoreTail widthBytes
    { Name = (if baseIsI32 then storeBaseBuiltinName widthBytes else storeBuiltinName widthBytes)
      IsPrefix = false
      Emit = emitStore baseIsI32 tail true
      EmitEffectOnly = emitStore baseIsI32 tail false
      EmitBranch = (fun _ _ -> None)
      IsInlineOnly = (function [_; _; Lit _; _] -> true | _ -> false)
      ReturnsScalarBool = false
      AsciiPredicate = None
      StringLitPredicate = None
      NeverSafepoints = true
      Allocates = false
      CallSafepoint = (fun _ _ -> Some false) }

let private load baseIsI32 widthBytes : InlineBuiltin =
    let tail = taggedLoadTail widthBytes
    { Name = (if baseIsI32 then loadBaseBuiltinName widthBytes else loadBuiltinName widthBytes)
      IsPrefix = false
      Emit = emitLoad baseIsI32 tail
      EmitEffectOnly = emitLoad baseIsI32 tail
      EmitBranch = (fun _ _ -> None)
      IsInlineOnly = (function [_; _; Lit _] -> true | _ -> false)
      ReturnsScalarBool = false
      AsciiPredicate = None
      StringLitPredicate = None
      NeverSafepoints = true
      Allocates = false
      CallSafepoint = (fun _ _ -> Some false) }

let private emitTaggedAddressCached baseIsI32 ctx memBase effective =
    seqList [
        loadAtomTo ctx memBase rRes
        loadAtomTo ctx effective rS1
        if baseIsI32 then zx32 rS1
        ins (Masm.lea rRes (Mem.idx rRes rS1 4 0))
    ]

let private emitLoadCached baseIsI32 (tail: byte[]) (args: InlineEmitArgs) =
    match args.Args with
    | [memBase; effective] ->
        Some (seqList [
            emitTaggedAddressCached baseIsI32 args.Ctx memBase effective
            Instr tail
        ])
    | _ -> invalidOp "Invalid cached tagged Wasm load operands"

let private emitStoreCached baseIsI32 (tail: byte[]) writeResult (args: InlineEmitArgs) =
    match args.Args with
    | [memBase; effective; value] ->
        Some (seqList [
            yield loadAtomTo args.Ctx value rS2
            yield emitTaggedAddressCached baseIsI32 args.Ctx memBase effective
            yield Instr tail
            if writeResult then yield ins (Masm.movImm W64 rRes 0L)
        ])
    | _ -> invalidOp "Invalid cached tagged Wasm store operands"

let private storeCached baseIsI32 widthBytes : InlineBuiltin =
    let tail = taggedStoreTail widthBytes
    { Name = (if baseIsI32 then storeBaseCachedBuiltinName widthBytes else storeCachedBuiltinName widthBytes)
      IsPrefix = false
      Emit = emitStoreCached baseIsI32 tail true
      EmitEffectOnly = emitStoreCached baseIsI32 tail false
      EmitBranch = (fun _ _ -> None)
      IsInlineOnly = (function [_; _; _] -> true | _ -> false)
      ReturnsScalarBool = false
      AsciiPredicate = None
      StringLitPredicate = None
      NeverSafepoints = true
      Allocates = false
      CallSafepoint = (fun _ _ -> Some false) }

let private loadCached baseIsI32 widthBytes : InlineBuiltin =
    let tail = taggedLoadTail widthBytes
    { Name = (if baseIsI32 then loadBaseCachedBuiltinName widthBytes else loadCachedBuiltinName widthBytes)
      IsPrefix = false
      Emit = emitLoadCached baseIsI32 tail
      EmitEffectOnly = emitLoadCached baseIsI32 tail
      EmitBranch = (fun _ _ -> None)
      IsInlineOnly = (function [_; _] -> true | _ -> false)
      ReturnsScalarBool = false
      AsciiPredicate = None
      StringLitPredicate = None
      NeverSafepoints = true
      Allocates = false
      CallSafepoint = (fun _ _ -> Some false) }

// ============================================================================
// Shared memory & atomic inline builtins
// ============================================================================

let atomicLoadBuiltinName widthBytes =
    match widthBytes with
    | 1 | 2 | 4 | 8 -> sprintf "wasm_atomic_load_%d" widthBytes
    | _ -> invalidArg (nameof widthBytes) "Unsupported atomic load width"

let atomicStoreBuiltinName widthBytes =
    match widthBytes with
    | 1 | 2 | 4 | 8 -> sprintf "wasm_atomic_store_%d" widthBytes
    | _ -> invalidArg (nameof widthBytes) "Unsupported atomic store width"

let atomicRmwBuiltinName (op: AtomicRmwOp) widthBytes =
    let opName =
        match op with
        | AtomicRmwOp.Add -> "add"
        | AtomicRmwOp.Sub -> "sub"
        | AtomicRmwOp.And -> "and"
        | AtomicRmwOp.Or -> "or"
        | AtomicRmwOp.Xor -> "xor"
        | AtomicRmwOp.Xchg -> "xchg"
    match widthBytes with
    | 1 | 2 | 4 | 8 -> sprintf "wasm_atomic_rmw_%s_%d" opName widthBytes
    | _ -> invalidArg (nameof widthBytes) "Unsupported atomic RMW width"

let atomicCmpXchgBuiltinName widthBytes =
    match widthBytes with
    | 1 | 2 | 4 | 8 -> sprintf "wasm_atomic_cmpxchg_%d" widthBytes
    | _ -> invalidArg (nameof widthBytes) "Unsupported atomic cmpxchg width"

let private emitInBoundsSharedCompare baseIsI32 ctx = function
    | [instance; effective; Lit width; Lit displacement]
        when (width = 1L || width = 2L || width = 4L || width = 8L)
             && displacement >= -128L && displacement <= 127L ->
        Some (seqList [
                loadAtomTo ctx instance rS2
                ins (Masm.load W64 false rS2 (Mem.at rS2 (int displacement)))
                loadAtomTo ctx effective rS1
                if baseIsI32 then zx32 rS1
                ins (Masm.alu Add W64 rS1 rS1 (Imm width))
              ],
              CCmpMem(LeU, W64, rS1, Mem.at rS2 0))
    | _ -> invalidOp "Invalid shared Wasm bounds-check operands"

let private emitInBoundsShared baseIsI32 (args: InlineEmitArgs) =
    predicateValue (emitInBoundsSharedCompare baseIsI32 args.Ctx args.Args)

let private emitInBoundsSharedBranch baseIsI32 ctx args =
    emitInBoundsSharedCompare baseIsI32 ctx args

let private inBoundsShared baseIsI32 =
    { checkedInline
          (if baseIsI32 then inBoundsBaseSharedBuiltinName else inBoundsSharedBuiltinName)
          (emitInBoundsShared baseIsI32) true with
        EmitBranch = emitInBoundsSharedBranch baseIsI32 }

let private emitSharedMemoryLength (args: InlineEmitArgs) =
    match args.Args with
    | [instance; Lit displacement] when displacement >= -128L && displacement <= 127L ->
        Some (seqList [
            loadAtomTo args.Ctx instance rRes
            ins (Masm.load W64 false rRes (Mem.at rRes (int displacement)))
            ins (Masm.atomicLoad W64 rRes (Mem.at rRes 0))
        ])
    | _ -> invalidOp "Invalid shared memory length operands"

let private sharedMemoryLengthInline =
    checkedInline sharedMemoryLengthBuiltinName emitSharedMemoryLength false

/// Registers an inline builtin may borrow if it saves and restores them
/// itself (JitConvention: preserved by JIT callees, not holding pinned state
/// LowCodeGen reads inside a primop).
let private borrowA = Reg.R3
let private borrowB = Reg.R15

/// Shared memory.grow: a seq-cst compare-exchange loop on the shared length
/// word. Returns the previous page count, or -1 (u32) when the requested size
/// passes the bound of the instance's shared memory.
let private emitSharedMemoryGrow (args: InlineEmitArgs) =
    match args.Args with
    | [instance; delta; Lit maxOffset; Lit displacement]
        when maxOffset = int64 (int maxOffset) && displacement >= -128L && displacement <= 127L ->
        let lengthWord = Mem.at rS1 0
        Some (seqList [
            ins (Masm.push [ borrowA; borrowB ])
            loadAtomTo args.Ctx delta borrowA
            loadAtomTo args.Ctx instance rS1
            zx32 borrowA
            ins (Masm.load W64 false borrowB (Mem.at rS1 (int maxOffset)))
            ins (Masm.load W64 false rS1 (Mem.at rS1 (int displacement)))
            ins (Masm.atomicLoad W64 rRes lengthWord)
            local (fun a ->
                let retry = a.NewLabel()
                let success = a.NewLabel()
                let fail = a.NewLabel()
                let finished = a.NewLabel()
                a.Bind retry
                a.Emit(Masm.alu Shr W64 rS2 rRes (Imm 16L))
                a.Emit(Masm.alu Add W64 rS2 rS2 (Rg borrowA))
                a.Branch(CCmp(GtU, W64, rS2, Rg borrowB), fail)
                a.Emit(Masm.alu Shl W64 rS2 rS2 (Imm 16L))
                // The desired length is dead after CAS; reuse it for the observed value.
                a.Emit(Masm.compareExchange W64 rS2 lengthWord rRes rS2)
                a.Branch(CCmp(Eq, W64, rS2, Rg rRes), success)
                a.Emit(Masm.mov W64 rRes rS2)
                a.Jump retry
                a.Bind success
                a.Emit(Masm.alu Shr W64 rRes rRes (Imm 16L))
                a.Jump finished
                a.Bind fail
                a.Emit(Masm.movImm W32 rRes 0xFFFFFFFFL)
                a.Bind finished)
            ins (Masm.pop [ borrowA; borrowB ])
        ])
    | _ -> invalidOp "Invalid shared memory grow operands"

let private sharedMemoryGrowInline =
    checkedInline sharedMemoryGrowBuiltinName emitSharedMemoryGrow false

let private emitAtomicAlignedTest ctx = function
    | [effective; Lit width] when width = 1L || width = 2L || width = 4L || width = 8L ->
        Some (seqList [
                loadAtomTo ctx effective rRes
                ins (Masm.alu And W64 rRes rRes (Imm(width - 1L)))
              ],
              CTest(true, W64, rRes, Rg rRes))
    | _ -> invalidOp "Invalid atomic alignment check operands"

let private emitAtomicAligned (args: InlineEmitArgs) =
    predicateValue (emitAtomicAlignedTest args.Ctx args.Args)

let private emitAtomicAlignedBranch ctx args =
    emitAtomicAlignedTest ctx args

let private atomicAlignedInline =
    { checkedInline atomicAlignedBuiltinName emitAtomicAligned true with
        EmitBranch = emitAtomicAlignedBranch }

let private atomicFenceInline =
    { checkedInline atomicFenceBuiltinName (fun _ -> Some(ins (Masm.fence ()))) false with
        IsInlineOnly = (function [] -> true | _ -> false) }

let private atomicWidth widthBytes =
    match widthBytes with
    | 1 -> W8
    | 2 -> W16
    | 4 -> W32
    | 8 -> W64
    | _ -> invalidArg (nameof widthBytes) "Unsupported atomic width"

/// Narrow atomic results are zero-extended to the register.
let private zeroExtendResult widthBytes =
    if widthBytes < 4 then ins (Masm.extend false (atomicWidth widthBytes) rRes rRes) else Nil

let private atomicLoad widthBytes =
    let emit (args: InlineEmitArgs) =
        match args.Args with
        | [physAddr] ->
            Some (seqList [
                loadAtomTo args.Ctx physAddr rS1
                ins (Masm.atomicLoad (atomicWidth widthBytes) rRes (Mem.at rS1 0))
                zeroExtendResult widthBytes
            ])
        | _ -> invalidOp "Invalid atomic load operands"
    checkedInline (atomicLoadBuiltinName widthBytes) emit false

let private atomicStore widthBytes =
    let emit writeResult (args: InlineEmitArgs) =
        match args.Args with
        | [physAddr; value] ->
            Some (seqList [
                loadAtomTo args.Ctx physAddr rS1
                loadAtomTo args.Ctx value rS2
                ins (Masm.atomicStore (atomicWidth widthBytes) (Mem.at rS1 0) rS2)
                if writeResult then ins (Masm.movImm W64 rRes 0L)
            ])
        | _ -> invalidOp "Invalid atomic store operands"
    { checkedInline (atomicStoreBuiltinName widthBytes) (emit true) false with
        EmitEffectOnly = emit false }

let private atomicRmw (op: AtomicRmwOp) widthBytes =
    let aop =
        match op with
        | AtomicRmwOp.Add -> AAdd
        | AtomicRmwOp.Sub -> ASub
        | AtomicRmwOp.And -> AAnd
        | AtomicRmwOp.Or -> AOr
        | AtomicRmwOp.Xor -> AXor
        | _ -> AXchg
    let emit (args: InlineEmitArgs) =
        match args.Args with
        | [physAddr; value] ->
            Some (seqList [
                loadAtomTo args.Ctx physAddr rS1
                loadAtomTo args.Ctx value rS2
                ins (Masm.atomicRmw aop (atomicWidth widthBytes) rRes (Mem.at rS1 0) rS2)
                zeroExtendResult widthBytes
            ])
        | _ -> invalidOp "Invalid atomic RMW operands"
    checkedInline (atomicRmwBuiltinName op widthBytes) emit false

let private atomicCmpXchg widthBytes =
    let emit (args: InlineEmitArgs) =
        match args.Args with
        | [physAddr; expected; replacement] ->
            let w = atomicWidth widthBytes
            Some (seqList [
                loadAtomTo args.Ctx physAddr rS1
                loadAtomTo args.Ctx replacement rS2
                loadAtomTo args.Ctx expected rRes
                // Only the low `width` bytes of expected take part.
                if widthBytes < 8 then ins (Masm.extend false w rRes rRes)
                ins (Masm.push [ borrowA ])
                ins (Masm.compareExchange w borrowA (Mem.at rS1 0) rRes rS2)
                ins (Masm.mov W64 rRes borrowA)
                ins (Masm.pop [ borrowA ])
                zeroExtendResult widthBytes
            ])
        | _ -> invalidOp "Invalid atomic cmpxchg operands"
    checkedInline (atomicCmpXchgBuiltinName widthBytes) emit false

/// A native call from inline code: fn(a0, a1, a2, a3) where the function
/// pointer is at [instance + displacement]. The caller's live caller-saved
/// registers are saved around it; SP is aligned per Abi (`Masm.alignSp`) and
/// restored from the borrowed callee-saved register. The four argument
/// values are staged on the stack first, so an operand living in an
/// argument register is never overwritten before it is read.
let private emitNativeBridge (args: InlineEmitArgs) (instance: Atom) (displacement: int64) (values: Atom list) =
    let saved =
        defaultArg args.CallerSavedRegs [ Reg.R8; Reg.R9; Reg.R10; Reg.R11; Reg.R6; Reg.R7; Reg.R13 ]
        |> List.filter (fun r -> r <> rRes && r <> borrowA)
    let pushed = saved @ [ borrowA ]
    let staging = Abi.roundStack (8 * values.Length)
    let shadow = Abi.shadowSpace ()
    seqList [
        yield ins (Masm.push pushed)
        yield ins (Masm.adjustSp -staging)
        for index, value in List.indexed values do
            yield loadAtomTo args.Ctx value rRes
            yield ins (Masm.store W64 (Mem.at Reg.SP (8 * index)) rRes)
        yield loadAtomTo args.Ctx instance rRes
        yield ins (Masm.load W64 false rRes (Mem.at rRes (int displacement)))
        for index in 0 .. values.Length - 1 do
            yield ins (Masm.load W64 false (Abi.arg index) (Mem.at Reg.SP (8 * index)))
        yield ins (Masm.adjustSp staging)
        yield ins (Masm.mov W64 borrowA Reg.SP)
        yield ins (Masm.alignSp ())
        if shadow > 0 then yield ins (Masm.adjustSp -shadow)
        yield ins (Masm.callReg rRes)
        yield ins (Masm.mov W64 Reg.SP borrowA)
        if Abi.ret () <> rRes then yield ins (Masm.mov W64 rRes (Abi.ret ()))
        yield ins (Masm.pop pushed)
    ]

let private emitAtomicBridge (args: InlineEmitArgs) =
    match args.Args with
    | [instance; op; physAddr; arg1; arg2; Lit displacement]
        when displacement >= -128L && displacement <= 127L ->
        Some (emitNativeBridge args instance displacement [ op; physAddr; arg1; arg2 ])
    | _ -> invalidOp "Invalid atomic bridge operands"

let private atomicBridgeInline =
    checkedInline atomicBridgeBuiltinName emitAtomicBridge false

let private emitBulkBridge (args: InlineEmitArgs) =
    match args.Args with
    | [instance; opAndIdx; dstAndSrc; len; Lit displacement]
        when displacement >= -128L && displacement <= 127L ->
        Some (emitNativeBridge args instance displacement [ instance; opAndIdx; dstAndSrc; len ])
    | _ -> invalidOp "Invalid bulk bridge operands"

let private bulkBridgeInline =
    checkedInline bulkBridgeBuiltinName emitBulkBridge false

let pack : Backend.LanguagePack =
    { Backend.generic with
        Name = "wasm"
        SourceInputs = [ "wasm/WasmPack.fs"; "wasm/WasmToIR.fs" ]
        BuiltinFacts =
            [ yield effectiveBuiltinName,
                    { packBuiltinFactsOf SemanticDomains.WasmSemantics with
                        Result = ResultIsNonRoot
                        LinearCse = true }
              // Both instance fields are mutable. Never CSE or hoist these
              // reads across calls or growth, even with identical operands.
              for name in [ inBoundsBuiltinName; inBoundsBaseBuiltinName; inBoundsSharedBuiltinName; inBoundsBaseSharedBuiltinName; inBoundsCachedBuiltinName; inBoundsBaseCachedBuiltinName; chargeFuelBuiltinName; sharedMemoryLengthBuiltinName; sharedMemoryGrowBuiltinName; atomicBridgeBuiltinName; bulkBridgeBuiltinName ] do
                yield name,
                    { packBuiltinFactsOf SemanticDomains.WasmSemantics with
                        Result = ResultIsNonRoot }
              yield atomicAlignedBuiltinName,
                    { packBuiltinFactsOf SemanticDomains.WasmSemantics with
                        Result = ResultIsNonRoot
                        LinearCse = true }
              yield atomicFenceBuiltinName,
                    { packBuiltinFactsOf SemanticDomains.WasmSemantics with
                        Result = ResultIsNonRoot
                        DummyResult = true
                        DirectInlineEffect = true }
              for name in [ addressBuiltinName; addressBaseBuiltinName; addressCachedBuiltinName; addressBaseCachedBuiltinName ] do
                yield name,
                    { packBuiltinFactsOf SemanticDomains.WasmSemantics with
                        Result = ResultIsRawAddress }
              for widthBytes in [ 1; 2; 4; 8 ] do
                yield atomicLoadBuiltinName widthBytes,
                      { packBuiltinFactsOf SemanticDomains.WasmSemantics with
                          Result = ResultIsNonRoot }
                yield atomicStoreBuiltinName widthBytes,
                      { packBuiltinFactsOf SemanticDomains.WasmSemantics with
                          Result = ResultIsNonRoot
                          DummyResult = true
                          DirectInlineEffect = true }
                yield atomicCmpXchgBuiltinName widthBytes,
                      { packBuiltinFactsOf SemanticDomains.WasmSemantics with
                          Result = ResultIsNonRoot }
                for op in [ AtomicRmwOp.Add; AtomicRmwOp.Sub; AtomicRmwOp.And; AtomicRmwOp.Or; AtomicRmwOp.Xor; AtomicRmwOp.Xchg ] do
                    yield atomicRmwBuiltinName op widthBytes,
                          { packBuiltinFactsOf SemanticDomains.WasmSemantics with
                              Result = ResultIsNonRoot }
                for baseIsI32 in [ false; true ] do
                    for name in [ (if baseIsI32 then storeBaseBuiltinName widthBytes else storeBuiltinName widthBytes)
                                  (if baseIsI32 then storeBaseCachedBuiltinName widthBytes else storeCachedBuiltinName widthBytes) ] do
                        yield name,
                              { packBuiltinFactsOf SemanticDomains.WasmSemantics with
                                  Result = ResultIsNonRoot
                                  DummyResult = true
                                  DirectInlineEffect = true }
                    // A load depends on mutable memory. Keep CSE and direct-inline
                    // effect flags false so writes, imports and growth remain ordered.
                    for name in [ (if baseIsI32 then loadBaseBuiltinName widthBytes else loadBuiltinName widthBytes)
                                  (if baseIsI32 then loadBaseCachedBuiltinName widthBytes else loadCachedBuiltinName widthBytes) ] do
                        yield name,
                              { packBuiltinFactsOf SemanticDomains.WasmSemantics with
                                  Result = ResultIsNonRoot } ]
        InlineBuiltins =
            [ yield effective
              yield chargeFuelInline
              yield sharedMemoryLengthInline
              yield sharedMemoryGrowInline
              yield atomicAlignedInline
              yield atomicFenceInline
              yield atomicBridgeInline
              yield bulkBridgeInline
              for widthBytes in [ 1; 2; 4; 8 ] do
                yield atomicLoad widthBytes
                yield atomicStore widthBytes
                yield atomicCmpXchg widthBytes
                for op in [ AtomicRmwOp.Add; AtomicRmwOp.Sub; AtomicRmwOp.And; AtomicRmwOp.Or; AtomicRmwOp.Xor; AtomicRmwOp.Xchg ] do
                    yield atomicRmw op widthBytes
              for baseIsI32 in [ false; true ] do
                yield inBounds baseIsI32
                yield inBoundsShared baseIsI32
                yield inBoundsCached baseIsI32
                yield address baseIsI32
                yield addressCached baseIsI32
                for widthBytes in [ 1; 2; 4; 8 ] do
                    yield store baseIsI32 widthBytes
                    yield storeCached baseIsI32 widthBytes
                    yield load baseIsI32 widthBytes
                    yield loadCached baseIsI32 widthBytes ] }

let install () = Backend.install pack
