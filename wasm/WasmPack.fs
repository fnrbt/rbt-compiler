/// Checked exported Wasm memory uses one 32-bit Smi slot per logical byte.
/// Pack primops guard a full-width logical address and access the current
/// backing from instance/effective operands without an intermediate pointer.
module WasmEngine.WasmPack

open Js.IR
open Js.IR.LowIR
open Js.IR.BuiltinMetadata
open Js.IR.LowCodeGen
open Js.Asm.Encoding
open Js.Asm.StructuredAsm
open Js.Asm.X64Codec
open WasmEngine.Ast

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

// MOV eax,eax discards the upper half of an i32 operand before the 64-bit
// static offset is added. ADD r64,imm32 sign-extends, so large u32 offsets
// instead need MOV r32,imm32 (zero-extended) and a register ADD.
let private emitEffective (args: InlineEmitArgs) =
    match args.Args with
    | [dynamic; Lit offset] when offset >= 0L && offset <= int64 System.UInt32.MaxValue ->
        Some (seqList [
            yield loadAtomTo args.Ctx dynamic Reg.RAX
            yield Instr [| 0x89uy; 0xC0uy |] // mov eax,eax
            if offset <> 0L then
                if offset <= int64 System.Int32.MaxValue then
                    yield Instr(X64.addImmBest Reg.RAX (int32 offset))
                else
                    yield Instr(X64.movImm32 Reg.RDX (uint32 offset))
                    yield Instr(X64.addRegReg Reg.RAX Reg.RDX)
        ])
    | _ -> invalidOp "Invalid Wasm effective-address operands"

// The length field is read for every access, not cached across memory.grow
// or imported calls. CMP r64,[base+disp8] avoids a separate length register.
// Both the value and branch paths use this comparison exactly once.
let private emitInBoundsCompare baseIsI32 ctx = function
    | [instance; effective; Lit width; Lit displacement]
        when (width = 1L || width = 2L || width = 4L || width = 8L)
             && displacement >= -128L && displacement <= 127L ->
        Some (seqList [
            loadAtomTo ctx instance Reg.RDX
            loadAtomTo ctx effective Reg.RCX
            if baseIsI32 then Instr [| 0x89uy; 0xC9uy |] // mov ecx,ecx
            Instr(X64.addImmBest Reg.RCX (int32 width))
            Instr [| 0x48uy; 0x3Buy; modrm 0b01 (int Reg.RCX) (int Reg.RDX)
                     byte (int8 displacement) |] // cmp rcx,[rdx+disp8]
        ])
    | _ -> invalidOp "Invalid Wasm bounds-check operands"

let private emitInBounds baseIsI32 (args: InlineEmitArgs) =
    emitInBoundsCompare baseIsI32 args.Ctx args.Args
    |> Option.map (fun compare ->
        seqList [
            compare
            Instr(setbe Reg.RAX)
            Instr [| 0x0Fuy; 0xB6uy; 0xC0uy |] // movzx eax,al
        ])

let private emitInBoundsBranch baseIsI32 ctx args =
    emitInBoundsCompare baseIsI32 ctx args
    |> Option.map (fun compare -> compare, Js.Asm.BackendInterface.Cond.CFlagsBelowEqual)

// Called only on the success arm. Reload the backing pointer after the guard;
// LEA uses the fixed physical slot scale without shifts or another ADD.
let private emitAddress baseIsI32 (args: InlineEmitArgs) =
    match args.Args with
    | [instance; effective; Lit displacement; Lit scale]
        when displacement >= -128L && displacement <= 127L && (scale = 1L || scale = 4L) ->
        Some (seqList [
            loadAtomTo args.Ctx instance Reg.RDX
            loadAtomTo args.Ctx effective Reg.RAX
            if baseIsI32 then Instr [| 0x89uy; 0xC0uy |] // mov eax,eax
            Instr(movRegMemDisp8 Reg.RDX Reg.RDX (int8 displacement))
            Instr(leaRegSib Reg.RAX Reg.RDX Reg.RAX (int scale))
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
            loadAtomTo ctx memLen Reg.RDX
            loadAtomTo ctx effective Reg.RCX
            if baseIsI32 then Instr [| 0x89uy; 0xC9uy |] // mov ecx,ecx
            Instr(X64.addImmBest Reg.RCX (int32 width))
            Instr(X64.cmpRegReg Reg.RCX Reg.RDX)
        ])
    | _ -> invalidOp "Invalid cached Wasm bounds-check operands"

let private emitInBoundsCached baseIsI32 (args: InlineEmitArgs) =
    emitInBoundsCachedCompare baseIsI32 args.Ctx args.Args
    |> Option.map (fun compare ->
        seqList [
            compare
            Instr(setbe Reg.RAX)
            Instr [| 0x0Fuy; 0xB6uy; 0xC0uy |] // movzx eax,al
        ])

let private emitInBoundsCachedBranch baseIsI32 ctx args =
    emitInBoundsCachedCompare baseIsI32 ctx args
    |> Option.map (fun compare -> compare, Js.Asm.BackendInterface.Cond.CFlagsBelowEqual)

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
            loadAtomTo args.Ctx memBase Reg.RDX
            loadAtomTo args.Ctx effective Reg.RAX
            if baseIsI32 then Instr [| 0x89uy; 0xC0uy |] // mov eax,eax
            Instr(leaRegSib Reg.RAX Reg.RDX Reg.RAX 1)
        ])
    | _ -> invalidOp "Invalid cached Wasm backing-address operands"

let private addressCached baseIsI32 =
    { checkedInline
          (if baseIsI32 then addressBaseCachedBuiltinName else addressCachedBuiltinName)
          (emitAddressCached baseIsI32) false with
        IsInlineOnly = (function [_; _] -> true | _ -> false) }

let private emitChargeFuelCore ctx instance (displacement: int64) =
    let leaDec = [| 0x48uy; 0x8Duy; 0x48uy; 0xFFuy |] // lea rcx, [rax - 1]
    let store = movMemDisp8Reg Reg.RDX (int8 displacement) Reg.RCX
    let skip = [| 0x74uy; byte (leaDec.Length + store.Length) |] // je short +skip
    seqList [
        loadAtomTo ctx instance Reg.RDX
        Instr(movRegMemDisp8 Reg.RAX Reg.RDX (int8 displacement))
        Instr(X64.testRegReg Reg.RAX Reg.RAX)
        Instr skip
        Instr leaDec
        Instr store
    ]

let private emitChargeFuel (args: InlineEmitArgs) =
    match args.Args with
    | [instance; Lit displacement] when displacement >= -128L && displacement <= 127L ->
        Some (seqList [
            emitChargeFuelCore args.Ctx instance displacement
            Instr(X64.testRegReg Reg.RAX Reg.RAX)
            Instr [| 0x0Fuy; 0x95uy; 0xC0uy |] // setne al
            Instr [| 0x0Fuy; 0xB6uy; 0xC0uy |] // movzx eax, al
        ])
    | _ -> invalidOp "Invalid Wasm fuel-charge operands"

let private emitChargeFuelBranch ctx = function
    | [instance; Lit displacement] when displacement >= -128L && displacement <= 127L ->
        Some (emitChargeFuelCore ctx instance displacement, Js.Asm.BackendInterface.Cond.CNotZero Reg.RAX)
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

// SSE2 is always available on x64. The XMM registers are scratch, just like
// RAX/RCX/RDX in the inline emitter; no live vreg resides in either XMM lane.
let private packedReg opcode (dst: Xmm) (src: Xmm) =
    [| 0x66uy; 0x0Fuy; opcode; modrm 0b11 (int dst) (int src) |]

let private shiftWordsLeft (dst: Xmm) (bits: byte) =
    [| 0x66uy; 0x0Fuy; 0x71uy; modrm 0b11 6 (int dst); bits |]
let private shiftDwordsRight (dst: Xmm) (bits: byte) =
    [| 0x66uy; 0x0Fuy; 0x72uy; modrm 0b11 2 (int dst); bits |]

let private encodeStoreTail widthBytes =
    if widthBytes <= 2 then
        // A narrow store touches precisely its one or two tagged slots.
        [| for i = 0 to widthBytes - 1 do
               yield [| 0x0Fuy; 0xB6uy; 0xCAuy |] // movzx ecx,dl
               yield X64.shlImm Reg.RCX 3
               yield X64.orImmBest Reg.RCX 1
               if i = 0 then
                   yield movMemReg32 Reg.RAX Reg.RCX
               else
                   yield movMemDisp8Reg32 Reg.RAX 4y Reg.RCX
               if i = 0 && widthBytes = 2 then
                   yield X64.shrImm Reg.RDX 8 |]
        |> Array.concat
    else
        // Form up to eight tagged words together, then widen them to slots.
        // (255 << 3) + 1 fits in 16 bits. No constant pool or optional ISA.
        [| yield movqXmmReg Xmm.Xmm0 Reg.RDX
           yield packedReg 0xEFuy Xmm.Xmm1 Xmm.Xmm1 // pxor: zero
           yield packedReg 0x60uy Xmm.Xmm0 Xmm.Xmm1 // punpcklbw: u8 -> u16
           yield shiftWordsLeft Xmm.Xmm0 3uy
           yield packedReg 0x75uy Xmm.Xmm1 Xmm.Xmm1 // pcmpeqw: all -1
           yield packedReg 0xF9uy Xmm.Xmm0 Xmm.Xmm1 // psubw: add one to each lane
           if widthBytes = 8 then
               // Use xmm1 for the upper lanes without destroying xmm0.
               // Each dword is [source word : ffff]; discard its low half.
               yield packedReg 0x69uy Xmm.Xmm1 Xmm.Xmm0 // punpckhwd
               yield [| 0x66uy; 0x0Fuy; 0x72uy; 0xD1uy; 16uy |] // psrld xmm1,16
               yield [| 0xF3uy; 0x0Fuy; 0x7Fuy; 0x48uy; 16uy |] // movdqu [rax+16],xmm1
           yield packedReg 0xEFuy Xmm.Xmm1 Xmm.Xmm1 // zero for u16 -> u32
           yield packedReg 0x61uy Xmm.Xmm0 Xmm.Xmm1 // punpcklwd
           // All slots contain Smis. Unaligned stores must cover exactly
           // the checked range: no GC barrier, no padding written.
           yield [| 0xF3uy; 0x0Fuy; 0x7Fuy; 0x00uy |] |] // movdqu [rax], xmm0
        |> Array.concat

let private encodeLoadTail widthBytes =
    if widthBytes <= 2 then
        [| if widthBytes = 2 then
               yield movReg32MemDisp8 Reg.RCX Reg.RAX 4y
               yield X64.shrImm Reg.RCX 3
               yield X64.shlImm Reg.RCX 8
           yield movReg32Mem Reg.RAX Reg.RAX
           yield X64.shrImm Reg.RAX 3
           if widthBytes = 2 then
               yield orRegReg Reg.RAX Reg.RCX |]
        |> Array.concat
    else
        // Each 16-byte load covers exactly four tagged slots. After removing
        // the Smi tag, signed word packing cannot saturate values 0..255;
        // unsigned byte packing retains zero bytes and every high byte.
        [| yield [| 0xF3uy; 0x0Fuy; 0x6Fuy; 0x00uy |] // movdqu xmm0,[rax]
           yield shiftDwordsRight Xmm.Xmm0 3uy
           if widthBytes = 8 then
               yield [| 0xF3uy; 0x0Fuy; 0x6Fuy; 0x48uy; 16uy |] // movdqu xmm1,[rax+16]
               yield shiftDwordsRight Xmm.Xmm1 3uy
               yield packedReg 0x6Buy Xmm.Xmm0 Xmm.Xmm1 // packssdw
           else
               yield packedReg 0x6Buy Xmm.Xmm0 Xmm.Xmm0
           yield packedReg 0x67uy Xmm.Xmm0 Xmm.Xmm0 // packuswb
           if widthBytes = 8 then
               yield movqRegXmm Reg.RAX Xmm.Xmm0
           else
               yield movdReg32Xmm Reg.RAX Xmm.Xmm0 |]
        |> Array.concat

// Reuse the same immutable instruction bytes from the inline pack and other
// clients; constructing a tail at each access would allocate during codegen.
let private loadTails = [| for width in [| 1; 2; 4; 8 |] -> encodeLoadTail width |]
let private storeTails = [| for width in [| 1; 2; 4; 8 |] -> encodeStoreTail width |]

let internal taggedLoadTail (width: int) : byte[] =
    match width with
    | 1 -> loadTails.[0]
    | 2 -> loadTails.[1]
    | 4 -> loadTails.[2]
    | 8 -> loadTails.[3]
    | _ -> invalidArg (nameof width) "Unsupported tagged Wasm load width"

let internal taggedStoreTail (width: int) : byte[] =
    match width with
    | 1 -> storeTails.[0]
    | 2 -> storeTails.[1]
    | 4 -> storeTails.[2]
    | 8 -> storeTails.[3]
    | _ -> invalidArg (nameof width) "Unsupported tagged Wasm store width"

// Called only after the bounds guard. Reload the backing pointer from the
// instance on each access so memory.grow and imported calls cannot stale it.
let private emitTaggedAddress baseIsI32 ctx instance effective displacement =
    seqList [
        loadAtomTo ctx instance Reg.RAX
        loadAtomTo ctx effective Reg.RCX
        if baseIsI32 then Instr [| 0x89uy; 0xC9uy |] // mov ecx,ecx
        Instr(movRegMemDisp8 Reg.RAX Reg.RAX (int8 displacement))
        Instr(leaRegSib Reg.RAX Reg.RAX Reg.RCX 4)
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
        // RAX, RCX and RDX are scratch registers, not allocatable vreg homes.
        // Keep the value in RDX while instance and effective form the address.
        Some (seqList [
            yield loadAtomTo args.Ctx value Reg.RDX
            yield emitTaggedAddress baseIsI32 args.Ctx instance effective displacement
            yield Instr tail
            // Defined raw integer result if a caller retains it.
            if writeResult then yield Instr(X64.xorRegReg Reg.RAX Reg.RAX)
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
        loadAtomTo ctx memBase Reg.RAX
        loadAtomTo ctx effective Reg.RCX
        if baseIsI32 then Instr [| 0x89uy; 0xC9uy |] // mov ecx,ecx
        Instr(leaRegSib Reg.RAX Reg.RAX Reg.RCX 4)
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
            yield loadAtomTo args.Ctx value Reg.RDX
            yield emitTaggedAddressCached baseIsI32 args.Ctx memBase effective
            yield Instr tail
            if writeResult then yield Instr(X64.xorRegReg Reg.RAX Reg.RAX)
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
            loadAtomTo ctx instance Reg.RDX
            Instr(movRegMemDisp8 Reg.RDX Reg.RDX (int8 displacement))
            loadAtomTo ctx effective Reg.RCX
            if baseIsI32 then Instr [| 0x89uy; 0xC9uy |] // mov ecx,ecx
            Instr(X64.addImmBest Reg.RCX (int32 width))
            Instr [| 0x48uy; 0x3Buy; 0x0Auy |] // cmp rcx,[rdx]
        ])
    | _ -> invalidOp "Invalid shared Wasm bounds-check operands"

let private emitInBoundsShared baseIsI32 (args: InlineEmitArgs) =
    emitInBoundsSharedCompare baseIsI32 args.Ctx args.Args
    |> Option.map (fun compare ->
        seqList [
            compare
            Instr(setbe Reg.RAX)
            Instr [| 0x0Fuy; 0xB6uy; 0xC0uy |]
        ])

let private emitInBoundsSharedBranch baseIsI32 ctx args =
    emitInBoundsSharedCompare baseIsI32 ctx args
    |> Option.map (fun compare -> compare, Js.Asm.BackendInterface.Cond.CFlagsBelowEqual)

let private inBoundsShared baseIsI32 =
    { checkedInline
          (if baseIsI32 then inBoundsBaseSharedBuiltinName else inBoundsSharedBuiltinName)
          (emitInBoundsShared baseIsI32) true with
        EmitBranch = emitInBoundsSharedBranch baseIsI32 }

let private emitSharedMemoryLength (args: InlineEmitArgs) =
    match args.Args with
    | [instance; Lit displacement] when displacement >= -128L && displacement <= 127L ->
        Some (seqList [
            loadAtomTo args.Ctx instance Reg.RAX
            Instr(movRegMemDisp8 Reg.RAX Reg.RAX (int8 displacement))
            Instr(movRegMem Reg.RAX Reg.RAX)
        ])
    | _ -> invalidOp "Invalid shared memory length operands"

let private sharedMemoryLengthInline =
    checkedInline sharedMemoryLengthBuiltinName emitSharedMemoryLength false

let private emitSharedMemoryGrow (args: InlineEmitArgs) =
    match args.Args with
    | [instance; delta; Lit maxPages; Lit displacement]
        when maxPages >= 0L && maxPages <= 65536L && displacement >= -128L && displacement <= 127L ->
        let loopCode = ResizeArray<byte>()
        let retryAt = loopCode.Count
        loopCode.AddRange(X64.movRegReg Reg.RDX Reg.RAX)
        loopCode.AddRange(X64.shrImm Reg.RDX 16)
        loopCode.AddRange [| 0x48uy; 0x03uy; 0x14uy; 0x24uy |] // add rdx, [rsp]
        loopCode.AddRange(X64.cmpImmBest Reg.RDX (int32 maxPages))
        let jaPatch = loopCode.Count
        loopCode.AddRange [| 0x77uy; 0uy |] // ja fail
        loopCode.AddRange(X64.shlImm Reg.RDX 16)
        loopCode.AddRange(lockCmpxchgMemReg 8 Reg.RCX Reg.RDX)
        let jnzDisp = retryAt - (loopCode.Count + 2)
        loopCode.AddRange [| 0x75uy; byte (int8 jnzDisp) |]
        loopCode.AddRange(X64.shrImm Reg.RAX 16)
        let jmpPatch = loopCode.Count
        loopCode.AddRange [| 0xEBuy; 0uy |] // jmp done
        let failAt = loopCode.Count
        loopCode.AddRange(X64.movImm32 Reg.RAX 0xFFFFFFFFu)
        let doneAt = loopCode.Count
        loopCode.AddRange(X64.addImmBest Reg.RSP 8)
        loopCode.[jaPatch + 1] <- byte (int8 (failAt - (jaPatch + 2)))
        loopCode.[jmpPatch + 1] <- byte (int8 (doneAt - (jmpPatch + 2)))
        Some (seqList [
            loadAtomTo args.Ctx delta Reg.RAX
            Instr [| 0x89uy; 0xC0uy |] // mov eax, eax
            Instr(X64.push Reg.RAX)
            loadAtomTo args.Ctx instance Reg.RCX
            Instr(movRegMemDisp8 Reg.RCX Reg.RCX (int8 displacement))
            Instr(movRegMem Reg.RAX Reg.RCX)
            Instr(loopCode.ToArray())
        ])
    | _ -> invalidOp "Invalid shared memory grow operands"

let private sharedMemoryGrowInline =
    checkedInline sharedMemoryGrowBuiltinName emitSharedMemoryGrow false

let private emitAtomicAlignedTest ctx = function
    | [effective; Lit width] when width = 1L || width = 2L || width = 4L || width = 8L ->
        Some (seqList [
            loadAtomTo ctx effective Reg.RAX
            if width > 1L then Instr(andImmBest Reg.RAX (int32 (width - 1L)))
            else Instr(X64.xorRegReg Reg.RAX Reg.RAX)
        ])
    | _ -> invalidOp "Invalid atomic alignment check operands"

let private emitAtomicAligned (args: InlineEmitArgs) =
    emitAtomicAlignedTest args.Ctx args.Args
    |> Option.map (fun test ->
        seqList [
            test
            Instr(sete Reg.RAX)
            Instr [| 0x0Fuy; 0xB6uy; 0xC0uy |]
        ])

let private emitAtomicAlignedBranch ctx args =
    emitAtomicAlignedTest ctx args
    |> Option.map (fun test -> test, Js.Asm.BackendInterface.Cond.CZero Reg.RAX)

let private atomicAlignedInline =
    { checkedInline atomicAlignedBuiltinName emitAtomicAligned true with
        EmitBranch = emitAtomicAlignedBranch }

let private atomicFenceInline =
    { checkedInline atomicFenceBuiltinName (fun _ -> Some(Instr(mfence ()))) false with
        IsInlineOnly = (function [] -> true | _ -> false) }

let private emitZeroExtendRax widthBytes =
    match widthBytes with
    | 1 -> Instr [| 0x0Fuy; 0xB6uy; 0xC0uy |] // movzx eax, al
    | 2 -> Instr [| 0x0Fuy; 0xB7uy; 0xC0uy |] // movzx eax, ax
    | 4 -> Instr [| 0x89uy; 0xC0uy |]         // mov eax, eax
    | _ -> Nil

let private emitLoadPhysToRax widthBytes baseReg =
    match widthBytes with
    | 1 -> Instr(movzxRegMemByte Reg.RAX baseReg)
    | 2 -> Instr(movzxRegMemWord Reg.RAX baseReg)
    | 4 -> Instr(movReg32Mem Reg.RAX baseReg)
    | _ -> Instr(movRegMem Reg.RAX baseReg)

let private atomicLoad widthBytes =
    let emit (args: InlineEmitArgs) =
        match args.Args with
        | [physAddr] ->
            Some (seqList [
                loadAtomTo args.Ctx physAddr Reg.RCX
                emitLoadPhysToRax widthBytes Reg.RCX
            ])
        | _ -> invalidOp "Invalid atomic load operands"
    checkedInline (atomicLoadBuiltinName widthBytes) emit false

let private atomicStore widthBytes =
    let emit writeResult (args: InlineEmitArgs) =
        match args.Args with
        | [physAddr; value] ->
            Some (seqList [
                loadAtomTo args.Ctx physAddr Reg.RCX
                loadAtomTo args.Ctx value Reg.RDX
                Instr(xchgMemReg widthBytes Reg.RCX Reg.RDX)
                if writeResult then Instr(X64.xorRegReg Reg.RAX Reg.RAX)
            ])
        | _ -> invalidOp "Invalid atomic store operands"
    { checkedInline (atomicStoreBuiltinName widthBytes) (emit true) false with
        EmitEffectOnly = emit false }

let private atomicRmw (op: AtomicRmwOp) widthBytes =
    let casLoopBytes opByte =
        let code = ResizeArray<byte>()
        let loopAt = code.Count
        code.AddRange(X64.movRegReg Reg.RDX Reg.RAX)
        code.AddRange [| 0x48uy; opByte; 0x14uy; 0x24uy |] // op rdx, [rsp]
        code.AddRange(lockCmpxchgMemReg widthBytes Reg.RCX Reg.RDX)
        let disp = loopAt - (code.Count + 2)
        code.AddRange [| 0x75uy; byte (int8 disp) |]
        code.AddRange(X64.addImmBest Reg.RSP 8)
        code.ToArray()
    let emit (args: InlineEmitArgs) =
        match args.Args with
        | [physAddr; value] ->
            let body =
                match op with
                | AtomicRmwOp.Xchg ->
                    seqList [
                        Instr(xchgMemReg widthBytes Reg.RCX Reg.RAX)
                        if widthBytes < 4 then emitZeroExtendRax widthBytes
                    ]
                | AtomicRmwOp.Add ->
                    seqList [
                        Instr(lockXaddMemReg widthBytes Reg.RCX Reg.RAX)
                        if widthBytes < 4 then emitZeroExtendRax widthBytes
                    ]
                | AtomicRmwOp.Sub ->
                    seqList [
                        Instr(if widthBytes = 8 then [| 0x48uy; 0xF7uy; 0xD8uy |] else [| 0xF7uy; 0xD8uy |])
                        Instr(lockXaddMemReg widthBytes Reg.RCX Reg.RAX)
                        if widthBytes < 4 then emitZeroExtendRax widthBytes
                    ]
                | AtomicRmwOp.And | AtomicRmwOp.Or | AtomicRmwOp.Xor ->
                    let opByte =
                        match op with
                        | AtomicRmwOp.And -> 0x23uy
                        | AtomicRmwOp.Or -> 0x0Buy
                        | _ -> 0x33uy
                    seqList [
                        Instr(X64.push Reg.RAX)
                        emitLoadPhysToRax widthBytes Reg.RCX
                        Instr(casLoopBytes opByte)
                        if widthBytes < 4 then emitZeroExtendRax widthBytes
                    ]
            Some (seqList [
                loadAtomTo args.Ctx physAddr Reg.RCX
                loadAtomTo args.Ctx value Reg.RAX
                body
            ])
        | _ -> invalidOp "Invalid atomic RMW operands"
    checkedInline (atomicRmwBuiltinName op widthBytes) emit false

let private atomicCmpXchg widthBytes =
    let emit (args: InlineEmitArgs) =
        match args.Args with
        | [physAddr; expected; replacement] ->
            Some (seqList [
                loadAtomTo args.Ctx physAddr Reg.RCX
                loadAtomTo args.Ctx replacement Reg.RDX
                loadAtomTo args.Ctx expected Reg.RAX
                Instr(lockCmpxchgMemReg widthBytes Reg.RCX Reg.RDX)
                emitZeroExtendRax widthBytes
            ])
        | _ -> invalidOp "Invalid atomic cmpxchg operands"
    checkedInline (atomicCmpXchgBuiltinName widthBytes) emit false

let private emitAtomicBridge (args: InlineEmitArgs) =
    match args.Args with
    | [instance; op; physAddr; arg1; arg2; Lit displacement]
        when displacement >= -128L && displacement <= 127L ->
        let saved =
            defaultArg args.CallerSavedRegs [Reg.R8; Reg.R9; Reg.R10; Reg.R11; Reg.RSI; Reg.RDI; Reg.R13]
        Some (seqList [
            yield! saved |> List.map (fun reg -> Instr(X64.push reg))
            yield loadAtomTo args.Ctx arg2 Reg.RAX
            yield Instr(X64.push Reg.RAX)
            yield loadAtomTo args.Ctx arg1 Reg.RAX
            yield Instr(X64.push Reg.RAX)
            yield loadAtomTo args.Ctx physAddr Reg.RAX
            yield Instr(X64.push Reg.RAX)
            yield loadAtomTo args.Ctx op Reg.RAX
            yield Instr(X64.push Reg.RAX)
            yield loadAtomTo args.Ctx instance Reg.RAX
            yield Instr(movRegMemDisp8 Reg.RAX Reg.RAX (int8 displacement))
            if System.OperatingSystem.IsWindows() then
                yield Instr(X64.pop Reg.RCX)
                yield Instr(X64.pop Reg.RDX)
                yield Instr(X64.pop Reg.R8)
                yield Instr(X64.pop Reg.R9)
            else
                yield Instr(X64.pop Reg.RDI)
                yield Instr(X64.pop Reg.RSI)
                yield Instr(X64.pop Reg.RDX)
                yield Instr(X64.pop Reg.RCX)
            // Align RSP to 16 bytes before call while preserving original RSP at [rsp].
            yield Instr(X64.movRegReg Reg.R11 Reg.RSP)
            yield Instr(andImmBest Reg.RSP -16)
            yield Instr(X64.subImmBest Reg.RSP 8)
            yield Instr(X64.push Reg.R11)
            if System.OperatingSystem.IsWindows() then
                yield Instr(X64.subImmBest Reg.RSP 32)
            yield Instr(X64.callReg Reg.RAX)
            if System.OperatingSystem.IsWindows() then
                yield Instr(X64.addImmBest Reg.RSP 32)
            yield Instr(X64.pop Reg.RSP)
            yield! saved |> List.rev |> List.map (fun reg -> Instr(X64.pop reg))
        ])
    | _ -> invalidOp "Invalid atomic bridge operands"

let private atomicBridgeInline =
    checkedInline atomicBridgeBuiltinName emitAtomicBridge false

let private emitBulkBridge (args: InlineEmitArgs) =
    match args.Args with
    | [instance; opAndIdx; dstAndSrc; len; Lit displacement]
        when displacement >= -128L && displacement <= 127L ->
        let saved =
            defaultArg args.CallerSavedRegs [Reg.R8; Reg.R9; Reg.R10; Reg.R11; Reg.RSI; Reg.RDI; Reg.R13]
        Some (seqList [
            yield! saved |> List.map (fun reg -> Instr(X64.push reg))
            yield loadAtomTo args.Ctx len Reg.RAX
            yield Instr(X64.push Reg.RAX)
            yield loadAtomTo args.Ctx dstAndSrc Reg.RAX
            yield Instr(X64.push Reg.RAX)
            yield loadAtomTo args.Ctx opAndIdx Reg.RAX
            yield Instr(X64.push Reg.RAX)
            yield loadAtomTo args.Ctx instance Reg.RAX
            yield Instr(X64.push Reg.RAX)
            yield Instr(movRegMemDisp8 Reg.RAX Reg.RAX (int8 displacement))
            if System.OperatingSystem.IsWindows() then
                yield Instr(X64.pop Reg.RCX)
                yield Instr(X64.pop Reg.RDX)
                yield Instr(X64.pop Reg.R8)
                yield Instr(X64.pop Reg.R9)
            else
                yield Instr(X64.pop Reg.RDI)
                yield Instr(X64.pop Reg.RSI)
                yield Instr(X64.pop Reg.RDX)
                yield Instr(X64.pop Reg.RCX)
            // Align RSP to 16 bytes before call while preserving original RSP at [rsp].
            yield Instr(X64.movRegReg Reg.R11 Reg.RSP)
            yield Instr(andImmBest Reg.RSP -16)
            yield Instr(X64.subImmBest Reg.RSP 8)
            yield Instr(X64.push Reg.R11)
            if System.OperatingSystem.IsWindows() then
                yield Instr(X64.subImmBest Reg.RSP 32)
            yield Instr(X64.callReg Reg.RAX)
            if System.OperatingSystem.IsWindows() then
                yield Instr(X64.addImmBest Reg.RSP 32)
            yield Instr(X64.pop Reg.RSP)
            yield! saved |> List.rev |> List.map (fun reg -> Instr(X64.pop reg))
        ])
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
