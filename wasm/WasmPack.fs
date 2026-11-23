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

let effectiveBuiltinName = "wasm_checked_effective"
let inBoundsBuiltinName = "wasm_checked_in_bounds"
let addressBuiltinName = "wasm_checked_address"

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
let private emitInBoundsCompare ctx = function
    | [instance; effective; Lit width; Lit displacement]
        when (width = 1L || width = 2L || width = 4L || width = 8L)
             && displacement >= -128L && displacement <= 127L ->
        Some (seqList [
            loadAtomTo ctx instance Reg.RDX
            loadAtomTo ctx effective Reg.RCX
            Instr(X64.addImmBest Reg.RCX (int32 width))
            Instr [| 0x48uy; 0x3Buy; modrm 0b01 (int Reg.RCX) (int Reg.RDX)
                     byte (int8 displacement) |] // cmp rcx,[rdx+disp8]
        ])
    | _ -> invalidOp "Invalid Wasm bounds-check operands"

let private emitInBounds (args: InlineEmitArgs) =
    emitInBoundsCompare args.Ctx args.Args
    |> Option.map (fun compare ->
        seqList [
            compare
            Instr(setbe Reg.RAX)
            Instr [| 0x0Fuy; 0xB6uy; 0xC0uy |] // movzx eax,al
        ])

let private emitInBoundsBranch ctx args =
    emitInBoundsCompare ctx args
    |> Option.map (fun compare -> compare, Js.Asm.BackendInterface.Cond.CFlagsBelowEqual)

// Called only on the success arm. Reload the backing pointer after the guard;
// LEA uses the fixed physical slot scale without shifts or another ADD.
let private emitAddress (args: InlineEmitArgs) =
    match args.Args with
    | [instance; effective; Lit displacement; Lit scale]
        when displacement >= -128L && displacement <= 127L && (scale = 1L || scale = 4L) ->
        Some (seqList [
            loadAtomTo args.Ctx instance Reg.RDX
            loadAtomTo args.Ctx effective Reg.RAX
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

let private inBounds =
    { checkedInline inBoundsBuiltinName emitInBounds true with
        EmitBranch = emitInBoundsBranch }

let private address =
    checkedInline addressBuiltinName emitAddress false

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

// SSE2 is always available on x64. The XMM registers are scratch, just like
// RAX/RCX/RDX in the inline emitter; no live vreg resides in either XMM lane.
let private packedReg opcode (dst: Xmm) (src: Xmm) =
    [| 0x66uy; 0x0Fuy; opcode; modrm 0b11 (int dst) (int src) |]

let private shiftWordsLeft (dst: Xmm) (bits: byte) =
    [| 0x66uy; 0x0Fuy; 0x71uy; modrm 0b11 6 (int dst); bits |]

let private encodeStoreTail widthBytes =
    if widthBytes = 1 then
        [| [| 0x0Fuy; 0xB6uy; 0xCAuy |]    // movzx ecx, dl
           X64.shlImm Reg.RCX 3             // shl rcx, 3
           X64.orImmBest Reg.RCX 1          // or rcx, 1 (Smi tag)
           movMemDisp8Reg32 Reg.RAX 0y Reg.RCX |] // mov dword [rax], ecx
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
           if widthBytes = 2 then
               yield [| 0x66uy; 0x0Fuy; 0xD6uy; 0x00uy |] // movq [rax], xmm0
           else
               yield [| 0xF3uy; 0x0Fuy; 0x7Fuy; 0x00uy |] |] // movdqu [rax], xmm0
        |> Array.concat

let private encodeLoadTail widthBytes =
    [| yield movReg32MemDisp8 Reg.RDX Reg.RAX 0y
       yield X64.shrImm Reg.RDX 3
       for i = 1 to widthBytes - 1 do
           yield movReg32MemDisp8 Reg.RCX Reg.RAX (sbyte (4 * i))
           yield X64.shrImm Reg.RCX 3
           yield X64.shlImm Reg.RCX (8 * i)
           yield orRegReg Reg.RDX Reg.RCX
       yield X64.movRegReg Reg.RAX Reg.RDX |]
    |> Array.concat

// Called only after the bounds guard. Reload the backing pointer from the
// instance on each access so memory.grow and imported calls cannot stale it.
let private emitTaggedAddress ctx instance effective displacement =
    seqList [
        loadAtomTo ctx instance Reg.RAX
        loadAtomTo ctx effective Reg.RCX
        Instr(movRegMemDisp8 Reg.RAX Reg.RAX (int8 displacement))
        Instr(leaRegSib Reg.RAX Reg.RAX Reg.RCX 4)
    ]

let private emitLoad (tail: byte[]) (args: InlineEmitArgs) =
    match args.Args with
    | [instance; effective; Lit displacement] when displacement >= -128L && displacement <= 127L ->
        Some (seqList [
            emitTaggedAddress args.Ctx instance effective displacement
            Instr tail
        ])
    | _ -> invalidOp "Invalid tagged Wasm load operands"

let private emitStore (tail: byte[]) writeResult (args: InlineEmitArgs) =
    match args.Args with
    | [instance; effective; Lit displacement; value] when displacement >= -128L && displacement <= 127L ->
        // RAX, RCX and RDX are scratch registers, not allocatable vreg homes.
        // Keep the value in RDX while instance and effective form the address.
        Some (seqList [
            yield loadAtomTo args.Ctx value Reg.RDX
            yield emitTaggedAddress args.Ctx instance effective displacement
            yield Instr tail
            // Defined raw integer result if a caller retains it.
            if writeResult then yield Instr(X64.xorRegReg Reg.RAX Reg.RAX)
        ])
    | _ -> invalidOp "Invalid tagged Wasm store operands"

let private store widthBytes : InlineBuiltin =
    let tail = encodeStoreTail widthBytes
    { Name = storeBuiltinName widthBytes
      IsPrefix = false
      Emit = emitStore tail true
      EmitEffectOnly = emitStore tail false
      EmitBranch = (fun _ _ -> None)
      IsInlineOnly = (function [_; _; Lit _; _] -> true | _ -> false)
      ReturnsScalarBool = false
      AsciiPredicate = None
      StringLitPredicate = None
      NeverSafepoints = true
      Allocates = false
      CallSafepoint = (fun _ _ -> Some false) }

let private load widthBytes : InlineBuiltin =
    let tail = encodeLoadTail widthBytes
    { Name = loadBuiltinName widthBytes
      IsPrefix = false
      Emit = emitLoad tail
      EmitEffectOnly = emitLoad tail
      EmitBranch = (fun _ _ -> None)
      IsInlineOnly = (function [_; _; Lit _] -> true | _ -> false)
      ReturnsScalarBool = false
      AsciiPredicate = None
      StringLitPredicate = None
      NeverSafepoints = true
      Allocates = false
      CallSafepoint = (fun _ _ -> Some false) }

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
              yield inBoundsBuiltinName,
                    { packBuiltinFactsOf SemanticDomains.WasmSemantics with
                        Result = ResultIsNonRoot }
              yield addressBuiltinName,
                    { packBuiltinFactsOf SemanticDomains.WasmSemantics with
                        Result = ResultIsRawAddress }
              for widthBytes in [ 1; 2; 4; 8 ] do
                yield storeBuiltinName widthBytes,
                      { packBuiltinFactsOf SemanticDomains.WasmSemantics with
                          Result = ResultIsNonRoot
                          DummyResult = true
                          DirectInlineEffect = true }
                // A load depends on mutable memory. Keep CSE and direct-inline
                // effect flags false so writes, imports and growth remain ordered.
                yield loadBuiltinName widthBytes,
                      { packBuiltinFactsOf SemanticDomains.WasmSemantics with
                          Result = ResultIsNonRoot } ]
        InlineBuiltins =
            [ yield effective
              yield inBounds
              yield address
              for widthBytes in [ 1; 2; 4; 8 ] do
                yield store widthBytes
                yield load widthBytes ] }

let install () = Backend.install pack
