/// Checked exported Wasm memory uses one 32-bit Smi slot per logical byte.
/// The no-GC pack primops assemble stores and loads after WasmToIR emits the
/// checked-address guard and byte-address scaling.
module WasmEngine.WasmPack

open Js.IR
open Js.IR.BuiltinMetadata
open Js.IR.LowCodeGen
open Js.Asm.Encoding
open Js.Asm.StructuredAsm
open Js.Asm.X64Codec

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

let private packedShift opcode (dst: Xmm) (bits: byte) =
    [| 0x66uy; 0x0Fuy; 0x72uy; modrm 0b11 opcode (int dst); bits |]

let private encodeStoreTail widthBytes =
    if widthBytes = 1 then
        [| X64.movzxRegByte Reg.RCX Reg.RDX // movzx rcx, dl
           X64.shlImm Reg.RCX 3             // shl rcx, 3
           X64.orImmBest Reg.RCX 1          // or rcx, 1 (Smi tag)
           movMemDisp8Reg32 Reg.RAX 0y Reg.RCX |] // mov dword [rax], ecx
        |> Array.concat
    else
        [| for chunk = 0 to (widthBytes + 3) / 4 - 1 do
               // The low four bytes become four zero-extended dwords. For
               // width 2, only the low two resulting dwords are written.
               yield movdXmmReg32 Xmm.Xmm0 Reg.RDX        // movd xmm0, edx
               yield packedReg 0xEFuy Xmm.Xmm1 Xmm.Xmm1 // pxor xmm1, xmm1
               yield packedReg 0x60uy Xmm.Xmm0 Xmm.Xmm1 // punpcklbw xmm0, xmm1
               yield packedReg 0x61uy Xmm.Xmm0 Xmm.Xmm1 // punpcklwd xmm0, xmm1
               yield packedShift 6 Xmm.Xmm0 3uy         // pslld xmm0, 3
               yield packedReg 0x76uy Xmm.Xmm1 Xmm.Xmm1 // pcmpeqd xmm1, xmm1
               yield packedShift 2 Xmm.Xmm1 31uy        // psrld xmm1, 31: four 1s
               yield packedReg 0xEBuy Xmm.Xmm0 Xmm.Xmm1 // por xmm0, xmm1: Smi tags
               // All written words are Smis, so no GC write barrier is needed.
               if widthBytes = 2 then
                   yield [| 0x66uy; 0x0Fuy; 0xD6uy; modrm 0b01 0 (int Reg.RAX); 0uy |]
                   // movq qword [rax], xmm0: exactly two logical bytes
               else
                   yield [| 0xF3uy; 0x0Fuy; 0x7Fuy; modrm 0b01 0 (int Reg.RAX); byte (16 * chunk) |]
                   // movdqu [rax + 16*chunk], xmm0: exactly four logical bytes
               if chunk = 0 && widthBytes = 8 then
                   yield X64.shrImm Reg.RDX 32 // next four bytes, value no longer needed |]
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

let private emitLoad (tail: byte[]) (args: InlineEmitArgs) =
    match args.Args with
    | [address] ->
        Some (seqList [
            loadAtomTo args.Ctx address Reg.RAX
            Instr tail
        ])
    | _ -> None

let private emitStore (tail: byte[]) writeResult (args: InlineEmitArgs) =
    match args.Args with
    | [address; value] ->
        // RAX, RCX and RDX are scratch registers, not allocatable vreg homes.
        // Load both inputs once: RAX holds the raw address, RDX the value;
        // RCX is scratch for width 1, and xmm0/xmm1 for wider stores.
        Some (seqList [
            yield loadAtomTo args.Ctx value Reg.RDX
            yield loadAtomTo args.Ctx address Reg.RAX
            yield Instr tail
            // Defined raw integer result if a caller retains it.
            if writeResult then yield Instr(X64.xorRegReg Reg.RAX Reg.RAX)
        ])
    | _ -> None

let private store widthBytes : InlineBuiltin =
    let tail = encodeStoreTail widthBytes
    { Name = storeBuiltinName widthBytes
      IsPrefix = false
      Emit = emitStore tail true
      EmitEffectOnly = emitStore tail false
      IsInlineOnly = (function [_; _] -> true | _ -> false)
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
      IsInlineOnly = (function [_] -> true | _ -> false)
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
            [ for widthBytes in [ 1; 2; 4; 8 ] do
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
            [ for widthBytes in [ 1; 2; 4; 8 ] do
                yield store widthBytes
                yield load widthBytes ] }

let install () = Backend.install pack
