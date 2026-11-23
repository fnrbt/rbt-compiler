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

let private encodeStoreTail widthBytes =
    [| for i = widthBytes - 1 downto 0 do
           yield X64.movRegReg Reg.RCX Reg.RDX
           if i <> 0 then yield X64.shrImm Reg.RCX (8 * i)
           yield andImmBest Reg.RCX 255
           yield X64.shlImm Reg.RCX 3
           yield X64.orImmBest Reg.RCX 1
           // Each word is a Smi even when the backing is a JS raw payload:
           // no heap reference is stored, so no GC write barrier is required.
           yield movMemDisp8Reg32 Reg.RAX (sbyte (4 * i)) Reg.RCX |]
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
        // Load both inputs exactly once; RDX retains all 64 value bits while
        // RAX holds the raw address and RCX is the per-byte scratch register.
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
