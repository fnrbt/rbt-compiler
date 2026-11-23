/// Bounded, direct x64 baseline emitter for validated Wasm.
///
/// This is deliberately a small, self-contained cut: it admits only straight
/// line (i32,i32)->i32 exports built from constants, the two parameters and
/// wrapping 32-bit arithmetic/bitwise/shift instructions. Anything else is
/// rejected by name; there is no lowering through IR, CPS or the optimizing
/// code generator, and no fallback to those tiers.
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
// Admission
// ============================================================================

let private admittedBinary = function
    | I32Add | I32Sub | I32Mul
    | I32And | I32Or | I32Xor
    | I32Shl | I32ShrS | I32ShrU -> true
    | _ -> false

/// Validate the shape once and return the maximum operand-stack depth.
/// This is an admission check, not a second validator: the binary has already
/// been type-checked by WasmEngine.Validation.
let private checkBody (body: Instr list) =
    let mutable depth = 0
    let mutable maximum = 0
    for instruction in body do
        match instruction with
        | Nop -> ()
        | I32Const _ -> depth <- depth + 1
        | LocalGet index when index = 0 || index = 1 -> depth <- depth + 1
        | LocalGet index -> reject (sprintf "local.get %d is not admitted (only parameters 0 and 1)" index)
        | instruction when admittedBinary instruction ->
            if depth < 2 then reject "operand stack underflow in admitted baseline body"
            depth <- depth - 1
        | instruction -> reject (sprintf "instruction %A is not admitted by the baseline emitter" instruction)
        if depth > maximum then maximum <- depth
    if depth <> 1 then reject (sprintf "body leaves %d operand values, expected exactly 1" depth)
    maximum

// ============================================================================
// Emission
// ============================================================================

let private contextRegister () =
    // Managed -> native boundary, not our internal convention.
    if OperatingSystem.IsWindows() then Reg.RCX else Reg.RDI

let private slot (index: int) = int32 (-16 - 8 * index)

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

let private emitBody (chunk: Chunk) (body: Instr list) =
    let mutable depth = 0
    let storeTop () =
        chunk.Emit(movMemDisp32Reg32 Reg.RBP (slot depth) Reg.RAX)
        depth <- depth + 1
    for instruction in body do
        match instruction with
        | Nop -> ()
        | I32Const value ->
            chunk.Emit(X64.movImm32 Reg.RAX (uint32 value))
            storeTop ()
        | LocalGet index ->
            // Raw parameter slots of the checked internal call shape.
            chunk.Emit(movReg32MemDisp8 Reg.RAX Reg.RBP (int8 (40 + 8 * index)))
            storeTop ()
        | I32Add | I32Sub | I32Mul | I32And | I32Or | I32Xor
        | I32Shl | I32ShrS | I32ShrU ->
            chunk.Emit(movRegMemDisp32 Reg.RCX Reg.RBP (slot (depth - 1)))
            chunk.Emit(movRegMemDisp32 Reg.RAX Reg.RBP (slot (depth - 2)))
            match instruction with
            | I32Add -> chunk.Emit(X64.addRegReg32 Reg.RAX Reg.RCX)
            | I32Sub -> chunk.Emit(subRegReg32 Reg.RAX Reg.RCX)
            | I32Mul -> chunk.Emit(imulRegReg32 Reg.RAX Reg.RCX)
            | I32And -> chunk.Emit(andRegReg32 Reg.RAX Reg.RCX)
            | I32Or -> chunk.Emit(orRegReg32 Reg.RAX Reg.RCX)
            | I32Xor -> chunk.Emit(xorRegReg32 Reg.RAX Reg.RCX)
            | I32Shl -> chunk.Emit(shlRegCl32 Reg.RAX)
            | I32ShrS -> chunk.Emit(sarRegCl32 Reg.RAX)
            | I32ShrU -> chunk.Emit(shrRegCl32 Reg.RAX)
            | _ -> failwith "unreachable"
            depth <- depth - 1
            chunk.Emit(movMemDisp32Reg32 Reg.RBP (slot (depth - 1)) Reg.RAX)
        | instruction -> reject (sprintf "instruction %A is not admitted by the baseline emitter" instruction)

/// Host entry: a thin adapter over the checked internal calling convention.
/// It reads the instance, logical depth and parameters from the invocation
/// context and transfers to the same `body` entry published in the descriptor
/// table. It owns no arithmetic and no guard of its own.
let private emitHostEntry (chunk: Chunk) =
    let context = contextRegister ()
    chunk.Emit(X64.push Reg.RBX)
    chunk.Emit(X64.movRegReg Reg.RBX context)
    chunk.Emit(movRegMemDisp8 Reg.R9 Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.ArgsOffset))
    chunk.Emit(movReg32MemDisp8 Reg.RAX Reg.R9 8y)
    chunk.Emit(movReg32MemDisp8 Reg.RCX Reg.R9 16y)
    chunk.Emit(movRegMemDisp8 Reg.R8 Reg.RBX (int8 WasmEngine.ToIR.InstanceLayout.DepthOffset))
    // Reverse order: unused entry address, instance, depth, parameter 0, 1.
    chunk.Emit(X64.push Reg.RCX)
    chunk.Emit(X64.push Reg.RAX)
    chunk.Emit(X64.push Reg.R8)
    chunk.Emit(X64.push Reg.RBX)
    chunk.Emit(pushImm8 0y)
    chunk.Jump(X64.callRel32 0, "body")
    chunk.Emit(X64.addImm32 Reg.RSP 40)
    chunk.Emit(X64.pop Reg.RBX)
    chunk.Emit(X64.ret ())

let private emitFunction (maxFrameBytes: int) (charge: int) (body: Instr list) : byte[] * int * int =
    let maximumDepth = checkBody body
    let frameBytes = ((maximumDepth * 8 + 15) / 16) * 16
    if frameBytes > maxFrameBytes then
        reject (sprintf "native frame of %d bytes exceeds the %d byte limit" frameBytes maxFrameBytes)
    let chunk = Chunk()
    // One real body, under the checked internal convention. The host entry and
    // (when they ship) link/table callers all reach this same code.
    chunk.Label "body"
    emitBodyPrologue chunk frameBytes
    emitEntryGuard chunk charge
    emitBody chunk body
    chunk.Emit(movRegMemDisp32 Reg.RAX Reg.RBP (slot 0))
    emitEpilogue chunk
    chunk.Label "main"
    emitHostEntry chunk
    emitTrap chunk "trapDepth" WasmEngine.ToIR.TrapReason.CallDepth
    emitTrap chunk "trapFuel" WasmEngine.ToIR.TrapReason.FuelExhausted
    let labels, bytes = chunk.Finish()
    if not (labels.ContainsKey "main") || not (labels.ContainsKey "body") then
        reject "baseline entry labels were not emitted"
    bytes, labels.["body"], labels.["main"]

// ============================================================================
// Module admission
// ============================================================================

/// Compile every defined function as one checked unit. The returned tuples are
/// (native bytes, body entry offset, host entry offset), matching the CPS chunk
/// shape consumed by CompiledModule.
let compileValidated (validated: ValidatedModule) (maxFrameBytes: int) (maxEmittedBytes: int) =
    if isNull (box validated) then nullArg (nameof validated)
    let module' = WasmEngine.Validation.moduleAst validated
    if not module'.Imports.IsEmpty then reject "function imports are not admitted by the baseline emitter"
    if not module'.Tables.IsEmpty || not module'.Elements.IsEmpty then
        reject "tables and element segments are not admitted by the baseline emitter"
    let signatures = validated.CallableSignatures
    let charges = WasmEngine.Validation.functionCharges validated
    let code = module'.Code
    let types = List.toArray module'.Types
    let count = code.Length
    if signatures.Length <> count then
        reject "baseline unit count does not match defined function count"
    let chunks = Array.zeroCreate<struct (byte[] * int * int)> count
    let mutable total = 0
    let mutable index = 0
    for func in code do
        let signature = types.[func.TypeIdx]
        if signature.Params <> [I32; I32] || signature.Results <> [I32] then
            reject (sprintf "function %d must have type (i32,i32)->i32" index)
        if not func.Locals.IsEmpty then reject (sprintf "function %d declares locals" index)
        let callable = signatures.[index]
        if callable.Arity <> 2 || callable.F64ParameterMask <> 0 || callable.I64ParameterMask <> 0
           || callable.Result <> ValueSome I32 then
            reject (sprintf "function %d is not an exported two-i32-argument integer function" index)
        let charge = charges.[index]
        if charge <= 0 then reject (sprintf "function %d has no entry charge" index)
        let bytes, body, main = emitFunction maxFrameBytes charge func.Body
        total <- total + bytes.Length
        if total > maxEmittedBytes then
            reject (sprintf "native code exceeds the %d byte limit" maxEmittedBytes)
        chunks.[index] <- struct (bytes, body, main)
        index <- index + 1
    chunks, total
