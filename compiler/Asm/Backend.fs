/// Backend implementations for multiarch support
module Js.Asm.Backend

open Js.Asm.Encoding
open Js.Asm.BackendInterface

// ============================================================================
// X64 Backend
// ============================================================================

type X64Backend() =
    interface IBackend with
        member _.Name = "x86-64"

        member _.EncodeCondTest cond =
            let bytes = ResizeArray<byte>()
            match cond with
            | CZero r | CNotZero r ->
                // test r, r
                let rexByte = rex 1 (Reg.rexBit r) 0 (Reg.rexBit r)
                bytes.Add(rexByte)
                bytes.Add(0x85uy)
                bytes.Add(modrm 0b11 (Reg.low3 r) (Reg.low3 r))
            | CEqual(a, b) | CNotEqual(a, b) | CLess(a, b) | CGreater(a, b) | CBelow(a, b) | CAbove(a, b) ->
                // cmp a, b
                bytes.AddRange(X64.cmpRegReg a b)
            | CEqual32(a, b)
            | CNotEqual32(a, b)
            | CLess32(a, b)
            | CGreater32(a, b)
            | CBelow32(a, b)
            | CAbove32(a, b) ->
                // cmp r32, r32
                bytes.AddRange(X64.cmpRegReg32 a b)
            | CEqualImm32(r, imm)
            | CNotEqualImm32(r, imm)
            | CLessImm32(r, imm)
            | CGreaterImm32(r, imm)
            | CBelowImm32(r, imm)
            | CAboveImm32(r, imm) ->
                bytes.AddRange(X64.cmpImmBest r imm)
            bytes.ToArray()

        member _.EncodeJccRel32 cond offset =
            let bytes = ResizeArray<byte>()
            bytes.Add(0x0Fuy)
            let condOpcode =
                match cond with
                | CZero _ -> 0x84uy      // jz
                | CNotZero _ -> 0x85uy   // jnz
                | CEqual _ -> 0x84uy     // je
                | CNotEqual _ -> 0x85uy  // jne
                | CLess _ -> 0x8Cuy      // jl (signed)
                | CGreater _ -> 0x8Fuy   // jg (signed)
                | CBelow _ -> 0x82uy     // jb (unsigned)
                | CAbove _ -> 0x87uy     // ja (unsigned)
                | CEqual32 _ -> 0x84uy
                | CNotEqual32 _ -> 0x85uy
                | CLess32 _ -> 0x8Cuy
                | CGreater32 _ -> 0x8Fuy
                | CBelow32 _ -> 0x82uy
                | CAbove32 _ -> 0x87uy
                | CEqualImm32 _ -> 0x84uy
                | CNotEqualImm32 _ -> 0x85uy
                | CLessImm32 _ -> 0x8Cuy
                | CGreaterImm32 _ -> 0x8Fuy
                | CBelowImm32 _ -> 0x82uy
                | CAboveImm32 _ -> 0x87uy
            bytes.Add(condOpcode)
            bytes.Add(byte offset)
            bytes.Add(byte (offset >>> 8))
            bytes.Add(byte (offset >>> 16))
            bytes.Add(byte (offset >>> 24))
            bytes.ToArray()

        member _.EncodeJccRel8 cond offset =
            let condOpcode =
                match cond with
                | CZero _ -> 0x74uy
                | CNotZero _ -> 0x75uy
                | CEqual _ -> 0x74uy
                | CNotEqual _ -> 0x75uy
                | CLess _ -> 0x7Cuy
                | CGreater _ -> 0x7Fuy
                | CBelow _ -> 0x72uy
                | CAbove _ -> 0x77uy
                | CEqual32 _ -> 0x74uy
                | CNotEqual32 _ -> 0x75uy
                | CLess32 _ -> 0x7Cuy
                | CGreater32 _ -> 0x7Fuy
                | CBelow32 _ -> 0x72uy
                | CAbove32 _ -> 0x77uy
                | CEqualImm32 _ -> 0x74uy
                | CNotEqualImm32 _ -> 0x75uy
                | CLessImm32 _ -> 0x7Cuy
                | CGreaterImm32 _ -> 0x7Fuy
                | CBelowImm32 _ -> 0x72uy
                | CAboveImm32 _ -> 0x77uy
            [| condOpcode; byte offset |]

        member _.EncodeJmpRel32 offset =
            X64.jmpRel32 offset

        member _.EncodeJmpRel8 offset =
            X64.jmpRel8 offset

        member _.EncodeRet() =
            X64.ret()

        member _.JccRel32Size = 6  // 0F 8x xx xx xx xx
        member _.JccRel8Size = 2   // 7x xx
        member _.JmpRel32Size = 5  // E9 xx xx xx xx
        member _.JmpRel8Size = 2   // EB xx

// ============================================================================
// ARM64 Backend (Stub)
// ============================================================================

type ARM64Backend() =
    interface IBackend with
        member _.Name = "ARM64"

        member _.EncodeCondTest cond =
            failwith "ARM64 backend not implemented"

        member _.EncodeJccRel32 cond offset =
            failwith "ARM64 backend not implemented"

        member _.EncodeJccRel8 cond offset =
            failwith "ARM64 backend not implemented"

        member _.EncodeJmpRel32 offset =
            failwith "ARM64 backend not implemented"

        member _.EncodeJmpRel8 offset =
            failwith "ARM64 backend not implemented"

        member _.EncodeRet() =
            [| 0xC0uy; 0x03uy; 0x5Fuy; 0xD6uy |]  // ret

        member _.JccRel32Size = 8  // B.cond (4 bytes) + placeholder
        member _.JccRel8Size = 8
        member _.JmpRel32Size = 4  // B (4 bytes)
        member _.JmpRel8Size = 4

// ============================================================================
// Backend Selection
// ============================================================================

/// Get default backend for current platform
let getDefaultBackend() : IBackend =
    // For now, always use x64
    // TODO: Detect platform and return appropriate backend
    X64Backend() :> IBackend

/// Get backend by name
let getBackend (name: string) : IBackend =
    match name.ToLowerInvariant() with
    | "x64" | "x86-64" | "amd64" -> X64Backend() :> IBackend
    | "arm64" | "aarch64" -> ARM64Backend() :> IBackend
    | _ -> failwithf "Unknown backend: %s" name
