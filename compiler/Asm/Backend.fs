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
            | CEqual(a, b) | CNotEqual(a, b) | CLess(a, b) | CGreater(a, b) | CBelow(a, b) ->
                // cmp a, b
                bytes.AddRange(X64.cmpRegReg a b)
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
            bytes.Add(condOpcode)
            bytes.Add(byte offset)
            bytes.Add(byte (offset >>> 8))
            bytes.Add(byte (offset >>> 16))
            bytes.Add(byte (offset >>> 24))
            bytes.ToArray()

        member _.EncodeJmpRel32 offset =
            X64.jmpRel32 offset

        member _.EncodeRet() =
            X64.ret()

        member _.JccRel32Size = 6  // 0F 8x xx xx xx xx
        member _.JmpRel32Size = 5  // E9 xx xx xx xx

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

        member _.EncodeJmpRel32 offset =
            failwith "ARM64 backend not implemented"

        member _.EncodeRet() =
            [| 0xC0uy; 0x03uy; 0x5Fuy; 0xD6uy |]  // ret

        member _.JccRel32Size = 8  // B.cond (4 bytes) + placeholder
        member _.JmpRel32Size = 4  // B (4 bytes)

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
