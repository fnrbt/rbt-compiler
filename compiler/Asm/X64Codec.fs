/// Full x64 instruction codec using typed BinStruct
module Js.Asm.X64Codec

open Js.BinStruct.Codec
open Js.BinStruct.TypedCodec
open Js.Asm.Encoding

// ============================================================================
// MOV instructions
// ============================================================================

/// MOV r64, imm64 (movabs)
[<Format("mov r64, imm64")>]
type MovRegImm64 = {
    [<Virtual>] Dst: uint64
    [<Bits(8)>] Rex: uint64
    [<Bits(8)>] OpcodeReg: uint64
    [<BytesLE(8)>] Imm: uint64
}
with
    static member Encode = [
        // REX = 0x48 | (dst >= 8 ? 1 : 0)
        compute <@ fun v -> v.Rex @> <@ fun v -> 0x48UL ||| (v.Dst >>> 3) @>
        // Opcode+reg = 0xB8 | (dst & 7)
        compute <@ fun v -> v.OpcodeReg @> <@ fun v -> 0xB8UL ||| (v.Dst &&& 7UL) @>
    ]
    static member Decode = [
        compute <@ fun v -> v.Dst @> <@ fun v -> ((v.Rex &&& 1UL) <<< 3) ||| (v.OpcodeReg &&& 7UL) @>
    ]

/// MOV r32, imm32 (zero-extends to r64)
[<Format("mov r32, imm32")>]
type MovRegImm32 = {
    [<Virtual>] Dst: uint64
    [<Bits(1)>] Rex: uint64  // optional REX prefix bit (only if reg >= 8)
    [<Bits(5); Lit(0b10111UL)>] Opcode: uint64
    [<Bits(3)>] Reg: uint64
    [<BytesLE(4)>] Imm: uint64
}
with
    static member Encode = [
        compute <@ fun v -> v.Rex @> <@ fun v -> if v.Dst >= 8UL then 1UL else 0UL @>
        compute <@ fun v -> v.Reg @> <@ fun v -> v.Dst &&& 7UL @>
    ]
    static member Decode = [
        compute <@ fun v -> v.Dst @> <@ fun v -> (v.Rex <<< 3) ||| v.Reg @>
    ]

/// MOV r64, r64
[<Format("mov r64, r64")>]
type MovRegReg = {
    [<Virtual>] Dst: uint64
    [<Virtual>] Src: uint64
    [<Bits(4); Lit(0b0100UL)>] RexPfx: uint64
    [<Bits(1); Lit(1UL)>] RexW: uint64
    [<Bits(1)>] RexR: uint64
    [<Bits(1); Lit(0UL)>] RexX: uint64
    [<Bits(1)>] RexB: uint64
    [<Bits(8); Lit(0x89UL)>] Opcode: uint64
    [<Bits(2); Lit(0b11UL)>] Mod: uint64
    [<Bits(3)>] Reg: uint64
    [<Bits(3)>] Rm: uint64
}
with
    static member Encode = [
        compute <@ fun v -> v.RexR @> <@ fun v -> v.Src >>> 3 @>
        compute <@ fun v -> v.RexB @> <@ fun v -> v.Dst >>> 3 @>
        compute <@ fun v -> v.Reg @> <@ fun v -> v.Src &&& 7UL @>
        compute <@ fun v -> v.Rm @> <@ fun v -> v.Dst &&& 7UL @>
    ]
    static member Decode = [
        compute <@ fun v -> v.Src @> <@ fun v -> (v.RexR <<< 3) ||| v.Reg @>
        compute <@ fun v -> v.Dst @> <@ fun v -> (v.RexB <<< 3) ||| v.Rm @>
    ]

/// MOV r64, [r64 + disp8]
[<Format("mov r64, [r64+disp8]")>]
type MovRegMemDisp8 = {
    [<Virtual>] Dst: uint64
    [<Virtual>] Src: uint64
    [<Bits(4); Lit(0b0100UL)>] RexPfx: uint64
    [<Bits(1); Lit(1UL)>] RexW: uint64
    [<Bits(1)>] RexR: uint64
    [<Bits(1); Lit(0UL)>] RexX: uint64
    [<Bits(1)>] RexB: uint64
    [<Bits(8); Lit(0x8BUL)>] Opcode: uint64
    [<Bits(2); Lit(0b01UL)>] Mod: uint64
    [<Bits(3)>] Reg: uint64
    [<Bits(3)>] Rm: uint64
    [<BytesLE(1)>] Disp: uint64
}
with
    static member Encode = [
        compute <@ fun v -> v.RexR @> <@ fun v -> v.Dst >>> 3 @>
        compute <@ fun v -> v.RexB @> <@ fun v -> v.Src >>> 3 @>
        compute <@ fun v -> v.Reg @> <@ fun v -> v.Dst &&& 7UL @>
        compute <@ fun v -> v.Rm @> <@ fun v -> v.Src &&& 7UL @>
    ]
    static member Decode = [
        compute <@ fun v -> v.Dst @> <@ fun v -> (v.RexR <<< 3) ||| v.Reg @>
        compute <@ fun v -> v.Src @> <@ fun v -> (v.RexB <<< 3) ||| v.Rm @>
    ]

/// MOV r64, [r64 + disp32]
[<Format("mov r64, [r64+disp32]")>]
type MovRegMemDisp32 = {
    [<Virtual>] Dst: uint64
    [<Virtual>] Src: uint64
    [<Bits(4); Lit(0b0100UL)>] RexPfx: uint64
    [<Bits(1); Lit(1UL)>] RexW: uint64
    [<Bits(1)>] RexR: uint64
    [<Bits(1); Lit(0UL)>] RexX: uint64
    [<Bits(1)>] RexB: uint64
    [<Bits(8); Lit(0x8BUL)>] Opcode: uint64
    [<Bits(2); Lit(0b10UL)>] Mod: uint64
    [<Bits(3)>] Reg: uint64
    [<Bits(3)>] Rm: uint64
    [<BytesLE(4)>] Disp: uint64
}
with
    static member Encode = [
        compute <@ fun v -> v.RexR @> <@ fun v -> v.Dst >>> 3 @>
        compute <@ fun v -> v.RexB @> <@ fun v -> v.Src >>> 3 @>
        compute <@ fun v -> v.Reg @> <@ fun v -> v.Dst &&& 7UL @>
        compute <@ fun v -> v.Rm @> <@ fun v -> v.Src &&& 7UL @>
    ]
    static member Decode = [
        compute <@ fun v -> v.Dst @> <@ fun v -> (v.RexR <<< 3) ||| v.Reg @>
        compute <@ fun v -> v.Src @> <@ fun v -> (v.RexB <<< 3) ||| v.Rm @>
    ]

/// MOV [r64 + disp8], r64
[<Format("mov [r64+disp8], r64")>]
type MovMemDisp8Reg = {
    [<Virtual>] Dst: uint64
    [<Virtual>] Src: uint64
    [<Bits(4); Lit(0b0100UL)>] RexPfx: uint64
    [<Bits(1); Lit(1UL)>] RexW: uint64
    [<Bits(1)>] RexR: uint64
    [<Bits(1); Lit(0UL)>] RexX: uint64
    [<Bits(1)>] RexB: uint64
    [<Bits(8); Lit(0x89UL)>] Opcode: uint64
    [<Bits(2); Lit(0b01UL)>] Mod: uint64
    [<Bits(3)>] Reg: uint64
    [<Bits(3)>] Rm: uint64
    [<BytesLE(1)>] Disp: uint64
}
with
    static member Encode = [
        compute <@ fun v -> v.RexR @> <@ fun v -> v.Src >>> 3 @>
        compute <@ fun v -> v.RexB @> <@ fun v -> v.Dst >>> 3 @>
        compute <@ fun v -> v.Reg @> <@ fun v -> v.Src &&& 7UL @>
        compute <@ fun v -> v.Rm @> <@ fun v -> v.Dst &&& 7UL @>
    ]
    static member Decode = [
        compute <@ fun v -> v.Src @> <@ fun v -> (v.RexR <<< 3) ||| v.Reg @>
        compute <@ fun v -> v.Dst @> <@ fun v -> (v.RexB <<< 3) ||| v.Rm @>
    ]

/// MOV [r64 + disp32], r64
[<Format("mov [r64+disp32], r64")>]
type MovMemDisp32Reg = {
    [<Virtual>] Dst: uint64
    [<Virtual>] Src: uint64
    [<Bits(4); Lit(0b0100UL)>] RexPfx: uint64
    [<Bits(1); Lit(1UL)>] RexW: uint64
    [<Bits(1)>] RexR: uint64
    [<Bits(1); Lit(0UL)>] RexX: uint64
    [<Bits(1)>] RexB: uint64
    [<Bits(8); Lit(0x89UL)>] Opcode: uint64
    [<Bits(2); Lit(0b10UL)>] Mod: uint64
    [<Bits(3)>] Reg: uint64
    [<Bits(3)>] Rm: uint64
    [<BytesLE(4)>] Disp: uint64
}
with
    static member Encode = [
        compute <@ fun v -> v.RexR @> <@ fun v -> v.Src >>> 3 @>
        compute <@ fun v -> v.RexB @> <@ fun v -> v.Dst >>> 3 @>
        compute <@ fun v -> v.Reg @> <@ fun v -> v.Src &&& 7UL @>
        compute <@ fun v -> v.Rm @> <@ fun v -> v.Dst &&& 7UL @>
    ]
    static member Decode = [
        compute <@ fun v -> v.Src @> <@ fun v -> (v.RexR <<< 3) ||| v.Reg @>
        compute <@ fun v -> v.Dst @> <@ fun v -> (v.RexB <<< 3) ||| v.Rm @>
    ]

// ============================================================================
// Arithmetic instructions
// ============================================================================

/// ADD r64, r64
[<Format("add r64, r64")>]
type AddRegReg = {
    [<Virtual>] Dst: uint64
    [<Virtual>] Src: uint64
    [<Bits(4); Lit(0b0100UL)>] RexPfx: uint64
    [<Bits(1); Lit(1UL)>] RexW: uint64
    [<Bits(1)>] RexR: uint64
    [<Bits(1); Lit(0UL)>] RexX: uint64
    [<Bits(1)>] RexB: uint64
    [<Bits(8); Lit(0x01UL)>] Opcode: uint64
    [<Bits(2); Lit(0b11UL)>] Mod: uint64
    [<Bits(3)>] Reg: uint64
    [<Bits(3)>] Rm: uint64
}
with
    static member Encode = [
        compute <@ fun v -> v.RexR @> <@ fun v -> v.Src >>> 3 @>
        compute <@ fun v -> v.RexB @> <@ fun v -> v.Dst >>> 3 @>
        compute <@ fun v -> v.Reg @> <@ fun v -> v.Src &&& 7UL @>
        compute <@ fun v -> v.Rm @> <@ fun v -> v.Dst &&& 7UL @>
    ]
    static member Decode = [
        compute <@ fun v -> v.Src @> <@ fun v -> (v.RexR <<< 3) ||| v.Reg @>
        compute <@ fun v -> v.Dst @> <@ fun v -> (v.RexB <<< 3) ||| v.Rm @>
    ]

/// SUB r64, r64
[<Format("sub r64, r64")>]
type SubRegReg = {
    [<Virtual>] Dst: uint64
    [<Virtual>] Src: uint64
    [<Bits(4); Lit(0b0100UL)>] RexPfx: uint64
    [<Bits(1); Lit(1UL)>] RexW: uint64
    [<Bits(1)>] RexR: uint64
    [<Bits(1); Lit(0UL)>] RexX: uint64
    [<Bits(1)>] RexB: uint64
    [<Bits(8); Lit(0x29UL)>] Opcode: uint64
    [<Bits(2); Lit(0b11UL)>] Mod: uint64
    [<Bits(3)>] Reg: uint64
    [<Bits(3)>] Rm: uint64
}
with
    static member Encode = [
        compute <@ fun v -> v.RexR @> <@ fun v -> v.Src >>> 3 @>
        compute <@ fun v -> v.RexB @> <@ fun v -> v.Dst >>> 3 @>
        compute <@ fun v -> v.Reg @> <@ fun v -> v.Src &&& 7UL @>
        compute <@ fun v -> v.Rm @> <@ fun v -> v.Dst &&& 7UL @>
    ]
    static member Decode = [
        compute <@ fun v -> v.Src @> <@ fun v -> (v.RexR <<< 3) ||| v.Reg @>
        compute <@ fun v -> v.Dst @> <@ fun v -> (v.RexB <<< 3) ||| v.Rm @>
    ]

/// IMUL r64, r64
[<Format("imul r64, r64")>]
type ImulRegReg = {
    [<Virtual>] Dst: uint64
    [<Virtual>] Src: uint64
    [<Bits(4); Lit(0b0100UL)>] RexPfx: uint64
    [<Bits(1); Lit(1UL)>] RexW: uint64
    [<Bits(1)>] RexR: uint64
    [<Bits(1); Lit(0UL)>] RexX: uint64
    [<Bits(1)>] RexB: uint64
    [<Bits(8); Lit(0x0FUL)>] Opcode0F: uint64
    [<Bits(8); Lit(0xAFUL)>] Opcode: uint64
    [<Bits(2); Lit(0b11UL)>] Mod: uint64
    [<Bits(3)>] Reg: uint64
    [<Bits(3)>] Rm: uint64
}
with
    static member Encode = [
        compute <@ fun v -> v.RexR @> <@ fun v -> v.Dst >>> 3 @>
        compute <@ fun v -> v.RexB @> <@ fun v -> v.Src >>> 3 @>
        compute <@ fun v -> v.Reg @> <@ fun v -> v.Dst &&& 7UL @>
        compute <@ fun v -> v.Rm @> <@ fun v -> v.Src &&& 7UL @>
    ]
    static member Decode = [
        compute <@ fun v -> v.Dst @> <@ fun v -> (v.RexR <<< 3) ||| v.Reg @>
        compute <@ fun v -> v.Src @> <@ fun v -> (v.RexB <<< 3) ||| v.Rm @>
    ]

/// CQO - sign extend RAX to RDX:RAX
[<Format("cqo")>]
type Cqo = {
    [<Bits(8); Lit(0x48UL)>] Rex: uint64
    [<Bits(8); Lit(0x99UL)>] Opcode: uint64
}

/// IDIV r64
[<Format("idiv r64")>]
type IdivReg = {
    [<Virtual>] Divisor: uint64
    [<Bits(4); Lit(0b0100UL)>] RexPfx: uint64
    [<Bits(1); Lit(1UL)>] RexW: uint64
    [<Bits(3); Lit(0UL)>] RexRX: uint64
    [<Bits(1)>] RexB: uint64
    [<Bits(8); Lit(0xF7UL)>] Opcode: uint64
    [<Bits(2); Lit(0b11UL)>] Mod: uint64
    [<Bits(3); Lit(7UL)>] Reg: uint64
    [<Bits(3)>] Rm: uint64
}
with
    static member Encode = [
        compute <@ fun v -> v.RexB @> <@ fun v -> v.Divisor >>> 3 @>
        compute <@ fun v -> v.Rm @> <@ fun v -> v.Divisor &&& 7UL @>
    ]
    static member Decode = [
        compute <@ fun v -> v.Divisor @> <@ fun v -> (v.RexB <<< 3) ||| v.Rm @>
    ]

/// ADD r64, imm32
[<Format("add r64, imm32")>]
type AddImm32 = {
    [<Virtual>] Dst: uint64
    [<Bits(4); Lit(0b0100UL)>] RexPfx: uint64
    [<Bits(1); Lit(1UL)>] RexW: uint64
    [<Bits(3); Lit(0UL)>] RexRX: uint64
    [<Bits(1)>] RexB: uint64
    [<Bits(8); Lit(0x81UL)>] Opcode: uint64
    [<Bits(2); Lit(0b11UL)>] Mod: uint64
    [<Bits(3); Lit(0UL)>] Reg: uint64  // opcode extension = 0 for ADD
    [<Bits(3)>] Rm: uint64
    [<BytesLE(4)>] Imm: uint64
}
with
    static member Encode = [
        compute <@ fun v -> v.RexB @> <@ fun v -> v.Dst >>> 3 @>
        compute <@ fun v -> v.Rm @> <@ fun v -> v.Dst &&& 7UL @>
    ]
    static member Decode = [
        compute <@ fun v -> v.Dst @> <@ fun v -> (v.RexB <<< 3) ||| v.Rm @>
    ]

/// SUB r64, imm32
[<Format("sub r64, imm32")>]
type SubImm32 = {
    [<Virtual>] Dst: uint64
    [<Bits(4); Lit(0b0100UL)>] RexPfx: uint64
    [<Bits(1); Lit(1UL)>] RexW: uint64
    [<Bits(3); Lit(0UL)>] RexRX: uint64
    [<Bits(1)>] RexB: uint64
    [<Bits(8); Lit(0x81UL)>] Opcode: uint64
    [<Bits(2); Lit(0b11UL)>] Mod: uint64
    [<Bits(3); Lit(5UL)>] Reg: uint64  // opcode extension = 5 for SUB
    [<Bits(3)>] Rm: uint64
    [<BytesLE(4)>] Imm: uint64
}
with
    static member Encode = [
        compute <@ fun v -> v.RexB @> <@ fun v -> v.Dst >>> 3 @>
        compute <@ fun v -> v.Rm @> <@ fun v -> v.Dst &&& 7UL @>
    ]
    static member Decode = [
        compute <@ fun v -> v.Dst @> <@ fun v -> (v.RexB <<< 3) ||| v.Rm @>
    ]

/// PUSH r64
[<Format("push r64")>]
type PushReg = {
    [<Virtual>] Src: uint64
    [<Bits(1)>] Rex: uint64  // optional REX.B if reg >= 8
    [<Bits(5); Lit(0b01010UL)>] Opcode: uint64
    [<Bits(3)>] Reg: uint64
}
with
    static member Encode = [
        compute <@ fun v -> v.Rex @> <@ fun v -> if v.Src >= 8UL then 1UL else 0UL @>
        compute <@ fun v -> v.Reg @> <@ fun v -> v.Src &&& 7UL @>
    ]
    static member Decode = [
        compute <@ fun v -> v.Src @> <@ fun v -> (v.Rex <<< 3) ||| v.Reg @>
    ]

/// POP r64
[<Format("pop r64")>]
type PopReg = {
    [<Virtual>] Dst: uint64
    [<Bits(1)>] Rex: uint64  // optional REX.B if reg >= 8
    [<Bits(5); Lit(0b01011UL)>] Opcode: uint64
    [<Bits(3)>] Reg: uint64
}
with
    static member Encode = [
        compute <@ fun v -> v.Rex @> <@ fun v -> if v.Dst >= 8UL then 1UL else 0UL @>
        compute <@ fun v -> v.Reg @> <@ fun v -> v.Dst &&& 7UL @>
    ]
    static member Decode = [
        compute <@ fun v -> v.Dst @> <@ fun v -> (v.Rex <<< 3) ||| v.Reg @>
    ]

/// MOVZX r64, r8
[<Format("movzx r64, r8")>]
type MovzxRegByte = {
    [<Virtual>] Dst: uint64
    [<Virtual>] Src: uint64
    [<Bits(4); Lit(0b0100UL)>] RexPfx: uint64
    [<Bits(1); Lit(1UL)>] RexW: uint64
    [<Bits(1)>] RexR: uint64
    [<Bits(1); Lit(0UL)>] RexX: uint64
    [<Bits(1)>] RexB: uint64
    [<Bits(8); Lit(0x0FUL)>] Opcode0F: uint64
    [<Bits(8); Lit(0xB6UL)>] Opcode: uint64
    [<Bits(2); Lit(0b11UL)>] Mod: uint64
    [<Bits(3)>] Reg: uint64
    [<Bits(3)>] Rm: uint64
}
with
    static member Encode = [
        compute <@ fun v -> v.RexR @> <@ fun v -> v.Dst >>> 3 @>
        compute <@ fun v -> v.RexB @> <@ fun v -> v.Src >>> 3 @>
        compute <@ fun v -> v.Reg @> <@ fun v -> v.Dst &&& 7UL @>
        compute <@ fun v -> v.Rm @> <@ fun v -> v.Src &&& 7UL @>
    ]
    static member Decode = [
        compute <@ fun v -> v.Dst @> <@ fun v -> (v.RexR <<< 3) ||| v.Reg @>
        compute <@ fun v -> v.Src @> <@ fun v -> (v.RexB <<< 3) ||| v.Rm @>
    ]

/// MOV r64, [r64]
[<Format("mov r64, [r64]")>]
type MovRegMem = {
    [<Virtual>] Dst: uint64
    [<Virtual>] Src: uint64
    [<Bits(4); Lit(0b0100UL)>] RexPfx: uint64
    [<Bits(1); Lit(1UL)>] RexW: uint64
    [<Bits(1)>] RexR: uint64
    [<Bits(1); Lit(0UL)>] RexX: uint64
    [<Bits(1)>] RexB: uint64
    [<Bits(8); Lit(0x8BUL)>] Opcode: uint64
    [<Bits(2); Lit(0b00UL)>] Mod: uint64
    [<Bits(3)>] Reg: uint64
    [<Bits(3)>] Rm: uint64
}
with
    static member Encode = [
        compute <@ fun v -> v.RexR @> <@ fun v -> v.Dst >>> 3 @>
        compute <@ fun v -> v.RexB @> <@ fun v -> v.Src >>> 3 @>
        compute <@ fun v -> v.Reg @> <@ fun v -> v.Dst &&& 7UL @>
        compute <@ fun v -> v.Rm @> <@ fun v -> v.Src &&& 7UL @>
    ]
    static member Decode = [
        compute <@ fun v -> v.Dst @> <@ fun v -> (v.RexR <<< 3) ||| v.Reg @>
        compute <@ fun v -> v.Src @> <@ fun v -> (v.RexB <<< 3) ||| v.Rm @>
    ]

/// MOV [r64], r64
[<Format("mov [r64], r64")>]
type MovMemReg = {
    [<Virtual>] Dst: uint64
    [<Virtual>] Src: uint64
    [<Bits(4); Lit(0b0100UL)>] RexPfx: uint64
    [<Bits(1); Lit(1UL)>] RexW: uint64
    [<Bits(1)>] RexR: uint64
    [<Bits(1); Lit(0UL)>] RexX: uint64
    [<Bits(1)>] RexB: uint64
    [<Bits(8); Lit(0x89UL)>] Opcode: uint64
    [<Bits(2); Lit(0b00UL)>] Mod: uint64
    [<Bits(3)>] Reg: uint64
    [<Bits(3)>] Rm: uint64
}
with
    static member Encode = [
        compute <@ fun v -> v.RexR @> <@ fun v -> v.Src >>> 3 @>
        compute <@ fun v -> v.RexB @> <@ fun v -> v.Dst >>> 3 @>
        compute <@ fun v -> v.Reg @> <@ fun v -> v.Src &&& 7UL @>
        compute <@ fun v -> v.Rm @> <@ fun v -> v.Dst &&& 7UL @>
    ]
    static member Decode = [
        compute <@ fun v -> v.Src @> <@ fun v -> (v.RexR <<< 3) ||| v.Reg @>
        compute <@ fun v -> v.Dst @> <@ fun v -> (v.RexB <<< 3) ||| v.Rm @>
    ]

/// LEA r64, [base + index*scale]
[<Format("lea r64, [r64+r64*scale]")>]
type LeaRegSib = {
    [<Virtual>] Dst: uint64
    [<Virtual>] Base: uint64
    [<Virtual>] Index: uint64
    [<Virtual>] Scale: uint64  // 0=*1, 1=*2, 2=*4, 3=*8
    [<Bits(4); Lit(0b0100UL)>] RexPfx: uint64
    [<Bits(1); Lit(1UL)>] RexW: uint64
    [<Bits(1)>] RexR: uint64
    [<Bits(1)>] RexX: uint64
    [<Bits(1)>] RexB: uint64
    [<Bits(8); Lit(0x8DUL)>] Opcode: uint64
    [<Bits(2); Lit(0b00UL)>] Mod: uint64
    [<Bits(3)>] Reg: uint64
    [<Bits(3); Lit(0b100UL)>] Rm: uint64  // SIB follows
    [<Bits(2)>] ScaleBits: uint64
    [<Bits(3)>] IndexBits: uint64
    [<Bits(3)>] BaseBits: uint64
}
with
    static member Encode = [
        compute <@ fun v -> v.RexR @> <@ fun v -> v.Dst >>> 3 @>
        compute <@ fun v -> v.RexX @> <@ fun v -> v.Index >>> 3 @>
        compute <@ fun v -> v.RexB @> <@ fun v -> v.Base >>> 3 @>
        compute <@ fun v -> v.Reg @> <@ fun v -> v.Dst &&& 7UL @>
        compute <@ fun v -> v.ScaleBits @> <@ fun v -> v.Scale @>
        compute <@ fun v -> v.IndexBits @> <@ fun v -> v.Index &&& 7UL @>
        compute <@ fun v -> v.BaseBits @> <@ fun v -> v.Base &&& 7UL @>
    ]
    static member Decode = [
        compute <@ fun v -> v.Dst @> <@ fun v -> (v.RexR <<< 3) ||| v.Reg @>
        compute <@ fun v -> v.Index @> <@ fun v -> (v.RexX <<< 3) ||| v.IndexBits @>
        compute <@ fun v -> v.Base @> <@ fun v -> (v.RexB <<< 3) ||| v.BaseBits @>
        compute <@ fun v -> v.Scale @> <@ fun v -> v.ScaleBits @>
    ]

// ============================================================================
// Comparison instructions
// ============================================================================

/// CMP r64, r64
[<Format("cmp r64, r64")>]
type CmpRegReg = {
    [<Virtual>] Left: uint64
    [<Virtual>] Right: uint64
    [<Bits(4); Lit(0b0100UL)>] RexPfx: uint64
    [<Bits(1); Lit(1UL)>] RexW: uint64
    [<Bits(1)>] RexR: uint64
    [<Bits(1); Lit(0UL)>] RexX: uint64
    [<Bits(1)>] RexB: uint64
    [<Bits(8); Lit(0x39UL)>] Opcode: uint64
    [<Bits(2); Lit(0b11UL)>] Mod: uint64
    [<Bits(3)>] Reg: uint64
    [<Bits(3)>] Rm: uint64
}
with
    static member Encode = [
        compute <@ fun v -> v.RexR @> <@ fun v -> v.Right >>> 3 @>
        compute <@ fun v -> v.RexB @> <@ fun v -> v.Left >>> 3 @>
        compute <@ fun v -> v.Reg @> <@ fun v -> v.Right &&& 7UL @>
        compute <@ fun v -> v.Rm @> <@ fun v -> v.Left &&& 7UL @>
    ]
    static member Decode = [
        compute <@ fun v -> v.Right @> <@ fun v -> (v.RexR <<< 3) ||| v.Reg @>
        compute <@ fun v -> v.Left @> <@ fun v -> (v.RexB <<< 3) ||| v.Rm @>
    ]

// ============================================================================
// Direct byte[] returning functions (for use outside CodeBuffer)
// ============================================================================

let movRegMemDisp8 (dst: Reg) (src: Reg) (disp: int8) =
    encode<MovRegMemDisp8> {
        Dst = uint64 dst; Src = uint64 src; Disp = uint64 (byte disp)
        RexPfx = 0UL; RexW = 1UL; RexR = 0UL; RexX = 0UL; RexB = 0UL
        Opcode = 0UL; Mod = 0UL; Reg = 0UL; Rm = 0UL }

let movRegMemDisp32 (dst: Reg) (src: Reg) (disp: int32) =
    encode<MovRegMemDisp32> {
        Dst = uint64 dst; Src = uint64 src; Disp = uint64 (uint32 disp)
        RexPfx = 0UL; RexW = 1UL; RexR = 0UL; RexX = 0UL; RexB = 0UL
        Opcode = 0UL; Mod = 0UL; Reg = 0UL; Rm = 0UL }

let movMemDisp8Reg (dst: Reg) (disp: int8) (src: Reg) =
    encode<MovMemDisp8Reg> {
        Dst = uint64 dst; Src = uint64 src; Disp = uint64 (byte disp)
        RexPfx = 0UL; RexW = 1UL; RexR = 0UL; RexX = 0UL; RexB = 0UL
        Opcode = 0UL; Mod = 0UL; Reg = 0UL; Rm = 0UL }

let movMemDisp32Reg (dst: Reg) (disp: int32) (src: Reg) =
    encode<MovMemDisp32Reg> {
        Dst = uint64 dst; Src = uint64 src; Disp = uint64 (uint32 disp)
        RexPfx = 0UL; RexW = 1UL; RexR = 0UL; RexX = 0UL; RexB = 0UL
        Opcode = 0UL; Mod = 0UL; Reg = 0UL; Rm = 0UL }

let movRegMem (dst: Reg) (baseReg: Reg) =
    encode<MovRegMem> {
        Dst = uint64 dst; Src = uint64 baseReg
        RexPfx = 0UL; RexW = 1UL; RexR = 0UL; RexX = 0UL; RexB = 0UL
        Opcode = 0UL; Mod = 0UL; Reg = 0UL; Rm = 0UL }

let movMemReg (baseReg: Reg) (src: Reg) =
    encode<MovMemReg> {
        Dst = uint64 baseReg; Src = uint64 src
        RexPfx = 0UL; RexW = 1UL; RexR = 0UL; RexX = 0UL; RexB = 0UL
        Opcode = 0UL; Mod = 0UL; Reg = 0UL; Rm = 0UL }

let subRegReg (dst: Reg) (src: Reg) =
    encode<SubRegReg> {
        Dst = uint64 dst; Src = uint64 src
        RexPfx = 0UL; RexW = 1UL; RexR = 0UL; RexX = 0UL; RexB = 0UL
        Opcode = 0UL; Mod = 0UL; Reg = 0UL; Rm = 0UL }

let imulRegReg (dst: Reg) (src: Reg) =
    encode<ImulRegReg> {
        Dst = uint64 dst; Src = uint64 src
        RexPfx = 0UL; RexW = 1UL; RexR = 0UL; RexX = 0UL; RexB = 0UL
        Opcode0F = 0UL; Opcode = 0UL; Mod = 0UL; Reg = 0UL; Rm = 0UL }

let cqo () =
    encode<Cqo> { Rex = 0UL; Opcode = 0UL }

let idivReg (divisor: Reg) =
    encode<IdivReg> {
        Divisor = uint64 divisor
        RexPfx = 0UL; RexW = 1UL; RexRX = 0UL; RexB = 0UL
        Opcode = 0UL; Mod = 0UL; Reg = 0UL; Rm = 0UL }

let movzxRegByte (dst: Reg) (src: Reg) =
    encode<MovzxRegByte> {
        Dst = uint64 dst; Src = uint64 src
        RexPfx = 0UL; RexW = 1UL; RexR = 0UL; RexX = 0UL; RexB = 0UL
        Opcode0F = 0UL; Opcode = 0UL; Mod = 0UL; Reg = 0UL; Rm = 0UL }

let leaRegSib (dst: Reg) (baseReg: Reg) (index: Reg) (scale: int) =
    let scaleVal = match scale with
                   | 1 -> 0UL | 2 -> 1UL | 4 -> 2UL | 8 -> 3UL
                   | _ -> failwithf "Invalid scale %d" scale
    encode<LeaRegSib> {
        Dst = uint64 dst; Base = uint64 baseReg; Index = uint64 index; Scale = scaleVal
        RexPfx = 0UL; RexW = 1UL; RexR = 0UL; RexX = 0UL; RexB = 0UL
        Opcode = 0UL; Mod = 0UL; Reg = 0UL; Rm = 0UL
        ScaleBits = 0UL; IndexBits = 0UL; BaseBits = 0UL }
