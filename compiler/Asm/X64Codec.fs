/// x64 instruction encoding — direct byte manipulation
module Js.Asm.X64Codec

open Js.Asm.Encoding

// ============================================================================
// Private encoding helpers
// ============================================================================

let inline private hi (r: Reg) = Reg.rexBit r
let inline private lo (r: Reg) = Reg.low3 r

/// REX.W + opcode + ModRM(mod, reg, rm) — reg=src, rm=dst (standard ALU)
let inline private rrOp op (dst: Reg) (src: Reg) =
    [| rex 1 (hi src) 0 (hi dst); op; modrm 0b11 (lo src) (lo dst) |]

/// REX.W + 0x0F + opcode + ModRM(11, reg, rm) — reg=dst, rm=src (0F-prefixed)
let inline private rr2Op op (dst: Reg) (src: Reg) =
    [| rex 1 (hi dst) 0 (hi src); 0x0Fuy; op; modrm 0b11 (lo dst) (lo src) |]

/// REX.W + opcode + ModRM(11, ext, rm) — opcode extension in Reg field
let inline private extOp op ext (r: Reg) =
    [| rex 1 0 0 (hi r); op; modrm 0b11 ext (lo r) |]

/// REX.W + opcode + ModRM(mod, reg, rm) with displacement bytes
let inline private regMemOp op md (reg: Reg) (rm: Reg) =
    [| rex 1 (hi reg) 0 (hi rm); op; modrm md (lo reg) (lo rm) |]

/// SETcc helper: optional REX + 0F + cc + ModRM(11, 0, rm)
let inline private setcc cc (dst: Reg) =
    if int dst >= 4 then
        [| 0x40uy ||| (if int dst >= 8 then 0x01uy else 0uy)
           0x0Fuy; cc; 0xC0uy + (byte dst &&& 7uy) |]
    else
        [| 0x0Fuy; cc; 0xC0uy + byte dst |]

/// Optional REX for 32-bit ops
let inline private optRex (r: Reg) (x: Reg) (b: Reg) =
    if int r >= 8 || int x >= 8 || int b >= 8 then
        0x40uy ||| (if int r >= 8 then 0x04uy else 0uy)
               ||| (if int x >= 8 then 0x02uy else 0uy)
               ||| (if int b >= 8 then 0x01uy else 0uy)
    else 0uy

// ============================================================================
// MOV instructions (64-bit, REX.W)
// ============================================================================

/// MOV r64, [r64+disp8]
let movRegMemDisp8 (dst: Reg) (src: Reg) (disp: int8) =
    Array.append (regMemOp 0x8Buy 0b01 dst src) [| byte disp |]

/// MOV r64, [r64+disp32]
let movRegMemDisp32 (dst: Reg) (src: Reg) (disp: int32) =
    Array.append (regMemOp 0x8Buy 0b10 dst src) (System.BitConverter.GetBytes(disp))

/// MOV [r64+disp8], r64
let movMemDisp8Reg (dst: Reg) (disp: int8) (src: Reg) =
    Array.append (regMemOp 0x89uy 0b01 src dst) [| byte disp |]

/// MOV [r64+disp32], r64
let movMemDisp32Reg (dst: Reg) (disp: int32) (src: Reg) =
    Array.append (regMemOp 0x89uy 0b10 src dst) (System.BitConverter.GetBytes(disp))

/// MOV r64, [r64]
let movRegMem (dst: Reg) (baseReg: Reg) = regMemOp 0x8Buy 0b00 dst baseReg

/// MOV [r64], r64
let movMemReg (baseReg: Reg) (src: Reg) = regMemOp 0x89uy 0b00 src baseReg

// ============================================================================
// Arithmetic (64-bit, REX.W)
// ============================================================================

/// SUB r64, r64
let subRegReg (dst: Reg) (src: Reg) = rrOp 0x29uy dst src

/// IMUL r64, r64  (2-byte opcode 0F AF, reg=dst, rm=src)
let imulRegReg (dst: Reg) (src: Reg) = rr2Op 0xAFuy dst src

/// CQO — sign-extend RAX to RDX:RAX
let cqo () = [| 0x48uy; 0x99uy |]

/// IDIV r64  (0xF7 /7)
let idivReg (divisor: Reg) = extOp 0xF7uy 7 divisor

/// MOVZX r64, r8  (2-byte opcode 0F B6)
let movzxRegByte (dst: Reg) (src: Reg) = rr2Op 0xB6uy dst src

/// LEA r64, [base + index*scale]
let leaRegSib (dst: Reg) (baseReg: Reg) (index: Reg) (scale: int) =
    let s = match scale with 1 -> 0 | 2 -> 1 | 4 -> 2 | 8 -> 3
                           | _ -> failwithf "Invalid scale %d" scale
    [| rex 1 (hi dst) (hi index) (hi baseReg)
       0x8Duy
       modrm 0b00 (lo dst) 0b100  // Rm=100 → SIB follows
       byte ((s <<< 6) ||| ((lo index) <<< 3) ||| lo baseReg) |]

// ============================================================================
// Call and Jump
// ============================================================================

/// CALL r64  (optional REX + FF /2)
let callReg (target: Reg) =
    if int target >= 8 then
        [| 0x41uy; 0xFFuy; modrm 0b11 2 (lo target) |]
    else
        [| 0xFFuy; 0xD0uy + byte target |]

/// JMP r64  (optional REX + FF /4)
let jmpReg (target: Reg) =
    if int target >= 8 then
        [| 0x41uy; 0xFFuy; modrm 0b11 4 (lo target) |]
    else
        [| 0xFFuy; 0xE0uy + byte target |]

// ============================================================================
// 32-bit operand size (no REX.W)
// ============================================================================

/// MOV r32, [r64]  (load dword, zero-extends to r64)
let movReg32Mem (dst: Reg) (src: Reg) =
    let r = optRex dst (enum 0) src
    if r <> 0uy then [| r; 0x8Buy; ((byte dst &&& 7uy) <<< 3) + (byte src &&& 7uy) |]
    else [| 0x8Buy; ((byte dst &&& 7uy) <<< 3) + byte src |]

/// MOV r32, [r64+disp8]
let movReg32MemDisp8 (dst: Reg) (src: Reg) (disp: int8) =
    let r = optRex dst (enum 0) src
    if r <> 0uy then [| r; 0x8Buy; 0x40uy + ((byte dst &&& 7uy) <<< 3) + (byte src &&& 7uy); byte disp |]
    else [| 0x8Buy; 0x40uy + ((byte dst &&& 7uy) <<< 3) + byte src; byte disp |]

/// MOV [r64], r8  (store byte)
let movMemReg8 (dst: Reg) (src: Reg) =
    let needsRex = int dst >= 8 || int src >= 4
    if needsRex then
        let r = 0x40uy ||| (if int src >= 8 then 0x04uy else 0uy) ||| (if int dst >= 8 then 0x01uy else 0uy)
        [| r; 0x88uy; ((byte src &&& 7uy) <<< 3) + (byte dst &&& 7uy) |]
    else
        [| 0x88uy; ((byte src &&& 7uy) <<< 3) + byte dst |]

/// MOV [r64], r32  (store dword)
let movMemReg32 (dst: Reg) (src: Reg) =
    let r = optRex src (enum 0) dst
    if r <> 0uy then [| r; 0x89uy; ((byte src &&& 7uy) <<< 3) + (byte dst &&& 7uy) |]
    else [| 0x89uy; ((byte src &&& 7uy) <<< 3) + byte dst |]

/// MOVZX r64, byte [r64]
let movzxRegMemByte (dst: Reg) (src: Reg) =
    [| 0x48uy ||| (if int dst >= 8 then 0x04uy else 0uy) ||| (if int src >= 8 then 0x01uy else 0uy)
       0x0Fuy; 0xB6uy; ((byte dst &&& 7uy) <<< 3) + (byte src &&& 7uy) |]

// ============================================================================
// Memory operand with ADD
// ============================================================================

/// ADD r64, [r64+disp8]
let addRegMemDisp8 (dst: Reg) (src: Reg) (disp: int8) =
    [| 0x48uy ||| (if int dst >= 8 then 0x04uy else 0uy) ||| (if int src >= 8 then 0x01uy else 0uy)
       0x03uy; 0x40uy + ((byte dst &&& 7uy) <<< 3) + (byte src &&& 7uy); byte disp |]

// ============================================================================
// SETcc instructions
// ============================================================================

let sete  (dst: Reg) = setcc 0x94uy dst
let setne (dst: Reg) = setcc 0x95uy dst
let setl  (dst: Reg) = setcc 0x9Cuy dst
let setle (dst: Reg) = setcc 0x9Euy dst
let setg  (dst: Reg) = setcc 0x9Fuy dst
let setge (dst: Reg) = setcc 0x9Duy dst

// ============================================================================
// Miscellaneous
// ============================================================================

/// MFENCE
let mfence () = [| 0x0Fuy; 0xAEuy; 0xF0uy |]

/// MOV r32, [r64+r64]  (SIB, zero-extends to r64)
let movReg32MemSib (dst: Reg) (baseReg: Reg) (index: Reg) =
    let r = optRex dst index baseReg
    if r <> 0uy then
        [| r; 0x8Buy; 0x04uy + ((byte dst &&& 7uy) <<< 3)
           ((byte index &&& 7uy) <<< 3) + (byte baseReg &&& 7uy) |]
    else
        [| 0x8Buy; 0x04uy + ((byte dst &&& 7uy) <<< 3)
           ((byte index &&& 7uy) <<< 3) + (byte baseReg &&& 7uy) |]

/// MOVSXD r64, [r64+r64]  (sign-extend dword, SIB)
let movsxdRegMemSib (dst: Reg) (baseReg: Reg) (index: Reg) =
    [| 0x48uy ||| (if int dst >= 8 then 0x04uy else 0uy)
               ||| (if int index >= 8 then 0x02uy else 0uy)
               ||| (if int baseReg >= 8 then 0x01uy else 0uy)
       0x63uy; 0x04uy + ((byte dst &&& 7uy) <<< 3)
       ((byte index &&& 7uy) <<< 3) + (byte baseReg &&& 7uy) |]

// ============================================================================
// Bitwise operations (64-bit, REX.W)
// ============================================================================

let andRegReg (dst: Reg) (src: Reg) = rrOp 0x21uy dst src
let orRegReg  (dst: Reg) (src: Reg) = rrOp 0x09uy dst src
let xorRegReg (dst: Reg) (src: Reg) = rrOp 0x31uy dst src
let testRegReg (left: Reg) (right: Reg) = rrOp 0x85uy left right

/// AND r64, imm32  (0x81 /4)
let andImm32 (dst: Reg) (imm: int32) =
    Array.append (extOp 0x81uy 4 dst) (System.BitConverter.GetBytes(imm))

// ============================================================================
// Shift operations (64-bit, REX.W)
// ============================================================================

/// SHL r64, CL  (0xD3 /4)
let shlRegCl (dst: Reg) = extOp 0xD3uy 4 dst

/// SHR r64, CL  (0xD3 /5)
let shrRegCl (dst: Reg) = extOp 0xD3uy 5 dst

/// SHL r64, imm8  (0xC1 /4)
let shlRegImm8 (dst: Reg) (imm: byte) =
    Array.append (extOp 0xC1uy 4 dst) [| imm |]

/// SHR r64, imm8  (0xC1 /5)
let shrRegImm8 (dst: Reg) (imm: byte) =
    Array.append (extOp 0xC1uy 5 dst) [| imm |]
