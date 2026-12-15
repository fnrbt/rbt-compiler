/// x64 instruction encoding — direct byte manipulation
module Js.Asm.X64Codec

open Js.Asm.Encoding

// ============================================================================
// Private encoding helpers
// ============================================================================

let inline private hi (r: Reg) = Reg.rexBit r
let inline private lo (r: Reg) = Reg.low3 r

let inline private writeInt32LE (arr: byte[]) offset (value: int32) =
    let u = uint32 value
    arr.[offset] <- byte u
    arr.[offset + 1] <- byte (u >>> 8)
    arr.[offset + 2] <- byte (u >>> 16)
    arr.[offset + 3] <- byte (u >>> 24)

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
/// When rm is RSP/R12 (low3=4), a SIB byte 0x24 is emitted (no index, base=rm)
let inline private regMemOp op md (reg: Reg) (rm: Reg) =
    if lo rm = 4 then
        [| rex 1 (hi reg) 0 (hi rm); op; modrm md (lo reg) 4; 0x24uy |]
    else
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
    if lo src = 4 then
        [| rex 1 (hi dst) 0 (hi src); 0x8Buy; modrm 0b01 (lo dst) 4; 0x24uy; byte disp |]
    else
        [| rex 1 (hi dst) 0 (hi src); 0x8Buy; modrm 0b01 (lo dst) (lo src); byte disp |]

/// MOV r64, [r64+disp32]
let movRegMemDisp32 (dst: Reg) (src: Reg) (disp: int32) =
    if lo src = 4 then
        let arr = Array.zeroCreate<byte> 8
        arr.[0] <- rex 1 (hi dst) 0 (hi src)
        arr.[1] <- 0x8Buy
        arr.[2] <- modrm 0b10 (lo dst) 4
        arr.[3] <- 0x24uy
        writeInt32LE arr 4 disp
        arr
    else
        let arr = Array.zeroCreate<byte> 7
        arr.[0] <- rex 1 (hi dst) 0 (hi src)
        arr.[1] <- 0x8Buy
        arr.[2] <- modrm 0b10 (lo dst) (lo src)
        writeInt32LE arr 3 disp
        arr

/// MOV r32, [r64+disp32] — 32-bit load, zero-extends to full r64
/// Like movRegMemDisp32 but without REX.W (32-bit operand size)
let mov32RegMemDisp32 (dst: Reg) (src: Reg) (disp: int32) =
    let hasRex = hi dst <> 0 || hi src <> 0
    let hasSib = lo src = 4
    let arr = Array.zeroCreate<byte> (6 + (if hasRex then 1 else 0) + (if hasSib then 1 else 0))
    let mutable pos = 0
    if hasRex then
        arr.[pos] <- 0x40uy ||| (byte (hi dst) <<< 2) ||| byte (hi src)
        pos <- pos + 1
    arr.[pos] <- 0x8Buy
    arr.[pos + 1] <- modrm 0b10 (lo dst) (lo src)
    pos <- pos + 2
    if hasSib then
        arr.[pos] <- 0x24uy
        pos <- pos + 1
    writeInt32LE arr pos disp
    arr

/// MOV [r64+disp8], r64
let movMemDisp8Reg (dst: Reg) (disp: int8) (src: Reg) =
    if lo dst = 4 then
        [| rex 1 (hi src) 0 (hi dst); 0x89uy; modrm 0b01 (lo src) 4; 0x24uy; byte disp |]
    else
        [| rex 1 (hi src) 0 (hi dst); 0x89uy; modrm 0b01 (lo src) (lo dst); byte disp |]

/// MOV [r64+disp32], r64
let movMemDisp32Reg (dst: Reg) (disp: int32) (src: Reg) =
    if lo dst = 4 then
        let arr = Array.zeroCreate<byte> 8
        arr.[0] <- rex 1 (hi src) 0 (hi dst)
        arr.[1] <- 0x89uy
        arr.[2] <- modrm 0b10 (lo src) 4
        arr.[3] <- 0x24uy
        writeInt32LE arr 4 disp
        arr
    else
        let arr = Array.zeroCreate<byte> 7
        arr.[0] <- rex 1 (hi src) 0 (hi dst)
        arr.[1] <- 0x89uy
        arr.[2] <- modrm 0b10 (lo src) (lo dst)
        writeInt32LE arr 3 disp
        arr

/// MOV dword [r64+disp8], imm32
let movMemDisp8Imm32_32 (dst: Reg) (disp: int8) (imm: int32) =
    let rexByte = 0x40uy ||| byte (hi dst)
    let prefix = if rexByte <> 0x40uy then [| rexByte |] else [||]
    let modrmSib =
        if lo dst = 4 then
            [| modrm 0b01 0 4; 0x24uy; byte disp |]
        else
            [| modrm 0b01 0 (lo dst); byte disp |]
    Array.concat [prefix; [| 0xC7uy |]; modrmSib; System.BitConverter.GetBytes(imm)]

/// MOV dword [r64+disp32], imm32
let movMemDisp32Imm32_32 (dst: Reg) (disp: int32) (imm: int32) =
    let rexByte = 0x40uy ||| byte (hi dst)
    let prefix = if rexByte <> 0x40uy then [| rexByte |] else [||]
    let modrmSib =
        if lo dst = 4 then
            [| modrm 0b10 0 4; 0x24uy |]
        else
            [| modrm 0b10 0 (lo dst) |]
    Array.concat [prefix; [| 0xC7uy |]; modrmSib; System.BitConverter.GetBytes(disp); System.BitConverter.GetBytes(imm)]

/// PUSH sign-extended imm8
let pushImm8 (imm: int8) =
    [| 0x6Auy; byte imm |]

/// PUSH sign-extended imm32
let pushImm32 (imm: int32) =
    let arr = Array.zeroCreate<byte> 5
    arr.[0] <- 0x68uy
    writeInt32LE arr 1 imm
    arr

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
    let baseLo = lo baseReg
    // In SIB addressing, mod=00/base=101 means "no base + disp32", not RBP/R13.
    // Use mod=01 with a zero displacement for [rbp + index*scale] and
    // [r13 + index*scale].
    let needsDisp0 = baseLo = 5
    let md = if needsDisp0 then 0b01 else 0b00
    let prefix =
        [| rex 1 (hi dst) (hi index) (hi baseReg)
           0x8Duy
           modrm md (lo dst) 0b100  // Rm=100 -> SIB follows
           byte ((s <<< 6) ||| ((lo index) <<< 3) ||| baseLo) |]
    if needsDisp0 then Array.append prefix [| 0uy |] else prefix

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
    if lo src = 4 then  // RSP/R12 needs SIB byte
        if r <> 0uy then [| r; 0x8Buy; modrm 0b01 (lo dst) 4; 0x24uy; byte disp |]
        else [| 0x8Buy; modrm 0b01 (lo dst) 4; 0x24uy; byte disp |]
    else
        if r <> 0uy then [| r; 0x8Buy; modrm 0b01 (lo dst) (lo src); byte disp |]
        else [| 0x8Buy; modrm 0b01 (lo dst) (lo src); byte disp |]

/// MOV [r64], r8  (store byte)
let movMemReg8 (dst: Reg) (src: Reg) =
    let needsRex = int dst >= 8 || int src >= 4
    let r = if needsRex then 0x40uy ||| (if int src >= 8 then 0x04uy else 0uy) ||| (if int dst >= 8 then 0x01uy else 0uy) else 0uy
    if lo dst = 4 then  // RSP/R12 needs SIB byte
        if r <> 0uy then [| r; 0x88uy; modrm 0b00 (lo src) 4; 0x24uy |]
        else [| 0x88uy; modrm 0b00 (lo src) 4; 0x24uy |]
    else
        if r <> 0uy then [| r; 0x88uy; modrm 0b00 (lo src) (lo dst) |]
        else [| 0x88uy; modrm 0b00 (lo src) (lo dst) |]

/// MOV [r64], r32  (store dword)
let movMemReg32 (dst: Reg) (src: Reg) =
    let r = optRex src (enum 0) dst
    if lo dst = 4 then  // RSP/R12 needs SIB byte
        if r <> 0uy then [| r; 0x89uy; modrm 0b00 (lo src) 4; 0x24uy |]
        else [| 0x89uy; modrm 0b00 (lo src) 4; 0x24uy |]
    else
        if r <> 0uy then [| r; 0x89uy; modrm 0b00 (lo src) (lo dst) |]
        else [| 0x89uy; modrm 0b00 (lo src) (lo dst) |]

/// MOV [r64+disp8], r32  (store dword with signed 8-bit displacement)
let movMemDisp8Reg32 (dst: Reg) (disp: int8) (src: Reg) =
    let r = optRex src (enum 0) dst
    if lo dst = 4 then  // RSP/R12 needs SIB byte
        if r <> 0uy then [| r; 0x89uy; modrm 0b01 (lo src) 4; 0x24uy; byte disp |]
        else [| 0x89uy; modrm 0b01 (lo src) 4; 0x24uy; byte disp |]
    else
        if r <> 0uy then [| r; 0x89uy; modrm 0b01 (lo src) (lo dst); byte disp |]
        else [| 0x89uy; modrm 0b01 (lo src) (lo dst); byte disp |]

/// MOV [r64+disp32], r32  (store dword with signed 32-bit displacement)
let movMemDisp32Reg32 (dst: Reg) (disp: int32) (src: Reg) =
    let r = optRex src (enum 0) dst
    if lo dst = 4 then  // RSP/R12 needs SIB byte
        if r <> 0uy then
            let arr = Array.zeroCreate<byte> 8
            arr.[0] <- r
            arr.[1] <- 0x89uy
            arr.[2] <- modrm 0b10 (lo src) 4
            arr.[3] <- 0x24uy
            writeInt32LE arr 4 disp
            arr
        else
            let arr = Array.zeroCreate<byte> 7
            arr.[0] <- 0x89uy
            arr.[1] <- modrm 0b10 (lo src) 4
            arr.[2] <- 0x24uy
            writeInt32LE arr 3 disp
            arr
    else
        if r <> 0uy then
            let arr = Array.zeroCreate<byte> 7
            arr.[0] <- r
            arr.[1] <- 0x89uy
            arr.[2] <- modrm 0b10 (lo src) (lo dst)
            writeInt32LE arr 3 disp
            arr
        else
            let arr = Array.zeroCreate<byte> 6
            arr.[0] <- 0x89uy
            arr.[1] <- modrm 0b10 (lo src) (lo dst)
            writeInt32LE arr 2 disp
            arr

/// MOVZX/MOVSX r64, byte/word [r64]: 0F <opcode>. SIB for RSP/R12, and a zero
/// displacement for RBP/R13, whose mod=00 rm=101 form is RIP-relative.
let private movExtendRegMem (opcode: byte) (dst: Reg) (src: Reg) =
    let rexByte = 0x48uy ||| (if int dst >= 8 then 0x04uy else 0uy) ||| (if int src >= 8 then 0x01uy else 0uy)
    if lo src = 4 then  // RSP/R12 needs SIB byte
        [| rexByte; 0x0Fuy; opcode; modrm 0b00 (lo dst) 4; 0x24uy |]
    elif lo src = 5 then
        [| rexByte; 0x0Fuy; opcode; modrm 0b01 (lo dst) (lo src); 0uy |]
    else
        [| rexByte; 0x0Fuy; opcode; modrm 0b00 (lo dst) (lo src) |]

let movzxRegMemByte (dst: Reg) (src: Reg) = movExtendRegMem 0xB6uy dst src
let movzxRegMemWord (dst: Reg) (src: Reg) = movExtendRegMem 0xB7uy dst src
let movsxRegMemByte (dst: Reg) (src: Reg) = movExtendRegMem 0xBEuy dst src
let movsxRegMemWord (dst: Reg) (src: Reg) = movExtendRegMem 0xBFuy dst src

/// MOV [r64], r16  (store word)
let movMemReg16 (dst: Reg) (src: Reg) =
    let r = optRex src (enum 0) dst
    if lo dst = 4 then  // RSP/R12 needs SIB byte
        if r <> 0uy then [| 0x66uy; r; 0x89uy; modrm 0b00 (lo src) 4; 0x24uy |]
        else [| 0x66uy; 0x89uy; modrm 0b00 (lo src) 4; 0x24uy |]
    else
        if r <> 0uy then [| 0x66uy; r; 0x89uy; modrm 0b00 (lo src) (lo dst) |]
        else [| 0x66uy; 0x89uy; modrm 0b00 (lo src) (lo dst) |]

// ============================================================================
// Memory operand with ADD
// ============================================================================

/// ADD dword [r64+disp32], imm32.
let addMemDisp32Imm32_32 (dst: Reg) (disp: int32) (imm: int32) =
    let r = optRex (enum 0) (enum 0) dst
    if lo dst = 4 then
        if r <> 0uy then
            let arr = Array.zeroCreate<byte> 12
            arr.[0] <- r
            arr.[1] <- 0x81uy
            arr.[2] <- modrm 0b10 0 4
            arr.[3] <- 0x24uy
            writeInt32LE arr 4 disp
            writeInt32LE arr 8 imm
            arr
        else
            let arr = Array.zeroCreate<byte> 11
            arr.[0] <- 0x81uy
            arr.[1] <- modrm 0b10 0 4
            arr.[2] <- 0x24uy
            writeInt32LE arr 3 disp
            writeInt32LE arr 7 imm
            arr
    else
        if r <> 0uy then
            let arr = Array.zeroCreate<byte> 11
            arr.[0] <- r
            arr.[1] <- 0x81uy
            arr.[2] <- modrm 0b10 0 (lo dst)
            writeInt32LE arr 3 disp
            writeInt32LE arr 7 imm
            arr
        else
            let arr = Array.zeroCreate<byte> 10
            arr.[0] <- 0x81uy
            arr.[1] <- modrm 0b10 0 (lo dst)
            writeInt32LE arr 2 disp
            writeInt32LE arr 6 imm
            arr

/// ADD dword [r64+disp32], sign-extended imm8 when possible, otherwise imm32.
let addMemDisp32ImmBest32 (dst: Reg) (disp: int32) (imm: int32) =
    let r = optRex (enum 0) (enum 0) dst
    if imm >= -128 && imm <= 127 then
        if lo dst = 4 then
            if r <> 0uy then [| r; 0x83uy; modrm 0b10 0 4; 0x24uy; yield! System.BitConverter.GetBytes(disp); byte (imm &&& 0xFF) |]
            else [| 0x83uy; modrm 0b10 0 4; 0x24uy; yield! System.BitConverter.GetBytes(disp); byte (imm &&& 0xFF) |]
        else
            if r <> 0uy then [| r; 0x83uy; modrm 0b10 0 (lo dst); yield! System.BitConverter.GetBytes(disp); byte (imm &&& 0xFF) |]
            else [| 0x83uy; modrm 0b10 0 (lo dst); yield! System.BitConverter.GetBytes(disp); byte (imm &&& 0xFF) |]
    else
        addMemDisp32Imm32_32 dst disp imm

// ============================================================================
// SETcc instructions
// ============================================================================

let sete  (dst: Reg) = setcc 0x94uy dst
let setne (dst: Reg) = setcc 0x95uy dst
let setl  (dst: Reg) = setcc 0x9Cuy dst
let setle (dst: Reg) = setcc 0x9Euy dst
let setg  (dst: Reg) = setcc 0x9Fuy dst
let setge (dst: Reg) = setcc 0x9Duy dst
let seta  (dst: Reg) = setcc 0x97uy dst
let setae (dst: Reg) = setcc 0x93uy dst
let setb  (dst: Reg) = setcc 0x92uy dst
let setbe (dst: Reg) = setcc 0x96uy dst
let setnp (dst: Reg) = setcc 0x9Buy dst
let setp  (dst: Reg) = setcc 0x9Auy dst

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

/// MOV r32, [base + index*scale + disp8]  (SIB, zero-extends to r64)
let movReg32MemSibDisp8 (dst: Reg) (baseReg: Reg) (index: Reg) (scale: int) (disp: int8) =
    let s = match scale with 1 -> 0 | 2 -> 1 | 4 -> 2 | 8 -> 3 | _ -> failwithf "Invalid scale %d" scale
    let r = optRex dst index baseReg
    if r <> 0uy then
        [| r; 0x8Buy; modrm 0b01 (lo dst) 0b100
           byte ((s <<< 6) ||| ((lo index) <<< 3) ||| lo baseReg)
           byte disp |]
    else
        [| 0x8Buy; modrm 0b01 (lo dst) 0b100
           byte ((s <<< 6) ||| ((lo index) <<< 3) ||| lo baseReg)
           byte disp |]

/// MOV [base + index*scale + disp8], r32
let movMemSibDisp8Reg32 (baseReg: Reg) (index: Reg) (scale: int) (disp: int8) (src: Reg) =
    let s = match scale with 1 -> 0 | 2 -> 1 | 4 -> 2 | 8 -> 3 | _ -> failwithf "Invalid scale %d" scale
    let r = optRex src index baseReg
    if r <> 0uy then
        [| r; 0x89uy; modrm 0b01 (lo src) 0b100
           byte ((s <<< 6) ||| ((lo index) <<< 3) ||| lo baseReg)
           byte disp |]
    else
        [| 0x89uy; modrm 0b01 (lo src) 0b100
           byte ((s <<< 6) ||| ((lo index) <<< 3) ||| lo baseReg)
           byte disp |]

/// MOV [base + index*scale + disp8], r64
let movMemSibDisp8Reg (baseReg: Reg) (index: Reg) (scale: int) (disp: int8) (src: Reg) =
    let s = match scale with 1 -> 0 | 2 -> 1 | 4 -> 2 | 8 -> 3 | _ -> failwithf "Invalid scale %d" scale
    [| rex 1 (if int src >= 8 then 1 else 0) (if int index >= 8 then 1 else 0) (if int baseReg >= 8 then 1 else 0)
       0x89uy; modrm 0b01 (lo src) 0b100
       byte ((s <<< 6) ||| ((lo index) <<< 3) ||| lo baseReg)
       byte disp |]

/// MOVSXD r64, [base + index*scale + disp8]
let movsxdRegMemSibDisp8 (dst: Reg) (baseReg: Reg) (index: Reg) (scale: int) (disp: int8) =
    let s = match scale with 1 -> 0 | 2 -> 1 | 4 -> 2 | 8 -> 3 | _ -> failwithf "Invalid scale %d" scale
    [| 0x48uy ||| (if int dst >= 8 then 0x04uy else 0uy)
               ||| (if int index >= 8 then 0x02uy else 0uy)
               ||| (if int baseReg >= 8 then 0x01uy else 0uy)
       0x63uy; modrm 0b01 (lo dst) 0b100
       byte ((s <<< 6) ||| ((lo index) <<< 3) ||| lo baseReg)
       byte disp |]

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

/// AND r64, sign-extended imm8 when possible, otherwise imm32.
let andImmBest (dst: Reg) (imm: int32) =
    if imm >= -128 && imm <= 127 then
        Array.append (extOp 0x83uy 4 dst) [| byte (imm &&& 0xFF) |]
    else
        andImm32 dst imm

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

/// SAR r64, CL  (0xD3 /7) — arithmetic shift right (sign-extending)
let sarRegCl (dst: Reg) = extOp 0xD3uy 7 dst

/// SHR r64, imm8  (0xC1 /5)
let shrRegImm8 (dst: Reg) (imm: byte) =
    Array.append (extOp 0xC1uy 5 dst) [| imm |]

// ============================================================================
// 32-bit ALU operations (no REX.W — operand size defaults to 32-bit)
// ============================================================================

/// 32-bit register-register op helper (like rrOp but with optRex instead of REX.W)
let inline private rrOp32 op (dst: Reg) (src: Reg) =
    let r = optRex src (enum 0) dst
    if r <> 0uy then [| r; op; modrm 0b11 (lo src) (lo dst) |]
    else [| op; modrm 0b11 (lo src) (lo dst) |]

/// 32-bit opcode extension helper (like extOp but without REX.W)
let inline private extOp32 op ext (r: Reg) =
    let rx = optRex (enum 0) (enum 0) r
    if rx <> 0uy then [| rx; op; modrm 0b11 ext (lo r) |]
    else [| op; modrm 0b11 ext (lo r) |]

/// 32-bit 0F-prefixed register-register op helper (like rr2Op but without REX.W)
let inline private rr2Op32 op (dst: Reg) (src: Reg) =
    let r = optRex dst (enum 0) src
    if r <> 0uy then [| r; 0x0Fuy; op; modrm 0b11 (lo dst) (lo src) |]
    else [| 0x0Fuy; op; modrm 0b11 (lo dst) (lo src) |]

/// SUB r32, r32
let subRegReg32 (dst: Reg) (src: Reg) = rrOp32 0x29uy dst src

/// IMUL r32, r32  (2-byte opcode 0F AF)
let imulRegReg32 (dst: Reg) (src: Reg) = rr2Op32 0xAFuy dst src

/// AND r32, r32
let andRegReg32 (dst: Reg) (src: Reg) = rrOp32 0x21uy dst src

/// OR r32, r32
let orRegReg32 (dst: Reg) (src: Reg) = rrOp32 0x09uy dst src

/// XOR r32, r32
let xorRegReg32 (dst: Reg) (src: Reg) = rrOp32 0x31uy dst src

/// SHL r32, CL  (0xD3 /4, 32-bit)
let shlRegCl32 (dst: Reg) = extOp32 0xD3uy 4 dst

/// SHL r32, imm8  (0xC1 /4, 32-bit)
let shlRegImm8_32 (dst: Reg) (imm: byte) =
    Array.append (extOp32 0xC1uy 4 dst) [| imm |]

/// SHR r32, CL  (0xD3 /5, 32-bit, logical)
let shrRegCl32 (dst: Reg) = extOp32 0xD3uy 5 dst

/// SHR r32, imm8  (0xC1 /5, 32-bit, logical)
let shrRegImm8_32 (dst: Reg) (imm: byte) =
    Array.append (extOp32 0xC1uy 5 dst) [| imm |]

/// SAR r32, CL  (0xD3 /7, 32-bit, arithmetic)
let sarRegCl32 (dst: Reg) = extOp32 0xD3uy 7 dst

/// SAR r32, imm8  (0xC1 /7, 32-bit, arithmetic)
let sarRegImm8_32 (dst: Reg) (imm: byte) =
    Array.append (extOp32 0xC1uy 7 dst) [| imm |]

/// CMP r32, r32
let cmpRegReg32 (dst: Reg) (src: Reg) = rrOp32 0x39uy dst src

// ============================================================================
// SSE2 instructions (for float intrinsics)
// ============================================================================

/// XMM registers (only xmm0/xmm1 used as scratch)
type Xmm = Xmm0 = 0 | Xmm1 = 1

/// MOVQ xmm, r64 — Move GP register bits to XMM (66 REX.W 0F 6E /r)
let movqXmmReg (xmm: Xmm) (src: Reg) : byte[] =
    [| 0x66uy; rex 1 (int xmm >>> 3) 0 (hi src); 0x0Fuy; 0x6Euy;
       modrm 0b11 (int xmm &&& 7) (lo src) |]

/// MOVQ r64, xmm — Move XMM bits to GP register (66 REX.W 0F 7E /r)
let movqRegXmm (dst: Reg) (xmm: Xmm) : byte[] =
    [| 0x66uy; rex 1 (int xmm >>> 3) 0 (hi dst); 0x0Fuy; 0x7Euy;
       modrm 0b11 (int xmm &&& 7) (lo dst) |]

/// MOVSD xmm, [reg+disp8] — Load scalar double from memory (F2 0F 10 /r)
let movsdXmmMemDisp8 (xmm: Xmm) (baseReg: Reg) (disp: int8) : byte[] =
    [| 0xF2uy; rex 0 (int xmm >>> 3) 0 (hi baseReg); 0x0Fuy; 0x10uy;
       modrm 0b01 (int xmm &&& 7) (lo baseReg); byte disp |]

/// SQRTSD xmm0, xmm0 — Square root of double (F2 0F 51 C0)
let sqrtsdXmm0 () : byte[] =
    [| 0xF2uy; 0x0Fuy; 0x51uy; 0xC0uy |]

/// CVTSI2SD xmm, r64 — Convert int64 to double (F2 REX.W 0F 2A /r)
let cvtsi2sdXmmReg (xmm: Xmm) (src: Reg) : byte[] =
    [| 0xF2uy; rex 1 (int xmm >>> 3) 0 (hi src); 0x0Fuy; 0x2Auy;
       modrm 0b11 (int xmm &&& 7) (lo src) |]

/// CVTTSD2SI r64, xmm — Convert with truncation double to int64 (F2 REX.W 0F 2C /r)
let cvttsd2siRegXmm (dst: Reg) (src: Xmm) : byte[] =
    [| 0xF2uy; rex 1 (hi dst) 0 (int src >>> 3); 0x0Fuy; 0x2Cuy;
       modrm 0b11 (lo dst) (int src &&& 7) |]

/// UCOMISD xmm, xmm — Unordered compare scalar double, sets CF/ZF/PF (66 0F 2E /r)
let ucomisd (xmm1: Xmm) (xmm2: Xmm) : byte[] =
    [| 0x66uy; 0x0Fuy; 0x2Euy; modrm 0b11 (int xmm1 &&& 7) (int xmm2 &&& 7) |]

/// DIVSD xmm, xmm — Divide scalar double (F2 0F 5E /r)
/// ADDSD xmm, xmm — Add scalar double (F2 0F 58 /r)
let addsdXmmXmm (dst: Xmm) (src: Xmm) : byte[] =
    [| 0xF2uy; 0x0Fuy; 0x58uy; modrm 0b11 (int dst &&& 7) (int src &&& 7) |]

/// SUBSD xmm, xmm — Subtract scalar double (F2 0F 5C /r)
let subsdXmmXmm (dst: Xmm) (src: Xmm) : byte[] =
    [| 0xF2uy; 0x0Fuy; 0x5Cuy; modrm 0b11 (int dst &&& 7) (int src &&& 7) |]

/// MULSD xmm, xmm — Multiply scalar double (F2 0F 59 /r)
let mulsdXmmXmm (dst: Xmm) (src: Xmm) : byte[] =
    [| 0xF2uy; 0x0Fuy; 0x59uy; modrm 0b11 (int dst &&& 7) (int src &&& 7) |]

/// DIVSD xmm, xmm — Divide scalar double (F2 0F 5E /r)
let divsdXmmXmm (dst: Xmm) (src: Xmm) : byte[] =
    [| 0xF2uy; 0x0Fuy; 0x5Euy; modrm 0b11 (int dst &&& 7) (int src &&& 7) |]

// ============================================================================
// SSE single-precision (f32) instructions
// ============================================================================

/// MOVD xmm, r32 — Move 32-bit GP to XMM (66 0F 6E /r, NO REX.W)
let movdXmmReg32 (xmm: Xmm) (src: Reg) : byte[] =
    [| 0x66uy; 0x0Fuy; 0x6Euy; modrm 0b11 (int xmm &&& 7) (lo src) |]

/// MOVD r32, xmm — Move XMM low 32 bits to GP (66 0F 7E /r, NO REX.W)
let movdReg32Xmm (dst: Reg) (xmm: Xmm) : byte[] =
    [| 0x66uy; 0x0Fuy; 0x7Euy; modrm 0b11 (int xmm &&& 7) (lo dst) |]

/// ADDSS xmm, xmm — Add scalar single (F3 0F 58 /r)
let addssXmmXmm (dst: Xmm) (src: Xmm) : byte[] =
    [| 0xF3uy; 0x0Fuy; 0x58uy; modrm 0b11 (int dst &&& 7) (int src &&& 7) |]

/// SUBSS xmm, xmm — Subtract scalar single (F3 0F 5C /r)
let subssXmmXmm (dst: Xmm) (src: Xmm) : byte[] =
    [| 0xF3uy; 0x0Fuy; 0x5Cuy; modrm 0b11 (int dst &&& 7) (int src &&& 7) |]

/// MULSS xmm, xmm — Multiply scalar single (F3 0F 59 /r)
let mulssXmmXmm (dst: Xmm) (src: Xmm) : byte[] =
    [| 0xF3uy; 0x0Fuy; 0x59uy; modrm 0b11 (int dst &&& 7) (int src &&& 7) |]

/// DIVSS xmm, xmm — Divide scalar single (F3 0F 5E /r)
let divssXmmXmm (dst: Xmm) (src: Xmm) : byte[] =
    [| 0xF3uy; 0x0Fuy; 0x5Euy; modrm 0b11 (int dst &&& 7) (int src &&& 7) |]

/// SQRTSS xmm, xmm — Square root scalar single (F3 0F 51 /r)
let sqrtssXmm (dst: Xmm) (src: Xmm) : byte[] =
    [| 0xF3uy; 0x0Fuy; 0x51uy; modrm 0b11 (int dst &&& 7) (int src &&& 7) |]

/// UCOMISS xmm, xmm — Unordered compare scalar single (0F 2E /r)
let ucomiss (xmm1: Xmm) (xmm2: Xmm) : byte[] =
    [| 0x0Fuy; 0x2Euy; modrm 0b11 (int xmm1 &&& 7) (int xmm2 &&& 7) |]

/// CVTSI2SS xmm, r64 — Convert int64 to float32 (F3 REX.W 0F 2A /r)
let cvtsi2ssXmmReg (xmm: Xmm) (src: Reg) : byte[] =
    [| 0xF3uy; rex 1 (int xmm >>> 3) 0 (hi src); 0x0Fuy; 0x2Auy;
       modrm 0b11 (int xmm &&& 7) (lo src) |]

/// CVTTSS2SI r64, xmm — Truncate float32 to int64 (F3 REX.W 0F 2C /r)
let cvttss2siRegXmm (dst: Reg) (src: Xmm) : byte[] =
    [| 0xF3uy; rex 1 (hi dst) 0 (int src >>> 3); 0x0Fuy; 0x2Cuy;
       modrm 0b11 (lo dst) (int src &&& 7) |]

/// CVTSS2SD xmm, xmm — Promote float32 to float64 (F3 0F 5A /r)
let cvtss2sdXmm (dst: Xmm) (src: Xmm) : byte[] =
    [| 0xF3uy; 0x0Fuy; 0x5Auy; modrm 0b11 (int dst &&& 7) (int src &&& 7) |]

/// CVTSD2SS xmm, xmm — Demote float64 to float32 (F2 0F 5A /r)
let cvtsd2ssXmm (dst: Xmm) (src: Xmm) : byte[] =
    [| 0xF2uy; 0x0Fuy; 0x5Auy; modrm 0b11 (int dst &&& 7) (int src &&& 7) |]

/// MINSS xmm, xmm — Minimum scalar single (F3 0F 5D /r)
let minssXmmXmm (dst: Xmm) (src: Xmm) : byte[] =
    [| 0xF3uy; 0x0Fuy; 0x5Duy; modrm 0b11 (int dst &&& 7) (int src &&& 7) |]

/// MAXSS xmm, xmm — Maximum scalar single (F3 0F 5F /r)
let maxssXmmXmm (dst: Xmm) (src: Xmm) : byte[] =
    [| 0xF3uy; 0x0Fuy; 0x5Fuy; modrm 0b11 (int dst &&& 7) (int src &&& 7) |]

// ============================================================================
// SSE additional f64 instructions
// ============================================================================

/// MINSD xmm, xmm — Minimum scalar double (F2 0F 5D /r)
let minsdXmmXmm (dst: Xmm) (src: Xmm) : byte[] =
    [| 0xF2uy; 0x0Fuy; 0x5Duy; modrm 0b11 (int dst &&& 7) (int src &&& 7) |]

/// MAXSD xmm, xmm — Maximum scalar double (F2 0F 5F /r)
let maxsdXmmXmm (dst: Xmm) (src: Xmm) : byte[] =
    [| 0xF2uy; 0x0Fuy; 0x5Fuy; modrm 0b11 (int dst &&& 7) (int src &&& 7) |]

// ============================================================================
// SSE4.1 rounding instructions
// ============================================================================

/// ROUNDSD xmm, xmm, imm8 — Round scalar double (66 0F 3A 0B /r imm8)
/// mode: 0x08=nearest, 0x09=floor, 0x0A=ceil, 0x0B=truncate (bit 3 suppresses exceptions)
let roundsdXmm (dst: Xmm) (src: Xmm) (mode: byte) : byte[] =
    [| 0x66uy; 0x0Fuy; 0x3Auy; 0x0Buy; modrm 0b11 (int dst &&& 7) (int src &&& 7); mode |]

/// ROUNDSS xmm, xmm, imm8 — Round scalar single (66 0F 3A 0A /r imm8)
let roundssXmm (dst: Xmm) (src: Xmm) (mode: byte) : byte[] =
    [| 0x66uy; 0x0Fuy; 0x3Auy; 0x0Auy; modrm 0b11 (int dst &&& 7) (int src &&& 7); mode |]

// ============================================================================
// Integer bit manipulation instructions
// ============================================================================

/// BSF r64, r64 — Bit scan forward (REX.W 0F BC /r)
let bsfRegReg (dst: Reg) (src: Reg) = rr2Op 0xBCuy dst src

/// BSR r64, r64 — Bit scan reverse (REX.W 0F BD /r)
let bsrRegReg (dst: Reg) (src: Reg) = rr2Op 0xBDuy dst src

/// BSF r32, r32 — Bit scan forward 32-bit (0F BC /r)
let bsfRegReg32 (dst: Reg) (src: Reg) = rr2Op32 0xBCuy dst src

/// BSR r32, r32 — Bit scan reverse 32-bit (0F BD /r)
let bsrRegReg32 (dst: Reg) (src: Reg) = rr2Op32 0xBDuy dst src

/// POPCNT r64, r64 — Population count (F3 REX.W 0F B8 /r)
let popcntRegReg (dst: Reg) (src: Reg) : byte[] =
    [| 0xF3uy; rex 1 (hi dst) 0 (hi src); 0x0Fuy; 0xB8uy;
       modrm 0b11 (lo dst) (lo src) |]

/// POPCNT r32, r32 — Population count 32-bit (F3 0F B8 /r)
let popcntRegReg32 (dst: Reg) (src: Reg) : byte[] =
    let r = optRex dst (enum 0) src
    if r <> 0uy then [| 0xF3uy; r; 0x0Fuy; 0xB8uy; modrm 0b11 (lo dst) (lo src) |]
    else [| 0xF3uy; 0x0Fuy; 0xB8uy; modrm 0b11 (lo dst) (lo src) |]

/// ROL r64, CL — Rotate left 64-bit (REX.W D3 /0)
let rolRegCl (dst: Reg) = extOp 0xD3uy 0 dst

/// ROR r64, CL — Rotate right 64-bit (REX.W D3 /1)
let rorRegCl (dst: Reg) = extOp 0xD3uy 1 dst

/// ROL r32, CL — Rotate left 32-bit (D3 /0)
let rolRegCl32 (dst: Reg) = extOp32 0xD3uy 0 dst

/// ROR r32, CL — Rotate right 32-bit (D3 /1)
let rorRegCl32 (dst: Reg) = extOp32 0xD3uy 1 dst

/// DIV r64 — Unsigned divide RDX:RAX by r64 (REX.W F7 /6)
let divReg (divisor: Reg) = extOp 0xF7uy 6 divisor

/// IDIV r32 — Signed divide EDX:EAX by r32 (F7 /7, 32-bit)
let idivReg32 (divisor: Reg) = extOp32 0xF7uy 7 divisor

/// CDQ — Sign-extend EAX to EDX:EAX (99h, 32-bit)
let cdq () = [| 0x99uy |]

// ============================================================================
// Atomic memory-register operations (1 / 2 / 4 / 8-byte widths)
// ============================================================================

/// Shared encoder for [baseReg], reg operations across widths 1, 2, 4, 8:
/// [F0] [66] [REX] [0F] opcode ModRM [SIB] [disp8]
let private memRegSizedOp (hasLock: bool) (has0F: bool) (op8: byte) (opWide: byte) (width: int) (baseReg: Reg) (reg: Reg) : byte[] =
    match width with
    | 1 | 2 | 4 | 8 -> ()
    | _ -> invalidArg (nameof width) (sprintf "Invalid atomic operand width %d (expected 1, 2, 4, or 8)" width)

    let needsRex =
        width = 8
        || hi reg <> 0
        || hi baseReg <> 0
        || (width = 1 && int reg >= 4)

    let baseLo = lo baseReg
    let needsSib = baseLo = 4
    let needsDisp0 = baseLo = 5
    let md = if needsDisp0 then 0b01 else 0b00

    let len =
        (if hasLock then 1 else 0)
        + (if width = 2 then 1 else 0)
        + (if needsRex then 1 else 0)
        + (if has0F then 1 else 0)
        + 2
        + (if needsSib then 1 else 0)
        + (if needsDisp0 then 1 else 0)

    let arr = Array.zeroCreate<byte> len
    let mutable i = 0
    if hasLock then
        arr.[i] <- 0xF0uy
        i <- i + 1
    if width = 2 then
        arr.[i] <- 0x66uy
        i <- i + 1
    if needsRex then
        let w = if width = 8 then 1 else 0
        arr.[i] <- rex w (hi reg) 0 (hi baseReg)
        i <- i + 1
    if has0F then
        arr.[i] <- 0x0Fuy
        i <- i + 1
    arr.[i] <- if width = 1 then op8 else opWide
    arr.[i + 1] <- modrm md (lo reg) baseLo
    i <- i + 2
    if needsSib then
        arr.[i] <- 0x24uy
        i <- i + 1
    if needsDisp0 then
        arr.[i] <- 0x00uy
    arr

/// LOCK XADD [baseReg], srcReg (width = 1, 2, 4, or 8)
let lockXaddMemReg (width: int) (baseReg: Reg) (srcReg: Reg) : byte[] =
    memRegSizedOp true true 0xC0uy 0xC1uy width baseReg srcReg

/// XCHG [baseReg], srcReg (width = 1, 2, 4, or 8; implicit LOCK on memory)
let xchgMemReg (width: int) (baseReg: Reg) (srcReg: Reg) : byte[] =
    memRegSizedOp false false 0x86uy 0x87uy width baseReg srcReg

/// LOCK CMPXCHG [baseReg], replacementReg (width = 1, 2, 4, or 8; implicit RAX/EAX/AX/AL comparand)
let lockCmpxchgMemReg (width: int) (baseReg: Reg) (replacementReg: Reg) : byte[] =
    memRegSizedOp true true 0xB0uy 0xB1uy width baseReg replacementReg

/// PAUSE — spin-wait hint (F3 90)
let pause () : byte[] = [| 0xF3uy; 0x90uy |]

// ============================================================================
// Agent extension sections (AArch64 port). An emitter that needs an x64
// instruction with no named encoder here adds one ONLY directly above its own
// marker (Edit anchored on that marker line). Each new encoder keeps x64
// semantics and must implement both targets:
//     if Target.isArm64 () then <AArch64 sequence via Arm64Asm> else <x64 bytes>
// See docs/AARCH64-PORT.md.
// ============================================================================

// --- section: isa ---
// --- end section: isa ---
// --- section: runtime ---
// --- end section: runtime ---
// --- section: lowcodegen ---
// --- end section: lowcodegen ---
// --- section: fsharp ---
// --- end section: fsharp ---
// --- section: jscompile ---
// --- end section: jscompile ---
// --- section: baselinev4 ---
// --- end section: baselinev4 ---
// --- section: wasm ---
// --- end section: wasm ---
