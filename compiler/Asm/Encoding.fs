/// x86-64 instruction encoding
module Js.Asm.Encoding

open Js.Asm.BinaryWriter

/// x64 registers
type Reg =
    | RAX = 0  | RCX = 1  | RDX = 2  | RBX = 3
    | RSP = 4  | RBP = 5  | RSI = 6  | RDI = 7
    | R8  = 8  | R9  = 9  | R10 = 10 | R11 = 11
    | R12 = 12 | R13 = 13 | R14 = 14 | R15 = 15

module Reg =
    let inline code (r: Reg) = int r
    let inline low3 (r: Reg) = (int r) &&& 0x7
    let inline rexBit (r: Reg) = if int r >= 8 then 1 else 0

/// REX prefix builder
let inline rex w r x b =
    byte (0x40 ||| (w <<< 3) ||| (r <<< 2) ||| (x <<< 1) ||| b)

/// ModR/M byte builder
let inline modrm md reg rm =
    byte ((md <<< 6) ||| ((reg &&& 0x7) <<< 3) ||| (rm &&& 0x7))

/// x64 instruction encodings
module X64 =
    let inline private writeInt32LE (arr: byte[]) offset (value: int32) =
        let u = uint32 value
        arr.[offset] <- byte u
        arr.[offset + 1] <- byte (u >>> 8)
        arr.[offset + 2] <- byte (u >>> 16)
        arr.[offset + 3] <- byte (u >>> 24)

    /// MOV r64, imm64 (movabs)
    let movImm64 (dst: Reg) (imm: uint64) =
        let arr = Array.zeroCreate 10
        arr.[0] <- rex 1 0 0 (Reg.rexBit dst)
        arr.[1] <- byte (0xB8 + Reg.low3 dst)
        arr.[2] <- byte imm
        arr.[3] <- byte (imm >>> 8)
        arr.[4] <- byte (imm >>> 16)
        arr.[5] <- byte (imm >>> 24)
        arr.[6] <- byte (imm >>> 32)
        arr.[7] <- byte (imm >>> 40)
        arr.[8] <- byte (imm >>> 48)
        arr.[9] <- byte (imm >>> 56)
        arr

    /// MOV r64, r64
    let movRegReg (dst: Reg) (src: Reg) =
        let arr = Array.zeroCreate 3
        arr.[0] <- rex 1 (Reg.rexBit src) 0 (Reg.rexBit dst)
        arr.[1] <- 0x89uy
        arr.[2] <- modrm 0b11 (Reg.low3 src) (Reg.low3 dst)
        arr

    /// MOV r32, imm32 (zero-extends to r64)
    let movImm32 (dst: Reg) (imm: uint32) =
        let rexBit = Reg.rexBit dst
        let len = if rexBit = 1 then 6 else 5
        let arr = Array.zeroCreate<byte> len
        let offset = if rexBit = 1 then arr.[0] <- rex 0 0 0 1; 1 else 0
        arr.[offset] <- byte (0xB8 + Reg.low3 dst)
        arr.[offset + 1] <- byte imm
        arr.[offset + 2] <- byte (imm >>> 8)
        arr.[offset + 3] <- byte (imm >>> 16)
        arr.[offset + 4] <- byte (imm >>> 24)
        arr

    /// ADD r64, r64
    let addRegReg (dst: Reg) (src: Reg) =
        [| rex 1 (Reg.rexBit src) 0 (Reg.rexBit dst)
           0x01uy
           modrm 0b11 (Reg.low3 src) (Reg.low3 dst) |]

    /// ADD r32, r32 (32-bit, no REX.W)
    let addRegReg32 (dst: Reg) (src: Reg) =
        bytes (fun b ->
            let needsRex = Reg.rexBit src = 1 || Reg.rexBit dst = 1
            if needsRex then
                b.WriteByte(rex 0 (Reg.rexBit src) 0 (Reg.rexBit dst))
            b.WriteByte(0x01uy)
            b.WriteByte(modrm 0b11 (Reg.low3 src) (Reg.low3 dst)))

    /// SUB r64, r64
    let subRegReg (dst: Reg) (src: Reg) =
        [| rex 1 (Reg.rexBit src) 0 (Reg.rexBit dst)
           0x29uy
           modrm 0b11 (Reg.low3 src) (Reg.low3 dst) |]

    /// ADD r32, imm32 (32-bit, no REX.W)
    let addImm32_32 (dst: Reg) (imm: int32) =
        bytes (fun b ->
            if Reg.rexBit dst = 1 then
                b.WriteByte(rex 0 0 0 1)
            b.WriteByte(0x81uy)
            b.WriteByte(modrm 0b11 0 (Reg.low3 dst))
            b.WriteInt32LE(imm))

    /// ALU EAX, immediate: group-1 sign-extended imm8 or the one-byte
    /// accumulator opcode (05/0D/25/2D/35) followed by imm32.
    let aluEaxImm (ext: int) (imm: int32) =
        if imm >= -128 && imm <= 127 then [| 0x83uy; modrm 3 ext 0; byte imm |]
        else
            let arr = Array.zeroCreate<byte> 5
            arr.[0] <- byte (5 + (ext <<< 3))
            writeInt32LE arr 1 imm
            arr

    let imulEaxImm (imm: int32) =
        if imm >= -128 && imm <= 127 then [| 0x6Buy; 0xC0uy; byte imm |]
        else
            let arr = Array.zeroCreate<byte> 6
            arr.[0] <- 0x69uy
            arr.[1] <- 0xC0uy
            writeInt32LE arr 2 imm
            arr

    /// SUB r64, imm32
    let subImm32 (dst: Reg) (imm: int32) =
        let arr = Array.zeroCreate<byte> 7
        arr.[0] <- rex 1 0 0 (Reg.rexBit dst)
        arr.[1] <- 0x81uy
        arr.[2] <- modrm 0b11 5 (Reg.low3 dst)
        writeInt32LE arr 3 imm
        arr

    /// SUB r64, sign-extended imm8 when possible, otherwise imm32.
    let subImmBest (dst: Reg) (imm: int32) =
        if imm >= -128 && imm <= 127 then
            bytes (fun b ->
                b.WriteByte(rex 1 0 0 (Reg.rexBit dst))
                b.WriteByte(0x83uy)
                b.WriteByte(modrm 0b11 5 (Reg.low3 dst))
                b.WriteByte(byte (imm &&& 0xFF)))
        else
            subImm32 dst imm

    /// ADD r64, imm32
    let addImm32 (dst: Reg) (imm: int32) =
        let arr = Array.zeroCreate<byte> 7
        arr.[0] <- rex 1 0 0 (Reg.rexBit dst)
        arr.[1] <- 0x81uy
        arr.[2] <- modrm 0b11 0 (Reg.low3 dst)
        writeInt32LE arr 3 imm
        arr

    /// ADD r64, sign-extended imm8 when possible, otherwise imm32.
    let addImmBest (dst: Reg) (imm: int32) =
        if imm >= -128 && imm <= 127 then
            bytes (fun b ->
                b.WriteByte(rex 1 0 0 (Reg.rexBit dst))
                b.WriteByte(0x83uy)
                b.WriteByte(modrm 0b11 0 (Reg.low3 dst))
                b.WriteByte(byte (imm &&& 0xFF)))
        else
            addImm32 dst imm

    /// XOR r64, r64 (useful for zeroing)
    let xorRegReg (dst: Reg) (src: Reg) =
        [| rex 1 (Reg.rexBit src) 0 (Reg.rexBit dst)
           0x31uy
           modrm 0b11 (Reg.low3 src) (Reg.low3 dst) |]

    /// RET
    let ret () = [| 0xC3uy |]

    /// CALL r64 (indirect call through register)
    let callReg (r: Reg) =
        bytes (fun b ->
            if Reg.rexBit r = 1 then
                b.WriteByte(0x41uy)  // REX.B for r8-r15
            b.WriteByte(0xFFuy)      // Opcode
            b.WriteByte(modrm 0b11 0b010 (Reg.low3 r)))  // Mod=11, Opcode ext=2, R/M=reg

    /// PUSH r64
    let push (r: Reg) =
        bytes (fun b ->
            if Reg.rexBit r = 1 then
                b.WriteByte(rex 0 0 0 1)
            b.WriteByte(byte (0x50 + Reg.low3 r)))

    /// POP r64
    let pop (r: Reg) =
        bytes (fun b ->
            if Reg.rexBit r = 1 then
                b.WriteByte(rex 0 0 0 1)
            b.WriteByte(byte (0x58 + Reg.low3 r)))

    /// CALL rel32
    let callRel32 (offset: int32) =
        let arr = Array.zeroCreate<byte> 5
        arr.[0] <- 0xE8uy
        writeInt32LE arr 1 offset
        arr

    /// JMP rel32
    let jmpRel32 (offset: int32) =
        let arr = Array.zeroCreate<byte> 5
        arr.[0] <- 0xE9uy
        writeInt32LE arr 1 offset
        arr

    /// JMP rel8 (short)
    let jmpRel8 (offset: int8) =
        [| 0xEBuy; byte offset |]

    /// CMP r64, r64
    let cmpRegReg (a: Reg) (b: Reg) =
        [| rex 1 (Reg.rexBit b) 0 (Reg.rexBit a)
           0x39uy
           modrm 0b11 (Reg.low3 b) (Reg.low3 a) |]

    /// CMP r32, r32 (32-bit compare, uses bit 31 as sign bit)
    let cmpRegReg32 (a: Reg) (b: Reg) =
        bytes (fun bb ->
            let needsRex = Reg.rexBit a = 1 || Reg.rexBit b = 1
            if needsRex then
                bb.WriteByte(rex 0 (Reg.rexBit b) 0 (Reg.rexBit a))
            bb.WriteByte(0x39uy)
            bb.WriteByte(modrm 0b11 (Reg.low3 b) (Reg.low3 a)))

    /// TEST r64, r64
    let testRegReg (a: Reg) (b: Reg) =
        [| rex 1 (Reg.rexBit b) 0 (Reg.rexBit a)
           0x85uy
           modrm 0b11 (Reg.low3 b) (Reg.low3 a) |]

    /// Jcc rel32: 0F <cc> <rel32>. The condition is the low byte of the 0F xx
    /// pair (0x84 JE, 0x85 JNE, 0x80 JO, 0x8C JL, 0x8D JGE, 0x8E JLE, 0x83 JAE).
    let private jccRel32 (opcode: byte) (offset: int32) =
        let arr = Array.zeroCreate<byte> 6
        arr.[0] <- 0x0Fuy
        arr.[1] <- opcode
        writeInt32LE arr 2 offset
        arr

    /// JE rel32 (jump if equal)
    let jeRel32 (offset: int32) = jccRel32 0x84uy offset

    /// JNE rel32 (jump if not equal)
    let jneRel32 (offset: int32) = jccRel32 0x85uy offset

    /// JO rel32 (jump if overflow)
    let joRel32 (offset: int32) = jccRel32 0x80uy offset

    /// JL rel32 (jump if less, signed)
    let jlRel32 (offset: int32) = jccRel32 0x8Cuy offset

    /// JGE rel32 (jump if greater or equal, signed)
    let jgeRel32 (offset: int32) = jccRel32 0x8Duy offset

    /// JLE rel32 (jump if less or equal, signed)
    let jleRel32 (offset: int32) = jccRel32 0x8Euy offset

    /// JAE rel32 (jump if above or equal, unsigned; carry clear)
    let jaeRel32 (offset: int32) = jccRel32 0x83uy offset

    /// IMUL r64, r64
    let imulRegReg (dst: Reg) (src: Reg) =
        bytes (fun b ->
            b.WriteByte(rex 1 (Reg.rexBit dst) 0 (Reg.rexBit src))
            b.WriteByte(0x0Fuy)
            b.WriteByte(0xAFuy)
            b.WriteByte(modrm 0b11 (Reg.low3 dst) (Reg.low3 src)))

    /// NOP
    let nop () = [| 0x90uy |]

    /// INT3 (breakpoint)
    let int3 () = [| 0xCCuy |]

    /// SHR r64, imm8 (shift right by immediate)
    let shrImm (dst: Reg) (imm: int) =
        bytes (fun b ->
            b.WriteByte(rex 1 0 0 (Reg.rexBit dst))
            b.WriteByte(0xC1uy)
            b.WriteByte(modrm 0b11 5 (Reg.low3 dst))  // /5 = SHR
            b.WriteByte(byte imm))

    /// SAR r64, imm8 (arithmetic shift right by immediate)
    let sarImm (dst: Reg) (imm: int) =
        bytes (fun b ->
            b.WriteByte(rex 1 0 0 (Reg.rexBit dst))
            b.WriteByte(0xC1uy)
            b.WriteByte(modrm 0b11 7 (Reg.low3 dst))  // /7 = SAR
            b.WriteByte(byte imm))

    /// SHL r64, imm8 (shift left by immediate)
    let shlImm (dst: Reg) (imm: int) =
        bytes (fun b ->
            b.WriteByte(rex 1 0 0 (Reg.rexBit dst))
            b.WriteByte(0xC1uy)
            b.WriteByte(modrm 0b11 4 (Reg.low3 dst))  // /4 = SHL
            b.WriteByte(byte imm))

    /// OR r64, imm32
    let orImm32 (dst: Reg) (imm: int32) =
        bytes (fun b ->
            b.WriteByte(rex 1 0 0 (Reg.rexBit dst))
            b.WriteByte(0x81uy)
            b.WriteByte(modrm 0b11 1 (Reg.low3 dst))  // /1 = OR
            b.WriteInt32LE(imm))

    /// OR r64, sign-extended imm8 when possible, otherwise imm32.
    let orImmBest (dst: Reg) (imm: int32) =
        if imm >= -128 && imm <= 127 then
            bytes (fun b ->
                b.WriteByte(rex 1 0 0 (Reg.rexBit dst))
                b.WriteByte(0x83uy)
                b.WriteByte(modrm 0b11 1 (Reg.low3 dst))  // /1 = OR
                b.WriteByte(byte (imm &&& 0xFF)))
        else
            orImm32 dst imm

    /// CMP r64, imm32
    let cmpImm32 (dst: Reg) (imm: int32) =
        let arr = Array.zeroCreate<byte> 7
        arr.[0] <- rex 1 0 0 (Reg.rexBit dst)
        arr.[1] <- 0x81uy
        arr.[2] <- modrm 0b11 7 (Reg.low3 dst)  // /7 = CMP
        writeInt32LE arr 3 imm
        arr

    /// CMP r64, sign-extended imm8 when possible, otherwise imm32.
    let cmpImmBest (dst: Reg) (imm: int32) =
        if imm >= -128 && imm <= 127 then
            bytes (fun b ->
                b.WriteByte(rex 1 0 0 (Reg.rexBit dst))
                b.WriteByte(0x83uy)
                b.WriteByte(modrm 0b11 7 (Reg.low3 dst))  // /7 = CMP
                b.WriteByte(byte (imm &&& 0xFF)))
        else
            cmpImm32 dst imm

    /// CMOVE r64, r64 (conditional move if equal/zero)
    let cmove (dst: Reg) (src: Reg) =
        bytes (fun b ->
            b.WriteByte(rex 1 (Reg.rexBit dst) 0 (Reg.rexBit src))
            b.WriteByte(0x0Fuy)
            b.WriteByte(0x44uy)
            b.WriteByte(modrm 0b11 (Reg.low3 dst) (Reg.low3 src)))

    /// CMOVNE r64, r64 (conditional move if not equal/not zero)
    let cmovne (dst: Reg) (src: Reg) =
        bytes (fun b ->
            b.WriteByte(rex 1 (Reg.rexBit dst) 0 (Reg.rexBit src))
            b.WriteByte(0x0Fuy)
            b.WriteByte(0x45uy)
            b.WriteByte(modrm 0b11 (Reg.low3 dst) (Reg.low3 src)))

    /// CMOVL r64, r64 (conditional move if less, signed)
    let cmovl (dst: Reg) (src: Reg) =
        bytes (fun b ->
            b.WriteByte(rex 1 (Reg.rexBit dst) 0 (Reg.rexBit src))
            b.WriteByte(0x0Fuy)
            b.WriteByte(0x4Cuy)
            b.WriteByte(modrm 0b11 (Reg.low3 dst) (Reg.low3 src)))

    /// CMOVGE r64, r64 (conditional move if greater or equal, signed)
    let cmovge (dst: Reg) (src: Reg) =
        bytes (fun b ->
            b.WriteByte(rex 1 (Reg.rexBit dst) 0 (Reg.rexBit src))
            b.WriteByte(0x0Fuy)
            b.WriteByte(0x4Duy)
            b.WriteByte(modrm 0b11 (Reg.low3 dst) (Reg.low3 src)))

    /// MOV r32, r32 (zero-extends to 64-bit, clearing upper 32 bits)
    let truncate32 (r: Reg) =
        let rbit = Reg.rexBit r
        bytes (fun b ->
            if rbit = 1 then b.WriteByte(rex 0 rbit 0 rbit)
            b.WriteByte(0x89uy)
            b.WriteByte(modrm 0b11 (Reg.low3 r) (Reg.low3 r)))

    /// MOVSXD r64, r32 (sign-extend 32-bit to 64-bit)
    let movsxd (r: Reg) =
        bytes (fun b ->
            b.WriteByte(rex 1 (Reg.rexBit r) 0 (Reg.rexBit r))
            b.WriteByte(0x63uy)
            b.WriteByte(modrm 0b11 (Reg.low3 r) (Reg.low3 r)))

/// Code buffer for building functions
type CodeBuffer(?capacity: int) =
    let mutable buffer =
        let initialCapacity = defaultArg capacity 256
        Array.zeroCreate<byte> (max 256 initialCapacity)
    let mutable position = 0
    let addressPatches = ResizeArray<int * int64>()
    let movAddressPatches = ResizeArray<int * int64 * Reg>()

    let ensureCapacity additionalBytes =
        let needed = position + additionalBytes
        if needed > buffer.Length then
            let mutable newCapacity = buffer.Length * 2
            while newCapacity < needed do
                newCapacity <- newCapacity * 2
            let next = Array.zeroCreate<byte> newCapacity
            System.Array.Copy(buffer, 0, next, 0, position)
            buffer <- next

    member _.Emit(bytes: byte[]) =
        ensureCapacity bytes.Length
        System.Array.Copy(bytes, 0, buffer, position, bytes.Length)
        position <- position + bytes.Length
    member _.Position = position
    member _.AddressPatches = List.ofSeq addressPatches
    member _.MovAddressPatches = List.ofSeq movAddressPatches
    member _.ToArray() =
        let result = Array.zeroCreate<byte> position
        System.Array.Copy(buffer, 0, result, 0, position)
        result

    /// Patch bytes at a specific offset
    member _.PatchInt32(offset: int, value: int32) =
        let bytes = System.BitConverter.GetBytes(value)
        buffer.[offset] <- bytes.[0]
        buffer.[offset + 1] <- bytes.[1]
        buffer.[offset + 2] <- bytes.[2]
        buffer.[offset + 3] <- bytes.[3]

    member _.PatchInt64(offset: int, value: int64) =
        let bytes = System.BitConverter.GetBytes(value)
        buffer.[offset] <- bytes.[0]
        buffer.[offset + 1] <- bytes.[1]
        buffer.[offset + 2] <- bytes.[2]
        buffer.[offset + 3] <- bytes.[3]
        buffer.[offset + 4] <- bytes.[4]
        buffer.[offset + 5] <- bytes.[5]
        buffer.[offset + 6] <- bytes.[6]
        buffer.[offset + 7] <- bytes.[7]

    // Convenience emitters
    member this.MovImm64(dst, imm) = this.Emit(X64.movImm64 dst imm)
    member this.EmitCallAddr(addr: int64) =
        this.Emit(X64.callRel32 0)
        addressPatches.Add(position - 4, addr)
    member this.EmitJmpAddr(addr: int64) =
        this.Emit(X64.jmpRel32 0)
        addressPatches.Add(position - 4, addr)
    member this.EmitLeaAddr(dst: Reg, addr: int64) =
        let rexByte = rex 1 (Reg.rexBit dst) 0 0
        this.Emit([| rexByte; 0x8Duy; modrm 0b00 (Reg.low3 dst) 0b101 |])
        this.Emit([| 0uy; 0uy; 0uy; 0uy |])
        addressPatches.Add(position - 4, addr)
    member this.EmitMovAddrSlot(dst: Reg, addr: int64) =
        let patchPos = position
        this.Emit(X64.movImm64 dst (uint64 addr))
        movAddressPatches.Add(patchPos, addr, dst)
    member this.MovImm32(dst, imm) = this.Emit(X64.movImm32 dst imm)
    member this.MovRegReg(dst, src) = this.Emit(X64.movRegReg dst src)
    member this.AddRegReg(dst, src) = this.Emit(X64.addRegReg dst src)
    member this.AddImm32(dst, imm) = this.Emit(X64.addImm32 dst imm)
    member this.SubImm32(dst, imm) = this.Emit(X64.subImm32 dst imm)
    member this.XorRegReg(dst, src) = this.Emit(X64.xorRegReg dst src)
    member this.Ret() = this.Emit(X64.ret())
    member this.Push(r) = this.Emit(X64.push r)
    member this.Pop(r) = this.Emit(X64.pop r)
