/// x86-64 instruction encoding (x64 backend internals)
module Js.Asm.Encoding

open Js.Asm.BinaryWriter
open System
open System.Buffers.Binary

/// The register type is the target-neutral abstract register file
/// (Machine.Reg). This module is the x64 backend's encoder library: on x64 the
/// abstract numbering equals the hardware numbering, so these encoders take
/// abstract registers directly. Emitters must not use this module: they use
/// `Masm` (see docs/BACKENDS.md).
type Reg = Js.Asm.Machine.Reg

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

let private writeMovImm64 (arr: byte[]) offset dst imm =
    arr.[offset] <- rex 1 0 0 (Reg.rexBit dst)
    arr.[offset + 1] <- byte (0xB8 + Reg.low3 dst)
    BinaryPrimitives.WriteUInt64LittleEndian(arr.AsSpan(offset + 2), imm)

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
        writeMovImm64 arr 0 dst imm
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
type CodeBuffer(?capacity: int, ?pooled: bool) =
    let isPooled = defaultArg pooled false
    let initialCap = max 256 (defaultArg capacity 256)
    let mutable buffer =
        if isPooled then System.Buffers.ArrayPool<byte>.Shared.Rent(initialCap)
        else Array.zeroCreate<byte> initialCap
    let mutable position = 0
    let addressPatches = ResizeArray<int * int64>()
    let movAddressPatches = ResizeArray<int * int64 * Reg>()

    let ensureCapacity additionalBytes =
        let needed = position + additionalBytes
        if needed > buffer.Length then
            let mutable newCapacity = buffer.Length * 2
            while newCapacity < needed do
                newCapacity <- newCapacity * 2
            if isPooled then
                let old = buffer
                let next = System.Buffers.ArrayPool<byte>.Shared.Rent(newCapacity)
                System.Array.Copy(old, 0, next, 0, position)
                buffer <- next
                System.Buffers.ArrayPool<byte>.Shared.Return(old, clearArray = false)
            else
                let next = Array.zeroCreate<byte> newCapacity
                System.Array.Copy(buffer, 0, next, 0, position)
                buffer <- next

    interface System.IDisposable with
        member this.Dispose() = this.Dispose()

    member _.Dispose() =
        if isPooled && not (isNull buffer) then
            let b = buffer
            buffer <- null
            System.Buffers.ArrayPool<byte>.Shared.Return(b, clearArray = false)

    member _.RawBuffer = buffer
    member _.RawAddressPatches = addressPatches
    member _.RawMovAddressPatches = movAddressPatches

    member _.Emit(bytes: byte[]) =
        ensureCapacity bytes.Length
        System.Array.Copy(bytes, 0, buffer, position, bytes.Length)
        position <- position + bytes.Length
    member _.EmitByte(b: byte) =
        ensureCapacity 1
        buffer.[position] <- b
        position <- position + 1
    member _.EmitBytes2(b0: byte, b1: byte) =
        ensureCapacity 2
        buffer.[position] <- b0
        buffer.[position + 1] <- b1
        position <- position + 2
    member _.EmitBytes3(b0: byte, b1: byte, b2: byte) =
        ensureCapacity 3
        buffer.[position] <- b0
        buffer.[position + 1] <- b1
        buffer.[position + 2] <- b2
        position <- position + 3
    member _.EmitBytes4(b0: byte, b1: byte, b2: byte, b3: byte) =
        ensureCapacity 4
        buffer.[position] <- b0
        buffer.[position + 1] <- b1
        buffer.[position + 2] <- b2
        buffer.[position + 3] <- b3
        position <- position + 4
    member _.Position = position
    member _.AddressPatches = List.ofSeq addressPatches
    member _.MovAddressPatches = List.ofSeq movAddressPatches
    member _.ToArray() =
        let result = Array.zeroCreate<byte> position
        System.Array.Copy(buffer, 0, result, 0, position)
        result

    /// Patch bytes at a specific offset
    member _.PatchInt32(offset: int, value: int32) =
        BinaryPrimitives.WriteInt32LittleEndian(buffer.AsSpan(offset), value)

    member _.PatchInt64(offset: int, value: int64) =
        BinaryPrimitives.WriteInt64LittleEndian(buffer.AsSpan(offset), value)

    member _.EmitInt32(value: int32) =
        ensureCapacity 4
        BinaryPrimitives.WriteInt32LittleEndian(buffer.AsSpan(position), value)
        position <- position + 4

    member _.EmitInt64(value: int64) =
        ensureCapacity 8
        BinaryPrimitives.WriteInt64LittleEndian(buffer.AsSpan(position), value)
        position <- position + 8

    // Zero-allocation convenience emitters (bit-for-bit identical to X64 / X64Codec)
    member _.MovImm64(dst, imm) =
        ensureCapacity 10
        writeMovImm64 buffer position dst imm
        position <- position + 10
    member _.EmitCallAddr(addr: int64) =
        ensureCapacity 5
        buffer.[position] <- 0xE8uy
        BinaryPrimitives.WriteInt32LittleEndian(buffer.AsSpan(position + 1), 0)
        position <- position + 5
        addressPatches.Add(position - 4, addr)
    member _.EmitJmpAddr(addr: int64) =
        ensureCapacity 5
        buffer.[position] <- 0xE9uy
        BinaryPrimitives.WriteInt32LittleEndian(buffer.AsSpan(position + 1), 0)
        position <- position + 5
        addressPatches.Add(position - 4, addr)
    member _.EmitLeaAddr(dst: Reg, addr: int64) =
        ensureCapacity 7
        buffer.[position] <- rex 1 (Reg.rexBit dst) 0 0
        buffer.[position + 1] <- 0x8Duy
        buffer.[position + 2] <- modrm 0b00 (Reg.low3 dst) 0b101
        BinaryPrimitives.WriteInt32LittleEndian(buffer.AsSpan(position + 3), 0)
        position <- position + 7
        addressPatches.Add(position - 4, addr)
    member this.EmitMovAddrSlot(dst: Reg, addr: int64) =
        let patchPos = position
        this.MovImm64(dst, uint64 addr)
        movAddressPatches.Add(patchPos, addr, dst)
    member _.MovImm32(dst: Reg, imm: uint32) =
        ensureCapacity 6
        let mutPos =
            if Reg.rexBit dst = 1 then
                buffer.[position] <- rex 0 0 0 1
                position + 1
            else position
        buffer.[mutPos] <- byte (0xB8 + Reg.low3 dst)
        BinaryPrimitives.WriteUInt32LittleEndian(buffer.AsSpan(mutPos + 1), imm)
        position <- mutPos + 5
    member this.MovRegReg(dst: Reg, src: Reg) =
        this.EmitBytes3(rex 1 (Reg.rexBit src) 0 (Reg.rexBit dst), 0x89uy, modrm 0b11 (Reg.low3 src) (Reg.low3 dst))
    member this.AddRegReg(dst: Reg, src: Reg) =
        this.EmitBytes3(rex 1 (Reg.rexBit src) 0 (Reg.rexBit dst), 0x01uy, modrm 0b11 (Reg.low3 src) (Reg.low3 dst))
    member this.SubRegReg(dst: Reg, src: Reg) =
        this.EmitBytes3(rex 1 (Reg.rexBit src) 0 (Reg.rexBit dst), 0x29uy, modrm 0b11 (Reg.low3 src) (Reg.low3 dst))
    member this.XorRegReg(dst: Reg, src: Reg) =
        this.EmitBytes3(rex 1 (Reg.rexBit src) 0 (Reg.rexBit dst), 0x31uy, modrm 0b11 (Reg.low3 src) (Reg.low3 dst))
    member this.CmpRegReg(a: Reg, b: Reg) =
        this.EmitBytes3(rex 1 (Reg.rexBit b) 0 (Reg.rexBit a), 0x39uy, modrm 0b11 (Reg.low3 b) (Reg.low3 a))
    member this.TestRegReg(a: Reg, b: Reg) =
        this.EmitBytes3(rex 1 (Reg.rexBit b) 0 (Reg.rexBit a), 0x85uy, modrm 0b11 (Reg.low3 b) (Reg.low3 a))
    member _.AddImm32(dst: Reg, imm: int32) =
        ensureCapacity 7
        buffer.[position] <- rex 1 0 0 (Reg.rexBit dst)
        buffer.[position + 1] <- 0x81uy
        buffer.[position + 2] <- modrm 0b11 0 (Reg.low3 dst)
        BinaryPrimitives.WriteInt32LittleEndian(buffer.AsSpan(position + 3), imm)
        position <- position + 7
    member _.SubImm32(dst: Reg, imm: int32) =
        ensureCapacity 7
        buffer.[position] <- rex 1 0 0 (Reg.rexBit dst)
        buffer.[position + 1] <- 0x81uy
        buffer.[position + 2] <- modrm 0b11 5 (Reg.low3 dst)
        BinaryPrimitives.WriteInt32LittleEndian(buffer.AsSpan(position + 3), imm)
        position <- position + 7
    member _.CmpImm32(dst: Reg, imm: int32) =
        ensureCapacity 7
        buffer.[position] <- rex 1 0 0 (Reg.rexBit dst)
        buffer.[position + 1] <- 0x81uy
        buffer.[position + 2] <- modrm 0b11 7 (Reg.low3 dst)
        BinaryPrimitives.WriteInt32LittleEndian(buffer.AsSpan(position + 3), imm)
        position <- position + 7
    member _.OrImm32(dst: Reg, imm: int32) =
        ensureCapacity 7
        buffer.[position] <- rex 1 0 0 (Reg.rexBit dst)
        buffer.[position + 1] <- 0x81uy
        buffer.[position + 2] <- modrm 0b11 1 (Reg.low3 dst)
        BinaryPrimitives.WriteInt32LittleEndian(buffer.AsSpan(position + 3), imm)
        position <- position + 7
    member this.ShlImm(dst: Reg, imm: int) =
        this.EmitBytes4(rex 1 0 0 (Reg.rexBit dst), 0xC1uy, modrm 0b11 4 (Reg.low3 dst), byte imm)
    member this.ShrImm(dst: Reg, imm: int) =
        this.EmitBytes4(rex 1 0 0 (Reg.rexBit dst), 0xC1uy, modrm 0b11 5 (Reg.low3 dst), byte imm)
    member _.Push(r: Reg) =
        ensureCapacity 2
        if Reg.rexBit r = 1 then
            buffer.[position] <- rex 0 0 0 1
            buffer.[position + 1] <- byte (0x50 + Reg.low3 r)
            position <- position + 2
        else
            buffer.[position] <- byte (0x50 + Reg.low3 r)
            position <- position + 1
    member _.Pop(r: Reg) =
        ensureCapacity 2
        if Reg.rexBit r = 1 then
            buffer.[position] <- rex 0 0 0 1
            buffer.[position + 1] <- byte (0x58 + Reg.low3 r)
            position <- position + 2
        else
            buffer.[position] <- byte (0x58 + Reg.low3 r)
            position <- position + 1
    member _.Ret() =
        ensureCapacity 1
        buffer.[position] <- 0xC3uy
        position <- position + 1
    member _.CallRel32(offset: int32) =
        ensureCapacity 5
        buffer.[position] <- 0xE8uy
        BinaryPrimitives.WriteInt32LittleEndian(buffer.AsSpan(position + 1), offset)
        position <- position + 5
    member _.JmpRel32(offset: int32) =
        ensureCapacity 5
        buffer.[position] <- 0xE9uy
        BinaryPrimitives.WriteInt32LittleEndian(buffer.AsSpan(position + 1), offset)
        position <- position + 5
    member _.JeRel32(offset: int32) =
        ensureCapacity 6
        buffer.[position] <- 0x0Fuy
        buffer.[position + 1] <- 0x84uy
        BinaryPrimitives.WriteInt32LittleEndian(buffer.AsSpan(position + 2), offset)
        position <- position + 6
    member _.JneRel32(offset: int32) =
        ensureCapacity 6
        buffer.[position] <- 0x0Fuy
        buffer.[position + 1] <- 0x85uy
        BinaryPrimitives.WriteInt32LittleEndian(buffer.AsSpan(position + 2), offset)
        position <- position + 6
    member _.MovRegMemDisp8(dst: Reg, src: Reg, disp: int8) =
        ensureCapacity 5
        let loSrc = Reg.low3 src
        buffer.[position] <- rex 1 (Reg.rexBit dst) 0 (Reg.rexBit src)
        buffer.[position + 1] <- 0x8Buy
        if loSrc = 4 then
            buffer.[position + 2] <- modrm 0b01 (Reg.low3 dst) 4
            buffer.[position + 3] <- 0x24uy
            buffer.[position + 4] <- byte disp
            position <- position + 5
        else
            buffer.[position + 2] <- modrm 0b01 (Reg.low3 dst) loSrc
            buffer.[position + 3] <- byte disp
            position <- position + 4
    member _.MovMemDisp8Reg(dst: Reg, disp: int8, src: Reg) =
        ensureCapacity 5
        let loDst = Reg.low3 dst
        buffer.[position] <- rex 1 (Reg.rexBit src) 0 (Reg.rexBit dst)
        buffer.[position + 1] <- 0x89uy
        if loDst = 4 then
            buffer.[position + 2] <- modrm 0b01 (Reg.low3 src) 4
            buffer.[position + 3] <- 0x24uy
            buffer.[position + 4] <- byte disp
            position <- position + 5
        else
            buffer.[position + 2] <- modrm 0b01 (Reg.low3 src) loDst
            buffer.[position + 3] <- byte disp
            position <- position + 4
    member _.MovRegMemDisp32(dst: Reg, src: Reg, disp: int32) =
        ensureCapacity 8
        let loSrc = Reg.low3 src
        buffer.[position] <- rex 1 (Reg.rexBit dst) 0 (Reg.rexBit src)
        buffer.[position + 1] <- 0x8Buy
        if loSrc = 4 then
            buffer.[position + 2] <- modrm 0b10 (Reg.low3 dst) 4
            buffer.[position + 3] <- 0x24uy
            BinaryPrimitives.WriteInt32LittleEndian(buffer.AsSpan(position + 4), disp)
            position <- position + 8
        else
            buffer.[position + 2] <- modrm 0b10 (Reg.low3 dst) loSrc
            BinaryPrimitives.WriteInt32LittleEndian(buffer.AsSpan(position + 3), disp)
            position <- position + 7
    member _.MovMemDisp32Reg(dst: Reg, disp: int32, src: Reg) =
        ensureCapacity 8
        let loDst = Reg.low3 dst
        buffer.[position] <- rex 1 (Reg.rexBit src) 0 (Reg.rexBit dst)
        buffer.[position + 1] <- 0x89uy
        if loDst = 4 then
            buffer.[position + 2] <- modrm 0b10 (Reg.low3 src) 4
            buffer.[position + 3] <- 0x24uy
            BinaryPrimitives.WriteInt32LittleEndian(buffer.AsSpan(position + 4), disp)
            position <- position + 8
        else
            buffer.[position + 2] <- modrm 0b10 (Reg.low3 src) loDst
            BinaryPrimitives.WriteInt32LittleEndian(buffer.AsSpan(position + 3), disp)
            position <- position + 7
    member _.Mov32RegMemDisp32(dst: Reg, src: Reg, disp: int32) =
        ensureCapacity 8
        let hiDst = Reg.rexBit dst
        let hiSrc = Reg.rexBit src
        let loSrc = Reg.low3 src
        let mutable p = position
        if hiDst <> 0 || hiSrc <> 0 then
            buffer.[p] <- 0x40uy ||| (byte hiDst <<< 2) ||| byte hiSrc
            p <- p + 1
        buffer.[p] <- 0x8Buy
        if loSrc = 4 then
            buffer.[p + 1] <- modrm 0b10 (Reg.low3 dst) 4
            buffer.[p + 2] <- 0x24uy
            p <- p + 3
        else
            buffer.[p + 1] <- modrm 0b10 (Reg.low3 dst) loSrc
            p <- p + 2
        BinaryPrimitives.WriteInt32LittleEndian(buffer.AsSpan(p), disp)
        position <- p + 4
    member _.MovMemDisp32Reg32(dst: Reg, disp: int32, src: Reg) =
        ensureCapacity 8
        let hiSrc = Reg.rexBit src
        let hiDst = Reg.rexBit dst
        let loDst = Reg.low3 dst
        let mutable p = position
        if hiSrc <> 0 || hiDst <> 0 then
            buffer.[p] <- 0x40uy ||| (byte hiSrc <<< 2) ||| byte hiDst
            p <- p + 1
        buffer.[p] <- 0x89uy
        if loDst = 4 then
            buffer.[p + 1] <- modrm 0b10 (Reg.low3 src) 4
            buffer.[p + 2] <- 0x24uy
            p <- p + 3
        else
            buffer.[p + 1] <- modrm 0b10 (Reg.low3 src) loDst
            p <- p + 2
        BinaryPrimitives.WriteInt32LittleEndian(buffer.AsSpan(p), disp)
        position <- p + 4
