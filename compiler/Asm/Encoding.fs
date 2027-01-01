/// The code buffer (a plain, target-neutral byte buffer).
module Js.Asm.Encoding

open System
#if !RBT
open System.Buffers.Binary
#endif

/// Code buffer for building functions: a plain growable byte buffer
/// (target-neutral). Encode instructions with Masm / Asm.
type CodeBuffer(?capacity: int, ?pooled: bool) =
#if RBT
    let initialCap = max 256 (defaultArg capacity 256)
    let mutable buffer = Array.zeroCreate<byte> initialCap
    let mutable position = 0

    let copyBytes (src: byte[]) (srcOff: int) (dst: byte[]) (dstOff: int) (len: int) =
        for i = 0 to len - 1 do
            dst.[dstOff + i] <- src.[srcOff + i]

    let ensureCapacity additionalBytes =
        let needed = position + additionalBytes
        if needed > buffer.Length then
            let mutable newCapacity = buffer.Length * 2
            while newCapacity < needed do
                newCapacity <- newCapacity * 2
            let next = Array.zeroCreate<byte> newCapacity
            copyBytes buffer 0 next 0 position
            buffer <- next

    interface System.IDisposable with
        member this.Dispose() = this.Dispose()

    member _.Dispose() = ()

    member _.RawBuffer = buffer

    member _.Emit(bytes: byte[]) =
        ensureCapacity bytes.Length
        copyBytes bytes 0 buffer position bytes.Length
        position <- position + bytes.Length
#else
    let isPooled = defaultArg pooled false
    let initialCap = max 256 (defaultArg capacity 256)
    let mutable buffer =
        if isPooled then System.Buffers.ArrayPool<byte>.Shared.Rent(initialCap)
        else Array.zeroCreate<byte> initialCap
    let mutable position = 0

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

    member _.Emit(bytes: byte[]) =
        ensureCapacity bytes.Length
        System.Array.Copy(bytes, 0, buffer, position, bytes.Length)
        position <- position + bytes.Length
    member internal _.EmitSpan(bytes: Span<byte>) =
        ensureCapacity bytes.Length
        bytes.CopyTo(buffer.AsSpan(position))
        position <- position + bytes.Length
#endif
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
    /// Rewind the buffer cursor (used by post-emission block peephole passes).
    member _.Rewind(newPos: int) =
        if newPos < 0 || newPos > position then
            invalidArg "newPos" (sprintf "CodeBuffer.Rewind: %d outside [0..%d]" newPos position)
        position <- newPos
    /// Copy a byte slice [startPos .. startPos + len - 1] out of the buffer.
    member _.Slice(startPos: int, len: int) =
        let result = Array.zeroCreate<byte> len
#if RBT
        copyBytes buffer startPos result 0 len
#else
        System.Array.Copy(buffer, startPos, result, 0, len)
#endif
        result
    member _.ToArray() =
        let result = Array.zeroCreate<byte> position
#if RBT
        copyBytes buffer 0 result 0 position
#else
        System.Array.Copy(buffer, 0, result, 0, position)
#endif
        result

    /// Patch bytes at a specific offset
    member _.PatchInt32(offset: int, value: int32) =
#if RBT
        buffer.[offset] <- byte value
        buffer.[offset + 1] <- byte (value >>> 8)
        buffer.[offset + 2] <- byte (value >>> 16)
        buffer.[offset + 3] <- byte (value >>> 24)
#else
        BinaryPrimitives.WriteInt32LittleEndian(buffer.AsSpan(offset), value)
#endif

    member _.PatchInt64(offset: int, value: int64) =
#if RBT
        for i = 0 to 7 do
            buffer.[offset + i] <- byte (value >>> (i * 8))
#else
        BinaryPrimitives.WriteInt64LittleEndian(buffer.AsSpan(offset), value)
#endif

    member _.EmitInt32(value: int32) =
        ensureCapacity 4
#if RBT
        buffer.[position] <- byte value
        buffer.[position + 1] <- byte (value >>> 8)
        buffer.[position + 2] <- byte (value >>> 16)
        buffer.[position + 3] <- byte (value >>> 24)
#else
        BinaryPrimitives.WriteInt32LittleEndian(buffer.AsSpan(position), value)
#endif
        position <- position + 4

    member _.EmitInt64(value: int64) =
        ensureCapacity 8
#if RBT
        for i = 0 to 7 do
            buffer.[position + i] <- byte (value >>> (i * 8))
#else
        BinaryPrimitives.WriteInt64LittleEndian(buffer.AsSpan(position), value)
#endif
        position <- position + 8
