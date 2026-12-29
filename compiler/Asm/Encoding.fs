/// The code buffer (a plain, target-neutral byte buffer).
module Js.Asm.Encoding

open System
open System.Buffers.Binary

/// Code buffer for building functions: a plain growable byte buffer
/// (target-neutral). Encode instructions with Masm / Asm.
type CodeBuffer(?capacity: int, ?pooled: bool) =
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
