/// Array-based subset of System.BitConverter for little-endian targets.
module Rbt.Stdlib.BitConverter

open System

let IsLittleEndian = true

let private check (value: byte[]) startIndex size =
    if isNull value then raise (ArgumentNullException("value"))
    if startIndex < 0 || startIndex >= value.Length then raise (ArgumentOutOfRangeException("startIndex"))
    if startIndex > value.Length - size then invalidArg "value" "Insufficient bytes at startIndex."

let private word (value: byte[]) i =
    int value.[i] ||| (int value.[i + 1] <<< 8) |||
    (int value.[i + 2] <<< 16) ||| (int value.[i + 3] <<< 24)

let ToInt32 (value, startIndex) =
    check value startIndex 4
    word value startIndex

let ToInt64 (value, startIndex) =
    check value startIndex 8
    (int64 (word value (startIndex + 4)) <<< 32) ||| (int64 (word value startIndex) &&& 0xFFFFFFFFL)

let ToUInt32 (value, startIndex) = uint32 (ToInt32(value, startIndex))

let ToUInt64 (value, startIndex) = uint64 (ToInt64(value, startIndex))

let TryWriteBytes (destination: byte[], value: int) =
    if isNull destination || destination.Length < 4 then false
    else
        destination.[0] <- byte value
        destination.[1] <- byte (value >>> 8)
        destination.[2] <- byte (value >>> 16)
        destination.[3] <- byte (value >>> 24)
        true

let private wordBE (value: byte[]) i =
    (int value.[i] <<< 24) ||| (int value.[i + 1] <<< 16) |||
    (int value.[i + 2] <<< 8) ||| int value.[i + 3]

let ReadInt16LittleEndian (buffer: byte[], startIndex: int) : int16 =
    check buffer startIndex 2
    int16 (int buffer.[startIndex] ||| (int buffer.[startIndex + 1] <<< 8))

let ReadInt16BigEndian (buffer: byte[], startIndex: int) : int16 =
    check buffer startIndex 2
    int16 ((int buffer.[startIndex] <<< 8) ||| int buffer.[startIndex + 1])

let ReadUInt16LittleEndian (buffer: byte[], startIndex: int) : uint16 =
    check buffer startIndex 2
    uint16 (int buffer.[startIndex] ||| (int buffer.[startIndex + 1] <<< 8))

let ReadUInt16BigEndian (buffer: byte[], startIndex: int) : uint16 =
    check buffer startIndex 2
    uint16 ((int buffer.[startIndex] <<< 8) ||| int buffer.[startIndex + 1])

let ReadInt32LittleEndian (buffer: byte[], startIndex: int) : int =
    check buffer startIndex 4
    word buffer startIndex

let ReadInt32BigEndian (buffer: byte[], startIndex: int) : int =
    check buffer startIndex 4
    wordBE buffer startIndex

let ReadUInt32LittleEndian (buffer: byte[], startIndex: int) : uint32 =
    uint32 (ReadInt32LittleEndian(buffer, startIndex))

let ReadUInt32BigEndian (buffer: byte[], startIndex: int) : uint32 =
    uint32 (ReadInt32BigEndian(buffer, startIndex))

let ReadInt64LittleEndian (buffer: byte[], startIndex: int) : int64 =
    check buffer startIndex 8
    (int64 (word buffer (startIndex + 4)) <<< 32) ||| (int64 (word buffer startIndex) &&& 0xFFFFFFFFL)

let ReadInt64BigEndian (buffer: byte[], startIndex: int) : int64 =
    check buffer startIndex 8
    (int64 (wordBE buffer startIndex) <<< 32) ||| (int64 (wordBE buffer (startIndex + 4)) &&& 0xFFFFFFFFL)

let ReadUInt64LittleEndian (buffer: byte[], startIndex: int) : uint64 =
    uint64 (ReadInt64LittleEndian(buffer, startIndex))

let ReadUInt64BigEndian (buffer: byte[], startIndex: int) : uint64 =
    uint64 (ReadInt64BigEndian(buffer, startIndex))

let WriteInt16LittleEndian (buffer: byte[], startIndex: int, value: int16) : unit =
    check buffer startIndex 2
    let v = int value
    buffer.[startIndex] <- byte v
    buffer.[startIndex + 1] <- byte (v >>> 8)

let WriteInt16BigEndian (buffer: byte[], startIndex: int, value: int16) : unit =
    check buffer startIndex 2
    let v = int value
    buffer.[startIndex] <- byte (v >>> 8)
    buffer.[startIndex + 1] <- byte v

let WriteUInt16LittleEndian (buffer: byte[], startIndex: int, value: uint16) : unit =
    check buffer startIndex 2
    let v = int value
    buffer.[startIndex] <- byte v
    buffer.[startIndex + 1] <- byte (v >>> 8)

let WriteUInt16BigEndian (buffer: byte[], startIndex: int, value: uint16) : unit =
    check buffer startIndex 2
    let v = int value
    buffer.[startIndex] <- byte (v >>> 8)
    buffer.[startIndex + 1] <- byte v

let WriteInt32LittleEndian (buffer: byte[], startIndex: int, value: int) : unit =
    check buffer startIndex 4
    buffer.[startIndex] <- byte value
    buffer.[startIndex + 1] <- byte (value >>> 8)
    buffer.[startIndex + 2] <- byte (value >>> 16)
    buffer.[startIndex + 3] <- byte (value >>> 24)

let WriteInt32BigEndian (buffer: byte[], startIndex: int, value: int) : unit =
    check buffer startIndex 4
    buffer.[startIndex] <- byte (value >>> 24)
    buffer.[startIndex + 1] <- byte (value >>> 16)
    buffer.[startIndex + 2] <- byte (value >>> 8)
    buffer.[startIndex + 3] <- byte value

let WriteUInt32LittleEndian (buffer: byte[], startIndex: int, value: uint32) : unit =
    WriteInt32LittleEndian(buffer, startIndex, int value)

let WriteUInt32BigEndian (buffer: byte[], startIndex: int, value: uint32) : unit =
    WriteInt32BigEndian(buffer, startIndex, int value)

let WriteInt64LittleEndian (buffer: byte[], startIndex: int, value: int64) : unit =
    check buffer startIndex 8
    let lo = int value
    let hi = int (value >>> 32)
    buffer.[startIndex] <- byte lo
    buffer.[startIndex + 1] <- byte (lo >>> 8)
    buffer.[startIndex + 2] <- byte (lo >>> 16)
    buffer.[startIndex + 3] <- byte (lo >>> 24)
    buffer.[startIndex + 4] <- byte hi
    buffer.[startIndex + 5] <- byte (hi >>> 8)
    buffer.[startIndex + 6] <- byte (hi >>> 16)
    buffer.[startIndex + 7] <- byte (hi >>> 24)

let WriteInt64BigEndian (buffer: byte[], startIndex: int, value: int64) : unit =
    check buffer startIndex 8
    let lo = int value
    let hi = int (value >>> 32)
    buffer.[startIndex] <- byte (hi >>> 24)
    buffer.[startIndex + 1] <- byte (hi >>> 16)
    buffer.[startIndex + 2] <- byte (hi >>> 8)
    buffer.[startIndex + 3] <- byte hi
    buffer.[startIndex + 4] <- byte (lo >>> 24)
    buffer.[startIndex + 5] <- byte (lo >>> 16)
    buffer.[startIndex + 6] <- byte (lo >>> 8)
    buffer.[startIndex + 7] <- byte lo

let WriteUInt64LittleEndian (buffer: byte[], startIndex: int, value: uint64) : unit =
    WriteInt64LittleEndian(buffer, startIndex, int64 value)

let WriteUInt64BigEndian (buffer: byte[], startIndex: int, value: uint64) : unit =
    WriteInt64BigEndian(buffer, startIndex, int64 value)
