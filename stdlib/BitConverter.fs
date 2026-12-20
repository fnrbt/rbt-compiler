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
