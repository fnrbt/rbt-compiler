module Checks

open Rbt.Stdlib

let main (seed: int) =
    let bytes = Array.create 9 0xFFuy
    let short = Array.create 3 0xAAuy
    let ok = BitConverter.TryWriteBytes(bytes, seed) && not (BitConverter.TryWriteBytes(short, seed))
    let tail = int64 (seed >>> 8) - (if seed >= 0 then 0x1000000L else 0L)
    if ok && short.[0] = 0xAAuy && BitConverter.ToInt32(bytes, 0) = seed &&
       BitConverter.ToInt64(bytes, 1) = tail &&
       BitConverter.ToUInt32(bytes, 0) = uint32 seed &&
       BitConverter.ToUInt64(bytes, 1) = uint64 tail &&
       BitConverter.ToUInt64(bytes, 1) >>> 56 = 255UL
    then 42 else 0
