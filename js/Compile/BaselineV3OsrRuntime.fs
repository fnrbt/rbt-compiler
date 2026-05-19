module Js.Compile.BaselineV3OsrRuntime

open System
open System.Runtime.InteropServices

let traceEnabled () = Environment.GetEnvironmentVariable("JS_BASELINE_V3_TRACE_OSR") = "1"

let describeValueBits (bits: int64) : string =
    try
        let n = Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue bits
        let raw = int32 n
        if raw = int32 Js.Value.Tagged.jsUndefined then "undefined"
        elif raw = int32 Js.Value.Tagged.jsNull then "null"
        elif Js.Value.Tagged.isSmi raw then sprintf "smi(%d)" (raw >>> 3)
        elif Js.Value.Tagged.isHeap raw then
            let ptr = nativeint (int64 Js.Value.Tagged.heapBase + int64 raw)
            let header = Marshal.ReadInt32(ptr)
            let slots = header >>> 16
            let marker = if slots >= 8 then Marshal.ReadInt32(ptr + 32n) else 0
            let tag = int (Js.Value.Tagged.readHeapTagVal raw)
            let extra = if tag = 0 then sprintf " num=%f" (Marshal.ReadInt64(ptr + 4n) |> BitConverter.Int64BitsToDouble) else ""
            sprintf "heapTag(%d) slots=%d marker=0x%X%s" tag slots marker extra
        else sprintf "raw(%d)" raw
    with _ -> sprintf "bits=0x%X" (uint64 bits)

let snapshotSlot (snapshotBits: int64) (slot: int) : int64 =
    try
        Js.Runtime.Builtins.arr_get snapshotBits (int64 (Js.Value.Tagged.mkSmi slot))
        |> Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue
    with _ -> int64 Js.Value.Tagged.jsUndefined

let smiValueOr (fallback: int) (bits: int64) : int =
    let raw = int32 bits
    if (raw &&& 7) = int Js.Value.Tagged.Tag.Smi then raw >>> 3 else fallback

let snapshotPointId snapshotBits = snapshotSlot snapshotBits 0 |> smiValueOr -1

let snapshotAwaitedBits snapshotBits = snapshotSlot snapshotBits 1

let snapshotFtIdx snapshotBits = snapshotSlot snapshotBits 5 |> smiValueOr -1

let snapshotOuterPromiseBits snapshotBits = snapshotSlot snapshotBits 10

let snapshotLocalsBits snapshotBits = snapshotSlot snapshotBits 4

let snapshotArgsBits snapshotBits = snapshotSlot snapshotBits 6

let snapshotControlBits snapshotBits = snapshotSlot snapshotBits 7

let snapshotEvalBits snapshotBits = snapshotSlot snapshotBits 8

let snapshotCapturesBits snapshotBits = snapshotSlot snapshotBits 9

let arrayLengthOrMinusOne bits =
    try
        let lenBits = Js.Runtime.Builtins.arr_len_smi bits
        smiValueOr -1 lenBits
    with _ -> -1

let snapshotArrayLength snapshotBits slot = snapshotSlot snapshotBits slot |> arrayLengthOrMinusOne

let snapshotLocalsLength snapshotBits =
    try
        let lenBits = Js.Runtime.LegacyManagedRuntime.getNamedProperty (snapshotLocalsBits snapshotBits) "length"
        smiValueOr -1 lenBits
    with _ -> -1

let snapshotArraySummary maxEntries snapshotBits slot =
    let len = snapshotArrayLength snapshotBits slot
    try
        let arrayBits = snapshotSlot snapshotBits slot
        [0 .. min maxEntries (len - 1)]
        |> List.map (fun i ->
            let v =
                Js.Runtime.Builtins.arr_get arrayBits (int64 (Js.Value.Tagged.mkSmi i))
                |> Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue
            sprintf "%d=0x%X" i (uint64 v))
        |> String.concat ","
    with _ -> ""

let trySnapshotFromMicrotaskClosure (closureBits: int64) : int64 option =
    try
        let liveClosureBits = Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue closureBits
        let raw = int32 liveClosureBits
        if raw <> 0 && Js.Value.Tagged.isHeap raw then
            let ptr = nativeint (int64 Js.Value.Tagged.heapBase + int64 raw)
            let snapshotBits = int64 (Marshal.ReadInt32(ptr + 8n)) |> Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue
            if traceEnabled() then
                eprintfn "[blv3-osr-microtask] closure=0x%X snapshot=0x%X" (uint64 liveClosureBits) (uint64 snapshotBits)
            Some snapshotBits
        else None
    with ex ->
        eprintfn "[blv3-osr-microtask] ERROR: %s" ex.Message
        None
