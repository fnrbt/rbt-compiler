#nowarn "9"
#nowarn "51"
/// SharedArrayBuffer backing-store registry (memfd + mmap) and Atomics/futex host primitives.
module Js.Runtime.SharedBuffer

open System
open System.Collections.Generic
open System.Diagnostics
open System.Runtime.CompilerServices
open System.Threading
open Microsoft.FSharp.NativeInterop
open Js.Asm

[<Literal>]
let HeaderSize = 4096L

[<Literal>]
let HeaderMagic = 0x53414231_42527753L

[<Literal>]
let FlagGrowable = 1L

[<Literal>]
let FlagWasm = 2L

[<Literal>]
let MaxSharedBufferBytes = 268435455L

[<Literal>]
let MaxWasmSharedBufferBytes = 4294967296L

[<Literal>]
let RmwOpAdd = 0

[<Literal>]
let RmwOpSub = 1

[<Literal>]
let RmwOpAnd = 2

[<Literal>]
let RmwOpOr = 3

[<Literal>]
let RmwOpXor = 4

[<Literal>]
let RmwOpXchg = 5

[<Literal>]
let WaitResultOk = 0

[<Literal>]
let WaitResultNotEqual = 1

[<Literal>]
let WaitResultTimedOut = 2

[<Literal>]
let WaitResultCannotBlock = 3

type SharedBufferDescriptor = {
    HandleId: int
    Fd: int
    BasePtr: nativeint
    DataPtr: nativeint
    LengthPtr: nativeint
    MappedSize: int64
    MaxByteLength: int64
    Flags: int64
    mutable RefCount: int
}

let private agentCannotBlock = AsyncLocal<bool>()

let getAgentCanBlock () : bool = not agentCannotBlock.Value

let setAgentCanBlock (canBlock: bool) : unit = agentCannotBlock.Value <- not canBlock

let inline private refAt<'T when 'T : unmanaged> (addr: nativeint) : byref<'T> =
    &Unsafe.AsRef<'T>(NativePtr.toVoidPtr (NativePtr.ofNativeInt<'T> addr))

module SharedBufferRegistry =
    let private mutex = obj ()
    let private descriptors = Dictionary<int, SharedBufferDescriptor>()
    let mutable private nextHandleId = 0

    let private registerMapping (fd: int) (basePtr: nativeint) (mappedSize: int64) (maxBytes: int64) (flags: int64) : SharedBufferDescriptor =
        let handleId = Interlocked.Increment(&nextHandleId)
        let desc = {
            HandleId = handleId
            Fd = fd
            BasePtr = basePtr
            DataPtr = basePtr + nativeint HeaderSize
            LengthPtr = basePtr + 8n
            MappedSize = mappedSize
            MaxByteLength = maxBytes
            Flags = flags
            RefCount = 1
        }
        lock mutex (fun () -> descriptors.[handleId] <- desc)
        desc

    /// Create a memfd-backed shared buffer with a 4096-byte shared header page and stable data pointer.
    let create (initialBytes: int64) (maxBytes: int64) (isGrowable: bool) (isWasm: bool) : struct (int * nativeint * nativeint) =
        let maxAllowed = if isWasm then MaxWasmSharedBufferBytes else MaxSharedBufferBytes
        if initialBytes < 0L || maxBytes < initialBytes || maxBytes > maxAllowed then
            invalidArg (nameof maxBytes) "Invalid SharedArrayBuffer byte length"
        let mappedSize = HeaderSize + maxBytes
        let flags = (if isGrowable then FlagGrowable else 0L) ||| (if isWasm then FlagWasm else 0L)
        let fd = LinuxIpc.createMemfd "js-sab" mappedSize
        try
            let basePtr = LinuxIpc.mmapShared fd mappedSize 0L
            Volatile.Write(&refAt<int64> basePtr, HeaderMagic)
            Volatile.Write(&refAt<int64> (basePtr + 8n), initialBytes)
            Volatile.Write(&refAt<int64> (basePtr + 16n), maxBytes)
            Volatile.Write(&refAt<int64> (basePtr + 24n), flags)
            Thread.MemoryBarrier()
            let desc = registerMapping fd basePtr mappedSize maxBytes flags
            struct (desc.HandleId, desc.DataPtr, desc.LengthPtr)
        with _ ->
            LinuxIpc.closeFd fd
            reraise ()

    /// Map an existing shared-buffer memfd received via IPC and register a local handle.
    let adoptFd (fd: int) (expectedMaxBytes: int64) : struct (int * nativeint * nativeint * bool) =
        if fd < 0 then
            invalidArg (nameof fd) "Invalid file descriptor"
        let probeSize = if expectedMaxBytes >= 0L then HeaderSize + expectedMaxBytes else HeaderSize
        let probePtr = LinuxIpc.mmapShared fd probeSize 0L
        let magic = Volatile.Read(&refAt<int64> probePtr)
        if magic <> HeaderMagic then
            LinuxIpc.munmapShared probePtr probeSize
            failwith "Invalid SharedArrayBuffer header magic"
        let maxBytes = Volatile.Read(&refAt<int64> (probePtr + 16n))
        let flags = Volatile.Read(&refAt<int64> (probePtr + 24n))
        let maxAllowed = if (flags &&& FlagWasm) <> 0L then MaxWasmSharedBufferBytes else MaxSharedBufferBytes
        if maxBytes < 0L || maxBytes > maxAllowed || (expectedMaxBytes >= 0L && maxBytes <> expectedMaxBytes) then
            LinuxIpc.munmapShared probePtr probeSize
            failwith "Invalid SharedArrayBuffer maxByteLength"
        let basePtr, mappedSize =
            if expectedMaxBytes >= 0L || maxBytes = 0L then
                probePtr, probeSize
            else
                LinuxIpc.munmapShared probePtr probeSize
                let fullSize = HeaderSize + maxBytes
                LinuxIpc.mmapShared fd fullSize 0L, fullSize
        let desc = registerMapping fd basePtr mappedSize maxBytes flags
        struct (desc.HandleId, desc.DataPtr, desc.LengthPtr, (flags &&& FlagGrowable) <> 0L)

    let getDescriptor (handleId: int) : SharedBufferDescriptor option =
        lock mutex (fun () ->
            match descriptors.TryGetValue handleId with
            | true, d -> Some d
            | false, _ -> None)

    let dupFd (handleId: int) : int =
        match getDescriptor handleId with
        | Some d -> LinuxIpc.dupFd d.Fd
        | None -> invalidArg (nameof handleId) "Unknown SharedArrayBuffer handle"

    let tryFillDescriptorOut (handleId: int) (outDescPtr: nativeint) : bool =
        if outDescPtr = 0n then false
        else
            lock mutex (fun () ->
                match descriptors.TryGetValue handleId with
                | true, d ->
                    Volatile.Write(&refAt<int64> outDescPtr, int64 d.DataPtr)
                    Volatile.Write(&refAt<int64> (outDescPtr + 8n), int64 d.LengthPtr)
                    Volatile.Write(&refAt<int64> (outDescPtr + 16n), d.MaxByteLength)
                    Volatile.Write(&refAt<int64> (outDescPtr + 24n), int64 d.HandleId ||| (d.Flags <<< 32))
                    true
                | false, _ -> false)

    let tryDupFdAndMeta (handleId: int) : struct (int * int64 * int64 * bool * bool) option =
        lock mutex (fun () ->
            match descriptors.TryGetValue handleId with
            | true, d ->
                let curByteLen = Volatile.Read(&refAt<int64> d.LengthPtr)
                let duped = LinuxIpc.dupFd d.Fd
                Some struct (duped, curByteLen, d.MaxByteLength, (d.Flags &&& FlagGrowable) <> 0L, (d.Flags &&& FlagWasm) <> 0L)
            | false, _ -> None)

    let retain (handleId: int) : unit =
        lock mutex (fun () ->
            match descriptors.TryGetValue handleId with
            | true, d -> d.RefCount <- d.RefCount + 1
            | false, _ -> invalidArg (nameof handleId) "Unknown SharedArrayBuffer handle")

    /// Monotonically grow a growable SharedArrayBuffer's ByteLength header field using an atomic CAS loop.
    /// Returns the updated byteLength on success, or -1L on invalid/non-growable/shrinking/out-of-range request.
    let grow (handleId: int) (newByteLength: int64) : int64 =
        match getDescriptor handleId with
        | None -> -1L
        | Some d ->
            if (d.Flags &&& FlagGrowable) = 0L || newByteLength < 0L || newByteLength > d.MaxByteLength then
                -1L
            else
                let mutable doneLoop = false
                let mutable result = -1L
                while not doneLoop do
                    let cur = Volatile.Read(&refAt<int64> d.LengthPtr)
                    if newByteLength < cur then
                        result <- -1L
                        doneLoop <- true
                    elif newByteLength = cur then
                        result <- newByteLength
                        doneLoop <- true
                    else
                        let prev = Interlocked.CompareExchange(&refAt<int64> d.LengthPtr, newByteLength, cur)
                        if prev = cur then
                            result <- newByteLength
                            doneLoop <- true
                result

    let release (handleId: int) : unit =
        let toFree =
            lock mutex (fun () ->
                match descriptors.TryGetValue handleId with
                | true, d ->
                    d.RefCount <- d.RefCount - 1
                    if d.RefCount <= 0 then
                        descriptors.Remove(handleId) |> ignore
                        Some d
                    else
                        None
                | false, _ -> None)
        match toFree with
        | Some d ->
            LinuxIpc.munmapShared d.BasePtr d.MappedSize
            LinuxIpc.closeFd d.Fd
        | None -> ()

let inline private applyRmwOp (op: int) (oldBits: int64) (arg: int64) : int64 =
    match op with
    | RmwOpAdd -> oldBits + arg
    | RmwOpSub -> oldBits - arg
    | RmwOpAnd -> oldBits &&& arg
    | RmwOpOr -> oldBits ||| arg
    | RmwOpXor -> oldBits ^^^ arg
    | _ -> arg

let inline private subWordParams (addr: nativeint) (width: int) : struct (nativeint * int * int32 * uint32) =
    let aligned = nativeint ((int64 addr) &&& ~~~3L)
    let shift = int (((int64 addr) &&& 3L) * 8L)
    let fieldMask = if width = 1 then 0xFFu else 0xFFFFu
    let wordMask = int32 (fieldMask <<< shift)
    struct (aligned, shift, wordMask, fieldMask)

let atomicLoad (addr: nativeint) (width: int) : int64 =
    let v =
        match width with
        | 1 -> int64 (Volatile.Read(&refAt<byte> addr))
        | 2 -> int64 (Volatile.Read(&refAt<uint16> addr))
        | 4 -> int64 (uint32 (Volatile.Read(&refAt<int32> addr)))
        | 8 -> Volatile.Read(&refAt<int64> addr)
        | _ -> invalidArg (nameof width) "Unsupported atomic width"
    Thread.MemoryBarrier()
    v

let atomicStore (addr: nativeint) (width: int) (value: int64) : int64 =
    match width with
    | 1 | 2 ->
        let struct (aligned, shift, wordMask, fieldMask) = subWordParams addr width
        let fieldBits = (uint32 value &&& fieldMask) <<< shift
        let mutable doneLoop = false
        while not doneLoop do
            let oldWord = Volatile.Read(&refAt<int32> aligned)
            let newWord = (oldWord &&& ~~~wordMask) ||| int32 fieldBits
            if Interlocked.CompareExchange(&refAt<int32> aligned, newWord, oldWord) = oldWord then
                doneLoop <- true
        int64 (uint32 value &&& fieldMask)
    | 4 ->
        Interlocked.Exchange(&refAt<int32> addr, int32 value) |> ignore
        int64 (uint32 (int32 value))
    | 8 ->
        Interlocked.Exchange(&refAt<int64> addr, value) |> ignore
        value
    | _ -> invalidArg (nameof width) "Unsupported atomic width"

let atomicRmw (addr: nativeint) (width: int) (op: int) (value: int64) : int64 =
    match width with
    | 1 | 2 ->
        let struct (aligned, shift, wordMask, fieldMask) = subWordParams addr width
        let mutable doneLoop = false
        let mutable oldField = 0u
        while not doneLoop do
            let oldWord = Volatile.Read(&refAt<int32> aligned)
            oldField <- (uint32 oldWord >>> shift) &&& fieldMask
            let updated = uint32 (applyRmwOp op (int64 oldField) value) &&& fieldMask
            let newWord = (oldWord &&& ~~~wordMask) ||| int32 (updated <<< shift)
            if Interlocked.CompareExchange(&refAt<int32> aligned, newWord, oldWord) = oldWord then
                doneLoop <- true
        int64 oldField
    | 4 ->
        let mutable doneLoop = false
        let mutable oldWord = 0
        while not doneLoop do
            oldWord <- Volatile.Read(&refAt<int32> addr)
            let updated = int32 (applyRmwOp op (int64 oldWord) value)
            if Interlocked.CompareExchange(&refAt<int32> addr, updated, oldWord) = oldWord then
                doneLoop <- true
        int64 (uint32 oldWord)
    | 8 ->
        let mutable doneLoop = false
        let mutable oldVal = 0L
        while not doneLoop do
            oldVal <- Volatile.Read(&refAt<int64> addr)
            let updated = applyRmwOp op oldVal value
            if Interlocked.CompareExchange(&refAt<int64> addr, updated, oldVal) = oldVal then
                doneLoop <- true
        oldVal
    | _ -> invalidArg (nameof width) "Unsupported atomic width"

let atomicCmpXchg (addr: nativeint) (width: int) (expected: int64) (replacement: int64) : int64 =
    match width with
    | 1 | 2 ->
        let struct (aligned, shift, wordMask, fieldMask) = subWordParams addr width
        let expectedField = uint32 expected &&& fieldMask
        let replacementField = uint32 replacement &&& fieldMask
        let mutable doneLoop = false
        let mutable oldField = 0u
        while not doneLoop do
            let oldWord = Volatile.Read(&refAt<int32> aligned)
            oldField <- (uint32 oldWord >>> shift) &&& fieldMask
            if oldField <> expectedField then
                Thread.MemoryBarrier()
                doneLoop <- true
            else
                let newWord = (oldWord &&& ~~~wordMask) ||| int32 (replacementField <<< shift)
                if Interlocked.CompareExchange(&refAt<int32> aligned, newWord, oldWord) = oldWord then
                    doneLoop <- true
        int64 oldField
    | 4 ->
        int64 (uint32 (Interlocked.CompareExchange(&refAt<int32> addr, int32 replacement, int32 expected)))
    | 8 ->
        Interlocked.CompareExchange(&refAt<int64> addr, replacement, expected)
    | _ -> invalidArg (nameof width) "Unsupported atomic width"

[<Literal>]
let private FutexSliceNs = 250_000_000L

let private atomicWaitCore (addr: nativeint) (is64: bool) (expected64: int64) (timeoutMs: float) : int =
    if not (getAgentCanBlock ()) then
        WaitResultCannotBlock
    else
        let expected32 = int32 expected64
        let inline matchesExpected () =
            if is64 then
                Interlocked.CompareExchange(&refAt<int64> addr, 0L, 0L) = expected64
            else
                Interlocked.CompareExchange(&refAt<int32> addr, 0, 0) = expected32

        if not (matchesExpected ()) then
            WaitResultNotEqual
        elif Double.IsNaN timeoutMs || Double.IsPositiveInfinity timeoutMs then
            let mutable result = -2
            while result = -2 do
                let rc = LinuxIpc.futexWait addr expected32 FutexSliceNs
                if rc = 0 then result <- WaitResultOk
                elif rc = 1 then result <- WaitResultNotEqual
                elif not (matchesExpected ()) then result <- WaitResultNotEqual
            result
        elif timeoutMs <= 0.0 then
            WaitResultTimedOut
        else
            let startTicks = Stopwatch.GetTimestamp()
            let timeoutTicks =
                let raw = timeoutMs * (float Stopwatch.Frequency / 1000.0)
                if raw >= float Int64.MaxValue then Int64.MaxValue else int64 raw
            let mutable result = -2
            while result = -2 do
                let elapsedTicks = Stopwatch.GetTimestamp() - startTicks
                let remainingTicks = timeoutTicks - elapsedTicks
                if remainingTicks <= 0L then
                    result <- WaitResultTimedOut
                else
                    let remainingNs =
                        let ns = float remainingTicks * (1_000_000_000.0 / float Stopwatch.Frequency)
                        if ns >= float FutexSliceNs then FutexSliceNs
                        elif ns < 1.0 then 1L
                        else int64 ns
                    let rc = LinuxIpc.futexWait addr expected32 remainingNs
                    if rc = 0 then result <- WaitResultOk
                    elif rc = 1 then result <- WaitResultNotEqual
            result

let atomicWait32 (addr: nativeint) (expected: int32) (timeoutMs: float) : int =
    atomicWaitCore addr false (int64 expected) timeoutMs

let atomicWait64 (addr: nativeint) (expected: int64) (timeoutMs: float) : int =
    atomicWaitCore addr true expected timeoutMs

let atomicNotify (addr: nativeint) (count: int32) : int32 =
    if count <= 0 then 0 else LinuxIpc.futexWake addr count

let atomicPause (iterations: int) : unit =
    let clamped = if iterations <= 0 then 1 elif iterations > 1024 then 1024 else iterations
    Thread.SpinWait(clamped)
