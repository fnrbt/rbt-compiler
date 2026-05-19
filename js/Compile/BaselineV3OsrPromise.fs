module Js.Compile.BaselineV3OsrPromise

open System
open System.Runtime.InteropServices
open Js.Asm.Jit

type InvokeApply = JitCompiler -> int64 -> int64 -> int64 -> int64

let tryPromisePtr (promiseBits: int64) : nativeint option =
    Js.Runtime.ManagedBoundary.recordLegacyRawJsValueUse "BaselineV3OsrPromise.tryPromisePtr"
    let bits = Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue promiseBits
    let raw = int32 bits
    if raw <> 0 && Js.Value.Tagged.isHeap raw then
        try
            let ptr = nativeint (int64 Js.Value.Tagged.heapBase + int64 raw)
            let tag = int (Js.Value.Tagged.readHeapTagVal raw)
            let header = Marshal.ReadInt32(ptr)
            let slots = header >>> 16
            if tag = 2 && slots >= 8 && Marshal.ReadInt32(ptr + 32n) = Js.Runtime.Promise.PromiseMarkerVal then Some ptr else None
        with _ -> None
    else None

let isFunctionBits (bits: int64) =
    let raw = int32 (Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue bits)
    raw <> 0 && Js.Value.Tagged.isHeap raw && int (Js.Value.Tagged.readHeapTagVal raw) = 3

let trySetContinuation (promiseBits: int64) (closureBits: int64) : bool =
    match tryPromisePtr promiseBits with
    | Some ptr ->
        try
            Marshal.WriteInt32(ptr + 16n, int32 closureBits)
            true
        with _ -> false
    | None -> false

let promiseStateFromPtr (ptr: nativeint) =
    let stateRaw = Marshal.ReadInt32(ptr + 8n)
    if Js.Value.Tagged.isSmi stateRaw then stateRaw >>> 3 else stateRaw

let promiseValueFromPtr (ptr: nativeint) =
    int64 (Marshal.ReadInt32(ptr + 12n)) |> Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue

let promiseChildrenFromPtr (ptr: nativeint) =
    int64 (Marshal.ReadInt32(ptr + 20n)) |> Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue

let detachChildren promiseBits =
    match tryPromisePtr promiseBits with
    | Some ptr ->
        let children = promiseChildrenFromPtr ptr
        Marshal.WriteInt32(ptr + 20n, int32 Js.Value.Tagged.jsUndefined)
        Some(ptr, children)
    | None -> None

let restoreChildren (ptr: nativeint, childrenBits: int64) =
    Marshal.WriteInt32(ptr + 20n, int32 childrenBits)

let resetStateToPending promiseBits =
    match tryPromisePtr promiseBits with
    | Some ptr -> Marshal.WriteInt32(ptr + 8n, int32 (Js.Value.Tagged.mkSmi Js.Runtime.Promise.StatePending))
    | None -> ()

let valueFromPromiseBitsOr fallback promiseBits =
    match tryPromisePtr promiseBits with
    | Some ptr -> promiseValueFromPtr ptr
    | None -> fallback

let stateFromPromiseBitsOrResolved promiseBits =
    match tryPromisePtr promiseBits with
    | Some ptr -> int64 (promiseStateFromPtr ptr)
    | None -> int64 Js.Runtime.Promise.StateResolved

let private traceEnabled () = Environment.GetEnvironmentVariable("JS_BASELINE_V3_TRACE_OSR") = "1"

let private forEachChild childrenBits processChild =
    if childrenBits <> 0L && childrenBits <> int64 Js.Value.Tagged.jsUndefined && childrenBits <> int64 Js.Value.Tagged.jsNull then
        if tryPromisePtr childrenBits |> Option.isSome then
            processChild childrenBits
        else
            let lenBits = Js.Runtime.Builtins.arr_len_smi childrenBits
            let rawLen = int32 lenBits
            let len = if (rawLen &&& 7) = int Js.Value.Tagged.Tag.Smi then rawLen >>> 3 else 0
            for i = 0 to max 0 (len - 1) do
                let childBits = Js.Runtime.Builtins.arr_get childrenBits (int64 (Js.Value.Tagged.mkSmi i)) |> Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue
                processChild childBits

let settleRaw (tierUpJit: JitCompiler option) (invokeApplyOpt: InvokeApply option) (settledState: int) (promiseBits: int64) (settledBits: int64) : bool =
    let rec settleOne (stateToWrite: int) (promiseBits: int64) (valueBits: int64) : bool =
        match tryPromisePtr promiseBits with
        | None -> false
        | Some ptr ->
            let state = promiseStateFromPtr ptr
            if state <> Js.Runtime.Promise.StatePending then true
            else
                Marshal.WriteInt32(ptr + 8n, int32 (Js.Value.Tagged.mkSmi stateToWrite))
                Marshal.WriteInt32(ptr + 12n, int32 valueBits)
                let childrenBits = promiseChildrenFromPtr ptr
                if traceEnabled() then
                    eprintfn "[blv3-osr-outer-children] promise=0x%X state=%d children=0x%X" (uint64 promiseBits) stateToWrite (uint64 childrenBits)
                let processChild childBits =
                    match tryPromisePtr childBits with
                    | None -> ()
                    | Some childPtr ->
                        let handlerSlot = if stateToWrite = Js.Runtime.Promise.StateResolved then 24n else 28n
                        let handler = int64 (Marshal.ReadInt32(childPtr + handlerSlot)) |> Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue
                        if traceEnabled() then
                            eprintfn "[blv3-osr-outer-child] child=0x%X state=%d handler=0x%X isFn=%b" (uint64 childBits) stateToWrite (uint64 handler) (isFunctionBits handler)
                        if isFunctionBits handler then
                            match tierUpJit, invokeApplyOpt with
                            | Some jit, Some invokeApply ->
                                try
                                    let argsBits = Js.Compile.BaselineV3OsrMaterialize.createArgsArray [| valueBits |]
                                    let mapped = invokeApply jit handler (int64 Js.Value.Tagged.jsUndefined) argsBits
                                    ignore (settleOne Js.Runtime.Promise.StateResolved childBits mapped)
                                with ex ->
                                    if traceEnabled() then
                                        eprintfn "[blv3-osr-outer-child-handler-error] child=0x%X %s" (uint64 childBits) ex.Message
                                    ignore (settleOne Js.Runtime.Promise.StateRejected childBits (int64 Js.Value.Tagged.jsUndefined))
                            | _ -> ignore (settleOne stateToWrite childBits valueBits)
                        else
                            ignore (settleOne stateToWrite childBits valueBits)
                forEachChild childrenBits processChild
                true
    try settleOne settledState promiseBits settledBits with _ -> false

let notifySettled (tierUpJit: JitCompiler option) (invokeApplyOpt: InvokeApply option) (settledState: int) (promiseBits: int64) (valueBits: int64) : bool =
    let settleChild (stateToWrite: int) (childBits: int64) (childValueBits: int64) : unit =
        match tryPromisePtr childBits with
        | None -> ()
        | Some childPtr ->
            let state = promiseStateFromPtr childPtr
            if state = Js.Runtime.Promise.StatePending then
                Marshal.WriteInt32(childPtr + 8n, int32 (Js.Value.Tagged.mkSmi stateToWrite))
                Marshal.WriteInt32(childPtr + 12n, int32 childValueBits)
    let processChild childBits =
        match tryPromisePtr childBits with
        | None -> ()
        | Some childPtr ->
            let childState = promiseStateFromPtr childPtr
            if childState = Js.Runtime.Promise.StatePending then
                let handlerSlot = if settledState = Js.Runtime.Promise.StateResolved then 24n else 28n
                let handler = int64 (Marshal.ReadInt32(childPtr + handlerSlot)) |> Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue
                if isFunctionBits handler then
                    match tierUpJit, invokeApplyOpt with
                    | Some jit, Some invokeApply ->
                        try
                            let argsBits = Js.Compile.BaselineV3OsrMaterialize.createArgsArray [| valueBits |]
                            let mapped = invokeApply jit handler (int64 Js.Value.Tagged.jsUndefined) argsBits
                            settleChild Js.Runtime.Promise.StateResolved childBits mapped
                        with _ ->
                            settleChild Js.Runtime.Promise.StateRejected childBits (int64 Js.Value.Tagged.jsUndefined)
                    | _ -> settleChild settledState childBits valueBits
                else
                    settleChild settledState childBits valueBits
    try
        match tryPromisePtr promiseBits with
        | None -> false
        | Some ptr ->
            let state = promiseStateFromPtr ptr
            if state <> settledState then false else
            forEachChild (promiseChildrenFromPtr ptr) processChild
            true
    with _ -> false
