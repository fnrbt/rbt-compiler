module Js.Compile.BaselineV3OsrSnapshot

open System
open System.Runtime.InteropServices
open Js.Compile.BaselineV3OsrTypes

let readSnapshotArraySlot (arrayBits: int64) (idx: int) =
    try Js.Runtime.Builtins.arr_get arrayBits (int64 (Js.Value.Tagged.mkSmi idx)) |> Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue
    with _ -> int64 Js.Value.Tagged.jsUndefined

let rec private closureValueFromSnapshot
    (createClosure: int -> int64 array -> int64)
    (boxCache: System.Collections.Generic.Dictionary<string, int64>)
    (createBox: int64 -> int64)
    (pointInfo: Js.Compile.BaselineJIT3.OsrPointInfo)
    (snapshotBits: int64)
    (awaitedValue: int64)
    (plan: BaselineV3OsrCompiledContinuation)
    (label: string) =
    match Map.tryFind label plan.ContinuationClosures with
    | Some(funcLabel, closureCaptures) ->
        let ftIdx = Map.tryFind funcLabel plan.FunctionTableIndices |> Option.defaultValue 0
        let captures = closureCaptures |> List.map (captureAtomFromSnapshot createClosure boxCache createBox pointInfo snapshotBits awaitedValue plan) |> List.toArray
        createClosure ftIdx captures
    | None ->
        invalidOp (sprintf "unmapped OSR closure capture: %s" label)

and captureAtomFromSnapshot
    (createClosure: int -> int64 array -> int64)
    (boxCache: System.Collections.Generic.Dictionary<string, int64>)
    (createBox: int64 -> int64)
    (pointInfo: Js.Compile.BaselineJIT3.OsrPointInfo)
    (snapshotBits: int64)
    (awaitedValue: int64)
    (plan: BaselineV3OsrCompiledContinuation)
    (atom: BaselineV3OsrCaptureAtom) =
    match atom with
    | OsrCaptureConst bits -> bits
    | OsrCaptureThis ->
        let thisBits = readSnapshotArraySlot snapshotBits 2
        if thisBits = int64 Js.Value.Tagged.jsUndefined then
            Js.Runtime.LegacyManagedRuntime.getGlobalThis() |> Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue
        else thisBits
    | OsrCaptureArg idx -> readSnapshotArraySlot (readSnapshotArraySlot snapshotBits 6) idx
    | OsrCaptureLocal idx -> readSnapshotArraySlot (readSnapshotArraySlot snapshotBits 4) idx
    | OsrCaptureCapture idx -> readSnapshotArraySlot (readSnapshotArraySlot snapshotBits 9) idx
    | OsrCaptureEval idx -> readSnapshotArraySlot (readSnapshotArraySlot snapshotBits 8) idx
    | OsrCaptureControl idx -> readSnapshotArraySlot (readSnapshotArraySlot snapshotBits 7) idx
    | OsrCaptureGlobalThis -> Js.Runtime.LegacyManagedRuntime.getGlobalThis() |> Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue
    | OsrCaptureEnv ->
        match plan.OriginalEnvCaptures with
        | Some caps -> caps |> List.map (captureAtomFromSnapshot createClosure boxCache createBox pointInfo snapshotBits awaitedValue plan) |> List.toArray |> createClosure 0
        | None -> readSnapshotArraySlot snapshotBits 11
    | OsrCaptureEnvSlot idx ->
        match plan.OriginalEnvCaptures |> Option.bind (List.tryItem idx) with
        | Some atom -> captureAtomFromSnapshot createClosure boxCache createBox pointInfo snapshotBits awaitedValue plan atom
        | None ->
            let envBits = readSnapshotArraySlot snapshotBits 11
            let raw = int32 envBits
            if raw <> 0 && Js.Value.Tagged.isHeap raw then
                try
                    let ptr = nativeint (int64 Js.Value.Tagged.heapBase + int64 raw)
                    int64 (Marshal.ReadInt32(ptr + nativeint (16 + idx * 4))) |> Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue
                with _ -> int64 Js.Value.Tagged.jsUndefined
            else int64 Js.Value.Tagged.jsUndefined
    | OsrCaptureAsyncPromise -> readSnapshotArraySlot snapshotBits 10
    | OsrCapturePending -> readSnapshotArraySlot snapshotBits 1
    | OsrCaptureResumeValue -> awaitedValue
    | OsrCaptureAwaitControl idx ->
        match pointInfo.CanonicalControlStack |> List.tryItem idx, pointInfo.CanonicalResume with
        | Some origin, Some resume when origin = resume -> awaitedValue
        | _ -> readSnapshotArraySlot (readSnapshotArraySlot snapshotBits 7) idx
    | OsrCaptureClosure label -> closureValueFromSnapshot createClosure boxCache createBox pointInfo snapshotBits awaitedValue plan label
    | OsrCaptureBox(label, initial) ->
        match boxCache.TryGetValue label with
        | true, bits -> bits
        | _ ->
            let bits = captureAtomFromSnapshot createClosure boxCache createBox pointInfo snapshotBits awaitedValue plan initial |> createBox
            boxCache.[label] <- bits
            bits
    | OsrCaptureProperty(OsrCaptureGlobalThis, name) ->
        Js.Runtime.LegacyManagedRuntime.getGlobalProperty name |> Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue
    | OsrCaptureProperty(baseAtom, name) ->
        let baseBits = captureAtomFromSnapshot createClosure boxCache createBox pointInfo snapshotBits awaitedValue plan baseAtom
        let keyBits = int64 (Js.Runtime.Heap.get().AllocPermanentStringValue(name).Bits)
        try Js.Runtime.Builtins.obj_get_by_name baseBits keyBits |> Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue
        with _ -> int64 Js.Value.Tagged.jsUndefined
    | OsrCaptureUnresolved label -> invalidOp (sprintf "unresolved OSR capture reached snapshot materialization: %s" label)
