module Js.Compile.BaselineV3OsrCompletion

open System.Runtime.InteropServices

type RealOsrCompletionState = {
    Kind: Js.IR.FrameState.CompletionKind option
    Value: Js.IR.FrameState.FrameSlotOrigin option
}

let completionState (controlStack: Js.IR.FrameState.FrameSlotOrigin list) =
    let kind =
        controlStack
        |> List.tryPick (function
            | Js.IR.FrameState.FrameCompletionKind kind -> Some kind
            | _ -> None)
    let value =
        controlStack
        |> List.tryPick (function
            | Js.IR.FrameState.FrameCompletionValue origin -> Some origin
            | _ -> None)
    { Kind = kind; Value = value }

let private formatCompletionKind = function
    | Js.IR.FrameState.CompletionNormal -> "normal"
    | Js.IR.FrameState.CompletionReturn -> "return"
    | Js.IR.FrameState.CompletionThrow -> "throw"
    | Js.IR.FrameState.CompletionBreak label -> sprintf "break:%s" (defaultArg label "")
    | Js.IR.FrameState.CompletionContinue label -> sprintf "continue:%s" (defaultArg label "")

let formatCompletionState (state: RealOsrCompletionState) =
    let kind = state.Kind |> Option.map formatCompletionKind |> Option.defaultValue "-"
    let value = state.Value |> Option.map Js.Compile.JsIRFrameState.formatOrigin |> Option.defaultValue "-"
    sprintf "kind=%s value=%s" kind value

let tryThrowCompletionState (controlStack: Js.IR.FrameState.FrameSlotOrigin list) =
    let state = completionState controlStack
    match state.Kind with
    | Some Js.IR.FrameState.CompletionThrow -> Some state
    | _ -> None

let private tryHeapPointerInKnownSpace (bits: int64) : nativeint option =
    let raw = int32 bits
    if raw <> 0 && Js.Value.Tagged.isHeap raw then
        let heap = Js.Runtime.Heap.get()
        let abs = nativeint (int64 Js.Value.Tagged.heapBase + int64 raw)
        let inCurrentFromSpace = abs >= heap.FromSpaceBase() && abs < heap.FromSpaceLimit()
        let inOldGen = abs >= heap.OldGenBase() && abs < heap.OldGenEnd()
        if inCurrentFromSpace || inOldGen then Some abs else None
    else None

let tryReadPromiseStateValue (bits: int64) : (int * int64) option =
    try
        let bits = Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue bits
        match tryHeapPointerInKnownSpace bits with
        | Some ptr when Marshal.ReadByte(ptr) = Js.Value.Tagged.HeapTag.Object ->
            let header = Marshal.ReadInt32(ptr)
            let slots = header >>> 16
            if slots >= 8 && Marshal.ReadInt32(ptr + 32n) = Js.Runtime.Promise.PromiseMarkerVal then
                let stateRaw = Marshal.ReadInt32(ptr + 8n)
                let state = if Js.Value.Tagged.isSmi stateRaw then stateRaw >>> 3 else stateRaw
                let value = int64 (Marshal.ReadInt32(ptr + 12n)) |> Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue
                Some(state, value)
            else None
        | _ -> None
    with _ -> None

/// Try to decode the synthetic throw-completion marker produced by real OSR
/// continuation code. This is intentionally conservative: result bits may be an
/// arbitrary tagged value, so validate the compressed pointer is in a known heap
/// range before reading object headers/slots.
let tryReadThrowCompletion (throwCompletionMarker: int) (bits: int64) : int64 option =
    try
        match tryHeapPointerInKnownSpace bits with
        | Some abs when Marshal.ReadByte(abs) = Js.Value.Tagged.HeapTag.Array ->
            let packed = Marshal.ReadInt32(abs)
            let len = (packed >>> 16) &&& 0xFFFF
            if len >= 2 then
                let markerBits = int64 (Marshal.ReadInt32(abs + 8n))
                let markerRaw = int32 markerBits
                if (markerRaw &&& 7) = int Js.Value.Tagged.Tag.Smi && (markerRaw >>> 3) = throwCompletionMarker then
                    Some(int64 (Marshal.ReadInt32(abs + 12n)) |> Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue)
                else None
            else None
        | _ -> None
    with _ -> None
