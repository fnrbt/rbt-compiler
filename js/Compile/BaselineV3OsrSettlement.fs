module Js.Compile.BaselineV3OsrSettlement

open Js.Compile.BaselineV3OsrTypes

type OuterSettleInput = {
    AwaitOutcome: BaselineV3OsrAwaitOutcome
    CompletionKind: Js.IR.FrameState.CompletionKind option
    IsThrowCompletionOsrPoint: bool
    ContinuationPlan: BaselineV3OsrCompiledContinuation
    PromiseResumeEnabled: bool
    ThrowCompletionMarker: int
    ResolveRawPromise: int64 -> int64 -> bool
    RejectRawPromise: int64 -> int64 -> bool
    NotifyResolvedPromise: int64 -> int64 -> bool
    NotifyRejectedPromise: int64 -> int64 -> bool
    SnapshotBits: int64
    ResultBits: int64
    PointId: int
    FtIdx: int
}

let settleOuterPromiseFromOsrResult input =
    if input.PromiseResumeEnabled && not (isPendingAwaitOutcome input.AwaitOutcome) then
        try
            let outerPromiseBits = Js.Compile.BaselineV3OsrRuntime.snapshotOuterPromiseBits input.SnapshotBits
            let tryOsrPromiseStateValue bits =
                Js.Compile.BaselineV3OsrCompletion.tryReadPromiseStateValue bits
            let tryOsrThrowCompletion bits =
                Js.Compile.BaselineV3OsrCompletion.tryReadThrowCompletion input.ThrowCompletionMarker bits
            if isRejectedAwaitOutcome input.AwaitOutcome
               && not (canHandleRejectedAwaitOutcome input.CompletionKind input.ContinuationPlan && input.ResultBits <> input.SnapshotBits) then
                let reasonBits = valueOfAwaitOutcome input.AwaitOutcome
                let ok = input.RejectRawPromise outerPromiseBits reasonBits
                if Js.Compile.BaselineV3OsrRuntime.traceEnabled() then
                    eprintfn "[blv3-osr-outer-reject] point=%d ft=%d ok=%b outer=0x%X reason=0x%X" input.PointId input.FtIdx ok (uint64 outerPromiseBits) (uint64 reasonBits)
            else
                match tryOsrThrowCompletion input.ResultBits with
                | Some reasonBits ->
                    let ok = input.RejectRawPromise outerPromiseBits reasonBits
                    if Js.Compile.BaselineV3OsrRuntime.traceEnabled() then
                        eprintfn "[blv3-osr-outer-throw] point=%d ft=%d ok=%b outer=0x%X reason=0x%X" input.PointId input.FtIdx ok (uint64 outerPromiseBits) (uint64 reasonBits)
                | None when isRejectedAwaitOutcome input.AwaitOutcome
                            && shouldSuppressRejectedAwaitOuterChildren input.CompletionKind input.ContinuationPlan
                            && input.ResultBits = int64 Js.Value.Tagged.jsUndefined
                            ->
                    let reasonBits = valueOfAwaitOutcome input.AwaitOutcome
                    Js.Compile.BaselineV3OsrPromise.resetStateToPending outerPromiseBits
                    let ok = input.RejectRawPromise outerPromiseBits reasonBits
                    if Js.Compile.BaselineV3OsrRuntime.traceEnabled() then
                        eprintfn "[blv3-osr-outer-rejected-resume-preserve] point=%d ft=%d ok=%b outer=0x%X reason=0x%X" input.PointId input.FtIdx ok (uint64 outerPromiseBits) (uint64 reasonBits)
                | None when input.ResultBits = outerPromiseBits && input.ContinuationPlan.RealAwaitResume ->
                    match tryOsrPromiseStateValue input.ResultBits with
                    | Some(state, value) when state = Js.Runtime.Promise.StateResolved ->
                        let ok = if value = outerPromiseBits then true else input.NotifyResolvedPromise outerPromiseBits value
                        if Js.Compile.BaselineV3OsrRuntime.traceEnabled() then
                            eprintfn "[blv3-osr-outer-real-self-resolved] point=%d ft=%d ok=%b outer=0x%X value=0x%X" input.PointId input.FtIdx ok (uint64 outerPromiseBits) (uint64 value)
                    | Some(state, value) when state = Js.Runtime.Promise.StateRejected ->
                        let ok = input.NotifyRejectedPromise outerPromiseBits value
                        if Js.Compile.BaselineV3OsrRuntime.traceEnabled() then
                            eprintfn "[blv3-osr-outer-real-self-rejected] point=%d ft=%d ok=%b outer=0x%X reason=0x%X" input.PointId input.FtIdx ok (uint64 outerPromiseBits) (uint64 value)
                    | Some(state, _) ->
                        if Js.Compile.BaselineV3OsrRuntime.traceEnabled() then
                            eprintfn "[blv3-osr-outer-real-self-pending] point=%d ft=%d outer=0x%X state=%d" input.PointId input.FtIdx (uint64 outerPromiseBits) state
                    | None -> ()
                | None when input.ResultBits <> input.SnapshotBits && input.ResultBits <> outerPromiseBits && input.ContinuationPlan.RealAwaitResume ->
                    match tryOsrPromiseStateValue input.ResultBits with
                    | Some(state, value) when state = Js.Runtime.Promise.StateResolved ->
                        let ok = if value = outerPromiseBits then true else input.ResolveRawPromise outerPromiseBits value
                        if Js.Compile.BaselineV3OsrRuntime.traceEnabled() then
                            eprintfn "[blv3-osr-outer-real-adopt-resolved] point=%d ft=%d ok=%b outer=0x%X promise=0x%X value=0x%X" input.PointId input.FtIdx ok (uint64 outerPromiseBits) (uint64 input.ResultBits) (uint64 value)
                    | Some(state, value) when state = Js.Runtime.Promise.StateRejected ->
                        let ok = input.RejectRawPromise outerPromiseBits value
                        if Js.Compile.BaselineV3OsrRuntime.traceEnabled() then
                            eprintfn "[blv3-osr-outer-real-adopt-rejected] point=%d ft=%d ok=%b outer=0x%X promise=0x%X reason=0x%X" input.PointId input.FtIdx ok (uint64 outerPromiseBits) (uint64 input.ResultBits) (uint64 value)
                    | Some(state, _) ->
                        if Js.Compile.BaselineV3OsrRuntime.traceEnabled() then
                            eprintfn "[blv3-osr-outer-real-pending-result] point=%d ft=%d outer=0x%X promise=0x%X state=%d" input.PointId input.FtIdx (uint64 outerPromiseBits) (uint64 input.ResultBits) state
                    | None when input.IsThrowCompletionOsrPoint && input.ResultBits = int64 Js.Value.Tagged.jsUndefined ->
                        if Js.Compile.BaselineV3OsrRuntime.traceEnabled() then
                            eprintfn "[blv3-osr-outer-real-throw-undefined-result] point=%d ft=%d outer=0x%X" input.PointId input.FtIdx (uint64 outerPromiseBits)
                    | None ->
                        let ok = input.ResolveRawPromise outerPromiseBits input.ResultBits
                        if Js.Compile.BaselineV3OsrRuntime.traceEnabled() then
                            eprintfn "[blv3-osr-outer-real-resolve] point=%d ft=%d ok=%b outer=0x%X value=0x%X" input.PointId input.FtIdx ok (uint64 outerPromiseBits) (uint64 input.ResultBits)
                | None when input.ResultBits <> input.SnapshotBits && input.ResultBits <> outerPromiseBits ->
                    let ok = input.ResolveRawPromise outerPromiseBits input.ResultBits
                    if Js.Compile.BaselineV3OsrRuntime.traceEnabled() then
                        eprintfn "[blv3-osr-outer-resolve] point=%d ft=%d ok=%b outer=0x%X value=0x%X" input.PointId input.FtIdx ok (uint64 outerPromiseBits) (uint64 input.ResultBits)
                | None -> ()
        with ex ->
            eprintfn "[blv3-osr-outer-settle] ERROR ft=%d point=%d: %s" input.FtIdx input.PointId ex.Message
