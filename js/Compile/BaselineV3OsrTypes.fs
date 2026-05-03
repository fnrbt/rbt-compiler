module Js.Compile.BaselineV3OsrTypes

/// Descriptor-selected value source used to materialize real await-resume
/// continuation captures from a B3 OSR snapshot.
type BaselineV3OsrCaptureAtom =
    | OsrCaptureUnresolved of string
    | OsrCaptureClosure of string
    | OsrCaptureBox of string * BaselineV3OsrCaptureAtom
    | OsrCaptureConst of int64
    | OsrCaptureThis
    | OsrCaptureArg of int
    | OsrCaptureLocal of int
    | OsrCaptureCapture of int
    | OsrCaptureEval of int
    | OsrCaptureControl of int
    | OsrCaptureGlobalThis
    | OsrCaptureEnv
    | OsrCaptureEnvSlot of int
    | OsrCaptureAsyncPromise
    | OsrCapturePending
    | OsrCaptureResumeValue
    | OsrCaptureAwaitControl of int
    | OsrCaptureProperty of BaselineV3OsrCaptureAtom * string

type BaselineV3OsrResumeMode =
    | FulfilledAwaitResume
    | RejectedAwaitResume

type BaselineV3OsrAwaitOutcome =
    | OsrAwaitPending of int64
    | OsrAwaitFulfilled of int64
    | OsrAwaitRejected of int64

let osrAwaitOutcomePendingTag = 0
let osrAwaitOutcomeFulfilledTag = 1
let osrAwaitOutcomeRejectedTag = 2

let resumeModeOfAwaitOutcome = function
    | OsrAwaitRejected _ -> RejectedAwaitResume
    | OsrAwaitPending _
    | OsrAwaitFulfilled _ -> FulfilledAwaitResume

let valueOfAwaitOutcome = function
    | OsrAwaitPending bits
    | OsrAwaitFulfilled bits
    | OsrAwaitRejected bits -> bits

let tagOfAwaitOutcome = function
    | OsrAwaitPending _ -> osrAwaitOutcomePendingTag
    | OsrAwaitFulfilled _ -> osrAwaitOutcomeFulfilledTag
    | OsrAwaitRejected _ -> osrAwaitOutcomeRejectedTag

let tagBitsOfAwaitOutcome outcome =
    int64 (Js.Value.Tagged.mkSmi (tagOfAwaitOutcome outcome))

let isPendingAwaitOutcome = function
    | OsrAwaitPending _ -> true
    | OsrAwaitFulfilled _
    | OsrAwaitRejected _ -> false

let isRejectedAwaitOutcome = function
    | OsrAwaitRejected _ -> true
    | OsrAwaitPending _
    | OsrAwaitFulfilled _ -> false

let shouldUseRejectedControlEntry awaitOutcome (completionKind: Js.IR.FrameState.CompletionKind option) hasRejectedContinuation =
    resumeModeOfAwaitOutcome awaitOutcome = RejectedAwaitResume
    && hasRejectedContinuation
    && completionKind.IsNone

let rec formatOsrCaptureAtom = function
    | OsrCaptureUnresolved label -> sprintf "unresolved(%s)" label
    | OsrCaptureClosure label -> sprintf "closure(%s)" label
    | OsrCaptureBox(label, initial) -> sprintf "box(%s=%s)" label (formatOsrCaptureAtom initial)
    | OsrCaptureConst bits -> sprintf "const(0x%X)" (uint64 bits)
    | OsrCaptureThis -> "this"
    | OsrCaptureArg i -> sprintf "arg[%d]" i
    | OsrCaptureLocal i -> sprintf "local[%d]" i
    | OsrCaptureCapture i -> sprintf "capture[%d]" i
    | OsrCaptureEval i -> sprintf "eval[%d]" i
    | OsrCaptureControl i -> sprintf "control[%d]" i
    | OsrCaptureGlobalThis -> "globalThis"
    | OsrCaptureEnv -> "env"
    | OsrCaptureEnvSlot i -> sprintf "env[%d]" i
    | OsrCaptureAsyncPromise -> "asyncPromise"
    | OsrCapturePending -> "pending"
    | OsrCaptureResumeValue -> "resumeValue"
    | OsrCaptureAwaitControl i -> sprintf "awaitControl[%d]" i
    | OsrCaptureProperty(baseAtom, name) -> sprintf "%s.%s" (formatOsrCaptureAtom baseAtom) name

type BaselineV3OsrCompiledContinuation = {
    Address: int64
    RealAwaitResume: bool
    RejectedControlEntry: bool
    CaptureLabels: string list
    CaptureAtoms: BaselineV3OsrCaptureAtom list
    InnerContinuationAddress: int64 option
    ContinuationClosures: Map<string, string * BaselineV3OsrCaptureAtom list>
    FunctionTableIndices: Map<string, int>
    OriginalEnvCaptures: BaselineV3OsrCaptureAtom list option
}

let canHandleRejectedAwaitOutcome (completionKind: Js.IR.FrameState.CompletionKind option) (plan: BaselineV3OsrCompiledContinuation) =
    plan.RealAwaitResume && (completionKind.IsSome || plan.RejectedControlEntry)

let shouldSuppressRejectedAwaitOuterChildren (completionKind: Js.IR.FrameState.CompletionKind option) (plan: BaselineV3OsrCompiledContinuation) =
    completionKind.IsNone && plan.RejectedControlEntry

type BaselineV3OsrResumeDecision = {
    SuspendPendingAwait: bool
    InvokeContinuation: bool
    SuppressRejectedOuterChildren: bool
}

let decideBaselineV3OsrResume promiseResumeEnabled invokeScaffoldEnabled awaitOutcome completionKind continuationPlan =
    let suspendPendingAwait =
        promiseResumeEnabled && isPendingAwaitOutcome awaitOutcome
    let invokeContinuation =
        (invokeScaffoldEnabled && not suspendPendingAwait)
        || (promiseResumeEnabled
            && not (isPendingAwaitOutcome awaitOutcome)
            && (not (isRejectedAwaitOutcome awaitOutcome)
                || canHandleRejectedAwaitOutcome completionKind continuationPlan))
    let suppressRejectedOuterChildren =
        invokeContinuation
        && isRejectedAwaitOutcome awaitOutcome
        && shouldSuppressRejectedAwaitOuterChildren completionKind continuationPlan
    { SuspendPendingAwait = suspendPendingAwait
      InvokeContinuation = invokeContinuation
      SuppressRejectedOuterChildren = suppressRejectedOuterChildren }

let emptyCompiledContinuation = {
    Address = 0L
    RealAwaitResume = false
    RejectedControlEntry = false
    CaptureLabels = []
    CaptureAtoms = []
    InnerContinuationAddress = None
    ContinuationClosures = Map.empty
    FunctionTableIndices = Map.empty
    OriginalEnvCaptures = None
}
