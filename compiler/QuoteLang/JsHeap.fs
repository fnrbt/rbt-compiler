/// Opaque QuoteLang API for interacting with JS heap values.
///
/// Runtime code should use this module instead of inspecting JS tags or heap
/// layout directly. The functions are markers: their bodies are never executed
/// by managed code. QuoteLang lowering maps them to JIT runtime operations.
module Js.QuoteLang.JsHeap

[<Struct>]
type Value = private Value of int64

[<Struct>]
type Name = private Name of int64

module ValueKind =
    let undefined = 0L
    let null_ = 1L
    let false_ = 2L
    let true_ = 3L
    let number = 4L
    let string = 5L
    let array = 6L
    let object = 7L
    let function_ = 8L
    let other = 9L

/// A `Name` is an opaque property-name handle. Runtime code must pass names
/// through these handles so the lowering path can use the shape name-symbol
/// machinery instead of treating property keys as ordinary strings.
let undefined () : Value = failwith "QuoteLang marker"
let null_ () : Value = failwith "QuoteLang marker"
let bool (_value: bool) : Value = failwith "QuoteLang marker"
let int (_value: int64) : Value = failwith "QuoteLang marker"
/// Allocates a JS HeapNumber from raw IEEE754 float64 bits on the JIT heap.
let numberFromFloat64Bits (_bits: int64) : Value = failwith "QuoteLang marker"
let intValue (_value: Value) : int64 = failwith "QuoteLang marker"
/// Coerces to Number and returns explicit IEEE754 float64 bits.
let float64Bits (_value: Value) : int64 = failwith "QuoteLang marker"

let nameLiteral (_name: string) : Name = failwith "QuoteLang marker"
let stringLiteral (_value: string) : Value = failwith "QuoteLang marker"
let functionValue ([<Js.QuoteLang.QuoteLang.JsCallable>] _function: 'fn) (_name: Name) : Value = failwith "QuoteLang marker"
let toString (_value: Value) : Value = failwith "QuoteLang marker"
let objectToStringTag (_value: Value) : Value = failwith "QuoteLang marker"
let concat (_left: Value) (_right: Value) : Value = failwith "QuoteLang marker"
let arrayJoinFast (_array: Value) (_separator: Value) : Value = failwith "QuoteLang marker"
let base64EncodeLatin1 (_value: Value) : Value = failwith "QuoteLang marker"
let base64DecodeLatin1 (_value: Value) : Value = failwith "QuoteLang marker"
let strictEquals (_left: Value) (_right: Value) : Value = failwith "QuoteLang marker"
let sameValue (_left: Value) (_right: Value) : Value = failwith "QuoteLang marker"
let kind (_value: Value) : int64 = failwith "QuoteLang marker"
let stringLength (_value: Value) : int64 = failwith "QuoteLang marker"
let stringCharCodeAt (_value: Value) (_index: int64) : int64 = failwith "QuoteLang marker"
let stringSlice (_value: Value) (_start: int64) (_length: int64) : Value = failwith "QuoteLang marker"
let stringFromCodeUnit (_codeUnit: int64) : Value = failwith "QuoteLang marker"
let isRegex (_value: Value) : Value = failwith "QuoteLang marker"
let regexCompile (_source: Value) (_flags: Value) : Value = failwith "QuoteLang marker"
let regexIsGlobal (_value: Value) : Value = failwith "QuoteLang marker"
let regexGetLastIndex (_value: Value) : Value = failwith "QuoteLang marker"
let regexSetLastIndex (_value: Value) (_index: Value) : Value = failwith "QuoteLang marker"
let regexGetSource (_value: Value) : Value = failwith "QuoteLang marker"
let regexGetFlagsBits (_value: Value) : Value = failwith "QuoteLang marker"
let regexExecFrom (_regex: Value) (_str: Value) (_start: Value) : Value = failwith "QuoteLang marker"
let regexTest (_regex: Value) (_str: Value) : Value = failwith "QuoteLang marker"
let strSearchRegex (_str: Value) (_regex: Value) : Value = failwith "QuoteLang marker"
let strMatchRegex (_str: Value) (_regex: Value) : Value = failwith "QuoteLang marker"
let parseIntValue (_value: Value) : Value = failwith "QuoteLang marker"
let parseIntRadixValue (_value: Value) (_radix: Value) : Value = failwith "QuoteLang marker"
let numberToFixed (_value: Value) (_digits: Value) : Value = failwith "QuoteLang marker"
let numberToStringRadix (_value: Value) (_radix: Value) : Value = failwith "QuoteLang marker"
let mathFloor (_value: Value) : Value = failwith "QuoteLang marker"
let mathCeil (_value: Value) : Value = failwith "QuoteLang marker"
let mathRound (_value: Value) : Value = failwith "QuoteLang marker"
let mathRandom () : Value = failwith "QuoteLang marker"
let mathClz32 (_value: Value) : Value = failwith "QuoteLang marker"
let mathImul (_left: Value) (_right: Value) : Value = failwith "QuoteLang marker"
let consoleLogValue (_value: Value) : Value = failwith "QuoteLang marker"
let consoleLogSpace () : Value = failwith "QuoteLang marker"
let consoleLogNewline () : Value = failwith "QuoteLang marker"
let symbolAlloc () : Value = failwith "QuoteLang marker"
let wellKnownSymbol (_id: int64) : Value = failwith "QuoteLang marker"
let publishSymbolContext
    (_ctor: Value)
    (_proto: Value)
    (_iterator: Value)
    (_toPrimitive: Value)
    (_toStringTag: Value)
    (_hasInstance: Value)
    : Value =
    failwith "QuoteLang marker"

let publishErrorContext
    (_typeErrorNull: Value)
    (_typeErrorUndefined: Value)
    (_rangeError: Value)
    : Value =
    failwith "QuoteLang marker"

let runtimeScratchRoot0 () : Value = failwith "QuoteLang marker"
let runtimeScratchRoot1 () : Value = failwith "QuoteLang marker"
let runtimeScratchRoot2 () : Value = failwith "QuoteLang marker"
let runtimeScratchRoot3 () : Value = failwith "QuoteLang marker"
let runtimeScratchInt3 () : int64 = failwith "QuoteLang marker"

module RuntimeContextSlot =
    let promiseReactionQueue = 0L
    let promiseUnhandledQueue = 1L
    let promiseDeferredReactionQueue = 2L
    let promiseReactionDrain = 3L
    let messageChannelQueue = 4L
    let browserTimerState = 5L
    let browserFetchState = 6L
    let domState = 7L
    let fileReaderQueue = 8L
    let postMessageQueue = 9L
    let animationFinishQueue = 10L
    let objectUrlRegistry = 11L
    let objectUrlNext = 12L
    let webRtcRegistry = 13L
    let nativeMicrotaskDeferredHead = 14L
    let nativeMicrotaskDeferredTail = 15L
    let mediaSourceOpenQueue = 16L
    let sourceBufferUpdateQueue = 17L
    let arrayIteratorFunction = 18L
    // 19..26: suspension intrinsics and spread roots, numbered in CoroutineLayout.ContextSlot.
    /// %ArrayIteratorPrototype% and the `next` it was created with: array iteration is
    /// unobservable (and for-of may index the array directly) only while
    /// `Array.prototype[Symbol.iterator]` and this `next` are both the originals.
    let arrayIteratorPrototype = 27L
    let arrayIteratorNext = 28L
    // 29..45: iteration protocol and async intrinsics, numbered in CoroutineLayout.ContextSlot.
    // 46..55: language-construct intrinsics, numbered in LangIntrinsicsRuntime.Slot.

let runtimeContextGet (_slotId: int64) : Value = failwith "QuoteLang marker"
let runtimeContextSet (_slotId: int64) (_value: Value) : Value = failwith "QuoteLang marker"

let call (_fn: Value) (_thisArg: Value) (_argsArray: Value) : Value = failwith "QuoteLang marker"
let callProtected (_fn: Value) (_thisArg: Value) (_argsArray: Value) : Value = failwith "QuoteLang marker"
let call0 (_fn: Value) (_thisArg: Value) : Value = failwith "QuoteLang marker"
let call1 (_fn: Value) (_thisArg: Value) (_arg0: Value) : Value = failwith "QuoteLang marker"
let call2 (_fn: Value) (_thisArg: Value) (_arg0: Value) (_arg1: Value) : Value = failwith "QuoteLang marker"
let call3 (_fn: Value) (_thisArg: Value) (_arg0: Value) (_arg1: Value) (_arg2: Value) : Value = failwith "QuoteLang marker"
let call4 (_fn: Value) (_thisArg: Value) (_arg0: Value) (_arg1: Value) (_arg2: Value) (_arg3: Value) : Value = failwith "QuoteLang marker"
let call5 (_fn: Value) (_thisArg: Value) (_arg0: Value) (_arg1: Value) (_arg2: Value) (_arg3: Value) (_arg4: Value) : Value = failwith "QuoteLang marker"
let call1Protected (_fn: Value) (_thisArg: Value) (_arg0: Value) : Value = failwith "QuoteLang marker"
let call2Protected (_fn: Value) (_thisArg: Value) (_arg0: Value) (_arg1: Value) : Value = failwith "QuoteLang marker"
let hasException () : bool = failwith "QuoteLang marker"
let takeException () : Value = failwith "QuoteLang marker"
let throwValue (_value: Value) : Value = failwith "QuoteLang marker"

let globalThis () : Value = failwith "QuoteLang marker"
let intrinsicArrayPrototype () : Value = failwith "QuoteLang marker"
let intrinsicStringPrototype () : Value = failwith "QuoteLang marker"
let newObject () : Value = failwith "QuoteLang marker"
let newObjectWithPrototype (_prototype: Value) : Value = failwith "QuoteLang marker"
let proxyCreate (_target: Value) (_handler: Value) (_getTrap: Value) (_setTrap: Value) (_hasTrap: Value) : Value = failwith "QuoteLang marker"
let proxyTarget (_obj: Value) : Value = failwith "QuoteLang marker"
let prototypeOf (_obj: Value) : Value = failwith "QuoteLang marker"
let setPrototype (_obj: Value) (_prototype: Value) : Value = failwith "QuoteLang marker"
let get (_obj: Value) (_name: Name) : Value = failwith "QuoteLang marker"
/// Property read with the semantics of a JS `obj.name` read: runs an accessor's
/// getter and a proxy's `get` trap (plain `get` answers an accessor property with the
/// accessor marker). An exception thrown by the getter propagates.
let getInvokingAccessors (_obj: Value) (_name: Name) : Value = failwith "QuoteLang marker"
let getByValue (_obj: Value) (_key: Value) : Value = failwith "QuoteLang marker"
let getOwnPropertyDescriptor (_obj: Value) (_key: Value) : Value = failwith "QuoteLang marker"
let set (_obj: Value) (_name: Name) (_value: Value) : Value = failwith "QuoteLang marker"
let setByValue (_obj: Value) (_key: Value) (_value: Value) : Value = failwith "QuoteLang marker"

module HiddenSlot =
    let hostHandle = 2L
    let iteratorIndex = 3L
    let iteratorSource = 4L
    let arrayIteratorSource = 5L
    let mapKeys = 6L
    let mapValues = 7L
    let setItems = 8L
    let weakMapKeys = 9L
    let weakMapValues = 10L
    let weakSetItems = 11L
    let mapStringIndex = 200L
    let setStringIndex = 201L
    let weakMapObjectIndex = 202L
    let weakCollectionObjectKey = 203L
    let weakCollectionNextObjectKey = 204L
    let mapObjectIndex = 205L
    let setObjectIndex = 206L
    let animationTimeline = 12L
    let keyframeEffectKeyframes = 13L
    let keyframeEffectTiming = 14L
    let performanceStartMs = 15L
    let dateMs = 16L
    let promiseState = 19L
    let promiseValue = 20L
    let promiseHandlers = 21L
    let promiseHandled = 22L
    let messagePortClosed = 24L
    let messagePortPeer = 25L
    let blobText = 27L
    let blobByteChain = 125L
    let fileReaderToken = 29L
    let storageData = 30L
    let cacheStorageEntries = 31L
    let cacheEntries = 32L
    let cacheName = 33L
    let mediaQueryListeners = 34L
    let customElementUpgraded = 35L
    let customElementState = 36L
    let customElementFlushCallback = 37L
    let eventListeners = 38L
    let eventStopImmediatePropagation = 40L
    let eventDispatchPath = 41L
    let templateContent = 42L
    let mutationObserverCallback = 43L
    let mutationObserverRecords = 44L
    let mutationObserverTargets = 45L
    let intersectionObserverCallback = 46L
    let intersectionObserverTargets = 47L
    let mediaSource = 48L
    let mediaSourceOwner = 50L
    let urlSearchParamsEntries = 51L
    let formDataEntries = 52L
    let namespaceUri = 54L
    let classListOwner = 55L
    let datasetOwner = 56L
    let styleOwner = 57L
    let styleComputed = 58L
    let canvasContextHandle = 59L
    let canvasContext2d = 60L
    let canvasFillStyle = 61L
    let canvasStrokeStyle = 62L
    let canvasLineWidth = 63L
    let canvasGlobalAlpha = 64L
    let canvasFont = 65L
    let locationHref = 66L
    let responseBody = 67L
    let responseText = 68L
    let headersMap = 69L
    let browserFetchNextId = 71L
    let xhrListeners = 72L
    let xhrHeaders = 73L
    let xhrResponseHeaders = 74L
    let xhrMethod = 75L
    let xhrUrl = 76L
    let xhrAsync = 77L
    let xhrSeq = 78L
    let xhrAborted = 79L
    let webSocketRegistry = 80L
    let webSocketNextId = 81L
    let webSocketId = 82L
    let webSocketListeners = 83L
    let classConstructor = 84L
    let classPrototype = 85L
    let animationTimelineAnimations = 86L
    let animationTargetAnimations = 87L
    let animationFinishToken = 89L
    let shadowRoot = 90L
    let shadowHost = 91L
    let shadowMode = 92L
    let animationFinishedPromise = 93L
    let animationFinishedResolve = 94L
    let requestUrl = 95L
    let requestMethod = 96L
    let requestHeaders = 97L
    let requestBody = 98L
    let requestCredentials = 99L
    let animationCurrentTime = 100L
    let domNodeType = 101L
    let mediaSourceId = 102L
    let sourceBufferAppendVideo = 103L
    let domDocumentElement = 102L
    let domHead = 103L
    let domBody = 104L
    let webRtcNextId = 106L
    let webRtcPcId = 107L
    let webRtcListeners = 108L
    let webRtcDataChannels = 109L
    let webRtcDcOwner = 110L
    let webRtcDcId = 111L
    let webRtcDcLabel = 112L
    let rangeStartContainer = 120L
    let rangeStartOffset = 121L
    let rangeEndContainer = 122L
    let rangeEndOffset = 123L
    let selectionRanges = 124L
    let mediaPendingPlay = 113L
    let mediaSourceDetached = 114L
    let responseBodyChain = 115L
    let arrayBufferHostChain = 116L
    let arrayBufferHostOffset = 117L
    let arrayBufferHostLength = 118L
    let arrayBufferData = 126L
    let domTagName = 128L
    let domLocalName = 129L
    let typedArrayBytesPerElement = 130L
    let typedArrayCtorName = 131L
    let typedArrayToStringTag = 132L
    // Thin-DOM wrapper node id (registry id minted JS- or managed-side; see
    // docs/DOM-BATCHED-BOUNDARY-DESIGN.md). Distinct from hostHandle (=2L,
    // the legacy QuoteLang-DOM handle) so the two surfaces can coexist.
    let domNodeId = 133L
    // Thin-DOM parent-resolver function, stored on the document object so the
    // event dispatch path can walk thin ancestors (QuoteLang JsHeap.get cannot
    // invoke accessors, so the getter property is unusable from quotations).
    let domThinParentFn = 134L
    // Thin-DOM id -> HandleTable-handle resolver fn (call1-able from any
    // quotation context; managed primitives can't lower from inlined helpers).
    let domThinIdToHandleFn = 135L
    let fetchCompletionId = 119L
    let fetchCompletionStatus = 120L
    let fetchCompletionBodyChain = 121L
    let fetchCompletionPayloadText = 122L
    let promiseDeferredReactionQueue = 123L
    let promiseReactionDrain = 124L
    // 136: generator activation, see CoroutineLayout.hiddenActivation.
    // 137..139: iterator record, see CoroutineLayout.hiddenIter*.

let hiddenGet (_obj: Value) (_slotId: int64) : Value = failwith "QuoteLang marker"
let hiddenSet (_obj: Value) (_slotId: int64) (_value: Value) : Value = failwith "QuoteLang marker"
let internalGet (_obj: Value) (_name: Name) : Value = failwith "QuoteLang marker"
let internalSet (_obj: Value) (_name: Name) (_value: Value) : Value = failwith "QuoteLang marker"
let internalGetByValue (_obj: Value) (_key: Value) : Value = failwith "QuoteLang marker"
let internalSetByValue (_obj: Value) (_key: Value) (_value: Value) : Value = failwith "QuoteLang marker"
let defineOwnData (_obj: Value) (_name: Name) (_value: Value) : Value = failwith "QuoteLang marker"
let defineOwnDataByValue (_obj: Value) (_key: Value) (_value: Value) : Value = failwith "QuoteLang marker"
let deleteOwn (_obj: Value) (_name: Name) : Value = failwith "QuoteLang marker"
/// [[DefineOwnProperty]] with a descriptor object: the entry `Object.defineProperty`
/// uses, reached by address. Returns the object.
let defineProperty (_obj: Value) (_key: Value) (_descriptor: Value) : Value = failwith "QuoteLang marker"
let setAccessorSetter (_obj: Value) (_key: Value) (_setter: Value) : Value = failwith "QuoteLang marker"
let setOwnPropertyFlagsByValue (_obj: Value) (_key: Value) (_flags: int64) : Value = failwith "QuoteLang marker"
let setGlobal (_name: Name) (_value: Value) : Value = failwith "QuoteLang marker"

let newArray (_length: int64) : Value = failwith "QuoteLang marker"
let arrayPush (_array: Value) (_value: Value) : Value = failwith "QuoteLang marker"
let arrayLength (_array: Value) : int64 = failwith "QuoteLang marker"
let arrayGet (_array: Value) (_index: int64) : Value = failwith "QuoteLang marker"
let arrayGetIndex (_array: Value) (_index: int64) : Value = failwith "QuoteLang marker"
let arrayHasIndex (_array: Value) (_index: int64) : bool = failwith "QuoteLang marker"
let arraySetHole (_array: Value) (_index: int64) : Value = failwith "QuoteLang marker"
let arraySet (_array: Value) (_index: int64) (_value: Value) : Value = failwith "QuoteLang marker"
let ownEnumerableStringKeys (_obj: Value) : Value = failwith "QuoteLang marker"
let ownStringKeys (_obj: Value) : Value = failwith "QuoteLang marker"
let getOwnValueByKey (_obj: Value) (_key: Value) : Value = failwith "QuoteLang marker"
