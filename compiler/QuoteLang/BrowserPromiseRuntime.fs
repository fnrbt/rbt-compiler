/// GC-mode QuoteLang Promise surface.
///
/// This provides the browser runtime with promise scheduling without managed
/// code reading or writing JS heap values. Managed code only provides the
/// primitive microtask enqueue/checkpoint edge through HostTimer.
module Js.QuoteLang.BrowserPromiseRuntime

open Microsoft.FSharp.Quotations
module HostTimer = Js.QuoteLang.HostTimer
module JsClass = Js.QuoteLang.JsClass
module JsHeap = Js.QuoteLang.JsHeap
module JsObjectDef = Js.QuoteLang.JsObjectDef

type PromiseBrand = PromiseBrand
type PromiseReactionBrand = PromiseReactionBrand
type PromiseCapabilityBrand = PromiseCapabilityBrand
type PromiseSettledResultBrand = PromiseSettledResultBrand
type PromiseRejectionEventBrand = PromiseRejectionEventBrand

let promiseGlobalsQuotation : Expr<JsHeap.Value> =
    <@
        let rec isUndefinedOrNull (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_

        and usable (value: JsHeap.Value) =
            not (isUndefinedOrNull value)

        and isFunction (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.function_

        and intProp (obj: JsHeap.Value) (name: JsHeap.Name) =
            let value = JsHeap.get obj name
            if JsHeap.kind value = JsHeap.ValueKind.number then JsHeap.intValue value else 0L

        and setIntProp (obj: JsHeap.Value) (name: JsHeap.Name) (value: int64) =
            JsHeap.set obj name (JsHeap.int value) |> ignore
            value

        and ensureGlobalAliases () =
            let globalObj = JsHeap.globalThis()
            JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "window") globalObj |> ignore
            JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "self") globalObj |> ignore
            JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "globalThis") globalObj |> ignore
            globalObj

        and publish (name: JsHeap.Name) (value: JsHeap.Value) =
            let globalObj = ensureGlobalAliases()
            JsHeap.setGlobal name value |> ignore
            JsHeap.defineOwnData globalObj name value |> ignore
            value

        and reactionQueue () =
            let existing = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.promiseReactionQueue
            if usable existing then
                existing
            else
                let queue = JsHeap.newArray 0L
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.promiseReactionQueue queue |> ignore
                queue

        and isEngineContinuationReaction (reaction: JsHeap.Value) =
            JsHeap.kind (JsHeap.get reaction (JsHeap.nameLiteral "child")) = JsHeap.ValueKind.undefined

        and unhandledQueue () =
            let existing = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.promiseUnhandledQueue
            if usable existing then
                existing
            else
                let queue = JsHeap.newArray 0L
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.promiseUnhandledQueue queue |> ignore
                queue

        and stateOf (promise: JsHeap.Value) =
            let state = JsHeap.hiddenGet promise JsHeap.HiddenSlot.promiseState
            if JsHeap.kind state = JsHeap.ValueKind.number then JsHeap.intValue state else -1L

        and valueOf (promise: JsHeap.Value) =
            JsHeap.hiddenGet promise JsHeap.HiddenSlot.promiseValue

        and handlersOf (promise: JsHeap.Value) =
            let handlers = JsHeap.hiddenGet promise JsHeap.HiddenSlot.promiseHandlers
            if usable handlers then handlers else JsHeap.newArray 0L

        and isPromise (value: JsHeap.Value) =
            let state = stateOf value
            state = 0L || state = 1L || state = 2L

        and promisePrototypeValue () =
            let ctor = JsHeap.get (ensureGlobalAliases()) (JsHeap.nameLiteral "Promise")
            let prototype = JsHeap.get ctor (JsHeap.nameLiteral "prototype")
            if usable prototype then prototype else JsHeap.null_()

        and initPromise (target: JsHeap.Value) (state: int64) (value: JsHeap.Value) =
            JsHeap.hiddenSet target JsHeap.HiddenSlot.promiseState (JsHeap.int state) |> ignore
            JsHeap.hiddenSet target JsHeap.HiddenSlot.promiseValue value |> ignore
            JsHeap.hiddenSet target JsHeap.HiddenSlot.promiseHandlers (JsHeap.newArray 0L) |> ignore
            JsHeap.hiddenSet target JsHeap.HiddenSlot.promiseHandled (JsHeap.bool false) |> ignore
            target

        and makePromise (state: int64) (value: JsHeap.Value) =
            initPromise (JsHeap.newObjectWithPrototype (promisePrototypeValue())) state value

        and markPromiseHandled (promise: JsHeap.Value) =
            if isPromise promise then
                JsHeap.hiddenSet promise JsHeap.HiddenSlot.promiseHandled (JsHeap.bool true) |> ignore
            JsHeap.undefined()

        and promiseHandled (promise: JsHeap.Value) =
            JsHeap.hiddenGet promise JsHeap.HiddenSlot.promiseHandled = JsHeap.bool true

        and bumpDebugCounterKey (key: JsHeap.Name) =
            let globalObj = ensureGlobalAliases()
            let current = JsHeap.get globalObj key
            let value = if JsHeap.kind current = JsHeap.ValueKind.number then JsHeap.intValue current else 0L
            JsHeap.set globalObj key (JsHeap.int (value + 1L)) |> ignore
            JsHeap.undefined()

        and setDebugCounterKey (key: JsHeap.Name) (value: int64) =
            JsHeap.set (ensureGlobalAliases()) key (JsHeap.int value) |> ignore
            JsHeap.undefined()

        and maxDebugCounterKey (key: JsHeap.Name) (value: int64) =
            let globalObj = ensureGlobalAliases()
            let currentValue = JsHeap.get globalObj key
            let current = if JsHeap.kind currentValue = JsHeap.ValueKind.number then JsHeap.intValue currentValue else 0L
            if value > current then
                JsHeap.set globalObj key (JsHeap.int value) |> ignore
            JsHeap.undefined()

        and isDebugNumber (value: JsHeap.Value) (expected: int64) =
            JsHeap.kind value = JsHeap.ValueKind.number && JsHeap.intValue value = expected

        and unhandledEventPreventDefault (thisArg: JsHeap.Value) =
            JsHeap.set thisArg (JsHeap.nameLiteral "defaultPrevented") (JsHeap.bool true) |> ignore
            JsHeap.undefined()

        and makeUnhandledRejectionEvent (reason: JsHeap.Value) =
            let eventObj =
                JsObjectDef.defineDefault<PromiseRejectionEventBrand> [
                    JsObjectDef.data (JsHeap.nameLiteral "type") (JsHeap.stringLiteral "unhandledrejection")
                    JsObjectDef.data (JsHeap.nameLiteral "reason") reason
                    JsObjectDef.data (JsHeap.nameLiteral "bubbles") (JsHeap.bool false)
                    JsObjectDef.data (JsHeap.nameLiteral "cancelable") (JsHeap.bool true)
                    JsObjectDef.data (JsHeap.nameLiteral "defaultPrevented") (JsHeap.bool false)
                    JsObjectDef.data (JsHeap.nameLiteral "preventDefault") (JsHeap.functionValue unhandledEventPreventDefault (JsHeap.nameLiteral "PromiseRejectionEvent.preventDefault"))
                ]
                |> JsObjectDef.value
            eventObj

        and dispatchUnhandledRejection (promise: JsHeap.Value) =
            if stateOf promise = 2L && not (promiseHandled promise) then
                let globalObj = ensureGlobalAliases()
                let dispatch = JsHeap.get globalObj (JsHeap.nameLiteral "dispatchEvent")
                if JsHeap.kind dispatch = JsHeap.ValueKind.function_ then
                    JsHeap.call1Protected dispatch globalObj (makeUnhandledRejectionEvent (valueOf promise)) |> ignore
                    if JsHeap.hasException() then
                        JsHeap.takeException() |> ignore
            JsHeap.undefined()

        and drainUnhandledRejections (_thisArg: JsHeap.Value) =
            let queue = unhandledQueue()
            let len = JsHeap.arrayLength queue
            JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.promiseUnhandledQueue (JsHeap.newArray 0L) |> ignore
            let mutable i = 0L
            while i < len do
                dispatchUnhandledRejection (JsHeap.arrayGetIndex queue i) |> ignore
                i <- i + 1L
            JsHeap.undefined()

        and scheduleUnhandledRejection (promise: JsHeap.Value) =
            JsHeap.arrayPush (unhandledQueue()) promise |> ignore
            HostTimer.enqueueMicrotask
                (JsHeap.functionValue
                    drainUnhandledRejections
                    (JsHeap.nameLiteral "Promise.drainUnhandledRejections"))
            |> ignore
            JsHeap.undefined()

        and reactionDrainCallback () =
            let existing = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.promiseReactionDrain
            if usable existing then
                existing
            else
                let callback = JsHeap.functionValue drainPromiseReactions (JsHeap.nameLiteral "Promise.drainReactions")
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.promiseReactionDrain callback |> ignore
                callback

        and scheduleReactionDrain () =
            HostTimer.enqueueMicrotask (reactionDrainCallback()) |> ignore
            JsHeap.undefined()

        and queueReaction (reaction: JsHeap.Value) (state: int64) (value: JsHeap.Value) =
            let isOsrReaction = isEngineContinuationReaction reaction
            if isOsrReaction then
                bumpDebugCounterKey (JsHeap.nameLiteral "__promiseDebugQueueOsr") |> ignore
                setDebugCounterKey (JsHeap.nameLiteral "__promiseDebugQueueOsrState") state |> ignore
            if state = 2L then
                bumpDebugCounterKey (JsHeap.nameLiteral "__promiseDebugQueuedRejected") |> ignore
                if isOsrReaction then
                    bumpDebugCounterKey (JsHeap.nameLiteral "__promiseDebugQueuedRejectedOsr") |> ignore
            if state = 1L && isDebugNumber value 9L then
                bumpDebugCounterKey (JsHeap.nameLiteral "__promiseDebugQueuedResolved9") |> ignore
            JsHeap.set reaction (JsHeap.nameLiteral "state") (JsHeap.int state) |> ignore
            JsHeap.set reaction (JsHeap.nameLiteral "value") value |> ignore
            let queued = reactionQueue()
            JsHeap.arrayPush queued reaction |> ignore
            setDebugCounterKey (JsHeap.nameLiteral "__promiseDebugReactionQueueLenAfterPush") (JsHeap.arrayLength queued) |> ignore
            scheduleReactionDrain() |> ignore
            JsHeap.undefined()

        and runReaction (reaction: JsHeap.Value) =
            let stateValue = JsHeap.get reaction (JsHeap.nameLiteral "state")
            let state = if JsHeap.kind stateValue = JsHeap.ValueKind.number then JsHeap.intValue stateValue else 0L
            let value = JsHeap.get reaction (JsHeap.nameLiteral "value")
            let child = JsHeap.get reaction (JsHeap.nameLiteral "child")
            if state = 1L && isDebugNumber value 9L then
                bumpDebugCounterKey (JsHeap.nameLiteral "__promiseDebugRunResolved9") |> ignore
            let handler =
                if state = 1L then
                    JsHeap.get reaction (JsHeap.nameLiteral "onFulfilled")
                else
                    JsHeap.get reaction (JsHeap.nameLiteral "onRejected")
            let isOsrReaction = isEngineContinuationReaction reaction
            if isOsrReaction then
                bumpDebugCounterKey (JsHeap.nameLiteral "__promiseDebugRunOsr") |> ignore
                setDebugCounterKey (JsHeap.nameLiteral "__promiseDebugRunOsrState") state |> ignore
            if isFunction handler then
                if isOsrReaction then
                    let awaited = JsHeap.get reaction (JsHeap.nameLiteral "__awaitedPromise")
                    let debugResumeValue = if isPromise awaited then valueOf awaited else value
                    if state = 2L then
                        bumpDebugCounterKey (JsHeap.nameLiteral "__promiseDebugRunRejectedOsr") |> ignore
                        if isPromise awaited then
                            setDebugCounterKey (JsHeap.nameLiteral "__promiseDebugRejectedOsrAwaitedState") (stateOf awaited) |> ignore
                            let awaitedValue = valueOf awaited
                            if JsHeap.kind awaitedValue = JsHeap.ValueKind.number then
                                setDebugCounterKey (JsHeap.nameLiteral "__promiseDebugRejectedOsrAwaitedValue") (JsHeap.intValue awaitedValue) |> ignore
                    // Engine await-OSR continuations are installed as reactions
                    // with no child promise. The promise reaction itself is
                    // already the microtask job; pass the settled outcome so
                    // the resume closure does not have to rediscover it by
                    // polling a captured promise.
                    let resumeState =
                        if state = 1L then 0L
                        elif state = 2L then 2L
                        else 1L
                    setDebugCounterKey (JsHeap.nameLiteral "__promiseDebugOsrCallState") resumeState |> ignore
                    if JsHeap.kind debugResumeValue = JsHeap.ValueKind.number then
                        setDebugCounterKey (JsHeap.nameLiteral "__promiseDebugOsrCallValue") (JsHeap.intValue debugResumeValue) |> ignore
                    let resumeStateForCall =
                        if state = 1L then 0L
                        elif state = 2L then 2L
                        else 1L
                    let resumeValueForCall = if isPromise awaited then valueOf awaited else value
                    let resumed = JsHeap.call2 handler (JsHeap.undefined()) (JsHeap.int resumeStateForCall) resumeValueForCall
                    if state = 2L then
                        if isPromise resumed then
                            let resumedState = stateOf resumed
                            setDebugCounterKey (JsHeap.nameLiteral "__promiseDebugRejectedOsrReturnState") resumedState |> ignore
                            let resumedValue = valueOf resumed
                            if JsHeap.kind resumedValue = JsHeap.ValueKind.number then
                                setDebugCounterKey (JsHeap.nameLiteral "__promiseDebugRejectedOsrReturnValue") (JsHeap.intValue resumedValue) |> ignore
                        else
                            setDebugCounterKey (JsHeap.nameLiteral "__promiseDebugRejectedOsrReturnState") (0L - 1L) |> ignore
                    if JsHeap.hasException() then
                        bumpDebugCounterKey (JsHeap.nameLiteral "__promiseDebugOsrException") |> ignore
                        if state = 2L then
                            bumpDebugCounterKey (JsHeap.nameLiteral "__promiseDebugRejectedOsrException") |> ignore
                        JsHeap.takeException() |> ignore
                else
                    let mapped = JsHeap.call1Protected handler (JsHeap.undefined()) value
                    if JsHeap.hasException() then
                        rejectPromise child (JsHeap.takeException()) |> ignore
                    else
                        resolvePromise child mapped |> ignore
            else
                if isOsrReaction then
                    bumpDebugCounterKey (JsHeap.nameLiteral "__promiseDebugRunOsrNonFunction") |> ignore
                else
                    settlePromise child state value |> ignore
            JsHeap.undefined()

        and requeueReactionTailBeforePending (globalObj: JsHeap.Value) (queue: JsHeap.Value) (start: int64) (len: int64) =
            if start < len then
                let pending = reactionQueue()
                let pendingLen = JsHeap.arrayLength pending
                let merged = JsHeap.newArray 0L
                let mutable j = start
                while j < len do
                    JsHeap.arrayPush merged (JsHeap.arrayGetIndex queue j) |> ignore
                    j <- j + 1L
                let mutable k = 0L
                while k < pendingLen do
                    JsHeap.arrayPush merged (JsHeap.arrayGetIndex pending k) |> ignore
                    k <- k + 1L
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.promiseReactionQueue merged |> ignore
                bumpDebugCounterKey (JsHeap.nameLiteral "__promiseDebugDrainOsrRequeueTail") |> ignore
                setDebugCounterKey (JsHeap.nameLiteral "__promiseDebugDrainOsrRequeueTailLen") (len - start) |> ignore
                scheduleReactionDrain() |> ignore
            JsHeap.undefined()

        and drainPromiseReactions (_thisArg: JsHeap.Value) =
            let globalObj = ensureGlobalAliases()
            bumpDebugCounterKey (JsHeap.nameLiteral "__promiseDebugDrainReactions") |> ignore
            if JsHeap.kind (JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.promiseReactionQueue) <> JsHeap.ValueKind.undefined then
                let queue = reactionQueue()
                let len = JsHeap.arrayLength queue
                setDebugCounterKey (JsHeap.nameLiteral "__promiseDebugDrainReactionsLastLen") len |> ignore
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.promiseReactionQueue (JsHeap.newArray 0L) |> ignore
                let mutable i = 0L
                while i < len do
                    let reaction = JsHeap.arrayGetIndex queue i
                    if isEngineContinuationReaction reaction then
                        requeueReactionTailBeforePending globalObj queue (i + 1L) len |> ignore
                        runReaction reaction |> ignore
                        i <- len
                    else
                        runReaction reaction |> ignore
                        i <- i + 1L
            JsHeap.undefined()

        and drainHandlers (promise: JsHeap.Value) =
            let state = stateOf promise
            let value = valueOf promise
            let handlers = handlersOf promise
            JsHeap.hiddenSet promise JsHeap.HiddenSlot.promiseHandlers (JsHeap.newArray 0L) |> ignore
            let len = JsHeap.arrayLength handlers
            bumpDebugCounterKey (JsHeap.nameLiteral "__promiseDebugDrainHandlers") |> ignore
            setDebugCounterKey (JsHeap.nameLiteral "__promiseDebugDrainHandlersLastLen") len |> ignore
            maxDebugCounterKey (JsHeap.nameLiteral "__promiseDebugDrainHandlersMaxLen") len |> ignore
            let mutable osrLen = 0L
            let mutable countI = 0L
            while countI < len do
                let child = JsHeap.get (JsHeap.arrayGetIndex handlers countI) (JsHeap.nameLiteral "child")
                if JsHeap.kind child = JsHeap.ValueKind.undefined then
                    osrLen <- osrLen + 1L
                countI <- countI + 1L
            setDebugCounterKey (JsHeap.nameLiteral "__promiseDebugDrainHandlersLastOsrLen") osrLen |> ignore
            maxDebugCounterKey (JsHeap.nameLiteral "__promiseDebugDrainHandlersMaxOsrLen") osrLen |> ignore
            if osrLen > 0L then
                bumpDebugCounterKey (JsHeap.nameLiteral "__promiseDebugDrainHandlersOsr") |> ignore
            if state = 2L then
                bumpDebugCounterKey (JsHeap.nameLiteral "__promiseDebugDrainRejected") |> ignore
                setDebugCounterKey (JsHeap.nameLiteral "__promiseDebugDrainRejectedLen") len |> ignore
            let mutable i = 0L
            while i < len do
                queueReaction (JsHeap.arrayGetIndex handlers i) state value |> ignore
                i <- i + 1L
            JsHeap.undefined()

        and settlePromise (promise: JsHeap.Value) (state: int64) (value: JsHeap.Value) =
            if stateOf promise = 0L then
                if state = 2L then
                    bumpDebugCounterKey (JsHeap.nameLiteral "__promiseDebugSettleRejected") |> ignore
                if state = 1L && isDebugNumber value 9L then
                    bumpDebugCounterKey (JsHeap.nameLiteral "__promiseDebugSettleResolved9") |> ignore
                JsHeap.hiddenSet promise JsHeap.HiddenSlot.promiseState (JsHeap.int state) |> ignore
                JsHeap.hiddenSet promise JsHeap.HiddenSlot.promiseValue value |> ignore
                drainHandlers promise |> ignore
                if state = 2L then
                    scheduleUnhandledRejection promise |> ignore
            promise

        and rejectPromise (promise: JsHeap.Value) (reason: JsHeap.Value) =
            settlePromise promise 2L reason

        and adoptPromise (source: JsHeap.Value) (target: JsHeap.Value) =
            let reaction = makeReaction (JsHeap.undefined()) (JsHeap.undefined()) target
            let state = stateOf source
            if state = 0L then
                JsHeap.arrayPush (handlersOf source) reaction |> ignore
                target
            elif state = 1L || state = 2L then
                queueReaction reaction state (valueOf source) |> ignore
                target
            else
                settlePromise target 1L source

        and resolvePromise (promise: JsHeap.Value) (value: JsHeap.Value) =
            if isPromise value then
                let otherState = stateOf value
                if otherState = 0L then
                    adoptPromise value promise
                elif otherState = 1L then
                    settlePromise promise 1L (valueOf value)
                else
                    settlePromise promise 2L (valueOf value)
            else
                settlePromise promise 1L value

        and makeReaction (onFulfilled: JsHeap.Value) (onRejected: JsHeap.Value) (child: JsHeap.Value) =
            JsObjectDef.defineDefault<PromiseReactionBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "onFulfilled") onFulfilled
                JsObjectDef.data (JsHeap.nameLiteral "onRejected") onRejected
                JsObjectDef.data (JsHeap.nameLiteral "child") child
            ]
            |> JsObjectDef.value

        and makeController (result: JsHeap.Value) (values: JsHeap.Value) (remaining: int64) =
            let controller = JsHeap.newObject()
            JsHeap.set controller (JsHeap.nameLiteral "result") result |> ignore
            JsHeap.set controller (JsHeap.nameLiteral "values") values |> ignore
            JsHeap.set controller (JsHeap.nameLiteral "remaining") (JsHeap.int remaining) |> ignore
            JsHeap.set controller (JsHeap.nameLiteral "done") (JsHeap.int 0L) |> ignore
            controller

        and controllerDone (controller: JsHeap.Value) =
            intProp controller (JsHeap.nameLiteral "done") <> 0L

        and markControllerDone (controller: JsHeap.Value) =
            setIntProp controller (JsHeap.nameLiteral "done") 1L |> ignore

        and controllerResult (controller: JsHeap.Value) =
            JsHeap.get controller (JsHeap.nameLiteral "result")

        and controllerValues (controller: JsHeap.Value) =
            JsHeap.get controller (JsHeap.nameLiteral "values")

        and decrementRemaining (controller: JsHeap.Value) =
            let next = intProp controller (JsHeap.nameLiteral "remaining") - 1L
            setIntProp controller (JsHeap.nameLiteral "remaining") next |> ignore
            next

        and resolveControllerIfDone (controller: JsHeap.Value) =
            if not (controllerDone controller) && intProp controller (JsHeap.nameLiteral "remaining") <= 0L then
                markControllerDone controller
                resolvePromise (controllerResult controller) (controllerValues controller) |> ignore
            JsHeap.undefined()

        and rejectController (controller: JsHeap.Value) (reason: JsHeap.Value) =
            if not (controllerDone controller) then
                markControllerDone controller
                rejectPromise (controllerResult controller) reason |> ignore
            JsHeap.undefined()

        and makeSettledResult (status: JsHeap.Value) (valueName: JsHeap.Name) (value: JsHeap.Value) =
            JsObjectDef.defineDefault<PromiseSettledResultBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "status") status
                JsObjectDef.data valueName value
            ]
            |> JsObjectDef.value

        and makeAnyError () =
            JsObjectDef.defineDefault<PromiseSettledResultBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "name") (JsHeap.stringLiteral "AggregateError")
                JsObjectDef.data (JsHeap.nameLiteral "message") (JsHeap.stringLiteral "All promises were rejected")
            ]
            |> JsObjectDef.value

        and promiseThen (thisArg: JsHeap.Value) (onFulfilled: JsHeap.Value) (onRejected: JsHeap.Value) =
            let child = makePromise 0L (JsHeap.undefined())
            let reaction = makeReaction onFulfilled onRejected child
            let state = stateOf thisArg
            if state = 0L || state = 1L || state = 2L then
                markPromiseHandled thisArg |> ignore
            if state = 0L then
                JsHeap.arrayPush (handlersOf thisArg) reaction |> ignore
            elif state = 1L || state = 2L then
                queueReaction reaction state (valueOf thisArg) |> ignore
            child

        and promiseCatch (thisArg: JsHeap.Value) (onRejected: JsHeap.Value) =
            promiseThen thisArg (JsHeap.undefined()) onRejected

        and promiseFinally (thisArg: JsHeap.Value) (onFinally: JsHeap.Value) =
            promiseThen thisArg onFinally onFinally

        and promiseCtor (thisArg: JsHeap.Value) (executor: JsHeap.Value) =
            let promise = thisArg
            initPromise promise 0L (JsHeap.undefined()) |> ignore
            if isFunction executor then
                let resolveCallback (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
                    resolvePromise promise value |> ignore
                    JsHeap.undefined()
                let rejectCallback (_thisArg: JsHeap.Value) (reason: JsHeap.Value) =
                    rejectPromise promise reason |> ignore
                    JsHeap.undefined()
                JsHeap.call2Protected
                    executor
                    (JsHeap.undefined())
                    (JsHeap.functionValue resolveCallback (JsHeap.nameLiteral "Promise.resolveCallback"))
                    (JsHeap.functionValue rejectCallback (JsHeap.nameLiteral "Promise.rejectCallback"))
                |> ignore
                if JsHeap.hasException() then
                    rejectPromise promise (JsHeap.takeException()) |> ignore
            promise

        and promiseWithResolvers (_thisArg: JsHeap.Value) =
            let promise = makePromise 0L (JsHeap.undefined())
            let resolveCallback (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
                resolvePromise promise value |> ignore
                JsHeap.undefined()
            let rejectCallback (_thisArg: JsHeap.Value) (reason: JsHeap.Value) =
                rejectPromise promise reason |> ignore
                JsHeap.undefined()
            JsObjectDef.defineDefault<PromiseCapabilityBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "promise") promise
                JsObjectDef.data
                    (JsHeap.nameLiteral "resolve")
                    (JsHeap.functionValue resolveCallback (JsHeap.nameLiteral "Promise.withResolvers.resolve"))
                JsObjectDef.data
                    (JsHeap.nameLiteral "reject")
                    (JsHeap.functionValue rejectCallback (JsHeap.nameLiteral "Promise.withResolvers.reject"))
            ]
            |> JsObjectDef.value

        and promiseResolve (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            if isPromise value then value else makePromise 1L value

        and promiseSetContinuationAny (_thisArg: JsHeap.Value) (value: JsHeap.Value) (cont: JsHeap.Value) =
            bumpDebugCounterKey (JsHeap.nameLiteral "__promiseDebugSetContinuationAny") |> ignore
            let awaited = promiseResolve (JsHeap.undefined()) value
            let reaction = makeReaction cont cont (JsHeap.undefined())
            JsHeap.set reaction (JsHeap.nameLiteral "__awaitedPromise") awaited |> ignore
            markPromiseHandled awaited |> ignore
            let state = stateOf awaited
            setDebugCounterKey (JsHeap.nameLiteral "__promiseDebugSetContinuationState") state |> ignore
            if state = 0L then
                bumpDebugCounterKey (JsHeap.nameLiteral "__promiseDebugSetContinuationPending") |> ignore
                JsHeap.arrayPush (handlersOf awaited) reaction |> ignore
            elif state = 1L || state = 2L then
                bumpDebugCounterKey (JsHeap.nameLiteral "__promiseDebugSetContinuationSettled") |> ignore
                queueReaction reaction state (valueOf awaited) |> ignore
            JsHeap.undefined()

        and promiseReject (_thisArg: JsHeap.Value) (reason: JsHeap.Value) =
            let promise = makePromise 0L (JsHeap.undefined())
            rejectPromise promise reason |> ignore
            promise

        and dynamicImportImpl (_thisArg: JsHeap.Value) (_specifier: JsHeap.Value) =
            promiseResolve (JsHeap.undefined()) (JsHeap.undefined())

        and subscribeMemberThen (target: JsHeap.Value) (onFulfilled: JsHeap.Value) (onRejected: JsHeap.Value) =
            // Subscribe a static combinator (all/race/allSettled/any) to one of its
            // member promises. This routes through the member's own `then` method via
            // the generic JS call path (fn_apply), which binds the receiver correctly.
            //
            // A direct QuoteLang call `promiseThen target onFulfilled onRejected` cannot
            // be used here: `promiseThen` is registered as the `Promise.prototype.then`
            // method, and a direct call to a method-registered helper whose argument is a
            // locally-defined capturing closure mis-binds — the receiver is dropped and
            // the arguments shift left by one, so the member subscription never fires and
            // the combinator never settles. Going through `then` (the same path user
            // `p.then(f)` uses) avoids that and is what the spec prescribes for thenables.
            let thenFn = JsHeap.get target (JsHeap.nameLiteral "then")
            JsHeap.call2 thenFn target onFulfilled onRejected

        and promiseAll (_thisArg: JsHeap.Value) (values: JsHeap.Value) =
            let len = JsHeap.arrayLength values
            let result = makePromise 0L (JsHeap.undefined())
            let out = JsHeap.newArray len
            let controller = makeController result out len
            if len <= 0L then
                resolveControllerIfDone controller |> ignore
            else
                let mutable i = 0L
                while i < len do
                    let index = i
                    let item = JsHeap.arrayGetIndex values index
                    if isPromise item then
                        let onFulfilled (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
                            if not (controllerDone controller) then
                                JsHeap.arraySet (controllerValues controller) index value |> ignore
                                decrementRemaining controller |> ignore
                                resolveControllerIfDone controller |> ignore
                            JsHeap.undefined()
                        let onRejected (_thisArg: JsHeap.Value) (reason: JsHeap.Value) =
                            rejectController controller reason
                        subscribeMemberThen
                            item
                            (JsHeap.functionValue onFulfilled (JsHeap.nameLiteral "Promise.all.fulfill"))
                            (JsHeap.functionValue onRejected (JsHeap.nameLiteral "Promise.all.reject"))
                        |> ignore
                    else
                        JsHeap.arraySet out index item |> ignore
                        decrementRemaining controller |> ignore
                    i <- i + 1L
                resolveControllerIfDone controller |> ignore
            result

        and promiseRace (_thisArg: JsHeap.Value) (values: JsHeap.Value) =
            let len = JsHeap.arrayLength values
            let result = makePromise 0L (JsHeap.undefined())
            let controller = makeController result (JsHeap.undefined()) 1L
            let mutable i = 0L
            while i < len do
                let item = JsHeap.arrayGetIndex values i
                if isPromise item then
                    let onFulfilled (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
                        if not (controllerDone controller) then
                            markControllerDone controller
                            resolvePromise (controllerResult controller) value |> ignore
                        JsHeap.undefined()
                    let onRejected (_thisArg: JsHeap.Value) (reason: JsHeap.Value) =
                        rejectController controller reason
                    subscribeMemberThen
                        item
                        (JsHeap.functionValue onFulfilled (JsHeap.nameLiteral "Promise.race.fulfill"))
                        (JsHeap.functionValue onRejected (JsHeap.nameLiteral "Promise.race.reject"))
                    |> ignore
                else
                    if not (controllerDone controller) then
                        markControllerDone controller
                        resolvePromise result item |> ignore
                i <- i + 1L
            result

        and promiseAllSettled (_thisArg: JsHeap.Value) (values: JsHeap.Value) =
            let len = JsHeap.arrayLength values
            let result = makePromise 0L (JsHeap.undefined())
            let out = JsHeap.newArray len
            let controller = makeController result out len
            if len <= 0L then
                resolveControllerIfDone controller |> ignore
            else
                let mutable i = 0L
                while i < len do
                    let index = i
                    let item = JsHeap.arrayGetIndex values index
                    if isPromise item then
                        let onFulfilled (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
                            if not (controllerDone controller) then
                                let settled =
                                    makeSettledResult (JsHeap.stringLiteral "fulfilled") (JsHeap.nameLiteral "value") value
                                JsHeap.arraySet (controllerValues controller) index settled |> ignore
                                decrementRemaining controller |> ignore
                                resolveControllerIfDone controller |> ignore
                            JsHeap.undefined()
                        let onRejected (_thisArg: JsHeap.Value) (reason: JsHeap.Value) =
                            if not (controllerDone controller) then
                                let settled =
                                    makeSettledResult (JsHeap.stringLiteral "rejected") (JsHeap.nameLiteral "reason") reason
                                JsHeap.arraySet (controllerValues controller) index settled |> ignore
                                decrementRemaining controller |> ignore
                                resolveControllerIfDone controller |> ignore
                            JsHeap.undefined()
                        subscribeMemberThen
                            item
                            (JsHeap.functionValue onFulfilled (JsHeap.nameLiteral "Promise.allSettled.fulfill"))
                            (JsHeap.functionValue onRejected (JsHeap.nameLiteral "Promise.allSettled.reject"))
                        |> ignore
                    else
                        if not (controllerDone controller) then
                            let settled =
                                makeSettledResult (JsHeap.stringLiteral "fulfilled") (JsHeap.nameLiteral "value") item
                            JsHeap.arraySet (controllerValues controller) index settled |> ignore
                            decrementRemaining controller |> ignore
                            resolveControllerIfDone controller |> ignore
                    i <- i + 1L
            result

        and promiseAny (_thisArg: JsHeap.Value) (values: JsHeap.Value) =
            let len = JsHeap.arrayLength values
            let result = makePromise 0L (JsHeap.undefined())
            let controller = makeController result (JsHeap.undefined()) len
            if len <= 0L then
                rejectController controller (makeAnyError()) |> ignore
            else
                let mutable i = 0L
                while i < len do
                    let item = JsHeap.arrayGetIndex values i
                    if isPromise item then
                        let onFulfilled (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
                            if not (controllerDone controller) then
                                markControllerDone controller
                                resolvePromise (controllerResult controller) value |> ignore
                            JsHeap.undefined()
                        let onRejected (_thisArg: JsHeap.Value) (_reason: JsHeap.Value) =
                            if not (controllerDone controller) then
                                decrementRemaining controller |> ignore
                                if intProp controller (JsHeap.nameLiteral "remaining") <= 0L then
                                    rejectController controller (makeAnyError()) |> ignore
                            JsHeap.undefined()
                        subscribeMemberThen
                            item
                            (JsHeap.functionValue onFulfilled (JsHeap.nameLiteral "Promise.any.fulfill"))
                            (JsHeap.functionValue onRejected (JsHeap.nameLiteral "Promise.any.reject"))
                        |> ignore
                    else
                        if not (controllerDone controller) then
                            markControllerDone controller
                            resolvePromise result item |> ignore
                    i <- i + 1L
            result

        let globalObj = ensureGlobalAliases()
        let objectCtor = JsHeap.get globalObj (JsHeap.nameLiteral "Object")
        let objectProtoCandidate = JsHeap.get objectCtor (JsHeap.nameLiteral "prototype")
        let objectPrototype = if usable objectProtoCandidate then objectProtoCandidate else JsHeap.null_()

        let promiseClass =
            JsClass.defineClass<PromiseBrand, _> (JsHeap.nameLiteral "Promise") promiseCtor objectPrototype
            |> JsClass.defineNamedStaticMethod
                (JsHeap.nameLiteral "resolve")
                (JsHeap.nameLiteral "Promise.resolve")
                promiseResolve
            |> JsClass.defineNamedStaticMethod
                (JsHeap.nameLiteral "reject")
                (JsHeap.nameLiteral "Promise.reject")
                promiseReject
            |> JsClass.defineNamedStaticMethod
                (JsHeap.nameLiteral "all")
                (JsHeap.nameLiteral "Promise.all")
                promiseAll
            |> JsClass.defineNamedStaticMethod
                (JsHeap.nameLiteral "race")
                (JsHeap.nameLiteral "Promise.race")
                promiseRace
            |> JsClass.defineNamedStaticMethod
                (JsHeap.nameLiteral "allSettled")
                (JsHeap.nameLiteral "Promise.allSettled")
                promiseAllSettled
            |> JsClass.defineNamedStaticMethod
                (JsHeap.nameLiteral "any")
                (JsHeap.nameLiteral "Promise.any")
                promiseAny
            |> JsClass.defineNamedStaticMethod
                (JsHeap.nameLiteral "withResolvers")
                (JsHeap.nameLiteral "Promise.withResolvers")
                promiseWithResolvers
            |> JsClass.defineNamedStaticMethod
                (JsHeap.nameLiteral "__setContinuationAny")
                (JsHeap.nameLiteral "Promise.__setContinuationAny")
                promiseSetContinuationAny

        let promisePrototype =
            promiseClass
            |> JsClass.classPrototype
            |> JsClass.defineNamedMethod
                (JsHeap.nameLiteral "then")
                (JsHeap.nameLiteral "Promise.then")
                promiseThen
            |> JsClass.defineNamedMethod
                (JsHeap.nameLiteral "catch")
                (JsHeap.nameLiteral "Promise.catch")
                promiseCatch
            |> JsClass.defineNamedMethod
                (JsHeap.nameLiteral "finally")
                (JsHeap.nameLiteral "Promise.finally")
                promiseFinally
            |> JsClass.prototypeValue

        promisePrototype |> ignore
        JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.promiseReactionDrain (reactionDrainCallback()) |> ignore
        publish (JsHeap.nameLiteral "Promise") (JsClass.classConstructor promiseClass) |> ignore
        publish
            (JsHeap.nameLiteral "dynamicImportImpl")
            (JsHeap.functionValue dynamicImportImpl (JsHeap.nameLiteral "dynamicImportImpl"))
    @>

let promiseDeferTimerReactionsQuotation : Expr<JsHeap.Value> =
    <@
        let rec isUndefinedOrNull (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_

        and usable (value: JsHeap.Value) =
            not (isUndefinedOrNull value)

        and ensureGlobalAliases () =
            let globalObj = JsHeap.globalThis()
            JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "window") globalObj |> ignore
            JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "self") globalObj |> ignore
            JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "globalThis") globalObj |> ignore
            globalObj

        and deferredReactionQueue () =
            let existing = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.promiseDeferredReactionQueue
            if usable existing then
                existing
            else
                let queue = JsHeap.newArray 0L
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.promiseDeferredReactionQueue queue |> ignore
                queue

        let globalObj = ensureGlobalAliases()
        let queue = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.promiseReactionQueue
        if usable queue then
            let len = JsHeap.arrayLength queue
            if len > 0L then
                let deferred = deferredReactionQueue()
                let mutable i = 0L
                while i < len do
                    JsHeap.arrayPush deferred (JsHeap.arrayGetIndex queue i) |> ignore
                    i <- i + 1L
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.promiseReactionQueue (JsHeap.newArray 0L) |> ignore
        JsHeap.undefined()
    @>

let promiseRestoreTimerReactionsQuotation : Expr<JsHeap.Value> =
    <@
        let rec isUndefinedOrNull (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_

        and usable (value: JsHeap.Value) =
            not (isUndefinedOrNull value)

        and ensureGlobalAliases () =
            let globalObj = JsHeap.globalThis()
            JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "window") globalObj |> ignore
            JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "self") globalObj |> ignore
            JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "globalThis") globalObj |> ignore
            globalObj

        and reactionQueue () =
            let existing = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.promiseReactionQueue
            if usable existing then
                existing
            else
                let queue = JsHeap.newArray 0L
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.promiseReactionQueue queue |> ignore
                queue

        let globalObj = ensureGlobalAliases()
        let deferred = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.promiseDeferredReactionQueue
        if usable deferred then
            let len = JsHeap.arrayLength deferred
            if len > 0L then
                let queue = reactionQueue()
                let mutable i = 0L
                while i < len do
                    JsHeap.arrayPush queue (JsHeap.arrayGetIndex deferred i) |> ignore
                    i <- i + 1L
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.promiseDeferredReactionQueue (JsHeap.newArray 0L) |> ignore
        JsHeap.undefined()
    @>
