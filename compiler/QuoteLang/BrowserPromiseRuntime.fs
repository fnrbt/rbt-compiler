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
module Layout = Js.QuoteLang.CoroutineLayout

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

        /// %PromisePrototype%: the intrinsic kept in a runtime-context slot by the
        /// installer below. The page-visible `Promise` binding is not consulted, so a
        /// page that shadows or replaces `Promise` still gets real promises from
        /// async functions and from the engine's own promise-returning operations.
        and promisePrototypeValue () =
            let intrinsic = JsHeap.runtimeContextGet Layout.ContextSlot.promisePrototype
            if usable intrinsic then
                intrinsic
            else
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

        /// HostPromiseRejectionTracker "handle": a promise whose unhandledrejection was fired and
        /// not handled since (its handled slot holds 2: HTML's "outstanding rejected promises
        /// weak set") gets a rejectionhandled event in a later turn.
        and markPromiseHandled (promise: JsHeap.Value) =
            if isPromise promise then
                let outstanding = JsHeap.hiddenGet promise JsHeap.HiddenSlot.promiseHandled = JsHeap.int 2L
                JsHeap.hiddenSet promise JsHeap.HiddenSlot.promiseHandled (JsHeap.bool true) |> ignore
                if outstanding then
                    let pending = JsHeap.newArray 1L
                    JsHeap.arraySet pending 0L promise |> ignore
                    let fire (_thisArg: JsHeap.Value) =
                        let handled = JsHeap.arrayGetIndex pending 0L
                        dispatchRejectionEvent (JsHeap.stringLiteral "rejectionhandled") handled (valueOf handled) |> ignore
                        JsHeap.undefined()
                    HostTimer.enqueueMicrotask (JsHeap.functionValue fire (JsHeap.nameLiteral "Promise.rejectionhandled")) |> ignore
            JsHeap.undefined()

        and promiseHandled (promise: JsHeap.Value) =
            JsHeap.hiddenGet promise JsHeap.HiddenSlot.promiseHandled = JsHeap.bool true

        and unhandledEventPreventDefault (thisArg: JsHeap.Value) =
            JsHeap.set thisArg (JsHeap.nameLiteral "defaultPrevented") (JsHeap.bool true) |> ignore
            JsHeap.undefined()

        /// The page's PromiseRejectionEvent when it has one (on the VM an F# Event, which is
        /// all dispatchEvent accepts); otherwise an object that looks like one.
        and makeRejectionEvent (eventType: JsHeap.Value) (cancelable: bool) (promise: JsHeap.Value) (reason: JsHeap.Value) =
            let ctor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "PromiseRejectionEvent")
            let constructed =
                if isFunction ctor then
                    let init = JsHeap.newObject()
                    JsHeap.set init (JsHeap.nameLiteral "promise") promise |> ignore
                    JsHeap.set init (JsHeap.nameLiteral "reason") reason |> ignore
                    JsHeap.set init (JsHeap.nameLiteral "cancelable") (JsHeap.bool cancelable) |> ignore
                    let target = JsHeap.newObjectWithPrototype (JsHeap.get ctor (JsHeap.nameLiteral "prototype"))
                    let result = JsHeap.call2Protected ctor target eventType init
                    if JsHeap.hasException() then
                        JsHeap.takeException() |> ignore
                        JsHeap.undefined()
                    elif JsHeap.kind result = JsHeap.ValueKind.object then result
                    else target
                else JsHeap.undefined()
            if JsHeap.kind constructed = JsHeap.ValueKind.object then constructed
            else
                JsObjectDef.defineDefault<PromiseRejectionEventBrand> [
                    JsObjectDef.data (JsHeap.nameLiteral "type") eventType
                    JsObjectDef.data (JsHeap.nameLiteral "promise") promise
                    JsObjectDef.data (JsHeap.nameLiteral "reason") reason
                    JsObjectDef.data (JsHeap.nameLiteral "bubbles") (JsHeap.bool false)
                    JsObjectDef.data (JsHeap.nameLiteral "cancelable") (JsHeap.bool cancelable)
                    JsObjectDef.data (JsHeap.nameLiteral "defaultPrevented") (JsHeap.bool false)
                    JsObjectDef.data (JsHeap.nameLiteral "preventDefault") (JsHeap.functionValue unhandledEventPreventDefault (JsHeap.nameLiteral "PromiseRejectionEvent.preventDefault"))
                ]
                |> JsObjectDef.value

        /// Fires the event at the window; true when it was not canceled.
        and dispatchRejectionEvent (eventType: JsHeap.Value) (promise: JsHeap.Value) (reason: JsHeap.Value) =
            let globalObj = ensureGlobalAliases()
            let dispatch = JsHeap.get globalObj (JsHeap.nameLiteral "dispatchEvent")
            if JsHeap.kind dispatch = JsHeap.ValueKind.function_ then
                let event = makeRejectionEvent eventType false promise reason
                let result = JsHeap.call1Protected dispatch globalObj event
                if JsHeap.hasException() then
                    JsHeap.takeException() |> ignore
                    true
                else result <> JsHeap.bool false
            else true

        /// HTML "notify about rejected promises", for one promise of the list: unhandledrejection
        /// (cancelable); not canceled, the reason is reported like an uncaught exception (on the
        /// VM the host's report, ThinDomRuntime noteUncaught: "Uncaught (in promise) ...").
        /// Still not handled, it joins the outstanding rejected promises (handled slot 2).
        and dispatchUnhandledRejection (promise: JsHeap.Value) =
            if stateOf promise = 2L && not (promiseHandled promise) then
                let reason = valueOf promise
                let globalObj = ensureGlobalAliases()
                let dispatch = JsHeap.get globalObj (JsHeap.nameLiteral "dispatchEvent")
                let mutable notCanceled = true
                if JsHeap.kind dispatch = JsHeap.ValueKind.function_ then
                    let event = makeRejectionEvent (JsHeap.stringLiteral "unhandledrejection") true promise reason
                    let result = JsHeap.call1Protected dispatch globalObj event
                    if JsHeap.hasException() then JsHeap.takeException() |> ignore
                    elif result = JsHeap.bool false then notCanceled <- false
                if notCanceled then
                    let operations = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.domState
                    if JsHeap.kind operations = JsHeap.ValueKind.object then
                        let note = JsHeap.get operations (JsHeap.nameLiteral "noteUncaught")
                        if isFunction note then
                            JsHeap.call3Protected note operations reason (JsHeap.undefined()) (JsHeap.stringLiteral "(in promise) ") |> ignore
                            if JsHeap.hasException() then JsHeap.takeException() |> ignore
                if not (promiseHandled promise) then
                    JsHeap.hiddenSet promise JsHeap.HiddenSlot.promiseHandled (JsHeap.int 2L) |> ignore
            JsHeap.undefined()

        /// Runs once the microtask queue holds nothing else (HTML notifies about rejected
        /// promises at the end of a microtask checkpoint): it moves itself to the back while
        /// other microtasks are queued, so a handler attached by any of them still counts.
        and drainUnhandledRejections (_thisArg: JsHeap.Value) =
            let empty = HostTimer.microtaskEmpty()
            let vmMode = JsHeap.kind (JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.domState) = JsHeap.ValueKind.object
            if vmMode && HostTimer.microtaskHead() <> empty then
                HostTimer.enqueueMicrotask
                    (JsHeap.functionValue drainUnhandledRejections (JsHeap.nameLiteral "Promise.drainUnhandledRejections"))
                |> ignore
            else
                let queue = unhandledQueue()
                let len = JsHeap.arrayLength queue
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.promiseUnhandledQueue (JsHeap.newArray 0L) |> ignore
                let mutable i = 0L
                while i < len do
                    dispatchUnhandledRejection (JsHeap.arrayGetIndex queue i) |> ignore
                    i <- i + 1L
            JsHeap.undefined()

        /// HostPromiseRejectionTracker "reject": the about-to-be-notified list, drained by one
        /// pending microtask.
        and scheduleUnhandledRejection (promise: JsHeap.Value) =
            let queue = unhandledQueue()
            let first = JsHeap.arrayLength queue = 0L
            JsHeap.arrayPush queue promise |> ignore
            if first then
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
            JsHeap.set reaction (JsHeap.nameLiteral "state") (JsHeap.int state) |> ignore
            JsHeap.set reaction (JsHeap.nameLiteral "value") value |> ignore
            let queued = reactionQueue()
            JsHeap.arrayPush queued reaction |> ignore
            scheduleReactionDrain() |> ignore
            JsHeap.undefined()

        /// A queue entry whose `child` is null is an engine job (stage S4), not a
        /// `then` reaction: the continuation of an `await`, or the job that calls a
        /// thenable's `then`. They take their turn in the same FIFO queue.
        and runReaction (reaction: JsHeap.Value) =
            if JsHeap.kind (JsHeap.get reaction (JsHeap.nameLiteral "child")) = JsHeap.ValueKind.null_ then
                runEngineJob reaction
            else
                runPlainReaction reaction

        and runEngineJob (reaction: JsHeap.Value) =
            let stateValue = JsHeap.get reaction (JsHeap.nameLiteral "state")
            let state = if JsHeap.kind stateValue = JsHeap.ValueKind.number then JsHeap.intValue stateValue else 0L
            let act = JsHeap.get reaction (JsHeap.nameLiteral "activation")
            if JsHeap.kind act = JsHeap.ValueKind.array then
                // The awaited promise settled: resume the async function with the
                // value (Next) or raise the reason at the await (Throw).
                let mode = if state = 2L then Layout.modeThrow else Layout.modeNext
                JsHeap.call3
                    (JsHeap.runtimeContextGet Layout.ContextSlot.asyncStep)
                    (JsHeap.undefined())
                    act
                    (JsHeap.int mode)
                    (JsHeap.get reaction (JsHeap.nameLiteral "value"))
                |> ignore
            else
                // NewPromiseResolveThenableJob: thenable.then(resolve, reject) with a
                // fresh pair of resolving functions of which only the first call counts.
                let target = JsHeap.get reaction (JsHeap.nameLiteral "target")
                let thenable = JsHeap.get reaction (JsHeap.nameLiteral "thenable")
                let thenFn = JsHeap.get reaction (JsHeap.nameLiteral "thenFn")
                let flag = JsHeap.newArray 1L
                JsHeap.arraySet flag 0L (JsHeap.bool false) |> ignore
                let resolveCallback (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
                    if JsHeap.arrayGetIndex flag 0L = JsHeap.bool false then
                        JsHeap.arraySet flag 0L (JsHeap.bool true) |> ignore
                        resolvePromiseSpec target value |> ignore
                    JsHeap.undefined()
                let rejectCallback (_thisArg: JsHeap.Value) (reason: JsHeap.Value) =
                    if JsHeap.arrayGetIndex flag 0L = JsHeap.bool false then
                        JsHeap.arraySet flag 0L (JsHeap.bool true) |> ignore
                        rejectPromise target reason |> ignore
                    JsHeap.undefined()
                JsHeap.call2Protected
                    thenFn
                    thenable
                    (JsHeap.functionValue resolveCallback (JsHeap.nameLiteral "Promise.thenableJob.resolve"))
                    (JsHeap.functionValue rejectCallback (JsHeap.nameLiteral "Promise.thenableJob.reject"))
                |> ignore
                if JsHeap.hasException() then
                    let reason = JsHeap.takeException()
                    if JsHeap.arrayGetIndex flag 0L = JsHeap.bool false then
                        JsHeap.arraySet flag 0L (JsHeap.bool true) |> ignore
                        rejectPromise target reason |> ignore
            JsHeap.undefined()

        and runPlainReaction (reaction: JsHeap.Value) =
            let stateValue = JsHeap.get reaction (JsHeap.nameLiteral "state")
            let state = if JsHeap.kind stateValue = JsHeap.ValueKind.number then JsHeap.intValue stateValue else 0L
            let value = JsHeap.get reaction (JsHeap.nameLiteral "value")
            let child = JsHeap.get reaction (JsHeap.nameLiteral "child")
            let handler =
                if state = 1L then
                    JsHeap.get reaction (JsHeap.nameLiteral "onFulfilled")
                else
                    JsHeap.get reaction (JsHeap.nameLiteral "onRejected")
            if isFunction handler then
                let mapped = JsHeap.call1Protected handler (JsHeap.undefined()) value
                if JsHeap.hasException() then
                    rejectPromise child (JsHeap.takeException()) |> ignore
                else
                    resolvePromise child mapped |> ignore
            else
                settlePromise child state value |> ignore
            JsHeap.undefined()

        and drainPromiseReactions (_thisArg: JsHeap.Value) =
            let globalObj = ensureGlobalAliases()
            if JsHeap.kind (JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.promiseReactionQueue) <> JsHeap.ValueKind.undefined then
                let queue = reactionQueue()
                let len = JsHeap.arrayLength queue
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.promiseReactionQueue (JsHeap.newArray 0L) |> ignore
                let mutable i = 0L
                while i < len do
                    let reaction = JsHeap.arrayGetIndex queue i
                    runReaction reaction |> ignore
                    i <- i + 1L
            JsHeap.undefined()

        and drainHandlers (promise: JsHeap.Value) =
            let state = stateOf promise
            let value = valueOf promise
            let handlers = handlersOf promise
            JsHeap.hiddenSet promise JsHeap.HiddenSlot.promiseHandlers (JsHeap.newArray 0L) |> ignore
            let len = JsHeap.arrayLength handlers
            let mutable i = 0L
            while i < len do
                queueReaction (JsHeap.arrayGetIndex handlers i) state value |> ignore
                i <- i + 1L
            JsHeap.undefined()

        and settlePromise (promise: JsHeap.Value) (state: int64) (value: JsHeap.Value) =
            if stateOf promise = 0L then
                JsHeap.hiddenSet promise JsHeap.HiddenSlot.promiseState (JsHeap.int state) |> ignore
                JsHeap.hiddenSet promise JsHeap.HiddenSlot.promiseValue value |> ignore
                drainHandlers promise |> ignore
                if state = 2L then
                    scheduleUnhandledRejection promise |> ignore
            promise

        and rejectPromise (promise: JsHeap.Value) (reason: JsHeap.Value) =
            settlePromise promise 2L reason

        /// Every resolution goes through the spec's resolve function. An engine
        /// promise used to be adopted directly here (in the same turn when it was
        /// already settled); it is a thenable like any other, adopted by a job that
        /// calls its `then`, which is what makes `resolve(promise)`, a `then`
        /// callback returning a promise and `return promise` in an async function
        /// take the turns they take everywhere else.
        and resolvePromise (promise: JsHeap.Value) (value: JsHeap.Value) =
            resolvePromiseSpec promise value

        /// Get(value, "then"), as a function so that the read can be a protected call.
        and thenReader (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            JsHeap.getInvokingAccessors value (JsHeap.nameLiteral "then")

        and isObjectLike (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.object || kind = JsHeap.ValueKind.function_ || kind = JsHeap.ValueKind.array

        /// The spec's promise resolve function for any value, engine promises
        /// included: an object with a callable `then` is adopted by a job that calls
        /// that `then` (one turn later), anything else fulfills.
        and resolvePromiseSpec (promise: JsHeap.Value) (value: JsHeap.Value) =
            if stateOf promise <> 0L then
                promise
            elif not (isObjectLike value) then
                settlePromise promise 1L value
            elif value = promise then
                let error =
                    JsHeap.newObjectWithPrototype (JsHeap.runtimeContextGet Layout.ContextSlot.typeErrorPrototype)
                JsHeap.defineOwnData
                    error
                    (JsHeap.nameLiteral "message")
                    (JsHeap.stringLiteral "Chaining cycle detected for promise")
                |> ignore
                settlePromise promise 2L error
            else
                // Reading `then` may run a getter; a getter that throws rejects the promise
                // (the read is a protected call of `thenReader`, held in the intrinsics array).
                let intrinsics = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.iteratorIntrinsics
                let reader =
                    if JsHeap.kind intrinsics = JsHeap.ValueKind.array then
                        JsHeap.arrayGetIndex intrinsics JsHeap.IteratorIntrinsic.promiseThenReader
                    else JsHeap.undefined()
                let thenFn = JsHeap.call1Protected reader (JsHeap.undefined()) value
                if JsHeap.hasException() then
                    settlePromise promise 2L (JsHeap.takeException())
                elif isFunction thenFn then
                    let job = makeReaction (JsHeap.undefined()) (JsHeap.undefined()) (JsHeap.null_())
                    JsHeap.set job (JsHeap.nameLiteral "target") promise |> ignore
                    JsHeap.set job (JsHeap.nameLiteral "thenable") value |> ignore
                    JsHeap.set job (JsHeap.nameLiteral "thenFn") thenFn |> ignore
                    queueReaction job 1L (JsHeap.undefined()) |> ignore
                    promise
                else
                    settlePromise promise 1L value

        /// PromiseResolve(%Promise%, value): an engine promise made by the intrinsic
        /// constructor is returned as it is; anything else gets a new promise
        /// resolved with it (so a thenable's `then` is called from a job).
        and promiseResolveIntrinsic (value: JsHeap.Value) =
            if isPromise value
               && JsHeap.getInvokingAccessors value (JsHeap.nameLiteral "constructor")
                  = JsHeap.runtimeContextGet Layout.ContextSlot.promiseConstructor then
                value
            else
                let promise = makePromise 0L (JsHeap.undefined())
                resolvePromiseSpec promise value |> ignore
                promise

        and promiseNewIntrinsic (_thisArg: JsHeap.Value) =
            makePromise 0L (JsHeap.undefined())

        and promiseSettleIntrinsic (_thisArg: JsHeap.Value) (promise: JsHeap.Value) (isReject: JsHeap.Value) (value: JsHeap.Value) =
            if isReject = JsHeap.bool true then
                rejectPromise promise value |> ignore
            else
                resolvePromiseSpec promise value |> ignore
            JsHeap.undefined()

        /// Await(value) for an async function suspended on an activation: the
        /// PerformPromiseThen of the spec, with the activation in place of the two
        /// closures. Never calls the page-visible `then` of an engine promise.
        and promiseAwaitIntrinsic (_thisArg: JsHeap.Value) (value: JsHeap.Value) (act: JsHeap.Value) =
            let awaited = promiseResolveIntrinsic value
            let reaction = makeReaction (JsHeap.undefined()) (JsHeap.undefined()) (JsHeap.null_())
            JsHeap.set reaction (JsHeap.nameLiteral "activation") act |> ignore
            markPromiseHandled awaited |> ignore
            let state = stateOf awaited
            if state = 0L then
                JsHeap.arrayPush (handlersOf awaited) reaction |> ignore
            else
                queueReaction reaction state (valueOf awaited) |> ignore
            JsHeap.undefined()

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
            speciesDerived thisArg child

        /// SpeciesConstructor(promise, %Promise%) for `then`: when `promise.constructor[@@species]`
        /// names another constructor, the promise `then` returns is built by it, with an
        /// executor that subscribes its resolving functions to the native derived promise.
        and speciesDerived (promise: JsHeap.Value) (child: JsHeap.Value) =
            let ctor = JsHeap.get promise (JsHeap.nameLiteral "constructor")
            if ctor = JsHeap.runtimeContextGet Layout.ContextSlot.promiseConstructor || not (isObjectLike ctor) then
                child
            else
                let speciesKey = JsHeap.get (JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Symbol")) (JsHeap.nameLiteral "species")
                let species = JsHeap.getByValue ctor speciesKey
                if not (isFunction species) || species = JsHeap.runtimeContextGet Layout.ContextSlot.promiseConstructor then
                    child
                else
                    let executor (_thisArg: JsHeap.Value) (resolve: JsHeap.Value) (reject: JsHeap.Value) =
                        subscribeMemberThen child resolve reject |> ignore
                        JsHeap.undefined()
                    let construct = JsHeap.get (JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Reflect")) (JsHeap.nameLiteral "construct")
                    let args = JsHeap.newArray 0L
                    JsHeap.arrayPush args (JsHeap.functionValue executor (JsHeap.nameLiteral "Promise.speciesExecutor")) |> ignore
                    JsHeap.call2 construct (JsHeap.undefined()) species args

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
            if isPromise value then
                value
            elif isObjectLike value then
                // A thenable is adopted (its `then` is called from a job).
                let promise = makePromise 0L (JsHeap.undefined())
                resolvePromiseSpec promise value |> ignore
                promise
            else
                makePromise 1L value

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

        /// The combinators take any iterable (a Set, a generator, ...): Array.from lists it.
        and iterableToList (iterable: JsHeap.Value) =
            if JsHeap.kind iterable = JsHeap.ValueKind.array then
                iterable
            else
                let arrayCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Array")
                JsHeap.call1 (JsHeap.get arrayCtor (JsHeap.nameLiteral "from")) arrayCtor iterable

        and promiseAll (_thisArg: JsHeap.Value) (iterable: JsHeap.Value) =
            let values = iterableToList iterable
            let len = JsHeap.arrayLength values
            let result = makePromise 0L (JsHeap.undefined())
            let out = JsHeap.newArray len
            let controller = makeController result out len
            if len <= 0L then
                resolveControllerIfDone controller |> ignore
            else
                let mutable i = 0L
                while i < len do
                    // The closures below capture the element index. A captured variable
                    // lives in a closure environment slot, which the collector traces, so
                    // it must hold a JS value: a raw int64 such as 32 is indistinguishable
                    // from a compressed heap reference and was rewritten to the address the
                    // object at heap offset 32 moved to (the element then landed at index
                    // 2320). Capture the tagged number; untag where it is used.
                    let indexValue = JsHeap.int i
                    let item = JsHeap.arrayGetIndex values i
                    if isPromise item then
                        let onFulfilled (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
                            if not (controllerDone controller) then
                                JsHeap.arraySet (controllerValues controller) (JsHeap.intValue indexValue) value |> ignore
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
                        JsHeap.arraySet out i item |> ignore
                        decrementRemaining controller |> ignore
                    i <- i + 1L
                resolveControllerIfDone controller |> ignore
            result

        and promiseRace (_thisArg: JsHeap.Value) (iterable: JsHeap.Value) =
            let values = iterableToList iterable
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

        and promiseAllSettled (_thisArg: JsHeap.Value) (iterable: JsHeap.Value) =
            let values = iterableToList iterable
            let len = JsHeap.arrayLength values
            let result = makePromise 0L (JsHeap.undefined())
            let out = JsHeap.newArray len
            let controller = makeController result out len
            if len <= 0L then
                resolveControllerIfDone controller |> ignore
            else
                let mutable i = 0L
                while i < len do
                    // The closures below capture the element index. A captured variable
                    // lives in a closure environment slot, which the collector traces, so
                    // it must hold a JS value: a raw int64 such as 32 is indistinguishable
                    // from a compressed heap reference and was rewritten to the address the
                    // object at heap offset 32 moved to (the element then landed at index
                    // 2320). Capture the tagged number; untag where it is used.
                    let indexValue = JsHeap.int i
                    let item = JsHeap.arrayGetIndex values i
                    if isPromise item then
                        let onFulfilled (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
                            if not (controllerDone controller) then
                                let settled =
                                    makeSettledResult (JsHeap.stringLiteral "fulfilled") (JsHeap.nameLiteral "value") value
                                JsHeap.arraySet (controllerValues controller) (JsHeap.intValue indexValue) settled |> ignore
                                decrementRemaining controller |> ignore
                                resolveControllerIfDone controller |> ignore
                            JsHeap.undefined()
                        let onRejected (_thisArg: JsHeap.Value) (reason: JsHeap.Value) =
                            if not (controllerDone controller) then
                                let settled =
                                    makeSettledResult (JsHeap.stringLiteral "rejected") (JsHeap.nameLiteral "reason") reason
                                JsHeap.arraySet (controllerValues controller) (JsHeap.intValue indexValue) settled |> ignore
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
                            JsHeap.arraySet (controllerValues controller) (JsHeap.intValue indexValue) settled |> ignore
                            decrementRemaining controller |> ignore
                            resolveControllerIfDone controller |> ignore
                    i <- i + 1L
            result

        and promiseAny (_thisArg: JsHeap.Value) (iterable: JsHeap.Value) =
            let values = iterableToList iterable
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

        let intrinsics = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.iteratorIntrinsics
        if JsHeap.kind intrinsics = JsHeap.ValueKind.array then
            JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.promiseThenReader
                (JsHeap.functionValue thenReader (JsHeap.nameLiteral "thenReader")) |> ignore
        JsHeap.runtimeContextSet Layout.ContextSlot.promisePrototype promisePrototype |> ignore
        JsHeap.runtimeContextSet Layout.ContextSlot.promiseConstructor (JsClass.classConstructor promiseClass) |> ignore
        JsHeap.runtimeContextSet
            Layout.ContextSlot.promiseNew
            (JsHeap.functionValue promiseNewIntrinsic (JsHeap.nameLiteral "promiseNew")) |> ignore
        JsHeap.runtimeContextSet
            Layout.ContextSlot.promiseSettle
            (JsHeap.functionValue promiseSettleIntrinsic (JsHeap.nameLiteral "promiseSettle")) |> ignore
        JsHeap.runtimeContextSet
            Layout.ContextSlot.promiseAwait
            (JsHeap.functionValue promiseAwaitIntrinsic (JsHeap.nameLiteral "promiseAwait")) |> ignore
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
