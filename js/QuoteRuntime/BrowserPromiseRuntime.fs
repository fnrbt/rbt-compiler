/// GC-mode QuoteLang Promise surface.
///
/// This provides the browser runtime with promise scheduling without managed
/// code reading or writing JS heap values. Managed code only provides the
/// primitive microtask enqueue/checkpoint edge through HostTimer.
module Js.QuoteLang.BrowserPromiseRuntime

open Microsoft.FSharp.Quotations
module HostTimer = Js.QuoteLang.HostTimer
module JsArgs = Js.QuoteLang.JsArgs
module JsClass = Js.QuoteLang.JsClass
module JsHeap = Js.QuoteLang.JsHeap
module JsObjectDef = Js.QuoteLang.JsObjectDef
module Layout = Js.QuoteLang.CoroutineLayout
module AsyncGen = Js.QuoteLang.CoroutineLayout.AsyncGenerator

type PromiseBrand = PromiseBrand
type PromiseCapabilityBrand = PromiseCapabilityBrand
type PromiseSettledResultBrand = PromiseSettledResultBrand
type PromiseRejectionEventBrand = PromiseRejectionEventBrand

module private ReactionSlot =
    let kind = 0L
    let slotA = 1L
    let slotB = 2L
    let slotC = 3L
    let state = 4L
    let value = 5L
    let count = 6L

module private ReactionKind =
    let plain = 0L
    let await = 1L
    let thenable = 2L
    let capability = 3L

module private Combinator =
    let all = 0L
    let race = 1L
    let allSettled = 2L
    let any = 3L

module private ControllerSlot =
    let resolve = 0L
    let reject = 1L
    let values = 2L
    let remaining = 3L
    let kind = 4L
    let activeIterator = 5L
    let count = 6L

let promiseGlobalsQuotation : Expr<JsHeap.Value> =
    <@
        let globalObj = JsHeap.globalThis()
        let speciesSymbol = JsHeap.get (JsHeap.get globalObj (JsHeap.nameLiteral "Symbol")) (JsHeap.nameLiteral "species")
        let speciesKey = JsHeap.symbolKey speciesSymbol
        let aggregatePrototype = JsHeap.get (JsHeap.get globalObj (JsHeap.nameLiteral "AggregateError")) (JsHeap.nameLiteral "prototype")
        let reflectConstruct = JsHeap.get (JsHeap.get globalObj (JsHeap.nameLiteral "Reflect")) (JsHeap.nameLiteral "construct")
        let moduleTag = JsHeap.symbolKey (JsHeap.get (JsHeap.get globalObj (JsHeap.nameLiteral "Symbol")) (JsHeap.nameLiteral "toStringTag"))

        let newTypeError (message: JsHeap.Value) =
            let error = JsHeap.newObjectWithPrototype (JsHeap.runtimeContextGet Layout.ContextSlot.typeErrorPrototype)
            (%ErrorRuntime.initErrorQuotation) error (JsHeap.stringLiteral "TypeError") message

        let typeError (message: JsHeap.Value) =
            JsHeap.throwValue (newTypeError message)

        let isFunction (value: JsHeap.Value) =
            (%JsHeap.isCallableQuotation) value

        let getThen (target: JsHeap.Value) =
            let thenFn = JsHeap.getInvokingAccessors target (JsHeap.nameLiteral "then")
            if isFunction thenFn then thenFn
            else typeError (JsHeap.stringLiteral "then is not a function")

        let isObjectLike (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.object || kind = JsHeap.ValueKind.function_ || kind = JsHeap.ValueKind.array
            || (kind = JsHeap.ValueKind.other && JsHeap.isRegex value = JsHeap.bool true)

        let speciesConstructor (receiver: JsHeap.Value) (intrinsic: JsHeap.Value) =
            let constructor = JsHeap.getInvokingAccessors receiver (JsHeap.nameLiteral "constructor")
            if constructor = JsHeap.undefined() then intrinsic
            elif not (isObjectLike constructor) then
                typeError (JsHeap.stringLiteral "Promise constructor is not an object")
            else
                let species = JsHeap.getByStringInvokingAccessors constructor speciesKey
                let speciesKind = JsHeap.kind species
                if speciesKind = JsHeap.ValueKind.undefined || speciesKind = JsHeap.ValueKind.null_ then intrinsic
                elif JsHeap.isConstructor species then species
                else typeError (JsHeap.stringLiteral "Promise species is not a constructor")

        let unhandledDrainCell = JsHeap.newArray 1L

        let rec isUndefinedOrNull (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_

        and usable (value: JsHeap.Value) =
            not (isUndefinedOrNull value)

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
            if usable handlers then handlers
            else
                let arr = JsHeap.newArray 0L
                JsHeap.hiddenSet promise JsHeap.HiddenSlot.promiseHandlers arr |> ignore
                arr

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
                let ctor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Promise")
                let prototype = JsHeap.get ctor (JsHeap.nameLiteral "prototype")
                if usable prototype then prototype else JsHeap.null_()

        and initPromise (target: JsHeap.Value) (state: int64) (value: JsHeap.Value) =
            JsHeap.hiddenSet target JsHeap.HiddenSlot.promiseState (JsHeap.int state) |> ignore
            JsHeap.hiddenSet target JsHeap.HiddenSlot.promiseValue value |> ignore
            JsHeap.hiddenSet target JsHeap.HiddenSlot.promiseHandlers (JsHeap.undefined()) |> ignore
            JsHeap.hiddenSet target JsHeap.HiddenSlot.promiseHandled (JsHeap.bool false) |> ignore
            target

        and makePromise (state: int64) (value: JsHeap.Value) =
            initPromise (JsHeap.newObjectWithPrototype (promisePrototypeValue())) state value

        /// HostPromiseRejectionTracker "handle": a promise whose unhandledrejection was fired and
        /// not handled since (its handled slot holds 2: HTML's "outstanding rejected promises
        /// weak set") gets a rejectionhandled event in a later turn.
        and markPromiseHandled (promise: JsHeap.Value) =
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
                    let result = JsHeap.call2Protected ((%JsHeap.constructTargetQuotation) ctor) target eventType init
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
            let globalObj = JsHeap.globalThis()
            let dispatch = JsHeap.get globalObj (JsHeap.nameLiteral "dispatchEvent")
            if isFunction dispatch then
                let event = makeRejectionEvent eventType false promise reason
                let result = JsHeap.call1Protected dispatch globalObj event
                if JsHeap.hasException() then
                    JsHeap.takeException() |> ignore
                    true
                else result <> JsHeap.bool false
            else true

        and reportUncaught (reason: JsHeap.Value) (prefix: JsHeap.Value) =
            let operations = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.domState
            if JsHeap.kind operations = JsHeap.ValueKind.object then
                let note = JsHeap.get operations (JsHeap.nameLiteral "noteUncaught")
                if isFunction note then
                    JsHeap.call3Protected note operations reason (JsHeap.undefined()) prefix |> ignore
                    if JsHeap.hasException() then JsHeap.takeException() |> ignore

        /// HTML "notify about rejected promises", for one promise of the list: unhandledrejection
        /// (cancelable); not canceled, the reason is reported like an uncaught exception (on the
        /// VM the host's report, ThinDomRuntime noteUncaught: "Uncaught (in promise) ...").
        /// Still not handled, it joins the outstanding rejected promises (handled slot 2).
        and dispatchUnhandledRejection (promise: JsHeap.Value) =
            if stateOf promise = 2L && not (promiseHandled promise) then
                let reason = valueOf promise
                let globalObj = JsHeap.globalThis()
                let dispatch = JsHeap.get globalObj (JsHeap.nameLiteral "dispatchEvent")
                let mutable notCanceled = true
                if isFunction dispatch then
                    let event = makeRejectionEvent (JsHeap.stringLiteral "unhandledrejection") true promise reason
                    let result = JsHeap.call1Protected dispatch globalObj event
                    if JsHeap.hasException() then JsHeap.takeException() |> ignore
                    elif result = JsHeap.bool false then notCanceled <- false
                if notCanceled then reportUncaught reason (JsHeap.stringLiteral "(in promise) ")
                if not (promiseHandled promise) then
                    JsHeap.hiddenSet promise JsHeap.HiddenSlot.promiseHandled (JsHeap.int 2L) |> ignore
            JsHeap.undefined()

        /// Runs once the microtask queue holds nothing else (HTML notifies about rejected
        /// promises at the end of a microtask checkpoint): it moves itself to the back while
        /// other microtasks are queued, so a handler attached by any of them still counts.
        and unhandledDrainCallback () =
            let existing = JsHeap.arrayGetIndex unhandledDrainCell 0L
            if isFunction existing then
                existing
            else
                let callback = JsHeap.functionValue drainUnhandledRejections (JsHeap.nameLiteral "Promise.drainUnhandledRejections")
                JsHeap.arraySet unhandledDrainCell 0L callback |> ignore
                callback

        and drainUnhandledRejections (_thisArg: JsHeap.Value) =
            let empty = HostTimer.microtaskEmpty()
            let vmMode = JsHeap.kind (JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.domState) = JsHeap.ValueKind.object
            if vmMode && HostTimer.microtaskHead() <> empty then
                HostTimer.enqueueMicrotask (unhandledDrainCallback()) |> ignore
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
                HostTimer.enqueueMicrotask (unhandledDrainCallback()) |> ignore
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
            JsHeap.arraySet reaction ReactionSlot.state (JsHeap.int state) |> ignore
            JsHeap.arraySet reaction ReactionSlot.value value |> ignore
            let queued = reactionQueue()
            let wasEmpty = JsHeap.arrayLength queued = 0L
            JsHeap.arrayPush queued reaction |> ignore
            if wasEmpty then
                scheduleReactionDrain() |> ignore
            JsHeap.undefined()

        /// Native and custom-capability reactions share the FIFO queue with
        /// engine jobs (await continuations and thenable assimilation).
        and runReaction (reaction: JsHeap.Value) =
            let kind = JsHeap.intValue (JsHeap.arrayGetIndex reaction ReactionSlot.kind)
            if kind = ReactionKind.plain || kind = ReactionKind.capability then
                runPlainReaction reaction (kind = ReactionKind.capability)
            else
                runEngineJob reaction kind

        and runEngineJob (reaction: JsHeap.Value) (kind: int64) =
            let state = JsHeap.intValue (JsHeap.arrayGetIndex reaction ReactionSlot.state)
            if kind = ReactionKind.await then
                // The awaited promise settled: resume the async function with the
                // value (Next) or raise the reason at the await (Throw).
                let act = JsHeap.arrayGetIndex reaction ReactionSlot.slotA
                let resume = JsHeap.arrayGetIndex reaction ReactionSlot.slotB
                let value = JsHeap.arrayGetIndex reaction ReactionSlot.value
                let mode = if state = 2L then Layout.modeThrow else Layout.modeNext
                JsHeap.call3
                    resume
                    (JsHeap.undefined())
                    act
                    (JsHeap.int mode)
                    value
                |> ignore
            else
                // NewPromiseResolveThenableJob: thenable.then(resolve, reject) with a
                // fresh pair of resolving functions of which only the first call counts.
                let target = JsHeap.arrayGetIndex reaction ReactionSlot.slotA
                let thenable = JsHeap.arrayGetIndex reaction ReactionSlot.slotB
                let thenFn = JsHeap.arrayGetIndex reaction ReactionSlot.slotC
                resolvingFunctions target thenFn thenable (JsHeap.undefined()) |> ignore
            JsHeap.undefined()

        and runPlainReaction (reaction: JsHeap.Value) (custom: bool) =
            let state = JsHeap.intValue (JsHeap.arrayGetIndex reaction ReactionSlot.state)
            let value = JsHeap.arrayGetIndex reaction ReactionSlot.value
            let child = JsHeap.arrayGetIndex reaction ReactionSlot.slotC
            let handler =
                if state = 1L then
                    JsHeap.arrayGetIndex reaction ReactionSlot.slotA
                else
                    JsHeap.arrayGetIndex reaction ReactionSlot.slotB
            let mutable reject = state = 2L
            let mutable result = value
            if isFunction handler then
                let mapped = JsHeap.call1Protected handler (JsHeap.undefined()) value
                reject <- JsHeap.hasException()
                result <- if reject then JsHeap.takeException() else mapped
            if custom then
                let slot = if reject then ControllerSlot.reject else ControllerSlot.resolve
                // A custom capability can itself throw. This ends only its job,
                // not the batch of unrelated reactions sharing the drain.
                JsHeap.call1Protected (JsHeap.arrayGetIndex child slot) (JsHeap.undefined()) result |> ignore
                if JsHeap.hasException() then reportUncaught (JsHeap.takeException()) (JsHeap.stringLiteral "")
            elif reject then rejectPromise child result |> ignore
            else resolvePromise child result |> ignore
            JsHeap.undefined()

        and drainPromiseReactions (_thisArg: JsHeap.Value) =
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
            let handlers = JsHeap.hiddenGet promise JsHeap.HiddenSlot.promiseHandlers
            if usable handlers then
                let state = stateOf promise
                let value = valueOf promise
                JsHeap.hiddenSet promise JsHeap.HiddenSlot.promiseHandlers (JsHeap.undefined()) |> ignore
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
                if state = 2L && not (promiseHandled promise) then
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

        /// The spec's promise resolve function for any value, engine promises
        /// included: an object with a callable `then` is adopted by a job that calls
        /// that `then` (one turn later), anything else fulfills.
        and resolvePromiseSpec (promise: JsHeap.Value) (value: JsHeap.Value) =
            if stateOf promise <> 0L then
                promise
            elif not (isObjectLike value) then
                settlePromise promise 1L value
            elif value = promise then
                settlePromise promise 2L (newTypeError (JsHeap.stringLiteral "Chaining cycle detected for promise"))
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
                    let job = makeReaction ReactionKind.thenable promise value thenFn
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
            awaitContinuation value act (JsHeap.runtimeContextGet Layout.ContextSlot.asyncStep)

        and awaitContinuation (value: JsHeap.Value) (act: JsHeap.Value) (resume: JsHeap.Value) =
            let awaited = promiseResolveIntrinsic value
            let reaction = makeReaction ReactionKind.await act resume (JsHeap.null_())
            markPromiseHandled awaited |> ignore
            let state = stateOf awaited
            if state = 0L then
                JsHeap.arrayPush (handlersOf awaited) reaction |> ignore
            else
                queueReaction reaction state (valueOf awaited) |> ignore
            JsHeap.undefined()

        and makeReaction (kind: int64) (slotA: JsHeap.Value) (slotB: JsHeap.Value) (slotC: JsHeap.Value) =
            let reaction = JsHeap.newArray ReactionSlot.count
            JsHeap.arraySet reaction ReactionSlot.kind (JsHeap.int kind) |> ignore
            JsHeap.arraySet reaction ReactionSlot.slotA slotA |> ignore
            JsHeap.arraySet reaction ReactionSlot.slotB slotB |> ignore
            JsHeap.arraySet reaction ReactionSlot.slotC slotC |> ignore
            JsHeap.arraySet reaction ReactionSlot.state (JsHeap.int 0L) |> ignore
            JsHeap.arraySet reaction ReactionSlot.value (JsHeap.undefined()) |> ignore
            reaction

        and makeSettledResult (status: JsHeap.Value) (valueName: JsHeap.Name) (value: JsHeap.Value) =
            JsObjectDef.defineDefault<PromiseSettledResultBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "status") status
                JsObjectDef.data valueName value
            ]
            |> JsObjectDef.value

        and makeAnyError (errors: JsHeap.Value) =
            // The private list is already in input order. Do not consult the
            // global binding or run the page's array iterator a second time.
            let error = JsHeap.newObjectWithPrototype aggregatePrototype
            (%ErrorRuntime.initErrorQuotation) error (JsHeap.stringLiteral "AggregateError")
                (JsHeap.stringLiteral "All promises were rejected") |> ignore
            JsHeap.defineOwnDataWithFlags error (JsHeap.stringLiteral "errors") errors 5L |> ignore
            error

        and forAwaitResult (_thisArg: JsHeap.Value) (result: JsHeap.Value) =
            if isObjectLike result then result
            else typeError (JsHeap.stringLiteral "Iterator result is not an object")

        and iteratorDone (result: JsHeap.Value) =
            let value = JsHeap.getInvokingAccessors result (JsHeap.nameLiteral "done")
            let kind = JsHeap.kind value
            if isUndefinedOrNull value || value = JsHeap.bool false then false
            elif kind = JsHeap.ValueKind.string then JsHeap.stringLength value <> 0L
            elif kind = JsHeap.ValueKind.bigint then JsHeap.strictEquals value (JsHeap.bi_from_i64 0L) = JsHeap.bool false
            elif kind = JsHeap.ValueKind.number then
                let bits = JsHeap.float64Bits value &&& 9223372036854775807L
                bits <> 0L && bits <= 9218868437227405312L
            else true

        and iteratorResult (value: JsHeap.Value) (doneValue: JsHeap.Value) =
            let result = JsHeap.newObject()
            JsHeap.defineOwnData result (JsHeap.nameLiteral "value") value |> ignore
            JsHeap.defineOwnData result (JsHeap.nameLiteral "done") doneValue |> ignore
            result

        and iteratorMethod (fn: JsHeap.Value) =
            if isFunction fn || isUndefinedOrNull fn then fn
            else typeError (JsHeap.stringLiteral "Iterator method is not callable")

        /// GetIterator(value, async). Capture next once and remember whether the
        /// internal iterator record needs the asynchronous adapter for a sync iterator.
        and forAwaitOpen (_thisArg: JsHeap.Value) (iterable: JsHeap.Value) =
            let intrinsics = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.iteratorIntrinsics
            let symbol = JsHeap.arrayGetIndex intrinsics JsHeap.IteratorIntrinsic.asyncIteratorSymbol
            let asyncMethod = iteratorMethod (JsHeap.getByStringInvokingAccessors iterable (JsHeap.symbolKey symbol))
            let sync = isUndefinedOrNull asyncMethod
            let fn =
                if sync then iteratorMethod (JsHeap.getInvokingAccessors iterable (JsHeap.nameLiteral "@@1"))
                else asyncMethod
            if isUndefinedOrNull fn then typeError (JsHeap.stringLiteral "Object is not async iterable")
            else
                let iterator = forAwaitResult (JsHeap.undefined()) (JsHeap.call0 fn iterable)
                let next = JsHeap.getInvokingAccessors iterator (JsHeap.nameLiteral "next")
                let record = JsHeap.newArray 3L
                JsHeap.arraySet record 0L iterator |> ignore
                JsHeap.arraySet record 1L next |> ignore
                JsHeap.arraySet record 2L (JsHeap.bool sync) |> ignore
                record

        /// IteratorClose on a throw completion: the original reason wins even if
        /// getting or calling return throws.
        and closeAfterThrow (iterator: JsHeap.Value) =
            let returnIterator (_this: JsHeap.Value) =
                let fn = iteratorMethod (JsHeap.getInvokingAccessors iterator (JsHeap.nameLiteral "return"))
                if not (isUndefinedOrNull fn) then JsHeap.call0 fn iterator |> ignore
                JsHeap.undefined()
            JsHeap.call0Protected (JsHeap.functionValue returnIterator (JsHeap.nameLiteral "iteratorClose")) (JsHeap.undefined()) |> ignore
            if JsHeap.hasException() then JsHeap.takeException() |> ignore

        and asyncFromSyncResult (iterator: JsHeap.Value) (result: JsHeap.Value) (closing: bool) =
            let result = forAwaitResult (JsHeap.undefined()) result
            let doneValue = JsHeap.bool (iteratorDone result)
            let value = JsHeap.getInvokingAccessors result (JsHeap.nameLiteral "value")
            let awaited = promiseResolveIntrinsic value
            let complete (_this: JsHeap.Value) (value: JsHeap.Value) =
                iteratorResult value doneValue
            let close (_this: JsHeap.Value) (reason: JsHeap.Value) =
                closeAfterThrow iterator
                JsHeap.throwValue reason
            let onRejected =
                if not closing && doneValue = JsHeap.bool false then
                    JsHeap.functionValue close (JsHeap.nameLiteral "asyncIteratorReject")
                else JsHeap.undefined()
            chainReactions awaited (JsHeap.functionValue complete (JsHeap.nameLiteral "asyncIteratorFulfill")) onRejected

        and iteratorPromiseOrRejection (promise: JsHeap.Value) =
            if JsHeap.hasException() then
                let reason = JsHeap.takeException()
                rejectPromise (makePromise 0L (JsHeap.undefined())) reason
            else promise

        and forAwaitSyncStep (iterator: JsHeap.Value) (methodArg: JsHeap.Value) (closing: JsHeap.Value) =
            let read (_this: JsHeap.Value) (iterator: JsHeap.Value) (methodArg: JsHeap.Value) (closing: JsHeap.Value) =
                if closing = JsHeap.bool true then
                    let fn = iteratorMethod (JsHeap.getInvokingAccessors iterator (JsHeap.nameLiteral "return"))
                    if isUndefinedOrNull fn then
                        resolvePromiseSpec (makePromise 0L (JsHeap.undefined()))
                            (iteratorResult (JsHeap.undefined()) (JsHeap.bool true))
                    else asyncFromSyncResult iterator (JsHeap.call0 fn iterator) true
                else asyncFromSyncResult iterator (JsHeap.call0 methodArg iterator) false
            JsHeap.call3Protected (JsHeap.functionValue read (JsHeap.nameLiteral "asyncFromSyncStep"))
                (JsHeap.undefined()) iterator methodArg closing
            |> iteratorPromiseOrRejection

        and forAwaitNext (_thisArg: JsHeap.Value) (record: JsHeap.Value) =
            let iterator = JsHeap.arrayGetIndex record 0L
            let fn = JsHeap.arrayGetIndex record 1L
            if JsHeap.arrayGetIndex record 2L = JsHeap.bool true then
                forAwaitSyncStep iterator fn (JsHeap.bool false)
            else JsHeap.call0 fn iterator

        /// A singleton keeps an actual undefined return value distinct from an absent method.
        and forAwaitReturn (_thisArg: JsHeap.Value) (record: JsHeap.Value) =
            let iterator = JsHeap.arrayGetIndex record 0L
            let wrap value =
                let pending = JsHeap.newArray 1L
                JsHeap.arraySet pending 0L value |> ignore
                pending
            if JsHeap.arrayGetIndex record 2L = JsHeap.bool true then
                wrap (forAwaitSyncStep iterator (JsHeap.undefined()) (JsHeap.bool true))
            else
                let fn = iteratorMethod (JsHeap.getInvokingAccessors iterator (JsHeap.nameLiteral "return"))
                if isUndefinedOrNull fn then JsHeap.undefined()
                else wrap (JsHeap.call0 fn iterator)

        and asyncDelegateBegin (_thisArg: JsHeap.Value) (iterable: JsHeap.Value) =
            let iterator = forAwaitOpen (JsHeap.undefined()) iterable
            let record = JsHeap.newArray Layout.Delegate.slotCount
            JsHeap.arraySet record Layout.Delegate.iterator iterator |> ignore
            JsHeap.arraySet record Layout.Delegate.started (JsHeap.bool false) |> ignore
            record

        and asyncDelegateMethod (iterator: JsHeap.Value) (next: JsHeap.Value) (mode: int64) =
            if mode = Layout.modeReturn then
                iteratorMethod (JsHeap.getInvokingAccessors iterator (JsHeap.nameLiteral "return"))
            elif mode = Layout.modeThrow then
                iteratorMethod (JsHeap.getInvokingAccessors iterator (JsHeap.nameLiteral "throw"))
            else next

        and asyncDelegateMissingThrow () =
            typeError (JsHeap.stringLiteral "The iterator has no throw method")

        and asyncDelegateSyncStep (iterator: JsHeap.Value) (next: JsHeap.Value) (value: JsHeap.Value) (mode: JsHeap.Value) =
            let step (_thisArg: JsHeap.Value) (iterator: JsHeap.Value) (next: JsHeap.Value)
                     (value: JsHeap.Value) (mode: JsHeap.Value) =
                let mode = JsHeap.intValue mode
                let fn = asyncDelegateMethod iterator next mode
                if mode <> Layout.modeNext && isUndefinedOrNull fn then
                    if mode = Layout.modeReturn then
                        resolvePromiseSpec (makePromise 0L (JsHeap.undefined())) (iteratorResult value (JsHeap.bool true))
                    else
                        let close = asyncDelegateMethod iterator next Layout.modeReturn
                        if usable close then forAwaitResult (JsHeap.undefined()) (JsHeap.call0 close iterator) |> ignore
                        asyncDelegateMissingThrow ()
                else asyncFromSyncResult iterator (JsHeap.call1 fn iterator value) (mode = Layout.modeReturn)
            JsHeap.call4Protected (JsHeap.functionValue step (JsHeap.nameLiteral "asyncDelegateSyncStep"))
                (JsHeap.undefined()) iterator next value mode
            |> iteratorPromiseOrRejection

        and asyncDelegateStep (_thisArg: JsHeap.Value) (record: JsHeap.Value) (act: JsHeap.Value) =
            let started = JsHeap.arrayGetIndex record Layout.Delegate.started = JsHeap.bool true
            JsHeap.arraySet record Layout.Delegate.started (JsHeap.bool true) |> ignore
            let mode =
                if started then JsHeap.arrayGetIndex act Layout.resumeMode
                else JsHeap.int Layout.modeNext
            let value =
                if started then JsHeap.arrayGetIndex act Layout.resumeValue else JsHeap.undefined()
            JsHeap.arraySet record Layout.Delegate.asyncMode mode |> ignore
            let source = JsHeap.arrayGetIndex record Layout.Delegate.iterator
            let iterator = JsHeap.arrayGetIndex source 0L
            let next = JsHeap.arrayGetIndex source 1L
            if JsHeap.arrayGetIndex source 2L = JsHeap.bool true then
                asyncDelegateSyncStep iterator next value mode
            else
                let mode = JsHeap.intValue mode
                let fn = asyncDelegateMethod iterator next mode
                if mode <> Layout.modeNext && isUndefinedOrNull fn then
                    if mode = Layout.modeReturn then iteratorResult value (JsHeap.bool true)
                    else
                        let close = asyncDelegateMethod iterator next Layout.modeReturn
                        if isUndefinedOrNull close then asyncDelegateMissingThrow ()
                        else
                            JsHeap.arraySet record Layout.Delegate.asyncMode (JsHeap.int Layout.Delegate.asyncCloseForMissingThrow) |> ignore
                            JsHeap.call0 close iterator
                else JsHeap.call1 fn iterator value

        and asyncDelegateFinish (_thisArg: JsHeap.Value) (record: JsHeap.Value) (result: JsHeap.Value) =
            let result = forAwaitResult (JsHeap.undefined()) result
            let mode = JsHeap.intValue (JsHeap.arrayGetIndex record Layout.Delegate.asyncMode)
            if mode = Layout.Delegate.asyncCloseForMissingThrow then asyncDelegateMissingThrow ()
            else
                let status =
                    if not (iteratorDone result) then Layout.Delegate.statusYield
                    elif mode = Layout.modeReturn then Layout.Delegate.statusReturn
                    else Layout.Delegate.statusDone
                JsHeap.arraySet record Layout.Delegate.status (JsHeap.int status) |> ignore
                JsHeap.getInvokingAccessors result (JsHeap.nameLiteral "value")

        and asyncGeneratorQueue (act: JsHeap.Value) =
            JsHeap.arrayGetIndex act Layout.driver

        and asyncGeneratorComplete (act: JsHeap.Value) =
            JsHeap.arraySet act Layout.state (JsHeap.int Layout.stateCompleted) |> ignore
            JsHeap.arraySet act Layout.frame (JsHeap.undefined()) |> ignore
            JsHeap.arraySet act Layout.resumeValue (JsHeap.undefined()) |> ignore
            JsHeap.undefined()

        /// Remove the head before settling its promise, which can run a then getter.
        /// Keep the queue busy until settlement returns to protect against reentry.
        and asyncGeneratorSettle (act: JsHeap.Value) (value: JsHeap.Value) (done_: bool) (reject: bool) =
            let queue = asyncGeneratorQueue act
            let head = JsHeap.arrayGetIndex queue AsyncGen.head
            let next = JsHeap.arrayGetIndex head AsyncGen.next
            JsHeap.arraySet queue AsyncGen.head next |> ignore
            if not (usable next) then JsHeap.arraySet queue AsyncGen.tail (JsHeap.undefined()) |> ignore
            let promise = JsHeap.arrayGetIndex head AsyncGen.promise
            if reject then rejectPromise promise value |> ignore
            else resolvePromiseSpec promise (iteratorResult value (JsHeap.bool done_)) |> ignore
            JsHeap.arraySet queue AsyncGen.processing (JsHeap.bool false) |> ignore
            JsHeap.undefined()

        and asyncGeneratorResume (act: JsHeap.Value) (mode: JsHeap.Value) (value: JsHeap.Value) =
            JsHeap.arraySet act Layout.resumeMode mode |> ignore
            JsHeap.arraySet act Layout.resumeValue value |> ignore
            let result =
                JsHeap.call1Protected (JsHeap.arrayGetIndex act Layout.resumeFn) (JsHeap.arrayGetIndex act Layout.thisVal) act
            if JsHeap.hasException() then
                let reason = JsHeap.takeException()
                asyncGeneratorComplete act |> ignore
                asyncGeneratorSettle act reason true true
            elif JsHeap.intValue (JsHeap.arrayGetIndex act Layout.state) = Layout.stateExecuting then
                asyncGeneratorComplete act |> ignore
                asyncGeneratorSettle act result true false
            elif JsHeap.intValue (JsHeap.arrayGetIndex act Layout.suspendKind) = Layout.kindAwait then
                JsHeap.arraySet act Layout.resumeValue (JsHeap.undefined()) |> ignore
                awaitContinuation result act (JsHeap.functionValue asyncGeneratorAfterAwait (JsHeap.nameLiteral "asyncGeneratorAfterAwait"))
            else
                JsHeap.arraySet act Layout.resumeValue (JsHeap.undefined()) |> ignore
                asyncGeneratorSettle act result false false

        and asyncGeneratorAfterAwait (_thisArg: JsHeap.Value) (act: JsHeap.Value) (mode: JsHeap.Value) (value: JsHeap.Value) =
            asyncGeneratorResume act mode value |> ignore
            asyncGeneratorDrain act

        and asyncGeneratorAfterReturn (_thisArg: JsHeap.Value) (act: JsHeap.Value) (mode: JsHeap.Value) (value: JsHeap.Value) =
            let reject = JsHeap.intValue mode = Layout.modeThrow
            if JsHeap.intValue (JsHeap.arrayGetIndex act Layout.state) = Layout.stateCompleted then
                asyncGeneratorSettle act value true reject |> ignore
            else
                let delivered = if reject then mode else JsHeap.int Layout.modeReturn
                asyncGeneratorResume act delivered value |> ignore
            asyncGeneratorDrain act

        and asyncGeneratorDrain (act: JsHeap.Value) =
            let queue = asyncGeneratorQueue act
            while JsHeap.arrayGetIndex queue AsyncGen.processing = JsHeap.bool false &&
                  usable (JsHeap.arrayGetIndex queue AsyncGen.head) do
                JsHeap.arraySet queue AsyncGen.processing (JsHeap.bool true) |> ignore
                let request = JsHeap.arrayGetIndex queue AsyncGen.head
                let mode = JsHeap.arrayGetIndex request AsyncGen.mode
                let value = JsHeap.arrayGetIndex request AsyncGen.value
                let state = JsHeap.intValue (JsHeap.arrayGetIndex act Layout.state)
                let requestMode = JsHeap.intValue mode
                if state = 0L && requestMode <> Layout.modeNext then asyncGeneratorComplete act |> ignore
                if requestMode = Layout.modeReturn then
                    awaitContinuation value act (JsHeap.functionValue asyncGeneratorAfterReturn (JsHeap.nameLiteral "asyncGeneratorAfterReturn")) |> ignore
                elif JsHeap.intValue (JsHeap.arrayGetIndex act Layout.state) = Layout.stateCompleted then
                    let reject = requestMode = Layout.modeThrow
                    asyncGeneratorSettle act (if reject then value else JsHeap.undefined()) true reject |> ignore
                else
                    asyncGeneratorResume act mode value |> ignore
            JsHeap.undefined()

        and asyncGeneratorEnqueue (receiver: JsHeap.Value) (value: JsHeap.Value) (mode: int64) =
            let promise = makePromise 0L (JsHeap.undefined())
            let act =
                if isObjectLike receiver then JsHeap.hiddenGet receiver Layout.hiddenAsyncActivation
                else JsHeap.undefined()
            if JsHeap.kind act <> JsHeap.ValueKind.array then
                rejectPromise promise (newTypeError (JsHeap.stringLiteral "Receiver is not an async generator"))
            else
                let queue = asyncGeneratorQueue act
                let request = JsHeap.newArray AsyncGen.requestSlots
                JsHeap.arraySet request AsyncGen.mode (JsHeap.int mode) |> ignore
                JsHeap.arraySet request AsyncGen.value value |> ignore
                JsHeap.arraySet request AsyncGen.promise promise |> ignore
                JsHeap.arraySet request AsyncGen.next (JsHeap.undefined()) |> ignore
                let tail = JsHeap.arrayGetIndex queue AsyncGen.tail
                if usable tail then JsHeap.arraySet tail AsyncGen.next request |> ignore
                else JsHeap.arraySet queue AsyncGen.head request |> ignore
                JsHeap.arraySet queue AsyncGen.tail request |> ignore
                asyncGeneratorDrain act |> ignore
                promise

        and asyncGeneratorNext (receiver: JsHeap.Value) (value: JsHeap.Value) =
            asyncGeneratorEnqueue receiver value Layout.modeNext

        and asyncGeneratorReturn (receiver: JsHeap.Value) (value: JsHeap.Value) =
            asyncGeneratorEnqueue receiver value Layout.modeReturn

        and asyncGeneratorThrow (receiver: JsHeap.Value) (value: JsHeap.Value) =
            asyncGeneratorEnqueue receiver value Layout.modeThrow

        and asyncIteratorIdentity (receiver: JsHeap.Value) = receiver

        and asyncGeneratorStart (_thisArg: JsHeap.Value) (act: JsHeap.Value) =
            let callee = JsHeap.arrayGetIndex act Layout.driver
            let ownPrototype = JsHeap.getInvokingAccessors callee (JsHeap.nameLiteral "prototype")
            let prototype =
                if isObjectLike ownPrototype then ownPrototype
                else
                    let intrinsics = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.iteratorIntrinsics
                    JsHeap.arrayGetIndex intrinsics JsHeap.IteratorIntrinsic.asyncGeneratorPrototype
            let queue = JsHeap.newArray AsyncGen.queueSlots
            JsHeap.arraySet queue AsyncGen.head (JsHeap.undefined()) |> ignore
            JsHeap.arraySet queue AsyncGen.tail (JsHeap.undefined()) |> ignore
            JsHeap.arraySet queue AsyncGen.processing (JsHeap.bool false) |> ignore
            JsHeap.arraySet act Layout.driver queue |> ignore
            let generator = JsHeap.newObjectWithPrototype prototype
            JsHeap.hiddenSet generator Layout.hiddenAsyncActivation act |> ignore
            generator

        and asyncGeneratorInitFunction (_thisArg: JsHeap.Value) (fn: JsHeap.Value) =
            let intrinsics = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.iteratorIntrinsics
            JsHeap.setPrototype fn (JsHeap.arrayGetIndex intrinsics JsHeap.IteratorIntrinsic.asyncGeneratorFunctionPrototype) |> ignore
            let prototype = JsHeap.newObjectWithPrototype (JsHeap.arrayGetIndex intrinsics JsHeap.IteratorIntrinsic.asyncGeneratorPrototype)
            JsHeap.set fn (JsHeap.nameLiteral "prototype") prototype |> ignore
            JsHeap.defineOwnData fn (JsHeap.nameLiteral "prototype") prototype |> ignore
            JsHeap.setOwnPropertyFlagsByValue fn (JsHeap.stringLiteral "prototype") 1L |> ignore
            fn

        and promiseThen (thisArg: JsHeap.Value) (onFulfilled: JsHeap.Value) (onRejected: JsHeap.Value) =
            // Species lookup and capability construction can throw. The
            // original promise is not handled until both have succeeded.
            if not (isPromise thisArg) then
                typeError (JsHeap.stringLiteral "Promise.prototype.then called on incompatible receiver")
            else
                let intrinsic = JsHeap.runtimeContextGet Layout.ContextSlot.promiseConstructor
                let constructor = speciesConstructor thisArg intrinsic
                if constructor = intrinsic then chainReactions thisArg onFulfilled onRejected
                else
                    let slots = JsHeap.newArray 2L
                    let result = constructCapability constructor slots
                    subscribeReaction thisArg (makeReaction ReactionKind.capability onFulfilled onRejected slots)
                    result

        /// PerformPromiseThen with an intrinsic result promise, without consulting @@species.
        and chainReactions (thisArg: JsHeap.Value) (onFulfilled: JsHeap.Value) (onRejected: JsHeap.Value) =
            let child = makePromise 0L (JsHeap.undefined())
            subscribeReaction thisArg (makeReaction ReactionKind.plain onFulfilled onRejected child)
            child

        and subscribeReaction (promise: JsHeap.Value) (reaction: JsHeap.Value) =
            markPromiseHandled promise |> ignore
            let state = stateOf promise
            if state = 0L then
                JsHeap.arrayPush (handlersOf promise) reaction |> ignore
            else
                queueReaction reaction state (valueOf promise) |> ignore

        and promiseCatch (thisArg: JsHeap.Value) (onRejected: JsHeap.Value) =
            // catch is generic: invoke the receiver's then, including a proxy's wrapper.
            JsHeap.call2 (getThen thisArg) thisArg (JsHeap.undefined()) onRejected

        and constructCapability (constructor: JsHeap.Value) (slots: JsHeap.Value) =
            if not (JsHeap.isConstructor constructor) then
                typeError (JsHeap.stringLiteral "Promise capability requires a constructor") |> ignore
            JsHeap.arraySet slots ControllerSlot.resolve (JsHeap.undefined()) |> ignore
            JsHeap.arraySet slots ControllerSlot.reject (JsHeap.undefined()) |> ignore
            let executor (_thisArg: JsHeap.Value) (resolve: JsHeap.Value) (reject: JsHeap.Value) =
                if JsHeap.arrayGetIndex slots ControllerSlot.resolve <> JsHeap.undefined()
                   || JsHeap.arrayGetIndex slots ControllerSlot.reject <> JsHeap.undefined() then
                    typeError (JsHeap.stringLiteral "Promise executor was called more than once")
                else
                    JsHeap.arraySet slots ControllerSlot.resolve resolve |> ignore
                    JsHeap.arraySet slots ControllerSlot.reject reject |> ignore
                    JsHeap.undefined()
            let args = JsHeap.newArray 0L
            JsHeap.arrayPush args (JsHeap.functionValue executor (JsHeap.nameLiteral "")) |> ignore
            let promise = JsHeap.call2 reflectConstruct (JsHeap.undefined()) constructor args
            if isFunction (JsHeap.arrayGetIndex slots ControllerSlot.resolve)
               && isFunction (JsHeap.arrayGetIndex slots ControllerSlot.reject) then promise
            else typeError (JsHeap.stringLiteral "Promise constructor did not supply resolving functions")

        and resolveWithConstructor (constructor: JsHeap.Value) (value: JsHeap.Value) =
            if constructor = JsHeap.runtimeContextGet Layout.ContextSlot.promiseConstructor then
                promiseResolveIntrinsic value
            elif isPromise value && JsHeap.getInvokingAccessors value (JsHeap.nameLiteral "constructor") = constructor then
                value
            else
                let slots = JsHeap.newArray 2L
                let promise = constructCapability constructor slots
                JsHeap.call1 (JsHeap.arrayGetIndex slots ControllerSlot.resolve) (JsHeap.undefined()) value |> ignore
                promise

        and finallyContinuation (constructor: JsHeap.Value) (onFinally: JsHeap.Value) (value: JsHeap.Value) (rejected: JsHeap.Value) =
            // The cleanup can replace either outcome by throwing or rejecting.
            // A successful cleanup forwards the original value/rejection without any arguments to onFinally.
            let cleanup = resolveWithConstructor constructor (JsHeap.call0 onFinally (JsHeap.undefined()))
            let restore (_thisArg: JsHeap.Value) =
                if rejected = JsHeap.bool true then JsHeap.throwValue value else value
            JsHeap.call1 (getThen cleanup) cleanup (JsHeap.functionValue restore (JsHeap.nameLiteral ""))

        and promiseFinally (thisArg: JsHeap.Value) (onFinally: JsHeap.Value) =
            if not (isObjectLike thisArg) then
                typeError (JsHeap.stringLiteral "Promise.prototype.finally called on non-object")
            else
                let constructor = speciesConstructor thisArg (JsHeap.runtimeContextGet Layout.ContextSlot.promiseConstructor)
                if isFunction onFinally then
                    let fulfilled (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
                        finallyContinuation constructor onFinally value (JsHeap.bool false)
                    let rejected (_thisArg: JsHeap.Value) (reason: JsHeap.Value) =
                        finallyContinuation constructor onFinally reason (JsHeap.bool true)
                    JsHeap.call2
                        (getThen thisArg)
                        thisArg
                        (JsHeap.functionValue fulfilled (JsHeap.nameLiteral ""))
                        (JsHeap.functionValue rejected (JsHeap.nameLiteral ""))
                else
                    JsHeap.call2 (getThen thisArg) thisArg onFinally onFinally

        /// A resolve/reject pair shares one AlreadyResolved cell. Taking the
        /// lock precedes even reading `then`: its getter can re-enter either
        /// function, and adoption can leave the promise pending for many turns.
        and resolvingFunctions (promise: JsHeap.Value) (executor: JsHeap.Value) (receiver: JsHeap.Value) (slots: JsHeap.Value) =
            let mutable called = JsHeap.bool false
            let resolveCallback (_this: JsHeap.Value) (value: JsHeap.Value) =
                if called = JsHeap.bool false then
                    called <- JsHeap.bool true
                    resolvePromise promise value |> ignore
                JsHeap.undefined()
            let rejectCallback (_this: JsHeap.Value) (reason: JsHeap.Value) =
                if called = JsHeap.bool false then
                    called <- JsHeap.bool true
                    rejectPromise promise reason |> ignore
                JsHeap.undefined()
            let resolve = JsHeap.functionValue resolveCallback (JsHeap.nameLiteral "")
            let reject = JsHeap.functionValue rejectCallback (JsHeap.nameLiteral "")
            if slots = JsHeap.undefined() then
                JsHeap.call2Protected executor receiver resolve reject |> ignore
                if JsHeap.hasException() then
                    let reason = JsHeap.takeException()
                    if called = JsHeap.bool false then
                        called <- JsHeap.bool true
                        rejectPromise promise reason |> ignore
            else
                JsHeap.arraySet slots ControllerSlot.resolve resolve |> ignore
                JsHeap.arraySet slots ControllerSlot.reject reject |> ignore
            promise

        and promiseCall (_this: JsHeap.Value) (_executor: JsHeap.Value) =
            typeError (JsHeap.stringLiteral "Promise constructor requires 'new'")

        and promiseCtor (thisArg: JsHeap.Value) (executor: JsHeap.Value) =
            if not (isFunction executor) then typeError (JsHeap.stringLiteral "Promise executor is not callable")
            else
                initPromise thisArg 0L (JsHeap.undefined()) |> ignore
                resolvingFunctions thisArg executor (JsHeap.undefined()) (JsHeap.undefined())

        and newCapability (constructor: JsHeap.Value) (slots: JsHeap.Value) =
            if constructor = JsHeap.runtimeContextGet Layout.ContextSlot.promiseConstructor then
                resolvingFunctions (makePromise 0L (JsHeap.undefined())) (JsHeap.undefined()) (JsHeap.undefined()) slots
            else constructCapability constructor slots

        and promiseWithResolvers (constructor: JsHeap.Value) =
            let slots = JsHeap.newArray 2L
            let promise = newCapability constructor slots
            JsObjectDef.defineDefault<PromiseCapabilityBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "promise") promise
                JsObjectDef.data (JsHeap.nameLiteral "resolve") (JsHeap.arrayGetIndex slots ControllerSlot.resolve)
                JsObjectDef.data (JsHeap.nameLiteral "reject") (JsHeap.arrayGetIndex slots ControllerSlot.reject)
            ]
            |> JsObjectDef.value

        and promiseResolve (constructor: JsHeap.Value) (value: JsHeap.Value) =
            if not (isObjectLike constructor) then typeError (JsHeap.stringLiteral "Promise.resolve requires an object")
            elif not (isObjectLike value) && constructor = JsHeap.runtimeContextGet Layout.ContextSlot.promiseConstructor then
                makePromise 1L value
            else resolveWithConstructor constructor value

        and rejectWithConstructor (constructor: JsHeap.Value) (reason: JsHeap.Value) =
            if constructor = JsHeap.runtimeContextGet Layout.ContextSlot.promiseConstructor then
                rejectPromise (makePromise 0L (JsHeap.undefined())) reason
            else
                let slots = JsHeap.newArray 2L
                let promise = constructCapability constructor slots
                JsHeap.call1 (JsHeap.arrayGetIndex slots ControllerSlot.reject) (JsHeap.undefined()) reason |> ignore
                promise

        and promiseReject (constructor: JsHeap.Value) (reason: JsHeap.Value) =
            rejectWithConstructor constructor reason

        and promiseTry (constructor: JsHeap.Value) (callback: JsHeap.Value) =
            if not (isObjectLike constructor) then typeError (JsHeap.stringLiteral "Promise.try requires an object")
            elif not (isFunction callback) then
                rejectWithConstructor constructor (newTypeError (JsHeap.stringLiteral "Promise.try callback is not callable"))
            else
                let args = JsArgs.current()
                let count = JsArgs.count args
                let result =
                    if count <= 1L then JsHeap.call0Protected callback (JsHeap.undefined())
                    else
                        let list = JsHeap.newArray (count - 1L)
                        let mutable i = 1L
                        while i < count do
                            JsHeap.arraySet list (i - 1L) (JsArgs.at args i) |> ignore
                            i <- i + 1L
                        JsHeap.callProtected callback (JsHeap.undefined()) list
                if JsHeap.hasException() then rejectWithConstructor constructor (JsHeap.takeException())
                else resolveWithConstructor constructor result

        and importSpecifierString (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            JsHeap.toString value

        and dynamicImportImpl (_thisArg: JsHeap.Value) (specifier: JsHeap.Value) (sourceId: JsHeap.Value) =
            let promise = makePromise 0L (JsHeap.undefined())
            let text =
                JsHeap.call1Protected
                    (JsHeap.functionValue importSpecifierString (JsHeap.nameLiteral "import.specifier"))
                    (JsHeap.undefined()) specifier
            if JsHeap.hasException() then
                rejectPromise promise (JsHeap.takeException()) |> ignore
            else
                let intrinsics = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.iteratorIntrinsics
                let load = JsHeap.arrayGetIndex intrinsics JsHeap.IteratorIntrinsic.loadModule
                if not (isFunction load) then
                    rejectPromise promise (newTypeError (JsHeap.stringLiteral "No module loader is installed")) |> ignore
                else
                    let run (_receiver: JsHeap.Value) =
                        let result = JsHeap.call2Protected load (JsHeap.undefined()) text sourceId
                        if JsHeap.hasException() then
                            rejectPromise promise (JsHeap.takeException())
                        else resolvePromiseSpec promise result
                    HostTimer.enqueueMicrotask (JsHeap.functionValue run (JsHeap.nameLiteral "import.load")) |> ignore
            promise

        and evaluateModule (_thisArg: JsHeap.Value) (url: JsHeap.Value) (evaluate: JsHeap.Value) =
            let realm = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.iteratorIntrinsics
            let cache =
                if JsHeap.kind url = JsHeap.ValueKind.undefined then JsHeap.undefined()
                else
                    let existing = JsHeap.arrayGetIndex realm JsHeap.IteratorIntrinsic.moduleCache
                    if JsHeap.kind existing = JsHeap.ValueKind.object then existing
                    else
                        let fresh = JsHeap.newObjectWithPrototype (JsHeap.null_())
                        JsHeap.arraySet realm JsHeap.IteratorIntrinsic.moduleCache fresh |> ignore
                        fresh
            let cached =
                if JsHeap.kind cache = JsHeap.ValueKind.object then JsHeap.getByValue cache url
                else JsHeap.undefined()
            if JsHeap.kind cached = JsHeap.ValueKind.array then
                let value = JsHeap.arrayGetIndex cached 1L
                if JsHeap.arrayGetIndex cached 0L = JsHeap.bool true then value
                else JsHeap.throwValue value
            else
                let namespaceObject = JsHeap.call0Protected evaluate (JsHeap.undefined())
                let succeeded = not (JsHeap.hasException())
                let value =
                    if succeeded then
                        JsHeap.defineOwnDataWithFlags namespaceObject moduleTag (JsHeap.stringLiteral "Module") 0L |> ignore
                        let freeze = JsHeap.arrayGetIndex realm JsHeap.IteratorIntrinsic.objectFreeze
                        JsHeap.call1 freeze (JsHeap.undefined()) namespaceObject
                    else JsHeap.takeException()
                if JsHeap.kind cache = JsHeap.ValueKind.object then
                    let completion = JsHeap.newArray 2L
                    JsHeap.arraySet completion 0L (JsHeap.bool succeeded) |> ignore
                    JsHeap.arraySet completion 1L value |> ignore
                    JsHeap.defineOwnDataByValue cache url completion |> ignore
                if succeeded then value else JsHeap.throwValue value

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
            JsHeap.call2 (getThen target) target onFulfilled onRejected

        /// The initial count includes the iterator itself: synchronous callbacks
        /// from a custom resolve must not finish the list before iteration ends.
        and completeMember (controller: JsHeap.Value) (iteratorDone: bool) =
            let remaining = JsHeap.intValue (JsHeap.arrayGetIndex controller ControllerSlot.remaining) - 1L
            JsHeap.arraySet controller ControllerSlot.remaining (JsHeap.int remaining) |> ignore
            if remaining <> 0L then JsHeap.undefined()
            else
                let values = JsHeap.arrayGetIndex controller ControllerSlot.values
                if JsHeap.arrayGetIndex controller ControllerSlot.kind = JsHeap.int Combinator.any then
                    let error = makeAnyError values
                    // At iterator exhaustion IfAbruptRejectPromise calls reject
                    // outside the protected operation. A throwing reject must
                    // propagate unchanged, not be called again with its own error.
                    if iteratorDone then JsHeap.throwValue error
                    else JsHeap.call1 (JsHeap.arrayGetIndex controller ControllerSlot.reject) (JsHeap.undefined()) error
                else
                    JsHeap.call1 (JsHeap.arrayGetIndex controller ControllerSlot.resolve) (JsHeap.undefined()) values

        and recordMember (controller: JsHeap.Value) (index: JsHeap.Value) (value: JsHeap.Value) (fulfilled: bool) =
            let item =
                if JsHeap.arrayGetIndex controller ControllerSlot.kind <> JsHeap.int Combinator.allSettled then value
                elif fulfilled then makeSettledResult (JsHeap.stringLiteral "fulfilled") (JsHeap.nameLiteral "value") value
                else makeSettledResult (JsHeap.stringLiteral "rejected") (JsHeap.nameLiteral "reason") value
            JsHeap.arraySet (JsHeap.arrayGetIndex controller ControllerSlot.values) (JsHeap.intValue index) item |> ignore
            completeMember controller false

        and subscribeMember (controller: JsHeap.Value) (target: JsHeap.Value) =
            let resolve = JsHeap.arrayGetIndex controller ControllerSlot.resolve
            let reject = JsHeap.arrayGetIndex controller ControllerSlot.reject
            let kind = JsHeap.intValue (JsHeap.arrayGetIndex controller ControllerSlot.kind)
            if kind = Combinator.race then
                subscribeMemberThen target resolve reject
            else
                let values = JsHeap.arrayGetIndex controller ControllerSlot.values
                // The tagged index doubles as AlreadyCalled, shared by both
                // allSettled callbacks. Only tagged values may escape in closures.
                let mutable index = JsHeap.int (JsHeap.arrayLength values)
                JsHeap.arrayPush values (JsHeap.undefined()) |> ignore
                let remaining = JsHeap.intValue (JsHeap.arrayGetIndex controller ControllerSlot.remaining)
                JsHeap.arraySet controller ControllerSlot.remaining (JsHeap.int (remaining + 1L)) |> ignore
                let fulfilled (_this: JsHeap.Value) (value: JsHeap.Value) =
                    if index = JsHeap.undefined() then JsHeap.undefined()
                    else
                        let slot = index
                        index <- JsHeap.undefined()
                        recordMember controller slot value true
                let rejected (_this: JsHeap.Value) (reason: JsHeap.Value) =
                    if index = JsHeap.undefined() then JsHeap.undefined()
                    else
                        let slot = index
                        index <- JsHeap.undefined()
                        recordMember controller slot reason false
                let onFulfilled =
                    if kind = Combinator.any then resolve
                    else JsHeap.functionValue fulfilled (JsHeap.nameLiteral "")
                let onRejected =
                    if kind = Combinator.all then reject
                    else JsHeap.functionValue rejected (JsHeap.nameLiteral "")
                subscribeMemberThen target onFulfilled onRejected

        and performCombinator (constructor: JsHeap.Value) (controller: JsHeap.Value) (iterable: JsHeap.Value) =
            let resolve = JsHeap.getInvokingAccessors constructor (JsHeap.nameLiteral "resolve")
            if not (isFunction resolve) then typeError (JsHeap.stringLiteral "Promise resolve is not callable")
            else
                let method = JsHeap.getInvokingAccessors iterable (JsHeap.nameLiteral "@@1")
                if not (isFunction method) then typeError (JsHeap.stringLiteral "Object is not iterable")
                else
                    let iterator = forAwaitResult (JsHeap.undefined()) (JsHeap.call0 method iterable)
                    let next = JsHeap.getInvokingAccessors iterator (JsHeap.nameLiteral "next")
                    let mutable running = true
                    while running do
                        let step = forAwaitResult (JsHeap.undefined()) (JsHeap.call0 next iterator)
                        if iteratorDone step then
                            running <- false
                        else
                            let item = JsHeap.getInvokingAccessors step (JsHeap.nameLiteral "value")
                            // IteratorStepValue failures do not close the iterator.
                            // Only a failure processing a yielded value does.
                            JsHeap.arraySet controller ControllerSlot.activeIterator iterator |> ignore
                            let target = JsHeap.call1 resolve constructor item
                            subscribeMember controller target |> ignore
                            JsHeap.arraySet controller ControllerSlot.activeIterator (JsHeap.undefined()) |> ignore
                    if JsHeap.arrayGetIndex controller ControllerSlot.kind <> JsHeap.int Combinator.race then
                        completeMember controller true |> ignore
                    JsHeap.undefined()

        and promiseCombinator (constructor: JsHeap.Value) (iterable: JsHeap.Value) (kind: int64) =
            let controller = JsHeap.newArray ControllerSlot.count
            let result = newCapability constructor controller
            JsHeap.arraySet controller ControllerSlot.kind (JsHeap.int kind) |> ignore
            JsHeap.arraySet controller ControllerSlot.activeIterator (JsHeap.undefined()) |> ignore
            if kind <> Combinator.race then
                JsHeap.arraySet controller ControllerSlot.values (JsHeap.newArray 0L) |> ignore
                JsHeap.arraySet controller ControllerSlot.remaining (JsHeap.int 1L) |> ignore
            JsHeap.call2Protected (JsHeap.functionValue performCombinator (JsHeap.nameLiteral "Promise.performCombinator"))
                constructor controller iterable |> ignore
            if JsHeap.hasException() then
                let reason = JsHeap.takeException()
                let iterator = JsHeap.arrayGetIndex controller ControllerSlot.activeIterator
                if usable iterator then
                    JsHeap.arraySet controller ControllerSlot.activeIterator (JsHeap.undefined()) |> ignore
                    closeAfterThrow iterator
                JsHeap.call1 (JsHeap.arrayGetIndex controller ControllerSlot.reject) (JsHeap.undefined()) reason |> ignore
            result

        and promiseAll (constructor: JsHeap.Value) (iterable: JsHeap.Value) =
            promiseCombinator constructor iterable Combinator.all

        and promiseRace (constructor: JsHeap.Value) (iterable: JsHeap.Value) =
            promiseCombinator constructor iterable Combinator.race

        and promiseAllSettled (constructor: JsHeap.Value) (iterable: JsHeap.Value) =
            promiseCombinator constructor iterable Combinator.allSettled

        and promiseAny (constructor: JsHeap.Value) (iterable: JsHeap.Value) =
            promiseCombinator constructor iterable Combinator.any

        and promiseSpecies (receiver: JsHeap.Value) = receiver

        let objectCtor = JsHeap.get globalObj (JsHeap.nameLiteral "Object")
        let objectProtoCandidate = JsHeap.get objectCtor (JsHeap.nameLiteral "prototype")
        let objectPrototype = if usable objectProtoCandidate then objectProtoCandidate else JsHeap.null_()

        let promiseClass =
            JsClass.defineClass<PromiseBrand, _> (JsHeap.nameLiteral "Promise") promiseCall objectPrototype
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
                (JsHeap.nameLiteral "try")
                (JsHeap.nameLiteral "Promise.try")
                promiseTry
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

        let promiseConstructor = JsClass.classConstructor promiseClass
        JsHeap.hiddenSet promiseConstructor JsHeap.HiddenSlot.constructImplementation
            (JsHeap.functionValue promiseCtor (JsHeap.nameLiteral "Promise")) |> ignore
        JsHeap.hiddenSet promiseConstructor JsHeap.HiddenSlot.constructDefaultPrototype promisePrototype |> ignore
        JsHeap.setOwnPropertyFlagsByValue promiseConstructor (JsHeap.stringLiteral "prototype") 0L |> ignore
        let speciesDescriptor = JsHeap.newObject()
        JsHeap.defineOwnData speciesDescriptor (JsHeap.nameLiteral "get")
            (JsHeap.functionValue promiseSpecies (JsHeap.nameLiteral "get [Symbol.species]")) |> ignore
        JsHeap.defineOwnData speciesDescriptor (JsHeap.nameLiteral "configurable") (JsHeap.bool true) |> ignore
        JsHeap.defineProperty promiseConstructor speciesSymbol speciesDescriptor |> ignore

        JsObjectDef.ofValue<PromiseBrand> promisePrototype
        |> JsObjectDef.defineProperty (JsHeap.nameLiteral "@@3") (JsHeap.stringLiteral "Promise") false false true
        |> JsObjectDef.value
        |> ignore

        let intrinsics = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.iteratorIntrinsics
        if JsHeap.kind intrinsics = JsHeap.ValueKind.array then
            JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.promiseThenReader
                (JsHeap.functionValue thenReader (JsHeap.nameLiteral "thenReader")) |> ignore
            JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.dynamicImport
                (JsHeap.functionValue dynamicImportImpl (JsHeap.nameLiteral "import")) |> ignore
            JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.evaluateModule
                (JsHeap.functionValue evaluateModule (JsHeap.nameLiteral "module.evaluate")) |> ignore
            JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.forAwaitOpen
                (JsHeap.functionValue forAwaitOpen (JsHeap.nameLiteral "forAwaitOpen")) |> ignore
            JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.forAwaitNext
                (JsHeap.functionValue forAwaitNext (JsHeap.nameLiteral "forAwaitNext")) |> ignore
            JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.forAwaitReturn
                (JsHeap.functionValue forAwaitReturn (JsHeap.nameLiteral "forAwaitReturn")) |> ignore
            JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.forAwaitResult
                (JsHeap.functionValue forAwaitResult (JsHeap.nameLiteral "forAwaitResult")) |> ignore
            JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.asyncDelegateBegin
                (JsHeap.functionValue asyncDelegateBegin (JsHeap.nameLiteral "asyncDelegateBegin")) |> ignore
            JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.asyncDelegateStep
                (JsHeap.functionValue asyncDelegateStep (JsHeap.nameLiteral "asyncDelegateStep")) |> ignore
            JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.asyncDelegateFinish
                (JsHeap.functionValue asyncDelegateFinish (JsHeap.nameLiteral "asyncDelegateFinish")) |> ignore
            let asyncIterator = JsHeap.newObject()
            let key = JsHeap.symbolKey (JsHeap.arrayGetIndex intrinsics JsHeap.IteratorIntrinsic.asyncIteratorSymbol)
            JsHeap.defineOwnDataWithFlags asyncIterator key
                (JsHeap.functionValue asyncIteratorIdentity (JsHeap.nameLiteral "[Symbol.asyncIterator]")) 5L |> ignore
            let generator = JsHeap.newObjectWithPrototype asyncIterator
            JsHeap.defineOwnDataWithFlags generator (JsHeap.stringLiteral "next")
                (JsHeap.functionValue asyncGeneratorNext (JsHeap.nameLiteral "next")) 5L |> ignore
            JsHeap.defineOwnDataWithFlags generator (JsHeap.stringLiteral "return")
                (JsHeap.functionValue asyncGeneratorReturn (JsHeap.nameLiteral "return")) 5L |> ignore
            JsHeap.defineOwnDataWithFlags generator (JsHeap.stringLiteral "throw")
                (JsHeap.functionValue asyncGeneratorThrow (JsHeap.nameLiteral "throw")) 5L |> ignore
            JsHeap.defineOwnDataWithFlags generator (JsHeap.stringLiteral "@@3") (JsHeap.stringLiteral "AsyncGenerator") 4L |> ignore
            let functionProto = JsHeap.get (JsHeap.get globalObj (JsHeap.nameLiteral "Function")) (JsHeap.nameLiteral "prototype")
            let generatorFunction = JsHeap.newObjectWithPrototype functionProto
            JsHeap.defineOwnDataWithFlags generatorFunction (JsHeap.stringLiteral "prototype") generator 4L |> ignore
            JsHeap.defineOwnDataWithFlags generatorFunction (JsHeap.stringLiteral "@@3") (JsHeap.stringLiteral "AsyncGeneratorFunction") 4L |> ignore
            JsHeap.defineOwnDataWithFlags generator (JsHeap.stringLiteral "constructor") generatorFunction 4L |> ignore
            JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.asyncGeneratorPrototype generator |> ignore
            JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.asyncGeneratorFunctionPrototype generatorFunction |> ignore
            JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.asyncGeneratorStart
                (JsHeap.functionValue asyncGeneratorStart (JsHeap.nameLiteral "asyncGeneratorStart")) |> ignore
            JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.asyncGeneratorInitFunction
                (JsHeap.functionValue asyncGeneratorInitFunction (JsHeap.nameLiteral "asyncGeneratorInitFunction")) |> ignore
        JsHeap.runtimeContextSet Layout.ContextSlot.promisePrototype promisePrototype |> ignore
        JsHeap.runtimeContextSet Layout.ContextSlot.promiseConstructor promiseConstructor |> ignore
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
        unhandledDrainCallback() |> ignore
        JsHeap.defineOwnDataWithFlags globalObj (JsHeap.stringLiteral "Promise") promiseConstructor 5L |> ignore
        JsHeap.setGlobal (JsHeap.nameLiteral "Promise") promiseConstructor |> ignore
        promiseConstructor
    @>

let promiseDeferTimerReactionsQuotation : Expr<JsHeap.Value> =
    <@
        let rec isUndefinedOrNull (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_

        and usable (value: JsHeap.Value) =
            not (isUndefinedOrNull value)

        and deferredReactionQueue () =
            let existing = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.promiseDeferredReactionQueue
            if usable existing then
                existing
            else
                let queue = JsHeap.newArray 0L
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.promiseDeferredReactionQueue queue |> ignore
                queue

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

        and reactionQueue () =
            let existing = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.promiseReactionQueue
            if usable existing then
                existing
            else
                let queue = JsHeap.newArray 0L
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.promiseReactionQueue queue |> ignore
                queue

        let deferred = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.promiseDeferredReactionQueue
        if usable deferred then
            let len = JsHeap.arrayLength deferred
            if len > 0L then
                let queue = reactionQueue()
                let wasEmpty = JsHeap.arrayLength queue = 0L
                let mutable i = 0L
                while i < len do
                    JsHeap.arrayPush queue (JsHeap.arrayGetIndex deferred i) |> ignore
                    i <- i + 1L
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.promiseDeferredReactionQueue (JsHeap.newArray 0L) |> ignore
                if wasEmpty then
                    let drain = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.promiseReactionDrain
                    if JsHeap.kind drain = JsHeap.ValueKind.function_ then
                        HostTimer.enqueueMicrotask drain |> ignore
        JsHeap.undefined()
    @>
