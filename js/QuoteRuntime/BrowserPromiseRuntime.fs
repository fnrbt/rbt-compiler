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
module AsyncGen = Js.QuoteLang.CoroutineLayout.AsyncGenerator

type PromiseBrand = PromiseBrand
type PromiseReactionBrand = PromiseReactionBrand
type PromiseCapabilityBrand = PromiseCapabilityBrand
type PromiseSettledResultBrand = PromiseSettledResultBrand
type PromiseRejectionEventBrand = PromiseRejectionEventBrand

let promiseGlobalsQuotation : Expr<JsHeap.Value> =
    <@
        let globalObj = JsHeap.globalThis()
        let speciesKey = JsHeap.get (JsHeap.get globalObj (JsHeap.nameLiteral "Symbol")) (JsHeap.nameLiteral "species")
        let reflectConstruct = JsHeap.get (JsHeap.get globalObj (JsHeap.nameLiteral "Reflect")) (JsHeap.nameLiteral "construct")
        let moduleTag = JsHeap.symbolKey (JsHeap.get (JsHeap.get globalObj (JsHeap.nameLiteral "Symbol")) (JsHeap.nameLiteral "toStringTag"))

        let typeError (message: JsHeap.Value) =
            let error = JsHeap.newObjectWithPrototype (JsHeap.runtimeContextGet Layout.ContextSlot.typeErrorPrototype)
            JsHeap.defineOwnData error (JsHeap.nameLiteral "message") message |> ignore
            JsHeap.throwValue error

        let getThen (target: JsHeap.Value) =
            let thenFn = JsHeap.getInvokingAccessors target (JsHeap.nameLiteral "then")
            if JsHeap.kind thenFn = JsHeap.ValueKind.function_ then thenFn
            else typeError (JsHeap.stringLiteral "then is not a function")

        let finallySpecies (receiver: JsHeap.Value) (intrinsic: JsHeap.Value) =
            let constructor = JsHeap.getInvokingAccessors receiver (JsHeap.nameLiteral "constructor")
            let kind = JsHeap.kind constructor
            if kind = JsHeap.ValueKind.undefined then intrinsic
            elif kind <> JsHeap.ValueKind.object && kind <> JsHeap.ValueKind.function_ && kind <> JsHeap.ValueKind.array then
                typeError (JsHeap.stringLiteral "Promise constructor is not an object")
            else
                let species = JsHeap.getByStringInvokingAccessors constructor speciesKey
                let speciesKind = JsHeap.kind species
                if speciesKind = JsHeap.ValueKind.undefined || speciesKind = JsHeap.ValueKind.null_ then intrinsic
                elif speciesKind = JsHeap.ValueKind.function_ then species
                else typeError (JsHeap.stringLiteral "Promise species is not a constructor")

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
                    (JsHeap.get reaction (JsHeap.nameLiteral "resume"))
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
            awaitContinuation value act (JsHeap.runtimeContextGet Layout.ContextSlot.asyncStep)

        and awaitContinuation (value: JsHeap.Value) (act: JsHeap.Value) (resume: JsHeap.Value) =
            let awaited = promiseResolveIntrinsic value
            let reaction = makeReaction (JsHeap.undefined()) (JsHeap.undefined()) (JsHeap.null_())
            JsHeap.set reaction (JsHeap.nameLiteral "activation") act |> ignore
            JsHeap.set reaction (JsHeap.nameLiteral "resume") resume |> ignore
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

        and forAwaitResult (_thisArg: JsHeap.Value) (result: JsHeap.Value) =
            if isObjectLike result then result
            else typeError (JsHeap.stringLiteral "Iterator result is not an object")

        and iteratorDone (result: JsHeap.Value) =
            let value = JsHeap.getInvokingAccessors result (JsHeap.nameLiteral "done")
            let kind = JsHeap.kind value
            if isUndefinedOrNull value || value = JsHeap.bool false then false
            elif kind = JsHeap.ValueKind.string then JsHeap.stringLength value <> 0L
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

        and asyncFromSyncResult (iterator: JsHeap.Value) (result: JsHeap.Value) (closing: bool) =
            let result = forAwaitResult (JsHeap.undefined()) result
            let doneValue = JsHeap.bool (iteratorDone result)
            let value = JsHeap.getInvokingAccessors result (JsHeap.nameLiteral "value")
            let awaited = promiseResolveIntrinsic value
            let complete (_this: JsHeap.Value) (value: JsHeap.Value) =
                iteratorResult value doneValue
            let close (_this: JsHeap.Value) (reason: JsHeap.Value) =
                let returnIterator (_this: JsHeap.Value) =
                    let fn = iteratorMethod (JsHeap.getInvokingAccessors iterator (JsHeap.nameLiteral "return"))
                    if not (isUndefinedOrNull fn) then JsHeap.call0 fn iterator |> ignore
                    JsHeap.undefined()
                JsHeap.call0Protected (JsHeap.functionValue returnIterator (JsHeap.nameLiteral "asyncIteratorClose")) (JsHeap.undefined()) |> ignore
                if JsHeap.hasException() then JsHeap.takeException() |> ignore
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
                let error = JsHeap.newObjectWithPrototype (JsHeap.runtimeContextGet Layout.ContextSlot.typeErrorPrototype)
                JsHeap.defineOwnData error (JsHeap.nameLiteral "message") (JsHeap.stringLiteral "Receiver is not an async generator") |> ignore
                rejectPromise promise error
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
            speciesDerived thisArg (chainReactions thisArg onFulfilled onRejected)

        /// PerformPromiseThen with an intrinsic result promise, without consulting @@species.
        and chainReactions (thisArg: JsHeap.Value) (onFulfilled: JsHeap.Value) (onRejected: JsHeap.Value) =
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

        and resolveFinallyResult (constructor: JsHeap.Value) (value: JsHeap.Value) =
            if constructor = JsHeap.runtimeContextGet Layout.ContextSlot.promiseConstructor then
                promiseResolveIntrinsic value
            elif isPromise value && JsHeap.getInvokingAccessors value (JsHeap.nameLiteral "constructor") = constructor then
                value
            else
                let mutable resolve = JsHeap.undefined()
                let mutable reject = JsHeap.undefined()
                let executor (_thisArg: JsHeap.Value) (resolveArg: JsHeap.Value) (rejectArg: JsHeap.Value) =
                    if resolve <> JsHeap.undefined() || reject <> JsHeap.undefined() then
                        typeError (JsHeap.stringLiteral "Promise executor was called more than once")
                    else
                        resolve <- resolveArg
                        reject <- rejectArg
                        JsHeap.undefined()
                let args = JsHeap.newArray 0L
                JsHeap.arrayPush args (JsHeap.functionValue executor (JsHeap.nameLiteral "Promise.finallyExecutor")) |> ignore
                let promise = JsHeap.call2 reflectConstruct (JsHeap.undefined()) constructor args
                if isFunction resolve && isFunction reject then
                    JsHeap.call1 resolve (JsHeap.undefined()) value |> ignore
                    promise
                else
                    typeError (JsHeap.stringLiteral "Promise constructor did not supply resolving functions")

        and finallyContinuation (constructor: JsHeap.Value) (onFinally: JsHeap.Value) (value: JsHeap.Value) (rejected: JsHeap.Value) =
            // The cleanup can replace either outcome by throwing or rejecting.
            // A successful cleanup forwards the original value/rejection without any arguments to onFinally.
            let cleanup = resolveFinallyResult constructor (JsHeap.call0 onFinally (JsHeap.undefined()))
            let restore (_thisArg: JsHeap.Value) =
                if rejected = JsHeap.bool true then JsHeap.throwValue value else value
            JsHeap.call1 (getThen cleanup) cleanup (JsHeap.functionValue restore (JsHeap.nameLiteral "Promise.finallyRestore"))

        and promiseFinally (thisArg: JsHeap.Value) (onFinally: JsHeap.Value) =
            if not (isObjectLike thisArg) then
                typeError (JsHeap.stringLiteral "Promise.prototype.finally called on non-object")
            else
                let constructor = finallySpecies thisArg (JsHeap.runtimeContextGet Layout.ContextSlot.promiseConstructor)
                if isFunction onFinally then
                    let fulfilled (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
                        finallyContinuation constructor onFinally value (JsHeap.bool false)
                    let rejected (_thisArg: JsHeap.Value) (reason: JsHeap.Value) =
                        finallyContinuation constructor onFinally reason (JsHeap.bool true)
                    JsHeap.call2
                        (getThen thisArg)
                        thisArg
                        (JsHeap.functionValue fulfilled (JsHeap.nameLiteral "Promise.finallyFulfilled"))
                        (JsHeap.functionValue rejected (JsHeap.nameLiteral "Promise.finallyRejected"))
                else
                    JsHeap.call2 (getThen thisArg) thisArg onFinally onFinally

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
                    let error = JsHeap.newObjectWithPrototype (JsHeap.runtimeContextGet Layout.ContextSlot.typeErrorPrototype)
                    JsHeap.defineOwnData error (JsHeap.nameLiteral "message") (JsHeap.stringLiteral "No module loader is installed") |> ignore
                    rejectPromise promise error |> ignore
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
        publish (JsHeap.nameLiteral "Promise") (JsClass.classConstructor promiseClass)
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
