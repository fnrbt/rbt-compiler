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
            let globalObj = ensureGlobalAliases()
            let existing = JsHeap.hiddenGet globalObj JsHeap.HiddenSlot.promiseReactionQueue
            if usable existing then
                existing
            else
                let queue = JsHeap.newArray 0L
                JsHeap.hiddenSet globalObj JsHeap.HiddenSlot.promiseReactionQueue queue |> ignore
                queue

        and unhandledQueue () =
            let globalObj = ensureGlobalAliases()
            let existing = JsHeap.hiddenGet globalObj JsHeap.HiddenSlot.promiseUnhandledQueue
            if usable existing then
                existing
            else
                let queue = JsHeap.newArray 0L
                JsHeap.hiddenSet globalObj JsHeap.HiddenSlot.promiseUnhandledQueue queue |> ignore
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
            let globalObj = ensureGlobalAliases()
            let queue = unhandledQueue()
            let len = JsHeap.arrayLength queue
            JsHeap.hiddenSet globalObj JsHeap.HiddenSlot.promiseUnhandledQueue (JsHeap.newArray 0L) |> ignore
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

        and queueReaction (reaction: JsHeap.Value) (state: int64) (value: JsHeap.Value) =
            JsHeap.set reaction (JsHeap.nameLiteral "state") (JsHeap.int state) |> ignore
            JsHeap.set reaction (JsHeap.nameLiteral "value") value |> ignore
            JsHeap.arrayPush (reactionQueue()) reaction |> ignore
            HostTimer.enqueueMicrotask (JsHeap.functionValue drainPromiseReactions (JsHeap.nameLiteral "Promise.drainReactions")) |> ignore
            JsHeap.undefined()

        and runReaction (reaction: JsHeap.Value) =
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
            let queue = reactionQueue()
            let len = JsHeap.arrayLength queue
            JsHeap.hiddenSet globalObj JsHeap.HiddenSlot.promiseReactionQueue (JsHeap.newArray 0L) |> ignore
            let mutable i = 0L
            while i < len do
                runReaction (JsHeap.arrayGetIndex queue i) |> ignore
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

        and promiseReject (_thisArg: JsHeap.Value) (reason: JsHeap.Value) =
            let promise = makePromise 0L (JsHeap.undefined())
            rejectPromise promise reason |> ignore
            promise

        and dynamicImportImpl (_thisArg: JsHeap.Value) (_specifier: JsHeap.Value) =
            promiseResolve (JsHeap.undefined()) (JsHeap.undefined())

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
                        promiseThen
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
                    promiseThen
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
                        promiseThen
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
                        promiseThen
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

        promisePrototype |> ignore
        publish (JsHeap.nameLiteral "Promise") (JsClass.classConstructor promiseClass) |> ignore
        publish
            (JsHeap.nameLiteral "dynamicImportImpl")
            (JsHeap.functionValue dynamicImportImpl (JsHeap.nameLiteral "dynamicImportImpl"))
    @>
