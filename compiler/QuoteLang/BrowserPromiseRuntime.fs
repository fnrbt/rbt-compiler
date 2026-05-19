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

let promiseGlobalsQuotation : Expr<JsHeap.Value> =
    <@
        let rec isUndefinedOrNull (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_

        and usable (value: JsHeap.Value) =
            not (isUndefinedOrNull value)

        and isFunction (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.function_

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
            let existing = JsHeap.get globalObj (JsHeap.nameLiteral "__qlPromiseReactionQueue")
            if usable existing then
                existing
            else
                let queue = JsHeap.newArray 0L
                JsHeap.set globalObj (JsHeap.nameLiteral "__qlPromiseReactionQueue") queue |> ignore
                queue

        and stateOf (promise: JsHeap.Value) =
            let state = JsHeap.get promise (JsHeap.nameLiteral "__qlPromiseState")
            if JsHeap.kind state = JsHeap.ValueKind.number then JsHeap.intValue state else -1L

        and valueOf (promise: JsHeap.Value) =
            JsHeap.get promise (JsHeap.nameLiteral "__qlPromiseValue")

        and handlersOf (promise: JsHeap.Value) =
            let handlers = JsHeap.get promise (JsHeap.nameLiteral "__qlPromiseHandlers")
            if usable handlers then handlers else JsHeap.newArray 0L

        and isPromise (value: JsHeap.Value) =
            let state = stateOf value
            state = 0L || state = 1L || state = 2L

        and promisePrototypeValue () =
            let ctor = JsHeap.get (ensureGlobalAliases()) (JsHeap.nameLiteral "Promise")
            let prototype = JsHeap.get ctor (JsHeap.nameLiteral "prototype")
            if usable prototype then prototype else JsHeap.null_()

        and initPromise (target: JsHeap.Value) (state: int64) (value: JsHeap.Value) =
            JsHeap.set target (JsHeap.nameLiteral "__qlPromiseState") (JsHeap.int state) |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__qlPromiseValue") value |> ignore
            JsHeap.set target (JsHeap.nameLiteral "__qlPromiseHandlers") (JsHeap.newArray 0L) |> ignore
            target

        and makePromise (state: int64) (value: JsHeap.Value) =
            initPromise (JsHeap.newObjectWithPrototype (promisePrototypeValue())) state value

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
                let mapped = JsHeap.call1 handler (JsHeap.undefined()) value
                resolvePromise child mapped |> ignore
            else
                settlePromise child state value |> ignore
            JsHeap.undefined()

        and drainPromiseReactions (_thisArg: JsHeap.Value) =
            let globalObj = ensureGlobalAliases()
            let queue = reactionQueue()
            let len = JsHeap.arrayLength queue
            JsHeap.set globalObj (JsHeap.nameLiteral "__qlPromiseReactionQueue") (JsHeap.newArray 0L) |> ignore
            let mutable i = 0L
            while i < len do
                runReaction (JsHeap.arrayGetIndex queue i) |> ignore
                i <- i + 1L
            JsHeap.undefined()

        and drainHandlers (promise: JsHeap.Value) =
            let state = stateOf promise
            let value = valueOf promise
            let handlers = handlersOf promise
            JsHeap.set promise (JsHeap.nameLiteral "__qlPromiseHandlers") (JsHeap.newArray 0L) |> ignore
            let len = JsHeap.arrayLength handlers
            let mutable i = 0L
            while i < len do
                queueReaction (JsHeap.arrayGetIndex handlers i) state value |> ignore
                i <- i + 1L
            JsHeap.undefined()

        and settlePromise (promise: JsHeap.Value) (state: int64) (value: JsHeap.Value) =
            if stateOf promise = 0L then
                JsHeap.set promise (JsHeap.nameLiteral "__qlPromiseState") (JsHeap.int state) |> ignore
                JsHeap.set promise (JsHeap.nameLiteral "__qlPromiseValue") value |> ignore
                drainHandlers promise |> ignore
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

        and promiseThen (thisArg: JsHeap.Value) (onFulfilled: JsHeap.Value) (onRejected: JsHeap.Value) =
            let child = makePromise 0L (JsHeap.undefined())
            let reaction = makeReaction onFulfilled onRejected child
            let state = stateOf thisArg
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
                JsHeap.call2
                    executor
                    (JsHeap.undefined())
                    (JsHeap.functionValue resolveCallback (JsHeap.nameLiteral "Promise.resolveCallback"))
                    (JsHeap.functionValue rejectCallback (JsHeap.nameLiteral "Promise.rejectCallback"))
                |> ignore
            promise

        and promiseResolve (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            if isPromise value then value else makePromise 1L value

        and promiseReject (_thisArg: JsHeap.Value) (reason: JsHeap.Value) =
            makePromise 2L reason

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
        publish (JsHeap.nameLiteral "Promise") (JsClass.classConstructor promiseClass)
    @>
