/// GC-mode QuoteLang browser timer surface.
///
/// This owns setTimeout/setInterval/requestAnimationFrame/requestIdleCallback
/// state inside the JIT heap. Managed code only provides primitive `now` and
/// `wait` operations and never stores or invokes timer callbacks.
module Js.QuoteLang.BrowserTimerRuntime

open Microsoft.FSharp.Quotations
module HostBuffer = Js.QuoteLang.HostBuffer
module HostTimer = Js.QuoteLang.HostTimer
module JsHeap = Js.QuoteLang.JsHeap
module JsObjectDef = Js.QuoteLang.JsObjectDef

type TimerStateBrand = TimerStateBrand
type IdleDeadlineBrand = IdleDeadlineBrand

let timerGlobalsQuotation : Expr<JsHeap.Value> =
    <@
        let rec isUndefinedOrNull (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_

        and isUndefined (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.undefined

        and hasTimerArg (value: JsHeap.Value) =
            not (isUndefined value)

        and usable (value: JsHeap.Value) =
            not (isUndefinedOrNull value)

        and isFunction (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.function_

        and numberOrZero (value: JsHeap.Value) =
            if JsHeap.kind value = JsHeap.ValueKind.number then JsHeap.intValue value else 0L

        and delayMs (value: JsHeap.Value) =
            let n = numberOrZero value
            if n > 0L then n else 0L

        and ensureGlobalAliases () =
            let globalObj = JsHeap.globalThis()
            JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "window") globalObj |> ignore
            JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "self") globalObj |> ignore
            JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "globalThis") globalObj |> ignore
            JsHeap.setGlobal (JsHeap.nameLiteral "window") globalObj |> ignore
            JsHeap.setGlobal (JsHeap.nameLiteral "self") globalObj |> ignore
            JsHeap.setGlobal (JsHeap.nameLiteral "globalThis") globalObj |> ignore
            globalObj

        and publish (name: JsHeap.Name) (value: JsHeap.Value) =
            let globalObj = ensureGlobalAliases()
            JsHeap.defineOwnData globalObj name value |> ignore
            JsHeap.setGlobal name value |> ignore
            let win = JsHeap.get globalObj (JsHeap.nameLiteral "window")
            if usable win then JsHeap.defineOwnData win name value |> ignore
            value

        and buildTextChainLimited (textValue: JsHeap.Value) (maxLen: int64) =
            let text = JsHeap.toString textValue
            let builder = HostBuffer.beginBuilder()
            let rawLen = JsHeap.stringLength text
            let len = if rawLen > maxLen then maxLen else rawLen
            let mutable ok = 1L
            let mutable i = 0L
            while i < len && ok <> 0L do
                ok <- HostBuffer.writeBuilderCodeUnit builder (JsHeap.stringCharCodeAt text i)
                i <- i + 1L
            if ok = 0L then
                HostBuffer.abortBuilder builder |> ignore
                HostBuffer.none()
            else
                HostBuffer.commitBuilder builder

        and traceTimerCallbackRegistration (timerId: int64) (cb: JsHeap.Value) =
            if HostTimer.callbackDebugEnabled() <> 0L then
                let nameValue = JsHeap.get cb (JsHeap.nameLiteral "name")
                let nameText = if usable nameValue then JsHeap.toString nameValue else JsHeap.stringLiteral ""
                let nameChain =
                    if JsHeap.stringLength nameText > 0L then
                        buildTextChainLimited nameText 160L
                    else
                        buildTextChainLimited cb 240L
                HostTimer.callbackRegisterName timerId nameChain |> ignore
                HostTimer.callbackRegisterValue timerId cb |> ignore

        and makeTimerState () =
            JsObjectDef.defineDefault<TimerStateBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "callbacks") (JsHeap.newObject())
                JsObjectDef.data (JsHeap.nameLiteral "argLists") (JsHeap.newObject())
                JsObjectDef.data (JsHeap.nameLiteral "repeats") (JsHeap.newObject())
                JsObjectDef.data (JsHeap.nameLiteral "rafs") (JsHeap.newObject())
                JsObjectDef.data (JsHeap.nameLiteral "idles") (JsHeap.newObject())
                JsObjectDef.data (JsHeap.nameLiteral "delays") (JsHeap.newObject())
                JsObjectDef.data (JsHeap.nameLiteral "times") (JsHeap.newObject())
                JsObjectDef.data (JsHeap.nameLiteral "nextId") (JsHeap.int 1L)
            ]
            |> JsObjectDef.value

        and timerState () =
            let existing = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.browserTimerState
            if usable existing then existing
            else
                let state = makeTimerState()
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.browserTimerState state |> ignore
                state

        and callbacks () =
            JsHeap.get (timerState()) (JsHeap.nameLiteral "callbacks")

        and argLists () =
            JsHeap.get (timerState()) (JsHeap.nameLiteral "argLists")

        and repeats () =
            JsHeap.get (timerState()) (JsHeap.nameLiteral "repeats")

        and rafs () =
            JsHeap.get (timerState()) (JsHeap.nameLiteral "rafs")

        and idles () =
            JsHeap.get (timerState()) (JsHeap.nameLiteral "idles")

        and delays () =
            JsHeap.get (timerState()) (JsHeap.nameLiteral "delays")

        and times () =
            JsHeap.get (timerState()) (JsHeap.nameLiteral "times")

        and nextTimerId () =
            let state = timerState()
            let current = JsHeap.get state (JsHeap.nameLiteral "nextId")
            let allocatedTimerId = if JsHeap.kind current = JsHeap.ValueKind.number then JsHeap.intValue current else 1L
            let mutable next = allocatedTimerId + 1L
            if next <= 0L then next <- 1L
            JsHeap.set state (JsHeap.nameLiteral "nextId") (JsHeap.int next) |> ignore
            allocatedTimerId

        and putById (map: JsHeap.Value) (timerId: int64) (value: JsHeap.Value) =
            JsHeap.setByValue map (JsHeap.int timerId) value |> ignore

        and getById (map: JsHeap.Value) (timerId: int64) =
            JsHeap.getByValue map (JsHeap.int timerId)

        and argList5
            (arg0: JsHeap.Value)
            (arg1: JsHeap.Value)
            (arg2: JsHeap.Value)
            (arg3: JsHeap.Value)
            (arg4: JsHeap.Value)
            =
            let args = JsHeap.newArray 0L
            if hasTimerArg arg0 || hasTimerArg arg1 || hasTimerArg arg2 || hasTimerArg arg3 || hasTimerArg arg4 then
                JsHeap.arrayPush args arg0 |> ignore
            if hasTimerArg arg1 || hasTimerArg arg2 || hasTimerArg arg3 || hasTimerArg arg4 then
                JsHeap.arrayPush args arg1 |> ignore
            if hasTimerArg arg2 || hasTimerArg arg3 || hasTimerArg arg4 then
                JsHeap.arrayPush args arg2 |> ignore
            if hasTimerArg arg3 || hasTimerArg arg4 then
                JsHeap.arrayPush args arg3 |> ignore
            if hasTimerArg arg4 then
                JsHeap.arrayPush args arg4 |> ignore
            args

        and clearByNumericId (timerIdToClear: int64) =
            if timerIdToClear > 0L then
                putById (callbacks()) timerIdToClear (JsHeap.undefined())
                putById (argLists()) timerIdToClear (JsHeap.undefined())
                putById (times()) timerIdToClear (JsHeap.undefined())
                putById (repeats()) timerIdToClear (JsHeap.undefined())
                putById (rafs()) timerIdToClear (JsHeap.undefined())
                putById (idles()) timerIdToClear (JsHeap.undefined())
                putById (delays()) timerIdToClear (JsHeap.undefined())
                HostTimer.clearTimer timerIdToClear |> ignore
            JsHeap.undefined()

        and clearById (arrowThis: JsHeap.Value) (idValue: JsHeap.Value) =
            clearByNumericId (numberOrZero idValue)

        and schedule
            (cb: JsHeap.Value)
            (delayValue: JsHeap.Value)
            (repeat: bool)
            (raf: bool)
            (idle: bool)
            (args: JsHeap.Value)
            =
            if not (isFunction cb) then JsHeap.int 0L
            else
                let scheduledTimerId = nextTimerId()
                let ms = if raf || idle then 0L else delayMs delayValue
                let due = HostTimer.nowMs() + ms
                putById (callbacks()) scheduledTimerId cb
                putById (argLists()) scheduledTimerId args
                putById (repeats()) scheduledTimerId (JsHeap.bool repeat)
                putById (rafs()) scheduledTimerId (JsHeap.bool raf)
                putById (idles()) scheduledTimerId (JsHeap.bool idle)
                putById (delays()) scheduledTimerId (JsHeap.int ms)
                putById (times()) scheduledTimerId (JsHeap.int due)
                traceTimerCallbackRegistration scheduledTimerId cb
                let timerKind = if raf then 1L elif idle then 2L else 0L
                HostTimer.armTimer scheduledTimerId due timerKind |> ignore
                JsHeap.int scheduledTimerId

        and idleTimeRemaining (arrowThis: JsHeap.Value) =
            JsHeap.int 50L

        and idleDeadline () =
            JsObjectDef.defineDefault<IdleDeadlineBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "didTimeout") (JsHeap.bool false)
                JsObjectDef.method_ (JsHeap.nameLiteral "timeRemaining") idleTimeRemaining
            ]
            |> JsObjectDef.value

        and setTimeoutFn
            (arrowThis: JsHeap.Value)
            (cb: JsHeap.Value)
            (delayValue: JsHeap.Value)
            (arg0: JsHeap.Value)
            (arg1: JsHeap.Value)
            (arg2: JsHeap.Value)
            (arg3: JsHeap.Value)
            (arg4: JsHeap.Value)
            =
            schedule cb delayValue false false false (argList5 arg0 arg1 arg2 arg3 arg4)

        and setIntervalFn
            (arrowThis: JsHeap.Value)
            (cb: JsHeap.Value)
            (delayValue: JsHeap.Value)
            (arg0: JsHeap.Value)
            (arg1: JsHeap.Value)
            (arg2: JsHeap.Value)
            (arg3: JsHeap.Value)
            (arg4: JsHeap.Value)
            =
            schedule cb delayValue true false false (argList5 arg0 arg1 arg2 arg3 arg4)

        and requestAnimationFrameFn (arrowThis: JsHeap.Value) (cb: JsHeap.Value) =
            schedule cb (JsHeap.int 0L) false true false (JsHeap.newArray 0L)

        and requestIdleCallbackFn (arrowThis: JsHeap.Value) (cb: JsHeap.Value) (options: JsHeap.Value) =
            schedule cb (JsHeap.int 0L) false false true (JsHeap.newArray 0L)

        and queueMicrotaskFn (arrowThis: JsHeap.Value) (cb: JsHeap.Value) =
            if isFunction cb then
                HostTimer.enqueueMicrotask cb
            else
                JsHeap.undefined()

        and drainMicrotasksOnce () =
            HostTimer.microtaskCheckpoint()

        and drainMicrotasksUnlessHostAsyncReady () =
            if HostTimer.asyncReady() > 0L then 0L
            else drainMicrotasksOnce()

        and runFor (arrowThis: JsHeap.Value) (maxMsValue: JsHeap.Value) =
            let maxMs = numberOrZero maxMsValue
            if maxMs <= 0L then JsHeap.int 0L
            else
                let endTime = HostTimer.nowMs() + maxMs
                let maxTasks = 256L
                let mutable ran = 0L
                let mutable keepGoing = true

                let withinBudget () =
                    HostTimer.nowMs() < endTime

                while keepGoing && ran < maxTasks && withinBudget() do
                    let drainedBeforeTimers = drainMicrotasksOnce()
                    if drainedBeforeTimers > 0L then
                        ran <- ran + drainedBeforeTimers
                    if ran >= maxTasks || not (withinBudget()) then
                        keepGoing <- false
                    elif HostTimer.asyncReady() > 0L then
                        keepGoing <- false
                    else
                        let mutable didRun = false
                        let rafId = HostTimer.takeDueTimer 1L
                        if rafId > 0L then
                            let cb = getById (callbacks()) rafId
                            if isFunction cb then
                                let time = numberOrZero (getById (times()) rafId)
                                let wait = time - HostTimer.nowMs()
                                if wait <= 0L then
                                    let args = getById (argLists()) rafId
                                    let repeat = getById (repeats()) rafId = JsHeap.bool true
                                    let raf = getById (rafs()) rafId = JsHeap.bool true
                                    let idle = getById (idles()) rafId = JsHeap.bool true
                                    let timerKind = if raf then 1L elif idle then 2L else 0L
                                    let delay = numberOrZero (getById (delays()) rafId)
                                    if repeat then
                                        let due = HostTimer.nowMs() + delay
                                        putById (times()) rafId (JsHeap.int due)
                                        HostTimer.armTimer rafId due timerKind |> ignore
                                    else
                                        putById (callbacks()) rafId (JsHeap.undefined())
                                        putById (argLists()) rafId (JsHeap.undefined())
                                        putById (times()) rafId (JsHeap.undefined())
                                        putById (repeats()) rafId (JsHeap.undefined())
                                        putById (rafs()) rafId (JsHeap.undefined())
                                        putById (idles()) rafId (JsHeap.undefined())
                                        putById (delays()) rafId (JsHeap.undefined())
                                        HostTimer.clearTimer rafId |> ignore
                                    HostTimer.callbackEnter rafId timerKind |> ignore
                                    if raf then
                                        JsHeap.call1 cb (JsHeap.globalThis()) (JsHeap.int (HostTimer.nowMs())) |> ignore
                                    elif idle then
                                        JsHeap.call1 cb (JsHeap.globalThis()) (idleDeadline()) |> ignore
                                    else
                                        let len = if usable args then JsHeap.arrayLength args else 0L
                                        if len <= 0L then
                                            JsHeap.call0 cb (JsHeap.globalThis()) |> ignore
                                        elif len = 1L then
                                            JsHeap.call1 cb (JsHeap.globalThis()) (JsHeap.arrayGetIndex args 0L) |> ignore
                                        elif len = 2L then
                                            JsHeap.call2 cb (JsHeap.globalThis()) (JsHeap.arrayGetIndex args 0L) (JsHeap.arrayGetIndex args 1L) |> ignore
                                        elif len = 3L then
                                            JsHeap.call3 cb (JsHeap.globalThis()) (JsHeap.arrayGetIndex args 0L) (JsHeap.arrayGetIndex args 1L) (JsHeap.arrayGetIndex args 2L) |> ignore
                                        elif len = 4L then
                                            JsHeap.call4 cb (JsHeap.globalThis()) (JsHeap.arrayGetIndex args 0L) (JsHeap.arrayGetIndex args 1L) (JsHeap.arrayGetIndex args 2L) (JsHeap.arrayGetIndex args 3L) |> ignore
                                        else
                                            JsHeap.call5 cb (JsHeap.globalThis()) (JsHeap.arrayGetIndex args 0L) (JsHeap.arrayGetIndex args 1L) (JsHeap.arrayGetIndex args 2L) (JsHeap.arrayGetIndex args 3L) (JsHeap.arrayGetIndex args 4L) |> ignore
                                    HostTimer.callbackLeave rafId |> ignore
                                    let drainedMicrotasks = drainMicrotasksUnlessHostAsyncReady()
                                    if drainedMicrotasks > 0L then
                                        ran <- ran + drainedMicrotasks
                                    ran <- ran + 1L
                                    didRun <- true
                            else
                                putById (callbacks()) rafId (JsHeap.undefined())
                                putById (argLists()) rafId (JsHeap.undefined())
                                putById (times()) rafId (JsHeap.undefined())
                                putById (repeats()) rafId (JsHeap.undefined())
                                putById (rafs()) rafId (JsHeap.undefined())
                                putById (idles()) rafId (JsHeap.undefined())
                                putById (delays()) rafId (JsHeap.undefined())
                                HostTimer.clearTimer rafId |> ignore
                        if ran < maxTasks && withinBudget() && HostTimer.asyncReady() = 0L then
                            let anyId = HostTimer.takeDueTimer (0L - 1L)
                            if anyId > 0L then
                                let cb = getById (callbacks()) anyId
                                if isFunction cb then
                                    let time = numberOrZero (getById (times()) anyId)
                                    let wait = time - HostTimer.nowMs()
                                    if wait <= 0L then
                                        let args = getById (argLists()) anyId
                                        let repeat = getById (repeats()) anyId = JsHeap.bool true
                                        let raf = getById (rafs()) anyId = JsHeap.bool true
                                        let idle = getById (idles()) anyId = JsHeap.bool true
                                        let timerKind = if raf then 1L elif idle then 2L else 0L
                                        let delay = numberOrZero (getById (delays()) anyId)
                                        if repeat then
                                            let due = HostTimer.nowMs() + delay
                                            putById (times()) anyId (JsHeap.int due)
                                            HostTimer.armTimer anyId due timerKind |> ignore
                                        else
                                            putById (callbacks()) anyId (JsHeap.undefined())
                                            putById (argLists()) anyId (JsHeap.undefined())
                                            putById (times()) anyId (JsHeap.undefined())
                                            putById (repeats()) anyId (JsHeap.undefined())
                                            putById (rafs()) anyId (JsHeap.undefined())
                                            putById (idles()) anyId (JsHeap.undefined())
                                            putById (delays()) anyId (JsHeap.undefined())
                                            HostTimer.clearTimer anyId |> ignore
                                        HostTimer.callbackEnter anyId timerKind |> ignore
                                        if raf then
                                            JsHeap.call1 cb (JsHeap.globalThis()) (JsHeap.int (HostTimer.nowMs())) |> ignore
                                        elif idle then
                                            JsHeap.call1 cb (JsHeap.globalThis()) (idleDeadline()) |> ignore
                                        else
                                            let len = if usable args then JsHeap.arrayLength args else 0L
                                            if len <= 0L then
                                                JsHeap.call0 cb (JsHeap.globalThis()) |> ignore
                                            elif len = 1L then
                                                JsHeap.call1 cb (JsHeap.globalThis()) (JsHeap.arrayGetIndex args 0L) |> ignore
                                            elif len = 2L then
                                                JsHeap.call2 cb (JsHeap.globalThis()) (JsHeap.arrayGetIndex args 0L) (JsHeap.arrayGetIndex args 1L) |> ignore
                                            elif len = 3L then
                                                JsHeap.call3 cb (JsHeap.globalThis()) (JsHeap.arrayGetIndex args 0L) (JsHeap.arrayGetIndex args 1L) (JsHeap.arrayGetIndex args 2L) |> ignore
                                            elif len = 4L then
                                                JsHeap.call4 cb (JsHeap.globalThis()) (JsHeap.arrayGetIndex args 0L) (JsHeap.arrayGetIndex args 1L) (JsHeap.arrayGetIndex args 2L) (JsHeap.arrayGetIndex args 3L) |> ignore
                                            else
                                                JsHeap.call5 cb (JsHeap.globalThis()) (JsHeap.arrayGetIndex args 0L) (JsHeap.arrayGetIndex args 1L) (JsHeap.arrayGetIndex args 2L) (JsHeap.arrayGetIndex args 3L) (JsHeap.arrayGetIndex args 4L) |> ignore
                                        HostTimer.callbackLeave anyId |> ignore
                                        let drainedMicrotasks = drainMicrotasksUnlessHostAsyncReady()
                                        if drainedMicrotasks > 0L then
                                            ran <- ran + drainedMicrotasks
                                        ran <- ran + 1L
                                        didRun <- true
                                else
                                    putById (callbacks()) anyId (JsHeap.undefined())
                                    putById (argLists()) anyId (JsHeap.undefined())
                                    putById (times()) anyId (JsHeap.undefined())
                                    putById (repeats()) anyId (JsHeap.undefined())
                                    putById (rafs()) anyId (JsHeap.undefined())
                                    putById (idles()) anyId (JsHeap.undefined())
                                    putById (delays()) anyId (JsHeap.undefined())
                                    HostTimer.clearTimer anyId |> ignore

                        if ran >= maxTasks || not (withinBudget()) then
                            keepGoing <- false
                        elif didRun then
                            if HostTimer.asyncReady() > 0L then
                                keepGoing <- false
                            elif not (withinBudget()) then
                                keepGoing <- false
                        else
                            let drainedAfterScan = drainMicrotasksOnce()
                            if drainedAfterScan > 0L then
                                ran <- ran + drainedAfterScan
                            else
                                keepGoing <- false
                JsHeap.int ran

        ensureGlobalAliases() |> ignore
        timerState() |> ignore
        publish (JsHeap.nameLiteral "queueMicrotask") (JsHeap.functionValue queueMicrotaskFn (JsHeap.nameLiteral "queueMicrotask")) |> ignore
        publish (JsHeap.nameLiteral "setTimeout") (JsHeap.functionValue setTimeoutFn (JsHeap.nameLiteral "setTimeout")) |> ignore
        publish (JsHeap.nameLiteral "clearTimeout") (JsHeap.functionValue clearById (JsHeap.nameLiteral "clearTimeout")) |> ignore
        publish (JsHeap.nameLiteral "setInterval") (JsHeap.functionValue setIntervalFn (JsHeap.nameLiteral "setInterval")) |> ignore
        publish (JsHeap.nameLiteral "clearInterval") (JsHeap.functionValue clearById (JsHeap.nameLiteral "clearInterval")) |> ignore
        publish (JsHeap.nameLiteral "requestAnimationFrame") (JsHeap.functionValue requestAnimationFrameFn (JsHeap.nameLiteral "requestAnimationFrame")) |> ignore
        publish (JsHeap.nameLiteral "cancelAnimationFrame") (JsHeap.functionValue clearById (JsHeap.nameLiteral "cancelAnimationFrame")) |> ignore
        publish (JsHeap.nameLiteral "requestIdleCallback") (JsHeap.functionValue requestIdleCallbackFn (JsHeap.nameLiteral "requestIdleCallback")) |> ignore
        publish (JsHeap.nameLiteral "cancelIdleCallback") (JsHeap.functionValue clearById (JsHeap.nameLiteral "cancelIdleCallback")) |> ignore
        HostTimer.setRunForCallback (JsHeap.functionValue runFor (JsHeap.nameLiteral "browserRuntimeRunFor")) |> ignore
        JsHeap.undefined()
    @>

let timerTickQuotation : Expr<JsHeap.Value> =
    <@
        let runFor = HostTimer.runForCallback()
        if JsHeap.kind runFor = JsHeap.ValueKind.function_ then
            // Frame/control pumps call this repeatedly; do not sleep for future timers here.
            JsHeap.call1 runFor (JsHeap.undefined()) (JsHeap.int (HostTimer.eventLoopBudgetMs()))
        else
            JsHeap.int 0L
    @>
