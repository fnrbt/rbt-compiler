/// GC-mode QuoteLang browser timer surface.
///
/// This owns setTimeout/setInterval/requestAnimationFrame/requestIdleCallback
/// state inside the JIT heap. Managed code only provides primitive `now` and
/// `wait` operations and never stores or invokes timer callbacks.
module Js.QuoteLang.BrowserTimerRuntime

open Microsoft.FSharp.Quotations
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
            let globalObj = ensureGlobalAliases()
            let existing = JsHeap.hiddenGet globalObj JsHeap.HiddenSlot.browserTimerState
            if usable existing then existing
            else
                let state = makeTimerState()
                JsHeap.hiddenSet globalObj JsHeap.HiddenSlot.browserTimerState state |> ignore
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
            let id = if JsHeap.kind current = JsHeap.ValueKind.number then JsHeap.intValue current else 1L
            let mutable next = id + 1L
            if next <= 0L then next <- 1L
            JsHeap.set state (JsHeap.nameLiteral "nextId") (JsHeap.int next) |> ignore
            id

        and putById (map: JsHeap.Value) (id: int64) (value: JsHeap.Value) =
            JsHeap.setByValue map (JsHeap.int id) value |> ignore

        and getById (map: JsHeap.Value) (id: int64) =
            JsHeap.getByValue map (JsHeap.int id)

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

        and clearByNumericId (id: int64) =
            if id > 0L then
                putById (callbacks()) id (JsHeap.undefined())
                putById (argLists()) id (JsHeap.undefined())
                putById (times()) id (JsHeap.undefined())
                putById (repeats()) id (JsHeap.undefined())
                putById (rafs()) id (JsHeap.undefined())
                putById (idles()) id (JsHeap.undefined())
                putById (delays()) id (JsHeap.undefined())
                HostTimer.clearTimer id |> ignore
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
                let id = nextTimerId()
                let ms = if raf || idle then 0L else delayMs delayValue
                let due = HostTimer.nowMs() + ms
                putById (callbacks()) id cb
                putById (argLists()) id args
                putById (repeats()) id (JsHeap.bool repeat)
                putById (rafs()) id (JsHeap.bool raf)
                putById (idles()) id (JsHeap.bool idle)
                putById (delays()) id (JsHeap.int ms)
                putById (times()) id (JsHeap.int due)
                HostTimer.armTimer id due |> ignore
                JsHeap.int id

        and idleTimeRemaining (arrowThis: JsHeap.Value) =
            JsHeap.int 50L

        and idleDeadline () =
            JsObjectDef.defineDefault<IdleDeadlineBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "didTimeout") (JsHeap.bool false)
                JsObjectDef.method_ (JsHeap.nameLiteral "timeRemaining") idleTimeRemaining
            ]
            |> JsObjectDef.value

        and callRecord (id: int64) =
            let cb = getById (callbacks()) id
            if isFunction cb then
                let args = getById (argLists()) id
                let repeat = getById (repeats()) id = JsHeap.bool true
                let raf = getById (rafs()) id = JsHeap.bool true
                let idle = getById (idles()) id = JsHeap.bool true
                let delay = numberOrZero (getById (delays()) id)
                if repeat then
                    let due = HostTimer.nowMs() + delay
                    putById (times()) id (JsHeap.int due)
                    HostTimer.armTimer id due |> ignore
                else
                    clearByNumericId id |> ignore
                if raf then
                    JsHeap.call1 cb (JsHeap.undefined()) (JsHeap.int (HostTimer.nowMs()))
                elif idle then
                    JsHeap.call1 cb (JsHeap.undefined()) (idleDeadline())
                else
                    let len = if usable args then JsHeap.arrayLength args else 0L
                    if len <= 0L then
                        JsHeap.call0 cb (JsHeap.undefined())
                    elif len = 1L then
                        JsHeap.call1 cb (JsHeap.undefined()) (JsHeap.arrayGetIndex args 0L)
                    elif len = 2L then
                        JsHeap.call2 cb (JsHeap.undefined()) (JsHeap.arrayGetIndex args 0L) (JsHeap.arrayGetIndex args 1L)
                    elif len = 3L then
                        JsHeap.call3 cb (JsHeap.undefined()) (JsHeap.arrayGetIndex args 0L) (JsHeap.arrayGetIndex args 1L) (JsHeap.arrayGetIndex args 2L)
                    elif len = 4L then
                        JsHeap.call4 cb (JsHeap.undefined()) (JsHeap.arrayGetIndex args 0L) (JsHeap.arrayGetIndex args 1L) (JsHeap.arrayGetIndex args 2L) (JsHeap.arrayGetIndex args 3L)
                    else
                        JsHeap.call5 cb (JsHeap.undefined()) (JsHeap.arrayGetIndex args 0L) (JsHeap.arrayGetIndex args 1L) (JsHeap.arrayGetIndex args 2L) (JsHeap.arrayGetIndex args 3L) (JsHeap.arrayGetIndex args 4L)
            else
                JsHeap.undefined()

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

        and runFor (arrowThis: JsHeap.Value) (maxMsValue: JsHeap.Value) =
            let maxMs = numberOrZero maxMsValue
            let endTime = HostTimer.nowMs() + maxMs
            let maxTasks = 1024L
            let mutable ran = 0L
            let mutable keepGoing = true
            while keepGoing && ran < maxTasks do
                let drainedBeforeTimers = drainMicrotasksOnce()
                if drainedBeforeTimers > 0L then
                    ran <- ran + drainedBeforeTimers
                if ran >= maxTasks then
                    keepGoing <- false
                else
                    let now = HostTimer.nowMs()
                    let nextIdValue = JsHeap.get (timerState()) (JsHeap.nameLiteral "nextId")
                    let nextId = if JsHeap.kind nextIdValue = JsHeap.ValueKind.number then JsHeap.intValue nextIdValue else 1L
                    let mutable nextDelay = -1L
                    let mutable didRun = false
                    let mutable id = 1L
                    while id < nextId && ran < maxTasks do
                        let cb = getById (callbacks()) id
                        if isFunction cb then
                            let time = numberOrZero (getById (times()) id)
                            let wait = time - now
                            if wait <= 0L then
                                callRecord id |> ignore
                                let drainedMicrotasks = drainMicrotasksOnce()
                                if drainedMicrotasks > 0L then
                                    ran <- ran + drainedMicrotasks
                                ran <- ran + 1L
                                didRun <- true
                            elif nextDelay < 0L || wait < nextDelay then
                                nextDelay <- wait
                        id <- id + 1L
                    if ran >= maxTasks then
                        keepGoing <- false
                    elif didRun then
                        if HostTimer.nowMs() >= endTime then
                            keepGoing <- false
                    else
                        let drainedAfterScan = drainMicrotasksOnce()
                        if drainedAfterScan > 0L then
                            ran <- ran + drainedAfterScan
                        else
                            let now2 = HostTimer.nowMs()
                            if now2 >= endTime || nextDelay < 0L then
                                keepGoing <- false
                            else
                                let mutable waitFor = nextDelay
                                let remaining = endTime - now2
                                if waitFor > remaining then waitFor <- remaining
                                if waitFor > 0L then
                                    HostTimer.waitMs waitFor |> ignore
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
        publish (JsHeap.nameLiteral "__browserRuntimeRunFor") (JsHeap.functionValue runFor (JsHeap.nameLiteral "__browserRuntimeRunFor"))
    @>

let timerTickQuotation : Expr<JsHeap.Value> =
    <@
        let runFor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "__browserRuntimeRunFor")
        if JsHeap.kind runFor = JsHeap.ValueKind.function_ then
            // Frame/control pumps call this repeatedly; do not sleep for future timers here.
            JsHeap.call1 runFor (JsHeap.undefined()) (JsHeap.int 0L)
        else
            JsHeap.int 0L
    @>
