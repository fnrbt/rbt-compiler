/// GC-mode QuoteLang browser timer surface.
///
/// This owns setTimeout/setInterval/requestAnimationFrame/requestIdleCallback
/// state, including deadline selection, inside the JIT heap. Managed code
/// supplies the clock and receives only scalar wakeup hints.
module Js.QuoteLang.BrowserTimerRuntime

open Microsoft.FSharp.Quotations
module HostBuffer = Js.QuoteLang.HostBuffer
module HostTimer = Js.QuoteLang.HostTimer
module JsHeap = Js.QuoteLang.JsHeap
module JsObjectDef = Js.QuoteLang.JsObjectDef
module Float = Js.QuoteLang.Float

type TimerStateBrand = TimerStateBrand
type IdleDeadlineBrand = IdleDeadlineBrand

/// The clock is fixed when this installer quotation is constructed. Production
/// uses the host monotonic clock; fixture quotations can supply an explicit
/// clock without branching in the installed event loop.
let timerGlobalsWithClockQuotation (clockExpr: Expr<int64>) : Expr<JsHeap.Value> =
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

        and milliseconds (value: JsHeap.Value) =
            if JsHeap.kind value = JsHeap.ValueKind.number then Float.toInt (JsHeap.float64Bits value) else 0L

        and millisecondsValue (value: int64) =
            JsHeap.numberFromFloat64Bits (Float.fromInt value)

        and delayMs (value: JsHeap.Value) =
            let n = milliseconds value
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

        and idMap () =
            JsHeap.newObjectWithPrototype (JsHeap.null_())

        and makeTimerState () =
            JsObjectDef.defineDefault<TimerStateBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "callbacks") (idMap())
                JsObjectDef.data (JsHeap.nameLiteral "argLists") (idMap())
                JsObjectDef.data (JsHeap.nameLiteral "repeats") (idMap())
                JsObjectDef.data (JsHeap.nameLiteral "rafs") (idMap())
                JsObjectDef.data (JsHeap.nameLiteral "idles") (idMap())
                JsObjectDef.data (JsHeap.nameLiteral "delays") (idMap())
                JsObjectDef.data (JsHeap.nameLiteral "times") (idMap())
                JsObjectDef.data (JsHeap.nameLiteral "kinds") (idMap())
                JsObjectDef.data (JsHeap.nameLiteral "activeIds") (JsHeap.newArray 0L)
                JsObjectDef.data (JsHeap.nameLiteral "slots") (idMap())
                JsObjectDef.data (JsHeap.nameLiteral "count") (JsHeap.int 0L)
                JsObjectDef.data (JsHeap.nameLiteral "minAny") (JsHeap.int -1L)
                JsObjectDef.data (JsHeap.nameLiteral "minBrowserTask") (JsHeap.int -1L)
                JsObjectDef.data (JsHeap.nameLiteral "cursor") (JsHeap.int 0L)
                JsObjectDef.data (JsHeap.nameLiteral "preferNonRaf") (JsHeap.bool false)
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

        and kinds () =
            JsHeap.get (timerState()) (JsHeap.nameLiteral "kinds")

        and activeIds () =
            JsHeap.get (timerState()) (JsHeap.nameLiteral "activeIds")

        and slots () =
            JsHeap.get (timerState()) (JsHeap.nameLiteral "slots")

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

        and stateNumber (name: JsHeap.Name) =
            numberOrZero (JsHeap.get (timerState()) name)

        and setStateNumber (name: JsHeap.Name) (number: int64) =
            JsHeap.set (timerState()) name (JsHeap.int number) |> ignore

        and stateTime (name: JsHeap.Name) =
            milliseconds (JsHeap.get (timerState()) name)

        and setStateTime (name: JsHeap.Name) (time: int64) =
            JsHeap.set (timerState()) name (millisecondsValue time) |> ignore

        and publishHints () =
            let count = stateNumber (JsHeap.nameLiteral "count")
            let anyDeadline = if count = 0L then -1L else stateTime (JsHeap.nameLiteral "minAny")
            let browserDeadline = if count = 0L then -1L else stateTime (JsHeap.nameLiteral "minBrowserTask")
            HostTimer.publishTimerHints count anyDeadline browserDeadline |> ignore

        and rescanMinima () =
            let ids = activeIds()
            let count = stateNumber (JsHeap.nameLiteral "count")
            let mutable anyDeadline = -1L
            let mutable browserDeadline = -1L
            let mutable i = 0L
            while i < count do
                let id = JsHeap.intValue (JsHeap.arrayGetIndex ids i)
                let deadline = milliseconds (getById (times()) id)
                if anyDeadline < 0L || deadline < anyDeadline then anyDeadline <- deadline
                if numberOrZero (getById (kinds()) id) = 3L &&
                   (browserDeadline < 0L || deadline < browserDeadline) then
                    browserDeadline <- deadline
                i <- i + 1L
            setStateTime (JsHeap.nameLiteral "minAny") anyDeadline
            setStateTime (JsHeap.nameLiteral "minBrowserTask") browserDeadline

        and addActiveTimer (id: int64) (deadline: int64) (kind: int64) =
            let count = stateNumber (JsHeap.nameLiteral "count")
            let ids = activeIds()
            JsHeap.arrayPush ids (JsHeap.int id) |> ignore
            putById (slots()) id (JsHeap.int count)
            putById (times()) id (millisecondsValue deadline)
            putById (kinds()) id (JsHeap.int kind)
            setStateNumber (JsHeap.nameLiteral "count") (count + 1L)
            let anyDeadline = stateTime (JsHeap.nameLiteral "minAny")
            if anyDeadline < 0L || deadline < anyDeadline then
                setStateTime (JsHeap.nameLiteral "minAny") deadline
            let browserDeadline = stateTime (JsHeap.nameLiteral "minBrowserTask")
            if kind = 3L && (browserDeadline < 0L || deadline < browserDeadline) then
                setStateTime (JsHeap.nameLiteral "minBrowserTask") deadline
            publishHints()

        and updateActiveTimer (id: int64) (deadline: int64) (kind: int64) =
            if not (isUndefined (getById (slots()) id)) then
                let oldDeadline = milliseconds (getById (times()) id)
                let oldKind = numberOrZero (getById (kinds()) id)
                let oldAny = stateTime (JsHeap.nameLiteral "minAny")
                let oldBrowser = stateTime (JsHeap.nameLiteral "minBrowserTask")
                putById (times()) id (millisecondsValue deadline)
                putById (kinds()) id (JsHeap.int kind)
                if (oldDeadline = oldAny && deadline > oldDeadline) ||
                   (oldKind = 3L && oldDeadline = oldBrowser &&
                    (kind <> 3L || deadline > oldDeadline)) then
                    rescanMinima()
                else
                    if oldAny < 0L || deadline < oldAny then
                        setStateTime (JsHeap.nameLiteral "minAny") deadline
                    if kind = 3L && (oldBrowser < 0L || deadline < oldBrowser) then
                        setStateTime (JsHeap.nameLiteral "minBrowserTask") deadline
                publishHints()

        and removeActiveTimer (id: int64) =
            let slotValue = getById (slots()) id
            if not (isUndefined slotValue) then
                let slot = JsHeap.intValue slotValue
                let count = stateNumber (JsHeap.nameLiteral "count")
                let lastSlot = count - 1L
                let ids = activeIds()
                let deadline = milliseconds (getById (times()) id)
                let kind = numberOrZero (getById (kinds()) id)
                if slot <> lastSlot then
                    let movedId = JsHeap.intValue (JsHeap.arrayGetIndex ids lastSlot)
                    JsHeap.arraySet ids slot (JsHeap.int movedId) |> ignore
                    putById (slots()) movedId (JsHeap.int slot)
                JsHeap.set ids (JsHeap.nameLiteral "length") (JsHeap.int lastSlot) |> ignore
                putById (slots()) id (JsHeap.undefined())
                putById (kinds()) id (JsHeap.undefined())
                setStateNumber (JsHeap.nameLiteral "count") lastSlot
                if lastSlot = 0L then
                    setStateTime (JsHeap.nameLiteral "minAny") -1L
                    setStateTime (JsHeap.nameLiteral "minBrowserTask") -1L
                elif deadline = stateTime (JsHeap.nameLiteral "minAny") ||
                     (kind = 3L && deadline = stateTime (JsHeap.nameLiteral "minBrowserTask")) then
                    rescanMinima()
                publishHints()

        and selectDueTimer (preferredKind: int64) (now: int64) =
            // -1 accepts any task; -2 accepts all task sources except rAF.
            let minDeadline =
                if preferredKind = 3L then stateTime (JsHeap.nameLiteral "minBrowserTask")
                else stateTime (JsHeap.nameLiteral "minAny")
            if minDeadline < 0L || minDeadline > now then
                0L
            else
                let ids = activeIds()
                let count = stateNumber (JsHeap.nameLiteral "count")
                let cursor = stateNumber (JsHeap.nameLiteral "cursor")
                let mutable earliest = -1L
                let mutable firstId = 0L
                let mutable afterCursor = 0L
                let mutable i = 0L
                while i < count do
                    let id = JsHeap.intValue (JsHeap.arrayGetIndex ids i)
                    let deadline = milliseconds (getById (times()) id)
                    if deadline <= now &&
                       (preferredKind = -1L ||
                        (let kind = numberOrZero (getById (kinds()) id)
                         if preferredKind = -2L then kind <> 1L else kind = preferredKind)) then
                        if earliest < 0L || deadline < earliest then
                            earliest <- deadline
                            firstId <- id
                            afterCursor <- if id > cursor then id else 0L
                        elif deadline = earliest then
                            if id < firstId then firstId <- id
                            if id > cursor && (afterCursor = 0L || id < afterCursor) then
                                afterCursor <- id
                    i <- i + 1L
                let selected = if afterCursor > 0L then afterCursor else firstId
                if selected > 0L then setStateNumber (JsHeap.nameLiteral "cursor") selected
                selected

        and markBrowserTask (arrowThis: JsHeap.Value) (idValue: JsHeap.Value) =
            let id = numberOrZero idValue
            if id > 0L then updateActiveTimer id (%clockExpr) 3L
            JsHeap.undefined()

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
                removeActiveTimer timerIdToClear
                putById (callbacks()) timerIdToClear (JsHeap.undefined())
                putById (argLists()) timerIdToClear (JsHeap.undefined())
                putById (times()) timerIdToClear (JsHeap.undefined())
                putById (repeats()) timerIdToClear (JsHeap.undefined())
                putById (rafs()) timerIdToClear (JsHeap.undefined())
                putById (idles()) timerIdToClear (JsHeap.undefined())
                putById (delays()) timerIdToClear (JsHeap.undefined())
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
                let due = (%clockExpr) + ms
                putById (callbacks()) scheduledTimerId cb
                putById (argLists()) scheduledTimerId args
                putById (repeats()) scheduledTimerId (JsHeap.bool repeat)
                putById (rafs()) scheduledTimerId (JsHeap.bool raf)
                putById (idles()) scheduledTimerId (JsHeap.bool idle)
                putById (delays()) scheduledTimerId (millisecondsValue ms)
                traceTimerCallbackRegistration scheduledTimerId cb
                let timerKind = if raf then 1L elif idle then 2L else 0L
                addActiveTimer scheduledTimerId due timerKind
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

        and clearTimerEntry (timerIdToClear: int64) =
            clearByNumericId timerIdToClear |> ignore

        and appendDeferredCallbackMicrotasks (head: JsHeap.Value) (tail: JsHeap.Value) =
            let empty = HostTimer.microtaskEmpty()
            let deferredHead = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.nativeMicrotaskDeferredHead
            if deferredHead = empty then
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.nativeMicrotaskDeferredHead head |> ignore
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.nativeMicrotaskDeferredTail tail |> ignore
            else
                let deferredTail = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.nativeMicrotaskDeferredTail
                JsHeap.arraySet deferredTail 2L head |> ignore
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.nativeMicrotaskDeferredTail tail |> ignore

        and deferCallbackMicrotasks (headAtEnter: JsHeap.Value) (tailAtEnter: JsHeap.Value) =
            let empty = HostTimer.microtaskEmpty()
            let currentHead = HostTimer.microtaskHead()
            let currentTail = HostTimer.microtaskTail()
            if currentHead <> empty && currentTail <> empty then
                if headAtEnter = empty then
                    HostTimer.setMicrotaskHead empty
                    HostTimer.setMicrotaskTail empty
                    appendDeferredCallbackMicrotasks currentHead currentTail
                elif currentHead = headAtEnter && tailAtEnter <> empty then
                    let appendedHead = JsHeap.arrayGetIndex tailAtEnter 2L
                    if appendedHead <> empty then
                        JsHeap.arraySet tailAtEnter 2L empty |> ignore
                        HostTimer.setMicrotaskHead headAtEnter
                        HostTimer.setMicrotaskTail tailAtEnter
                        appendDeferredCallbackMicrotasks appendedHead currentTail

        and leaveTimerCallback (id: int64) (vmTurn: bool)
                               (headAtEnter: JsHeap.Value) (tailAtEnter: JsHeap.Value) =
            HostTimer.callbackLeave id |> ignore
            if vmTurn && HostTimer.vmYieldActive() > 0L then
                deferCallbackMicrotasks headAtEnter tailAtEnter

        and runDueTimer (timerId: int64) =
            let cb = getById (callbacks()) timerId
            if isFunction cb then
                let time = milliseconds (getById (times()) timerId)
                let wait = time - (%clockExpr)
                if wait <= 0L then
                    let args = getById (argLists()) timerId
                    let repeat = getById (repeats()) timerId = JsHeap.bool true
                    let raf = getById (rafs()) timerId = JsHeap.bool true
                    let idle = getById (idles()) timerId = JsHeap.bool true
                    let timerKind = numberOrZero (getById (kinds()) timerId)
                    let delay = milliseconds (getById (delays()) timerId)
                    if repeat then
                        let due = (%clockExpr) + delay
                        updateActiveTimer timerId due timerKind
                    else
                        clearTimerEntry timerId
                    let vmTurn = JsHeap.get (timerState()) (JsHeap.nameLiteral "__vmTurn") = JsHeap.bool true
                    let headAtEnter =
                        if vmTurn then HostTimer.microtaskHead() else HostTimer.microtaskEmpty()
                    let tailAtEnter =
                        if vmTurn then HostTimer.microtaskTail() else HostTimer.microtaskEmpty()
                    HostTimer.callbackEnter timerId timerKind |> ignore
                    if raf then
                        JsHeap.call1Protected cb (JsHeap.globalThis()) (millisecondsValue (%clockExpr)) |> ignore
                    elif idle then
                        JsHeap.call1Protected cb (JsHeap.globalThis()) (idleDeadline()) |> ignore
                    else
                        let len = if usable args then JsHeap.arrayLength args else 0L
                        if len <= 0L then
                            JsHeap.call0Protected cb (JsHeap.globalThis()) |> ignore
                        elif len = 1L then
                            JsHeap.call1Protected cb (JsHeap.globalThis()) (JsHeap.arrayGetIndex args 0L) |> ignore
                        elif len = 2L then
                            JsHeap.call2Protected cb (JsHeap.globalThis()) (JsHeap.arrayGetIndex args 0L) (JsHeap.arrayGetIndex args 1L) |> ignore
                        elif len = 3L then
                            JsHeap.call3Protected cb (JsHeap.globalThis()) (JsHeap.arrayGetIndex args 0L) (JsHeap.arrayGetIndex args 1L) (JsHeap.arrayGetIndex args 2L) |> ignore
                        elif len = 4L then
                            JsHeap.call4Protected cb (JsHeap.globalThis()) (JsHeap.arrayGetIndex args 0L) (JsHeap.arrayGetIndex args 1L) (JsHeap.arrayGetIndex args 2L) (JsHeap.arrayGetIndex args 3L) |> ignore
                        else
                            JsHeap.call5Protected cb (JsHeap.globalThis()) (JsHeap.arrayGetIndex args 0L) (JsHeap.arrayGetIndex args 1L) (JsHeap.arrayGetIndex args 2L) (JsHeap.arrayGetIndex args 3L) (JsHeap.arrayGetIndex args 4L) |> ignore
                    if JsHeap.hasException() then
                        // The host edge may safepoint; keep the original thrown
                        // value in this world's traced state until after leave.
                        let state = timerState()
                        let errorName = JsHeap.nameLiteral "pendingCallbackError"
                        JsHeap.set state errorName (JsHeap.takeException()) |> ignore
                        leaveTimerCallback timerId vmTurn headAtEnter tailAtEnter
                        let error = JsHeap.get state errorName
                        JsHeap.set state errorName (JsHeap.undefined()) |> ignore
                        JsHeap.throwValue error |> ignore
                    else
                        leaveTimerCallback timerId vmTurn headAtEnter tailAtEnter
                    1L + drainMicrotasksUnlessHostAsyncReady()
                else
                    0L
            else
                clearTimerEntry timerId
                0L

        and runFor (arrowThis: JsHeap.Value) (maxMsValue: JsHeap.Value) (preferredKindValue: JsHeap.Value) =
            let maxMs = numberOrZero maxMsValue
            if maxMs <= 0L then JsHeap.int 0L
            else
                let endTime = (%clockExpr) + maxMs
                let maxTasks = 256L
                let mutable ran = 0L
                let mutable keepGoing = true
                let preferredKind =
                    if JsHeap.kind preferredKindValue = JsHeap.ValueKind.number then
                        numberOrZero preferredKindValue
                    else
                        -1L
                let vmTurn = JsHeap.get (timerState()) (JsHeap.nameLiteral "__vmTurn") = JsHeap.bool true
                let navigationPending () = vmTurn && HostTimer.vmHasNavigation() <> 0L

                let withinBudget () =
                    (%clockExpr) < endTime

                while keepGoing && ran < maxTasks && withinBudget() && not (navigationPending()) do
                    let drainedBeforeTimers = drainMicrotasksOnce()
                    if drainedBeforeTimers > 0L then
                        ran <- ran + drainedBeforeTimers
                    if ran >= maxTasks || not (withinBudget()) || navigationPending() then
                        keepGoing <- false
                    elif preferredKind < 0L && HostTimer.asyncReady() > 0L then
                        keepGoing <- false
                    else
                        let now = (%clockExpr)
                        let id =
                            if preferredKind >= 0L then selectDueTimer preferredKind now
                            else
                                // Alternate the first opportunity across turns too: a single
                                // callback can consume the entire turn, in either task source.
                                let nonRafFirst =
                                    JsHeap.get (timerState()) (JsHeap.nameLiteral "preferNonRaf") = JsHeap.bool true
                                let first = selectDueTimer (if nonRafFirst then -2L else 1L) now
                                if first > 0L then first else selectDueTimer -1L now
                        let ranNow =
                            if id <= 0L then 0L
                            else
                                if preferredKind < 0L then
                                    let ranRaf = numberOrZero (getById (kinds()) id) = 1L
                                    JsHeap.set (timerState()) (JsHeap.nameLiteral "preferNonRaf") (JsHeap.bool ranRaf) |> ignore
                                runDueTimer id
                        ran <- ran + ranNow
                        let didRun = ranNow > 0L

                        if ran >= maxTasks || not (withinBudget()) then
                            keepGoing <- false
                        elif didRun then
                            if preferredKind < 0L && HostTimer.asyncReady() > 0L then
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
        JsHeap.set (timerState()) (JsHeap.nameLiteral "markBrowserTask")
            (JsHeap.functionValue markBrowserTask (JsHeap.nameLiteral "markBrowserTask")) |> ignore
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

let timerGlobalsQuotation : Expr<JsHeap.Value> =
    timerGlobalsWithClockQuotation <@ HostTimer.nowMs() @>

let timerTickQuotation : Expr<JsHeap.Value> =
    <@
        let runFor = HostTimer.runForCallback()
        if JsHeap.kind runFor = JsHeap.ValueKind.function_ then
            // Frame/control pumps call this repeatedly; do not sleep for future timers here.
            JsHeap.call2 runFor (JsHeap.undefined()) (JsHeap.int (HostTimer.eventLoopBudgetMs())) (JsHeap.undefined())
        else
            JsHeap.int 0L
    @>

let timerBrowserTaskTickQuotation : Expr<JsHeap.Value> =
    <@
        let runFor = HostTimer.runForCallback()
        if JsHeap.kind runFor = JsHeap.ValueKind.function_ then
            JsHeap.call2 runFor (JsHeap.undefined()) (JsHeap.int (HostTimer.eventLoopBudgetMs())) (JsHeap.int 3L)
        else
            JsHeap.int 0L
    @>
