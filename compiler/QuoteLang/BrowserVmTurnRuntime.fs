/// VM-owned event turn. Managed primitives only transport event bytes and clock hints.
module Js.QuoteLang.BrowserVmTurnRuntime

open Microsoft.FSharp.Quotations

module JsHeap = Js.QuoteLang.JsHeap
module HostTimer = Js.QuoteLang.HostTimer

let private turnQuotation
    (dispatchExpr: Expr<JsHeap.Value>)
    (deferExpr: Expr<JsHeap.Value>)
    (restoreExpr: Expr<JsHeap.Value>) : Expr<JsHeap.Value> =
    <@
        let dispatch (_receiver: JsHeap.Value) = (%dispatchExpr)
        let deferReactions () = (%deferExpr)
        let restoreReactions () = (%restoreExpr)
        let dispatchFn = JsHeap.functionValue dispatch (JsHeap.nameLiteral "BrowserVm.dispatchEvent")
        let empty = HostTimer.microtaskEmpty()
        let restoreDeferred () =
            let head = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.nativeMicrotaskDeferredHead
            let tail = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.nativeMicrotaskDeferredTail
            if head <> empty && tail <> empty then
                restoreReactions() |> ignore
                let currentHead = HostTimer.microtaskHead()
                let currentTail = HostTimer.microtaskTail()
                if currentHead = empty || currentTail = empty then
                    HostTimer.setMicrotaskHead head
                    HostTimer.setMicrotaskTail tail
                else
                    JsHeap.arraySet currentTail 2L head |> ignore
                    HostTimer.setMicrotaskTail tail
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.nativeMicrotaskDeferredHead empty |> ignore
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.nativeMicrotaskDeferredTail empty |> ignore
        // A task's exception for the host's diagnostics: the same console-buffer line as an
        // uncaught script error (ThinDomRuntime noteUncaught), with no script URL.
        let noteUncaught (error: JsHeap.Value) =
            let shown =
                if JsHeap.kind error <> JsHeap.ValueKind.object then error
                else
                    let message = JsHeap.getByStringInvokingAccessors error (JsHeap.stringLiteral "message")
                    if JsHeap.hasException() then
                        JsHeap.takeException() |> ignore
                        error
                    elif JsHeap.kind message <> JsHeap.ValueKind.string then error
                    else
                        let name = JsHeap.getByStringInvokingAccessors error (JsHeap.stringLiteral "name")
                        if JsHeap.hasException() then JsHeap.takeException() |> ignore
                        let label = if JsHeap.kind name = JsHeap.ValueKind.string then name else JsHeap.stringLiteral "Error"
                        if JsHeap.stringLength message = 0L then label
                        else JsHeap.concat (JsHeap.concat label (JsHeap.stringLiteral ": ")) message
            JsHeap.consoleLogValue (JsHeap.stringLiteral "\u0001uncaught \u0001") |> ignore
            JsHeap.consoleLogValue shown |> ignore
            JsHeap.consoleLogNewline() |> ignore
            // Its stack, as ThinDomRuntime noteUncaughtWith writes it.
            if JsHeap.kind error = JsHeap.ValueKind.object then
                let stack = JsHeap.getByStringInvokingAccessors error (JsHeap.stringLiteral "stack")
                if JsHeap.hasException() then JsHeap.takeException() |> ignore
                elif JsHeap.kind stack = JsHeap.ValueKind.string then
                    JsHeap.consoleLogValue (JsHeap.stringLiteral "\u0001stack ") |> ignore
                    JsHeap.consoleLogValue (if JsHeap.stringLength stack > 4000L then JsHeap.stringSlice stack 0L 4000L else stack) |> ignore
                    JsHeap.consoleLogNewline() |> ignore
            JsHeap.undefined()
        let reportPendingError () =
            if JsHeap.hasException() then
                let error = JsHeap.takeException()
                // HTML "report an exception" on the F# window (VmEntry's reportException): the
                // ErrorEvent first, the host's report when not canceled.
                let reporter =
                    let operations = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.domState
                    if JsHeap.kind operations = JsHeap.ValueKind.object then
                        JsHeap.get operations (JsHeap.nameLiteral "reportException")
                    else JsHeap.undefined()
                if JsHeap.kind reporter = JsHeap.ValueKind.function_ then
                    JsHeap.call2Protected reporter (JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.domState) error (JsHeap.undefined()) |> ignore
                else
                    noteUncaught error |> ignore
                    let globalObj = JsHeap.globalThis()
                    let pageReporter = JsHeap.get globalObj (JsHeap.nameLiteral "reportError")
                    if JsHeap.kind pageReporter = JsHeap.ValueKind.function_ then
                        JsHeap.call1Protected pageReporter globalObj error |> ignore
                    else
                        let console = JsHeap.get globalObj (JsHeap.nameLiteral "console")
                        let logError = JsHeap.get console (JsHeap.nameLiteral "error")
                        if JsHeap.kind logError = JsHeap.ValueKind.function_ then
                            JsHeap.call1Protected logError console error |> ignore
                if JsHeap.hasException() then JsHeap.takeException() |> ignore
        let drainEvents () =
            let swept = HostTimer.vmSweepAsync() <> 0L
            if swept && JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.nativeMicrotaskDeferredHead <> empty then
                deferReactions() |> ignore
            let mutable eventType = if HostTimer.vmHasNavigation() <> 0L then 0L else HostTimer.vmNextEvent()
            let mutable count = 0L
            while eventType > 0L && count < 500L do
                JsHeap.call0Protected dispatchFn (JsHeap.undefined()) |> ignore
                reportPendingError()
                HostTimer.vmFinishEvent() |> ignore
                count <- count + 1L
                if count < 500L && HostTimer.vmHasNavigation() = 0L then eventType <- HostTimer.vmNextEvent()
                else eventType <- 0L
            if swept then
                HostTimer.microtaskCheckpoint() |> ignore
                restoreDeferred()
            elif HostTimer.vmYieldActive() = 0L then
                restoreDeferred()
                HostTimer.microtaskCheckpoint() |> ignore
        let drainMicrotasks (_receiver: JsHeap.Value) =
            if HostTimer.vmYieldActive() = 0L then
                restoreDeferred()
                HostTimer.microtaskCheckpoint() |> ignore
            JsHeap.undefined()
        let runTurn (_receiver: JsHeap.Value) =
            drainEvents()
            drainEvents()
            let runFor = HostTimer.runForCallback()
            if JsHeap.kind runFor = JsHeap.ValueKind.function_ && HostTimer.vmHasNavigation() = 0L then
                JsHeap.call2Protected runFor (JsHeap.undefined()) (JsHeap.int 5L) (JsHeap.undefined()) |> ignore
                reportPendingError()
            drainEvents()
            if HostTimer.vmYieldActive() = 0L then
                restoreDeferred()
                HostTimer.microtaskCheckpoint() |> ignore
            JsHeap.undefined()
        let operations = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "__browserVmDomOperations")
        JsHeap.set operations (JsHeap.nameLiteral "runTurn")
            (JsHeap.functionValue runTurn (JsHeap.nameLiteral "BrowserVm.runTurn")) |> ignore
        JsHeap.set operations (JsHeap.nameLiteral "drainMicrotasks")
            (JsHeap.functionValue drainMicrotasks (JsHeap.nameLiteral "BrowserVm.drainMicrotasks")) |> ignore
        JsHeap.undefined()
    @>

let globalsQuotation =
    turnQuotation
        Js.QuoteLang.BrowserNetworkRuntime.ringEventDispatchQuotation
        Js.QuoteLang.BrowserPromiseRuntime.promiseDeferTimerReactionsQuotation
        Js.QuoteLang.BrowserPromiseRuntime.promiseRestoreTimerReactionsQuotation
