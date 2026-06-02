/// GC-mode QuoteLang browser test-report surface.
///
/// This owns the JS-visible `__browserTestReport*` and `__browserTestRunFor`
/// functions. Managed only receives primitive report ids, primitive pass/fail
/// flags, text code units, and event-loop pump budgets.
module Js.QuoteLang.BrowserTestRuntime

open Microsoft.FSharp.Quotations
module HostTestReport = Js.QuoteLang.HostTestReport
module HostTimer = Js.QuoteLang.HostTimer
module JsHeap = Js.QuoteLang.JsHeap

let testReportGlobalsQuotation : Expr<JsHeap.Value> =
    <@
        let rec isUndefinedOrNull (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_

        and usable (value: JsHeap.Value) =
            not (isUndefinedOrNull value)

        and numberOrZero (value: JsHeap.Value) =
            if JsHeap.kind value = JsHeap.ValueKind.number then JsHeap.intValue value else 0L

        and truthy (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            if kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_ || kind = JsHeap.ValueKind.false_ then
                false
            elif kind = JsHeap.ValueKind.number then
                JsHeap.intValue value <> 0L
            elif kind = JsHeap.ValueKind.string then
                JsHeap.stringLength value > 0L
            else
                true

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
            let win = JsHeap.get globalObj (JsHeap.nameLiteral "window")
            if usable win then
                JsHeap.set win name value |> ignore
                JsHeap.defineOwnData win name value |> ignore
            value

        and emitReportText (id: int64) (textValue: JsHeap.Value) =
            if usable textValue then
                let text = JsHeap.toString textValue
                let len = JsHeap.stringLength text
                let mutable i = 0L
                while i < len do
                    HostTestReport.writeCodeUnit id (JsHeap.stringCharCodeAt text i) |> ignore
                    i <- i + 1L
            id

        and browserTestReportBegin (_thisArg: JsHeap.Value) (idValue: JsHeap.Value) =
            JsHeap.int (HostTestReport.beginReport (numberOrZero idValue))

        and browserTestReportCodeUnit (_thisArg: JsHeap.Value) (idValue: JsHeap.Value) (codeUnitValue: JsHeap.Value) =
            JsHeap.int (HostTestReport.writeCodeUnit (numberOrZero idValue) (numberOrZero codeUnitValue))

        and browserTestReportCommit (_thisArg: JsHeap.Value) (idValue: JsHeap.Value) (passedValue: JsHeap.Value) =
            let passed = if truthy passedValue then 1L else 0L
            JsHeap.int (HostTestReport.commitReport (numberOrZero idValue) passed)

        and browserTestRunFor (_thisArg: JsHeap.Value) (maxMsValue: JsHeap.Value) =
            let runFor = HostTimer.runForCallback()
            if JsHeap.kind runFor = JsHeap.ValueKind.function_ then
                JsHeap.call2 runFor (JsHeap.undefined()) (JsHeap.int (numberOrZero maxMsValue)) (JsHeap.undefined())
            else
                JsHeap.int 0L

        and browserTestReport
            (_thisArg: JsHeap.Value)
            (idValue: JsHeap.Value)
            (passedValue: JsHeap.Value)
            (textValue: JsHeap.Value)
            =
            let id = numberOrZero idValue
            if HostTestReport.beginReport id = 0L then
                JsHeap.int 0L
            else
                emitReportText id textValue |> ignore
                let passed = if truthy passedValue then 1L else 0L
                JsHeap.int (HostTestReport.commitReport id passed)

        ensureGlobalAliases() |> ignore
        publish
            (JsHeap.nameLiteral "__browserTestReportBegin")
            (JsHeap.functionValue browserTestReportBegin (JsHeap.nameLiteral "__browserTestReportBegin"))
        |> ignore
        publish
            (JsHeap.nameLiteral "__browserTestReportCodeUnit")
            (JsHeap.functionValue browserTestReportCodeUnit (JsHeap.nameLiteral "__browserTestReportCodeUnit"))
        |> ignore
        publish
            (JsHeap.nameLiteral "__browserTestReportCommit")
            (JsHeap.functionValue browserTestReportCommit (JsHeap.nameLiteral "__browserTestReportCommit"))
        |> ignore
        publish
            (JsHeap.nameLiteral "__browserTestReport")
            (JsHeap.functionValue browserTestReport (JsHeap.nameLiteral "__browserTestReport"))
        |> ignore
        publish
            (JsHeap.nameLiteral "__browserTestRunFor")
            (JsHeap.functionValue browserTestRunFor (JsHeap.nameLiteral "__browserTestRunFor"))
    @>
