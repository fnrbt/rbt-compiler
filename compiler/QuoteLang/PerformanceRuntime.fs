/// GC-mode QuoteLang performance surface.
///
/// The Performance object is JIT-owned. Managed code only provides a primitive
/// monotonic clock read and never allocates the object or observes JS values.
module Js.QuoteLang.PerformanceRuntime

open Microsoft.FSharp.Quotations
module HostClock = Js.QuoteLang.HostClock
module JsHeap = Js.QuoteLang.JsHeap
module JsObjectDef = Js.QuoteLang.JsObjectDef

type PerformanceBrand = PerformanceBrand
type PerformanceTimingBrand = PerformanceTimingBrand

let performanceGlobalsQuotation : Expr<JsHeap.Value> =
    <@
        let rec usable (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind <> JsHeap.ValueKind.undefined && kind <> JsHeap.ValueKind.null_

        and intOrZero (value: JsHeap.Value) =
            if JsHeap.kind value = JsHeap.ValueKind.number then JsHeap.intValue value else 0L

        and publishValue (globalObj: JsHeap.Value) (name: JsHeap.Name) (value: JsHeap.Value) =
            JsHeap.defineOwnData globalObj name value |> ignore
            JsHeap.setGlobal name value |> ignore
            value

        and performanceObject () =
            let globalObj = JsHeap.globalThis()
            let existing = JsHeap.get globalObj (JsHeap.nameLiteral "performance")
            if usable existing then existing else JsHeap.undefined()

        and performanceStartMs () =
            let perf = performanceObject()
            if usable perf then
                intOrZero (JsHeap.get perf (JsHeap.nameLiteral "__qlPerformanceStartMs"))
            else
                0L

        and performanceNow (_thisArg: JsHeap.Value) =
            let elapsed = HostClock.nowMs() - performanceStartMs()
            if elapsed < 0L then JsHeap.int 0L else JsHeap.int elapsed

        and noop0 (_thisArg: JsHeap.Value) =
            JsHeap.undefined()

        and emptyEntries (_thisArg: JsHeap.Value) =
            JsHeap.newArray 0L

        let startMs = HostClock.nowMs()
        let timingObj =
            JsObjectDef.defineDefault<PerformanceTimingBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "navigationStart") (JsHeap.int startMs)
            ]
            |> JsObjectDef.value

        let performanceObj =
            JsObjectDef.createDefault<PerformanceBrand>()
            |> JsObjectDef.defineProperty
                (JsHeap.nameLiteral "__qlPerformanceStartMs")
                (JsHeap.int startMs)
                false
                false
                false
            |> JsObjectDef.defineData (JsHeap.nameLiteral "timing") timingObj
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "now") (JsHeap.nameLiteral "performance.now") performanceNow
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "mark") (JsHeap.nameLiteral "performance.mark") noop0
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "clearMarks") (JsHeap.nameLiteral "performance.clearMarks") noop0
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "measure") (JsHeap.nameLiteral "performance.measure") noop0
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "clearMeasures") (JsHeap.nameLiteral "performance.clearMeasures") noop0
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getEntries") (JsHeap.nameLiteral "performance.getEntries") emptyEntries
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getEntriesByName") (JsHeap.nameLiteral "performance.getEntriesByName") emptyEntries
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getEntriesByType") (JsHeap.nameLiteral "performance.getEntriesByType") emptyEntries
            |> JsObjectDef.value

        publishValue (JsHeap.globalThis()) (JsHeap.nameLiteral "performance") performanceObj |> ignore
        JsHeap.undefined()
    @>
