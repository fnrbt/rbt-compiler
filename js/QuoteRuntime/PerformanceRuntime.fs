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
type PerformancePrototypeBrand = PerformancePrototypeBrand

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
                intOrZero (JsHeap.hiddenGet perf JsHeap.HiddenSlot.performanceStartMs)
            else
                0L

        and performanceNow (_thisArg: JsHeap.Value) =
            let elapsed = HostClock.nowMs() - performanceStartMs()
            if elapsed < 0L then JsHeap.int 0L else JsHeap.int elapsed

        and noop0 (_thisArg: JsHeap.Value) =
            JsHeap.undefined()

        and noop1 (_thisArg: JsHeap.Value) (_arg: JsHeap.Value) =
            JsHeap.undefined()

        and emptyEntries (_thisArg: JsHeap.Value) =
            JsHeap.newArray 0L

        and timeOriginGetter (_thisArg: JsHeap.Value) =
            JsHeap.int (performanceStartMs())

        and performanceConstructor (_thisArg: JsHeap.Value) =
            let typeErrCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "TypeError")
            let err =
                if JsHeap.kind typeErrCtor = JsHeap.ValueKind.function_ then
                    JsHeap.call1 typeErrCtor typeErrCtor (JsHeap.stringLiteral "Illegal constructor")
                else
                    let obj = JsHeap.newObject()
                    JsHeap.defineOwnData obj (JsHeap.nameLiteral "name") (JsHeap.stringLiteral "TypeError") |> ignore
                    JsHeap.defineOwnData obj (JsHeap.nameLiteral "message") (JsHeap.stringLiteral "Illegal constructor") |> ignore
                    obj
            JsHeap.throwValue err

        let startMs = HostClock.nowMs()
        let timingObj =
            JsObjectDef.defineDefault<PerformanceTimingBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "navigationStart") (JsHeap.int startMs)
            ]
            |> JsObjectDef.value

        let performanceProto =
            JsObjectDef.createDefault<PerformancePrototypeBrand>()
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "now") (JsHeap.nameLiteral "performance.now") performanceNow
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "mark") (JsHeap.nameLiteral "performance.mark") noop0
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "clearMarks") (JsHeap.nameLiteral "performance.clearMarks") noop0
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "measure") (JsHeap.nameLiteral "performance.measure") noop0
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "clearMeasures") (JsHeap.nameLiteral "performance.clearMeasures") noop0
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getEntries") (JsHeap.nameLiteral "performance.getEntries") emptyEntries
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getEntriesByName") (JsHeap.nameLiteral "performance.getEntriesByName") emptyEntries
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getEntriesByType") (JsHeap.nameLiteral "performance.getEntriesByType") emptyEntries
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "setResourceTimingBufferSize") (JsHeap.nameLiteral "performance.setResourceTimingBufferSize") noop1
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "clearResourceTimings") (JsHeap.nameLiteral "performance.clearResourceTimings") noop0
            |> JsObjectDef.defineGetter (JsHeap.nameLiteral "timeOrigin")
                (JsHeap.functionValue timeOriginGetter (JsHeap.nameLiteral "get timeOrigin")) true true
            |> JsObjectDef.value

        let performanceCtor = JsHeap.constructorValue performanceConstructor (JsHeap.nameLiteral "Performance")
        JsHeap.defineOwnData performanceCtor (JsHeap.nameLiteral "prototype") performanceProto |> ignore
        JsHeap.defineOwnData performanceProto (JsHeap.nameLiteral "constructor") performanceCtor |> ignore
        publishValue (JsHeap.globalThis()) (JsHeap.nameLiteral "Performance") performanceCtor |> ignore

        let performanceObj = JsHeap.newObjectWithPrototype performanceProto
        JsHeap.defineOwnData performanceObj (JsHeap.nameLiteral "timing") timingObj |> ignore
        JsHeap.hiddenSet performanceObj JsHeap.HiddenSlot.performanceStartMs (JsHeap.int startMs) |> ignore

        publishValue (JsHeap.globalThis()) (JsHeap.nameLiteral "performance") performanceObj |> ignore
        JsHeap.undefined()
    @>
