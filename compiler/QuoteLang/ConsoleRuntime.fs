/// GC-mode QuoteLang console surface.
///
/// Console methods are ordinary JIT-owned functions. They write formatted
/// values to the native console output buffer; managed code only flushes bytes.
module Js.QuoteLang.ConsoleRuntime

open Microsoft.FSharp.Quotations
module JsArgs = Js.QuoteLang.JsArgs
module JsHeap = Js.QuoteLang.JsHeap
module JsObjectDef = Js.QuoteLang.JsObjectDef

type ConsoleBrand = ConsoleBrand

let consoleGlobalsQuotation : Expr<JsHeap.Value> =
    <@
        let rec publishValue (globalObj: JsHeap.Value) (name: JsHeap.Name) (value: JsHeap.Value) =
            JsHeap.defineOwnData globalObj name value |> ignore
            JsHeap.setGlobal name value |> ignore
            value

        and writeArgs (_thisArg: JsHeap.Value) =
            let args = JsArgs.current()
            let argc = JsArgs.count args
            let mutable i = 0L
            while i < argc do
                if i > 0L then
                    JsHeap.consoleLogSpace() |> ignore
                JsHeap.consoleLogValue (JsArgs.at args i) |> ignore
                i <- i + 1L
            JsHeap.consoleLogNewline() |> ignore
            JsHeap.undefined()

        and clear (_thisArg: JsHeap.Value) =
            JsHeap.undefined()

        let consoleObj =
            JsObjectDef.createDefault<ConsoleBrand>()
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "log") (JsHeap.nameLiteral "console.log") writeArgs
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "warn") (JsHeap.nameLiteral "console.warn") writeArgs
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "error") (JsHeap.nameLiteral "console.error") writeArgs
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "info") (JsHeap.nameLiteral "console.info") writeArgs
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "debug") (JsHeap.nameLiteral "console.debug") writeArgs
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "dir") (JsHeap.nameLiteral "console.dir") writeArgs
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "table") (JsHeap.nameLiteral "console.table") writeArgs
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "trace") (JsHeap.nameLiteral "console.trace") writeArgs
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "group") (JsHeap.nameLiteral "console.group") writeArgs
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "groupCollapsed") (JsHeap.nameLiteral "console.groupCollapsed") writeArgs
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "groupEnd") (JsHeap.nameLiteral "console.groupEnd") clear
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "clear") (JsHeap.nameLiteral "console.clear") clear
            |> JsObjectDef.value

        publishValue (JsHeap.globalThis()) (JsHeap.nameLiteral "console") consoleObj |> ignore
        JsHeap.undefined()
    @>
