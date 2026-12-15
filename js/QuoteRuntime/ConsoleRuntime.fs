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

        /// An error (an object with a string `message`) is written as `name: message`,
        /// not `[object]`; other values are written as they are.
        and formatted (value: JsHeap.Value) =
            if JsHeap.kind value <> JsHeap.ValueKind.object then value
            else
                let message = JsHeap.getByStringInvokingAccessors value (JsHeap.stringLiteral "message")
                if JsHeap.kind message <> JsHeap.ValueKind.string then value
                else
                    let name = JsHeap.getByStringInvokingAccessors value (JsHeap.stringLiteral "name")
                    let label = if JsHeap.kind name = JsHeap.ValueKind.string then name else JsHeap.stringLiteral "Error"
                    if JsHeap.stringLength message = 0L then label
                    else JsHeap.concat (JsHeap.concat label (JsHeap.stringLiteral ": ")) message

        and writeArgs (_thisArg: JsHeap.Value) =
            let args = JsArgs.current()
            let argc = JsArgs.count args
            let mutable i = 0L
            while i < argc do
                if i > 0L then
                    JsHeap.consoleLogSpace() |> ignore
                JsHeap.consoleLogValue (formatted (JsArgs.at args i)) |> ignore
                i <- i + 1L
            JsHeap.consoleLogNewline() |> ignore
            JsHeap.undefined()

        and writeErrorArgs (_thisArg: JsHeap.Value) =
            let args = JsArgs.current()
            let argc = JsArgs.count args
            let mutable i = 0L
            while i < argc do
                if i > 0L then
                    JsHeap.consoleLogSpace() |> ignore
                JsHeap.consoleLogValue (formatted (JsArgs.at args i)) |> ignore
                i <- i + 1L
            JsHeap.consoleLogNewline() |> ignore
            i <- 0L
            while i < argc do
                let arg = JsArgs.at args i
                if JsHeap.kind arg = JsHeap.ValueKind.object then
                    let message = JsHeap.getByStringInvokingAccessors arg (JsHeap.stringLiteral "message")
                    if JsHeap.hasException() then JsHeap.takeException() |> ignore
                    elif JsHeap.kind message = JsHeap.ValueKind.string then
                        let stack = JsHeap.getByStringInvokingAccessors arg (JsHeap.stringLiteral "stack")
                        if JsHeap.hasException() then JsHeap.takeException() |> ignore
                        elif JsHeap.kind stack = JsHeap.ValueKind.string && JsHeap.stringLength stack > 0L then
                            JsHeap.consoleLogValue (JsHeap.stringLiteral "\u0001stack ") |> ignore
                            JsHeap.consoleLogValue (if JsHeap.stringLength stack > 4000L then JsHeap.stringSlice stack 0L 4000L else stack) |> ignore
                            JsHeap.consoleLogNewline() |> ignore
                i <- i + 1L
            JsHeap.undefined()

        and clear (_thisArg: JsHeap.Value) =
            JsHeap.undefined()

        let consoleObj =
            JsObjectDef.createDefault<ConsoleBrand>()
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "log") (JsHeap.nameLiteral "console.log") writeArgs
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "warn") (JsHeap.nameLiteral "console.warn") writeArgs
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "error") (JsHeap.nameLiteral "console.error") writeErrorArgs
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
