module Js.QuoteLang.FunctionRuntime

open Microsoft.FSharp.Quotations
module JsHeap = Js.QuoteLang.JsHeap

let functionGlobalsQuotation : Expr<JsHeap.Value> =
    <@
        let rec usable (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind <> JsHeap.ValueKind.undefined && kind <> JsHeap.ValueKind.null_

        and define (obj: JsHeap.Value) (name: JsHeap.Name) (value: JsHeap.Value) =
            JsHeap.set obj name value |> ignore
            JsHeap.defineOwnData obj name value |> ignore
            value

        and publish (name: JsHeap.Name) (value: JsHeap.Value) =
            let globalObj = JsHeap.globalThis()
            JsHeap.setGlobal name value |> ignore
            define globalObj name value |> ignore
            value

        and generatedFunction (_thisArg: JsHeap.Value) (_value: JsHeap.Value) =
            JsHeap.undefined()

        and functionConstructor (_thisArg: JsHeap.Value) (_value: JsHeap.Value) =
            JsHeap.functionValue generatedFunction (JsHeap.nameLiteral "Function.generated")

        let globalObj = JsHeap.globalThis()
        let oldFunctionCtor = JsHeap.get globalObj (JsHeap.nameLiteral "Function")
        let functionFn = JsHeap.functionValue functionConstructor (JsHeap.nameLiteral "Function")

        if usable oldFunctionCtor then
            let functionProto = JsHeap.get oldFunctionCtor (JsHeap.nameLiteral "prototype")
            if usable functionProto then
                define functionFn (JsHeap.nameLiteral "prototype") functionProto |> ignore
                define functionProto (JsHeap.nameLiteral "constructor") functionFn |> ignore

        publish (JsHeap.nameLiteral "Function") functionFn |> ignore
        JsHeap.undefined()
    @>
