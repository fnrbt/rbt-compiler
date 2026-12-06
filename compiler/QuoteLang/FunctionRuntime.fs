module Js.QuoteLang.FunctionRuntime

open Microsoft.FSharp.Quotations
module JsHeap = Js.QuoteLang.JsHeap
module JsArgs = Js.QuoteLang.JsArgs
module JsObjectDef = Js.QuoteLang.JsObjectDef

type FunctionRuntimeBrand = class end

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

        /// Function(p1, ..., pn, body): CreateDynamicFunction. The source is evaluated in the
        /// global scope (indirect eval), so the function closes over globals only.
        and functionConstructor (_thisArg: JsHeap.Value) =
            let args = JsArgs.current()
            let argc = JsArgs.count args
            let mutable parameters = JsHeap.stringLiteral ""
            let mutable i = 0L
            while i < argc - 1L do
                if i > 0L then parameters <- JsHeap.concat parameters (JsHeap.stringLiteral ",")
                parameters <- JsHeap.concat parameters (JsHeap.toString (JsArgs.at args i))
                i <- i + 1L
            let body =
                if argc > 0L then JsHeap.toString (JsArgs.at args (argc - 1L))
                else JsHeap.stringLiteral ""
            let source =
                JsHeap.concat
                    (JsHeap.concat
                        (JsHeap.concat (JsHeap.stringLiteral "(function anonymous(") parameters)
                        (JsHeap.concat (JsHeap.stringLiteral "\n) {\n") body))
                    (JsHeap.stringLiteral "\n})")
            let realm = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.iteratorIntrinsics
            let fail = JsHeap.arrayGet realm JsHeap.IteratorIntrinsic.evalSyntaxThrower
            JsHeap.compileEval source (JsHeap.int 0L) (JsHeap.int 0L) fail

        let globalObj = JsHeap.globalThis()
        let oldFunctionCtor = JsHeap.get globalObj (JsHeap.nameLiteral "Function")
        let functionFn = JsHeap.functionValue functionConstructor (JsHeap.nameLiteral "Function")

        if usable oldFunctionCtor then
            let functionProto = JsHeap.get oldFunctionCtor (JsHeap.nameLiteral "prototype")
            if usable functionProto then
                // Function.prototype: not writable, enumerable or configurable.
                JsObjectDef.ofValue<FunctionRuntimeBrand> functionFn
                |> JsObjectDef.defineProperty (JsHeap.nameLiteral "prototype") functionProto false false false
                |> JsObjectDef.value
                |> ignore
                define functionProto (JsHeap.nameLiteral "constructor") functionFn |> ignore

        publish (JsHeap.nameLiteral "Function") functionFn |> ignore
        JsHeap.undefined()
    @>
