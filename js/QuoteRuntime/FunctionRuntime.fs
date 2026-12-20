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

        /// Function(p1, ..., pn, body): CreateDynamicFunction. The parameter strings, joined
        /// with "," (the spec's P), are parsed alone as FormalParameters and the body alone
        /// as FunctionBody (LangIntrinsicsRuntime.createDynamicFunction); the function's
        /// scope is the global scope.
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
            let realm = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.iteratorIntrinsics
            let create = JsHeap.arrayGet realm JsHeap.IteratorIntrinsic.createDynamicFunction
            JsHeap.call4 create (JsHeap.undefined()) (JsHeap.stringLiteral "anonymous") parameters body (JsHeap.undefined())

        and asyncFunctionConstructor (_thisArg: JsHeap.Value) =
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
            let realm = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.iteratorIntrinsics
            let create = JsHeap.arrayGet realm JsHeap.IteratorIntrinsic.createDynamicAsyncFunction
            JsHeap.call4 create (JsHeap.undefined()) (JsHeap.stringLiteral "anonymous") parameters body (JsHeap.undefined())

        and asyncFunctionInitFunction (_thisArg: JsHeap.Value) (fn: JsHeap.Value) =
            let intrinsics = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.iteratorIntrinsics
            JsHeap.setPrototype fn (JsHeap.arrayGetIndex intrinsics JsHeap.IteratorIntrinsic.asyncFunctionPrototype) |> ignore
            fn

        let globalObj = JsHeap.globalThis()
        let oldFunctionCtor = JsHeap.get globalObj (JsHeap.nameLiteral "Function")
        let functionFn = JsHeap.constructorValue functionConstructor (JsHeap.nameLiteral "Function")
        let asyncFunctionCtor = JsHeap.constructorValue asyncFunctionConstructor (JsHeap.nameLiteral "AsyncFunction")

        if usable oldFunctionCtor then
            let functionProto = JsHeap.get oldFunctionCtor (JsHeap.nameLiteral "prototype")
            if usable functionProto then
                // Function.prototype: not writable, enumerable or configurable.
                JsObjectDef.ofValue<FunctionRuntimeBrand> functionFn
                |> JsObjectDef.defineProperty (JsHeap.nameLiteral "prototype") functionProto false false false
                |> JsObjectDef.value
                |> ignore
                define functionProto (JsHeap.nameLiteral "constructor") functionFn |> ignore

                // %AsyncFunction.prototype% & %AsyncFunction%
                let asyncFunctionPrototype = JsHeap.newObjectWithPrototype functionProto
                JsHeap.defineOwnDataWithFlags asyncFunctionPrototype (JsHeap.stringLiteral "constructor") asyncFunctionCtor 4L |> ignore
                JsHeap.defineOwnDataWithFlags asyncFunctionPrototype (JsHeap.stringLiteral "@@3") (JsHeap.stringLiteral "AsyncFunction") 4L |> ignore
                JsObjectDef.ofValue<FunctionRuntimeBrand> asyncFunctionCtor
                |> JsObjectDef.defineProperty (JsHeap.nameLiteral "prototype") asyncFunctionPrototype false false false
                |> JsObjectDef.value
                |> ignore
                JsHeap.setPrototype asyncFunctionCtor functionFn |> ignore
                let metaTriple = JsHeap.newArray 0L
                JsHeap.arrayPush metaTriple asyncFunctionCtor |> ignore
                JsHeap.arrayPush metaTriple (JsHeap.stringLiteral "AsyncFunction") |> ignore
                JsHeap.arrayPush metaTriple (JsHeap.int 1L) |> ignore
                JsHeap.functionMetaSet metaTriple |> ignore

                let intrinsics = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.iteratorIntrinsics
                if JsHeap.kind intrinsics = JsHeap.ValueKind.array then
                    JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.asyncFunctionPrototype asyncFunctionPrototype |> ignore
                    JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.asyncFunctionInitFunction
                        (JsHeap.functionValue asyncFunctionInitFunction (JsHeap.nameLiteral "asyncFunctionInitFunction")) |> ignore

        publish (JsHeap.nameLiteral "Function") functionFn |> ignore
        publish (JsHeap.nameLiteral "AsyncFunction") asyncFunctionCtor |> ignore
        JsHeap.undefined()
    @>
