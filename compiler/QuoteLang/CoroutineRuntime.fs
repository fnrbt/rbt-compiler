/// Runtime driver for baseline-native suspension (docs/SUSPENSION-DESIGN.md, stage S2).
///
/// The baseline tier compiles a suspendable function to one code blob with a normal
/// entry and a resume entry, and saves/restores its frame through an activation
/// object (CoroutineLayout). Everything a generator *means* lives here: the
/// generator object, %GeneratorPrototype%, and next / return / throw with the spec
/// state machine. The compiler emits no generator-specific semantics beyond
/// "suspend here" and "deliver the resume request".
///
/// Nothing in this module is published on the global object. Intrinsics are stored
/// in runtime-context slots, which emitted code reads by slot, so page code cannot
/// replace them.
module Js.QuoteLang.CoroutineRuntime

open Microsoft.FSharp.Quotations
module JsHeap = Js.QuoteLang.JsHeap
module Layout = Js.QuoteLang.CoroutineLayout

let coroutineGlobalsQuotation : Expr<JsHeap.Value> =
    <@
        let rec isObjectLike (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.object || kind = JsHeap.ValueKind.function_ || kind = JsHeap.ValueKind.array

        and define (obj: JsHeap.Value) (name: JsHeap.Name) (value: JsHeap.Value) =
            JsHeap.set obj name value |> ignore
            JsHeap.defineOwnData obj name value |> ignore
            value

        and actGet (act: JsHeap.Value) (slot: int64) =
            JsHeap.arrayGetIndex act slot

        and actSet (act: JsHeap.Value) (slot: int64) (value: JsHeap.Value) =
            JsHeap.arraySet act slot value |> ignore
            value

        and stateOf (act: JsHeap.Value) =
            let state = actGet act Layout.state
            if JsHeap.kind state = JsHeap.ValueKind.number then JsHeap.intValue state else Layout.stateCompleted

        and iteratorResult (value: JsHeap.Value) (done_: bool) =
            let result = JsHeap.newObject()
            JsHeap.defineOwnData result (JsHeap.nameLiteral "value") value |> ignore
            JsHeap.defineOwnData result (JsHeap.nameLiteral "done") (JsHeap.bool done_) |> ignore
            result

        and typeError (message: JsHeap.Value) =
            let error =
                JsHeap.newObjectWithPrototype
                    (JsHeap.runtimeContextGet Layout.ContextSlot.typeErrorPrototype)
            JsHeap.defineOwnData error (JsHeap.nameLiteral "message") message |> ignore
            error

        /// The activation of a generator object, or undefined for anything else.
        and activationOf (thisArg: JsHeap.Value) =
            if isObjectLike thisArg then
                let act = JsHeap.hiddenGet thisArg Layout.hiddenActivation
                if JsHeap.kind act = JsHeap.ValueKind.array then act else JsHeap.undefined()
            else
                JsHeap.undefined()

        and notAGenerator () =
            JsHeap.throwValue (typeError (JsHeap.stringLiteral "receiver is not a generator object"))

        and alreadyRunning () =
            JsHeap.throwValue (typeError (JsHeap.stringLiteral "Generator is already running"))

        /// Mark completed and drop everything the activation keeps alive.
        and complete (act: JsHeap.Value) =
            actSet act Layout.state (JsHeap.int Layout.stateCompleted) |> ignore
            actSet act Layout.frame (JsHeap.undefined()) |> ignore
            actSet act Layout.resumeValue (JsHeap.undefined()) |> ignore
            actSet act Layout.driver (JsHeap.undefined()) |> ignore
            act

        /// coro_resume: enter the activation at the site it is suspended at and
        /// deliver `mode`/`value` there. The resume entry marks it executing; a
        /// suspend stores the new site; a return leaves it executing, which is how
        /// completion is recognised here. An exception leaving the body is marked
        /// completed by the body's own outermost handler before it propagates.
        and resume (act: JsHeap.Value) (mode: int64) (value: JsHeap.Value) =
            actSet act Layout.resumeMode (JsHeap.int mode) |> ignore
            actSet act Layout.resumeValue value |> ignore
            let result = JsHeap.call1 (actGet act Layout.resumeFn) (actGet act Layout.thisVal) act
            let state = stateOf act
            if state = Layout.stateExecuting then
                complete act |> ignore
                iteratorResult result true
            elif state = Layout.stateCompleted then
                // The body threw and no handler exists on this call path: the
                // exception is pending in the context, as for any other call.
                JsHeap.undefined()
            else
                actSet act Layout.resumeValue (JsHeap.undefined()) |> ignore
                iteratorResult result false

        and generatorNext (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            let act = activationOf thisArg
            if JsHeap.kind act <> JsHeap.ValueKind.array then
                notAGenerator ()
            else
                let state = stateOf act
                if state = Layout.stateExecuting then alreadyRunning ()
                elif state = Layout.stateCompleted then iteratorResult (JsHeap.undefined()) true
                else resume act Layout.modeNext value

        and generatorReturn (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            let act = activationOf thisArg
            if JsHeap.kind act <> JsHeap.ValueKind.array then
                notAGenerator ()
            else
                let state = stateOf act
                if state = Layout.stateExecuting then alreadyRunning ()
                elif state = Layout.stateCompleted then iteratorResult value true
                elif state = 0L then
                    complete act |> ignore
                    iteratorResult value true
                else resume act Layout.modeReturn value

        and generatorThrow (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            let act = activationOf thisArg
            if JsHeap.kind act <> JsHeap.ValueKind.array then
                notAGenerator ()
            else
                let state = stateOf act
                if state = Layout.stateExecuting then alreadyRunning ()
                elif state = Layout.stateCompleted then JsHeap.throwValue value
                elif state = 0L then
                    complete act |> ignore
                    JsHeap.throwValue value
                else resume act Layout.modeThrow value

        and generatorIterator (thisArg: JsHeap.Value) =
            thisArg

        /// Normal entry of a generator function, before the frame is saved.
        and coroCreate (_thisArg: JsHeap.Value) (thisVal: JsHeap.Value) (callee: JsHeap.Value) (resumeFn: JsHeap.Value) =
            let act = JsHeap.newArray Layout.slotCount
            actSet act Layout.resumeFn resumeFn |> ignore
            actSet act Layout.thisVal thisVal |> ignore
            actSet act Layout.state (JsHeap.int 0L) |> ignore
            actSet act Layout.suspendKind (JsHeap.int Layout.kindStart) |> ignore
            actSet act Layout.frame (JsHeap.undefined()) |> ignore
            actSet act Layout.resumeMode (JsHeap.int Layout.modeNext) |> ignore
            actSet act Layout.resumeValue (JsHeap.undefined()) |> ignore
            actSet act Layout.driver callee |> ignore
            act

        /// Normal entry, after the frame is saved at site 0: the generator object.
        /// Its prototype is the callee's `prototype` property when that is an
        /// object, else the intrinsic %GeneratorPrototype%.
        and coroStart (_thisArg: JsHeap.Value) (act: JsHeap.Value) =
            let callee = actGet act Layout.driver
            let calleePrototype =
                if isObjectLike callee then JsHeap.get callee (JsHeap.nameLiteral "prototype")
                else JsHeap.undefined()
            let prototype =
                if isObjectLike calleePrototype then calleePrototype
                else JsHeap.runtimeContextGet Layout.ContextSlot.generatorPrototype
            actSet act Layout.driver (JsHeap.undefined()) |> ignore
            let generator = JsHeap.newObjectWithPrototype prototype
            JsHeap.hiddenSet generator Layout.hiddenActivation act |> ignore
            generator

        /// Every generator function object: [[Prototype]] is %GeneratorFunction.prototype%
        /// and its own `prototype` is a fresh object inheriting from %GeneratorPrototype%.
        and coroInitFunction (_thisArg: JsHeap.Value) (fn: JsHeap.Value) =
            JsHeap.setPrototype fn (JsHeap.runtimeContextGet Layout.ContextSlot.generatorFunctionPrototype) |> ignore
            let prototype =
                JsHeap.newObjectWithPrototype (JsHeap.runtimeContextGet Layout.ContextSlot.generatorPrototype)
            define fn (JsHeap.nameLiteral "prototype") prototype |> ignore
            fn

        let globalObj = JsHeap.globalThis()
        let typeErrorCtor = JsHeap.get globalObj (JsHeap.nameLiteral "TypeError")
        JsHeap.runtimeContextSet
            Layout.ContextSlot.typeErrorPrototype
            (JsHeap.get typeErrorCtor (JsHeap.nameLiteral "prototype"))
        |> ignore

        let generatorPrototype = JsHeap.newObject()
        define generatorPrototype (JsHeap.nameLiteral "next")
            (JsHeap.functionValue generatorNext (JsHeap.nameLiteral "next")) |> ignore
        define generatorPrototype (JsHeap.nameLiteral "return")
            (JsHeap.functionValue generatorReturn (JsHeap.nameLiteral "return")) |> ignore
        define generatorPrototype (JsHeap.nameLiteral "throw")
            (JsHeap.functionValue generatorThrow (JsHeap.nameLiteral "throw")) |> ignore
        define generatorPrototype (JsHeap.nameLiteral "@@1")
            (JsHeap.functionValue generatorIterator (JsHeap.nameLiteral "[Symbol.iterator]")) |> ignore
        define generatorPrototype (JsHeap.nameLiteral "@@3") (JsHeap.stringLiteral "Generator") |> ignore

        let functionCtor = JsHeap.get globalObj (JsHeap.nameLiteral "Function")
        let functionPrototype = JsHeap.get functionCtor (JsHeap.nameLiteral "prototype")
        let generatorFunctionPrototype =
            if isObjectLike functionPrototype then JsHeap.newObjectWithPrototype functionPrototype
            else JsHeap.newObject()
        define generatorFunctionPrototype (JsHeap.nameLiteral "prototype") generatorPrototype |> ignore
        define generatorPrototype (JsHeap.nameLiteral "constructor") generatorFunctionPrototype |> ignore
        define generatorFunctionPrototype (JsHeap.nameLiteral "@@3") (JsHeap.stringLiteral "GeneratorFunction") |> ignore

        JsHeap.runtimeContextSet Layout.ContextSlot.generatorPrototype generatorPrototype |> ignore
        JsHeap.runtimeContextSet Layout.ContextSlot.generatorFunctionPrototype generatorFunctionPrototype |> ignore
        JsHeap.runtimeContextSet
            Layout.ContextSlot.coroCreate
            (JsHeap.functionValue coroCreate (JsHeap.nameLiteral "coroCreate")) |> ignore
        JsHeap.runtimeContextSet
            Layout.ContextSlot.coroStart
            (JsHeap.functionValue coroStart (JsHeap.nameLiteral "coroStart")) |> ignore
        JsHeap.runtimeContextSet
            Layout.ContextSlot.coroInitFunction
            (JsHeap.functionValue coroInitFunction (JsHeap.nameLiteral "coroInitFunction")) |> ignore
        JsHeap.undefined()
    @>
