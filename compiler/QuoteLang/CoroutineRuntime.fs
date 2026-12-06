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
        /// completion is recognised here. The call is protected: an exception that
        /// leaves the body comes back pending, the activation is marked completed
        /// and the exception is rethrown to the caller of next / throw / return.
        and resume (act: JsHeap.Value) (mode: int64) (value: JsHeap.Value) =
            actSet act Layout.resumeMode (JsHeap.int mode) |> ignore
            actSet act Layout.resumeValue value |> ignore
            let result = JsHeap.call1Protected (actGet act Layout.resumeFn) (actGet act Layout.thisVal) act
            if JsHeap.hasException() then
                complete act |> ignore
                JsHeap.throwValue (JsHeap.takeException())
            elif stateOf act = Layout.stateExecuting then
                complete act |> ignore
                iteratorResult result true
            elif JsHeap.intValue (actGet act Layout.suspendKind) = Layout.kindYieldDelegate then
                // Suspended inside a `yield*`: `result` is the inner iterator's own
                // result object and is passed through untouched. The resume request
                // stays in the activation; the next `delegateStep` forwards it.
                result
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

        /// The iteration intrinsics array (JsHeap.IteratorIntrinsic), created with
        /// %IteratorPrototype% by whichever runtime module runs first.
        and iteratorIntrinsics () =
            let existing = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.iteratorIntrinsics
            if JsHeap.kind existing = JsHeap.ValueKind.array then
                existing
            else
                let created = JsHeap.newArray JsHeap.IteratorIntrinsic.count
                let mutable i = 0L
                while i < JsHeap.IteratorIntrinsic.count do
                    JsHeap.arraySet created i (JsHeap.undefined()) |> ignore
                    i <- i + 1L
                let prototype = JsHeap.newObject()
                JsHeap.defineOwnData prototype (JsHeap.nameLiteral "@@1")
                    (JsHeap.functionValue generatorIterator (JsHeap.nameLiteral "[Symbol.iterator]")) |> ignore
                JsHeap.setOwnPropertyFlagsByValue prototype (JsHeap.stringLiteral "@@1") 5L |> ignore
                JsHeap.arraySet created JsHeap.IteratorIntrinsic.iteratorPrototype prototype |> ignore
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.iteratorIntrinsics created |> ignore
                created

        and intrinsic (index: int64) =
            JsHeap.arrayGetIndex (iteratorIntrinsics ()) index

        and iteratorPrototype () =
            intrinsic JsHeap.IteratorIntrinsic.iteratorPrototype

        and generatorIterator (thisArg: JsHeap.Value) =
            thisArg

        and usable (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            not (kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_)

        and truthy (value: JsHeap.Value) =
            if not (usable value) || value = JsHeap.bool false then
                false
            else
                let kind = JsHeap.kind value
                if kind = JsHeap.ValueKind.string then
                    JsHeap.stringLength value <> 0L
                elif kind = JsHeap.ValueKind.number then
                    let bits = JsHeap.float64Bits value
                    let negativeZeroBits = -9223372036854775807L - 1L
                    let expMask = 9218868437227405312L
                    let mantissaMask = 4503599627370495L
                    let isNaN = (bits &&& expMask) = expMask && (bits &&& mantissaMask) <> 0L
                    bits <> 0L && bits <> negativeZeroBits && not isNaN
                else
                    true

        and stringToArray (value: JsHeap.Value) =
            let result = JsHeap.newArray 0L
            let len = JsHeap.stringLength value
            let mutable i = 0L
            while i < len do
                JsHeap.arrayPush result (JsHeap.stringSlice value i 1L) |> ignore
                i <- i + 1L
            result

        /// coro_delegate_begin: GetIterator(value) for a `yield*`. The @@iterator
        /// method is looked up on the value itself, so a replaced
        /// `Array.prototype[Symbol.iterator]` is what gets called. Strings have no
        /// @@iterator method in this engine; they are delegated to as the array of
        /// their code units.
        and delegateBegin (_thisArg: JsHeap.Value) (iterable0: JsHeap.Value) =
            let iterable =
                if JsHeap.kind iterable0 = JsHeap.ValueKind.string then stringToArray iterable0 else iterable0
            let iteratorFn =
                if usable iterable then JsHeap.getByValue iterable (JsHeap.wellKnownSymbol 1L) else JsHeap.undefined()
            if JsHeap.kind iteratorFn <> JsHeap.ValueKind.function_ then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "yield* operand is not iterable"))
            else
                let iterator = JsHeap.call0 iteratorFn iterable
                if not (isObjectLike iterator) then
                    JsHeap.throwValue (typeError (JsHeap.stringLiteral "Result of the Symbol.iterator method is not an object"))
                else
                    let record = JsHeap.newArray Layout.Delegate.slotCount
                    actSet record Layout.Delegate.iterator iterator |> ignore
                    actSet record Layout.Delegate.nextMethod (JsHeap.getInvokingAccessors iterator (JsHeap.nameLiteral "next")) |> ignore
                    actSet record Layout.Delegate.status (JsHeap.int Layout.Delegate.statusYield) |> ignore
                    actSet record Layout.Delegate.started (JsHeap.bool false) |> ignore
                    record

        /// What an inner `next` / `throw` / `return` call produced. Not done: the
        /// result object itself, to suspend with. Done: its `value`, which is the
        /// value of the `yield*` expression, or - after a `return` request - the
        /// value the generator returns.
        and delegateResult (record: JsHeap.Value) (result: JsHeap.Value) (doneStatus: int64) =
            if not (isObjectLike result) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Iterator result is not an object"))
            elif truthy (JsHeap.getInvokingAccessors result (JsHeap.nameLiteral "done")) then
                actSet record Layout.Delegate.status (JsHeap.int doneStatus) |> ignore
                JsHeap.getInvokingAccessors result (JsHeap.nameLiteral "value")
            else
                actSet record Layout.Delegate.status (JsHeap.int Layout.Delegate.statusYield) |> ignore
                result

        /// coro_delegate_step: forward the activation's pending resume request to
        /// the inner iterator (spec: the loop of `yield*`). The first step of a
        /// delegation always sends `next(undefined)`. An exception thrown here
        /// propagates from the `yield*` site of the generator.
        and delegateStep (_thisArg: JsHeap.Value) (record: JsHeap.Value) (act: JsHeap.Value) =
            let started = actGet record Layout.Delegate.started = JsHeap.bool true
            actSet record Layout.Delegate.started (JsHeap.bool true) |> ignore
            let mode = if started then JsHeap.intValue (actGet act Layout.resumeMode) else Layout.modeNext
            let received = if started then actGet act Layout.resumeValue else JsHeap.undefined()
            actSet act Layout.resumeValue (JsHeap.undefined()) |> ignore
            let iterator = actGet record Layout.Delegate.iterator
            if mode = Layout.modeNext then
                let result = JsHeap.call1 (actGet record Layout.Delegate.nextMethod) iterator received
                delegateResult record result Layout.Delegate.statusDone
            elif mode = Layout.modeThrow then
                let throwFn = JsHeap.getInvokingAccessors iterator (JsHeap.nameLiteral "throw")
                if usable throwFn then
                    let result = JsHeap.call1 throwFn iterator received
                    delegateResult record result Layout.Delegate.statusDone
                else
                    // No `throw` on the inner iterator: close it, then it is a
                    // protocol violation of the delegation itself.
                    let returnFn = JsHeap.getInvokingAccessors iterator (JsHeap.nameLiteral "return")
                    if usable returnFn then
                        let closed = JsHeap.call0 returnFn iterator
                        if not (isObjectLike closed) then
                            JsHeap.throwValue (typeError (JsHeap.stringLiteral "Iterator result is not an object"))
                        else
                            JsHeap.throwValue (typeError (JsHeap.stringLiteral "The iterator does not provide a 'throw' method"))
                    else
                        JsHeap.throwValue (typeError (JsHeap.stringLiteral "The iterator does not provide a 'throw' method"))
            else
                let returnFn = JsHeap.getInvokingAccessors iterator (JsHeap.nameLiteral "return")
                if usable returnFn then
                    let result = JsHeap.call1 returnFn iterator received
                    delegateResult record result Layout.Delegate.statusReturn
                else
                    actSet record Layout.Delegate.status (JsHeap.int Layout.Delegate.statusReturn) |> ignore
                    received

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
            // Writable, not enumerable, not configurable.
            let descriptor = JsHeap.newObjectWithPrototype (JsHeap.null_())
            JsHeap.defineOwnData descriptor (JsHeap.nameLiteral "value") prototype |> ignore
            JsHeap.defineOwnData descriptor (JsHeap.nameLiteral "writable") (JsHeap.bool true) |> ignore
            JsHeap.defineOwnData descriptor (JsHeap.nameLiteral "enumerable") (JsHeap.bool false) |> ignore
            JsHeap.defineOwnData descriptor (JsHeap.nameLiteral "configurable") (JsHeap.bool false) |> ignore
            JsHeap.defineProperty fn (JsHeap.stringLiteral "prototype") descriptor |> ignore
            fn

        /// Stage S4. Settle the result promise of an async function whose body has
        /// finished. The promise stays in the driver slot (it is what `asyncStart`
        /// returns); everything else the activation keeps alive is dropped.
        and asyncFinish (act: JsHeap.Value) (isReject: bool) (value: JsHeap.Value) =
            actSet act Layout.state (JsHeap.int Layout.stateCompleted) |> ignore
            actSet act Layout.frame (JsHeap.undefined()) |> ignore
            actSet act Layout.resumeValue (JsHeap.undefined()) |> ignore
            JsHeap.call3
                (JsHeap.runtimeContextGet Layout.ContextSlot.promiseSettle)
                (JsHeap.undefined())
                (actGet act Layout.driver)
                (JsHeap.bool isReject)
                value

        /// async_step: resume the activation of an async function and act on how the
        /// body left the frame. Same form as the generator driver (`resume`): the
        /// call is protected and the resume entry marks the activation executing.
        ///   exception pending - the body threw: reject the result promise with it;
        ///   still executing   - the body returned: resolve the result promise with
        ///                       the returned value (a returned promise is adopted);
        ///   suspended         - at an `await`: the returned value is the operand.
        ///                       Subscribe the activation to it; a reaction job calls
        ///                       this function again with Next or Throw.
        /// `mode` is a tagged smi (it comes from the promise runtime as a JS value).
        and asyncStep (_thisArg: JsHeap.Value) (act: JsHeap.Value) (mode: JsHeap.Value) (value: JsHeap.Value) =
            actSet act Layout.resumeMode mode |> ignore
            actSet act Layout.resumeValue value |> ignore
            let result = JsHeap.call1Protected (actGet act Layout.resumeFn) (actGet act Layout.thisVal) act
            if JsHeap.hasException() then
                asyncFinish act true (JsHeap.takeException())
            elif stateOf act = Layout.stateExecuting then
                asyncFinish act false result
            else
                actSet act Layout.resumeValue (JsHeap.undefined()) |> ignore
                JsHeap.call2
                    (JsHeap.runtimeContextGet Layout.ContextSlot.promiseAwait)
                    (JsHeap.undefined())
                    result
                    act

        /// Normal entry of an async function, after the frame is saved at site 0:
        /// make the result promise from the intrinsic %PromisePrototype% (never the
        /// page-visible `Promise` binding), run the body to its first await, return
        /// the promise. A throw before the first await rejects it.
        and asyncStart (_thisArg: JsHeap.Value) (act: JsHeap.Value) =
            actSet act Layout.driver
                (JsHeap.call0 (JsHeap.runtimeContextGet Layout.ContextSlot.promiseNew) (JsHeap.undefined()))
            |> ignore
            asyncStep (JsHeap.undefined()) act (JsHeap.int Layout.modeNext) (JsHeap.undefined()) |> ignore
            // Re-read: the body ran (and may have collected) since the promise was made.
            actGet act Layout.driver

        let globalObj = JsHeap.globalThis()
        let typeErrorCtor = JsHeap.get globalObj (JsHeap.nameLiteral "TypeError")
        JsHeap.runtimeContextSet
            Layout.ContextSlot.typeErrorPrototype
            (JsHeap.get typeErrorCtor (JsHeap.nameLiteral "prototype"))
        |> ignore

        // %GeneratorPrototype% inherits @@iterator from %IteratorPrototype%.
        let generatorPrototype = JsHeap.newObjectWithPrototype (iteratorPrototype ())
        define generatorPrototype (JsHeap.nameLiteral "next")
            (JsHeap.functionValue generatorNext (JsHeap.nameLiteral "next")) |> ignore
        define generatorPrototype (JsHeap.nameLiteral "return")
            (JsHeap.functionValue generatorReturn (JsHeap.nameLiteral "return")) |> ignore
        define generatorPrototype (JsHeap.nameLiteral "throw")
            (JsHeap.functionValue generatorThrow (JsHeap.nameLiteral "throw")) |> ignore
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
            Layout.ContextSlot.delegateBegin
            (JsHeap.functionValue delegateBegin (JsHeap.nameLiteral "delegateBegin")) |> ignore
        JsHeap.runtimeContextSet
            Layout.ContextSlot.delegateStep
            (JsHeap.functionValue delegateStep (JsHeap.nameLiteral "delegateStep")) |> ignore
        JsHeap.runtimeContextSet
            Layout.ContextSlot.coroInitFunction
            (JsHeap.functionValue coroInitFunction (JsHeap.nameLiteral "coroInitFunction")) |> ignore
        JsHeap.runtimeContextSet
            Layout.ContextSlot.asyncStart
            (JsHeap.functionValue asyncStart (JsHeap.nameLiteral "asyncStart")) |> ignore
        JsHeap.runtimeContextSet
            Layout.ContextSlot.asyncStep
            (JsHeap.functionValue asyncStep (JsHeap.nameLiteral "asyncStep")) |> ignore
        JsHeap.undefined()
    @>
