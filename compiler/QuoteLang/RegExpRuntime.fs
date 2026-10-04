/// GC-mode QuoteLang RegExp constructor/prototype surface.
///
/// Regex bytecode execution already lives in JIT builtins. This layer keeps the
/// JS-visible constructor, prototype methods, and accessors on the JIT side as
/// well, so managed code does not read RegExp heap layout or coerce JS values.
module Js.QuoteLang.RegExpRuntime

open Microsoft.FSharp.Quotations
module JsHeap = Js.QuoteLang.JsHeap
module JsObjectDef = Js.QuoteLang.JsObjectDef

type RegExpPrototypeBrand = RegExpPrototypeBrand
type RegExpConstructorBrand = RegExpConstructorBrand
type RegExpStringIteratorPrototypeBrand = RegExpStringIteratorPrototypeBrand

let regexpPrototypeQuotation : Expr<JsHeap.Value> =
    <@
        let rec isUndefinedOrNull (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_

        and truthy (value: JsHeap.Value) =
            if isUndefinedOrNull value || value = JsHeap.bool false then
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

        and globalFn (name: JsHeap.Name) =
            JsHeap.get (JsHeap.globalThis()) name

        and isUndefined (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.undefined

        and isRegex (value: JsHeap.Value) =
            truthy (JsHeap.isRegex value)

        and regexSource (thisArg: JsHeap.Value) =
            let source = JsHeap.regexGetSource thisArg
            if source = JsHeap.undefined() then JsHeap.stringLiteral "(?:)" else source

        and regexFlagsValue (thisArg: JsHeap.Value) =
            JsHeap.regexGetFlagsBits thisArg

        and regexFlagsTextFromBits (flagValue: JsHeap.Value) =
            let flags = JsHeap.intValue flagValue &&& 127L
            let mutable text = JsHeap.stringLiteral ""
            if flags &&& 1L <> 0L then
                text <- JsHeap.concat text (JsHeap.stringLiteral "g")
            if flags &&& 2L <> 0L then
                text <- JsHeap.concat text (JsHeap.stringLiteral "i")
            if flags &&& 4L <> 0L then
                text <- JsHeap.concat text (JsHeap.stringLiteral "m")
            if flags &&& 8L <> 0L then
                text <- JsHeap.concat text (JsHeap.stringLiteral "s")
            text

        and regexFlagsText (thisArg: JsHeap.Value) =
            regexFlagsTextFromBits (regexFlagsValue thisArg)

        and regexCompile (source: JsHeap.Value) (flags: JsHeap.Value) =
            JsHeap.regexCompile source flags

        and regExpConstructor (_thisArg: JsHeap.Value) (pattern: JsHeap.Value) (flagsArg: JsHeap.Value) =
            let flagsProvided = not (isUndefined flagsArg)
            let patternIsRegex = isRegex pattern
            let source =
                if isUndefined pattern then
                    JsHeap.stringLiteral "(?:)"
                elif patternIsRegex && not flagsProvided then
                    regexSource pattern
                else
                    JsHeap.toString pattern
            let flags =
                if flagsProvided then
                    JsHeap.toString flagsArg
                elif patternIsRegex then
                    regexFlagsText pattern
                else
                    JsHeap.stringLiteral ""
            regexCompile source flags

        and regexToString (thisArg: JsHeap.Value) =
            JsHeap.concat
                (JsHeap.concat
                    (JsHeap.concat (JsHeap.stringLiteral "/") (regexSource thisArg))
                    (JsHeap.stringLiteral "/"))
                (regexFlagsText thisArg)

        and regexTest (thisArg: JsHeap.Value) (input: JsHeap.Value) =
            JsHeap.regexTest thisArg (JsHeap.toString input)

        and regexExec (thisArg: JsHeap.Value) (input: JsHeap.Value) =
            let str = JsHeap.toString input
            let isGlobal = JsHeap.regexIsGlobal thisArg
            let start =
                if truthy isGlobal then
                    JsHeap.regexGetLastIndex thisArg
                else
                    JsHeap.int 0L
            let result = JsHeap.regexExecFrom thisArg str start
            if result = JsHeap.null_() && truthy isGlobal then
                JsHeap.regexSetLastIndex thisArg (JsHeap.int 0L) |> ignore
            result

        and typeError (message: JsHeap.Value) =
            let error =
                JsHeap.newObjectWithPrototype
                    (JsHeap.runtimeContextGet Js.QuoteLang.CoroutineLayout.ContextSlot.typeErrorPrototype)
            JsHeap.defineOwnData error (JsHeap.nameLiteral "message") message |> ignore
            error

        and iteratorIdentity (thisArg: JsHeap.Value) =
            thisArg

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
                    (JsHeap.functionValue iteratorIdentity (JsHeap.nameLiteral "[Symbol.iterator]")) |> ignore
                JsHeap.setOwnPropertyFlagsByValue prototype (JsHeap.stringLiteral "@@1") 5L |> ignore
                JsHeap.arraySet created JsHeap.IteratorIntrinsic.iteratorPrototype prototype |> ignore
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.iteratorIntrinsics created |> ignore
                created

        and intrinsic (index: int64) =
            JsHeap.arrayGetIndex (iteratorIntrinsics ()) index

        and iteratorPrototype () =
            intrinsic JsHeap.IteratorIntrinsic.iteratorPrototype

        and iteratorResult (value: JsHeap.Value) (done_: bool) =
            let result = JsHeap.newObject()
            JsHeap.defineOwnData result (JsHeap.nameLiteral "value") value |> ignore
            JsHeap.defineOwnData result (JsHeap.nameLiteral "done") (JsHeap.bool done_) |> ignore
            result

        and iteratorKindOf (iterator: JsHeap.Value) =
            if JsHeap.kind iterator = JsHeap.ValueKind.object then
                let kindValue = JsHeap.hiddenGet iterator JsHeap.HiddenSlot.iteratorKind
                if JsHeap.kind kindValue = JsHeap.ValueKind.number then JsHeap.intValue kindValue else 0L
            else
                0L

        /// RegExp.prototype[Symbol.matchAll]: a RegExp String Iterator over a copy of
        /// the regexp (same source and flags, lastIndex carried over), so iterating
        /// does not disturb the regexp it was made from.
        and regexMatchAll (thisArg: JsHeap.Value) (input: JsHeap.Value) =
            if not (isRegex thisArg) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "RegExp.prototype[Symbol.matchAll] called on incompatible receiver"))
            else
                let str = JsHeap.toString input
                let matcher = regexCompile (regexSource thisArg) (regexFlagsText thisArg)
                JsHeap.regexSetLastIndex matcher (JsHeap.regexGetLastIndex thisArg) |> ignore
                let iterator =
                    JsHeap.newObjectWithPrototype
                        (intrinsic JsHeap.IteratorIntrinsic.regExpStringIteratorPrototype)
                JsHeap.hiddenSet iterator JsHeap.HiddenSlot.regExpIteratorRegex matcher |> ignore
                JsHeap.hiddenSet iterator JsHeap.HiddenSlot.regExpIteratorString str |> ignore
                JsHeap.hiddenSet iterator JsHeap.HiddenSlot.regExpIteratorDone (JsHeap.bool false) |> ignore
                JsHeap.hiddenSet iterator JsHeap.HiddenSlot.iteratorKind (JsHeap.int 41L) |> ignore
                iterator

        /// %RegExpStringIteratorPrototype%.next: lazy, one exec per step. An empty
        /// match advances lastIndex so the iteration terminates.
        and regexStringIteratorNext (thisArg: JsHeap.Value) =
            if iteratorKindOf thisArg <> 41L then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "next method called on incompatible receiver"))
            elif JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.regExpIteratorDone = JsHeap.bool true then
                iteratorResult (JsHeap.undefined()) true
            else
                let regex = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.regExpIteratorRegex
                let str = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.regExpIteratorString
                let result = regexExec regex str
                if result = JsHeap.null_() then
                    JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.regExpIteratorDone (JsHeap.bool true) |> ignore
                    iteratorResult (JsHeap.undefined()) true
                elif not (truthy (JsHeap.regexIsGlobal regex)) then
                    JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.regExpIteratorDone (JsHeap.bool true) |> ignore
                    // The match array of the exec primitive carries no position; a
                    // non-global regexp matches from 0, where `search` finds it.
                    JsHeap.set result (JsHeap.nameLiteral "index") (JsHeap.strSearchRegex str regex) |> ignore
                    JsHeap.set result (JsHeap.nameLiteral "input") str |> ignore
                    iteratorResult result false
                else
                    // A global match ends at lastIndex, so it starts its own length
                    // before that.
                    let matched = JsHeap.toString (JsHeap.getByValue result (JsHeap.int 0L))
                    let lastIndex = JsHeap.intValue (JsHeap.regexGetLastIndex regex)
                    let matchedLength = JsHeap.stringLength matched
                    JsHeap.set result (JsHeap.nameLiteral "index") (JsHeap.int (lastIndex - matchedLength)) |> ignore
                    JsHeap.set result (JsHeap.nameLiteral "input") str |> ignore
                    if matchedLength = 0L then
                        JsHeap.regexSetLastIndex regex (JsHeap.int (lastIndex + 1L)) |> ignore
                    iteratorResult result false

        let globalObj = JsHeap.globalThis()
        let managedRegExpCtor = JsHeap.get globalObj (JsHeap.nameLiteral "RegExp")
        let regExpProto = JsHeap.get managedRegExpCtor (JsHeap.nameLiteral "prototype")
        if not (isUndefinedOrNull regExpProto) then
            let regExpCtor = JsHeap.functionValue regExpConstructor (JsHeap.nameLiteral "RegExp")
            JsObjectDef.ofValue<RegExpConstructorBrand> regExpCtor
            |> JsObjectDef.defineProperty
                (JsHeap.nameLiteral "prototype")
                regExpProto
                false
                false
                false
            |> JsObjectDef.value
            |> ignore

            JsObjectDef.ofValue<RegExpPrototypeBrand> regExpProto
            |> JsObjectDef.defineProperty
                (JsHeap.nameLiteral "constructor")
                regExpCtor
                true
                false
                true
            |> JsObjectDef.value
            |> ignore

            JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "RegExp") regExpCtor |> ignore
            JsHeap.setGlobal (JsHeap.nameLiteral "RegExp") regExpCtor |> ignore

            let sourceGetter = JsHeap.functionValue regexSource (JsHeap.nameLiteral "RegExp.prototype.source.get")
            let flagsGetter = JsHeap.functionValue regexFlagsText (JsHeap.nameLiteral "RegExp.prototype.flags.get")
            JsObjectDef.ofValue<RegExpPrototypeBrand> regExpProto
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "toString")
                (JsHeap.nameLiteral "RegExp.prototype.toString")
                regexToString
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "test")
                (JsHeap.nameLiteral "RegExp.prototype.test")
                regexTest
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "exec")
                (JsHeap.nameLiteral "RegExp.prototype.exec")
                regexExec
            |> JsObjectDef.defineAccessor
                (JsHeap.nameLiteral "source")
                sourceGetter
                (JsHeap.undefined())
                false
                true
            |> JsObjectDef.defineAccessor
                (JsHeap.nameLiteral "flags")
                flagsGetter
                (JsHeap.undefined())
                false
                true
            |> JsObjectDef.value
            |> ignore

            // RegExp.prototype[Symbol.matchAll] and %RegExpStringIteratorPrototype%.
            let intrinsics = iteratorIntrinsics ()
            let regexIteratorProto = JsHeap.newObjectWithPrototype (iteratorPrototype ())
            JsObjectDef.ofValue<RegExpStringIteratorPrototypeBrand> regexIteratorProto
            |> JsObjectDef.defineProperty
                (JsHeap.nameLiteral "next")
                (JsHeap.functionValue regexStringIteratorNext (JsHeap.nameLiteral "next"))
                true
                false
                true
            |> JsObjectDef.defineProperty
                (JsHeap.nameLiteral "@@3")
                (JsHeap.stringLiteral "RegExp String Iterator")
                false
                false
                true
            |> JsObjectDef.value
            |> ignore
            JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.regExpStringIteratorPrototype regexIteratorProto |> ignore
            // Symbol.matchAll is the well-known symbol with id 0: property key "@@0".
            JsObjectDef.ofValue<RegExpPrototypeBrand> regExpProto
            |> JsObjectDef.defineProperty
                (JsHeap.nameLiteral "@@0")
                (JsHeap.functionValue regexMatchAll (JsHeap.nameLiteral "[Symbol.matchAll]"))
                true
                false
                true
            |> JsObjectDef.value
            |> ignore

        JsHeap.undefined()
    @>
