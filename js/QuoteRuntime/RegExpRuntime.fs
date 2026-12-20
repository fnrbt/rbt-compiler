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
                elif kind = JsHeap.ValueKind.bigint then JsHeap.bi_float_bits value <> 0L
                else true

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
            let flags = JsHeap.intValue flagValue &&& 255L
            if flags = 0L then JsHeap.stringLiteral ""
            elif flags = 1L then JsHeap.stringLiteral "g"
            elif flags = 2L then JsHeap.stringLiteral "i"
            elif flags = 3L then JsHeap.stringLiteral "gi"
            elif flags = 4L then JsHeap.stringLiteral "m"
            elif flags = 5L then JsHeap.stringLiteral "gm"
            elif flags = 6L then JsHeap.stringLiteral "im"
            elif flags = 7L then JsHeap.stringLiteral "gim"
            elif flags = 8L then JsHeap.stringLiteral "s"
            elif flags = 9L then JsHeap.stringLiteral "gs"
            elif flags = 10L then JsHeap.stringLiteral "is"
            elif flags = 11L then JsHeap.stringLiteral "gis"
            elif flags = 12L then JsHeap.stringLiteral "ms"
            elif flags = 13L then JsHeap.stringLiteral "gms"
            elif flags = 15L then JsHeap.stringLiteral "gims"
            elif flags = 16L then JsHeap.stringLiteral "y"
            elif flags = 17L then JsHeap.stringLiteral "gy"
            elif flags = 18L then JsHeap.stringLiteral "iy"
            elif flags = 19L then JsHeap.stringLiteral "giy"
            elif flags = 20L then JsHeap.stringLiteral "my"
            elif flags = 21L then JsHeap.stringLiteral "gmy"
            elif flags = 32L then JsHeap.stringLiteral "u"
            elif flags = 33L then JsHeap.stringLiteral "gu"
            elif flags = 34L then JsHeap.stringLiteral "iu"
            elif flags = 35L then JsHeap.stringLiteral "giu"
            elif flags = 36L then JsHeap.stringLiteral "mu"
            elif flags = 37L then JsHeap.stringLiteral "gmu"
            elif flags = 38L then JsHeap.stringLiteral "imu"
            elif flags = 39L then JsHeap.stringLiteral "gimu"
            elif flags = 40L then JsHeap.stringLiteral "su"
            elif flags = 41L then JsHeap.stringLiteral "gsu"
            elif flags = 48L then JsHeap.stringLiteral "uy"
            elif flags = 49L then JsHeap.stringLiteral "guy"
            elif flags = 64L then JsHeap.stringLiteral "v"
            elif flags = 65L then JsHeap.stringLiteral "gv"
            elif flags = 128L then JsHeap.stringLiteral "d"
            elif flags = 129L then JsHeap.stringLiteral "dg"
            else
                let mutable text = JsHeap.stringLiteral ""
                if flags &&& 128L <> 0L then
                    text <- JsHeap.concat text (JsHeap.stringLiteral "d")
                if flags &&& 1L <> 0L then
                    text <- JsHeap.concat text (JsHeap.stringLiteral "g")
                if flags &&& 2L <> 0L then
                    text <- JsHeap.concat text (JsHeap.stringLiteral "i")
                if flags &&& 4L <> 0L then
                    text <- JsHeap.concat text (JsHeap.stringLiteral "m")
                if flags &&& 8L <> 0L then
                    text <- JsHeap.concat text (JsHeap.stringLiteral "s")
                if flags &&& 32L <> 0L then
                    text <- JsHeap.concat text (JsHeap.stringLiteral "u")
                if flags &&& 64L <> 0L then
                    text <- JsHeap.concat text (JsHeap.stringLiteral "v")
                if flags &&& 16L <> 0L then
                    text <- JsHeap.concat text (JsHeap.stringLiteral "y")
                text

        and requireObject (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            if kind <> JsHeap.ValueKind.object && kind <> JsHeap.ValueKind.array
               && kind <> JsHeap.ValueKind.function_ && not (isRegex value) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "RegExp method called on non-object")) |> ignore

        // The public getter observes each property independently, in flag order.
        // Cloning a RegExp in the constructor instead reads [[OriginalFlags]].
        and regexFlagsText (thisArg: JsHeap.Value) =
            requireObject thisArg
            let mutable bits = 0L
            if truthy (JsHeap.getInvokingAccessors thisArg (JsHeap.nameLiteral "hasIndices")) then bits <- bits ||| 128L
            if truthy (JsHeap.getInvokingAccessors thisArg (JsHeap.nameLiteral "global")) then bits <- bits ||| 1L
            if truthy (JsHeap.getInvokingAccessors thisArg (JsHeap.nameLiteral "ignoreCase")) then bits <- bits ||| 2L
            if truthy (JsHeap.getInvokingAccessors thisArg (JsHeap.nameLiteral "multiline")) then bits <- bits ||| 4L
            if truthy (JsHeap.getInvokingAccessors thisArg (JsHeap.nameLiteral "dotAll")) then bits <- bits ||| 8L
            if truthy (JsHeap.getInvokingAccessors thisArg (JsHeap.nameLiteral "unicode")) then bits <- bits ||| 32L
            if truthy (JsHeap.getInvokingAccessors thisArg (JsHeap.nameLiteral "unicodeSets")) then bits <- bits ||| 64L
            if truthy (JsHeap.getInvokingAccessors thisArg (JsHeap.nameLiteral "sticky")) then bits <- bits ||| 16L
            regexFlagsTextFromBits (JsHeap.int bits)

        and regexCompile (source: JsHeap.Value) (flags: JsHeap.Value) =
            let compiled = JsHeap.regexCompile source flags
            if compiled = JsHeap.null_() then
                let realm = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.iteratorIntrinsics
                let error = JsHeap.newObjectWithPrototype (JsHeap.arrayGet realm JsHeap.IteratorIntrinsic.errorSyntaxPrototype)
                JsHeap.defineOwnData error (JsHeap.nameLiteral "message") (JsHeap.stringLiteral "Invalid regular expression group or assertion") |> ignore
                JsHeap.throwValue error
            else compiled

        and regExpConstructor (_thisArg: JsHeap.Value) (pattern: JsHeap.Value) (flagsArg: JsHeap.Value) =
            let flagsProvided = not (isUndefined flagsArg)
            let patternIsRegex = isRegex pattern
            let source =
                if isUndefined pattern then
                    JsHeap.stringLiteral "(?:)"
                elif patternIsRegex then
                    regexSource pattern
                else
                    JsHeap.toString pattern
            let flags =
                if flagsProvided then
                    JsHeap.toString flagsArg
                elif patternIsRegex then
                    regexFlagsTextFromBits (regexFlagsValue pattern)
                else
                    JsHeap.stringLiteral ""
            regexCompile source flags

        and regexToString (thisArg: JsHeap.Value) =
            requireObject thisArg
            let source = JsHeap.toString (JsHeap.getInvokingAccessors thisArg (JsHeap.nameLiteral "source"))
            let flags = JsHeap.toString (JsHeap.getInvokingAccessors thisArg (JsHeap.nameLiteral "flags"))
            let slash = JsHeap.stringLiteral "/"
            JsHeap.concat (JsHeap.concat slash source) (JsHeap.concat slash flags)

        and regexIsStateful (regex: JsHeap.Value) =
            JsHeap.intValue (regexFlagsValue regex) &&& 17L <> 0L

        and regexExec (thisArg: JsHeap.Value) (input: JsHeap.Value) =
            if not (isRegex thisArg) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "RegExp.prototype.exec called on incompatible receiver")) |> ignore
            let str = JsHeap.toString input
            let stateful = regexIsStateful thisArg
            if stateful && JsHeap.obj_integrity_level thisArg >= 3L then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Cannot assign to read only property 'lastIndex' of object")) |> ignore
            let start = if stateful then JsHeap.regexGetLastIndex thisArg else JsHeap.int 0L
            let result = (%JsHeap.regexExecResultQuotation) thisArg str start
            if result = JsHeap.null_() && stateful then
                JsHeap.regexSetLastIndex thisArg (JsHeap.int 0L) |> ignore
            result

        and installLegacyCapture (ctor: JsHeap.Value) (group: JsHeap.Value) =
            let getCapture (_receiver: JsHeap.Value) =
                let value = JsHeap.regex_legacy_capture (JsHeap.intValue group)
                if value = JsHeap.undefined() then JsHeap.stringLiteral "" else value
            // Assigning a numbered legacy capture has no effect, even in strict code.
            let setCapture (_receiver: JsHeap.Value) (_value: JsHeap.Value) = JsHeap.undefined()
            let key = JsHeap.concat (JsHeap.stringLiteral "$") (JsHeap.toString group)
            let getter = JsHeap.functionValue getCapture (JsHeap.nameLiteral "RegExp.legacyCapture.get")
            let setter = JsHeap.functionValue setCapture (JsHeap.nameLiteral "RegExp.legacyCapture.set")
            JsObjectDef.ofValue<RegExpConstructorBrand> getter
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "name") (JsHeap.concat (JsHeap.stringLiteral "get ") key) false false true
            |> JsObjectDef.value |> ignore
            JsObjectDef.ofValue<RegExpConstructorBrand> setter
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "name") (JsHeap.concat (JsHeap.stringLiteral "set ") key) false false true
            |> JsObjectDef.value |> ignore
            let desc = JsHeap.newObject()
            JsHeap.defineOwnData desc (JsHeap.nameLiteral "get") getter |> ignore
            JsHeap.defineOwnData desc (JsHeap.nameLiteral "set") setter |> ignore
            JsHeap.defineOwnData desc (JsHeap.nameLiteral "configurable") (JsHeap.bool true) |> ignore
            JsHeap.defineProperty ctor key desc |> ignore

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
                    iteratorResult result false
                else
                    let matched = JsHeap.toString (JsHeap.getByValue result (JsHeap.int 0L))
                    let lastIndex = JsHeap.intValue (JsHeap.regexGetLastIndex regex)
                    let matchedLength = JsHeap.stringLength matched
                    if matchedLength = 0L then
                        JsHeap.regexSetLastIndex regex (JsHeap.int (lastIndex + 1L)) |> ignore
                    iteratorResult result false

        let globalObj = JsHeap.globalThis()
        let managedRegExpCtor = JsHeap.get globalObj (JsHeap.nameLiteral "RegExp")
        let regExpProto = JsHeap.get managedRegExpCtor (JsHeap.nameLiteral "prototype")
        if not (isUndefinedOrNull regExpProto) then
            let regExpCtor = JsHeap.constructorValue regExpConstructor (JsHeap.nameLiteral "RegExp")
            JsObjectDef.ofValue<RegExpConstructorBrand> regExpCtor
            |> JsObjectDef.defineProperty
                (JsHeap.nameLiteral "prototype")
                regExpProto
                false
                false
                false
            |> JsObjectDef.value
            |> ignore
            let mutable capture = 1L
            while capture <= 9L do
                installLegacyCapture regExpCtor (JsHeap.int capture)
                capture <- capture + 1L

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
            let regexGlobal (receiver: JsHeap.Value) =
                if receiver = regExpProto then JsHeap.undefined()
                elif isRegex receiver then JsHeap.bool (JsHeap.intValue (regexFlagsValue receiver) &&& 1L <> 0L)
                else JsHeap.throwValue (typeError (JsHeap.stringLiteral "RegExp.prototype.global called on incompatible receiver"))
            let globalGetter = JsHeap.functionValue regexGlobal (JsHeap.nameLiteral "RegExp.prototype.global.get")
            let regexIgnoreCase (receiver: JsHeap.Value) =
                if receiver = regExpProto then JsHeap.undefined()
                elif isRegex receiver then JsHeap.bool (JsHeap.intValue (regexFlagsValue receiver) &&& 2L <> 0L)
                else JsHeap.throwValue (typeError (JsHeap.stringLiteral "RegExp.prototype.ignoreCase called on incompatible receiver"))
            let ignoreCaseGetter = JsHeap.functionValue regexIgnoreCase (JsHeap.nameLiteral "RegExp.prototype.ignoreCase.get")
            let regexMultiline (receiver: JsHeap.Value) =
                if receiver = regExpProto then JsHeap.undefined()
                elif isRegex receiver then JsHeap.bool (JsHeap.intValue (regexFlagsValue receiver) &&& 4L <> 0L)
                else JsHeap.throwValue (typeError (JsHeap.stringLiteral "RegExp.prototype.multiline called on incompatible receiver"))
            let multilineGetter = JsHeap.functionValue regexMultiline (JsHeap.nameLiteral "RegExp.prototype.multiline.get")
            let regexDotAll (receiver: JsHeap.Value) =
                if receiver = regExpProto then JsHeap.undefined()
                elif isRegex receiver then JsHeap.bool (JsHeap.intValue (regexFlagsValue receiver) &&& 8L <> 0L)
                else JsHeap.throwValue (typeError (JsHeap.stringLiteral "RegExp.prototype.dotAll called on incompatible receiver"))
            let dotAllGetter = JsHeap.functionValue regexDotAll (JsHeap.nameLiteral "RegExp.prototype.dotAll.get")
            let regexHasIndices (receiver: JsHeap.Value) =
                if receiver = regExpProto then JsHeap.undefined()
                elif isRegex receiver then JsHeap.bool (JsHeap.intValue (regexFlagsValue receiver) &&& 128L <> 0L)
                else JsHeap.throwValue (typeError (JsHeap.stringLiteral "RegExp.prototype.hasIndices called on incompatible receiver"))
            let hasIndicesGetter = JsHeap.functionValue regexHasIndices (JsHeap.nameLiteral "RegExp.prototype.hasIndices.get")
            let regexSticky (receiver: JsHeap.Value) =
                if receiver = regExpProto then JsHeap.undefined()
                elif isRegex receiver then JsHeap.bool (JsHeap.intValue (regexFlagsValue receiver) &&& 16L <> 0L)
                else JsHeap.throwValue (typeError (JsHeap.stringLiteral "RegExp.prototype.sticky called on incompatible receiver"))
            let stickyGetter = JsHeap.functionValue regexSticky (JsHeap.nameLiteral "RegExp.prototype.sticky.get")
            let regexUnicode (receiver: JsHeap.Value) =
                if receiver = regExpProto then JsHeap.undefined()
                elif isRegex receiver then JsHeap.bool (JsHeap.intValue (regexFlagsValue receiver) &&& 32L <> 0L)
                else JsHeap.throwValue (typeError (JsHeap.stringLiteral "RegExp.prototype.unicode called on incompatible receiver"))
            let unicodeGetter = JsHeap.functionValue regexUnicode (JsHeap.nameLiteral "RegExp.prototype.unicode.get")
            let regexUnicodeSets (receiver: JsHeap.Value) =
                if receiver = regExpProto then JsHeap.undefined()
                elif isRegex receiver then JsHeap.bool (JsHeap.intValue (regexFlagsValue receiver) &&& 64L <> 0L)
                else JsHeap.throwValue (typeError (JsHeap.stringLiteral "RegExp.prototype.unicodeSets called on incompatible receiver"))
            let unicodeSetsGetter = JsHeap.functionValue regexUnicodeSets (JsHeap.nameLiteral "RegExp.prototype.unicodeSets.get")
            JsObjectDef.ofValue<RegExpPrototypeBrand> regExpProto
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "toString")
                (JsHeap.nameLiteral "RegExp.prototype.toString")
                regexToString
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
            |> JsObjectDef.defineAccessor
                (JsHeap.nameLiteral "global")
                globalGetter
                (JsHeap.undefined())
                false
                true
            |> JsObjectDef.defineAccessor
                (JsHeap.nameLiteral "ignoreCase")
                ignoreCaseGetter
                (JsHeap.undefined())
                false
                true
            |> JsObjectDef.defineAccessor
                (JsHeap.nameLiteral "multiline")
                multilineGetter
                (JsHeap.undefined())
                false
                true
            |> JsObjectDef.defineAccessor
                (JsHeap.nameLiteral "dotAll")
                dotAllGetter
                (JsHeap.undefined())
                false
                true
            |> JsObjectDef.defineAccessor
                (JsHeap.nameLiteral "hasIndices")
                hasIndicesGetter
                (JsHeap.undefined())
                false
                true
            |> JsObjectDef.defineAccessor
                (JsHeap.nameLiteral "unicode")
                unicodeGetter
                (JsHeap.undefined())
                false
                true
            |> JsObjectDef.defineAccessor
                (JsHeap.nameLiteral "unicodeSets")
                unicodeSetsGetter
                (JsHeap.undefined())
                false
                true
            |> JsObjectDef.defineAccessor
                (JsHeap.nameLiteral "sticky")
                stickyGetter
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
