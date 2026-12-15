/// QuoteLang browser surface over the VM document's traced node objects.
/// The typed DOM bindings provide core node operations and event dispatch;
/// this installer supplies browser globals and the interfaces they extend.
module Js.QuoteLang.ThinDomRuntime

open Microsoft.FSharp.Quotations
module JsHeap = Js.QuoteLang.JsHeap
module JsArgs = Js.QuoteLang.JsArgs
module JsObjectDef = Js.QuoteLang.JsObjectDef
module JsClass = Js.QuoteLang.JsClass
module Float = Js.QuoteLang.Float
module HostBuffer = Js.QuoteLang.HostBuffer
module HostDom = Js.QuoteLang.HostDom
module HostTimer = Js.QuoteLang.HostTimer

type ThinDocumentBrand = ThinDocumentBrand
type ThinElementBrand = ThinElementBrand
type ThinEventTargetBrand = ThinEventTargetBrand
type ThinEventBrand = ThinEventBrand
type ThinCustomEventBrand = ThinCustomEventBrand
type ThinMouseEventBrand = ThinMouseEventBrand
type ThinKeyboardEventBrand = ThinKeyboardEventBrand
type ThinInputEventBrand = ThinInputEventBrand
type ThinPromiseRejectionEventBrand = ThinPromiseRejectionEventBrand
type ThinWheelEventBrand = ThinWheelEventBrand
type ThinMessageEventBrand = ThinMessageEventBrand
type ThinNodeBrand = ThinNodeBrand
type ThinDocumentFragmentBrand = ThinDocumentFragmentBrand
type ThinShadowRootBrand = ThinShadowRootBrand
type ThinHTMLElementBrand = ThinHTMLElementBrand
type ThinHTMLMediaElementBrand = ThinHTMLMediaElementBrand
type ThinHTMLVideoElementBrand = ThinHTMLVideoElementBrand
type ThinHTMLAudioElementBrand = ThinHTMLAudioElementBrand
type ThinTextBrand = ThinTextBrand
type ThinMediaSourceBrand = ThinMediaSourceBrand
type ThinSourceBufferBrand = ThinSourceBufferBrand
type ThinMediaErrorBrand = ThinMediaErrorBrand
type ThinTimeRangesBrand = ThinTimeRangesBrand
type ThinURLBrand = ThinURLBrand
type ThinURLSearchParamsBrand = ThinURLSearchParamsBrand
type ThinCustomElementRegistryBrand = ThinCustomElementRegistryBrand
type ThinMutationObserverBrand = ThinMutationObserverBrand
type ThinIntersectionObserverBrand = ThinIntersectionObserverBrand
type ThinIntersectionObserverEntryBrand = ThinIntersectionObserverEntryBrand
type ThinNodeFilterBrand = ThinNodeFilterBrand
type ThinTreeWalkerBrand = ThinTreeWalkerBrand
type ThinLocationBrand = ThinLocationBrand
type ThinHistoryBrand = ThinHistoryBrand
type ThinScreenBrand = ThinScreenBrand
type ThinNavigatorBrand = ThinNavigatorBrand
type ThinMediaCapabilitiesBrand = ThinMediaCapabilitiesBrand
type ThinBatteryManagerBrand = ThinBatteryManagerBrand
type ThinUserActivationBrand = ThinUserActivationBrand
type ThinCacheStorageBrand = ThinCacheStorageBrand
type ThinCacheBrand = ThinCacheBrand
type ThinTrustedTypesBrand = ThinTrustedTypesBrand
type ThinTrustedTypePolicyBrand = ThinTrustedTypePolicyBrand
type ThinMediaQueryListBrand = ThinMediaQueryListBrand
type ThinYtcsiBrand = ThinYtcsiBrand
type ThinDOMParserBrand = ThinDOMParserBrand
type ThinImageDataBrand = ThinImageDataBrand
type ThinCSSStyleDeclarationBrand = ThinCSSStyleDeclarationBrand

/// The operations table is published before this installer runs. Its closures
/// retain the shared table after the temporary global is removed.
let vmDomGlobalsQuotation : Expr<JsHeap.Value> = <@
    let vmOperations = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "__browserVmDomOperations")
    let nativePromiseCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Promise")
    // An exception reported and not canceled, for the host's diagnostics (VM documents): one
    // console-buffer line, `\u0001uncaught <script URL>\u0001<prefix><error>`, which the host takes
    // out of the page's console output and reports as an uncaught error
    // (EngineVm.classifyConsoleLine). The prefix is "(in promise) " for an unhandled rejection.
    let noteUncaughtWith (error: JsHeap.Value) (source: JsHeap.Value) (prefix: JsHeap.Value) =
        let shown =
            if JsHeap.kind error <> JsHeap.ValueKind.object then error
            else
                let message = JsHeap.getByStringInvokingAccessors error (JsHeap.stringLiteral "message")
                if JsHeap.hasException() then
                    JsHeap.takeException() |> ignore
                    error
                elif JsHeap.kind message <> JsHeap.ValueKind.string then error
                else
                    let name = JsHeap.getByStringInvokingAccessors error (JsHeap.stringLiteral "name")
                    if JsHeap.hasException() then JsHeap.takeException() |> ignore
                    let label = if JsHeap.kind name = JsHeap.ValueKind.string then name else JsHeap.stringLiteral "Error"
                    if JsHeap.stringLength message = 0L then label
                    else JsHeap.concat (JsHeap.concat label (JsHeap.stringLiteral ": ")) message
        JsHeap.consoleLogValue (JsHeap.stringLiteral "\u0001uncaught ") |> ignore
        // The URL only labels the report: a long one (reddit's 38 KB data: module) filled the
        // console buffer before the separator and the error, and the host showed the URL as
        // the error.
        if JsHeap.kind source = JsHeap.ValueKind.string then
            if JsHeap.stringLength source > 200L then
                JsHeap.consoleLogValue (JsHeap.stringSlice source 0L 200L) |> ignore
                JsHeap.consoleLogValue (JsHeap.stringLiteral "...") |> ignore
            else JsHeap.consoleLogValue source |> ignore
        JsHeap.consoleLogValue (JsHeap.stringLiteral "\u0001") |> ignore
        if JsHeap.kind prefix = JsHeap.ValueKind.string then JsHeap.consoleLogValue prefix |> ignore
        JsHeap.consoleLogValue shown |> ignore
        JsHeap.consoleLogNewline() |> ignore
        // Its stack, if it has one, on a line of its own the host keeps out of the page's
        // console (`\u0001stack <stack>`, EngineVm.classifyConsoleLine).
        if JsHeap.kind error = JsHeap.ValueKind.object then
            let stack = JsHeap.getByStringInvokingAccessors error (JsHeap.stringLiteral "stack")
            if JsHeap.hasException() then JsHeap.takeException() |> ignore
            elif JsHeap.kind stack = JsHeap.ValueKind.string then
                JsHeap.consoleLogValue (JsHeap.stringLiteral "\u0001stack ") |> ignore
                JsHeap.consoleLogValue (if JsHeap.stringLength stack > 4000L then JsHeap.stringSlice stack 0L 4000L else stack) |> ignore
                JsHeap.consoleLogNewline() |> ignore
        JsHeap.undefined()
    /// Report an uncaught exception on the VM window, including the script URL when known.
    /// The VM reports it to the host only if the ErrorEvent is not canceled.
    let reportException (error: JsHeap.Value) (source: JsHeap.Value) =
        let reporter = JsHeap.get vmOperations (JsHeap.nameLiteral "reportException")
        JsHeap.call2Protected reporter vmOperations error source |> ignore
        if JsHeap.hasException() then JsHeap.takeException() |> ignore
        JsHeap.undefined()
    let reportDomError (error: JsHeap.Value) =
        reportException error (JsHeap.undefined())
    // Executed only if native compilation fails. Keep the factory in this realm,
    // but obtain its prototype from the traced intrinsic array rather than the
    // page-replaceable global SyntaxError binding.
    let classicSyntaxError (_thisArg: JsHeap.Value) =
        let intrinsics = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.iteratorIntrinsics
        let prototype = JsHeap.arrayGet intrinsics JsHeap.IteratorIntrinsic.errorSyntaxPrototype
        let error = JsHeap.newObjectWithPrototype prototype
        let message = JsHeap.stringLiteral "Classic script compilation failed"
        JsHeap.defineOwnData error (JsHeap.nameLiteral "name") (JsHeap.stringLiteral "SyntaxError") |> ignore
        JsHeap.defineOwnData error (JsHeap.nameLiteral "message") message |> ignore
        JsHeap.defineOwnData error (JsHeap.nameLiteral "stack")
            (JsHeap.stringLiteral "SyntaxError: Classic script compilation failed") |> ignore
        error
    let classicSyntaxErrorFactory =
        JsHeap.functionValue classicSyntaxError (JsHeap.nameLiteral "BrowserDom.classicSyntaxError")
    let moduleSyntaxError (_thisArg: JsHeap.Value) =
        let intrinsics = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.iteratorIntrinsics
        let prototype = JsHeap.arrayGet intrinsics JsHeap.IteratorIntrinsic.errorSyntaxPrototype
        let error = JsHeap.newObjectWithPrototype prototype
        let message = JsHeap.stringLiteral "Module script compilation failed"
        JsHeap.defineOwnData error (JsHeap.nameLiteral "name") (JsHeap.stringLiteral "SyntaxError") |> ignore
        JsHeap.defineOwnData error (JsHeap.nameLiteral "message") message |> ignore
        JsHeap.defineOwnData error (JsHeap.nameLiteral "stack")
            (JsHeap.stringLiteral "SyntaxError: Module script compilation failed") |> ignore
        error
    let moduleSyntaxErrorFactory =
        JsHeap.functionValue moduleSyntaxError (JsHeap.nameLiteral "BrowserDom.moduleSyntaxError")
    let isUndefinedOrNull (value: JsHeap.Value) =
        let kind = JsHeap.kind value
        kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_

    let usable (value: JsHeap.Value) =
        not (isUndefinedOrNull value)

    let isObjectLike (value: JsHeap.Value) =
        let kind = JsHeap.kind value
        kind = JsHeap.ValueKind.object || kind = JsHeap.ValueKind.array || kind = JsHeap.ValueKind.function_

    let isFunction (value: JsHeap.Value) =
        JsHeap.kind value = JsHeap.ValueKind.function_

    let vmOp (name: JsHeap.Name) =
        let fn = JsHeap.get vmOperations name
        if JsHeap.kind fn = JsHeap.ValueKind.function_ then fn
        else JsHeap.throwValue (JsHeap.stringLiteral "Missing shared DOM operation")
    let vmCall0 (name: JsHeap.Name) =
        JsHeap.call0 (vmOp name) vmOperations
    let vmCall1 (name: JsHeap.Name) (arg: JsHeap.Value) =
        JsHeap.call1 (vmOp name) vmOperations arg
    let vmCall2 (name: JsHeap.Name) (a: JsHeap.Value) (b: JsHeap.Value) =
        JsHeap.call2 (vmOp name) vmOperations a b
    let vmCall3 (name: JsHeap.Name) (a: JsHeap.Value) (b: JsHeap.Value) (c: JsHeap.Value) =
        JsHeap.call3 (vmOp name) vmOperations a b c
    let vmNode (node: JsHeap.Value) =
        if JsHeap.kind node = JsHeap.ValueKind.object then node
        elif isUndefinedOrNull node then JsHeap.null_()
        else JsHeap.throwValue (JsHeap.stringLiteral "Shared DOM operation returned a non-node value")
    let domStringValue (value: JsHeap.Value) =
        if isObjectLike value then
            let toStringFn = JsHeap.get value (JsHeap.nameLiteral "toString")
            if isFunction toStringFn then
                let result = JsHeap.call0 toStringFn value
                if isObjectLike result then JsHeap.toString value else JsHeap.toString result
            else
                JsHeap.toString value
        else
            JsHeap.toString value

    let truthyValue (value: JsHeap.Value) =
        let kind = JsHeap.kind value
        if kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_ || kind = JsHeap.ValueKind.false_ then
            false
        elif kind = JsHeap.ValueKind.number then
            JsHeap.intValue value <> 0L
        elif kind = JsHeap.ValueKind.string then
            JsHeap.stringLength value > 0L
        else
            true

    let numericInt (value: JsHeap.Value) =
        if JsHeap.kind value = JsHeap.ValueKind.number then JsHeap.intValue value else 0L

    let lowerText (value: JsHeap.Value) =
        let text = domStringValue value
        let len = JsHeap.stringLength text
        let mutable out = JsHeap.stringLiteral ""
        let mutable i = 0L
        while i < len do
            let mutable code = JsHeap.stringCharCodeAt text i
            if code >= 65L && code <= 90L then
                code <- code + 32L
            out <- JsHeap.concat out (JsHeap.stringFromCodeUnit code)
            i <- i + 1L
        out

    let stringValueEquals (left: JsHeap.Value) (right: JsHeap.Value) =
        let leftText = JsHeap.toString left
        let rightText = JsHeap.toString right
        let leftLen = JsHeap.stringLength leftText
        let rightLen = JsHeap.stringLength rightText
        if leftLen <> rightLen then
            false
        else
            let mutable i = 0L
            let mutable equal = true
            while i < leftLen && equal do
                if JsHeap.stringCharCodeAt leftText i <> JsHeap.stringCharCodeAt rightText i then
                    equal <- false
                i <- i + 1L
            equal

    // Coerce to string and copy into a fresh shared-buffer chain (consumed managed-side).
    let textChainId (value: JsHeap.Value) =
        HostBuffer.id (HostBuffer.fromString (JsHeap.toString value))

    // Decode a UTF-8 shared-buffer chain into a JS string and release the chain
    // (the standard chain->string idiom; 0/negative chain = "").
    let textFromChain (chainId: int64) =
        if chainId <= 0L then JsHeap.stringLiteral ""
        else
            let chain = HostBuffer.ofInt chainId
            let len = HostBuffer.length chain
            let mutable out = JsHeap.stringLiteral ""
            let mutable i = 0L
            while i < len do
                let b0 = HostBuffer.byteAt chain i
                let mutable cp = b0
                if b0 >= 240L && i + 3L < len then
                    let b1 = HostBuffer.byteAt chain (i + 1L)
                    let b2 = HostBuffer.byteAt chain (i + 2L)
                    let b3 = HostBuffer.byteAt chain (i + 3L)
                    cp <- ((b0 &&& 7L) <<< 18) ||| ((b1 &&& 63L) <<< 12) ||| ((b2 &&& 63L) <<< 6) ||| (b3 &&& 63L)
                    i <- i + 4L
                elif b0 >= 224L && i + 2L < len then
                    let b1 = HostBuffer.byteAt chain (i + 1L)
                    let b2 = HostBuffer.byteAt chain (i + 2L)
                    cp <- ((b0 &&& 15L) <<< 12) ||| ((b1 &&& 63L) <<< 6) ||| (b2 &&& 63L)
                    i <- i + 3L
                elif b0 >= 192L && i + 1L < len then
                    let b1 = HostBuffer.byteAt chain (i + 1L)
                    cp <- ((b0 &&& 31L) <<< 6) ||| (b1 &&& 63L)
                    i <- i + 2L
                else
                    i <- i + 1L
                if cp > 65535L then
                    let scalar = cp - 65536L
                    out <- JsHeap.concat out (JsHeap.stringFromCodeUnit (55296L + (scalar >>> 10)))
                    out <- JsHeap.concat out (JsHeap.stringFromCodeUnit (56320L + (scalar &&& 1023L)))
                else
                    out <- JsHeap.concat out (JsHeap.stringFromCodeUnit cp)
            HostBuffer.release chain |> ignore
            out

    let textChain (value: JsHeap.Value) =
        HostBuffer.ofInt (textChainId value)

    let arrayBufferData (value: JsHeap.Value) =
        JsHeap.hiddenGet value JsHeap.HiddenSlot.arrayBufferData

    let byteChain (value: JsHeap.Value) =
        let byteLengthValue = (%JsHeap.sourceByteLengthQuotation) value
        let lengthValue = JsHeap.get value (JsHeap.nameLiteral "length")
        let mutable len =
            if JsHeap.kind byteLengthValue = JsHeap.ValueKind.number then
                JsHeap.intValue byteLengthValue
            elif JsHeap.kind lengthValue = JsHeap.ValueKind.number then
                JsHeap.intValue lengthValue
            else
                0L
        if len < 0L then
            len <- 0L
        let byteOffsetValue = (%JsHeap.sourceByteOffsetQuotation) value
        let byteOffset =
            if JsHeap.kind byteOffsetValue = JsHeap.ValueKind.number then
                JsHeap.intValue byteOffsetValue
            else
                0L
        let buffer = (%JsHeap.sourceBufferQuotation) value
        let bufferData =
            if usable buffer then arrayBufferData buffer else JsHeap.undefined()
        let directData = arrayBufferData value
        let directHostChainValue = JsHeap.hiddenGet value JsHeap.HiddenSlot.arrayBufferHostChain
        let bufferHostChainValue =
            if usable buffer then
                JsHeap.hiddenGet buffer JsHeap.HiddenSlot.arrayBufferHostChain
            else
                JsHeap.undefined()
        let directHostChainId =
            if JsHeap.kind directHostChainValue = JsHeap.ValueKind.number then JsHeap.intValue directHostChainValue else 0L
        let bufferHostChainId =
            if JsHeap.kind bufferHostChainValue = JsHeap.ValueKind.number then JsHeap.intValue bufferHostChainValue else 0L
        let hostChainId = if bufferHostChainId > 0L then bufferHostChainId else directHostChainId
        if not (usable bufferData) && not (usable directData) && hostChainId > 0L then
            let hostOffsetValue =
                if bufferHostChainId > 0L then
                    JsHeap.hiddenGet buffer JsHeap.HiddenSlot.arrayBufferHostOffset
                else
                    JsHeap.hiddenGet value JsHeap.HiddenSlot.arrayBufferHostOffset
            let hostOffset =
                if JsHeap.kind hostOffsetValue = JsHeap.ValueKind.number then JsHeap.intValue hostOffsetValue else 0L
            let chain = HostBuffer.ofInt hostChainId
            let start = hostOffset + (if bufferHostChainId > 0L then byteOffset else 0L)
            let chainLen = HostBuffer.length chain
            if start = 0L && len = chainLen && HostBuffer.retain chain <> 0L then
                chain
            elif start >= 0L && len >= 0L && start <= chainLen && len <= chainLen - start then
                HostBuffer.slice chain start len
            else
                let builder = HostBuffer.beginBuilder()
                let mutable ok = 1L
                let mutable i = 0L
                while i < len && ok <> 0L do
                    let sourceIndex = start + i
                    let byte = if sourceIndex >= 0L && sourceIndex < chainLen then HostBuffer.byteAt chain sourceIndex else 0L
                    ok <- HostBuffer.writeBuilderByte builder byte
                    i <- i + 1L
                if ok = 0L then
                    HostBuffer.abortBuilder builder |> ignore
                    HostBuffer.none()
                else
                    HostBuffer.commitBuilder builder
        else
            let source =
                if usable bufferData then bufferData
                elif usable directData then directData
                else value
            let sourceOffset = if usable bufferData then byteOffset else 0L
            let builder = HostBuffer.beginBuilder()
            let mutable ok = 1L
            let mutable i = 0L
            while i < len && ok <> 0L do
                let raw = JsHeap.getByValue source (JsHeap.int (sourceOffset + i))
                let byte = if JsHeap.kind raw = JsHeap.ValueKind.number then JsHeap.intValue raw else 0L
                ok <- HostBuffer.writeBuilderByte builder byte
                i <- i + 1L
            if ok = 0L then
                HostBuffer.abortBuilder builder |> ignore
                HostBuffer.none()
            else
                HostBuffer.commitBuilder builder

    let locationComponent (part: int64) =
        vmCall1 (JsHeap.nameLiteral "locationComponent") (JsHeap.int part)

    let stringValueStartsWith (left: JsHeap.Value) (prefix: JsHeap.Value) =
        let leftText = JsHeap.toString left
        let prefixText = JsHeap.toString prefix
        let leftLen = JsHeap.stringLength leftText
        let prefixLen = JsHeap.stringLength prefixText
        if prefixLen > leftLen then
            false
        else
            let mutable i = 0L
            let mutable equal = true
            while i < prefixLen && equal do
                if JsHeap.stringCharCodeAt leftText i <> JsHeap.stringCharCodeAt prefixText i then
                    equal <- false
                i <- i + 1L
            equal

    let stringValueIndexOf (left: JsHeap.Value) (needle: JsHeap.Value) =
        let leftText = JsHeap.toString left
        let needleText = JsHeap.toString needle
        let leftLen = JsHeap.stringLength leftText
        let needleLen = JsHeap.stringLength needleText
        if needleLen = 0L then
            0L
        elif needleLen > leftLen then
            -1L
        else
            let mutable found = -1L
            let mutable i = 0L
            while i <= leftLen - needleLen && found < 0L do
                let mutable j = 0L
                let mutable equal = true
                while j < needleLen && equal do
                    if JsHeap.stringCharCodeAt leftText (i + j) <> JsHeap.stringCharCodeAt needleText j then
                        equal <- false
                    j <- j + 1L
                if equal then
                    found <- i
                i <- i + 1L
            found

    let stringValueContains (left: JsHeap.Value) (needle: JsHeap.Value) =
        stringValueIndexOf left needle >= 0L

    let numberAfterMarkerOrNegative (text: JsHeap.Value) (marker: JsHeap.Value) =
        let raw = JsHeap.toString text
        let markerText = JsHeap.toString marker
        let start = stringValueIndexOf raw markerText
        if start < 0L then
            -1L
        else
            let len = JsHeap.stringLength raw
            let mutable i = start + JsHeap.stringLength markerText
            let mutable digits = 0L
            let mutable number = 0L
            let mutable reading = true
            while i < len && reading do
                let code = JsHeap.stringCharCodeAt raw i
                if code >= 48L && code <= 57L then
                    digits <- digits + 1L
                    if number < 1000000000L then
                        number <- number * 10L + (code - 48L)
                else
                    reading <- false
                i <- i + 1L
            if digits = 0L then -1L else number

    let stringIndexOfCharFrom (text: JsHeap.Value) (code: int64) (start: int64) =
        let len = JsHeap.stringLength text
        let mutable i = if start < 0L then 0L else start
        let mutable found = -1L
        while i < len && found < 0L do
            if JsHeap.stringCharCodeAt text i = code then
                found <- i
            i <- i + 1L
        found

    let stringIndexOfCharUntil (text: JsHeap.Value) (code: int64) (start: int64) (finish: int64) =
        let len = JsHeap.stringLength text
        let stop = if finish > len then len else finish
        let mutable i = if start < 0L then 0L else start
        let mutable found = -1L
        while i < stop && found < 0L do
            if JsHeap.stringCharCodeAt text i = code then
                found <- i
            i <- i + 1L
        found

    let stringLastIndexOfCharUntil (text: JsHeap.Value) (code: int64) (finish: int64) =
        let len = JsHeap.stringLength text
        let mutable i = (if finish > len then len else finish) - 1L
        let mutable found = -1L
        while i >= 0L && found < 0L do
            if JsHeap.stringCharCodeAt text i = code then
                found <- i
            i <- i - 1L
        found

    let customElementsRegistry () =
        JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "customElements")

    let customElementObservedListLike (value: JsHeap.Value) =
        let valueKind = JsHeap.kind value
        if valueKind = JsHeap.ValueKind.array then
            true
        elif isObjectLike value then
            let lengthValue = JsHeap.get value (JsHeap.nameLiteral "length")
            JsHeap.kind lengthValue = JsHeap.ValueKind.number && JsHeap.intValue lengthValue >= 0L
        else
            false

    let customElementObservedDescriptor (ctor: JsHeap.Value) (key: JsHeap.Value) =
        let mutable current = ctor
        let mutable descriptor = JsHeap.undefined()
        let mutable guard = 0L
        while isObjectLike current && not (usable descriptor) && guard < 32L do
            descriptor <- JsHeap.getOwnPropertyDescriptor current key
            if not (usable descriptor) then
                current <- JsHeap.prototypeOf current
            guard <- guard + 1L
        descriptor

    let customElementObservedValueFromDescriptor (descriptor: JsHeap.Value) (thisArg: JsHeap.Value) =
        if not (usable descriptor) then
            JsHeap.undefined()
        else
            let getter = JsHeap.get descriptor (JsHeap.nameLiteral "get")
            if isFunction getter then
                JsHeap.call0 getter thisArg
            else
                let value = JsHeap.get descriptor (JsHeap.nameLiteral "value")
                if usable value then value else JsHeap.undefined()

    let customElementObservedAttributes (ctor: JsHeap.Value) =
        let observedName = JsHeap.nameLiteral "observedAttributes"
        let observedKey = JsHeap.stringLiteral "observedAttributes"
        let observedByName = JsHeap.get ctor observedName
        if customElementObservedListLike observedByName then
            observedByName
        else
            let observedByValue = JsHeap.getByValue ctor observedKey
            if customElementObservedListLike observedByValue then
                observedByValue
            else
                let descriptor = customElementObservedDescriptor ctor observedKey
                let descriptorValue = customElementObservedValueFromDescriptor descriptor ctor
                if customElementObservedListLike descriptorValue then
                    descriptorValue
                else
                    JsHeap.undefined()

    let customElementObservedContains (ctor: JsHeap.Value) (name: JsHeap.Value) =
        let observed = customElementObservedAttributes ctor
        if not (usable observed) then
            false
        else
            let observedKind = JsHeap.kind observed
            let lengthValue = JsHeap.get observed (JsHeap.nameLiteral "length")
            let rawLength =
                if observedKind = JsHeap.ValueKind.array then
                    JsHeap.arrayLength observed
                elif JsHeap.kind lengthValue = JsHeap.ValueKind.number then
                    JsHeap.intValue lengthValue
                else
                    0L
            let length = if rawLength > 0L then rawLength else 0L
            let needle = lowerText name
            let mutable i = 0L
            let mutable found = false
            while i < length && not found do
                let itemValue =
                    if observedKind = JsHeap.ValueKind.array then
                        JsHeap.arrayGetIndex observed i
                    else
                        JsHeap.getByValue observed (JsHeap.int i)
                if stringValueEquals (lowerText itemValue) needle then
                    found <- true
                i <- i + 1L
            found

    let customElementCtorForElement (element: JsHeap.Value) =
        let registry = customElementsRegistry()
        if isObjectLike registry then
            let get = JsHeap.get registry (JsHeap.nameLiteral "get")
            if isFunction get then
                let tag =
                    vmCall1 (JsHeap.nameLiteral "tagName") element
                JsHeap.call1 get registry (lowerText tag)
            else JsHeap.undefined()
        else JsHeap.undefined()
    let customElementMaybeAttributeChanged (element: JsHeap.Value) (name: JsHeap.Value) (oldValue: JsHeap.Value) (newValue: JsHeap.Value) =
        let callback = JsHeap.get element (JsHeap.nameLiteral "attributeChangedCallback")
        if isFunction callback then
            let ctor = customElementCtorForElement element
            if isFunction ctor && customElementObservedContains ctor name then
                JsHeap.call3 callback element name oldValue newValue |> ignore
        JsHeap.undefined()

    let attributeValueOrNullNode (node: JsHeap.Value) (name: JsHeap.Value) =
        let value = vmCall2 (JsHeap.nameLiteral "getAttribute") node name
        if usable value then value else JsHeap.null_()

    // --- prototype chain: EventTarget <- Node <- Element <- HTMLElement, and
    //     Text under Node. Real JsClass ctors so polyfills can patch the protos
    //     (ShadyDOM/web-animations do prototype surgery) and instanceof works.
    let thinEventTargetCtor (thisArg: JsHeap.Value) = thisArg
    let thinNodeCtor (thisArg: JsHeap.Value) = thisArg
    // One constructor function per class: defineClass points the constructor's
    // `prototype` at the class prototype, so a constructor shared between two
    // classes ends up with the LAST class's prototype (and `instanceof` against
    // the earlier class, or patching its prototype, silently misses).
    let thinDocumentCtor (thisArg: JsHeap.Value) = thisArg
    let thinDocumentFragmentCtor (thisArg: JsHeap.Value) = thisArg
    let thinShadowRootCtor (thisArg: JsHeap.Value) = thisArg
    let thinElementCtor (thisArg: JsHeap.Value) = thisArg
    let thinHtmlElementCtor (thisArg: JsHeap.Value) = thisArg
    let thinMediaElementCtor (thisArg: JsHeap.Value) = thisArg
    let thinVideoElementCtor (thisArg: JsHeap.Value) = thisArg
    let thinAudioElementCtor (thisArg: JsHeap.Value) = thisArg
    let thinTextCtor (thisArg: JsHeap.Value) = thisArg

    let objectCtorGlobal = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Object")
    let objectPrototype = JsHeap.get objectCtorGlobal (JsHeap.nameLiteral "prototype")

    let prototypeForGlobal (name: JsHeap.Name) =
        let ctor = JsHeap.get (JsHeap.globalThis()) name
        let prototype = JsHeap.get ctor (JsHeap.nameLiteral "prototype")
        if isObjectLike prototype then prototype else JsHeap.null_()

    let constructorTarget (thisArg: JsHeap.Value) (ctorName: JsHeap.Name) =
        if isObjectLike thisArg then
            thisArg
        else
            let prototype = prototypeForGlobal ctorName
            if isObjectLike prototype then JsHeap.newObjectWithPrototype prototype else JsHeap.newObject()

    let domParserCtor (thisArg: JsHeap.Value) =
        constructorTarget thisArg (JsHeap.nameLiteral "DOMParser")

    let eventPreventDefault (thisArg: JsHeap.Value) =
        if JsHeap.get thisArg (JsHeap.nameLiteral "cancelable") = JsHeap.bool true then
            JsHeap.set thisArg (JsHeap.nameLiteral "defaultPrevented") (JsHeap.bool true) |> ignore
        JsHeap.undefined()

    let eventStopPropagation (thisArg: JsHeap.Value) =
        JsHeap.set thisArg (JsHeap.nameLiteral "cancelBubble") (JsHeap.bool true) |> ignore
        JsHeap.undefined()

    let eventStopImmediatePropagation (thisArg: JsHeap.Value) =
        JsHeap.set thisArg (JsHeap.nameLiteral "cancelBubble") (JsHeap.bool true) |> ignore
        JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.eventStopImmediatePropagation (JsHeap.bool true) |> ignore
        JsHeap.undefined()

    let eventComposedPath (thisArg: JsHeap.Value) =
        let result = JsHeap.newArray 0L
        let target = JsHeap.get thisArg (JsHeap.nameLiteral "target")
        if usable target then
            JsHeap.arrayPush result target |> ignore
        let path = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.eventDispatchPath
        if JsHeap.kind path = JsHeap.ValueKind.array then
            let len = JsHeap.arrayLength path
            let mutable i = 0L
            while i < len do
                JsHeap.arrayPush result (JsHeap.arrayGetIndex path i) |> ignore
                i <- i + 1L
        result

    let initEventObject (self: JsHeap.Value) (eventType: JsHeap.Value) (init: JsHeap.Value) =
        let initValue = if isObjectLike init then init else JsHeap.newObject()
        JsObjectDef.ofValue<ThinEventBrand> self
        |> JsObjectDef.defineData (JsHeap.nameLiteral "type") (JsHeap.toString eventType)
        |> JsObjectDef.defineData (JsHeap.nameLiteral "bubbles") (JsHeap.bool (truthyValue (JsHeap.get initValue (JsHeap.nameLiteral "bubbles"))))
        |> JsObjectDef.defineData (JsHeap.nameLiteral "cancelable") (JsHeap.bool (truthyValue (JsHeap.get initValue (JsHeap.nameLiteral "cancelable"))))
        |> JsObjectDef.defineData (JsHeap.nameLiteral "composed") (JsHeap.bool (truthyValue (JsHeap.get initValue (JsHeap.nameLiteral "composed"))))
        |> JsObjectDef.defineData (JsHeap.nameLiteral "defaultPrevented") (JsHeap.bool false)
        |> JsObjectDef.defineData (JsHeap.nameLiteral "target") (JsHeap.null_())
        |> JsObjectDef.defineData (JsHeap.nameLiteral "currentTarget") (JsHeap.null_())
        |> JsObjectDef.defineData (JsHeap.nameLiteral "eventPhase") (JsHeap.int 0L)
        |> JsObjectDef.defineData (JsHeap.nameLiteral "cancelBubble") (JsHeap.bool false)
        |> JsObjectDef.defineData (JsHeap.nameLiteral "timeStamp") (JsHeap.int (HostTimer.nowMs()))
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "preventDefault") (JsHeap.nameLiteral "Event.preventDefault") eventPreventDefault
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "stopPropagation") (JsHeap.nameLiteral "Event.stopPropagation") eventStopPropagation
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "stopImmediatePropagation") (JsHeap.nameLiteral "Event.stopImmediatePropagation") eventStopImmediatePropagation
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "composedPath") (JsHeap.nameLiteral "Event.composedPath") eventComposedPath
        |> JsObjectDef.value

    let eventCtor (thisArg: JsHeap.Value) (eventType: JsHeap.Value) (init: JsHeap.Value) =
        initEventObject (constructorTarget thisArg (JsHeap.nameLiteral "Event")) eventType init

    let customEventCtor (thisArg: JsHeap.Value) (eventType: JsHeap.Value) (init: JsHeap.Value) =
        let self = initEventObject (constructorTarget thisArg (JsHeap.nameLiteral "CustomEvent")) eventType init
        let detail =
            if isObjectLike init then
                let raw = JsHeap.get init (JsHeap.nameLiteral "detail")
                if usable raw then raw else JsHeap.null_()
            else
                JsHeap.null_()
        JsHeap.set self (JsHeap.nameLiteral "detail") detail |> ignore
        self

    /// new PromiseRejectionEvent(type, { promise, reason }).
    let promiseRejectionEventCtor (thisArg: JsHeap.Value) (eventType: JsHeap.Value) (init: JsHeap.Value) =
        let self = initEventObject (constructorTarget thisArg (JsHeap.nameLiteral "PromiseRejectionEvent")) eventType init
        if isObjectLike init then
            JsHeap.set self (JsHeap.nameLiteral "promise") (JsHeap.get init (JsHeap.nameLiteral "promise")) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "reason") (JsHeap.get init (JsHeap.nameLiteral "reason")) |> ignore
        self

    let uiEventCtor (ctorName: JsHeap.Name) (thisArg: JsHeap.Value) (eventType: JsHeap.Value) (init: JsHeap.Value) =
        let self = initEventObject (constructorTarget thisArg ctorName) eventType init
        let initValue = if isObjectLike init then init else JsHeap.newObject()
        let copyNumber name =
            let raw = JsHeap.get initValue name
            JsHeap.set self name (if JsHeap.kind raw = JsHeap.ValueKind.number then raw else JsHeap.int 0L) |> ignore
        let copyValue name fallback =
            let raw = JsHeap.get initValue name
            JsHeap.set self name (if usable raw then raw else fallback) |> ignore
        copyNumber (JsHeap.nameLiteral "clientX")
        copyNumber (JsHeap.nameLiteral "clientY")
        copyNumber (JsHeap.nameLiteral "screenX")
        copyNumber (JsHeap.nameLiteral "screenY")
        copyValue (JsHeap.nameLiteral "key") (JsHeap.stringLiteral "")
        copyValue (JsHeap.nameLiteral "code") (JsHeap.stringLiteral "")
        copyValue (JsHeap.nameLiteral "data") (JsHeap.null_())
        self

    let mouseEventCtor (thisArg: JsHeap.Value) (eventType: JsHeap.Value) (init: JsHeap.Value) =
        uiEventCtor (JsHeap.nameLiteral "MouseEvent") thisArg eventType init

    let keyboardEventCtor (thisArg: JsHeap.Value) (eventType: JsHeap.Value) (init: JsHeap.Value) =
        uiEventCtor (JsHeap.nameLiteral "KeyboardEvent") thisArg eventType init

    let inputEventCtor (thisArg: JsHeap.Value) (eventType: JsHeap.Value) (init: JsHeap.Value) =
        uiEventCtor (JsHeap.nameLiteral "InputEvent") thisArg eventType init

    let wheelEventCtor (thisArg: JsHeap.Value) (eventType: JsHeap.Value) (init: JsHeap.Value) =
        uiEventCtor (JsHeap.nameLiteral "WheelEvent") thisArg eventType init

    let messageEventCtor (thisArg: JsHeap.Value) (eventType: JsHeap.Value) (init: JsHeap.Value) =
        let self = uiEventCtor (JsHeap.nameLiteral "MessageEvent") thisArg eventType init
        if isObjectLike init then
            let data = JsHeap.get init (JsHeap.nameLiteral "data")
            let origin = JsHeap.get init (JsHeap.nameLiteral "origin")
            let source = JsHeap.get init (JsHeap.nameLiteral "source")
            JsHeap.set self (JsHeap.nameLiteral "data") (if usable data then data else JsHeap.null_()) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "origin") (if usable origin then origin else JsHeap.stringLiteral "") |> ignore
            JsHeap.set self (JsHeap.nameLiteral "source") (if usable source then source else JsHeap.null_()) |> ignore
        self

    let eventClass =
        JsClass.defineClass<ThinEventBrand, _> (JsHeap.nameLiteral "Event") eventCtor objectPrototype
    let eventProtoValue = eventClass |> JsClass.classPrototype |> JsClass.prototypeValue
    let customEventClass =
        JsClass.defineClass<ThinCustomEventBrand, _> (JsHeap.nameLiteral "CustomEvent") customEventCtor eventProtoValue
    let mouseEventClass =
        JsClass.defineClass<ThinMouseEventBrand, _> (JsHeap.nameLiteral "MouseEvent") mouseEventCtor eventProtoValue
    let keyboardEventClass =
        JsClass.defineClass<ThinKeyboardEventBrand, _> (JsHeap.nameLiteral "KeyboardEvent") keyboardEventCtor eventProtoValue
    let promiseRejectionEventClass =
        JsClass.defineClass<ThinPromiseRejectionEventBrand, _> (JsHeap.nameLiteral "PromiseRejectionEvent") promiseRejectionEventCtor eventProtoValue
    let inputEventClass =
        JsClass.defineClass<ThinInputEventBrand, _> (JsHeap.nameLiteral "InputEvent") inputEventCtor eventProtoValue
    let wheelEventClass =
        JsClass.defineClass<ThinWheelEventBrand, _> (JsHeap.nameLiteral "WheelEvent") wheelEventCtor eventProtoValue
    let messageEventClass =
        JsClass.defineClass<ThinMessageEventBrand, _> (JsHeap.nameLiteral "MessageEvent") messageEventCtor eventProtoValue

    let eventTargetClass =
        JsClass.defineClass<ThinEventTargetBrand, _> (JsHeap.nameLiteral "EventTarget") thinEventTargetCtor objectPrototype
    let eventTargetProtoValue = eventTargetClass |> JsClass.classPrototype |> JsClass.prototypeValue
    let nodeClass =
        JsClass.defineClass<ThinNodeBrand, _> (JsHeap.nameLiteral "Node") thinNodeCtor eventTargetProtoValue
        |> JsClass.defineStaticValue (JsHeap.nameLiteral "ELEMENT_NODE") (JsHeap.int 1L)
        |> JsClass.defineStaticValue (JsHeap.nameLiteral "ATTRIBUTE_NODE") (JsHeap.int 2L)
        |> JsClass.defineStaticValue (JsHeap.nameLiteral "TEXT_NODE") (JsHeap.int 3L)
        |> JsClass.defineStaticValue (JsHeap.nameLiteral "COMMENT_NODE") (JsHeap.int 8L)
        |> JsClass.defineStaticValue (JsHeap.nameLiteral "DOCUMENT_NODE") (JsHeap.int 9L)
        |> JsClass.defineStaticValue (JsHeap.nameLiteral "DOCUMENT_FRAGMENT_NODE") (JsHeap.int 11L)
        |> JsClass.defineStaticValue (JsHeap.nameLiteral "DOCUMENT_POSITION_PRECEDING") (JsHeap.int 2L)
        |> JsClass.defineStaticValue (JsHeap.nameLiteral "DOCUMENT_POSITION_FOLLOWING") (JsHeap.int 4L)
        |> JsClass.defineStaticValue (JsHeap.nameLiteral "DOCUMENT_POSITION_CONTAINS") (JsHeap.int 8L)
        |> JsClass.defineStaticValue (JsHeap.nameLiteral "DOCUMENT_POSITION_CONTAINED_BY") (JsHeap.int 16L)
    let nodeProtoValue = nodeClass |> JsClass.classPrototype |> JsClass.prototypeValue
    let documentFragmentClass =
        JsClass.defineClass<ThinDocumentFragmentBrand, _> (JsHeap.nameLiteral "DocumentFragment") thinDocumentFragmentCtor nodeProtoValue
    let documentFragmentProtoValue = documentFragmentClass |> JsClass.classPrototype |> JsClass.prototypeValue
    let shadowRootClass =
        JsClass.defineClass<ThinShadowRootBrand, _> (JsHeap.nameLiteral "ShadowRoot") thinShadowRootCtor documentFragmentProtoValue
    let shadowRootProtoValue = shadowRootClass |> JsClass.classPrototype |> JsClass.prototypeValue
    let elementClass =
        JsClass.defineClass<ThinElementBrand, _> (JsHeap.nameLiteral "Element") thinElementCtor nodeProtoValue
    let elementProtoChainValue = elementClass |> JsClass.classPrototype |> JsClass.prototypeValue
    let htmlElementClass =
        JsClass.defineClass<ThinHTMLElementBrand, _> (JsHeap.nameLiteral "HTMLElement") thinHtmlElementCtor elementProtoChainValue
    let htmlElementProtoValue = htmlElementClass |> JsClass.classPrototype |> JsClass.prototypeValue
    let htmlMediaElementClass =
        JsClass.defineClass<ThinHTMLMediaElementBrand, _> (JsHeap.nameLiteral "HTMLMediaElement") thinMediaElementCtor htmlElementProtoValue
    let htmlMediaElementProtoValue = htmlMediaElementClass |> JsClass.classPrototype |> JsClass.prototypeValue
    let htmlVideoElementClass =
        JsClass.defineClass<ThinHTMLVideoElementBrand, _> (JsHeap.nameLiteral "HTMLVideoElement") thinVideoElementCtor htmlMediaElementProtoValue
    let htmlVideoElementProtoValue = htmlVideoElementClass |> JsClass.classPrototype |> JsClass.prototypeValue
    let htmlAudioElementClass =
        JsClass.defineClass<ThinHTMLAudioElementBrand, _> (JsHeap.nameLiteral "HTMLAudioElement") thinAudioElementCtor htmlMediaElementProtoValue
    let htmlAudioElementProtoValue = htmlAudioElementClass |> JsClass.classPrototype |> JsClass.prototypeValue
    let textClass =
        JsClass.defineClass<ThinTextBrand, _> (JsHeap.nameLiteral "Text") thinTextCtor nodeProtoValue
    let textProtoValue = textClass |> JsClass.classPrototype |> JsClass.prototypeValue
    let documentClass =
        JsClass.defineClass<ThinDocumentBrand, _> (JsHeap.nameLiteral "Document") thinDocumentCtor nodeProtoValue
    let documentProtoValue = documentClass |> JsClass.classPrototype |> JsClass.prototypeValue
    let domParserClass =
        JsClass.defineClass<ThinDOMParserBrand, _> (JsHeap.nameLiteral "DOMParser") domParserCtor objectPrototype
    let domParserProtoValue = domParserClass |> JsClass.classPrototype |> JsClass.prototypeValue

    // Base prototype for HTML tags without a more specific interface.
    let elementProto = htmlElementProtoValue
    let isShadowRootWrapper (value: JsHeap.Value) =
        usable (JsHeap.hiddenGet value JsHeap.HiddenSlot.shadowHost)
        || (isObjectLike value
            && stringValueEquals (vmCall1 (JsHeap.nameLiteral "tagName") value) (JsHeap.stringLiteral "#shadow-root"))

    let mediaPrototypeForTag (tagName: JsHeap.Value) =
        let lower = lowerText tagName
        if stringValueEquals lower (JsHeap.stringLiteral "video") then
            htmlVideoElementProtoValue
        elif stringValueEquals lower (JsHeap.stringLiteral "audio") then
            htmlAudioElementProtoValue
        else
            // The prototypes of the other element interfaces (HTMLDivElement, HTMLIFrameElement,
            // ...), by lower-case tag: filled by elementInterfacesQuotation, run after this install.
            let table = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "__browserElementPrototypes")
            if isObjectLike table then
                let proto = JsHeap.getOwnValueByKey table lower
                if isObjectLike proto then proto else elementProto
            else elementProto

    let tagNameIsMedia (tagName: JsHeap.Value) =
        let lower = lowerText tagName
        stringValueEquals lower (JsHeap.stringLiteral "video")
        || stringValueEquals lower (JsHeap.stringLiteral "audio")
    let nodeTagLowerValue (node: JsHeap.Value) =
        lowerText (vmCall1 (JsHeap.nameLiteral "tagName") node)
    let nodeKindValue (node: JsHeap.Value) =
        JsHeap.intValue (vmCall1 (JsHeap.nameLiteral "nodeType") node)

    let timeRangesZero (_thisArg: JsHeap.Value) (_index: JsHeap.Value) =
        JsHeap.int 0L

    let timeRangesStart (thisArg: JsHeap.Value) (index: JsHeap.Value) =
        let len = JsHeap.intValue (JsHeap.get thisArg (JsHeap.nameLiteral "length"))
        let idx = JsHeap.intValue index
        if len > 0L && idx = 0L then JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.timeRangeStart
        else JsHeap.int 0L

    let timeRangesEnd (thisArg: JsHeap.Value) (index: JsHeap.Value) =
        let len = JsHeap.intValue (JsHeap.get thisArg (JsHeap.nameLiteral "length"))
        let idx = JsHeap.intValue index
        if len > 0L && idx = 0L then JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.timeRangeEnd
        else JsHeap.int 0L

    let emptyTimeRanges () =
        JsObjectDef.ofValue<ThinTimeRangesBrand> (JsHeap.newObject())
        |> JsObjectDef.defineData (JsHeap.nameLiteral "length") (JsHeap.int 0L)
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "start") (JsHeap.nameLiteral "TimeRanges.start") timeRangesZero
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "end") (JsHeap.nameLiteral "TimeRanges.end") timeRangesZero
        |> JsObjectDef.value

    let singleTimeRanges (startVal: JsHeap.Value) (endVal: JsHeap.Value) =
        let tr =
            JsObjectDef.ofValue<ThinTimeRangesBrand> (JsHeap.newObject())
            |> JsObjectDef.defineData (JsHeap.nameLiteral "length") (JsHeap.int 1L)
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "start") (JsHeap.nameLiteral "TimeRanges.start") timeRangesStart
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "end") (JsHeap.nameLiteral "TimeRanges.end") timeRangesEnd
            |> JsObjectDef.value
        JsHeap.hiddenSet tr JsHeap.HiddenSlot.timeRangeStart startVal |> ignore
        JsHeap.hiddenSet tr JsHeap.HiddenSlot.timeRangeEnd endVal |> ignore
        tr

    let initMediaElementSurface (element: JsHeap.Value) =
        if isObjectLike element then
            JsObjectDef.ofValue<ThinHTMLMediaElementBrand> element
            |> JsObjectDef.defineData (JsHeap.nameLiteral "readyState") (JsHeap.int 0L)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "currentTime") (JsHeap.int 0L)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "duration") (JsHeap.int 0L)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "paused") (JsHeap.bool true)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "ended") (JsHeap.bool false)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "networkState") (JsHeap.int 0L)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "seeking") (JsHeap.bool false)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "muted") (JsHeap.bool (usable (attributeValueOrNullNode element (JsHeap.stringLiteral "muted"))))
            |> JsObjectDef.defineData (JsHeap.nameLiteral "volume") (JsHeap.int 1L)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "playbackRate") (JsHeap.int 1L)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "defaultPlaybackRate") (JsHeap.int 1L)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "controls") (JsHeap.bool false)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "preload") (JsHeap.stringLiteral "metadata")
            |> JsObjectDef.defineData (JsHeap.nameLiteral "playsInline") (JsHeap.bool (usable (attributeValueOrNullNode element (JsHeap.stringLiteral "playsinline"))))
            |> JsObjectDef.defineData (JsHeap.nameLiteral "webkitPlaysInline") (JsHeap.bool false)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "crossOrigin") (JsHeap.null_())
            |> JsObjectDef.defineData (JsHeap.nameLiteral "currentSrc") (JsHeap.stringLiteral "")
            |> JsObjectDef.defineData (JsHeap.nameLiteral "mediaKeys") (JsHeap.null_())
            |> JsObjectDef.defineData (JsHeap.nameLiteral "buffered") (emptyTimeRanges())
            |> JsObjectDef.defineData (JsHeap.nameLiteral "seekable") (emptyTimeRanges())
            |> JsObjectDef.defineData (JsHeap.nameLiteral "played") (emptyTimeRanges())
            |> JsObjectDef.defineData (JsHeap.nameLiteral "videoWidth") (JsHeap.int 0L)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "videoHeight") (JsHeap.int 0L)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "error") (JsHeap.null_())
            |> JsObjectDef.defineData (JsHeap.nameLiteral "disableRemotePlayback") (JsHeap.bool false)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "disablePictureInPicture") (JsHeap.bool false)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "webkitCurrentPlaybackTargetIsWireless") (JsHeap.bool false)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "webkitPresentationMode") (JsHeap.stringLiteral "inline")
            |> JsObjectDef.value
            |> ignore
        element
    let initializeNode (_thisArg: JsHeap.Value) (node: JsHeap.Value) =
        if isObjectLike node
           && JsHeap.hiddenGet node JsHeap.HiddenSlot.domInitialized <> JsHeap.bool true then
            let kind = nodeKindValue node
            let isHtml =
                kind = 1L && stringValueEquals (vmCall1 (JsHeap.nameLiteral "namespace") node)
                    (JsHeap.stringLiteral "http://www.w3.org/1999/xhtml")
            let prototype =
                if kind = 9L then documentProtoValue
                elif kind = 3L || kind = 8L then textProtoValue
                elif kind = 11L then
                    if isShadowRootWrapper node then shadowRootProtoValue
                    else documentFragmentProtoValue
                elif kind = 1L then
                    if isHtml then
                        mediaPrototypeForTag (vmCall1 (JsHeap.nameLiteral "tagName") node)
                    else elementProtoChainValue
                else nodeProtoValue
            JsHeap.setPrototype node prototype |> ignore
            JsHeap.hiddenSet node JsHeap.HiddenSlot.domInitialized (JsHeap.bool true) |> ignore
            if kind = 1L && isHtml && tagNameIsMedia (vmCall1 (JsHeap.nameLiteral "tagName") node) then
                initMediaElementSurface node |> ignore
        node

    let elementSetAttribute (thisArg: JsHeap.Value) (name: JsHeap.Value) (value: JsHeap.Value) =
        let attrName = lowerText name
        let attrValue = JsHeap.toString value
        let oldValue = attributeValueOrNullNode thisArg attrName
        vmCall3 (JsHeap.nameLiteral "setAttribute") thisArg attrName attrValue |> ignore
        if stringValueEquals attrName (JsHeap.stringLiteral "loop") && tagNameIsMedia (nodeTagLowerValue thisArg) then
            vmCall2 (JsHeap.nameLiteral "mediaLoop") thisArg (JsHeap.bool true) |> ignore
        customElementMaybeAttributeChanged thisArg attrName oldValue attrValue |> ignore
        JsHeap.undefined ()

    let localNameFromQualifiedName (name: JsHeap.Value) =
        let raw = JsHeap.toString name
        let len = JsHeap.stringLength raw
        let mutable i = 0L
        let mutable colon = -1L
        while i < len do
            if JsHeap.stringCharCodeAt raw i = 58L then
                colon <- i
            i <- i + 1L
        if colon >= 0L && colon + 1L < len then
            JsHeap.stringSlice raw (colon + 1L) (len - colon - 1L)
        else
            raw

    let elementRemoveAttribute (thisArg: JsHeap.Value) (name: JsHeap.Value) =
        let attrName = lowerText name
        let oldValue = attributeValueOrNullNode thisArg attrName
        vmCall2 (JsHeap.nameLiteral "removeAttribute") thisArg attrName |> ignore
        if stringValueEquals attrName (JsHeap.stringLiteral "loop") && tagNameIsMedia (nodeTagLowerValue thisArg) then
            vmCall2 (JsHeap.nameLiteral "mediaLoop") thisArg (JsHeap.bool false) |> ignore
        customElementMaybeAttributeChanged thisArg attrName oldValue (JsHeap.null_()) |> ignore
        JsHeap.undefined ()

    let elementRemoveAttributeNS (thisArg: JsHeap.Value) (_ns: JsHeap.Value) (localName: JsHeap.Value) =
        elementRemoveAttribute thisArg (localNameFromQualifiedName localName)

    /// On the VM the listeners are the F# EventTarget's (engine/dom/Events.fs): the event goes
    /// through the target's dispatchEvent, made by the page's Event constructor.
    let dispatchSimpleEvent (target: JsHeap.Value) (eventType: JsHeap.Value) =
        let ctor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Event")
        let dispatch = JsHeap.get target (JsHeap.nameLiteral "dispatchEvent")
        if isFunction ctor && isFunction dispatch then
            let proto = JsHeap.get ctor (JsHeap.nameLiteral "prototype")
            let created = JsHeap.call2Protected ((%JsHeap.constructTargetQuotation) ctor) (JsHeap.newObjectWithPrototype proto) eventType (JsHeap.newObject())
            if JsHeap.hasException() then reportDomError (JsHeap.takeException()) |> ignore
            else
                JsHeap.call1Protected dispatch target created |> ignore
                if JsHeap.hasException() then reportDomError (JsHeap.takeException()) |> ignore
        JsHeap.undefined()

    // --- read delegates + text accessors (second pass so the closures can
    //     reference the now-bound prototypes) ---
    let getAttributeMethod (thisArg: JsHeap.Value) (name: JsHeap.Value) =
        attributeValueOrNullNode thisArg (JsHeap.toString name)

    let getAttributeNSMethod (thisArg: JsHeap.Value) (_ns: JsHeap.Value) (localName: JsHeap.Value) =
        attributeValueOrNullNode thisArg (localNameFromQualifiedName localName)

    let attributeNamesArray (thisArg: JsHeap.Value) =
        vmCall1 (JsHeap.nameLiteral "attributeNames") thisArg

    let attributeObjectsArray (thisArg: JsHeap.Value) =
        let names = attributeNamesArray thisArg
        let result = JsHeap.newArray 0L
        let count = JsHeap.arrayLength names
        let mutable i = 0L
        while i < count do
            let name = JsHeap.arrayGetIndex names i
            let value = attributeValueOrNullNode thisArg name
            let attr =
                JsObjectDef.ofValue<ThinElementBrand> (JsHeap.newObject())
                |> JsObjectDef.defineData (JsHeap.nameLiteral "name") name
                |> JsObjectDef.defineData (JsHeap.nameLiteral "nodeName") name
                |> JsObjectDef.defineData (JsHeap.nameLiteral "value") value
                |> JsObjectDef.defineData (JsHeap.nameLiteral "nodeValue") value
                |> JsObjectDef.defineData (JsHeap.nameLiteral "specified") (JsHeap.bool true)
                |> JsObjectDef.value
            JsHeap.arrayPush result attr |> ignore
            i <- i + 1L
        result

    let elementGetAttributeNames (thisArg: JsHeap.Value) =
        attributeNamesArray thisArg

    let elementAttributesGetter (thisArg: JsHeap.Value) =
        attributeObjectsArray thisArg

    let textContentGetter (thisArg: JsHeap.Value) =
        vmCall1 (JsHeap.nameLiteral "textContent") thisArg

    let textContentSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        vmCall2 (JsHeap.nameLiteral "setTextContent") thisArg (JsHeap.toString value) |> ignore
        JsHeap.undefined ()

    let nodeValueGetter (thisArg: JsHeap.Value) =
        let kind = nodeKindValue thisArg
        if kind = 3L || kind = 8L then textContentGetter thisArg else JsHeap.null_()

    let nodeValueSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        let kind = nodeKindValue thisArg
        if kind = 3L || kind = 8L then
            textContentSetter thisArg (if usable value then JsHeap.toString value else JsHeap.stringLiteral "")
        else JsHeap.undefined ()

    let characterDataSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        textContentSetter thisArg (if value = JsHeap.null_() then JsHeap.stringLiteral "" else JsHeap.toString value)

    let parentNodeGetter (thisArg: JsHeap.Value) =
        if isShadowRootWrapper thisArg then JsHeap.null_()
        else vmNode (vmCall1 (JsHeap.nameLiteral "parent") thisArg)

    let childCountValue (node: JsHeap.Value) =
        JsHeap.intValue (vmCall1 (JsHeap.nameLiteral "childCount") node)
    let childAtValue (node: JsHeap.Value) (index: int64) =
        vmNode (vmCall2 (JsHeap.nameLiteral "childAt") node (JsHeap.int index))

    let childSnapshot (node: JsHeap.Value) (elementsOnly: bool) =
        vmCall2 (JsHeap.nameLiteral "childSnapshot") node (JsHeap.bool elementsOnly)

    let childNodesGetter (thisArg: JsHeap.Value) = childSnapshot thisArg false
    let childrenGetter (thisArg: JsHeap.Value) = childSnapshot thisArg true

    let childElementCountGetter (thisArg: JsHeap.Value) =
        JsHeap.int (JsHeap.arrayLength (childrenGetter thisArg))

    // Scoped queries return shared nodes directly.
    let elementQuerySelector (thisArg: JsHeap.Value) (selector: JsHeap.Value) =
        vmNode (vmCall2 (JsHeap.nameLiteral "querySelector") thisArg (JsHeap.toString selector))

    let elementMatches (thisArg: JsHeap.Value) (selector: JsHeap.Value) =
        vmCall2 (JsHeap.nameLiteral "matches") thisArg (JsHeap.toString selector)

    let queryAllToArray (node: JsHeap.Value) (mode: int64) (arg: JsHeap.Value) =
        let selector =
            if mode = 1L then JsHeap.toString arg
            elif mode = 2L then JsHeap.concat (JsHeap.stringLiteral ".") (JsHeap.toString arg)
            else JsHeap.toString arg
        vmCall2 (JsHeap.nameLiteral "querySelectorAll") node selector

    let elementQuerySelectorAll (thisArg: JsHeap.Value) (selector: JsHeap.Value) =
        queryAllToArray thisArg 0L selector

    let elementGetElementsByTagName (thisArg: JsHeap.Value) (tag: JsHeap.Value) =
        queryAllToArray thisArg 1L tag

    let elementGetElementsByClassName (thisArg: JsHeap.Value) (cls: JsHeap.Value) =
        queryAllToArray thisArg 2L cls

    let elementHasAttributes (thisArg: JsHeap.Value) =
        JsHeap.bool (JsHeap.arrayLength (attributeNamesArray thisArg) > 0L)

    // Reflected values on generic elements; typed form controls override them.
    let isTag (tag: JsHeap.Value) (name: JsHeap.Value) = stringValueEquals tag name
    let isFormControlTag (tag: JsHeap.Value) =
        isTag tag (JsHeap.stringLiteral "input") || isTag tag (JsHeap.stringLiteral "textarea") || isTag tag (JsHeap.stringLiteral "select")
    let inputTypeIsCheckable (thisArg: JsHeap.Value) =
        let typ = attributeValueOrNullNode thisArg (JsHeap.stringLiteral "type")
        usable typ && (stringValueEquals (lowerText typ) (JsHeap.stringLiteral "checkbox")
                       || stringValueEquals (lowerText typ) (JsHeap.stringLiteral "radio"))
    let attributeOr (thisArg: JsHeap.Value) (name: JsHeap.Value) (fallback: JsHeap.Value) =
        let value = attributeValueOrNullNode thisArg name
        if usable value then value else fallback

    let formValueGetter (thisArg: JsHeap.Value) =
        let tag = nodeTagLowerValue thisArg
        if isTag tag (JsHeap.stringLiteral "input") && inputTypeIsCheckable thisArg then
            attributeOr thisArg (JsHeap.stringLiteral "value") (JsHeap.stringLiteral "on")
        elif isFormControlTag tag then
            if isTag tag (JsHeap.stringLiteral "textarea") then JsHeap.getInvokingAccessors thisArg (JsHeap.nameLiteral "textContent")
            else attributeOr thisArg (JsHeap.stringLiteral "value") (JsHeap.stringLiteral "")
        elif isTag tag (JsHeap.stringLiteral "option") then
            attributeOr thisArg (JsHeap.stringLiteral "value") (JsHeap.getInvokingAccessors thisArg (JsHeap.nameLiteral "textContent"))
        elif isTag tag (JsHeap.stringLiteral "button") || isTag tag (JsHeap.stringLiteral "data") || isTag tag (JsHeap.stringLiteral "param") then
            attributeOr thisArg (JsHeap.stringLiteral "value") (JsHeap.stringLiteral "")
        else
            JsHeap.undefined ()

    let formValueSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        elementSetAttribute thisArg (JsHeap.stringLiteral "value") (JsHeap.toString value)

    let checkedGetter (thisArg: JsHeap.Value) =
        JsHeap.bool (usable (attributeValueOrNullNode thisArg (JsHeap.stringLiteral "checked")))

    let checkedSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        let kind = JsHeap.kind value
        let on =
            kind = JsHeap.ValueKind.true_
            || (kind = JsHeap.ValueKind.string && JsHeap.stringLength value > 0L)
            || (kind = JsHeap.ValueKind.number
                && (JsHeap.float64Bits value &&& 9223372036854775807L) <> 0L
                && (JsHeap.float64Bits value &&& 9223372036854775807L) <= 9218868437227405312L)
            || kind = JsHeap.ValueKind.object || kind = JsHeap.ValueKind.array
            || kind = JsHeap.ValueKind.function_ || kind = JsHeap.ValueKind.other
        if on then
            elementSetAttribute thisArg (JsHeap.stringLiteral "checked") (JsHeap.stringLiteral "") |> ignore
        else
            elementRemoveAttribute thisArg (JsHeap.stringLiteral "checked") |> ignore
        JsHeap.undefined ()

    // Focus is the browser's (it follows clicks); scripts asking for it must not fail.
    // Reflected attributes scripts set as properties (React sets `type`, `name`, `defaultValue`,
    // `defaultChecked` that way); a plain expando would leave the element a text input.
    let typeGetter (thisArg: JsHeap.Value) =
        let tag = nodeTagLowerValue thisArg
        let value = attributeValueOrNullNode thisArg (JsHeap.stringLiteral "type")
        if usable value then lowerText value
        elif isTag tag (JsHeap.stringLiteral "input") then JsHeap.stringLiteral "text"
        elif isTag tag (JsHeap.stringLiteral "button") then JsHeap.stringLiteral "submit"
        else JsHeap.stringLiteral ""
    let typeSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        elementSetAttribute thisArg (JsHeap.stringLiteral "type") (JsHeap.toString value)
    let nameGetter (thisArg: JsHeap.Value) =
        attributeOr thisArg (JsHeap.stringLiteral "name") (JsHeap.stringLiteral "")
    let nameSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        elementSetAttribute thisArg (JsHeap.stringLiteral "name") (JsHeap.toString value)
    // Reflected content attributes (HTML "reflect"): the property reads and writes the attribute.
    let reflect_placeholderGet (thisArg: JsHeap.Value) = attributeOr thisArg (JsHeap.stringLiteral "placeholder") (JsHeap.stringLiteral "")
    let reflect_placeholderSet (thisArg: JsHeap.Value) (value: JsHeap.Value) = elementSetAttribute thisArg (JsHeap.stringLiteral "placeholder") (JsHeap.toString value)
    let reflect_altGet (thisArg: JsHeap.Value) = attributeOr thisArg (JsHeap.stringLiteral "alt") (JsHeap.stringLiteral "")
    let reflect_altSet (thisArg: JsHeap.Value) (value: JsHeap.Value) = elementSetAttribute thisArg (JsHeap.stringLiteral "alt") (JsHeap.toString value)
    let reflect_relGet (thisArg: JsHeap.Value) = attributeOr thisArg (JsHeap.stringLiteral "rel") (JsHeap.stringLiteral "")
    let reflect_relSet (thisArg: JsHeap.Value) (value: JsHeap.Value) = elementSetAttribute thisArg (JsHeap.stringLiteral "rel") (JsHeap.toString value)
    let reflect_langGet (thisArg: JsHeap.Value) = attributeOr thisArg (JsHeap.stringLiteral "lang") (JsHeap.stringLiteral "")
    let reflect_langSet (thisArg: JsHeap.Value) (value: JsHeap.Value) = elementSetAttribute thisArg (JsHeap.stringLiteral "lang") (JsHeap.toString value)
    let reflect_dirGet (thisArg: JsHeap.Value) = attributeOr thisArg (JsHeap.stringLiteral "dir") (JsHeap.stringLiteral "")
    let reflect_dirSet (thisArg: JsHeap.Value) (value: JsHeap.Value) = elementSetAttribute thisArg (JsHeap.stringLiteral "dir") (JsHeap.toString value)
    let reflect_htmlForGet (thisArg: JsHeap.Value) = attributeOr thisArg (JsHeap.stringLiteral "for") (JsHeap.stringLiteral "")
    let reflect_htmlForSet (thisArg: JsHeap.Value) (value: JsHeap.Value) = elementSetAttribute thisArg (JsHeap.stringLiteral "for") (JsHeap.toString value)
    let reflect_disabledGet (thisArg: JsHeap.Value) = JsHeap.bool (usable (attributeValueOrNullNode thisArg (JsHeap.stringLiteral "disabled")))
    let reflect_disabledSet (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        if truthyValue value then elementSetAttribute thisArg (JsHeap.stringLiteral "disabled") (JsHeap.stringLiteral "")
        else elementRemoveAttribute thisArg (JsHeap.stringLiteral "disabled")
    let reflect_readOnlyGet (thisArg: JsHeap.Value) = JsHeap.bool (usable (attributeValueOrNullNode thisArg (JsHeap.stringLiteral "readonly")))
    let reflect_readOnlySet (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        if truthyValue value then elementSetAttribute thisArg (JsHeap.stringLiteral "readonly") (JsHeap.stringLiteral "")
        else elementRemoveAttribute thisArg (JsHeap.stringLiteral "readonly")
    let reflect_requiredGet (thisArg: JsHeap.Value) = JsHeap.bool (usable (attributeValueOrNullNode thisArg (JsHeap.stringLiteral "required")))
    let reflect_requiredSet (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        if truthyValue value then elementSetAttribute thisArg (JsHeap.stringLiteral "required") (JsHeap.stringLiteral "")
        else elementRemoveAttribute thisArg (JsHeap.stringLiteral "required")
    let reflect_autofocusGet (thisArg: JsHeap.Value) = JsHeap.bool (usable (attributeValueOrNullNode thisArg (JsHeap.stringLiteral "autofocus")))
    let reflect_autofocusSet (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        if truthyValue value then elementSetAttribute thisArg (JsHeap.stringLiteral "autofocus") (JsHeap.stringLiteral "")
        else elementRemoveAttribute thisArg (JsHeap.stringLiteral "autofocus")
    let reflect_multipleGet (thisArg: JsHeap.Value) = JsHeap.bool (usable (attributeValueOrNullNode thisArg (JsHeap.stringLiteral "multiple")))
    let reflect_multipleSet (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        if truthyValue value then elementSetAttribute thisArg (JsHeap.stringLiteral "multiple") (JsHeap.stringLiteral "")
        else elementRemoveAttribute thisArg (JsHeap.stringLiteral "multiple")
    let defaultValueGetter (thisArg: JsHeap.Value) =
        if isTag (nodeTagLowerValue thisArg) (JsHeap.stringLiteral "textarea") then
            JsHeap.getInvokingAccessors thisArg (JsHeap.nameLiteral "textContent")
        else attributeOr thisArg (JsHeap.stringLiteral "value") (JsHeap.stringLiteral "")
    let defaultValueSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        if isTag (nodeTagLowerValue thisArg) (JsHeap.stringLiteral "textarea") then
            textContentSetter thisArg (JsHeap.toString value) |> ignore
            JsHeap.undefined ()
        else elementSetAttribute thisArg (JsHeap.stringLiteral "value") (JsHeap.toString value)
    let defaultCheckedGetter (thisArg: JsHeap.Value) =
        JsHeap.bool (usable (attributeValueOrNullNode thisArg (JsHeap.stringLiteral "checked")))
    let defaultCheckedSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        if value = JsHeap.bool true then
            elementSetAttribute thisArg (JsHeap.stringLiteral "checked") (JsHeap.stringLiteral "") |> ignore
        else
            elementRemoveAttribute thisArg (JsHeap.stringLiteral "checked") |> ignore
        JsHeap.undefined ()

    let elementFocusNoop (_thisArg: JsHeap.Value) = JsHeap.undefined ()

    // id / className string accessors ("" when absent, per spec).
    let idGetter (thisArg: JsHeap.Value) =
        let value = attributeValueOrNullNode thisArg (JsHeap.stringLiteral "id")
        if usable value then value else JsHeap.stringLiteral ""
    let idSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        elementSetAttribute thisArg (JsHeap.stringLiteral "id") value
    let classNameGetter (thisArg: JsHeap.Value) =
        let value = attributeValueOrNullNode thisArg (JsHeap.stringLiteral "class")
        if usable value then value else JsHeap.stringLiteral ""
    let classNameSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        elementSetAttribute thisArg (JsHeap.stringLiteral "class") value

    let arrayContainsByIdentity (arrayValue: JsHeap.Value) (item: JsHeap.Value) =
        let mutable found = false
        if JsHeap.kind arrayValue = JsHeap.ValueKind.array then
            let len = JsHeap.arrayLength arrayValue
            let mutable i = 0L
            while i < len do
                if JsHeap.arrayGetIndex arrayValue i = item then
                    found <- true
                i <- i + 1L
        found

    let arrayPushUnique (arrayValue: JsHeap.Value) (item: JsHeap.Value) =
        if not (arrayContainsByIdentity arrayValue item) then
            JsHeap.arrayPush arrayValue item |> ignore
        arrayValue

    let removeArrayItem (arrayValue: JsHeap.Value) (item: JsHeap.Value) =
        let next = JsHeap.newArray 0L
        if JsHeap.kind arrayValue = JsHeap.ValueKind.array then
            let len = JsHeap.arrayLength arrayValue
            let mutable i = 0L
            while i < len do
                let entry = JsHeap.arrayGetIndex arrayValue i
                if entry <> item then
                    JsHeap.arrayPush next entry |> ignore
                i <- i + 1L
        next

    let objectUrlRegistry () =
        let existing = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.objectUrlRegistry
        if isObjectLike existing then
            existing
        else
            let created = JsHeap.newObject()
            JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.objectUrlRegistry created |> ignore
            created

    let objectUrlTarget (urlValue: JsHeap.Value) =
        JsHeap.getByValue (objectUrlRegistry()) (JsHeap.toString urlValue)

    let reflectedStringAttributeGetter (thisArg: JsHeap.Value) (attrName: JsHeap.Value) =
        let value = attributeValueOrNullNode thisArg attrName
        if usable value then value else JsHeap.stringLiteral ""

    let reflectedStringAttributeSetter (thisArg: JsHeap.Value) (attrName: JsHeap.Value) (value: JsHeap.Value) =
        let text = domStringValue value
        elementSetAttribute thisArg attrName text |> ignore
        text

    /// The URL Standard parser (engine/WhatwgUrl.fs) through HostDom.urlParse: an array of the
    /// components href, protocol, username, password, host, hostname, port, pathname, search,
    /// hash, origin; empty when the input does not parse. Mode 0 parses alone and mode 1
    /// parses against `baseText`. Document-relative attributes use the VM's resolveUrl.
    let urlParseComponents (mode: int64) (input: JsHeap.Value) (baseText: JsHeap.Value) =
        let text = textFromChain (HostDom.urlParse mode (textChain input) (textChain baseText))
        let parts = JsHeap.newArray 0L
        let len = JsHeap.stringLength text
        let mutable pos = 0L
        while pos < len do
            let nl = stringIndexOfCharFrom text 10L pos
            let finish = if nl >= 0L then nl else len
            JsHeap.arrayPush parts (JsHeap.stringSlice text pos (finish - pos)) |> ignore
            pos <- finish + 1L
        parts

    /// A URL-valued attribute (href, src, action): parsed against the document's base URL and
    /// serialized; the attribute as it is when it does not parse.
    let resolveUrlAttributeValue (rawValue: JsHeap.Value) =
        let raw = domStringValue rawValue
        vmCall1 (JsHeap.nameLiteral "resolveUrl") raw

    let isMediaSource (value: JsHeap.Value) =
        isObjectLike value && JsHeap.hiddenGet value JsHeap.HiddenSlot.mediaSource = JsHeap.bool true

    let mediaSourceOpenQueue () =
        let existing = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.mediaSourceOpenQueue
        if JsHeap.kind existing = JsHeap.ValueKind.array then
            existing
        else
            let created = JsHeap.newArray 0L
            JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.mediaSourceOpenQueue created |> ignore
            created

    let drainMediaSourceOpenQueue (_thisArg: JsHeap.Value) =
        let queue = mediaSourceOpenQueue()
        let len = JsHeap.arrayLength queue
        JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.mediaSourceOpenQueue (JsHeap.newArray 0L) |> ignore
        let mutable i = 0L
        while i < len do
            let mediaSource = JsHeap.arrayGetIndex queue i
            if isMediaSource mediaSource
               && JsHeap.hiddenGet mediaSource JsHeap.HiddenSlot.mediaSourceDetached <> JsHeap.bool true
               && stringValueEquals (JsHeap.get mediaSource (JsHeap.nameLiteral "readyState")) (JsHeap.stringLiteral "open") then
                dispatchSimpleEvent mediaSource (JsHeap.stringLiteral "sourceopen") |> ignore
            i <- i + 1L
        JsHeap.undefined()

    // Timer state is private to this world. Reclassify media tasks there rather
    // than asking the host to track an ID or select a callback.
    let markBrowserTask (timerId: JsHeap.Value) =
        if JsHeap.kind timerId = JsHeap.ValueKind.number then
            let state = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.browserTimerState
            if isObjectLike state then
                let mark = JsHeap.get state (JsHeap.nameLiteral "markBrowserTask")
                if isFunction mark then JsHeap.call1 mark state timerId |> ignore

    let queueMediaSourceOpen (mediaSource: JsHeap.Value) =
        if isMediaSource mediaSource then
            JsHeap.set mediaSource (JsHeap.nameLiteral "readyState") (JsHeap.stringLiteral "open") |> ignore
            arrayPushUnique (mediaSourceOpenQueue()) mediaSource |> ignore
            let setTimeoutFn = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "setTimeout")
            if isFunction setTimeoutFn then
                let timerId =
                    JsHeap.call2
                        setTimeoutFn
                        (JsHeap.globalThis())
                        (JsHeap.functionValue drainMediaSourceOpenQueue (JsHeap.nameLiteral "MediaSource.drainOpenQueue"))
                        (JsHeap.int 0L)
                markBrowserTask timerId
            else
                HostTimer.enqueueMicrotask (JsHeap.functionValue drainMediaSourceOpenQueue (JsHeap.nameLiteral "MediaSource.drainOpenQueue")) |> ignore
        JsHeap.undefined()

    let sourceBufferUpdateQueue () =
        let existing = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.sourceBufferUpdateQueue
        if JsHeap.kind existing = JsHeap.ValueKind.array then
            existing
        else
            let created = JsHeap.newArray 0L
            JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.sourceBufferUpdateQueue created |> ignore
            created

    let drainSourceBufferUpdateQueue (_thisArg: JsHeap.Value) =
        let queue = sourceBufferUpdateQueue()
        let len = JsHeap.arrayLength queue
        JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.sourceBufferUpdateQueue (JsHeap.newArray 0L) |> ignore
        let mutable i = 0L
        while i < len do
            let sourceBuffer = JsHeap.arrayGetIndex queue i
            if isObjectLike sourceBuffer then
                dispatchSimpleEvent sourceBuffer (JsHeap.stringLiteral "update") |> ignore
                JsHeap.set sourceBuffer (JsHeap.nameLiteral "updating") (JsHeap.bool false) |> ignore
                dispatchSimpleEvent sourceBuffer (JsHeap.stringLiteral "updateend") |> ignore
            i <- i + 1L
        JsHeap.undefined()

    let queueSourceBufferUpdateEnd (sourceBuffer: JsHeap.Value) =
        if isObjectLike sourceBuffer then
            JsHeap.arrayPush (sourceBufferUpdateQueue()) sourceBuffer |> ignore
            let setTimeoutFn = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "setTimeout")
            if isFunction setTimeoutFn then
                let timerId =
                    JsHeap.call2
                        setTimeoutFn
                        (JsHeap.globalThis())
                        (JsHeap.functionValue drainSourceBufferUpdateQueue (JsHeap.nameLiteral "SourceBuffer.drainUpdateQueue"))
                        (JsHeap.int 0L)
                markBrowserTask timerId
            else
                HostTimer.enqueueMicrotask (JsHeap.functionValue drainSourceBufferUpdateQueue (JsHeap.nameLiteral "SourceBuffer.drainUpdateQueue")) |> ignore
        JsHeap.undefined()

    let mediaTypeSupported (mediaType: JsHeap.Value) =
        vmCall1 (JsHeap.nameLiteral "mediaMseTypeSupported") (domStringValue mediaType) = JsHeap.bool true

    let mediaSourceIsTypeSupported (_thisArg: JsHeap.Value) (mimeType: JsHeap.Value) =
        JsHeap.bool (mediaTypeSupported mimeType)

    // A DOMException when the global exists, else an Error with the DOMException name and code.
    let domExceptionValue (name: JsHeap.Value) (code: int64) (message: JsHeap.Value) =
        let domExceptionCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "DOMException")
        if isFunction domExceptionCtor then
            let proto = JsHeap.get domExceptionCtor (JsHeap.nameLiteral "prototype")
            let obj = if isObjectLike proto then JsHeap.newObjectWithPrototype proto else JsHeap.newObject()
            let result = JsHeap.call2 ((%JsHeap.constructTargetQuotation) domExceptionCtor) obj message name
            if isObjectLike result then result else obj
        else
            let errorCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Error")
            let proto = JsHeap.get errorCtor (JsHeap.nameLiteral "prototype")
            let obj = if isObjectLike proto then JsHeap.newObjectWithPrototype proto else JsHeap.newObject()
            let created = JsHeap.call1 ((%JsHeap.constructTargetQuotation) errorCtor) obj message
            let err = if isObjectLike created then created else obj
            JsHeap.set err (JsHeap.nameLiteral "name") name |> ignore
            JsHeap.set err (JsHeap.nameLiteral "code") (JsHeap.int code) |> ignore
            err

    let typeErrorValue (message: JsHeap.Value) =
        let ctor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "TypeError")
        let proto = JsHeap.get ctor (JsHeap.nameLiteral "prototype")
        let obj = if isObjectLike proto then JsHeap.newObjectWithPrototype proto else JsHeap.newObject()
        let created = JsHeap.call1 ((%JsHeap.constructTargetQuotation) ctor) obj message
        if isObjectLike created then created else obj

    let clampedArrayCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Uint8ClampedArray")
    let imageDataDimension (value: JsHeap.Value) =
        // Web IDL unsigned long: truncate, then reduce modulo 2^32.
        let bits = JsHeap.float64Bits value
        let exponent = ((bits >>> 52) &&& 2047L) - 1023L
        if exponent < 0L || exponent >= 84L then 0L
        elif exponent < 63L then (Float.toInt bits) &&& 4294967295L
        else
            let magnitude = ((bits &&& 4503599627370495L) <<< int (exponent - 52L)) &&& 4294967295L
            if bits < 0L then (-magnitude) &&& 4294967295L else magnitude

    let imageDataSizeError () =
        JsHeap.throwValue (domExceptionValue (JsHeap.stringLiteral "IndexSizeError") 1L (JsHeap.stringLiteral "Invalid ImageData dimensions"))
    let imageDataInit (self: JsHeap.Value) (view: JsHeap.Value) (width: int64) (height: int64) =
        JsHeap.hiddenSet self JsHeap.HiddenSlot.imageDataView view |> ignore
        JsHeap.hiddenSet self JsHeap.HiddenSlot.imageDataWidth (JsHeap.int width) |> ignore
        JsHeap.hiddenSet self JsHeap.HiddenSlot.imageDataHeight (JsHeap.int height) |> ignore
        self
    let imageDataCtor (self: JsHeap.Value) (first: JsHeap.Value) (second: JsHeap.Value) (third: JsHeap.Value) =
        if JsArgs.count (JsArgs.current()) < 2L then
            JsHeap.throwValue (typeErrorValue (JsHeap.stringLiteral "ImageData requires at least two arguments"))
        elif isObjectLike first then
            let brand = JsHeap.hiddenGet first JsHeap.HiddenSlot.typedArrayCtorName
            if JsHeap.strictEquals brand (JsHeap.stringLiteral "Uint8ClampedArray") <> JsHeap.bool true then
                JsHeap.throwValue (typeErrorValue (JsHeap.stringLiteral "ImageData requires a Uint8ClampedArray"))
            else
                let width = imageDataDimension second
                let height = if third = JsHeap.undefined() then -1L else imageDataDimension third
                let bytes = JsHeap.intValue (JsHeap.hiddenGet first JsHeap.HiddenSlot.typedArrayByteLength)
                if bytes <= 0L || bytes % 4L <> 0L then
                    JsHeap.throwValue (domExceptionValue (JsHeap.stringLiteral "InvalidStateError") 11L (JsHeap.stringLiteral "Invalid RGBA8 data length"))
                elif width = 0L || (bytes / 4L) % width <> 0L then imageDataSizeError ()
                else
                    let rows = bytes / 4L / width
                    if height >= 0L && height <> rows then imageDataSizeError ()
                    else imageDataInit self first width rows
        else
            let width = imageDataDimension first
            let height = imageDataDimension second
            if width = 0L || height = 0L then imageDataSizeError ()
            elif width > 268435455L / 4L / height then
                // The runtime's typed-array length must fit a Smi; never wrap the byte count.
                let ctor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "RangeError")
                JsHeap.throwValue (JsHeap.call1 ctor (JsHeap.undefined()) (JsHeap.stringLiteral "ImageData is too large"))
            else
                let view = JsHeap.call1 clampedArrayCtor (JsHeap.undefined()) (JsHeap.int (width * height * 4L))
                imageDataInit self view width height

    let imageDataCall (_self: JsHeap.Value) (_first: JsHeap.Value) (_second: JsHeap.Value) =
        JsHeap.throwValue (typeErrorValue (JsHeap.stringLiteral "ImageData must be constructed with new"))
    let imageDataField (self: JsHeap.Value) (slot: int64) =
        let value = if isObjectLike self then JsHeap.hiddenGet self slot else JsHeap.undefined()
        if value = JsHeap.undefined() then JsHeap.throwValue (typeErrorValue (JsHeap.stringLiteral "Invalid ImageData receiver"))
        else value
    let imageDataView self = imageDataField self JsHeap.HiddenSlot.imageDataView
    let imageDataWidth self = imageDataField self JsHeap.HiddenSlot.imageDataWidth
    let imageDataHeight self = imageDataField self JsHeap.HiddenSlot.imageDataHeight
    let imageDataClass =
        JsClass.defineClass<ThinImageDataBrand, _> (JsHeap.nameLiteral "ImageData") imageDataCall objectPrototype
    let imageDataCtorValue = JsClass.classConstructor imageDataClass
    JsHeap.hiddenSet imageDataCtorValue JsHeap.HiddenSlot.constructImplementation
        (JsHeap.functionValue imageDataCtor (JsHeap.nameLiteral "ImageData.construct")) |> ignore
    imageDataClass |> JsClass.classPrototype |> JsClass.prototypeValue |> JsObjectDef.ofValue<ThinImageDataBrand>
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "width") (JsHeap.functionValue imageDataWidth (JsHeap.nameLiteral "get width")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "height") (JsHeap.functionValue imageDataHeight (JsHeap.nameLiteral "get height")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "data") (JsHeap.functionValue imageDataView (JsHeap.nameLiteral "get data")) true true
    |> JsObjectDef.value
    |> ignore

    let notSupportedErrorValue (message: JsHeap.Value) =
        domExceptionValue (JsHeap.stringLiteral "NotSupportedError") 9L message

    let sourceBufferRemove (_thisArg: JsHeap.Value) (_start: JsHeap.Value) (_end_: JsHeap.Value) =
        JsHeap.undefined()

    let sourceBufferAbort (thisArg: JsHeap.Value) =
        JsHeap.set thisArg (JsHeap.nameLiteral "updating") (JsHeap.bool false) |> ignore
        JsHeap.undefined()

    let sourceBufferChangeType (thisArg: JsHeap.Value) (mimeType: JsHeap.Value) =
        if JsHeap.stringLength (JsHeap.toString mimeType) = 0L then
            JsHeap.throwValue (typeErrorValue (JsHeap.stringLiteral "Failed to execute 'changeType' on 'SourceBuffer': The type provided is empty.")) |> ignore
        elif not (mediaTypeSupported mimeType) then
            JsHeap.throwValue (notSupportedErrorValue (JsHeap.concat (JsHeap.concat (JsHeap.stringLiteral "Failed to execute 'changeType' on 'SourceBuffer': The type provided ('") (JsHeap.toString mimeType)) (JsHeap.stringLiteral "') is unsupported."))) |> ignore
        else
            let lowerMimeType = lowerText mimeType
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.sourceBufferAppendVideo (JsHeap.bool (stringValueStartsWith lowerMimeType (JsHeap.stringLiteral "video/"))) |> ignore
        JsHeap.undefined()

    let sourceBufferAppendBuffer (thisArg: JsHeap.Value) (data: JsHeap.Value) =
        JsHeap.set thisArg (JsHeap.nameLiteral "updating") (JsHeap.bool true) |> ignore
        dispatchSimpleEvent thisArg (JsHeap.stringLiteral "updatestart") |> ignore
        let owner = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.mediaSourceOwner
        if isMediaSource owner && JsHeap.hiddenGet owner JsHeap.HiddenSlot.mediaSourceDetached <> JsHeap.bool true then
            let mseIdVal = JsHeap.hiddenGet owner JsHeap.HiddenSlot.mediaSourceId
            if JsHeap.kind mseIdVal = JsHeap.ValueKind.number then
                let mseId = JsHeap.intValue mseIdVal
                let isVideo = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.sourceBufferAppendVideo = JsHeap.bool true
                let rawId = if isVideo then mseId else -mseId
                let res = HostDom.mediaMseAppend rawId (byteChain data)
                if res > 1L then
                    let endSecBits = Float.div (Float.fromInt (res - 1L)) (Float.fromInt 1000L)
                    let endSec = JsHeap.numberFromFloat64Bits endSecBits
                    let ranges = singleTimeRanges (JsHeap.int 0L) endSec
                    JsHeap.set thisArg (JsHeap.nameLiteral "buffered") ranges |> ignore
                    if isVideo then
                        let video = JsHeap.hiddenGet owner JsHeap.HiddenSlot.mediaSourceVideo
                        if isObjectLike video then
                            JsHeap.set video (JsHeap.nameLiteral "buffered") ranges |> ignore
        queueSourceBufferUpdateEnd thisArg

    let sourceBufferCtor (thisArg: JsHeap.Value) =
        let self = constructorTarget thisArg (JsHeap.nameLiteral "SourceBuffer")
        JsObjectDef.ofValue<ThinSourceBufferBrand> self
        |> JsObjectDef.defineData (JsHeap.nameLiteral "updating") (JsHeap.bool false)
        |> JsObjectDef.defineData (JsHeap.nameLiteral "buffered") (emptyTimeRanges())
        |> JsObjectDef.defineData (JsHeap.nameLiteral "timestampOffset") (JsHeap.int 0L)
        |> JsObjectDef.defineData (JsHeap.nameLiteral "appendWindowStart") (JsHeap.int 0L)
        |> JsObjectDef.defineData (JsHeap.nameLiteral "appendWindowEnd") (JsHeap.numberFromFloat64Bits 9218868437227405312L)
        |> JsObjectDef.defineData (JsHeap.nameLiteral "mode") (JsHeap.stringLiteral "segments")
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "appendBuffer") (JsHeap.nameLiteral "SourceBuffer.appendBuffer") sourceBufferAppendBuffer
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "remove") (JsHeap.nameLiteral "SourceBuffer.remove") sourceBufferRemove
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "abort") (JsHeap.nameLiteral "SourceBuffer.abort") sourceBufferAbort
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "changeType") (JsHeap.nameLiteral "SourceBuffer.changeType") sourceBufferChangeType
        |> JsObjectDef.value

    let mediaSourceRemoveSourceBuffer (thisArg: JsHeap.Value) (sourceBuffer: JsHeap.Value) =
        JsHeap.set thisArg (JsHeap.nameLiteral "sourceBuffers") (removeArrayItem (JsHeap.get thisArg (JsHeap.nameLiteral "sourceBuffers")) sourceBuffer) |> ignore
        JsHeap.set thisArg (JsHeap.nameLiteral "activeSourceBuffers") (removeArrayItem (JsHeap.get thisArg (JsHeap.nameLiteral "activeSourceBuffers")) sourceBuffer) |> ignore
        JsHeap.hiddenSet sourceBuffer JsHeap.HiddenSlot.mediaSourceOwner (JsHeap.undefined()) |> ignore
        JsHeap.hiddenSet sourceBuffer JsHeap.HiddenSlot.sourceBufferAppendVideo (JsHeap.bool false) |> ignore
        JsHeap.undefined()

    let mediaSourceEndOfStream (thisArg: JsHeap.Value) =
        drainSourceBufferUpdateQueue (JsHeap.undefined()) |> ignore
        let mseId = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.mediaSourceId
        if JsHeap.kind mseId = JsHeap.ValueKind.number then
            HostDom.mediaMseEnd (JsHeap.intValue mseId) |> ignore
        JsHeap.set thisArg (JsHeap.nameLiteral "readyState") (JsHeap.stringLiteral "ended") |> ignore
        dispatchSimpleEvent thisArg (JsHeap.stringLiteral "sourceended")

    let mediaSourceAddSourceBuffer (thisArg: JsHeap.Value) (mimeType: JsHeap.Value) =
        if JsHeap.stringLength (JsHeap.toString mimeType) = 0L then
            JsHeap.throwValue (typeErrorValue (JsHeap.stringLiteral "Failed to execute 'addSourceBuffer' on 'MediaSource': The type provided is empty."))
        elif not (mediaTypeSupported mimeType) then
            JsHeap.throwValue (notSupportedErrorValue (JsHeap.concat (JsHeap.concat (JsHeap.stringLiteral "Failed to execute 'addSourceBuffer' on 'MediaSource': The type provided ('") (JsHeap.toString mimeType)) (JsHeap.stringLiteral "') is unsupported.")))
        else
            let sb = JsHeap.newObjectWithPrototype (prototypeForGlobal (JsHeap.nameLiteral "SourceBuffer"))
            sourceBufferCtor sb |> ignore
            JsHeap.hiddenSet sb JsHeap.HiddenSlot.mediaSourceOwner thisArg |> ignore
            let lowerMimeType = lowerText mimeType
            JsHeap.hiddenSet sb JsHeap.HiddenSlot.sourceBufferAppendVideo (JsHeap.bool (stringValueStartsWith lowerMimeType (JsHeap.stringLiteral "video/"))) |> ignore
            let buffers = JsHeap.get thisArg (JsHeap.nameLiteral "sourceBuffers")
            if JsHeap.kind buffers = JsHeap.ValueKind.array then
                JsHeap.arrayPush buffers sb |> ignore
            let activeBuffers = JsHeap.get thisArg (JsHeap.nameLiteral "activeSourceBuffers")
            if JsHeap.kind activeBuffers = JsHeap.ValueKind.array then
                JsHeap.arrayPush activeBuffers sb |> ignore
            sb

    let isFinitePositiveNumber (value: JsHeap.Value) =
        if JsHeap.kind value <> JsHeap.ValueKind.number then false
        else
            let bits = JsHeap.float64Bits value
            let expMask = 9218868437227405312L
            (bits &&& expMask) <> expMask && Float.cmp bits (Float.fromInt 0L) = 1L

    let mediaSourceDurationGet (thisArg: JsHeap.Value) =
        let stored = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.mediaSourceDuration
        if JsHeap.kind stored = JsHeap.ValueKind.number then stored
        else JsHeap.int 0L

    let mediaSourceDurationSet (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        let numVal =
            if JsHeap.kind value = JsHeap.ValueKind.number then value
            else
                let numberCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Number")
                if isFunction numberCtor then JsHeap.call1 numberCtor (JsHeap.undefined()) value
                else value
        JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.mediaSourceDuration numVal |> ignore
        let video = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.mediaSourceVideo
        if isObjectLike video && isFinitePositiveNumber numVal then
            let prev = JsHeap.get video (JsHeap.nameLiteral "duration")
            JsHeap.set video (JsHeap.nameLiteral "duration") numVal |> ignore
            if JsHeap.kind prev <> JsHeap.ValueKind.number
               || Float.cmp (JsHeap.float64Bits prev) (JsHeap.float64Bits numVal) <> 0L then
                dispatchSimpleEvent video (JsHeap.stringLiteral "durationchange") |> ignore
        JsHeap.undefined()

    let mediaSourceCtor (thisArg: JsHeap.Value) =
        let self = constructorTarget thisArg (JsHeap.nameLiteral "MediaSource")
        let buffers = JsHeap.newArray 0L
        let activeBuffers = JsHeap.newArray 0L
        let result =
            JsObjectDef.ofValue<ThinMediaSourceBrand> self
            |> JsObjectDef.defineData (JsHeap.nameLiteral "readyState") (JsHeap.stringLiteral "closed")
            |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "duration")
                (JsHeap.functionValue mediaSourceDurationGet (JsHeap.nameLiteral "MediaSource.duration.get"))
                (JsHeap.functionValue mediaSourceDurationSet (JsHeap.nameLiteral "MediaSource.duration.set"))
                true true
            |> JsObjectDef.defineData (JsHeap.nameLiteral "sourceBuffers") buffers
            |> JsObjectDef.defineData (JsHeap.nameLiteral "activeSourceBuffers") activeBuffers
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "addSourceBuffer") (JsHeap.nameLiteral "MediaSource.addSourceBuffer") mediaSourceAddSourceBuffer
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "removeSourceBuffer") (JsHeap.nameLiteral "MediaSource.removeSourceBuffer") mediaSourceRemoveSourceBuffer
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "endOfStream") (JsHeap.nameLiteral "MediaSource.endOfStream") mediaSourceEndOfStream
            |> JsObjectDef.value
        JsHeap.hiddenSet result JsHeap.HiddenSlot.mediaSource (JsHeap.bool true) |> ignore
        JsHeap.hiddenSet result JsHeap.HiddenSlot.mediaSourceDuration (JsHeap.int 0L) |> ignore
        JsHeap.hiddenSet result JsHeap.HiddenSlot.mediaSourceId (JsHeap.int (HostDom.mediaMseCreate())) |> ignore
        result

    let resolvedPromise (value: JsHeap.Value) =
        let promiseCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Promise")
        let resolve = JsHeap.get promiseCtor (JsHeap.nameLiteral "resolve")
        if isFunction resolve then
            JsHeap.call1 resolve promiseCtor value
        else
            let fallback = JsHeap.get nativePromiseCtor (JsHeap.nameLiteral "resolve")
            if isFunction fallback then JsHeap.call1 fallback nativePromiseCtor value
            else JsHeap.undefined()

    let rejectedPromise (reason: JsHeap.Value) =
        let promiseCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Promise")
        let reject = JsHeap.get promiseCtor (JsHeap.nameLiteral "reject")
        if isFunction reject then
            JsHeap.call1 reject promiseCtor reason
        else
            let fallback = JsHeap.get nativePromiseCtor (JsHeap.nameLiteral "reject")
            if isFunction fallback then JsHeap.call1 fallback nativePromiseCtor reason
            else JsHeap.undefined()

    let promiseWithResolvers () =
        let promiseCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Promise")
        let withResolvers = JsHeap.get promiseCtor (JsHeap.nameLiteral "withResolvers")
        if isFunction withResolvers then
            JsHeap.call0 withResolvers promiseCtor
        else
            JsHeap.call0 (JsHeap.get nativePromiseCtor (JsHeap.nameLiteral "withResolvers")) nativePromiseCtor

    let mediaElementLoopGet (thisArg: JsHeap.Value) =
        JsHeap.bool (usable (attributeValueOrNullNode thisArg (JsHeap.stringLiteral "loop")))

    let mediaElementLoopSet (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        if truthyValue value then elementSetAttribute thisArg (JsHeap.stringLiteral "loop") (JsHeap.stringLiteral "")
        else elementRemoveAttribute thisArg (JsHeap.stringLiteral "loop")

    let mediaElementAutoplayGet (thisArg: JsHeap.Value) =
        JsHeap.bool (usable (attributeValueOrNullNode thisArg (JsHeap.stringLiteral "autoplay")))

    let mediaElementAutoplaySet (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        if truthyValue value then elementSetAttribute thisArg (JsHeap.stringLiteral "autoplay") (JsHeap.stringLiteral "")
        else elementRemoveAttribute thisArg (JsHeap.stringLiteral "autoplay")

    let mediaElementNodeId (thisArg: JsHeap.Value) =
        vmCall1 (JsHeap.nameLiteral "mediaNodeId") thisArg

    let mediaNotSupported () =
        notSupportedErrorValue (JsHeap.stringLiteral "The element has no supported sources.")

    let pendingMediaPlay (thisArg: JsHeap.Value) =
        JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.mediaPendingPlay

    let takeMediaPlay (thisArg: JsHeap.Value) =
        let pending = pendingMediaPlay thisArg
        if isObjectLike pending then
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.mediaPendingPlay (JsHeap.undefined()) |> ignore
        pending

    let settleMediaPlay (pending: JsHeap.Value) (succeeded: bool) (reason: JsHeap.Value) =
        let callback = JsHeap.get pending (if succeeded then JsHeap.nameLiteral "resolve" else JsHeap.nameLiteral "reject")
        JsHeap.call1Protected callback (JsHeap.undefined()) reason |> ignore
        if JsHeap.hasException() then reportDomError (JsHeap.takeException()) |> ignore

    let abortMediaPlay (thisArg: JsHeap.Value) =
        let pending = takeMediaPlay thisArg
        if isObjectLike pending then
            settleMediaPlay pending false
                (domExceptionValue (JsHeap.stringLiteral "AbortError") 20L (JsHeap.stringLiteral "Playback was interrupted."))

    let resetMediaElement (thisArg: JsHeap.Value) (source: JsHeap.Value) (networkState: int64) =
        abortMediaPlay thisArg
        JsHeap.defineOwnData thisArg (JsHeap.nameLiteral "__browserMediaCurrentSrc") source |> ignore
        JsHeap.set thisArg (JsHeap.nameLiteral "networkState") (JsHeap.int networkState) |> ignore
        JsHeap.defineOwnData thisArg (JsHeap.nameLiteral "readyState") (JsHeap.int 0L) |> ignore
        JsHeap.defineOwnData thisArg (JsHeap.nameLiteral "error") (JsHeap.null_()) |> ignore
        JsHeap.set thisArg (JsHeap.nameLiteral "paused") (JsHeap.bool true) |> ignore
        JsHeap.set thisArg (JsHeap.nameLiteral "ended") (JsHeap.bool false) |> ignore
        JsHeap.set thisArg (JsHeap.nameLiteral "currentTime") (JsHeap.int 0L) |> ignore
        JsHeap.set thisArg (JsHeap.nameLiteral "duration") (JsHeap.int 0L) |> ignore
        JsHeap.set thisArg (JsHeap.nameLiteral "videoWidth") (JsHeap.int 0L) |> ignore
        JsHeap.set thisArg (JsHeap.nameLiteral "videoHeight") (JsHeap.int 0L) |> ignore

    let loadDirectMedia (thisArg: JsHeap.Value) (source: JsHeap.Value) =
        resetMediaElement thisArg source 2L
        vmCall3 (JsHeap.nameLiteral "mediaLoadSrc") thisArg source (mediaElementLoopGet thisArg) |> ignore

    let mediaElementLoad (thisArg: JsHeap.Value) =
        let raw = reflectedStringAttributeGetter thisArg (JsHeap.stringLiteral "src")
        if isMediaSource (objectUrlTarget raw) then
            resetMediaElement thisArg (resolveUrlAttributeValue raw) 2L
            dispatchSimpleEvent thisArg (JsHeap.stringLiteral "loadstart") |> ignore
        else
            let selection = vmCall1 (JsHeap.nameLiteral "mediaSelectSource") thisArg
            if isObjectLike selection then loadDirectMedia thisArg (JsHeap.arrayGetIndex selection 0L)
            else
                let hadResource = JsHeap.get thisArg (JsHeap.nameLiteral "networkState") <> JsHeap.int 0L
                resetMediaElement thisArg (JsHeap.stringLiteral "") 0L
                if hadResource then vmCall1 (JsHeap.nameLiteral "mediaUnload") thisArg |> ignore
                dispatchSimpleEvent thisArg (JsHeap.stringLiteral "emptied") |> ignore
        JsHeap.undefined()

    let startPendingMediaPlay (thisArg: JsHeap.Value) =
        let resolvers = promiseWithResolvers ()
        JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.mediaPendingPlay resolvers |> ignore
        vmCall1 (JsHeap.nameLiteral "mediaPlay") thisArg |> ignore
        JsHeap.get resolvers (JsHeap.nameLiteral "promise")

    let mediaElementPlay (thisArg: JsHeap.Value) =
        let pending = pendingMediaPlay thisArg
        if isObjectLike pending then JsHeap.get pending (JsHeap.nameLiteral "promise")
        elif JsHeap.get thisArg (JsHeap.nameLiteral "paused") = JsHeap.bool false then resolvedPromise (JsHeap.undefined())
        elif isMediaSource (objectUrlTarget (reflectedStringAttributeGetter thisArg (JsHeap.stringLiteral "src"))) then
            if usable (JsHeap.get thisArg (JsHeap.nameLiteral "error")) then
                rejectedPromise (mediaNotSupported())
            else
                startPendingMediaPlay thisArg
        else
            let selection = vmCall1 (JsHeap.nameLiteral "mediaSelectSource") thisArg
            if not (isObjectLike selection) then rejectedPromise (mediaNotSupported())
            else
                let source = JsHeap.arrayGetIndex selection 0L
                if not (stringValueEquals source (JsHeap.getInvokingAccessors thisArg (JsHeap.nameLiteral "currentSrc")))
                   || JsHeap.get thisArg (JsHeap.nameLiteral "networkState") = JsHeap.int 0L then
                    loadDirectMedia thisArg source
                if JsHeap.arrayGetIndex selection 1L <> JsHeap.bool true || usable (JsHeap.get thisArg (JsHeap.nameLiteral "error")) then
                    rejectedPromise (mediaNotSupported())
                else
                    startPendingMediaPlay thisArg

    let suppressAutoplayRejection (_thisArg: JsHeap.Value) (_reason: JsHeap.Value) =
        JsHeap.undefined()

    let autoplayPlay (_thisArg: JsHeap.Value) (node: JsHeap.Value) =
        mediaElementPlay node

    let autoplayMedia (_thisArg: JsHeap.Value) (node: JsHeap.Value) =
        if mediaElementAutoplayGet node = JsHeap.bool true
           && truthyValue (JsHeap.get node (JsHeap.nameLiteral "muted"))
           && JsHeap.get node (JsHeap.nameLiteral "paused") = JsHeap.bool true then
            let playFn = JsHeap.functionValue autoplayPlay (JsHeap.nameLiteral "BrowserDom.autoplayPlay")
            let promise = JsHeap.call1Protected playFn (JsHeap.undefined()) node
            if JsHeap.hasException() then
                reportDomError (JsHeap.takeException()) |> ignore
            elif isObjectLike promise then
                let catchFn = JsHeap.get promise (JsHeap.nameLiteral "catch")
                if isFunction catchFn then
                    JsHeap.call1Protected catchFn promise
                        (JsHeap.functionValue suppressAutoplayRejection (JsHeap.nameLiteral "BrowserDom.autoplayRejection")) |> ignore
                    if JsHeap.hasException() then
                        reportDomError (JsHeap.takeException()) |> ignore
        JsHeap.undefined()

    let mediaElementPause (thisArg: JsHeap.Value) =
        let wasPlaying = JsHeap.get thisArg (JsHeap.nameLiteral "paused") = JsHeap.bool false
        if wasPlaying || isObjectLike (pendingMediaPlay thisArg) then
            abortMediaPlay thisArg
            vmCall1 (JsHeap.nameLiteral "mediaPause") thisArg |> ignore
            if wasPlaying then
                JsHeap.set thisArg (JsHeap.nameLiteral "paused") (JsHeap.bool true) |> ignore
                dispatchSimpleEvent thisArg (JsHeap.stringLiteral "pause") |> ignore
        JsHeap.undefined()

    let mediaElementCanPlayType (_thisArg: JsHeap.Value) (mediaType: JsHeap.Value) =
        vmCall1 (JsHeap.nameLiteral "mediaCanPlayType") (domStringValue mediaType)

    let mediaElementNoop0 (_thisArg: JsHeap.Value) =
        JsHeap.throwValue (notSupportedErrorValue (JsHeap.stringLiteral "Wireless playback is not supported."))

    let mediaElementNoop1 (_thisArg: JsHeap.Value) (_arg: JsHeap.Value) =
        JsHeap.throwValue (notSupportedErrorValue (JsHeap.stringLiteral "Presentation modes are not supported."))

    let mediaElementGetVideoPlaybackQuality (_thisArg: JsHeap.Value) =
        JsObjectDef.ofValue<ThinElementBrand> (JsHeap.newObject())
        |> JsObjectDef.defineData (JsHeap.nameLiteral "totalVideoFrames") (JsHeap.int 0L)
        |> JsObjectDef.defineData (JsHeap.nameLiteral "droppedVideoFrames") (JsHeap.int 0L)
        |> JsObjectDef.defineData (JsHeap.nameLiteral "corruptedVideoFrames") (JsHeap.int 0L)
        |> JsObjectDef.value

    let textTrackAddCue (thisArg: JsHeap.Value) (cue: JsHeap.Value) =
        let cues = JsHeap.get thisArg (JsHeap.nameLiteral "cues")
        if JsHeap.kind cues = JsHeap.ValueKind.array then
            JsHeap.arrayPush cues cue |> ignore
        JsHeap.undefined()

    let textTrackRemoveCue (thisArg: JsHeap.Value) (cue: JsHeap.Value) =
        let cues = JsHeap.get thisArg (JsHeap.nameLiteral "cues")
        JsHeap.set thisArg (JsHeap.nameLiteral "cues") (removeArrayItem cues cue) |> ignore
        JsHeap.undefined()

    let makeTextTrackObject (kindVal: JsHeap.Value) (labelVal: JsHeap.Value) (langVal: JsHeap.Value) (idVal: JsHeap.Value) (modeVal: JsHeap.Value) =
        JsObjectDef.ofValue<ThinElementBrand> (JsHeap.newObjectWithPrototype eventTargetProtoValue)
        |> JsObjectDef.defineData (JsHeap.nameLiteral "kind") kindVal
        |> JsObjectDef.defineData (JsHeap.nameLiteral "label") labelVal
        |> JsObjectDef.defineData (JsHeap.nameLiteral "language") langVal
        |> JsObjectDef.defineData (JsHeap.nameLiteral "id") idVal
        |> JsObjectDef.defineData (JsHeap.nameLiteral "mode") modeVal
        |> JsObjectDef.defineData (JsHeap.nameLiteral "cues") (JsHeap.newArray 0L)
        |> JsObjectDef.defineData (JsHeap.nameLiteral "activeCues") (JsHeap.newArray 0L)
        |> JsObjectDef.defineData (JsHeap.nameLiteral "oncuechange") (JsHeap.null_())
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "addCue") (JsHeap.nameLiteral "TextTrack.addCue") textTrackAddCue
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "removeCue") (JsHeap.nameLiteral "TextTrack.removeCue") textTrackRemoveCue
        |> JsObjectDef.value

    let trackElementTrack (thisArg: JsHeap.Value) =
        let existing = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.mediaTextTracks
        if usable existing then existing
        else
            let rawKind = attributeValueOrNullNode thisArg (JsHeap.stringLiteral "kind")
            let kindVal =
                if usable rawKind && JsHeap.stringLength rawKind > 0L then rawKind
                else JsHeap.stringLiteral "subtitles"
            let rawLabel = attributeValueOrNullNode thisArg (JsHeap.stringLiteral "label")
            let labelVal = if usable rawLabel then rawLabel else JsHeap.stringLiteral ""
            let rawLang = attributeValueOrNullNode thisArg (JsHeap.stringLiteral "srclang")
            let langVal = if usable rawLang then rawLang else JsHeap.stringLiteral ""
            let rawId = attributeValueOrNullNode thisArg (JsHeap.stringLiteral "id")
            let idVal = if usable rawId then rawId else JsHeap.stringLiteral ""
            let hasDefault = usable (attributeValueOrNullNode thisArg (JsHeap.stringLiteral "default"))
            let modeVal = if hasDefault then JsHeap.stringLiteral "showing" else JsHeap.stringLiteral "disabled"
            let track = makeTextTrackObject kindVal labelVal langVal idVal modeVal
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.mediaTextTracks track |> ignore
            track

    let textTrackListGetTrackById (thisArg: JsHeap.Value) (idArg: JsHeap.Value) =
        let want = JsHeap.toString idArg
        let len = JsHeap.intValue (JsHeap.get thisArg (JsHeap.nameLiteral "length"))
        let mutable i = 0L
        let mutable found = JsHeap.null_()
        while i < len && JsHeap.kind found = JsHeap.ValueKind.null_ do
            let tr = JsHeap.getByValue thisArg (JsHeap.int i)
            if isObjectLike tr && stringValueEquals (JsHeap.get tr (JsHeap.nameLiteral "id")) want then
                found <- tr
            i <- i + 1L
        found

    let syncMediaTextTracks (mediaEl: JsHeap.Value) (tracks: JsHeap.Value) (addedTracks: JsHeap.Value) =
        let prevLen = JsHeap.intValue (JsHeap.get tracks (JsHeap.nameLiteral "length"))
        let mutable count = 0L
        let mutable child = JsHeap.getInvokingAccessors mediaEl (JsHeap.nameLiteral "firstElementChild")
        while isObjectLike child do
            if stringValueEquals (nodeTagLowerValue child) (JsHeap.stringLiteral "track") then
                let protoTr = JsHeap.getInvokingAccessors child (JsHeap.nameLiteral "track")
                let tr = if isObjectLike protoTr then protoTr else trackElementTrack child
                JsHeap.setByValue tracks (JsHeap.int count) tr |> ignore
                count <- count + 1L
            child <- JsHeap.getInvokingAccessors child (JsHeap.nameLiteral "nextElementSibling")
        if JsHeap.kind addedTracks = JsHeap.ValueKind.array then
            let addedLen = JsHeap.arrayLength addedTracks
            let mutable k = 0L
            while k < addedLen do
                let tr = JsHeap.arrayGet addedTracks k
                JsHeap.setByValue tracks (JsHeap.int count) tr |> ignore
                count <- count + 1L
                k <- k + 1L
        let mutable j = count
        while j < prevLen do
            JsHeap.setByValue tracks (JsHeap.int j) (JsHeap.undefined()) |> ignore
            j <- j + 1L
        JsHeap.set tracks (JsHeap.nameLiteral "length") (JsHeap.int count) |> ignore
        tracks

    let mediaElementTextTracks (thisArg: JsHeap.Value) =
        let existing = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.mediaTextTracks
        if usable existing then
            let added = JsHeap.hiddenGet existing JsHeap.HiddenSlot.mediaTextTracks
            syncMediaTextTracks thisArg existing added
        else
            let added = JsHeap.newArray 0L
            let tracks =
                JsObjectDef.ofValue<ThinElementBrand> (JsHeap.newObjectWithPrototype eventTargetProtoValue)
                |> JsObjectDef.defineData (JsHeap.nameLiteral "length") (JsHeap.int 0L)
                |> JsObjectDef.defineData (JsHeap.nameLiteral "onchange") (JsHeap.null_())
                |> JsObjectDef.defineData (JsHeap.nameLiteral "onaddtrack") (JsHeap.null_())
                |> JsObjectDef.defineData (JsHeap.nameLiteral "onremovetrack") (JsHeap.null_())
                |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getTrackById") (JsHeap.nameLiteral "TextTrackList.getTrackById") textTrackListGetTrackById
                |> JsObjectDef.value
            let iterFn = JsHeap.getByValue (JsHeap.newArray 0L) (JsHeap.wellKnownSymbol 1L)
            if usable iterFn then
                JsHeap.defineOwnDataByValue tracks (JsHeap.wellKnownSymbol 1L) iterFn |> ignore
            JsHeap.hiddenSet tracks JsHeap.HiddenSlot.mediaTextTracks added |> ignore
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.mediaTextTracks tracks |> ignore
            syncMediaTextTracks thisArg tracks added

    let mediaElementAddTextTrack (thisArg: JsHeap.Value) (kind: JsHeap.Value) (label: JsHeap.Value) (language: JsHeap.Value) =
        let tracks = mediaElementTextTracks thisArg
        let added = JsHeap.hiddenGet tracks JsHeap.HiddenSlot.mediaTextTracks
        let kindStr = if usable kind then JsHeap.toString kind else JsHeap.stringLiteral "subtitles"
        let labelStr = if usable label then JsHeap.toString label else JsHeap.stringLiteral ""
        let langStr = if usable language then JsHeap.toString language else JsHeap.stringLiteral ""
        let track = makeTextTrackObject kindStr labelStr langStr (JsHeap.stringLiteral "") (JsHeap.stringLiteral "hidden")
        if JsHeap.kind added = JsHeap.ValueKind.array then
            JsHeap.arrayPush added track |> ignore
        syncMediaTextTracks thisArg tracks added |> ignore
        track

    let elementSrcGetter (thisArg: JsHeap.Value) =
        let raw = attributeValueOrNullNode thisArg (JsHeap.stringLiteral "src")
        // A missing attribute reflects as ""; a present empty attribute still resolves.
        if usable raw then resolveUrlAttributeValue raw else JsHeap.stringLiteral ""

    let srcGetter (thisArg: JsHeap.Value) =
        elementSrcGetter thisArg

    let srcSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        let isMedia = tagNameIsMedia (nodeTagLowerValue thisArg)
        let previousLinked =
            if isMedia then objectUrlTarget (reflectedStringAttributeGetter thisArg (JsHeap.stringLiteral "src"))
            else JsHeap.undefined()
        let rawText = reflectedStringAttributeSetter thisArg (JsHeap.stringLiteral "src") value
        if isMedia then
            let linked = objectUrlTarget rawText
            if isMediaSource previousLinked && previousLinked <> linked then
                JsHeap.hiddenSet previousLinked JsHeap.HiddenSlot.mediaSourceDetached (JsHeap.bool true) |> ignore
                JsHeap.hiddenSet previousLinked JsHeap.HiddenSlot.mediaSourceVideo (JsHeap.undefined()) |> ignore
                JsHeap.set previousLinked (JsHeap.nameLiteral "readyState") (JsHeap.stringLiteral "closed") |> ignore
                dispatchSimpleEvent previousLinked (JsHeap.stringLiteral "sourceclose") |> ignore
            if isMediaSource linked then
                resetMediaElement thisArg (resolveUrlAttributeValue rawText) 2L
                JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.mediaVideoSource linked |> ignore
                JsHeap.hiddenSet linked JsHeap.HiddenSlot.mediaSourceDetached (JsHeap.bool false) |> ignore
                JsHeap.hiddenSet linked JsHeap.HiddenSlot.mediaSourceVideo thisArg |> ignore
                let msDur = JsHeap.hiddenGet linked JsHeap.HiddenSlot.mediaSourceDuration
                if isFinitePositiveNumber msDur then
                    JsHeap.set thisArg (JsHeap.nameLiteral "duration") msDur |> ignore
                let mseId = JsHeap.hiddenGet linked JsHeap.HiddenSlot.mediaSourceId
                if JsHeap.kind mseId = JsHeap.ValueKind.number then
                    vmCall2 (JsHeap.nameLiteral "mediaMseAttach") thisArg mseId |> ignore
                if mediaElementLoopGet thisArg = JsHeap.bool true then
                    vmCall2 (JsHeap.nameLiteral "mediaLoop") thisArg (JsHeap.bool true) |> ignore
                queueMediaSourceOpen linked |> ignore
            else
                JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.mediaVideoSource (JsHeap.undefined()) |> ignore
                mediaElementLoad thisArg |> ignore
        JsHeap.undefined()

    // A method read from a style Proxy receives the wrapper as `this`; private
    // style data is on its ordinary target, never in the Proxy's handler slot.
    let styleTarget (value: JsHeap.Value) =
        let target = JsHeap.proxyTarget value
        if isObjectLike target then target else value
    let styleNode (value: JsHeap.Value) =
        let target = styleTarget value
        JsHeap.hiddenGet target JsHeap.HiddenSlot.domOwnerNode
    let thinStyleSetProperty (thisArg: JsHeap.Value) (name: JsHeap.Value) (value: JsHeap.Value) =
        if JsHeap.hiddenGet (styleTarget thisArg) JsHeap.HiddenSlot.styleComputed = JsHeap.bool true then
            JsHeap.throwValue (typeErrorValue (JsHeap.stringLiteral "Cannot modify computed style")) |> ignore
        else vmCall3 (JsHeap.nameLiteral "styleSet") (styleNode thisArg) (JsHeap.toString name) (JsHeap.toString value) |> ignore
        JsHeap.undefined ()

    let thinStyleGetPropertyValue (thisArg: JsHeap.Value) (name: JsHeap.Value) =
        if JsHeap.hiddenGet (styleTarget thisArg) JsHeap.HiddenSlot.styleComputed = JsHeap.bool true then
            vmCall2 (JsHeap.nameLiteral "getComputedStyle") (styleNode thisArg) (JsHeap.toString name)
        else vmCall2 (JsHeap.nameLiteral "styleGet") (styleNode thisArg) (JsHeap.toString name)

    let thinStyleRemoveProperty (thisArg: JsHeap.Value) (name: JsHeap.Value) =
        let old = thinStyleGetPropertyValue thisArg name
        thinStyleSetProperty thisArg name (JsHeap.stringLiteral "") |> ignore
        old

    let thinStyleGet (_thisArg: JsHeap.Value) (target: JsHeap.Value) (prop: JsHeap.Value) (_receiver: JsHeap.Value) =
        let direct = JsHeap.getByValue target prop
        if usable direct then direct
        elif JsHeap.kind prop = JsHeap.ValueKind.string then
            if stringValueEquals prop (JsHeap.stringLiteral "cssText") then
                let value = attributeValueOrNullNode (styleNode target) (JsHeap.stringLiteral "style")
                if usable value then value else JsHeap.stringLiteral ""
            else thinStyleGetPropertyValue target prop
        else direct

    let thinStyleSet (_thisArg: JsHeap.Value) (target: JsHeap.Value) (prop: JsHeap.Value) (value: JsHeap.Value) (_receiver: JsHeap.Value) =
        if JsHeap.hiddenGet target JsHeap.HiddenSlot.styleComputed = JsHeap.bool true then
            JsHeap.throwValue (typeErrorValue (JsHeap.stringLiteral "Cannot modify computed style"))
        else
            if JsHeap.kind prop = JsHeap.ValueKind.string then
                if stringValueEquals prop (JsHeap.stringLiteral "cssText") then
                    elementSetAttribute (styleNode target) (JsHeap.stringLiteral "style") value |> ignore
                else thinStyleSetProperty target prop value |> ignore
            else JsHeap.setByValue target prop value |> ignore
            JsHeap.bool true

    let thinStyleHas (_thisArg: JsHeap.Value) (_target: JsHeap.Value) (_prop: JsHeap.Value) =
        JsHeap.bool true

    let thinCssStyleDeclarationCtor (thisArg: JsHeap.Value) = thisArg
    let cssStyleDeclarationClass =
        JsClass.defineClass<ThinCSSStyleDeclarationBrand, _> (JsHeap.nameLiteral "CSSStyleDeclaration") thinCssStyleDeclarationCtor objectPrototype
    let cssStyleDeclarationProtoValue = cssStyleDeclarationClass |> JsClass.classPrototype |> JsClass.prototypeValue
    JsObjectDef.ofValue<ThinCSSStyleDeclarationBrand> cssStyleDeclarationProtoValue
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "setProperty") (JsHeap.nameLiteral "CSSStyleDeclaration.setProperty") thinStyleSetProperty
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getPropertyValue") (JsHeap.nameLiteral "CSSStyleDeclaration.getPropertyValue") thinStyleGetPropertyValue
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "removeProperty") (JsHeap.nameLiteral "CSSStyleDeclaration.removeProperty") thinStyleRemoveProperty
    |> JsObjectDef.value
    |> ignore

    // Cache the style object on the node.
    let styleGetter (thisArg: JsHeap.Value) =
        let existing = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.styleOwner
        if isObjectLike existing then existing
        else
            let target =
                JsObjectDef.ofValue<ThinCSSStyleDeclarationBrand> (JsHeap.newObjectWithPrototype cssStyleDeclarationProtoValue)
                |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "setProperty") (JsHeap.nameLiteral "CSSStyleDeclaration.setProperty") thinStyleSetProperty
                |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getPropertyValue") (JsHeap.nameLiteral "CSSStyleDeclaration.getPropertyValue") thinStyleGetPropertyValue
                |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "removeProperty") (JsHeap.nameLiteral "CSSStyleDeclaration.removeProperty") thinStyleRemoveProperty
                |> JsObjectDef.value
            JsHeap.hiddenSet target JsHeap.HiddenSlot.domOwnerNode thisArg |> ignore
            let handler = JsHeap.newObjectWithPrototype (JsHeap.null_ ())
            JsHeap.set handler (JsHeap.nameLiteral "get") (JsHeap.functionValue thinStyleGet (JsHeap.nameLiteral "ThinStyle.[[Get]]")) |> ignore
            JsHeap.set handler (JsHeap.nameLiteral "set") (JsHeap.functionValue thinStyleSet (JsHeap.nameLiteral "ThinStyle.[[Set]]")) |> ignore
            JsHeap.set handler (JsHeap.nameLiteral "has") (JsHeap.functionValue thinStyleHas (JsHeap.nameLiteral "ThinStyle.[[Has]]")) |> ignore
            let proxy = JsHeap.proxyCreate target handler
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.styleOwner proxy |> ignore
            proxy

    let styleSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        let styleObj = styleGetter thisArg
        if isObjectLike styleObj then
            JsHeap.set styleObj (JsHeap.nameLiteral "cssText") value |> ignore
        JsHeap.undefined ()

    // dataset (DOMStringMap): a proxy over the element's data-* attributes, so
    // `el.dataset.fooBar` and `el.getAttribute('data-foo-bar')` always agree.
    // The proxy target carries the owner's node id; the proxy is cached
    // per-wrapper in the datasetOwner slot.
    let datasetAttrName (prop: JsHeap.Value) =
        // camelCase -> data-kebab-case ("fooBar" -> "data-foo-bar").
        let propStr = JsHeap.toString prop
        let len = JsHeap.stringLength propStr
        let mutable out = JsHeap.stringLiteral "data-"
        let mutable i = 0L
        while i < len do
            let cu = JsHeap.stringCharCodeAt propStr i
            if cu >= 65L && cu <= 90L then
                out <- JsHeap.concat out (JsHeap.stringFromCodeUnit 45L)
                out <- JsHeap.concat out (JsHeap.stringFromCodeUnit (cu + 32L))
            else
                out <- JsHeap.concat out (JsHeap.stringFromCodeUnit cu)
            i <- i + 1L
        out

    // Names containing '-' or starting with a digit never map to a data-*
    // attribute (WHATWG DOMStringMap).
    let datasetIsValidPropName (prop: JsHeap.Value) =
        let propStr = JsHeap.toString prop
        let len = JsHeap.stringLength propStr
        if len = 0L then false
        else
            let first = JsHeap.stringCharCodeAt propStr 0L
            if first >= 48L && first <= 57L then false
            else
                let mutable i = 0L
                let mutable valid = true
                while valid && i < len do
                    if JsHeap.stringCharCodeAt propStr i = 45L then valid <- false
                    i <- i + 1L
                valid

    let thinDatasetGet (_thisArg: JsHeap.Value) (target: JsHeap.Value) (prop: JsHeap.Value) (_receiver: JsHeap.Value) =
        let direct = JsHeap.getByValue target prop
        if usable direct then direct
        elif JsHeap.kind prop = JsHeap.ValueKind.string && datasetIsValidPropName prop then
            let owner = JsHeap.hiddenGet target JsHeap.HiddenSlot.domOwnerNode
            let value = attributeValueOrNullNode owner (datasetAttrName prop)
            if usable value then value else JsHeap.undefined ()
        else
            JsHeap.undefined ()

    let thinDatasetSet (_thisArg: JsHeap.Value) (target: JsHeap.Value) (prop: JsHeap.Value) (value: JsHeap.Value) (_receiver: JsHeap.Value) =
        if JsHeap.kind prop = JsHeap.ValueKind.string && datasetIsValidPropName prop then
            // Through the element's own setAttribute so attributeChangedCallback
            // observers see dataset writes like any other attribute write.
            let owner = JsHeap.hiddenGet target JsHeap.HiddenSlot.domOwnerNode
            elementSetAttribute owner (datasetAttrName prop) value |> ignore
        else
            JsHeap.setByValue target prop value |> ignore
        JsHeap.bool true

    let thinDatasetHas (_thisArg: JsHeap.Value) (target: JsHeap.Value) (prop: JsHeap.Value) =
        let direct = JsHeap.getByValue target prop
        if usable direct then JsHeap.bool true
        elif JsHeap.kind prop = JsHeap.ValueKind.string && datasetIsValidPropName prop then
            let owner = JsHeap.hiddenGet target JsHeap.HiddenSlot.domOwnerNode
            JsHeap.bool (usable (attributeValueOrNullNode owner (datasetAttrName prop)))
        else
            JsHeap.bool false

    let datasetGetter (thisArg: JsHeap.Value) =
        let existing = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.datasetOwner
        if isObjectLike existing then existing
        else
            let target = JsHeap.newObject ()
            JsHeap.hiddenSet target JsHeap.HiddenSlot.domOwnerNode thisArg |> ignore
            let handler = JsHeap.newObjectWithPrototype (JsHeap.null_ ())
            JsHeap.set handler (JsHeap.nameLiteral "get") (JsHeap.functionValue thinDatasetGet (JsHeap.nameLiteral "DOMStringMap.[[Get]]")) |> ignore
            JsHeap.set handler (JsHeap.nameLiteral "set") (JsHeap.functionValue thinDatasetSet (JsHeap.nameLiteral "DOMStringMap.[[Set]]")) |> ignore
            JsHeap.set handler (JsHeap.nameLiteral "has") (JsHeap.functionValue thinDatasetHas (JsHeap.nameLiteral "DOMStringMap.[[HasProperty]]")) |> ignore
            let proxy = JsHeap.proxyCreate target handler
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.datasetOwner proxy |> ignore
            proxy

    // Script state is VM-owned and must not be reflected into author attributes:
    // such writes would be visible to scripts and MutationObserver.
    let elementReadyStateGetter (thisArg: JsHeap.Value) =
        if stringValueEquals (nodeTagLowerValue thisArg) (JsHeap.stringLiteral "script") then
            vmCall1 (JsHeap.nameLiteral "scriptReadyState") thisArg
        else JsHeap.undefined()

    // Node basics.
    let nodeTypeGetter (thisArg: JsHeap.Value) =
        JsHeap.int (nodeKindValue thisArg)

    let firstChildGetter (thisArg: JsHeap.Value) =
        childAtValue thisArg 0L

    let lastChildGetter (thisArg: JsHeap.Value) =
        let n = childCountValue thisArg
        if n > 0L then childAtValue thisArg (n - 1L) else JsHeap.null_()

    let firstElementChildGetter (thisArg: JsHeap.Value) =
        let children = childrenGetter thisArg
        if JsHeap.arrayLength children > 0L then JsHeap.arrayGetIndex children 0L else JsHeap.null_()

    let lastElementChildGetter (thisArg: JsHeap.Value) =
        let children = childrenGetter thisArg
        let n = JsHeap.arrayLength children
        if n > 0L then JsHeap.arrayGetIndex children (n - 1L) else JsHeap.null_()

    let siblingOf (node: JsHeap.Value) (step: int64) (elementsOnly: bool) =
        vmNode (vmCall3 (JsHeap.nameLiteral "sibling") node (JsHeap.int step) (JsHeap.bool elementsOnly))

    let nextSiblingGetter (thisArg: JsHeap.Value) = siblingOf thisArg 1L false
    let previousSiblingGetter (thisArg: JsHeap.Value) = siblingOf thisArg -1L false
    let nextElementSiblingGetter (thisArg: JsHeap.Value) = siblingOf thisArg 1L true
    let previousElementSiblingGetter (thisArg: JsHeap.Value) = siblingOf thisArg -1L true

    let elementHasAttribute (thisArg: JsHeap.Value) (name: JsHeap.Value) =
        JsHeap.bool (usable (attributeValueOrNullNode thisArg name))

    let elementHasAttributeNS (thisArg: JsHeap.Value) (_ns: JsHeap.Value) (localName: JsHeap.Value) =
        elementHasAttribute thisArg (localNameFromQualifiedName localName)

    /// Give a host's shadow root node its JS face: prototype, host and mode.
    let adoptShadowRoot (host: JsHeap.Value) (shadowRoot: JsHeap.Value) (normalizedMode: JsHeap.Value) =
        if isObjectLike shadowRoot then JsHeap.setPrototype shadowRoot shadowRootProtoValue |> ignore
        JsHeap.hiddenSet host JsHeap.HiddenSlot.shadowRoot shadowRoot |> ignore
        JsHeap.hiddenSet shadowRoot JsHeap.HiddenSlot.shadowHost host |> ignore
        JsHeap.hiddenSet shadowRoot JsHeap.HiddenSlot.shadowMode normalizedMode |> ignore
        JsObjectDef.ofValue<ThinShadowRootBrand> shadowRoot
        |> JsObjectDef.defineProperty (JsHeap.nameLiteral "host") host false true true
        |> JsObjectDef.defineProperty (JsHeap.nameLiteral "mode") normalizedMode false true true
        |> JsObjectDef.value
        |> ignore

    /// The host's shadow root as the JS layer knows it; a root the parser attached
    /// (declarative shadow DOM) is adopted on first sight.
    let knownShadowRoot (host: JsHeap.Value) =
        let known = JsHeap.hiddenGet host JsHeap.HiddenSlot.shadowRoot
        if usable known then known
        else
            let parsed = vmNode (vmCall1 (JsHeap.nameLiteral "shadowRootOf") host)
            if usable parsed then
                let mode = vmCall1 (JsHeap.nameLiteral "shadowRootMode") parsed
                let normalizedMode =
                    if stringValueEquals mode (JsHeap.stringLiteral "closed") then mode else JsHeap.stringLiteral "open"
                adoptShadowRoot host parsed normalizedMode
                parsed
            else known

    let elementAttachShadow (thisArg: JsHeap.Value) (init: JsHeap.Value) =
        let existing = knownShadowRoot thisArg
        if usable existing then
            // A declarative root is handed over emptied (HTML: attachShadow on its host).
            vmCall1 (JsHeap.nameLiteral "takeOverDeclarativeShadow") thisArg |> ignore
            existing
        else
            let rawMode =
                if usable init then JsHeap.get init (JsHeap.nameLiteral "mode")
                else JsHeap.undefined()
            let mode =
                if usable rawMode then lowerText rawMode else JsHeap.stringLiteral "open"
            let normalizedMode =
                if stringValueEquals mode (JsHeap.stringLiteral "closed") then mode else JsHeap.stringLiteral "open"
            let shadowRoot =
                vmNode (vmCall2 (JsHeap.nameLiteral "attachShadow") thisArg normalizedMode)
            adoptShadowRoot thisArg shadowRoot normalizedMode
            shadowRoot

    let elementShadowRootGetter (thisArg: JsHeap.Value) =
        let root = knownShadowRoot thisArg
        if usable root then
            let mode = JsHeap.hiddenGet root JsHeap.HiddenSlot.shadowMode
            if stringValueEquals mode (JsHeap.stringLiteral "closed") then JsHeap.null_() else root
        else
            JsHeap.null_()

    let shadowRootHostGetter (thisArg: JsHeap.Value) =
        let host = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.shadowHost
        if usable host then host else JsHeap.null_()

    let shadowRootModeGetter (thisArg: JsHeap.Value) =
        let mode = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.shadowMode
        if usable mode then mode else JsHeap.stringLiteral "open"

    let shadowRootGetSelection (_thisArg: JsHeap.Value) =
        JsHeap.null_()

    let isConnectedGetter (thisArg: JsHeap.Value) =
        vmCall1 (JsHeap.nameLiteral "isConnected") thisArg

    let elementRect (thisArg: JsHeap.Value) =
        vmCall1 (JsHeap.nameLiteral "layout") thisArg
    let elementClientRects (thisArg: JsHeap.Value) =
        let rects = JsHeap.newArray 0L
        JsHeap.arrayPush rects (elementRect thisArg) |> ignore
        rects
    let elementLayoutProperty (name: JsHeap.Name) (thisArg: JsHeap.Value) =
        JsHeap.get (elementRect thisArg) name
    let elementOffsetLeft (thisArg: JsHeap.Value) = elementLayoutProperty (JsHeap.nameLiteral "x") thisArg
    let elementOffsetTop (thisArg: JsHeap.Value) = elementLayoutProperty (JsHeap.nameLiteral "y") thisArg
    let elementOffsetWidth (thisArg: JsHeap.Value) = elementLayoutProperty (JsHeap.nameLiteral "width") thisArg
    let elementOffsetHeight (thisArg: JsHeap.Value) = elementLayoutProperty (JsHeap.nameLiteral "height") thisArg
    let elementOffsetParent (thisArg: JsHeap.Value) =
        let parent = parentNodeGetter thisArg
        if isObjectLike parent && nodeKindValue parent = 1L then parent else JsHeap.null_()
    let elementClientLeft (_thisArg: JsHeap.Value) = JsHeap.int 0L
    let elementClientTop (_thisArg: JsHeap.Value) = JsHeap.int 0L

    // Populate the prototype chain for the shared-node surface.
    JsObjectDef.ofValue<ThinNodeBrand> nodeProtoValue
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "textContent")
        (JsHeap.functionValue textContentGetter (JsHeap.nameLiteral "Node.textContent.get"))
        (JsHeap.functionValue textContentSetter (JsHeap.nameLiteral "Node.textContent.set"))
        true true
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "nodeValue")
        (JsHeap.functionValue nodeValueGetter (JsHeap.nameLiteral "Node.nodeValue.get"))
        (JsHeap.functionValue nodeValueSetter (JsHeap.nameLiteral "Node.nodeValue.set"))
        true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "parentNode") (JsHeap.functionValue parentNodeGetter (JsHeap.nameLiteral "Node.parentNode.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "childNodes") (JsHeap.functionValue childNodesGetter (JsHeap.nameLiteral "Node.childNodes.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "nodeType") (JsHeap.functionValue nodeTypeGetter (JsHeap.nameLiteral "Node.nodeType.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "firstChild") (JsHeap.functionValue firstChildGetter (JsHeap.nameLiteral "Node.firstChild.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "lastChild") (JsHeap.functionValue lastChildGetter (JsHeap.nameLiteral "Node.lastChild.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "nextSibling") (JsHeap.functionValue nextSiblingGetter (JsHeap.nameLiteral "Node.nextSibling.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "previousSibling") (JsHeap.functionValue previousSiblingGetter (JsHeap.nameLiteral "Node.previousSibling.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "isConnected") (JsHeap.functionValue isConnectedGetter (JsHeap.nameLiteral "Node.isConnected.get")) true true
    |> JsObjectDef.value
    |> ignore

    JsObjectDef.ofValue<ThinTextBrand> textProtoValue
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "data")
        (JsHeap.functionValue textContentGetter (JsHeap.nameLiteral "CharacterData.data.get"))
        (JsHeap.functionValue characterDataSetter (JsHeap.nameLiteral "CharacterData.data.set"))
        true true
    |> JsObjectDef.value
    |> ignore

    JsObjectDef.ofValue<ThinDocumentFragmentBrand> documentFragmentProtoValue
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "querySelector") (JsHeap.nameLiteral "DocumentFragment.querySelector") elementQuerySelector
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "querySelectorAll") (JsHeap.nameLiteral "DocumentFragment.querySelectorAll") elementQuerySelectorAll
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "children") (JsHeap.functionValue childrenGetter (JsHeap.nameLiteral "DocumentFragment.children.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "firstElementChild") (JsHeap.functionValue firstElementChildGetter (JsHeap.nameLiteral "DocumentFragment.firstElementChild.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "lastElementChild") (JsHeap.functionValue lastElementChildGetter (JsHeap.nameLiteral "DocumentFragment.lastElementChild.get")) true true
    |> JsObjectDef.value
    |> ignore

    JsObjectDef.ofValue<ThinShadowRootBrand> shadowRootProtoValue
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "host") (JsHeap.functionValue shadowRootHostGetter (JsHeap.nameLiteral "ShadowRoot.host.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "mode") (JsHeap.functionValue shadowRootModeGetter (JsHeap.nameLiteral "ShadowRoot.mode.get")) true true
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getSelection") (JsHeap.nameLiteral "ShadowRoot.getSelection") shadowRootGetSelection
    |> JsObjectDef.value
    |> ignore

    JsObjectDef.ofValue<ThinElementBrand> elementProtoChainValue
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "setAttribute") (JsHeap.nameLiteral "Element.setAttribute") elementSetAttribute
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "removeAttribute") (JsHeap.nameLiteral "Element.removeAttribute") elementRemoveAttribute
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getAttribute") (JsHeap.nameLiteral "Element.getAttribute") getAttributeMethod
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getAttributeNS") (JsHeap.nameLiteral "Element.getAttributeNS") getAttributeNSMethod
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getAttributeNames") (JsHeap.nameLiteral "Element.getAttributeNames") elementGetAttributeNames
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "hasAttribute") (JsHeap.nameLiteral "Element.hasAttribute") elementHasAttribute
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "hasAttributeNS") (JsHeap.nameLiteral "Element.hasAttributeNS") elementHasAttributeNS
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "hasAttributes") (JsHeap.nameLiteral "Element.hasAttributes") elementHasAttributes
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "removeAttributeNS") (JsHeap.nameLiteral "Element.removeAttributeNS") elementRemoveAttributeNS
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "attachShadow") (JsHeap.nameLiteral "Element.attachShadow") elementAttachShadow
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "attributes") (JsHeap.functionValue elementAttributesGetter (JsHeap.nameLiteral "Element.attributes.get")) true true
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "querySelector") (JsHeap.nameLiteral "Element.querySelector") elementQuerySelector
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "querySelectorAll") (JsHeap.nameLiteral "Element.querySelectorAll") elementQuerySelectorAll
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "matches") (JsHeap.nameLiteral "Element.matches") elementMatches
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "matchesSelector") (JsHeap.nameLiteral "Element.matchesSelector") elementMatches
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "webkitMatchesSelector") (JsHeap.nameLiteral "Element.webkitMatchesSelector") elementMatches
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "mozMatchesSelector") (JsHeap.nameLiteral "Element.mozMatchesSelector") elementMatches
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "msMatchesSelector") (JsHeap.nameLiteral "Element.msMatchesSelector") elementMatches
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "oMatchesSelector") (JsHeap.nameLiteral "Element.oMatchesSelector") elementMatches
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getElementsByTagName") (JsHeap.nameLiteral "Element.getElementsByTagName") elementGetElementsByTagName
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getElementsByClassName") (JsHeap.nameLiteral "Element.getElementsByClassName") elementGetElementsByClassName
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "children") (JsHeap.functionValue childrenGetter (JsHeap.nameLiteral "Element.children.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "childElementCount") (JsHeap.functionValue childElementCountGetter (JsHeap.nameLiteral "Element.childElementCount.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "firstElementChild") (JsHeap.functionValue firstElementChildGetter (JsHeap.nameLiteral "Element.firstElementChild.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "lastElementChild") (JsHeap.functionValue lastElementChildGetter (JsHeap.nameLiteral "Element.lastElementChild.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "nextElementSibling") (JsHeap.functionValue nextElementSiblingGetter (JsHeap.nameLiteral "Element.nextElementSibling.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "previousElementSibling") (JsHeap.functionValue previousElementSiblingGetter (JsHeap.nameLiteral "Element.previousElementSibling.get")) true true
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "value")
        (JsHeap.functionValue formValueGetter (JsHeap.nameLiteral "HTMLElement.value.get"))
        (JsHeap.functionValue formValueSetter (JsHeap.nameLiteral "HTMLElement.value.set"))
        true true
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "checked")
        (JsHeap.functionValue checkedGetter (JsHeap.nameLiteral "HTMLInputElement.checked.get"))
        (JsHeap.functionValue checkedSetter (JsHeap.nameLiteral "HTMLInputElement.checked.set"))
        true true
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "type")
        (JsHeap.functionValue typeGetter (JsHeap.nameLiteral "HTMLElement.type.get"))
        (JsHeap.functionValue typeSetter (JsHeap.nameLiteral "HTMLElement.type.set"))
        true true
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "placeholder")
        (JsHeap.functionValue reflect_placeholderGet (JsHeap.nameLiteral "HTMLElement.placeholder.get"))
        (JsHeap.functionValue reflect_placeholderSet (JsHeap.nameLiteral "HTMLElement.placeholder.set"))
        true true
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "alt")
        (JsHeap.functionValue reflect_altGet (JsHeap.nameLiteral "HTMLElement.alt.get"))
        (JsHeap.functionValue reflect_altSet (JsHeap.nameLiteral "HTMLElement.alt.set"))
        true true
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "rel")
        (JsHeap.functionValue reflect_relGet (JsHeap.nameLiteral "HTMLElement.rel.get"))
        (JsHeap.functionValue reflect_relSet (JsHeap.nameLiteral "HTMLElement.rel.set"))
        true true
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "lang")
        (JsHeap.functionValue reflect_langGet (JsHeap.nameLiteral "HTMLElement.lang.get"))
        (JsHeap.functionValue reflect_langSet (JsHeap.nameLiteral "HTMLElement.lang.set"))
        true true
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "dir")
        (JsHeap.functionValue reflect_dirGet (JsHeap.nameLiteral "HTMLElement.dir.get"))
        (JsHeap.functionValue reflect_dirSet (JsHeap.nameLiteral "HTMLElement.dir.set"))
        true true
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "htmlFor")
        (JsHeap.functionValue reflect_htmlForGet (JsHeap.nameLiteral "HTMLElement.htmlFor.get"))
        (JsHeap.functionValue reflect_htmlForSet (JsHeap.nameLiteral "HTMLElement.htmlFor.set"))
        true true
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "disabled")
        (JsHeap.functionValue reflect_disabledGet (JsHeap.nameLiteral "HTMLElement.disabled.get"))
        (JsHeap.functionValue reflect_disabledSet (JsHeap.nameLiteral "HTMLElement.disabled.set"))
        true true
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "readOnly")
        (JsHeap.functionValue reflect_readOnlyGet (JsHeap.nameLiteral "HTMLElement.readOnly.get"))
        (JsHeap.functionValue reflect_readOnlySet (JsHeap.nameLiteral "HTMLElement.readOnly.set"))
        true true
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "required")
        (JsHeap.functionValue reflect_requiredGet (JsHeap.nameLiteral "HTMLElement.required.get"))
        (JsHeap.functionValue reflect_requiredSet (JsHeap.nameLiteral "HTMLElement.required.set"))
        true true
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "autofocus")
        (JsHeap.functionValue reflect_autofocusGet (JsHeap.nameLiteral "HTMLElement.autofocus.get"))
        (JsHeap.functionValue reflect_autofocusSet (JsHeap.nameLiteral "HTMLElement.autofocus.set"))
        true true
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "multiple")
        (JsHeap.functionValue reflect_multipleGet (JsHeap.nameLiteral "HTMLElement.multiple.get"))
        (JsHeap.functionValue reflect_multipleSet (JsHeap.nameLiteral "HTMLElement.multiple.set"))
        true true
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "name")
        (JsHeap.functionValue nameGetter (JsHeap.nameLiteral "HTMLElement.name.get"))
        (JsHeap.functionValue nameSetter (JsHeap.nameLiteral "HTMLElement.name.set"))
        true true
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "defaultValue")
        (JsHeap.functionValue defaultValueGetter (JsHeap.nameLiteral "HTMLElement.defaultValue.get"))
        (JsHeap.functionValue defaultValueSetter (JsHeap.nameLiteral "HTMLElement.defaultValue.set"))
        true true
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "defaultChecked")
        (JsHeap.functionValue defaultCheckedGetter (JsHeap.nameLiteral "HTMLInputElement.defaultChecked.get"))
        (JsHeap.functionValue defaultCheckedSetter (JsHeap.nameLiteral "HTMLInputElement.defaultChecked.set"))
        true true
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "innerText")
        (JsHeap.functionValue textContentGetter (JsHeap.nameLiteral "HTMLElement.innerText.get"))
        (JsHeap.functionValue textContentSetter (JsHeap.nameLiteral "HTMLElement.innerText.set"))
        true true
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "focus") (JsHeap.nameLiteral "HTMLElement.focus") elementFocusNoop
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "blur") (JsHeap.nameLiteral "HTMLElement.blur") elementFocusNoop
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "id")
        (JsHeap.functionValue idGetter (JsHeap.nameLiteral "Element.id.get"))
        (JsHeap.functionValue idSetter (JsHeap.nameLiteral "Element.id.set"))
        true true
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "className")
        (JsHeap.functionValue classNameGetter (JsHeap.nameLiteral "Element.className.get"))
        (JsHeap.functionValue classNameSetter (JsHeap.nameLiteral "Element.className.set"))
        true true
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "src")
        (JsHeap.functionValue srcGetter (JsHeap.nameLiteral "Element.src.get"))
        (JsHeap.functionValue srcSetter (JsHeap.nameLiteral "Element.src.set"))
        true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "dataset") (JsHeap.functionValue datasetGetter (JsHeap.nameLiteral "HTMLElement.dataset.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "readyState") (JsHeap.functionValue elementReadyStateGetter (JsHeap.nameLiteral "Element.readyState.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "shadowRoot") (JsHeap.functionValue elementShadowRootGetter (JsHeap.nameLiteral "Element.shadowRoot.get")) true true
    |> JsObjectDef.value
    |> ignore
    JsObjectDef.ofValue<ThinElementBrand> elementProtoChainValue
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getBoundingClientRect") (JsHeap.nameLiteral "Element.getBoundingClientRect") elementRect
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getClientRects") (JsHeap.nameLiteral "Element.getClientRects") elementClientRects
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "offsetLeft") (JsHeap.functionValue elementOffsetLeft (JsHeap.nameLiteral "Element.offsetLeft.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "offsetTop") (JsHeap.functionValue elementOffsetTop (JsHeap.nameLiteral "Element.offsetTop.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "offsetWidth") (JsHeap.functionValue elementOffsetWidth (JsHeap.nameLiteral "Element.offsetWidth.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "offsetHeight") (JsHeap.functionValue elementOffsetHeight (JsHeap.nameLiteral "Element.offsetHeight.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "offsetParent") (JsHeap.functionValue elementOffsetParent (JsHeap.nameLiteral "Element.offsetParent.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "clientWidth") (JsHeap.functionValue elementOffsetWidth (JsHeap.nameLiteral "Element.clientWidth.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "clientHeight") (JsHeap.functionValue elementOffsetHeight (JsHeap.nameLiteral "Element.clientHeight.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "clientLeft") (JsHeap.functionValue elementClientLeft (JsHeap.nameLiteral "Element.clientLeft.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "clientTop") (JsHeap.functionValue elementClientTop (JsHeap.nameLiteral "Element.clientTop.get")) true true
    |> JsObjectDef.value
    |> ignore

    JsObjectDef.ofValue<ThinHTMLElementBrand> htmlElementProtoValue
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "style")
        (JsHeap.functionValue styleGetter (JsHeap.nameLiteral "HTMLElement.style.get"))
        (JsHeap.functionValue styleSetter (JsHeap.nameLiteral "HTMLElement.style.set"))
        true true
    |> JsObjectDef.value
    |> ignore
    JsObjectDef.ofValue<ThinElementBrand> elementProtoChainValue
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "style")
        (JsHeap.functionValue styleGetter (JsHeap.nameLiteral "Element.style.get"))
        (JsHeap.functionValue styleSetter (JsHeap.nameLiteral "Element.style.set"))
        true true
    |> JsObjectDef.value
    |> ignore

    JsObjectDef.ofValue<ThinHTMLMediaElementBrand> htmlMediaElementProtoValue
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "load") (JsHeap.nameLiteral "HTMLMediaElement.load") mediaElementLoad
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "play") (JsHeap.nameLiteral "HTMLMediaElement.play") mediaElementPlay
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "pause") (JsHeap.nameLiteral "HTMLMediaElement.pause") mediaElementPause
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "canPlayType") (JsHeap.nameLiteral "HTMLMediaElement.canPlayType") mediaElementCanPlayType
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "webkitShowPlaybackTargetPicker") (JsHeap.nameLiteral "HTMLMediaElement.webkitShowPlaybackTargetPicker") mediaElementNoop0
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "webkitSetPresentationMode") (JsHeap.nameLiteral "HTMLMediaElement.webkitSetPresentationMode") mediaElementNoop1
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "textTracks")
        (JsHeap.functionValue mediaElementTextTracks (JsHeap.nameLiteral "HTMLMediaElement.textTracks.get"))
        true true
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "addTextTrack") (JsHeap.nameLiteral "HTMLMediaElement.addTextTrack") mediaElementAddTextTrack
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "loop")
        (JsHeap.functionValue mediaElementLoopGet (JsHeap.nameLiteral "HTMLMediaElement.loop.get"))
        (JsHeap.functionValue mediaElementLoopSet (JsHeap.nameLiteral "HTMLMediaElement.loop.set"))
        true true
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "autoplay")
        (JsHeap.functionValue mediaElementAutoplayGet (JsHeap.nameLiteral "HTMLMediaElement.autoplay.get"))
        (JsHeap.functionValue mediaElementAutoplaySet (JsHeap.nameLiteral "HTMLMediaElement.autoplay.set"))
        true true
    |> JsObjectDef.defineData (JsHeap.nameLiteral "srcObject") (JsHeap.null_())
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "__browserNodeId") (JsHeap.nameLiteral "HTMLMediaElement.__browserNodeId") mediaElementNodeId
    |> JsObjectDef.value
    |> ignore

    JsObjectDef.ofValue<ThinHTMLVideoElementBrand> htmlVideoElementProtoValue
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getVideoPlaybackQuality") (JsHeap.nameLiteral "HTMLVideoElement.getVideoPlaybackQuality") mediaElementGetVideoPlaybackQuality
    |> JsObjectDef.value
    |> ignore

    let mediaSourceClass =
        JsClass.defineClass<ThinMediaSourceBrand, _> (JsHeap.nameLiteral "MediaSource") mediaSourceCtor eventTargetProtoValue
        |> JsClass.defineNamedStaticMethod (JsHeap.nameLiteral "isTypeSupported") (JsHeap.nameLiteral "MediaSource.isTypeSupported") mediaSourceIsTypeSupported
    let mediaSourcePrototypeValue = mediaSourceClass |> JsClass.classPrototype |> JsClass.prototypeValue
    JsObjectDef.ofValue<ThinMediaSourceBrand> mediaSourcePrototypeValue
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "addSourceBuffer") (JsHeap.nameLiteral "MediaSource.addSourceBuffer") mediaSourceAddSourceBuffer
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "removeSourceBuffer") (JsHeap.nameLiteral "MediaSource.removeSourceBuffer") mediaSourceRemoveSourceBuffer
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "endOfStream") (JsHeap.nameLiteral "MediaSource.endOfStream") mediaSourceEndOfStream
    |> JsObjectDef.value
    |> ignore

    // MediaError: instances come from the host's media error event (HTMLMediaElement.error).
    let mediaErrorCtor (_thisArg: JsHeap.Value) =
        JsHeap.throwValue (typeErrorValue (JsHeap.stringLiteral "Illegal constructor"))
    let mediaErrorClass =
        JsClass.defineClass<ThinMediaErrorBrand, _> (JsHeap.nameLiteral "MediaError") mediaErrorCtor objectPrototype

    let sourceBufferClass =
        JsClass.defineClass<ThinSourceBufferBrand, _> (JsHeap.nameLiteral "SourceBuffer") sourceBufferCtor eventTargetProtoValue
    let sourceBufferPrototypeValue = sourceBufferClass |> JsClass.classPrototype |> JsClass.prototypeValue
    JsObjectDef.ofValue<ThinSourceBufferBrand> sourceBufferPrototypeValue
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "appendBuffer") (JsHeap.nameLiteral "SourceBuffer.appendBuffer") sourceBufferAppendBuffer
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "remove") (JsHeap.nameLiteral "SourceBuffer.remove") sourceBufferRemove
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "abort") (JsHeap.nameLiteral "SourceBuffer.abort") sourceBufferAbort
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "changeType") (JsHeap.nameLiteral "SourceBuffer.changeType") sourceBufferChangeType
    |> JsObjectDef.value
    |> ignore

    let documentBodyGetter (thisArg: JsHeap.Value) =
        elementQuerySelector thisArg (JsHeap.stringLiteral "body")

    let documentElementGetter (thisArg: JsHeap.Value) =
        let mutable index = 0L
        let count = childCountValue thisArg
        let mutable found = JsHeap.null_()
        while index < count && not (isObjectLike found) do
            let child = childAtValue thisArg index
            if isObjectLike child && nodeKindValue child = 1L then found <- child
            index <- index + 1L
        found

    let documentNodeTypeGetter (_thisArg: JsHeap.Value) =
        JsHeap.int 9L

    let documentNodeNameGetter (_thisArg: JsHeap.Value) =
        JsHeap.stringLiteral "#document"

    let documentNullGetter (_thisArg: JsHeap.Value) =
        JsHeap.null_()

    let documentReadyStateGetter (thisArg: JsHeap.Value) =
        vmCall1 (JsHeap.nameLiteral "readyState") thisArg

    let documentHiddenGetter (_thisArg: JsHeap.Value) =
        JsHeap.bool false

    let documentVisibilityStateGetter (_thisArg: JsHeap.Value) =
        JsHeap.stringLiteral "visible"

    let documentCurrentScriptGetter (thisArg: JsHeap.Value) =
        vmCall1 (JsHeap.nameLiteral "currentScript") thisArg

    // Cookie: enough surface for feature checks (string ops never throw).
    let documentCookieGetter (_thisArg: JsHeap.Value) = JsHeap.stringLiteral ""
    let documentCookieSetter (_thisArg: JsHeap.Value) (_value: JsHeap.Value) = JsHeap.undefined ()

    // document.location is the window's Location (HTML): window.location is an accessor,
    // so read it through its getter (a plain get of an accessor property gives undefined).
    let documentLocationGetter (_thisArg: JsHeap.Value) =
        let location = JsHeap.getByStringInvokingAccessors (JsHeap.globalThis()) (JsHeap.stringLiteral "location")
        if JsHeap.hasException() then JsHeap.takeException() |> ignore
        location

    let documentUrlGetter (_thisArg: JsHeap.Value) =
        locationComponent 1L

    let documentDomainGetter (_thisArg: JsHeap.Value) = locationComponent 10L

    let documentReferrerGetter (_thisArg: JsHeap.Value) = JsHeap.stringLiteral ""

    let documentDefaultViewGetter (_thisArg: JsHeap.Value) =
        JsHeap.globalThis()

    let documentTagCollection (document: JsHeap.Value) (tag: JsHeap.Value) =
        queryAllToArray document 1L tag

    let documentScriptsGetter (thisArg: JsHeap.Value) =
        documentTagCollection thisArg (JsHeap.stringLiteral "script")

    let documentFormsGetter (thisArg: JsHeap.Value) =
        documentTagCollection thisArg (JsHeap.stringLiteral "form")

    let documentImagesGetter (thisArg: JsHeap.Value) =
        documentTagCollection thisArg (JsHeap.stringLiteral "img")

    let documentLinksGetter (thisArg: JsHeap.Value) =
        documentTagCollection thisArg (JsHeap.stringLiteral "a")

    let documentAnchorsGetter (thisArg: JsHeap.Value) =
        documentTagCollection thisArg (JsHeap.stringLiteral "a")

    let documentElementFromPoint (_thisArg: JsHeap.Value) (x: JsHeap.Value) (y: JsHeap.Value) =
        vmCall2 (JsHeap.nameLiteral "elementFromPoint") x y
    /// The hit element and its ancestors, innermost first (CSSOM View elementsFromPoint, without
    /// the other boxes painted under the point).
    let documentElementsFromPoint (thisArg: JsHeap.Value) (x: JsHeap.Value) (y: JsHeap.Value) =
        let result = JsHeap.newArray 0L
        let mutable current = documentElementFromPoint thisArg x y
        while isObjectLike current && nodeKindValue current = 1L do
            JsHeap.arrayPush result current |> ignore
            current <- parentNodeGetter current
        result
    let documentHasFocus (_thisArg: JsHeap.Value) =
        JsHeap.bool false

    let documentTitleElement (document: JsHeap.Value) =
        vmNode (vmCall1 (JsHeap.nameLiteral "htmlTitleElement") document)

    let isAsciiWhitespace (code: int64) =
        code = 9L || code = 10L || code = 12L || code = 13L || code = 32L

    let collapseAsciiWhitespace (raw: JsHeap.Value) =
        let len = JsHeap.stringLength raw
        let mutable i = 0L
        let mutable out = JsHeap.stringLiteral ""
        let mutable needSpace = false
        while i < len do
            while i < len && isAsciiWhitespace (JsHeap.stringCharCodeAt raw i) do
                i <- i + 1L
            if i < len then
                let start = i
                while i < len && not (isAsciiWhitespace (JsHeap.stringCharCodeAt raw i)) do
                    i <- i + 1L
                if needSpace then
                    out <- JsHeap.concat out (JsHeap.stringLiteral " ")
                out <- JsHeap.concat out (JsHeap.stringSlice raw start (i - start))
                needSpace <- true
        out

    let documentTitleGetter (thisArg: JsHeap.Value) =
        let title = documentTitleElement thisArg
        if usable title then collapseAsciiWhitespace (textContentGetter title)
        else JsHeap.stringLiteral ""

    let documentTitleSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        let title = documentTitleElement thisArg
        if usable title then
            textContentSetter title value |> ignore
        else
            // No <title> yet: the setter appends one to <head> (HTML, "document.title").
            let head = JsHeap.getInvokingAccessors thisArg (JsHeap.nameLiteral "head")
            if usable head then
                let created =
                    JsHeap.call1 (JsHeap.get thisArg (JsHeap.nameLiteral "createElement")) thisArg (JsHeap.stringLiteral "title")
                if usable created then
                    textContentSetter created value |> ignore
                    JsHeap.call1 (JsHeap.get head (JsHeap.nameLiteral "appendChild")) head created |> ignore
        JsHeap.undefined()

    let domParserParseFromString (_thisArg: JsHeap.Value) (html: JsHeap.Value) (_mimeType: JsHeap.Value) =
        vmCall2 (JsHeap.nameLiteral "parseHtml") (JsHeap.get vmOperations (JsHeap.nameLiteral "document")) (JsHeap.toString html)

    let implementationCreateHTMLDocument (_thisArg: JsHeap.Value) (_title: JsHeap.Value) =
        vmCall2 (JsHeap.nameLiteral "parseHtml") (JsHeap.get vmOperations (JsHeap.nameLiteral "document"))
            (JsHeap.stringLiteral "<!doctype html><html><head></head><body></body></html>")

    let implementationObj =
        JsObjectDef.ofValue<ThinDocumentBrand> (JsHeap.newObject ())
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "createHTMLDocument") (JsHeap.nameLiteral "DOMImplementation.createHTMLDocument") implementationCreateHTMLDocument
        |> JsObjectDef.value

    // document.contains(node) = is the node attached to this document's tree.
    let documentContains (thisArg: JsHeap.Value) (node: JsHeap.Value) =
        vmCall2 (JsHeap.nameLiteral "contains") thisArg node
    let documentWrite (thisArg: JsHeap.Value) (html: JsHeap.Value) =
        if JsHeap.kind html <> JsHeap.ValueKind.undefined then
            vmCall2 (JsHeap.nameLiteral "documentWrite") thisArg (JsHeap.toString html) |> ignore
        JsHeap.undefined()
    let documentOpen (thisArg: JsHeap.Value) =
        vmCall1 (JsHeap.nameLiteral "documentOpen") thisArg |> ignore
        thisArg
    let documentWriteln (thisArg: JsHeap.Value) (html: JsHeap.Value) =
        let s = if JsHeap.kind html = JsHeap.ValueKind.undefined then JsHeap.stringLiteral "" else JsHeap.toString html
        documentWrite thisArg (JsHeap.concat s (JsHeap.stringLiteral "\n"))
    let documentClose (thisArg: JsHeap.Value) =
        vmCall1 (JsHeap.nameLiteral "documentClose") thisArg |> ignore
        JsHeap.undefined()

    let documentObj =
        let sharedDocument = JsHeap.get vmOperations (JsHeap.nameLiteral "document")
        JsHeap.setPrototype sharedDocument documentProtoValue |> ignore
        JsObjectDef.ofValue<ThinDocumentBrand> sharedDocument
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "contains") (JsHeap.nameLiteral "Document.contains") documentContains
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "hasFocus") (JsHeap.nameLiteral "Document.hasFocus") documentHasFocus
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "readyState") (JsHeap.functionValue documentReadyStateGetter (JsHeap.nameLiteral "Document.readyState.get")) true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "hidden") (JsHeap.functionValue documentHiddenGetter (JsHeap.nameLiteral "Document.hidden.get")) true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "visibilityState") (JsHeap.functionValue documentVisibilityStateGetter (JsHeap.nameLiteral "Document.visibilityState.get")) true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "currentScript") (JsHeap.functionValue documentCurrentScriptGetter (JsHeap.nameLiteral "Document.currentScript.get")) true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "defaultView") (JsHeap.functionValue documentDefaultViewGetter (JsHeap.nameLiteral "Document.defaultView.get")) true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "scripts") (JsHeap.functionValue documentScriptsGetter (JsHeap.nameLiteral "Document.scripts.get")) true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "forms") (JsHeap.functionValue documentFormsGetter (JsHeap.nameLiteral "Document.forms.get")) true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "images") (JsHeap.functionValue documentImagesGetter (JsHeap.nameLiteral "Document.images.get")) true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "links") (JsHeap.functionValue documentLinksGetter (JsHeap.nameLiteral "Document.links.get")) true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "anchors") (JsHeap.functionValue documentAnchorsGetter (JsHeap.nameLiteral "Document.anchors.get")) true true
        |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "title")
            (JsHeap.functionValue documentTitleGetter (JsHeap.nameLiteral "Document.title.get"))
            (JsHeap.functionValue documentTitleSetter (JsHeap.nameLiteral "Document.title.set"))
            true true
        |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "cookie")
            (JsHeap.functionValue documentCookieGetter (JsHeap.nameLiteral "Document.cookie.get"))
            (JsHeap.functionValue documentCookieSetter (JsHeap.nameLiteral "Document.cookie.set"))
            true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "URL") (JsHeap.functionValue documentUrlGetter (JsHeap.nameLiteral "Document.URL.get")) true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "documentURI") (JsHeap.functionValue documentUrlGetter (JsHeap.nameLiteral "Document.documentURI.get")) true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "domain") (JsHeap.functionValue documentDomainGetter (JsHeap.nameLiteral "Document.domain.get")) true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "referrer") (JsHeap.functionValue documentReferrerGetter (JsHeap.nameLiteral "Document.referrer.get")) true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "location") (JsHeap.functionValue documentLocationGetter (JsHeap.nameLiteral "Document.location.get")) true true
        |> JsObjectDef.defineData (JsHeap.nameLiteral "implementation") implementationObj
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "documentElement") (JsHeap.functionValue documentElementGetter (JsHeap.nameLiteral "Document.documentElement.get")) true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "scrollingElement") (JsHeap.functionValue documentElementGetter (JsHeap.nameLiteral "Document.scrollingElement.get")) true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "nodeType") (JsHeap.functionValue documentNodeTypeGetter (JsHeap.nameLiteral "Document.nodeType.get")) true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "nodeName") (JsHeap.functionValue documentNodeNameGetter (JsHeap.nameLiteral "Document.nodeName.get")) true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "ownerDocument") (JsHeap.functionValue documentNullGetter (JsHeap.nameLiteral "Document.ownerDocument.get")) true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "parentNode") (JsHeap.functionValue documentNullGetter (JsHeap.nameLiteral "Document.parentNode.get")) true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "parentElement") (JsHeap.functionValue documentNullGetter (JsHeap.nameLiteral "Document.parentElement.get")) true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "body") (JsHeap.functionValue documentBodyGetter (JsHeap.nameLiteral "Document.body.get")) true true
        |> JsObjectDef.value

    JsObjectDef.ofValue<ThinDocumentBrand> documentProtoValue
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "contains") (JsHeap.nameLiteral "Document.contains") documentContains
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "hasFocus") (JsHeap.nameLiteral "Document.hasFocus") documentHasFocus
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "elementFromPoint") (JsHeap.nameLiteral "Document.elementFromPoint") documentElementFromPoint
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "elementsFromPoint") (JsHeap.nameLiteral "Document.elementsFromPoint") documentElementsFromPoint
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "readyState") (JsHeap.functionValue documentReadyStateGetter (JsHeap.nameLiteral "Document.readyState.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "hidden") (JsHeap.functionValue documentHiddenGetter (JsHeap.nameLiteral "Document.hidden.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "visibilityState") (JsHeap.functionValue documentVisibilityStateGetter (JsHeap.nameLiteral "Document.visibilityState.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "currentScript") (JsHeap.functionValue documentCurrentScriptGetter (JsHeap.nameLiteral "Document.currentScript.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "defaultView") (JsHeap.functionValue documentDefaultViewGetter (JsHeap.nameLiteral "Document.defaultView.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "scripts") (JsHeap.functionValue documentScriptsGetter (JsHeap.nameLiteral "Document.scripts.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "forms") (JsHeap.functionValue documentFormsGetter (JsHeap.nameLiteral "Document.forms.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "images") (JsHeap.functionValue documentImagesGetter (JsHeap.nameLiteral "Document.images.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "links") (JsHeap.functionValue documentLinksGetter (JsHeap.nameLiteral "Document.links.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "anchors") (JsHeap.functionValue documentAnchorsGetter (JsHeap.nameLiteral "Document.anchors.get")) true true
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "title")
        (JsHeap.functionValue documentTitleGetter (JsHeap.nameLiteral "Document.title.get"))
        (JsHeap.functionValue documentTitleSetter (JsHeap.nameLiteral "Document.title.set"))
        true true
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "cookie")
        (JsHeap.functionValue documentCookieGetter (JsHeap.nameLiteral "Document.cookie.get"))
        (JsHeap.functionValue documentCookieSetter (JsHeap.nameLiteral "Document.cookie.set"))
        true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "URL") (JsHeap.functionValue documentUrlGetter (JsHeap.nameLiteral "Document.URL.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "documentURI") (JsHeap.functionValue documentUrlGetter (JsHeap.nameLiteral "Document.documentURI.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "domain") (JsHeap.functionValue documentDomainGetter (JsHeap.nameLiteral "Document.domain.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "referrer") (JsHeap.functionValue documentReferrerGetter (JsHeap.nameLiteral "Document.referrer.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "location") (JsHeap.functionValue documentLocationGetter (JsHeap.nameLiteral "Document.location.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "documentElement") (JsHeap.functionValue documentElementGetter (JsHeap.nameLiteral "Document.documentElement.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "scrollingElement") (JsHeap.functionValue documentElementGetter (JsHeap.nameLiteral "Document.scrollingElement.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "body") (JsHeap.functionValue documentBodyGetter (JsHeap.nameLiteral "Document.body.get")) true true
    |> JsObjectDef.value
    |> ignore
    JsObjectDef.ofValue<ThinDocumentBrand> documentProtoValue
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "open") (JsHeap.nameLiteral "Document.open") documentOpen
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "write") (JsHeap.nameLiteral "Document.write") documentWrite
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "writeln") (JsHeap.nameLiteral "Document.writeln") documentWriteln
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "close") (JsHeap.nameLiteral "Document.close") documentClose
    |> JsObjectDef.value
    |> ignore


    JsObjectDef.ofValue<ThinDOMParserBrand> domParserProtoValue
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "parseFromString") (JsHeap.nameLiteral "DOMParser.parseFromString") domParserParseFromString
    |> JsObjectDef.value
    |> ignore

    let customElementNameHasHyphen (name: JsHeap.Value) =
        let len = JsHeap.stringLength name
        let mutable i = 0L
        let mutable found = false
        while i < len && not found do
            if JsHeap.stringCharCodeAt name i = 45L then
                found <- true
            i <- i + 1L
        found

    let customElementRegistryDefinitions (registry: JsHeap.Value) =
        let existing = JsHeap.get registry (JsHeap.nameLiteral "__definitions")
        if isObjectLike existing then
            existing
        else
            let created = JsHeap.newObject()
            JsHeap.set registry (JsHeap.nameLiteral "__definitions") created |> ignore
            created

    let customElementRegistryNames (registry: JsHeap.Value) =
        let existing = JsHeap.get registry (JsHeap.nameLiteral "__names")
        if JsHeap.kind existing = JsHeap.ValueKind.array then
            existing
        else
            let created = JsHeap.newArray 0L
            JsHeap.set registry (JsHeap.nameLiteral "__names") created |> ignore
            created

    let customElementCtorForNameInRegistry (registry: JsHeap.Value) (nameValue: JsHeap.Value) =
        let name = lowerText nameValue
        if isObjectLike registry && customElementNameHasHyphen name then
            let ctor = JsHeap.getByValue (customElementRegistryDefinitions registry) name
            if isFunction ctor then ctor else JsHeap.undefined()
        else
            JsHeap.undefined()

    let customElementIsUpgraded (element: JsHeap.Value) =
        JsHeap.hiddenGet element JsHeap.HiddenSlot.customElementUpgraded = JsHeap.bool true

    let customElementMarkUpgraded (element: JsHeap.Value) =
        JsHeap.hiddenSet element JsHeap.HiddenSlot.customElementUpgraded (JsHeap.bool true) |> ignore
        JsHeap.hiddenSet element JsHeap.HiddenSlot.customElementState (JsHeap.int 1L) |> ignore

    let customElementPrototypeForCtor (ctor: JsHeap.Value) =
        if isFunction ctor then
            let prototype = JsHeap.get ctor (JsHeap.nameLiteral "prototype")
            if isObjectLike prototype then prototype else htmlElementProtoValue
        else
            htmlElementProtoValue

    let customElementDisableUpgradeActive (element: JsHeap.Value) =
        if JsHeap.get element (JsHeap.nameLiteral "__isUpgradeDisabled") <> JsHeap.bool true then
            false
        else
            elementHasAttribute element (JsHeap.stringLiteral "disable-upgrade") = JsHeap.bool true

    let customElementPatchedLifecycleController (element: JsHeap.Value) =
        if truthyValue (JsHeap.get element (JsHeap.nameLiteral "usePatchedLifecycles")) then
            let controller = JsHeap.get element (JsHeap.nameLiteral "polymerController")
            if isObjectLike controller then controller else element
        else
            JsHeap.undefined()

    let customElementInvokePatchedConnected (element: JsHeap.Value) =
        let controller = customElementPatchedLifecycleController element
        if isObjectLike controller then
            let callback = JsHeap.get controller (JsHeap.nameLiteral "connectedCallback")
            if isFunction callback then
                if JsHeap.get element (JsHeap.nameLiteral "lifecycleIsConnected") <> JsHeap.bool true then
                    JsHeap.set element (JsHeap.nameLiteral "lifecycleIsConnected") (JsHeap.bool true) |> ignore
                    JsHeap.call0 callback controller |> ignore
                true
            else
                false
        else
            false

    let customElementInvokePatchedDisconnected (element: JsHeap.Value) =
        let controller = customElementPatchedLifecycleController element
        if isObjectLike controller then
            let callback = JsHeap.get controller (JsHeap.nameLiteral "disconnectedCallback")
            if isFunction callback then
                if JsHeap.get element (JsHeap.nameLiteral "lifecycleIsConnected") = JsHeap.bool true then
                    JsHeap.set element (JsHeap.nameLiteral "lifecycleIsConnected") (JsHeap.bool false) |> ignore
                    JsHeap.call0 callback controller |> ignore
                true
            else
                false
        else
            false

    let customElementConnected (element: JsHeap.Value) =
        if customElementIsUpgraded element && not (customElementDisableUpgradeActive element) then
            let connected = JsHeap.get element (JsHeap.nameLiteral "connectedCallback")
            if isFunction connected then
                JsHeap.call0 connected element |> ignore
            elif customElementInvokePatchedConnected element then
                ()
            else
                let attached = JsHeap.get element (JsHeap.nameLiteral "attached")
                if isFunction attached then
                    JsHeap.call0 attached element |> ignore
        JsHeap.undefined()

    let customElementDisconnected (element: JsHeap.Value) =
        if customElementIsUpgraded element then
            let disconnected = JsHeap.get element (JsHeap.nameLiteral "disconnectedCallback")
            if isFunction disconnected then
                JsHeap.call0 disconnected element |> ignore
            elif customElementInvokePatchedDisconnected element then
                ()
            else
                let detached = JsHeap.get element (JsHeap.nameLiteral "detached")
                if isFunction detached then
                    JsHeap.call0 detached element |> ignore
        JsHeap.undefined()

    let customElementInvokeExistingAttributeCallbacks (element: JsHeap.Value) (ctor: JsHeap.Value) =
        if customElementIsUpgraded element && isFunction ctor then
            let callback = JsHeap.get element (JsHeap.nameLiteral "attributeChangedCallback")
            if isFunction callback then
                let names = attributeNamesArray element
                let mutable i = 0L
                while i < JsHeap.arrayLength names do
                    let name = JsHeap.arrayGetIndex names i
                    if customElementObservedContains ctor name then
                        let value = attributeValueOrNullNode element name
                        JsHeap.call3 callback element name (JsHeap.null_()) value |> ignore
                    i <- i + 1L
        JsHeap.undefined()

    let customElementUpgradeElement (element: JsHeap.Value) (ctor: JsHeap.Value) =
        if isObjectLike element && isFunction ctor && not (customElementIsUpgraded element) then
            JsHeap.setPrototype element (customElementPrototypeForCtor ctor) |> ignore
            customElementMarkUpgraded element
            JsHeap.call0 ((%JsHeap.constructTargetQuotation) ctor) element |> ignore
            customElementInvokeExistingAttributeCallbacks element ctor |> ignore
            if isConnectedGetter element = JsHeap.bool true then
                customElementConnected element |> ignore
        element

    let customElementUpgradeRootByName (root: JsHeap.Value) (name: JsHeap.Value) (ctor: JsHeap.Value) =
        if isFunction ctor && isObjectLike root then
            if elementMatches root name = JsHeap.bool true then
                customElementUpgradeElement root ctor |> ignore
            let queryAll = JsHeap.get root (JsHeap.nameLiteral "querySelectorAll")
            if isFunction queryAll then
                let matches = JsHeap.call1 queryAll root name
                let length =
                    if JsHeap.kind matches = JsHeap.ValueKind.array then
                        JsHeap.arrayLength matches
                    else
                        let raw = JsHeap.get matches (JsHeap.nameLiteral "length")
                        if JsHeap.kind raw = JsHeap.ValueKind.number then JsHeap.intValue raw else 0L
                let mutable i = 0L
                while i < length do
                    let element =
                        if JsHeap.kind matches = JsHeap.ValueKind.array then
                            JsHeap.arrayGetIndex matches i
                        else
                            JsHeap.getByValue matches (JsHeap.int i)
                    customElementUpgradeElement element ctor |> ignore
                    i <- i + 1L
        JsHeap.undefined()

    let customElementUpgradeAll (registry: JsHeap.Value) (root: JsHeap.Value) =
        let names = customElementRegistryNames registry
        let definitions = customElementRegistryDefinitions registry
        let length = JsHeap.arrayLength names
        let mutable i = 0L
        while i < length do
            let name = JsHeap.arrayGetIndex names i
            let ctor = JsHeap.getByValue definitions name
            if isFunction ctor then
                customElementUpgradeRootByName root name ctor |> ignore
            i <- i + 1L
        JsHeap.undefined()

    let customElementUpgradeActiveRoots (registry: JsHeap.Value) =
        customElementUpgradeAll registry documentObj |> ignore
        let documentElement = documentElementGetter documentObj
        if isObjectLike documentElement then customElementUpgradeAll registry documentElement |> ignore
        let body = documentBodyGetter documentObj
        if isObjectLike body then customElementUpgradeAll registry body |> ignore
        JsHeap.undefined()

    let rec customElementWalkSubtree (root: JsHeap.Value) (connected: bool) =
        if isObjectLike root then
            if connected then customElementConnected root |> ignore else customElementDisconnected root |> ignore
            let children = childNodesGetter root
            if JsHeap.kind children = JsHeap.ValueKind.array then
                let len = JsHeap.arrayLength children
                let mutable i = 0L
                while i < len do
                    customElementWalkSubtree (JsHeap.arrayGetIndex children i) connected |> ignore
                    i <- i + 1L
        JsHeap.undefined()

    let customElementRegistryCtor (thisArg: JsHeap.Value) =
        let self = constructorTarget thisArg (JsHeap.nameLiteral "CustomElementRegistry")
        customElementRegistryDefinitions self |> ignore
        customElementRegistryNames self |> ignore
        self

    let customElementRegistryDefine (thisArg: JsHeap.Value) (nameValue: JsHeap.Value) (ctor: JsHeap.Value) (_options: JsHeap.Value) =
        let name = lowerText nameValue
        if JsHeap.stringLength name > 0L && customElementNameHasHyphen name && isFunction ctor then
            let definitions = customElementRegistryDefinitions thisArg
            let existing = JsHeap.getByValue definitions name
            if not (usable existing) then
                JsHeap.arrayPush (customElementRegistryNames thisArg) name |> ignore
            JsHeap.setByValue definitions name ctor |> ignore
            customElementUpgradeActiveRoots thisArg |> ignore
        JsHeap.undefined()

    let customElementRegistryGet (thisArg: JsHeap.Value) (nameValue: JsHeap.Value) =
        customElementCtorForNameInRegistry thisArg nameValue

    let customElementRegistryWhenDefined (thisArg: JsHeap.Value) (nameValue: JsHeap.Value) =
        resolvedPromise (customElementRegistryGet thisArg nameValue)

    let customElementRegistryUpgrade (thisArg: JsHeap.Value) (root: JsHeap.Value) =
        customElementUpgradeAll thisArg root

    let customElementRegistryConnectSubtree (thisArg: JsHeap.Value) (root: JsHeap.Value) =
        customElementUpgradeAll thisArg root |> ignore
        customElementWalkSubtree root true

    let customElementRegistryDisconnectSubtree (_thisArg: JsHeap.Value) (root: JsHeap.Value) =
        customElementWalkSubtree root false

    let customElementRegistryHasDefinitions (thisArg: JsHeap.Value) =
        JsHeap.bool (JsHeap.arrayLength (customElementRegistryNames thisArg) > 0L)

    let customElementRegistryFlush (thisArg: JsHeap.Value) =
        let callback = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.customElementFlushCallback
        if isFunction callback then
            JsHeap.call0 callback thisArg |> ignore
        customElementUpgradeActiveRoots thisArg

    let customElementRegistryPolyfillWrapFlushCallback (thisArg: JsHeap.Value) (callback: JsHeap.Value) =
        JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.customElementFlushCallback (if isFunction callback then callback else JsHeap.null_()) |> ignore
        JsHeap.undefined()

    let customElementRegistryClass =
        JsClass.defineClass<ThinCustomElementRegistryBrand, _>
            (JsHeap.nameLiteral "CustomElementRegistry")
            customElementRegistryCtor
            objectPrototype
    let customElementRegistryPrototypeValue = customElementRegistryClass |> JsClass.classPrototype |> JsClass.prototypeValue
    JsObjectDef.ofValue<ThinCustomElementRegistryBrand> customElementRegistryPrototypeValue
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "define") (JsHeap.nameLiteral "CustomElementRegistry.define") customElementRegistryDefine
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "get") (JsHeap.nameLiteral "CustomElementRegistry.get") customElementRegistryGet
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "whenDefined") (JsHeap.nameLiteral "CustomElementRegistry.whenDefined") customElementRegistryWhenDefined
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "upgrade") (JsHeap.nameLiteral "CustomElementRegistry.upgrade") customElementRegistryUpgrade
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "__connectSubtree") (JsHeap.nameLiteral "CustomElementRegistry.__connectSubtree") customElementRegistryConnectSubtree
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "__disconnectSubtree") (JsHeap.nameLiteral "CustomElementRegistry.__disconnectSubtree") customElementRegistryDisconnectSubtree
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "__hasDefinitions") (JsHeap.nameLiteral "CustomElementRegistry.__hasDefinitions") customElementRegistryHasDefinitions
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "flush") (JsHeap.nameLiteral "CustomElementRegistry.flush") customElementRegistryFlush
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "polyfillWrapFlushCallback") (JsHeap.nameLiteral "CustomElementRegistry.polyfillWrapFlushCallback") customElementRegistryPolyfillWrapFlushCallback
    |> JsObjectDef.value
    |> ignore
    let customElementsObject =
        customElementRegistryCtor (JsHeap.newObjectWithPrototype customElementRegistryPrototypeValue)
    JsHeap.defineOwnData customElementsObject (JsHeap.nameLiteral "ready") (resolvedPromise (JsHeap.undefined())) |> ignore

    let urlHexValue (code: int64) =
        if code >= 48L && code <= 57L then code - 48L
        elif code >= 65L && code <= 70L then code - 55L
        elif code >= 97L && code <= 102L then code - 87L
        else -1L

    let urlHexDigit (value: int64) =
        let digit = value &&& 15L
        if digit < 10L then JsHeap.stringFromCodeUnit (48L + digit)
        else JsHeap.stringFromCodeUnit (55L + digit)

    let urlQueryDecode (value: JsHeap.Value) =
        let text = JsHeap.toString value
        let len = JsHeap.stringLength text
        let mutable out = JsHeap.stringLiteral ""
        let mutable i = 0L
        while i < len do
            let code = JsHeap.stringCharCodeAt text i
            if code = 43L then
                out <- JsHeap.concat out (JsHeap.stringLiteral " ")
            elif code = 37L && i + 2L < len then
                let hi = urlHexValue (JsHeap.stringCharCodeAt text (i + 1L))
                let lo = urlHexValue (JsHeap.stringCharCodeAt text (i + 2L))
                if hi >= 0L && lo >= 0L then
                    out <- JsHeap.concat out (JsHeap.stringFromCodeUnit (hi * 16L + lo))
                    i <- i + 2L
                else
                    out <- JsHeap.concat out (JsHeap.stringFromCodeUnit code)
            else
                out <- JsHeap.concat out (JsHeap.stringFromCodeUnit code)
            i <- i + 1L
        out

    let urlQueryEncode (value: JsHeap.Value) =
        let text = JsHeap.toString value
        let len = JsHeap.stringLength text
        let mutable out = JsHeap.stringLiteral ""
        let mutable i = 0L
        while i < len do
            let code = JsHeap.stringCharCodeAt text i
            let safe =
                (code >= 48L && code <= 57L)
                || (code >= 65L && code <= 90L)
                || (code >= 97L && code <= 122L)
                || code = 45L || code = 46L || code = 95L || code = 42L
            if code = 32L then
                out <- JsHeap.concat out (JsHeap.stringLiteral "+")
            elif safe then
                out <- JsHeap.concat out (JsHeap.stringFromCodeUnit code)
            else
                let byte = code &&& 255L
                out <- JsHeap.concat out (JsHeap.concat (JsHeap.concat (JsHeap.stringLiteral "%") (urlHexDigit (byte / 16L))) (urlHexDigit byte))
            i <- i + 1L
        out

    let urlStringEquals (left: JsHeap.Value) (right: JsHeap.Value) =
        stringValueEquals (JsHeap.toString left) (JsHeap.toString right)

    let urlSearchParamsPair (name: JsHeap.Value) (value: JsHeap.Value) =
        let pair = JsHeap.newArray 0L
        JsHeap.arrayPush pair (JsHeap.toString name) |> ignore
        JsHeap.arrayPush pair (JsHeap.toString value) |> ignore
        pair

    let urlSearchParamsEntries (thisArg: JsHeap.Value) =
        let entries = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.urlSearchParamsEntries
        if JsHeap.kind entries = JsHeap.ValueKind.array then
            entries
        else
            let created = JsHeap.newArray 0L
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.urlSearchParamsEntries created |> ignore
            created

    let urlSearchParamsSetEntries (thisArg: JsHeap.Value) (entries: JsHeap.Value) =
        JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.urlSearchParamsEntries entries |> ignore
        JsHeap.set thisArg (JsHeap.nameLiteral "size") (JsHeap.int (JsHeap.arrayLength entries)) |> ignore
        entries

    let urlSearchParamsAppendText (thisArg: JsHeap.Value) (name: JsHeap.Value) (value: JsHeap.Value) =
        let entries = urlSearchParamsEntries thisArg
        JsHeap.arrayPush entries (urlSearchParamsPair name value) |> ignore
        JsHeap.set thisArg (JsHeap.nameLiteral "size") (JsHeap.int (JsHeap.arrayLength entries)) |> ignore
        JsHeap.undefined()

    let urlSearchParamsParseString (thisArg: JsHeap.Value) (init: JsHeap.Value) =
        let raw = JsHeap.toString init
        let len = JsHeap.stringLength raw
        let mutable pos = if len > 0L && JsHeap.stringCharCodeAt raw 0L = 63L then 1L else 0L
        while pos <= len do
            let amp = stringIndexOfCharFrom raw 38L pos
            let finish = if amp >= 0L then amp else len
            if finish > pos then
                let eq = stringIndexOfCharUntil raw 61L pos finish
                let name =
                    if eq >= 0L then JsHeap.stringSlice raw pos (eq - pos)
                    else JsHeap.stringSlice raw pos (finish - pos)
                let value =
                    if eq >= 0L then JsHeap.stringSlice raw (eq + 1L) (finish - eq - 1L)
                    else JsHeap.stringLiteral ""
                urlSearchParamsAppendText thisArg (urlQueryDecode name) (urlQueryDecode value) |> ignore
            if amp >= 0L then pos <- amp + 1L else pos <- len + 1L
        JsHeap.undefined()

    let urlSearchParamsCtor (thisArg: JsHeap.Value) (init: JsHeap.Value) =
        let self = constructorTarget thisArg (JsHeap.nameLiteral "URLSearchParams")
        JsObjectDef.ofValue<ThinURLSearchParamsBrand> self |> JsObjectDef.value |> ignore
        urlSearchParamsSetEntries self (JsHeap.newArray 0L) |> ignore
        if usable init then urlSearchParamsParseString self init |> ignore
        self

    let urlSearchParamsGet (thisArg: JsHeap.Value) (nameValue: JsHeap.Value) =
        let name = JsHeap.toString nameValue
        let entries = urlSearchParamsEntries thisArg
        let len = JsHeap.arrayLength entries
        let mutable i = 0L
        let mutable found = JsHeap.null_()
        while i < len && found = JsHeap.null_() do
            let pair = JsHeap.arrayGetIndex entries i
            if urlStringEquals (JsHeap.arrayGetIndex pair 0L) name then
                found <- JsHeap.arrayGetIndex pair 1L
            i <- i + 1L
        found

    let urlSearchParamsGetAll (thisArg: JsHeap.Value) (nameValue: JsHeap.Value) =
        let name = JsHeap.toString nameValue
        let entries = urlSearchParamsEntries thisArg
        let result = JsHeap.newArray 0L
        let len = JsHeap.arrayLength entries
        let mutable i = 0L
        while i < len do
            let pair = JsHeap.arrayGetIndex entries i
            if urlStringEquals (JsHeap.arrayGetIndex pair 0L) name then
                JsHeap.arrayPush result (JsHeap.arrayGetIndex pair 1L) |> ignore
            i <- i + 1L
        result

    let urlSearchParamsHas (thisArg: JsHeap.Value) (nameValue: JsHeap.Value) =
        JsHeap.bool (urlSearchParamsGet thisArg nameValue <> JsHeap.null_())

    let urlSearchParamsSet (thisArg: JsHeap.Value) (nameValue: JsHeap.Value) (value: JsHeap.Value) =
        let name = JsHeap.toString nameValue
        let next = JsHeap.newArray 0L
        let entries = urlSearchParamsEntries thisArg
        let len = JsHeap.arrayLength entries
        let mutable i = 0L
        let mutable replaced = false
        while i < len do
            let pair = JsHeap.arrayGetIndex entries i
            if urlStringEquals (JsHeap.arrayGetIndex pair 0L) name then
                if not replaced then
                    JsHeap.arrayPush next (urlSearchParamsPair name value) |> ignore
                    replaced <- true
            else
                JsHeap.arrayPush next pair |> ignore
            i <- i + 1L
        if not replaced then
            JsHeap.arrayPush next (urlSearchParamsPair name value) |> ignore
        urlSearchParamsSetEntries thisArg next |> ignore
        JsHeap.undefined()

    let urlSearchParamsAppend (thisArg: JsHeap.Value) (nameValue: JsHeap.Value) (value: JsHeap.Value) =
        urlSearchParamsAppendText thisArg (JsHeap.toString nameValue) (JsHeap.toString value)

    let urlSearchParamsDelete (thisArg: JsHeap.Value) (nameValue: JsHeap.Value) =
        let name = JsHeap.toString nameValue
        let next = JsHeap.newArray 0L
        let entries = urlSearchParamsEntries thisArg
        let len = JsHeap.arrayLength entries
        let mutable i = 0L
        while i < len do
            let pair = JsHeap.arrayGetIndex entries i
            if not (urlStringEquals (JsHeap.arrayGetIndex pair 0L) name) then
                JsHeap.arrayPush next pair |> ignore
            i <- i + 1L
        urlSearchParamsSetEntries thisArg next |> ignore
        JsHeap.undefined()

    let urlSearchParamsForEach (thisArg: JsHeap.Value) (callback: JsHeap.Value) (thisValue: JsHeap.Value) =
        if isFunction callback then
            let entries = urlSearchParamsEntries thisArg
            let len = JsHeap.arrayLength entries
            let callbackThis = if usable thisValue then thisValue else JsHeap.undefined()
            let mutable i = 0L
            while i < len do
                let pair = JsHeap.arrayGetIndex entries i
                JsHeap.call3 callback callbackThis (JsHeap.arrayGetIndex pair 1L) (JsHeap.arrayGetIndex pair 0L) thisArg |> ignore
                i <- i + 1L
        JsHeap.undefined()

    let urlSearchParamsEntriesMethod (thisArg: JsHeap.Value) =
        let entries = urlSearchParamsEntries thisArg
        let result = JsHeap.newArray 0L
        let len = JsHeap.arrayLength entries
        let mutable i = 0L
        while i < len do
            let pair = JsHeap.arrayGetIndex entries i
            JsHeap.arrayPush result (urlSearchParamsPair (JsHeap.arrayGetIndex pair 0L) (JsHeap.arrayGetIndex pair 1L)) |> ignore
            i <- i + 1L
        result

    // URLSearchParams is iterable: [name, value] pairs through an Array Iterator.
    let urlSearchParamsIterator (thisArg: JsHeap.Value) =
        JsHeap.call0
            (JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.arrayIteratorFunction)
            (urlSearchParamsEntriesMethod thisArg)

    let urlSearchParamsKeys (thisArg: JsHeap.Value) =
        let entries = urlSearchParamsEntries thisArg
        let result = JsHeap.newArray 0L
        let len = JsHeap.arrayLength entries
        let mutable i = 0L
        while i < len do
            JsHeap.arrayPush result (JsHeap.arrayGetIndex (JsHeap.arrayGetIndex entries i) 0L) |> ignore
            i <- i + 1L
        result

    let urlSearchParamsValues (thisArg: JsHeap.Value) =
        let entries = urlSearchParamsEntries thisArg
        let result = JsHeap.newArray 0L
        let len = JsHeap.arrayLength entries
        let mutable i = 0L
        while i < len do
            JsHeap.arrayPush result (JsHeap.arrayGetIndex (JsHeap.arrayGetIndex entries i) 1L) |> ignore
            i <- i + 1L
        result

    let urlSearchParamsToString (thisArg: JsHeap.Value) =
        let entries = urlSearchParamsEntries thisArg
        let len = JsHeap.arrayLength entries
        let mutable out = JsHeap.stringLiteral ""
        let mutable i = 0L
        while i < len do
            let pair = JsHeap.arrayGetIndex entries i
            if i > 0L then out <- JsHeap.concat out (JsHeap.stringLiteral "&")
            out <- JsHeap.concat out (JsHeap.concat (JsHeap.concat (urlQueryEncode (JsHeap.arrayGetIndex pair 0L)) (JsHeap.stringLiteral "=")) (urlQueryEncode (JsHeap.arrayGetIndex pair 1L)))
            i <- i + 1L
        out

    let urlSearchParamsSort (_thisArg: JsHeap.Value) =
        JsHeap.undefined()

    // A special URL (http, https, ws, wss, ftp, file) always has a path: an empty one serializes as
    // "/" (URL Standard, the path start state): `new URL('https://a.example').href` is
    // 'https://a.example/'.
    /// URL constructor over the shared URL Standard parser. The components
    /// are data properties of the object.
    let urlCtor (thisArg: JsHeap.Value) (urlValue: JsHeap.Value) (baseValue: JsHeap.Value) =
        let self = constructorTarget thisArg (JsHeap.nameLiteral "URL")
        let input = domStringValue urlValue
        let parts =
            if JsHeap.kind baseValue = JsHeap.ValueKind.undefined then
                urlParseComponents 0L input (JsHeap.stringLiteral "")
            else
                let baseText =
                    if isObjectLike baseValue then
                        let href = JsHeap.get baseValue (JsHeap.nameLiteral "href")
                        if usable href then JsHeap.toString href else domStringValue baseValue
                    else domStringValue baseValue
                urlParseComponents 1L input baseText
        if JsHeap.arrayLength parts < 11L then
            JsHeap.throwValue (typeErrorValue (JsHeap.concat (JsHeap.stringLiteral "Failed to construct 'URL': Invalid URL ") input))
        else
            let part (i: int64) = JsHeap.arrayGetIndex parts i
            let search = part 8L
            let searchParams = urlSearchParamsCtor (JsHeap.newObjectWithPrototype (prototypeForGlobal (JsHeap.nameLiteral "URLSearchParams"))) search
            JsObjectDef.ofValue<ThinURLBrand> self
            |> JsObjectDef.defineData (JsHeap.nameLiteral "href") (part 0L)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "protocol") (part 1L)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "username") (part 2L)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "password") (part 3L)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "host") (part 4L)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "hostname") (part 5L)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "port") (part 6L)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "pathname") (part 7L)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "search") search
            |> JsObjectDef.defineData (JsHeap.nameLiteral "hash") (part 9L)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "searchParams") searchParams
            |> JsObjectDef.defineData (JsHeap.nameLiteral "origin") (part 10L)
            |> JsObjectDef.value
            |> ignore
            self

    let urlToString (thisArg: JsHeap.Value) =
        JsHeap.get thisArg (JsHeap.nameLiteral "href")

    let urlCreateObjectURL (_thisArg: JsHeap.Value) (objectValue: JsHeap.Value) =
        let current = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.objectUrlNext
        let nextId =
            if JsHeap.kind current = JsHeap.ValueKind.number && JsHeap.intValue current > 0L then JsHeap.intValue current else 1L
        JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.objectUrlNext (JsHeap.int (nextId + 1L)) |> ignore
        let url = JsHeap.concat (JsHeap.stringLiteral "blob:null/") (JsHeap.toString (JsHeap.int nextId))
        JsHeap.setByValue (objectUrlRegistry()) url objectValue |> ignore
        url

    let urlRevokeObjectURL (_thisArg: JsHeap.Value) (urlValue: JsHeap.Value) =
        JsHeap.setByValue (objectUrlRegistry()) (JsHeap.toString urlValue) (JsHeap.undefined()) |> ignore
        JsHeap.undefined()

    let urlSearchParamsClass =
        JsClass.defineClass<ThinURLSearchParamsBrand, _> (JsHeap.nameLiteral "URLSearchParams") urlSearchParamsCtor objectPrototype
    let urlSearchParamsPrototypeValue = urlSearchParamsClass |> JsClass.classPrototype |> JsClass.prototypeValue
    JsObjectDef.ofValue<ThinURLSearchParamsBrand> urlSearchParamsPrototypeValue
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "get") (JsHeap.nameLiteral "URLSearchParams.get") urlSearchParamsGet
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getAll") (JsHeap.nameLiteral "URLSearchParams.getAll") urlSearchParamsGetAll
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "has") (JsHeap.nameLiteral "URLSearchParams.has") urlSearchParamsHas
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "set") (JsHeap.nameLiteral "URLSearchParams.set") urlSearchParamsSet
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "append") (JsHeap.nameLiteral "URLSearchParams.append") urlSearchParamsAppend
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "delete") (JsHeap.nameLiteral "URLSearchParams.delete") urlSearchParamsDelete
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "forEach") (JsHeap.nameLiteral "URLSearchParams.forEach") urlSearchParamsForEach
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "entries") (JsHeap.nameLiteral "URLSearchParams.entries") urlSearchParamsEntriesMethod
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "@@1") (JsHeap.nameLiteral "[Symbol.iterator]") urlSearchParamsIterator
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "keys") (JsHeap.nameLiteral "URLSearchParams.keys") urlSearchParamsKeys
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "values") (JsHeap.nameLiteral "URLSearchParams.values") urlSearchParamsValues
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "toString") (JsHeap.nameLiteral "URLSearchParams.toString") urlSearchParamsToString
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "sort") (JsHeap.nameLiteral "URLSearchParams.sort") urlSearchParamsSort
    |> JsObjectDef.value
    |> ignore

    let urlClass =
        JsClass.defineClass<ThinURLBrand, _> (JsHeap.nameLiteral "URL") urlCtor objectPrototype
        |> JsClass.defineNamedStaticMethod (JsHeap.nameLiteral "createObjectURL") (JsHeap.nameLiteral "URL.createObjectURL") urlCreateObjectURL
        |> JsClass.defineNamedStaticMethod (JsHeap.nameLiteral "revokeObjectURL") (JsHeap.nameLiteral "URL.revokeObjectURL") urlRevokeObjectURL
    let urlPrototypeValue = urlClass |> JsClass.classPrototype |> JsClass.prototypeValue
    JsObjectDef.ofValue<ThinURLBrand> urlPrototypeValue
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "toString") (JsHeap.nameLiteral "URL.toString") urlToString
    |> JsObjectDef.value
    |> ignore

    // Records and registrations are rooted in the JS heap. Mutations only enqueue;
    // the embedder calls the checkpoint hook after promise jobs, never synchronously.
    let mutable mutationObservers = JsHeap.newArray 0L

    let mutationObserverCtor (thisArg: JsHeap.Value) (callback: JsHeap.Value) =
        if not (isFunction callback) then
            JsHeap.throwValue (typeErrorValue (JsHeap.stringLiteral "MutationObserver callback must be callable"))
        else
            let self = constructorTarget thisArg (JsHeap.nameLiteral "MutationObserver")
            JsObjectDef.ofValue<ThinMutationObserverBrand> self |> JsObjectDef.value |> ignore
            JsHeap.hiddenSet self JsHeap.HiddenSlot.mutationObserverCallback callback |> ignore
            JsHeap.hiddenSet self JsHeap.HiddenSlot.mutationObserverTargets (JsHeap.newArray 0L) |> ignore
            JsHeap.hiddenSet self JsHeap.HiddenSlot.mutationObserverRecords (JsHeap.newArray 0L) |> ignore
            self

    let mutationObserverObserve (thisArg: JsHeap.Value) (target: JsHeap.Value) (options: JsHeap.Value) =
        if not (isObjectLike target) || not (isObjectLike options) then
            JsHeap.throwValue (typeErrorValue (JsHeap.stringLiteral "MutationObserver.observe requires a node and options"))
        else
            let attributes = truthyValue (JsHeap.get options (JsHeap.nameLiteral "attributes"))
            let childList = truthyValue (JsHeap.get options (JsHeap.nameLiteral "childList"))
            let characterData = truthyValue (JsHeap.get options (JsHeap.nameLiteral "characterData"))
            let attributeOldValue = truthyValue (JsHeap.get options (JsHeap.nameLiteral "attributeOldValue"))
            let characterDataOldValue = truthyValue (JsHeap.get options (JsHeap.nameLiteral "characterDataOldValue"))
            let filter = JsHeap.get options (JsHeap.nameLiteral "attributeFilter")
            let explicitAttributes = JsHeap.get options (JsHeap.nameLiteral "attributes")
            let explicitCharacterData = JsHeap.get options (JsHeap.nameLiteral "characterData")
            if (usable filter && JsHeap.kind filter <> JsHeap.ValueKind.array)
               || (not childList && not attributes && not characterData && not attributeOldValue
                   && not characterDataOldValue && JsHeap.kind filter <> JsHeap.ValueKind.array)
               || ((attributeOldValue || JsHeap.kind filter = JsHeap.ValueKind.array)
                   && explicitAttributes = JsHeap.bool false)
               || (characterDataOldValue && explicitCharacterData = JsHeap.bool false) then
                JsHeap.throwValue (typeErrorValue (JsHeap.stringLiteral "Invalid MutationObserver options"))
            else
                let stored = JsHeap.newObject()
                JsHeap.set stored (JsHeap.nameLiteral "childList") (JsHeap.bool childList) |> ignore
                JsHeap.set stored (JsHeap.nameLiteral "attributes") (JsHeap.bool (attributes || attributeOldValue || JsHeap.kind filter = JsHeap.ValueKind.array)) |> ignore
                JsHeap.set stored (JsHeap.nameLiteral "characterData") (JsHeap.bool (characterData || characterDataOldValue)) |> ignore
                JsHeap.set stored (JsHeap.nameLiteral "attributeOldValue") (JsHeap.bool attributeOldValue) |> ignore
                JsHeap.set stored (JsHeap.nameLiteral "characterDataOldValue") (JsHeap.bool characterDataOldValue) |> ignore
                JsHeap.set stored (JsHeap.nameLiteral "subtree") (JsHeap.bool (truthyValue (JsHeap.get options (JsHeap.nameLiteral "subtree")))) |> ignore
                JsHeap.set stored (JsHeap.nameLiteral "attributeFilter") filter |> ignore
                let registrations = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.mutationObserverTargets
                let count = JsHeap.arrayLength registrations
                let mutable i = 0L
                let mutable found = false
                while i < count do
                    let entry = JsHeap.arrayGetIndex registrations i
                    if JsHeap.get entry (JsHeap.nameLiteral "target") = target then
                        JsHeap.set entry (JsHeap.nameLiteral "options") stored |> ignore
                        found <- true
                    i <- i + 1L
                if not found then
                    let entry = JsHeap.newObject()
                    JsHeap.set entry (JsHeap.nameLiteral "target") target |> ignore
                    JsHeap.set entry (JsHeap.nameLiteral "options") stored |> ignore
                    JsHeap.arrayPush registrations entry |> ignore
                let mutable registered = false
                let mutable observerIndex = 0L
                while observerIndex < JsHeap.arrayLength mutationObservers do
                    if JsHeap.arrayGetIndex mutationObservers observerIndex = thisArg then registered <- true
                    observerIndex <- observerIndex + 1L
                if not registered then
                    JsHeap.arrayPush mutationObservers thisArg |> ignore
                    if JsHeap.arrayLength mutationObservers = 1L then
                        vmCall1 (JsHeap.nameLiteral "setMutationRecording") (JsHeap.bool true) |> ignore
                JsHeap.undefined()

    let mutationObserverDisconnect (thisArg: JsHeap.Value) =
        JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.mutationObserverTargets (JsHeap.newArray 0L) |> ignore
        JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.mutationObserverRecords (JsHeap.newArray 0L) |> ignore
        let remaining = JsHeap.newArray 0L
        let mutable i = 0L
        while i < JsHeap.arrayLength mutationObservers do
            let observer = JsHeap.arrayGetIndex mutationObservers i
            if observer <> thisArg then JsHeap.arrayPush remaining observer |> ignore
            i <- i + 1L
        mutationObservers <- remaining
        if i > 0L && JsHeap.arrayLength remaining = 0L then
            vmCall1 (JsHeap.nameLiteral "setMutationRecording") (JsHeap.bool false) |> ignore
        JsHeap.undefined()

    let mutationObserverTakeRecords (thisArg: JsHeap.Value) =
        let records = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.mutationObserverRecords
        JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.mutationObserverRecords (JsHeap.newArray 0L) |> ignore
        if JsHeap.kind records = JsHeap.ValueKind.array then records else JsHeap.newArray 0L

    // record: { type, target, addedNodes, removedNodes, previousSibling,
    // nextSibling, attributeName, attributeNamespace, oldValue }.
    let mutationRecord (_thisArg: JsHeap.Value) (record: JsHeap.Value) =
        let target = JsHeap.get record (JsHeap.nameLiteral "target")
        let kind = JsHeap.get record (JsHeap.nameLiteral "type")
        let name = JsHeap.get record (JsHeap.nameLiteral "attributeName")
        let isAttributes = stringValueEquals kind (JsHeap.stringLiteral "attributes")
        let isCharacterData = stringValueEquals kind (JsHeap.stringLiteral "characterData")
        let isChildList = stringValueEquals kind (JsHeap.stringLiteral "childList")
        let mutable observerIndex = 0L
        while observerIndex < JsHeap.arrayLength mutationObservers do
            let observer = JsHeap.arrayGetIndex mutationObservers observerIndex
            let registrations = JsHeap.hiddenGet observer JsHeap.HiddenSlot.mutationObserverTargets
            let mutable registrationIndex = 0L
            let mutable selected = JsHeap.undefined()
            while registrationIndex < JsHeap.arrayLength registrations && not (usable selected) do
                let registration = JsHeap.arrayGetIndex registrations registrationIndex
                let root = JsHeap.get registration (JsHeap.nameLiteral "target")
                let options = JsHeap.get registration (JsHeap.nameLiteral "options")
                let subtree = JsHeap.get options (JsHeap.nameLiteral "subtree") = JsHeap.bool true
                let matchesTarget =
                    if root = target then true
                    elif subtree then
                        let mutable ancestor = parentNodeGetter target
                        let mutable matchFound = false
                        let mutable guard = 0L
                        while isObjectLike ancestor && not matchFound && guard < 1024L do
                            if ancestor = root then matchFound <- true
                            else ancestor <- parentNodeGetter ancestor
                            guard <- guard + 1L
                        matchFound
                    else false
                let matchesKind =
                    if isAttributes then
                        JsHeap.get options (JsHeap.nameLiteral "attributes") = JsHeap.bool true
                    elif isCharacterData then
                        JsHeap.get options (JsHeap.nameLiteral "characterData") = JsHeap.bool true
                    else
                        isChildList
                        && JsHeap.get options (JsHeap.nameLiteral "childList") = JsHeap.bool true
                let filter = JsHeap.get options (JsHeap.nameLiteral "attributeFilter")
                let mutable matchesName =
                    not isAttributes || JsHeap.kind filter <> JsHeap.ValueKind.array
                if not matchesName then
                    let mutable filterIndex = 0L
                    while filterIndex < JsHeap.arrayLength filter && not matchesName do
                        matchesName <- stringValueEquals (JsHeap.arrayGetIndex filter filterIndex) name
                        filterIndex <- filterIndex + 1L
                if matchesTarget && matchesKind && matchesName then selected <- options
                registrationIndex <- registrationIndex + 1L
            if usable selected then
                let copy = JsHeap.newObject()
                JsHeap.set copy (JsHeap.nameLiteral "type") kind |> ignore
                JsHeap.set copy (JsHeap.nameLiteral "target") target |> ignore
                JsHeap.set copy (JsHeap.nameLiteral "attributeName") (if isAttributes then name else JsHeap.null_()) |> ignore
                JsHeap.set copy (JsHeap.nameLiteral "attributeNamespace") (JsHeap.null_()) |> ignore
                let old =
                    if (isAttributes
                        && JsHeap.get selected (JsHeap.nameLiteral "attributeOldValue") = JsHeap.bool true)
                       || (isCharacterData
                           && JsHeap.get selected (JsHeap.nameLiteral "characterDataOldValue") = JsHeap.bool true) then
                        let value = JsHeap.get record (JsHeap.nameLiteral "oldValue")
                        if usable value then value else JsHeap.null_()
                    else JsHeap.null_()
                JsHeap.set copy (JsHeap.nameLiteral "oldValue") old |> ignore
                let added = JsHeap.get record (JsHeap.nameLiteral "addedNodes")
                let removed = JsHeap.get record (JsHeap.nameLiteral "removedNodes")
                JsHeap.set copy (JsHeap.nameLiteral "addedNodes") (if JsHeap.kind added = JsHeap.ValueKind.array then added else JsHeap.newArray 0L) |> ignore
                JsHeap.set copy (JsHeap.nameLiteral "removedNodes") (if JsHeap.kind removed = JsHeap.ValueKind.array then removed else JsHeap.newArray 0L) |> ignore
                let previous = JsHeap.get record (JsHeap.nameLiteral "previousSibling")
                let next = JsHeap.get record (JsHeap.nameLiteral "nextSibling")
                JsHeap.set copy (JsHeap.nameLiteral "previousSibling") (if usable previous then previous else JsHeap.null_()) |> ignore
                JsHeap.set copy (JsHeap.nameLiteral "nextSibling") (if usable next then next else JsHeap.null_()) |> ignore
                JsHeap.arrayPush (JsHeap.hiddenGet observer JsHeap.HiddenSlot.mutationObserverRecords) copy |> ignore
            observerIndex <- observerIndex + 1L
        JsHeap.undefined()

    let mutationCheckpoint (_thisArg: JsHeap.Value) =
        let pendingObservers = mutationObservers
        let count = JsHeap.arrayLength pendingObservers
        let mutable i = 0L
        while i < count do
            let observer = JsHeap.arrayGetIndex pendingObservers i
            let records = mutationObserverTakeRecords observer
            if JsHeap.arrayLength records > 0L then
                let callback = JsHeap.hiddenGet observer JsHeap.HiddenSlot.mutationObserverCallback
                JsHeap.call2Protected callback observer records observer |> ignore
                if JsHeap.hasException() then reportDomError (JsHeap.takeException()) |> ignore
            i <- i + 1L
        JsHeap.undefined()

    let mutationTeardown (_thisArg: JsHeap.Value) =
        if JsHeap.arrayLength mutationObservers > 0L then
            vmCall1 (JsHeap.nameLiteral "setMutationRecording") (JsHeap.bool false) |> ignore
        mutationObservers <- JsHeap.newArray 0L
        JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.domState (JsHeap.undefined()) |> ignore
        JsHeap.undefined()
    let intrinsicObject = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Object")
    let freeze = JsHeap.get intrinsicObject (JsHeap.nameLiteral "freeze")
    let intrinsicArray = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Array")
    let arrayFrom = JsHeap.get intrinsicArray (JsHeap.nameLiteral "from")
    let intersectionObserverCtor (self: JsHeap.Value) (callback: JsHeap.Value) (options: JsHeap.Value) =
        if not (isFunction callback) then
            JsHeap.throwValue (typeErrorValue (JsHeap.stringLiteral "IntersectionObserver callback must be callable"))
        elif usable options && not (isObjectLike options) then
            JsHeap.throwValue (typeErrorValue (JsHeap.stringLiteral "Expected IntersectionObserver options"))
        else
            let threshold = if usable options then JsHeap.get options (JsHeap.nameLiteral "threshold") else JsHeap.undefined()
            let values =
                if JsHeap.kind threshold = JsHeap.ValueKind.array then threshold
                elif isObjectLike threshold && isFunction (JsHeap.getByValue threshold (JsHeap.wellKnownSymbol 1L)) then
                    JsHeap.call1 arrayFrom intrinsicArray threshold
                else
                    let list = JsHeap.newArray 0L
                    if threshold <> JsHeap.undefined() then JsHeap.arrayPush list threshold |> ignore
                    list
            let config = vmCall3 (JsHeap.nameLiteral "newIntersectionObserver") self options values
            if config = JsHeap.null_() then
                JsHeap.throwValue (domExceptionValue (JsHeap.stringLiteral "SyntaxError") 12L (JsHeap.stringLiteral "Invalid IntersectionObserver rootMargin"))
            elif config = JsHeap.undefined() then
                let ctor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "RangeError")
                JsHeap.throwValue (JsHeap.call1 ctor (JsHeap.undefined()) (JsHeap.stringLiteral "IntersectionObserver thresholds must be between 0 and 1"))
            else
                let thresholds = JsHeap.get config (JsHeap.nameLiteral "thresholds")
                JsHeap.call1 freeze intrinsicObject thresholds |> ignore
                JsObjectDef.ofValue<ThinIntersectionObserverBrand> self
                |> JsObjectDef.defineProperty (JsHeap.nameLiteral "root") (JsHeap.get config (JsHeap.nameLiteral "root")) false true true
                |> JsObjectDef.defineProperty (JsHeap.nameLiteral "rootMargin") (JsHeap.get config (JsHeap.nameLiteral "rootMargin")) false true true
                |> JsObjectDef.defineProperty (JsHeap.nameLiteral "thresholds") thresholds false true true
                |> JsObjectDef.value |> ignore
                JsHeap.hiddenSet self JsHeap.HiddenSlot.intersectionObserverCallback callback |> ignore
                JsHeap.hiddenSet self JsHeap.HiddenSlot.intersectionObserverState (JsHeap.get config (JsHeap.nameLiteral "state")) |> ignore
                self

    let intersectionObserverCall (_self: JsHeap.Value) (_callback: JsHeap.Value) =
        JsHeap.throwValue (typeErrorValue (JsHeap.stringLiteral "IntersectionObserver must be constructed with new"))
    let intersectionState (self: JsHeap.Value) = JsHeap.hiddenGet self JsHeap.HiddenSlot.intersectionObserverState
    let intersectionObserverObserve (self: JsHeap.Value) (target: JsHeap.Value) =
        vmCall2 (JsHeap.nameLiteral "observeIntersection") (intersectionState self) target
    let intersectionObserverUnobserve (self: JsHeap.Value) (target: JsHeap.Value) =
        vmCall2 (JsHeap.nameLiteral "unobserveIntersection") (intersectionState self) target
    let intersectionObserverDisconnect (self: JsHeap.Value) =
        vmCall1 (JsHeap.nameLiteral "disconnectIntersection") (intersectionState self)

    let entryField (self: JsHeap.Value) (name: JsHeap.Name) =
        let data = JsHeap.hiddenGet self JsHeap.HiddenSlot.intersectionEntryData
        if isObjectLike data then JsHeap.get data name
        else JsHeap.throwValue (typeErrorValue (JsHeap.stringLiteral "Invalid IntersectionObserverEntry receiver"))
    let entryTime self = entryField self (JsHeap.nameLiteral "time")
    let entryTarget self = entryField self (JsHeap.nameLiteral "target")
    let entryBounds self = entryField self (JsHeap.nameLiteral "boundingClientRect")
    let entryRoot self = entryField self (JsHeap.nameLiteral "rootBounds")
    let entryRect self = entryField self (JsHeap.nameLiteral "intersectionRect")
    let entryRatio self = entryField self (JsHeap.nameLiteral "intersectionRatio")
    let entryIntersecting self = entryField self (JsHeap.nameLiteral "isIntersecting")
    let initIntersectionEntry (self: JsHeap.Value) (data: JsHeap.Value) =
        let freezeRect (name: JsHeap.Name) =
            let rect = JsHeap.get data name
            if usable rect then JsHeap.call1 freeze intrinsicObject rect |> ignore
        freezeRect (JsHeap.nameLiteral "rootBounds")
        freezeRect (JsHeap.nameLiteral "boundingClientRect")
        freezeRect (JsHeap.nameLiteral "intersectionRect")
        JsHeap.hiddenSet self JsHeap.HiddenSlot.intersectionEntryData data |> ignore
        self
    let intersectionObserverEntryCtor (self: JsHeap.Value) (init: JsHeap.Value) =
        if not (isObjectLike init) then JsHeap.throwValue (typeErrorValue (JsHeap.stringLiteral "Expected IntersectionObserverEntryInit"))
        else initIntersectionEntry self (vmCall1 (JsHeap.nameLiteral "newIntersectionEntry") init)
    let intersectionObserverEntryCall (_self: JsHeap.Value) (_init: JsHeap.Value) =
        JsHeap.throwValue (typeErrorValue (JsHeap.stringLiteral "IntersectionObserverEntry must be constructed with new"))
    let intersectionObserverEntryClass =
        JsClass.defineClass<ThinIntersectionObserverEntryBrand, _> (JsHeap.nameLiteral "IntersectionObserverEntry") intersectionObserverEntryCall objectPrototype
    JsHeap.hiddenSet (JsClass.classConstructor intersectionObserverEntryClass) JsHeap.HiddenSlot.constructImplementation
        (JsHeap.functionValue intersectionObserverEntryCtor (JsHeap.nameLiteral "IntersectionObserverEntry.construct")) |> ignore
    let intersectionEntryProto = intersectionObserverEntryClass |> JsClass.classPrototype |> JsClass.prototypeValue
    JsObjectDef.ofValue<ThinIntersectionObserverEntryBrand> intersectionEntryProto
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "time") (JsHeap.functionValue entryTime (JsHeap.nameLiteral "get time")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "target") (JsHeap.functionValue entryTarget (JsHeap.nameLiteral "get target")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "boundingClientRect") (JsHeap.functionValue entryBounds (JsHeap.nameLiteral "get boundingClientRect")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "rootBounds") (JsHeap.functionValue entryRoot (JsHeap.nameLiteral "get rootBounds")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "intersectionRect") (JsHeap.functionValue entryRect (JsHeap.nameLiteral "get intersectionRect")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "intersectionRatio") (JsHeap.functionValue entryRatio (JsHeap.nameLiteral "get intersectionRatio")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "isIntersecting") (JsHeap.functionValue entryIntersecting (JsHeap.nameLiteral "get isIntersecting")) true true
    |> JsObjectDef.value |> ignore

    let intersectionObserverTakeRecords (self: JsHeap.Value) =
        let entries = vmCall1 (JsHeap.nameLiteral "takeIntersectionRecords") (intersectionState self)
        let mutable i = 0L
        while i < JsHeap.arrayLength entries do
            let entry = JsHeap.newObjectWithPrototype intersectionEntryProto
            initIntersectionEntry entry (JsHeap.arrayGetIndex entries i) |> ignore
            JsHeap.arraySet entries i entry |> ignore
            i <- i + 1L
        entries
    let deliverIntersections (_self: JsHeap.Value) =
        let observers = vmCall0 (JsHeap.nameLiteral "takeIntersectionObservers")
        let mutable i = 0L
        while i < JsHeap.arrayLength observers do
            let observer = JsHeap.arrayGetIndex observers i
            let entries = intersectionObserverTakeRecords observer
            if JsHeap.arrayLength entries > 0L then
                let callback = JsHeap.hiddenGet observer JsHeap.HiddenSlot.intersectionObserverCallback
                JsHeap.call2Protected callback observer entries observer |> ignore
                if JsHeap.hasException() then reportDomError (JsHeap.takeException()) |> ignore
            i <- i + 1L
        JsHeap.undefined()
    let deliverIntersectionTask = JsHeap.functionValue deliverIntersections (JsHeap.nameLiteral "BrowserDom.deliverIntersections")
    let scheduleIntersection = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "setTimeout")
    let performanceClock = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "performance")
    let intersectionClock = JsHeap.get performanceClock (JsHeap.nameLiteral "now")
    let sampleIntersections (_self: JsHeap.Value) =
        let time = JsHeap.call0 intersectionClock performanceClock
        if vmCall1 (JsHeap.nameLiteral "sampleIntersectionRecords") time = JsHeap.bool true then
            markBrowserTask (JsHeap.call2 scheduleIntersection (JsHeap.globalThis()) deliverIntersectionTask (JsHeap.int 0L))
        JsHeap.undefined()

    let mutationObserverClass =
        JsClass.defineClass<ThinMutationObserverBrand, _> (JsHeap.nameLiteral "MutationObserver") mutationObserverCtor objectPrototype
    let mutationObserverPrototypeValue = mutationObserverClass |> JsClass.classPrototype |> JsClass.prototypeValue
    JsObjectDef.ofValue<ThinMutationObserverBrand> mutationObserverPrototypeValue
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "observe") (JsHeap.nameLiteral "MutationObserver.observe") mutationObserverObserve
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "disconnect") (JsHeap.nameLiteral "MutationObserver.disconnect") mutationObserverDisconnect
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "takeRecords") (JsHeap.nameLiteral "MutationObserver.takeRecords") mutationObserverTakeRecords
    |> JsObjectDef.value
    |> ignore

    let intersectionObserverClass =
        JsClass.defineClass<ThinIntersectionObserverBrand, _> (JsHeap.nameLiteral "IntersectionObserver") intersectionObserverCall objectPrototype
    JsHeap.hiddenSet (JsClass.classConstructor intersectionObserverClass) JsHeap.HiddenSlot.constructImplementation
        (JsHeap.functionValue intersectionObserverCtor (JsHeap.nameLiteral "IntersectionObserver.construct")) |> ignore
    let intersectionObserverPrototypeValue = intersectionObserverClass |> JsClass.classPrototype |> JsClass.prototypeValue
    JsObjectDef.ofValue<ThinIntersectionObserverBrand> intersectionObserverPrototypeValue
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "observe") (JsHeap.nameLiteral "IntersectionObserver.observe") intersectionObserverObserve
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "unobserve") (JsHeap.nameLiteral "IntersectionObserver.unobserve") intersectionObserverUnobserve
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "disconnect") (JsHeap.nameLiteral "IntersectionObserver.disconnect") intersectionObserverDisconnect
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "takeRecords") (JsHeap.nameLiteral "IntersectionObserver.takeRecords") intersectionObserverTakeRecords
    |> JsObjectDef.value
    |> ignore

    let computedStyleGetPropertyValue (thisArg: JsHeap.Value) (name: JsHeap.Value) =
        vmCall2 (JsHeap.nameLiteral "getComputedStyle") (styleNode thisArg) (JsHeap.toString name)

    let windowGetComputedStyle (_thisArg: JsHeap.Value) (element: JsHeap.Value) (_pseudo: JsHeap.Value) =
        let style =
            JsObjectDef.ofValue<ThinCSSStyleDeclarationBrand> (JsHeap.newObjectWithPrototype cssStyleDeclarationProtoValue)
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getPropertyValue") (JsHeap.nameLiteral "CSSStyleDeclaration.getPropertyValue") computedStyleGetPropertyValue
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "setProperty") (JsHeap.nameLiteral "CSSStyleDeclaration.setProperty") thinStyleSetProperty
            |> JsObjectDef.value
        JsHeap.hiddenSet style JsHeap.HiddenSlot.styleComputed (JsHeap.bool true) |> ignore
        JsHeap.hiddenSet style JsHeap.HiddenSlot.domOwnerNode element |> ignore
        let handler = JsHeap.newObjectWithPrototype (JsHeap.null_ ())
        JsHeap.set handler (JsHeap.nameLiteral "get") (JsHeap.functionValue thinStyleGet (JsHeap.nameLiteral "ComputedStyle.[[Get]]")) |> ignore
        JsHeap.set handler (JsHeap.nameLiteral "set") (JsHeap.functionValue thinStyleSet (JsHeap.nameLiteral "ComputedStyle.[[Set]]")) |> ignore
        JsHeap.set handler (JsHeap.nameLiteral "has") (JsHeap.functionValue thinStyleHas (JsHeap.nameLiteral "ComputedStyle.[[Has]]")) |> ignore
        JsHeap.proxyCreate style handler

    let noop0 (_thisArg: JsHeap.Value) =
        JsHeap.undefined()

    let noop1 (_thisArg: JsHeap.Value) (_arg0: JsHeap.Value) =
        JsHeap.undefined()

    let noop2 (_thisArg: JsHeap.Value) (_arg0: JsHeap.Value) (_arg1: JsHeap.Value) =
        JsHeap.undefined()

    let returnNull0 (_thisArg: JsHeap.Value) =
        JsHeap.null_()

    let returnTrue0 (_thisArg: JsHeap.Value) =
        JsHeap.bool true

    let returnFalse0 (_thisArg: JsHeap.Value) =
        JsHeap.bool false

    let quoteLangInstanceOf (_thisArg: JsHeap.Value) (obj: JsHeap.Value) (ctor: JsHeap.Value) =
        if not (isObjectLike obj) || not (isObjectLike ctor) then
            JsHeap.bool false
        else
            let ctorPrototype = JsHeap.get ctor (JsHeap.nameLiteral "prototype")
            if not (isObjectLike ctorPrototype) then
                JsHeap.bool false
            else
                let mutable cur = JsHeap.prototypeOf obj
                let mutable guard = 0L
                let mutable found = false
                while not found && isObjectLike cur && guard < 1024L do
                    if cur = ctorPrototype then
                        found <- true
                    else
                        cur <- JsHeap.prototypeOf cur
                        guard <- guard + 1L
                JsHeap.bool found

    let createUserActivation () =
        JsObjectDef.defineDefault<ThinUserActivationBrand> [
            JsObjectDef.data (JsHeap.nameLiteral "isActive") (JsHeap.bool true)
            JsObjectDef.data (JsHeap.nameLiteral "hasBeenActive") (JsHeap.bool true)
        ]
        |> JsObjectDef.value

    let navigatorGetBattery (_thisArg: JsHeap.Value) =
        let battery =
            JsObjectDef.defineDefault<ThinBatteryManagerBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "charging") (JsHeap.bool true)
                JsObjectDef.data (JsHeap.nameLiteral "chargingTime") (JsHeap.int 0L)
                JsObjectDef.data (JsHeap.nameLiteral "dischargingTime") (JsHeap.int 0L)
                JsObjectDef.data (JsHeap.nameLiteral "level") (JsHeap.int 1L)
                JsObjectDef.data (JsHeap.nameLiteral "onchargingchange") (JsHeap.null_())
                JsObjectDef.data (JsHeap.nameLiteral "onchargingtimechange") (JsHeap.null_())
                JsObjectDef.data (JsHeap.nameLiteral "ondischargingtimechange") (JsHeap.null_())
                JsObjectDef.data (JsHeap.nameLiteral "onlevelchange") (JsHeap.null_())
                JsObjectDef.namedMethod (JsHeap.nameLiteral "addEventListener") (JsHeap.nameLiteral "BatteryManager.addEventListener") noop2
                JsObjectDef.namedMethod (JsHeap.nameLiteral "removeEventListener") (JsHeap.nameLiteral "BatteryManager.removeEventListener") noop2
                JsObjectDef.namedMethod (JsHeap.nameLiteral "dispatchEvent") (JsHeap.nameLiteral "BatteryManager.dispatchEvent") returnFalse0
            ]
            |> JsObjectDef.value
        resolvedPromise battery

    let navigatorGetAutoplayPolicy (_thisArg: JsHeap.Value) (target: JsHeap.Value) =
        if isObjectLike target then
            if JsHeap.get target (JsHeap.nameLiteral "muted") = JsHeap.bool true then
                JsHeap.stringLiteral "allowed"
            else
                JsHeap.stringLiteral "allowed-muted"
        else
            let targetText = lowerText target
            if stringValueContains targetText (JsHeap.stringLiteral "audio") then
                JsHeap.stringLiteral "allowed"
            else
                JsHeap.stringLiteral "allowed-muted"

    /// navigator.sendBeacon: a keepalive POST through fetch whose outcome nobody sees; true
    /// means "queued" (analytics scripts call it on unload and on every event batch).
    let navigatorSendBeacon (_thisArg: JsHeap.Value) (url: JsHeap.Value) (data: JsHeap.Value) =
        let fetchFn = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "fetch")
        if isFunction fetchFn then
            let init = JsHeap.newObject()
            JsHeap.set init (JsHeap.nameLiteral "method") (JsHeap.stringLiteral "POST") |> ignore
            JsHeap.set init (JsHeap.nameLiteral "keepalive") (JsHeap.bool true) |> ignore
            if usable data then JsHeap.set init (JsHeap.nameLiteral "body") data |> ignore
            let pending = JsHeap.call2 fetchFn (JsHeap.globalThis()) (JsHeap.toString url) init
            if isObjectLike pending then
                let catchFn = JsHeap.get pending (JsHeap.nameLiteral "catch")
                if isFunction catchFn then
                    JsHeap.call1 catchFn pending (JsHeap.functionValue noop1 (JsHeap.nameLiteral "sendBeacon.ignore")) |> ignore
        JsHeap.bool true

    let mediaCapabilitiesDecodingInfo (_thisArg: JsHeap.Value) (config: JsHeap.Value) =
        let supportedTrack (track: JsHeap.Value) (allowDirect: bool) =
            if isObjectLike track then
                let contentType = JsHeap.get track (JsHeap.nameLiteral "contentType")
                let w = JsHeap.get track (JsHeap.nameLiteral "width")
                let h = JsHeap.get track (JsHeap.nameLiteral "height")
                let br = JsHeap.get track (JsHeap.nameLiteral "bitrate")
                let wOk = not (usable w) || (JsHeap.intValue w > 0L && JsHeap.intValue w <= 4096L)
                let hOk = not (usable h) || (JsHeap.intValue h > 0L && JsHeap.intValue h <= 4096L)
                let brOk = not (usable br) || (JsHeap.intValue br > 0L && JsHeap.intValue br <= 16000000L)
                let typeOk =
                    usable contentType &&
                    (mediaTypeSupported contentType
                     || (allowDirect && JsHeap.stringLength (vmCall1 (JsHeap.nameLiteral "mediaCanPlayType") (domStringValue contentType)) > 0L))
                wOk && hOk && brOk && typeOk
            else
                false
        let supported =
            if isObjectLike config then
                let configType = lowerText (JsHeap.get config (JsHeap.nameLiteral "type"))
                let isMseCfg = stringValueStartsWith configType (JsHeap.stringLiteral "media-source")
                let isFileCfg = stringValueStartsWith configType (JsHeap.stringLiteral "file")
                let video = JsHeap.get config (JsHeap.nameLiteral "video")
                let audio = JsHeap.get config (JsHeap.nameLiteral "audio")
                let hasVideo = isObjectLike video
                let hasAudio = isObjectLike audio
                (isMseCfg || isFileCfg)
                && (hasVideo || hasAudio)
                && (not hasVideo || supportedTrack video isFileCfg)
                && (not hasAudio || supportedTrack audio false)
            else
                false
        let result =
            JsObjectDef.defineDefault<ThinMediaCapabilitiesBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "supported") (JsHeap.bool supported)
                JsObjectDef.data (JsHeap.nameLiteral "smooth") (JsHeap.bool supported)
                JsObjectDef.data (JsHeap.nameLiteral "powerEfficient") (JsHeap.bool supported)
                JsObjectDef.data (JsHeap.nameLiteral "keySystemAccess") (JsHeap.null_())
            ]
            |> JsObjectDef.value
        resolvedPromise result

    let windowAtob (_thisArg: JsHeap.Value) (inputValue: JsHeap.Value) =
        JsHeap.base64DecodeLatin1 (JsHeap.toString inputValue)

    let windowBtoa (_thisArg: JsHeap.Value) (inputValue: JsHeap.Value) =
        JsHeap.base64EncodeLatin1 (JsHeap.toString inputValue)

    let cacheEntries (thisArg: JsHeap.Value) =
        let existing = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.cacheEntries
        if isObjectLike existing then
            existing
        else
            let entries = JsHeap.newObject()
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.cacheEntries entries |> ignore
            entries

    let cacheStorageEntries (thisArg: JsHeap.Value) =
        let existing = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.cacheStorageEntries
        if isObjectLike existing then
            existing
        else
            let entries = JsHeap.newObject()
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.cacheStorageEntries entries |> ignore
            entries

    let cacheRequestKey (request: JsHeap.Value) =
        if isObjectLike request then
            let url = JsHeap.get request (JsHeap.nameLiteral "url")
            if usable url then JsHeap.toString url else JsHeap.toString request
        else
            JsHeap.toString request

    let cacheMatchValue (thisArg: JsHeap.Value) (request: JsHeap.Value) =
        let value = JsHeap.getOwnValueByKey (cacheEntries thisArg) (cacheRequestKey request)
        if usable value then value else JsHeap.undefined()

    let cacheMatch (thisArg: JsHeap.Value) (request: JsHeap.Value) (_options: JsHeap.Value) =
        resolvedPromise (cacheMatchValue thisArg request)

    let cacheMatchAll (thisArg: JsHeap.Value) (request: JsHeap.Value) (_options: JsHeap.Value) =
        let result = JsHeap.newArray 0L
        let value = cacheMatchValue thisArg request
        if usable value then JsHeap.arrayPush result value |> ignore
        resolvedPromise result

    let cachePut (thisArg: JsHeap.Value) (request: JsHeap.Value) (response: JsHeap.Value) =
        JsHeap.setByValue (cacheEntries thisArg) (cacheRequestKey request) response |> ignore
        resolvedPromise (JsHeap.undefined())

    let cacheDelete (thisArg: JsHeap.Value) (request: JsHeap.Value) (_options: JsHeap.Value) =
        let entries = cacheEntries thisArg
        let key = cacheRequestKey request
        let had = usable (JsHeap.getOwnValueByKey entries key)
        if had then JsHeap.setByValue entries key (JsHeap.undefined()) |> ignore
        resolvedPromise (JsHeap.bool had)

    let cacheKeys (thisArg: JsHeap.Value) (_request: JsHeap.Value) (_options: JsHeap.Value) =
        let entries = cacheEntries thisArg
        let keys = JsHeap.ownEnumerableStringKeys entries
        let result = JsHeap.newArray 0L
        let len = JsHeap.arrayLength keys
        let mutable i = 0L
        while i < len do
            let key = JsHeap.arrayGetIndex keys i
            if usable (JsHeap.getOwnValueByKey entries key) then
                JsHeap.arrayPush result key |> ignore
            i <- i + 1L
        resolvedPromise result

    let cacheAdd (_thisArg: JsHeap.Value) (_request: JsHeap.Value) =
        resolvedPromise (JsHeap.undefined())

    let cacheAddAll (_thisArg: JsHeap.Value) (_requests: JsHeap.Value) =
        resolvedPromise (JsHeap.undefined())

    let createCacheObject (nameValue: JsHeap.Value) =
        let cache =
            JsObjectDef.defineDefault<ThinCacheBrand> [
                JsObjectDef.namedMethod (JsHeap.nameLiteral "match") (JsHeap.nameLiteral "Cache.match") cacheMatch
                JsObjectDef.namedMethod (JsHeap.nameLiteral "matchAll") (JsHeap.nameLiteral "Cache.matchAll") cacheMatchAll
                JsObjectDef.namedMethod (JsHeap.nameLiteral "put") (JsHeap.nameLiteral "Cache.put") cachePut
                JsObjectDef.namedMethod (JsHeap.nameLiteral "delete") (JsHeap.nameLiteral "Cache.delete") cacheDelete
                JsObjectDef.namedMethod (JsHeap.nameLiteral "keys") (JsHeap.nameLiteral "Cache.keys") cacheKeys
                JsObjectDef.namedMethod (JsHeap.nameLiteral "add") (JsHeap.nameLiteral "Cache.add") cacheAdd
                JsObjectDef.namedMethod (JsHeap.nameLiteral "addAll") (JsHeap.nameLiteral "Cache.addAll") cacheAddAll
            ]
            |> JsObjectDef.value
        JsHeap.hiddenSet cache JsHeap.HiddenSlot.cacheName (JsHeap.toString nameValue) |> ignore
        JsHeap.hiddenSet cache JsHeap.HiddenSlot.cacheEntries (JsHeap.newObject()) |> ignore
        cache

    let cacheStorageOpen (thisArg: JsHeap.Value) (nameValue: JsHeap.Value) =
        let entries = cacheStorageEntries thisArg
        let name = JsHeap.toString nameValue
        let existing = JsHeap.getOwnValueByKey entries name
        let cache =
            if usable existing then
                existing
            else
                let created = createCacheObject name
                JsHeap.setByValue entries name created |> ignore
                created
        resolvedPromise cache

    let cacheStorageMatch (thisArg: JsHeap.Value) (request: JsHeap.Value) (_options: JsHeap.Value) =
        let entries = cacheStorageEntries thisArg
        let names = JsHeap.ownEnumerableStringKeys entries
        let len = JsHeap.arrayLength names
        let mutable i = 0L
        let mutable found = JsHeap.undefined()
        while i < len && not (usable found) do
            let cache = JsHeap.getOwnValueByKey entries (JsHeap.arrayGetIndex names i)
            if usable cache then found <- cacheMatchValue cache request
            i <- i + 1L
        resolvedPromise found

    let cacheStorageDelete (thisArg: JsHeap.Value) (nameValue: JsHeap.Value) =
        let entries = cacheStorageEntries thisArg
        let name = JsHeap.toString nameValue
        let had = usable (JsHeap.getOwnValueByKey entries name)
        if had then JsHeap.setByValue entries name (JsHeap.undefined()) |> ignore
        resolvedPromise (JsHeap.bool had)

    let cacheStorageHas (thisArg: JsHeap.Value) (nameValue: JsHeap.Value) =
        resolvedPromise (JsHeap.bool (usable (JsHeap.getOwnValueByKey (cacheStorageEntries thisArg) (JsHeap.toString nameValue))))

    let cacheStorageKeys (thisArg: JsHeap.Value) =
        let entries = cacheStorageEntries thisArg
        let keys = JsHeap.ownEnumerableStringKeys entries
        let result = JsHeap.newArray 0L
        let len = JsHeap.arrayLength keys
        let mutable i = 0L
        while i < len do
            let key = JsHeap.arrayGetIndex keys i
            if usable (JsHeap.getOwnValueByKey entries key) then
                JsHeap.arrayPush result key |> ignore
            i <- i + 1L
        resolvedPromise result

    let createCacheStorageObject () =
        let cacheStorage =
            JsObjectDef.defineDefault<ThinCacheStorageBrand> [
                JsObjectDef.namedMethod (JsHeap.nameLiteral "match") (JsHeap.nameLiteral "CacheStorage.match") cacheStorageMatch
                JsObjectDef.namedMethod (JsHeap.nameLiteral "open") (JsHeap.nameLiteral "CacheStorage.open") cacheStorageOpen
                JsObjectDef.namedMethod (JsHeap.nameLiteral "delete") (JsHeap.nameLiteral "CacheStorage.delete") cacheStorageDelete
                JsObjectDef.namedMethod (JsHeap.nameLiteral "has") (JsHeap.nameLiteral "CacheStorage.has") cacheStorageHas
                JsObjectDef.namedMethod (JsHeap.nameLiteral "keys") (JsHeap.nameLiteral "CacheStorage.keys") cacheStorageKeys
            ]
            |> JsObjectDef.value
        JsHeap.hiddenSet cacheStorage JsHeap.HiddenSlot.cacheStorageEntries (JsHeap.newObject()) |> ignore
        cacheStorage


    let trustedResourceWrappedValue (value: JsHeap.Value) =
        if isObjectLike value then
            let trustedResource = JsHeap.get value (JsHeap.nameLiteral "privateDoNotAccessOrElseTrustedResourceUrlWrappedValue")
            if usable trustedResource then
                trustedResource
            else
                let safeScript = JsHeap.get value (JsHeap.nameLiteral "privateDoNotAccessOrElseSafeScriptWrappedValue")
                if usable safeScript then
                    safeScript
                else
                    let safeHtml = JsHeap.get value (JsHeap.nameLiteral "privateDoNotAccessOrElseSafeHtmlWrappedValue")
                    if usable safeHtml then safeHtml else value
        else
            value

    let trustedTypePolicyApply (thisArg: JsHeap.Value) (methodName: JsHeap.Value) (value: JsHeap.Value) =
        let rules = JsHeap.get thisArg (JsHeap.nameLiteral "__trustedTypesRules")
        let callback = if isObjectLike rules then JsHeap.getByValue rules methodName else JsHeap.undefined()
        let input = domStringValue (trustedResourceWrappedValue value)
        let result =
            if isFunction callback then JsHeap.call1 callback rules input else input
        domStringValue (trustedResourceWrappedValue result)

    let trustedTypePolicyCreateHtml (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        trustedTypePolicyApply thisArg (JsHeap.stringLiteral "createHTML") value

    let trustedTypePolicyCreateScript (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        trustedTypePolicyApply thisArg (JsHeap.stringLiteral "createScript") value

    let trustedTypePolicyCreateScriptUrl (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        trustedTypePolicyApply thisArg (JsHeap.stringLiteral "createScriptURL") value

    let createTrustedTypePolicyObject () =
        JsObjectDef.defineDefault<ThinTrustedTypePolicyBrand> [
            JsObjectDef.namedMethod (JsHeap.nameLiteral "createHTML") (JsHeap.nameLiteral "TrustedTypePolicy.createHTML") trustedTypePolicyCreateHtml
            JsObjectDef.namedMethod (JsHeap.nameLiteral "createScript") (JsHeap.nameLiteral "TrustedTypePolicy.createScript") trustedTypePolicyCreateScript
            JsObjectDef.namedMethod (JsHeap.nameLiteral "createScriptURL") (JsHeap.nameLiteral "TrustedTypePolicy.createScriptURL") trustedTypePolicyCreateScriptUrl
        ]
        |> JsObjectDef.value

    let trustedTypesCreatePolicy (_thisArg: JsHeap.Value) (name: JsHeap.Value) (rules: JsHeap.Value) =
        let policy = createTrustedTypePolicyObject()
        JsHeap.defineOwnData policy (JsHeap.nameLiteral "__trustedTypesRules") rules |> ignore
        JsHeap.defineOwnData policy (JsHeap.nameLiteral "name") (domStringValue name) |> ignore
        policy

    let trustedTypesIsTypedValue (_thisArg: JsHeap.Value) (_value: JsHeap.Value) =
        JsHeap.bool false

    let createTrustedTypesObject () =
        JsObjectDef.defineDefault<ThinTrustedTypesBrand> [
            JsObjectDef.namedMethod (JsHeap.nameLiteral "createPolicy") (JsHeap.nameLiteral "trustedTypes.createPolicy") trustedTypesCreatePolicy
            JsObjectDef.namedMethod (JsHeap.nameLiteral "isHTML") (JsHeap.nameLiteral "trustedTypes.isHTML") trustedTypesIsTypedValue
            JsObjectDef.namedMethod (JsHeap.nameLiteral "isScript") (JsHeap.nameLiteral "trustedTypes.isScript") trustedTypesIsTypedValue
            JsObjectDef.namedMethod (JsHeap.nameLiteral "isScriptURL") (JsHeap.nameLiteral "trustedTypes.isScriptURL") trustedTypesIsTypedValue
        ]
        |> JsObjectDef.value
        |> fun factory ->
            // The policies here give plain strings, so the empty TrustedHTML / TrustedScript are "".
            // Lit sets boolean attributes to trustedTypes.emptyScript when trustedTypes exists:
            // without it they read "undefined" (reddit's search box).
            JsHeap.defineOwnData factory (JsHeap.nameLiteral "emptyHTML") (JsHeap.stringLiteral "") |> ignore
            JsHeap.defineOwnData factory (JsHeap.nameLiteral "emptyScript") (JsHeap.stringLiteral "") |> ignore
            JsHeap.defineOwnData factory (JsHeap.nameLiteral "defaultPolicy") (JsHeap.null_()) |> ignore
            factory

    let mediaQueryAddListener (thisArg: JsHeap.Value) (listener: JsHeap.Value) =
        let listeners = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.mediaQueryListeners
        if JsHeap.kind listeners = JsHeap.ValueKind.array then
            JsHeap.arrayPush listeners listener |> ignore
        JsHeap.undefined()

    let mediaQueryRemoveListener (_thisArg: JsHeap.Value) (_listener: JsHeap.Value) =
        JsHeap.undefined()

    let mediaQueryAddEventListener (thisArg: JsHeap.Value) (_typeName: JsHeap.Value) (listener: JsHeap.Value) =
        mediaQueryAddListener thisArg listener

    let mediaQueryRemoveEventListener (_thisArg: JsHeap.Value) (_typeName: JsHeap.Value) (_listener: JsHeap.Value) =
        JsHeap.undefined()

    let sameString (a: JsHeap.Value) (b: JsHeap.Value) =
        JsHeap.kind (JsHeap.strictEquals a b) = JsHeap.ValueKind.true_

    let isMediaBranchValid (branch: JsHeap.Value) =
        let lower = JsHeap.call0 (JsHeap.get branch (JsHeap.nameLiteral "toLowerCase")) branch
        let trimmed = JsHeap.call0 (JsHeap.get lower (JsHeap.nameLiteral "trim")) lower
        let len = JsHeap.stringLength trimmed
        if len = 0L then false
        else
            let mutable i = 0L
            let mutable hasParen = false
            let mutable ok = true
            let mutable parenDepth = 0L
            let mutable openPos = -1L
            let mutable firstParenPos = -1L
            while i < len && ok do
                let c = JsHeap.stringCharCodeAt trimmed i
                if c = 40L then
                    hasParen <- true
                    if firstParenPos < 0L then firstParenPos <- i
                    parenDepth <- parenDepth + 1L
                    openPos <- i
                elif c = 41L then
                    if parenDepth <= 0L || openPos + 1L = i then ok <- false
                    parenDepth <- parenDepth - 1L
                elif parenDepth = 0L && (c = 91L || c = 93L || c = 123L || c = 125L || c = 59L || c = 34L || c = 39L) then
                    ok <- false
                i <- i + 1L
            if not ok || parenDepth <> 0L then false
            elif hasParen then
                // Prefix before first '(' must only contain optional not/only/media-type/and.
                let prefixRaw = JsHeap.stringSlice trimmed 0L firstParenPos
                let prefix0 = JsHeap.call0 (JsHeap.get prefixRaw (JsHeap.nameLiteral "trim")) prefixRaw
                if JsHeap.stringLength prefix0 = 0L then true
                else
                    let prefix1 =
                        if JsHeap.stringLength prefix0 >= 4L && sameString (JsHeap.stringSlice prefix0 0L 4L) (JsHeap.stringLiteral "not ") then
                            let rest = JsHeap.stringSlice prefix0 4L (JsHeap.stringLength prefix0 - 4L)
                            JsHeap.call0 (JsHeap.get rest (JsHeap.nameLiteral "trim")) rest
                        elif JsHeap.stringLength prefix0 >= 5L && sameString (JsHeap.stringSlice prefix0 0L 5L) (JsHeap.stringLiteral "only ") then
                            let rest = JsHeap.stringSlice prefix0 5L (JsHeap.stringLength prefix0 - 5L)
                            JsHeap.call0 (JsHeap.get rest (JsHeap.nameLiteral "trim")) rest
                        else prefix0
                    let plen = JsHeap.stringLength prefix1
                    if plen = 0L then true
                    elif sameString prefix1 (JsHeap.stringLiteral "not") then true
                    elif plen >= 4L && sameString (JsHeap.stringSlice prefix1 (plen - 4L) 4L) (JsHeap.stringLiteral " and") then
                        let mtype = JsHeap.call0 (JsHeap.get (JsHeap.stringSlice prefix1 0L (plen - 4L)) (JsHeap.nameLiteral "trim")) (JsHeap.stringSlice prefix1 0L (plen - 4L))
                        sameString mtype (JsHeap.stringLiteral "all")
                        || sameString mtype (JsHeap.stringLiteral "screen")
                        || sameString mtype (JsHeap.stringLiteral "print")
                        || sameString mtype (JsHeap.stringLiteral "speech")
                    else false
            else
                let core =
                    if len >= 4L && sameString (JsHeap.stringSlice trimmed 0L 4L) (JsHeap.stringLiteral "not ") then
                        let rest = JsHeap.stringSlice trimmed 4L (len - 4L)
                        JsHeap.call0 (JsHeap.get rest (JsHeap.nameLiteral "trim")) rest
                    elif len >= 5L && sameString (JsHeap.stringSlice trimmed 0L 5L) (JsHeap.stringLiteral "only ") then
                        let rest = JsHeap.stringSlice trimmed 5L (len - 5L)
                        JsHeap.call0 (JsHeap.get rest (JsHeap.nameLiteral "trim")) rest
                    else trimmed
                sameString core (JsHeap.stringLiteral "all")
                || sameString core (JsHeap.stringLiteral "screen")
                || sameString core (JsHeap.stringLiteral "print")
                || sameString core (JsHeap.stringLiteral "speech")

    let isValidMediaQueryText (text: JsHeap.Value) =
        let trimmed = JsHeap.call0 (JsHeap.get text (JsHeap.nameLiteral "trim")) text
        let len = JsHeap.stringLength trimmed
        if len = 0L then true
        else
            let mutable i = 0L
            let mutable start = 0L
            let mutable depth = 0L
            let mutable allValid = true
            while i < len && allValid do
                let c = JsHeap.stringCharCodeAt trimmed i
                if c = 40L then depth <- depth + 1L
                elif c = 41L then
                    if depth <= 0L then allValid <- false
                    depth <- depth - 1L
                elif c = 44L && depth = 0L then
                    if not (isMediaBranchValid (JsHeap.stringSlice trimmed start (i - start))) then
                        allValid <- false
                    start <- i + 1L
                i <- i + 1L
            if allValid && depth = 0L then
                isMediaBranchValid (JsHeap.stringSlice trimmed start (len - start))
            else false

    let windowMatchMedia (_thisArg: JsHeap.Value) (query: JsHeap.Value) =
        let queryText = JsHeap.toString query
        let trimmed = JsHeap.call0 (JsHeap.get queryText (JsHeap.nameLiteral "trim")) queryText
        let matches, media =
            if JsHeap.stringLength trimmed = 0L then
                true, JsHeap.stringLiteral ""
            elif not (isValidMediaQueryText trimmed) then
                false, JsHeap.stringLiteral "not all"
            else
                (vmCall1 (JsHeap.nameLiteral "matchMedia") queryText = JsHeap.bool true), queryText
        let list =
            JsObjectDef.defineDefault<ThinMediaQueryListBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "matches") (JsHeap.bool matches)
                JsObjectDef.data (JsHeap.nameLiteral "media") media
                JsObjectDef.data (JsHeap.nameLiteral "onchange") (JsHeap.null_())
                JsObjectDef.namedMethod (JsHeap.nameLiteral "addListener") (JsHeap.nameLiteral "MediaQueryList.addListener") mediaQueryAddListener
                JsObjectDef.namedMethod (JsHeap.nameLiteral "removeListener") (JsHeap.nameLiteral "MediaQueryList.removeListener") mediaQueryRemoveListener
                JsObjectDef.namedMethod (JsHeap.nameLiteral "addEventListener") (JsHeap.nameLiteral "MediaQueryList.addEventListener") mediaQueryAddEventListener
                JsObjectDef.namedMethod (JsHeap.nameLiteral "removeEventListener") (JsHeap.nameLiteral "MediaQueryList.removeEventListener") mediaQueryRemoveEventListener
                JsObjectDef.namedMethod (JsHeap.nameLiteral "dispatchEvent") (JsHeap.nameLiteral "MediaQueryList.dispatchEvent") returnFalse0
            ]
            |> JsObjectDef.value
        JsHeap.hiddenSet list JsHeap.HiddenSlot.mediaQueryListeners (JsHeap.newArray 0L) |> ignore
        list


    let ytcsiNamespace () =
        JsObjectDef.defineDefault<ThinYtcsiBrand> [
            JsObjectDef.data (JsHeap.nameLiteral "tick") (JsHeap.newObject())
            JsObjectDef.data (JsHeap.nameLiteral "info") (JsHeap.newObject())
            JsObjectDef.data (JsHeap.nameLiteral "gel") (JsHeap.newObject())
        ]
        |> JsObjectDef.value

    let ytcsiGt (thisArg: JsHeap.Value) (name: JsHeap.Value) =
        let key = JsHeap.concat (JsHeap.toString name) (JsHeap.stringLiteral "data_")
        let existing = JsHeap.getByValue thisArg key
        if usable existing then
            existing
        else
            let ns = ytcsiNamespace()
            JsHeap.setByValue thisArg key ns |> ignore
            ns

    let ytcsiNow (_thisArg: JsHeap.Value) =
        JsHeap.int 0L

    let ytcsiTick (thisArg: JsHeap.Value) (label: JsHeap.Value) (timeValue: JsHeap.Value) (nsName: JsHeap.Value) =
        let ns = ytcsiGt thisArg nsName
        JsHeap.set (JsHeap.get ns (JsHeap.nameLiteral "tick")) (JsHeap.nameLiteral "last") (JsHeap.toString label) |> ignore
        JsHeap.setByValue (JsHeap.get ns (JsHeap.nameLiteral "tick")) (JsHeap.toString label) timeValue |> ignore
        JsHeap.undefined()

    let ytcsiInfo (thisArg: JsHeap.Value) (key: JsHeap.Value) (value: JsHeap.Value) (nsName: JsHeap.Value) =
        let ns = ytcsiGt thisArg nsName
        let info = JsHeap.get ns (JsHeap.nameLiteral "info")
        JsHeap.setByValue info (JsHeap.toString key) value |> ignore
        info

    let ytcsiInfoGel (thisArg: JsHeap.Value) (payload: JsHeap.Value) (nsName: JsHeap.Value) =
        let ns = ytcsiGt thisArg nsName
        let gel = JsHeap.get ns (JsHeap.nameLiteral "gel")
        let existing = JsHeap.get gel (JsHeap.nameLiteral "preLoggedGelInfos")
        let arr =
            if usable existing then existing
            else
                let created = JsHeap.newArray 0L
                JsHeap.set gel (JsHeap.nameLiteral "preLoggedGelInfos") created |> ignore
                created
        JsHeap.arrayPush arr payload |> ignore
        JsHeap.undefined()

    let createYtcsiObject () =
        JsObjectDef.defineDefault<ThinYtcsiBrand> [
            JsObjectDef.namedMethod (JsHeap.nameLiteral "gt") (JsHeap.nameLiteral "ytcsi.gt") ytcsiGt
            JsObjectDef.namedMethod (JsHeap.nameLiteral "now") (JsHeap.nameLiteral "ytcsi.now") ytcsiNow
            JsObjectDef.namedMethod (JsHeap.nameLiteral "tick") (JsHeap.nameLiteral "ytcsi.tick") ytcsiTick
            JsObjectDef.namedMethod (JsHeap.nameLiteral "mark") (JsHeap.nameLiteral "ytcsi.mark") noop1
            JsObjectDef.namedMethod (JsHeap.nameLiteral "setStartTime") (JsHeap.nameLiteral "ytcsi.setStartTime") ytcsiTick
            JsObjectDef.namedMethod (JsHeap.nameLiteral "setStart") (JsHeap.nameLiteral "ytcsi.setStart") ytcsiTick
            JsObjectDef.namedMethod (JsHeap.nameLiteral "getReportedTime") (JsHeap.nameLiteral "ytcsi.getReportedTime") ytcsiNow
            JsObjectDef.namedMethod (JsHeap.nameLiteral "info") (JsHeap.nameLiteral "ytcsi.info") ytcsiInfo
            JsObjectDef.namedMethod (JsHeap.nameLiteral "infoGel") (JsHeap.nameLiteral "ytcsi.infoGel") ytcsiInfoGel
        ]
        |> JsObjectDef.value

    let locationToString (_thisArg: JsHeap.Value) =
        locationComponent 1L

    let locationHrefGetter (thisArg: JsHeap.Value) =
        locationToString thisArg

    let locationHrefSetter (_thisArg: JsHeap.Value) (href: JsHeap.Value) =
        let text = JsHeap.toString href
        HostDom.navigate 1L (textChain text) |> ignore
        text

    let locationProtocolGetter (_thisArg: JsHeap.Value) = locationComponent 2L
    let locationHostGetter (_thisArg: JsHeap.Value) = locationComponent 3L
    let locationHostnameGetter (_thisArg: JsHeap.Value) = locationComponent 4L
    let locationPortGetter (_thisArg: JsHeap.Value) = locationComponent 5L
    let locationPathnameGetter (_thisArg: JsHeap.Value) = locationComponent 6L
    let locationSearchGetter (_thisArg: JsHeap.Value) = locationComponent 7L
    let locationHashGetter (_thisArg: JsHeap.Value) = locationComponent 8L
    let locationOriginGetter (_thisArg: JsHeap.Value) = locationComponent 9L

    let locationAssign (thisArg: JsHeap.Value) (href: JsHeap.Value) =
        locationHrefSetter thisArg href |> ignore
        JsHeap.undefined()

    let locationReplace (_thisArg: JsHeap.Value) (href: JsHeap.Value) =
        let text = JsHeap.toString href
        HostDom.navigate 2L (textChain text) |> ignore
        JsHeap.undefined()

    let locationReload (_thisArg: JsHeap.Value) =
        HostDom.navigate 3L (HostBuffer.none()) |> ignore
        JsHeap.undefined()

    let historyBack (_thisArg: JsHeap.Value) =
        HostDom.history 3L -1L (HostBuffer.none()) |> ignore
        JsHeap.undefined()

    let historyForward (_thisArg: JsHeap.Value) =
        HostDom.history 3L 1L (HostBuffer.none()) |> ignore
        JsHeap.undefined()

    let historyGo (_thisArg: JsHeap.Value) (delta: JsHeap.Value) =
        HostDom.history 3L (numericInt delta) (HostBuffer.none()) |> ignore
        JsHeap.undefined()

    let historyPushState (thisArg: JsHeap.Value) (state: JsHeap.Value) (_title: JsHeap.Value) (url: JsHeap.Value) =
        JsHeap.set thisArg (JsHeap.nameLiteral "state") state |> ignore
        if usable url then
            let target = vmCall1 (JsHeap.nameLiteral "historyUrlChanged") url
            HostDom.history 1L 0L (textChain target) |> ignore
        JsHeap.undefined()

    let historyReplaceState (thisArg: JsHeap.Value) (state: JsHeap.Value) (_title: JsHeap.Value) (url: JsHeap.Value) =
        JsHeap.set thisArg (JsHeap.nameLiteral "state") state |> ignore
        if usable url then
            let target = vmCall1 (JsHeap.nameLiteral "historyUrlChanged") url
            HostDom.history 2L 0L (textChain target) |> ignore
        JsHeap.undefined()

    let scrollCoordinateFromOptions (options: JsHeap.Value) (name: JsHeap.Name) =
        if isObjectLike options then
            JsHeap.get options name
        else
            JsHeap.undefined()

    let scrollArgumentPair (first: JsHeap.Value) =
        let args = JsArgs.current()
        if isObjectLike first then
            scrollCoordinateFromOptions first (JsHeap.nameLiteral "left"),
            scrollCoordinateFromOptions first (JsHeap.nameLiteral "top")
        else
            let second =
                if JsArgs.count args > 1L then JsArgs.at args 1L else JsHeap.undefined()
            first, second

    let scrollBits (value: JsHeap.Value) =
        if usable value then JsHeap.float64Bits value else Float.fromInt 0L

    let windowScrollTo (_thisArg: JsHeap.Value) (first: JsHeap.Value) =
        let x, y = scrollArgumentPair first
        HostDom.scrollTo (scrollBits x) (scrollBits y) |> ignore
        JsHeap.undefined()

    let windowScrollBy (_thisArg: JsHeap.Value) (first: JsHeap.Value) =
        let x, y = scrollArgumentPair first
        HostDom.scrollBy (scrollBits x) (scrollBits y) |> ignore
        JsHeap.undefined()

    let nodeFilterObj =
        JsObjectDef.ofValue<ThinNodeFilterBrand> (JsHeap.newObject())
        |> JsObjectDef.defineData (JsHeap.nameLiteral "FILTER_ACCEPT") (JsHeap.int 1L)
        |> JsObjectDef.defineData (JsHeap.nameLiteral "FILTER_REJECT") (JsHeap.int 2L)
        |> JsObjectDef.defineData (JsHeap.nameLiteral "FILTER_SKIP") (JsHeap.int 3L)
        |> JsObjectDef.defineData (JsHeap.nameLiteral "SHOW_ALL") (JsHeap.int -1L)
        |> JsObjectDef.defineData (JsHeap.nameLiteral "SHOW_ELEMENT") (JsHeap.int 1L)
        |> JsObjectDef.defineData (JsHeap.nameLiteral "SHOW_TEXT") (JsHeap.int 4L)
        |> JsObjectDef.defineData (JsHeap.nameLiteral "SHOW_COMMENT") (JsHeap.int 128L)
        |> JsObjectDef.defineData (JsHeap.nameLiteral "SHOW_DOCUMENT") (JsHeap.int 256L)
        |> JsObjectDef.defineData (JsHeap.nameLiteral "SHOW_DOCUMENT_FRAGMENT") (JsHeap.int 1024L)
        |> JsObjectDef.value

    // whatToShow is a bit mask: bit (nodeType - 1) shows nodes of that type (DOM §6.2).
    let walkerShows (thisArg: JsHeap.Value) (node: JsHeap.Value) =
        let mask = JsHeap.intValue (JsHeap.get thisArg (JsHeap.nameLiteral "whatToShow"))
        ((mask >>> int (nodeKindValue node - 1L)) &&& 1L) = 1L

    let walkerCurrent (thisArg: JsHeap.Value) =
        JsHeap.get thisArg (JsHeap.nameLiteral "currentNode")

    let walkerAccept (thisArg: JsHeap.Value) (node: JsHeap.Value) =
        isObjectLike node && walkerShows thisArg node

    let walkerMove (thisArg: JsHeap.Value) (result: JsHeap.Value) =
        if isObjectLike result then
            JsHeap.set thisArg (JsHeap.nameLiteral "currentNode") result |> ignore
            result
        else JsHeap.null_()

    let treeWalkerParentNode (thisArg: JsHeap.Value) =
        let current = walkerCurrent thisArg
        let root = JsHeap.get thisArg (JsHeap.nameLiteral "root")
        if current = root then JsHeap.null_()
        else
            let mutable ancestor = parentNodeGetter current
            let mutable result = JsHeap.null_()
            let mutable walking = isObjectLike ancestor
            while walking do
                if walkerAccept thisArg ancestor then
                    result <- ancestor
                    walking <- false
                elif ancestor = root then walking <- false
                else
                    ancestor <- parentNodeGetter ancestor
                    walking <- isObjectLike ancestor
            walkerMove thisArg result

    let treeWalkerFirstChild (thisArg: JsHeap.Value) =
        let current = walkerCurrent thisArg
        let mutable index = 0L
        let count = childCountValue current
        let mutable result = JsHeap.null_()
        while index < count && not (isObjectLike result) do
            let child = childAtValue current index
            if walkerAccept thisArg child then result <- child
            index <- index + 1L
        walkerMove thisArg result

    let treeWalkerLastChild (thisArg: JsHeap.Value) =
        let current = walkerCurrent thisArg
        let mutable index = childCountValue current - 1L
        let mutable result = JsHeap.null_()
        while index >= 0L && not (isObjectLike result) do
            let child = childAtValue current index
            if walkerAccept thisArg child then result <- child
            index <- index - 1L
        walkerMove thisArg result

    let treeWalkerNextSibling (thisArg: JsHeap.Value) =
        let root = JsHeap.get thisArg (JsHeap.nameLiteral "root")
        let mutable sibling =
            if walkerCurrent thisArg = root then JsHeap.null_()
            else nextSiblingGetter (walkerCurrent thisArg)
        let mutable result = JsHeap.null_()
        while isObjectLike sibling && not (isObjectLike result) do
            if walkerAccept thisArg sibling then result <- sibling
            else sibling <- nextSiblingGetter sibling
        walkerMove thisArg result

    let treeWalkerPreviousSibling (thisArg: JsHeap.Value) =
        let root = JsHeap.get thisArg (JsHeap.nameLiteral "root")
        let mutable sibling =
            if walkerCurrent thisArg = root then JsHeap.null_()
            else previousSiblingGetter (walkerCurrent thisArg)
        let mutable result = JsHeap.null_()
        while isObjectLike sibling && not (isObjectLike result) do
            if walkerAccept thisArg sibling then result <- sibling
            else sibling <- previousSiblingGetter sibling
        walkerMove thisArg result

    let treeWalkerNextNode (thisArg: JsHeap.Value) =
        let root = JsHeap.get thisArg (JsHeap.nameLiteral "root")
        let mutable current = walkerCurrent thisArg
        let mutable result = JsHeap.null_()
        let mutable searching = true
        let mutable guard = 0L
        while searching && guard < 1000000L do
            guard <- guard + 1L
            let first = childAtValue current 0L
            if isObjectLike first then current <- first
            else
                let mutable next = nextSiblingGetter current
                let mutable ancestor = current
                // Up to the root, or to the top of the tree when the current node was set
                // outside the root (lit sets it to a fragment of a walker over the document).
                while not (isObjectLike next) && isObjectLike ancestor && ancestor <> root do
                    ancestor <- parentNodeGetter ancestor
                    if isObjectLike ancestor && ancestor <> root then next <- nextSiblingGetter ancestor
                    else next <- JsHeap.null_()
                current <- next
            if not (isObjectLike current) then searching <- false
            elif walkerAccept thisArg current then
                result <- current
                searching <- false
        walkerMove thisArg result

    let thinTreeWalkerCtor (thisArg: JsHeap.Value) = thisArg
    let treeWalkerClass =
        JsClass.defineClass<ThinTreeWalkerBrand, _> (JsHeap.nameLiteral "TreeWalker") thinTreeWalkerCtor objectPrototype
    let treeWalkerProtoValue = treeWalkerClass |> JsClass.classPrototype |> JsClass.prototypeValue
    JsObjectDef.ofValue<ThinTreeWalkerBrand> treeWalkerProtoValue
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "parentNode") (JsHeap.nameLiteral "TreeWalker.parentNode") treeWalkerParentNode
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "firstChild") (JsHeap.nameLiteral "TreeWalker.firstChild") treeWalkerFirstChild
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "lastChild") (JsHeap.nameLiteral "TreeWalker.lastChild") treeWalkerLastChild
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "nextSibling") (JsHeap.nameLiteral "TreeWalker.nextSibling") treeWalkerNextSibling
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "previousSibling") (JsHeap.nameLiteral "TreeWalker.previousSibling") treeWalkerPreviousSibling
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "nextNode") (JsHeap.nameLiteral "TreeWalker.nextNode") treeWalkerNextNode
    |> JsObjectDef.value
    |> ignore

    let documentCreateTreeWalker (_thisArg: JsHeap.Value) (root: JsHeap.Value) (whatToShow: JsHeap.Value) (_filter: JsHeap.Value) (_expand: JsHeap.Value) =
        let mask =
            if JsHeap.kind whatToShow = JsHeap.ValueKind.number then JsHeap.intValue whatToShow else -1L
        JsObjectDef.ofValue<ThinTreeWalkerBrand> (JsHeap.newObjectWithPrototype treeWalkerProtoValue)
        |> JsObjectDef.defineData (JsHeap.nameLiteral "root") root
        |> JsObjectDef.defineData (JsHeap.nameLiteral "currentNode") root
        |> JsObjectDef.defineData (JsHeap.nameLiteral "whatToShow") (JsHeap.int mask)
        |> JsObjectDef.value

    JsObjectDef.ofValue<ThinDocumentBrand> documentObj
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "createTreeWalker") (JsHeap.nameLiteral "Document.createTreeWalker") documentCreateTreeWalker
    |> JsObjectDef.value
    |> ignore
    JsObjectDef.ofValue<ThinDocumentBrand> documentProtoValue
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "createTreeWalker") (JsHeap.nameLiteral "Document.createTreeWalker") documentCreateTreeWalker
    |> JsObjectDef.value
    |> ignore


    let repairGlobalAliases () =
        let globalObj = JsHeap.globalThis()
        JsHeap.setGlobal (JsHeap.nameLiteral "window") globalObj |> ignore
        JsHeap.setGlobal (JsHeap.nameLiteral "self") globalObj |> ignore
        JsHeap.setGlobal (JsHeap.nameLiteral "top") globalObj |> ignore
        JsHeap.setGlobal (JsHeap.nameLiteral "parent") globalObj |> ignore
        JsHeap.setGlobal (JsHeap.nameLiteral "globalThis") globalObj |> ignore
        JsHeap.set globalObj (JsHeap.nameLiteral "window") globalObj |> ignore
        JsHeap.set globalObj (JsHeap.nameLiteral "self") globalObj |> ignore
        JsHeap.set globalObj (JsHeap.nameLiteral "top") globalObj |> ignore
        JsHeap.set globalObj (JsHeap.nameLiteral "parent") globalObj |> ignore
        JsHeap.set globalObj (JsHeap.nameLiteral "globalThis") globalObj |> ignore
        JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "window") globalObj |> ignore
        JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "self") globalObj |> ignore
        JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "top") globalObj |> ignore
        JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "parent") globalObj |> ignore
        JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "globalThis") globalObj |> ignore
        globalObj

    let publish (name: JsHeap.Name) (value: JsHeap.Value) =
        let globalObj = repairGlobalAliases()
        JsHeap.setGlobal name value |> ignore
        JsHeap.set globalObj name value |> ignore
        JsHeap.defineOwnData globalObj name value |> ignore
        let win = JsHeap.get globalObj (JsHeap.nameLiteral "window")
        if usable win then
            JsHeap.set win name value |> ignore
            JsHeap.defineOwnData win name value |> ignore
        value

    let globalObj = repairGlobalAliases()
    JsHeap.setGlobal (JsHeap.nameLiteral "document") documentObj |> ignore
    JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "document") documentObj |> ignore
    let applyMediaProgress (_thisArg: JsHeap.Value) (node: JsHeap.Value) (progress: JsHeap.Value) =
        let rawDur = JsHeap.arrayGetIndex progress 3L
        let ms = JsHeap.hiddenGet node JsHeap.HiddenSlot.mediaVideoSource
        let msDur =
            if isMediaSource ms then JsHeap.hiddenGet ms JsHeap.HiddenSlot.mediaSourceDuration
            else JsHeap.undefined()
        let durationVal =
            if isFinitePositiveNumber msDur then
                if isFinitePositiveNumber rawDur && Float.cmp (JsHeap.float64Bits rawDur) (JsHeap.float64Bits msDur) = 1L then
                    rawDur
                else
                    msDur
            else
                rawDur
        JsHeap.set node (JsHeap.nameLiteral "videoWidth") (JsHeap.arrayGetIndex progress 0L) |> ignore
        JsHeap.set node (JsHeap.nameLiteral "videoHeight") (JsHeap.arrayGetIndex progress 1L) |> ignore
        JsHeap.set node (JsHeap.nameLiteral "currentTime") (JsHeap.arrayGetIndex progress 2L) |> ignore
        JsHeap.set node (JsHeap.nameLiteral "duration") durationVal |> ignore
        if isFinitePositiveNumber durationVal then
            let ranges = singleTimeRanges (JsHeap.int 0L) durationVal
            JsHeap.set node (JsHeap.nameLiteral "seekable") ranges |> ignore
            let buf = JsHeap.get node (JsHeap.nameLiteral "buffered")
            if not (isObjectLike buf) || JsHeap.intValue (JsHeap.get buf (JsHeap.nameLiteral "length")) = 0L then
                JsHeap.set node (JsHeap.nameLiteral "buffered") ranges |> ignore
        JsHeap.undefined()

    let applyMediaState (_thisArg: JsHeap.Value) (node: JsHeap.Value) (eventType: JsHeap.Value) (state: JsHeap.Value) =
        JsHeap.defineOwnData node (JsHeap.nameLiteral "readyState") (JsHeap.arrayGetIndex state 0L) |> ignore
        JsHeap.set node (JsHeap.nameLiteral "networkState") (JsHeap.arrayGetIndex state 1L) |> ignore
        if stringValueEquals eventType (JsHeap.stringLiteral "error") then
            let proto = mediaErrorClass |> JsClass.classPrototype |> JsClass.prototypeValue
            let error = JsHeap.newObjectWithPrototype proto
            JsHeap.defineOwnData error (JsHeap.nameLiteral "code") (JsHeap.arrayGetIndex state 2L) |> ignore
            JsHeap.defineOwnData error (JsHeap.nameLiteral "message") (JsHeap.arrayGetIndex state 3L) |> ignore
            JsHeap.defineOwnData node (JsHeap.nameLiteral "error") error |> ignore
            JsHeap.set node (JsHeap.nameLiteral "paused") (JsHeap.bool true) |> ignore
            let pending = takeMediaPlay node
            if isObjectLike pending then pending else JsHeap.bool true
        elif stringValueEquals eventType (JsHeap.stringLiteral "playing") then
            let pending = pendingMediaPlay node
            if isObjectLike pending then
                JsHeap.set node (JsHeap.nameLiteral "ended") (JsHeap.bool false) |> ignore
                JsHeap.set node (JsHeap.nameLiteral "paused") (JsHeap.bool false) |> ignore
                dispatchSimpleEvent node (JsHeap.stringLiteral "play") |> ignore
                // A play listener may have paused or replaced this resource.
                if pendingMediaPlay node = pending then takeMediaPlay node
                else JsHeap.bool false
            else JsHeap.bool false
        elif stringValueEquals eventType (JsHeap.stringLiteral "pause") then
            // pause() has already performed the DOM transition.
            JsHeap.bool false
        else
            if stringValueEquals eventType (JsHeap.stringLiteral "ended") then
                JsHeap.set node (JsHeap.nameLiteral "ended") (JsHeap.bool true) |> ignore
                JsHeap.set node (JsHeap.nameLiteral "paused") (JsHeap.bool true) |> ignore
            JsHeap.bool true

    let completeMediaPlayFail (_thisArg: JsHeap.Value) (pending: JsHeap.Value) =
        settleMediaPlay pending false (mediaNotSupported())
        JsHeap.undefined()

    let completeMediaPlay (_thisArg: JsHeap.Value) (pending: JsHeap.Value) (succeeded: JsHeap.Value) =
        if succeeded = JsHeap.bool true then settleMediaPlay pending true (JsHeap.undefined())
        else
            let failFn = JsHeap.functionValue completeMediaPlayFail (JsHeap.nameLiteral "BrowserDom.completeMediaPlayFail")
            JsHeap.call1Protected failFn (JsHeap.undefined()) pending |> ignore
            if JsHeap.hasException() then reportDomError (JsHeap.takeException()) |> ignore
        JsHeap.undefined()

    let executeScript (_thisArg: JsHeap.Value) (source: JsHeap.Value) =
        JsHeap.executeClassicScript (textChainId source) classicSyntaxErrorFactory |> ignore
        if JsHeap.hasException() then
            let error = JsHeap.takeException()
            reportDomError error |> ignore
            JsHeap.bool false
        else JsHeap.bool true
    // The private VM operations table receives either inline text or the document's borrowed
    // body handle. The compiler consumes its own reference even when compilation fails.
    let scriptChain (source: JsHeap.Value) =
        if JsHeap.kind source = JsHeap.ValueKind.number then
            let id = JsHeap.intValue source
            if id > 0L && HostBuffer.retain (HostBuffer.ofInt id) = 0L then -1L else id
        else textChainId source
    let executePageScript (_thisArg: JsHeap.Value) (source: JsHeap.Value) (url: JsHeap.Value) (importBase: JsHeap.Value) =
        // The parser records both the diagnostic URL and the lexical referrer.
        JsHeap.setScriptUrl url importBase |> ignore
        JsHeap.executePageScript (scriptChain source) classicSyntaxErrorFactory |> ignore
        let empty = JsHeap.stringLiteral ""
        JsHeap.setScriptUrl empty empty |> ignore
        if JsHeap.hasException() then
            let error = JsHeap.takeException()
            reportException error url |> ignore
            JsHeap.bool false
        else JsHeap.bool true
    // The static request prefix contains the URL, base URL, import map and entry kind.
    let executeModuleScript (_thisArg: JsHeap.Value) (source: JsHeap.Value) (url: JsHeap.Value) (resolution: JsHeap.Value) =
        let prefix =
            JsHeap.concat
                (JsHeap.concat (JsHeap.toString url) (JsHeap.stringLiteral "\n"))
                resolution
        let tailId = scriptChain source
        let header = HostBuffer.fromString prefix
        // Append makes a new view retaining its components, not a VM string the size of the module.
        let payload =
            if HostBuffer.id header <= 0L || tailId < 0L then -1L
            else HostBuffer.id (HostBuffer.append header (HostBuffer.ofInt tailId))
        if HostBuffer.id header > 0L then HostBuffer.release header |> ignore
        if tailId > 0L then HostBuffer.release (HostBuffer.ofInt tailId) |> ignore
        JsHeap.executeModuleScript payload moduleSyntaxErrorFactory |> ignore
        if JsHeap.hasException() then
            let error = JsHeap.takeException()
            reportException error url |> ignore
            JsHeap.bool false
        else JsHeap.bool true
    let loadDynamicModule (_thisArg: JsHeap.Value) (specifier: JsHeap.Value) (sourceId: JsHeap.Value) =
        let resolution = vmCall0 (JsHeap.nameLiteral "moduleResolution")
        let newline = JsHeap.stringLiteral "\n"
        let payload =
            JsHeap.concat
                (JsHeap.concat resolution newline)
                (JsHeap.concat (JsHeap.concat (JsHeap.toString sourceId) newline) specifier)
        let failure (_receiver: JsHeap.Value) =
            let prototype = JsHeap.runtimeContextGet Js.QuoteLang.CoroutineLayout.ContextSlot.typeErrorPrototype
            let error = JsHeap.newObjectWithPrototype prototype
            let message = JsHeap.concat (JsHeap.stringLiteral "Failed to load module: ") specifier
            JsHeap.defineOwnData error (JsHeap.nameLiteral "message") message |> ignore
            error
        let result =
            JsHeap.executeDynamicModuleScript
                (textChainId payload)
                (JsHeap.functionValue failure (JsHeap.nameLiteral "BrowserDom.moduleLoadError"))
        if JsHeap.hasException() then JsHeap.throwValue (JsHeap.takeException())
        else result
    let noteUncaughtOperation (_thisArg: JsHeap.Value) (error: JsHeap.Value) (source: JsHeap.Value) (prefix: JsHeap.Value) =
        noteUncaughtWith error source prefix
    // The resolved-module-set entries of the module scripts run since the last call, as JSON.
    let takeResolvedModules (_thisArg: JsHeap.Value) =
        // The VM owns the returned chain and decodes it in bulk.
        JsHeap.int (HostDom.takeResolvedModules ())
    let navigationPending (_thisArg: JsHeap.Value) =
        JsHeap.bool (HostTimer.vmHasNavigation() <> 0L)

    JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.domState vmOperations |> ignore
    let intrinsics = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.iteratorIntrinsics
    JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.loadModule
        (JsHeap.functionValue loadDynamicModule (JsHeap.nameLiteral "BrowserDom.loadModule")) |> ignore
    JsHeap.set (JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.browserTimerState)
        (JsHeap.nameLiteral "__vmTurn") (JsHeap.bool true) |> ignore
    JsHeap.set vmOperations (JsHeap.nameLiteral "initializeNode")
        (JsHeap.functionValue initializeNode (JsHeap.nameLiteral "BrowserDom.initializeNode")) |> ignore
    JsHeap.set vmOperations (JsHeap.nameLiteral "record")
        (JsHeap.functionValue mutationRecord (JsHeap.nameLiteral "BrowserDom.recordMutation")) |> ignore
    JsHeap.set vmOperations (JsHeap.nameLiteral "checkpoint")
        (JsHeap.functionValue mutationCheckpoint (JsHeap.nameLiteral "BrowserDom.mutationCheckpoint")) |> ignore
    JsHeap.set vmOperations (JsHeap.nameLiteral "sampleIntersections")
        (JsHeap.functionValue sampleIntersections (JsHeap.nameLiteral "BrowserDom.sampleIntersections")) |> ignore
    JsHeap.set vmOperations (JsHeap.nameLiteral "teardown")
        (JsHeap.functionValue mutationTeardown (JsHeap.nameLiteral "BrowserDom.mutationTeardown")) |> ignore
    JsHeap.set vmOperations (JsHeap.nameLiteral "applyMediaState")
        (JsHeap.functionValue applyMediaState (JsHeap.nameLiteral "BrowserDom.applyMediaState")) |> ignore
    JsHeap.set vmOperations (JsHeap.nameLiteral "completeMediaPlay")
        (JsHeap.functionValue completeMediaPlay (JsHeap.nameLiteral "BrowserDom.completeMediaPlay")) |> ignore
    JsHeap.set vmOperations (JsHeap.nameLiteral "applyMediaProgress")
        (JsHeap.functionValue applyMediaProgress (JsHeap.nameLiteral "BrowserDom.applyMediaProgress")) |> ignore
    JsHeap.set vmOperations (JsHeap.nameLiteral "autoplayMedia")
        (JsHeap.functionValue autoplayMedia (JsHeap.nameLiteral "BrowserDom.autoplayMedia")) |> ignore
    JsHeap.set vmOperations (JsHeap.nameLiteral "executeScript")
        (JsHeap.functionValue executeScript (JsHeap.nameLiteral "BrowserDom.executeScript")) |> ignore
    JsHeap.set vmOperations (JsHeap.nameLiteral "executePageScript")
        (JsHeap.functionValue executePageScript (JsHeap.nameLiteral "BrowserDom.executePageScript")) |> ignore
    JsHeap.set vmOperations (JsHeap.nameLiteral "executeModuleScript")
        (JsHeap.functionValue executeModuleScript (JsHeap.nameLiteral "BrowserDom.executeModuleScript")) |> ignore
    JsHeap.set vmOperations (JsHeap.nameLiteral "noteUncaught")
        (JsHeap.functionValue noteUncaughtOperation (JsHeap.nameLiteral "BrowserDom.noteUncaught")) |> ignore
    JsHeap.set vmOperations (JsHeap.nameLiteral "takeResolvedModules")
        (JsHeap.functionValue takeResolvedModules (JsHeap.nameLiteral "BrowserDom.takeResolvedModules")) |> ignore
    JsHeap.set vmOperations (JsHeap.nameLiteral "navigationPending")
        (JsHeap.functionValue navigationPending (JsHeap.nameLiteral "BrowserDom.navigationPending")) |> ignore

    let locationPrototype =
        JsObjectDef.defineDefault<ThinLocationBrand> []
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "toString") (JsHeap.nameLiteral "Location.toString") locationToString
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "assign") (JsHeap.nameLiteral "Location.assign") locationAssign
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "replace") (JsHeap.nameLiteral "Location.replace") locationReplace
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "reload") (JsHeap.nameLiteral "Location.reload") locationReload
        |> JsObjectDef.value
    let locationObj =
        JsObjectDef.ofValue<ThinLocationBrand> (JsHeap.newObjectWithPrototype locationPrototype)
        |> JsObjectDef.defineAccessor
            (JsHeap.nameLiteral "href")
            (JsHeap.functionValue locationHrefGetter (JsHeap.nameLiteral "Location.href.get"))
            (JsHeap.functionValue locationHrefSetter (JsHeap.nameLiteral "Location.href.set"))
            true
            true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "protocol") (JsHeap.functionValue locationProtocolGetter (JsHeap.nameLiteral "Location.protocol.get")) true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "host") (JsHeap.functionValue locationHostGetter (JsHeap.nameLiteral "Location.host.get")) true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "hostname") (JsHeap.functionValue locationHostnameGetter (JsHeap.nameLiteral "Location.hostname.get")) true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "port") (JsHeap.functionValue locationPortGetter (JsHeap.nameLiteral "Location.port.get")) true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "pathname") (JsHeap.functionValue locationPathnameGetter (JsHeap.nameLiteral "Location.pathname.get")) true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "search") (JsHeap.functionValue locationSearchGetter (JsHeap.nameLiteral "Location.search.get")) true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "hash") (JsHeap.functionValue locationHashGetter (JsHeap.nameLiteral "Location.hash.get")) true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "origin") (JsHeap.functionValue locationOriginGetter (JsHeap.nameLiteral "Location.origin.get")) true true
        |> JsObjectDef.value
    let windowLocationGetter (_thisArg: JsHeap.Value) = locationObj
    let windowLocationSetter (_thisArg: JsHeap.Value) (href: JsHeap.Value) =
        locationHrefSetter locationObj href
    JsHeap.setGlobal (JsHeap.nameLiteral "location") locationObj |> ignore
    JsObjectDef.ofValue<ThinLocationBrand> (JsHeap.globalThis())
    |> JsObjectDef.defineAccessor
        (JsHeap.nameLiteral "location")
        (JsHeap.functionValue windowLocationGetter (JsHeap.nameLiteral "Window.location.get"))
        (JsHeap.functionValue windowLocationSetter (JsHeap.nameLiteral "Window.location.set"))
        true true
    |> JsObjectDef.value
    |> ignore

    // History: the methods live on History.prototype, not on the instance, so a script that
    // patches Object.getPrototypeOf(history).pushState patches History.prototype (it used to
    // be Object.prototype, which put pushState on every object).
    let historyCtor (_thisArg: JsHeap.Value) =
        JsHeap.throwValue (typeErrorValue (JsHeap.stringLiteral "Illegal constructor"))
    let historyClass =
        JsClass.defineClass<ThinHistoryBrand, _> (JsHeap.nameLiteral "History") historyCtor objectPrototype
    let historyPrototypeValue = historyClass |> JsClass.classPrototype |> JsClass.prototypeValue
    JsObjectDef.ofValue<ThinHistoryBrand> historyPrototypeValue
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "back") (JsHeap.nameLiteral "History.back") historyBack
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "forward") (JsHeap.nameLiteral "History.forward") historyForward
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "go") (JsHeap.nameLiteral "History.go") historyGo
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "pushState") (JsHeap.nameLiteral "History.pushState") historyPushState
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "replaceState") (JsHeap.nameLiteral "History.replaceState") historyReplaceState
    |> JsObjectDef.value
    |> ignore
    let historyObj = JsHeap.newObjectWithPrototype historyPrototypeValue
    JsHeap.set historyObj (JsHeap.nameLiteral "length") (JsHeap.int 1L) |> ignore
    JsHeap.set historyObj (JsHeap.nameLiteral "state") (JsHeap.null_()) |> ignore
    publish (JsHeap.nameLiteral "history") historyObj |> ignore

    let screenObj =
        JsObjectDef.defineDefault<ThinScreenBrand> [
            JsObjectDef.data (JsHeap.nameLiteral "width") (JsHeap.int 1280L)
            JsObjectDef.data (JsHeap.nameLiteral "height") (JsHeap.int 800L)
            JsObjectDef.data (JsHeap.nameLiteral "availWidth") (JsHeap.int 1280L)
            JsObjectDef.data (JsHeap.nameLiteral "availHeight") (JsHeap.int 800L)
            JsObjectDef.data (JsHeap.nameLiteral "colorDepth") (JsHeap.int 24L)
            JsObjectDef.data (JsHeap.nameLiteral "pixelDepth") (JsHeap.int 24L)
        ]
        |> JsObjectDef.value
    publish (JsHeap.nameLiteral "screen") screenObj |> ignore

    let languagesObj = JsHeap.newArray 0L
    JsHeap.arrayPush languagesObj (JsHeap.stringLiteral "en-US") |> ignore
    JsHeap.arrayPush languagesObj (JsHeap.stringLiteral "en") |> ignore
    let mediaCapabilitiesObj =
        JsObjectDef.defineDefault<ThinMediaCapabilitiesBrand> [
            JsObjectDef.namedMethod (JsHeap.nameLiteral "decodingInfo") (JsHeap.nameLiteral "MediaCapabilities.decodingInfo") mediaCapabilitiesDecodingInfo
        ]
        |> JsObjectDef.value
    let navigatorObj =
        JsObjectDef.defineDefault<ThinNavigatorBrand> [
            JsObjectDef.data (JsHeap.nameLiteral "userAgent") (JsHeap.stringLiteral "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36")
            JsObjectDef.data (JsHeap.nameLiteral "appVersion") (JsHeap.stringLiteral "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36")
            JsObjectDef.data (JsHeap.nameLiteral "platform") (JsHeap.stringLiteral "Linux x86_64")
            JsObjectDef.data (JsHeap.nameLiteral "vendor") (JsHeap.stringLiteral "Google Inc.")
            JsObjectDef.data (JsHeap.nameLiteral "language") (JsHeap.stringLiteral "en-US")
            JsObjectDef.data (JsHeap.nameLiteral "languages") languagesObj
            JsObjectDef.data (JsHeap.nameLiteral "cookieEnabled") (JsHeap.bool true)
            JsObjectDef.data (JsHeap.nameLiteral "onLine") (JsHeap.bool true)
            JsObjectDef.data (JsHeap.nameLiteral "hardwareConcurrency") (JsHeap.int 8L)
            JsObjectDef.data (JsHeap.nameLiteral "deviceMemory") (JsHeap.int 8L)
            JsObjectDef.data (JsHeap.nameLiteral "maxTouchPoints") (JsHeap.int 0L)
            JsObjectDef.data (JsHeap.nameLiteral "webdriver") (JsHeap.bool false)
            JsObjectDef.data (JsHeap.nameLiteral "userActivation") (createUserActivation())
            JsObjectDef.data (JsHeap.nameLiteral "mediaCapabilities") mediaCapabilitiesObj
            JsObjectDef.namedMethod (JsHeap.nameLiteral "getBattery") (JsHeap.nameLiteral "Navigator.getBattery") navigatorGetBattery
            JsObjectDef.namedMethod (JsHeap.nameLiteral "getAutoplayPolicy") (JsHeap.nameLiteral "Navigator.getAutoplayPolicy") navigatorGetAutoplayPolicy
            JsObjectDef.namedMethod (JsHeap.nameLiteral "sendBeacon") (JsHeap.nameLiteral "Navigator.sendBeacon") navigatorSendBeacon
        ]
        |> JsObjectDef.value
    publish (JsHeap.nameLiteral "navigator") navigatorObj |> ignore

    publish (JsHeap.nameLiteral "caches") (createCacheStorageObject()) |> ignore
    publish (JsHeap.nameLiteral "alert") (JsHeap.functionValue noop1 (JsHeap.nameLiteral "window.alert")) |> ignore
    publish (JsHeap.nameLiteral "confirm") (JsHeap.functionValue returnTrue0 (JsHeap.nameLiteral "window.confirm")) |> ignore
    publish (JsHeap.nameLiteral "prompt") (JsHeap.functionValue returnNull0 (JsHeap.nameLiteral "window.prompt")) |> ignore
    publish (JsHeap.nameLiteral "open") (JsHeap.functionValue returnNull0 (JsHeap.nameLiteral "window.open")) |> ignore
    publish (JsHeap.nameLiteral "close") (JsHeap.functionValue noop0 (JsHeap.nameLiteral "window.close")) |> ignore
    publish (JsHeap.nameLiteral "print") (JsHeap.functionValue noop0 (JsHeap.nameLiteral "window.print")) |> ignore
    publish (JsHeap.nameLiteral "focus") (JsHeap.functionValue noop0 (JsHeap.nameLiteral "window.focus")) |> ignore
    publish (JsHeap.nameLiteral "blur") (JsHeap.functionValue noop0 (JsHeap.nameLiteral "window.blur")) |> ignore
    publish (JsHeap.nameLiteral "stop") (JsHeap.functionValue noop0 (JsHeap.nameLiteral "window.stop")) |> ignore
    publish (JsHeap.nameLiteral "atob") (JsHeap.functionValue windowAtob (JsHeap.nameLiteral "window.atob")) |> ignore
    publish (JsHeap.nameLiteral "btoa") (JsHeap.functionValue windowBtoa (JsHeap.nameLiteral "window.btoa")) |> ignore
    publish (JsHeap.nameLiteral "trustedTypes") (createTrustedTypesObject()) |> ignore
    publish (JsHeap.nameLiteral "matchMedia") (JsHeap.functionValue windowMatchMedia (JsHeap.nameLiteral "window.matchMedia")) |> ignore
    let widthGetter (_thisArg: JsHeap.Value) = vmCall0 (JsHeap.nameLiteral "viewportWidth")
    let heightGetter (_thisArg: JsHeap.Value) = vmCall0 (JsHeap.nameLiteral "viewportHeight")
    let pixelRatioGetter (_thisArg: JsHeap.Value) = vmCall0 (JsHeap.nameLiteral "devicePixelRatio")
    JsObjectDef.ofValue<ThinLocationBrand> globalObj
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "innerWidth") (JsHeap.functionValue widthGetter (JsHeap.nameLiteral "Window.innerWidth.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "innerHeight") (JsHeap.functionValue heightGetter (JsHeap.nameLiteral "Window.innerHeight.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "devicePixelRatio") (JsHeap.functionValue pixelRatioGetter (JsHeap.nameLiteral "Window.devicePixelRatio.get")) true true
    |> JsObjectDef.value |> ignore
    publish (JsHeap.nameLiteral "scrollTo") (JsHeap.functionValue windowScrollTo (JsHeap.nameLiteral "window.scrollTo")) |> ignore
    publish (JsHeap.nameLiteral "scroll") (JsHeap.functionValue windowScrollTo (JsHeap.nameLiteral "window.scroll")) |> ignore
    publish (JsHeap.nameLiteral "scrollBy") (JsHeap.functionValue windowScrollBy (JsHeap.nameLiteral "window.scrollBy")) |> ignore
    publish (JsHeap.nameLiteral "ytcsi") (createYtcsiObject()) |> ignore
    publish (JsHeap.nameLiteral "jsInstanceOfOp") (JsHeap.functionValue quoteLangInstanceOf (JsHeap.nameLiteral "jsInstanceOfOp")) |> ignore

    // Publish constructors on the same prototype chain shared nodes use.
    let publishCtor (name: JsHeap.Name) (ctor: JsHeap.Value) =
        JsHeap.setGlobal name ctor |> ignore
        JsHeap.defineOwnData globalObj name ctor |> ignore
    let defineMediaElementConstants (target: JsHeap.Value) =
        JsHeap.defineOwnData target (JsHeap.nameLiteral "NETWORK_EMPTY") (JsHeap.int 0L) |> ignore
        JsHeap.defineOwnData target (JsHeap.nameLiteral "NETWORK_IDLE") (JsHeap.int 1L) |> ignore
        JsHeap.defineOwnData target (JsHeap.nameLiteral "NETWORK_LOADING") (JsHeap.int 2L) |> ignore
        JsHeap.defineOwnData target (JsHeap.nameLiteral "NETWORK_NO_SOURCE") (JsHeap.int 3L) |> ignore
        JsHeap.defineOwnData target (JsHeap.nameLiteral "HAVE_NOTHING") (JsHeap.int 0L) |> ignore
        JsHeap.defineOwnData target (JsHeap.nameLiteral "HAVE_METADATA") (JsHeap.int 1L) |> ignore
        JsHeap.defineOwnData target (JsHeap.nameLiteral "HAVE_CURRENT_DATA") (JsHeap.int 2L) |> ignore
        JsHeap.defineOwnData target (JsHeap.nameLiteral "HAVE_FUTURE_DATA") (JsHeap.int 3L) |> ignore
        JsHeap.defineOwnData target (JsHeap.nameLiteral "HAVE_ENOUGH_DATA") (JsHeap.int 4L) |> ignore
        target
    let htmlElementCtor = JsClass.classConstructor htmlElementClass
    let htmlMediaElementCtor = JsClass.classConstructor htmlMediaElementClass
    let htmlVideoElementCtor = JsClass.classConstructor htmlVideoElementClass
    let htmlAudioElementCtor = JsClass.classConstructor htmlAudioElementClass
    publishCtor (JsHeap.nameLiteral "EventTarget") (JsClass.classConstructor eventTargetClass)
    publishCtor (JsHeap.nameLiteral "Event") (JsClass.classConstructor eventClass)
    publishCtor (JsHeap.nameLiteral "CustomEvent") (JsClass.classConstructor customEventClass)
    publishCtor (JsHeap.nameLiteral "MouseEvent") (JsClass.classConstructor mouseEventClass)
    publishCtor (JsHeap.nameLiteral "KeyboardEvent") (JsClass.classConstructor keyboardEventClass)
    publishCtor (JsHeap.nameLiteral "InputEvent") (JsClass.classConstructor inputEventClass)
    publishCtor (JsHeap.nameLiteral "PromiseRejectionEvent") (JsClass.classConstructor promiseRejectionEventClass)
    publishCtor (JsHeap.nameLiteral "WheelEvent") (JsClass.classConstructor wheelEventClass)
    publishCtor (JsHeap.nameLiteral "MessageEvent") (JsClass.classConstructor messageEventClass)
    publishCtor (JsHeap.nameLiteral "Node") (JsClass.classConstructor nodeClass)
    publishCtor (JsHeap.nameLiteral "Element") (JsClass.classConstructor elementClass)
    publishCtor (JsHeap.nameLiteral "HTMLElement") htmlElementCtor
    publishCtor (JsHeap.nameLiteral "HTMLUnknownElement") htmlElementCtor
    publishCtor (JsHeap.nameLiteral "HTMLDivElement") htmlElementCtor
    publishCtor (JsHeap.nameLiteral "HTMLSpanElement") htmlElementCtor
    publishCtor (JsHeap.nameLiteral "HTMLAnchorElement") htmlElementCtor
    publishCtor (JsHeap.nameLiteral "HTMLBodyElement") htmlElementCtor
    publishCtor (JsHeap.nameLiteral "HTMLInputElement") htmlElementCtor
    publishCtor (JsHeap.nameLiteral "HTMLCanvasElement") htmlElementCtor
    publishCtor (JsHeap.nameLiteral "HTMLImageElement") htmlElementCtor
    publishCtor (JsHeap.nameLiteral "Image") htmlElementCtor
    publishCtor (JsHeap.nameLiteral "HTMLButtonElement") htmlElementCtor
    publishCtor (JsHeap.nameLiteral "HTMLFormElement") htmlElementCtor
    publishCtor (JsHeap.nameLiteral "HTMLSelectElement") htmlElementCtor
    publishCtor (JsHeap.nameLiteral "HTMLOptionElement") htmlElementCtor
    publishCtor (JsHeap.nameLiteral "HTMLTextAreaElement") htmlElementCtor
    publishCtor (JsHeap.nameLiteral "HTMLTableElement") htmlElementCtor
    publishCtor (JsHeap.nameLiteral "HTMLTableRowElement") htmlElementCtor
    publishCtor (JsHeap.nameLiteral "HTMLTableCellElement") htmlElementCtor
    publishCtor (JsHeap.nameLiteral "HTMLLabelElement") htmlElementCtor
    publishCtor (JsHeap.nameLiteral "HTMLParagraphElement") htmlElementCtor
    publishCtor (JsHeap.nameLiteral "HTMLHeadingElement") htmlElementCtor
    publishCtor (JsHeap.nameLiteral "HTMLUListElement") htmlElementCtor
    publishCtor (JsHeap.nameLiteral "HTMLOListElement") htmlElementCtor
    publishCtor (JsHeap.nameLiteral "HTMLLIElement") htmlElementCtor
    publishCtor (JsHeap.nameLiteral "HTMLPreElement") htmlElementCtor
    publishCtor (JsHeap.nameLiteral "HTMLHRElement") htmlElementCtor
    publishCtor (JsHeap.nameLiteral "HTMLBRElement") htmlElementCtor
    publishCtor (JsHeap.nameLiteral "HTMLQuoteElement") htmlElementCtor
    publishCtor (JsHeap.nameLiteral "HTMLSourceElement") htmlElementCtor
    publishCtor (JsHeap.nameLiteral "HTMLIFrameElement") htmlElementCtor
    publishCtor (JsHeap.nameLiteral "HTMLStyleElement") htmlElementCtor
    publishCtor (JsHeap.nameLiteral "HTMLScriptElement") htmlElementCtor
    publishCtor (JsHeap.nameLiteral "HTMLLinkElement") htmlElementCtor
    publishCtor (JsHeap.nameLiteral "HTMLMetaElement") htmlElementCtor
    publishCtor (JsHeap.nameLiteral "HTMLTemplateElement") htmlElementCtor
    publishCtor (JsHeap.nameLiteral "SVGElement") (JsClass.classConstructor elementClass)
    publishCtor (JsHeap.nameLiteral "HTMLMediaElement") htmlMediaElementCtor
    defineMediaElementConstants htmlMediaElementCtor |> ignore
    defineMediaElementConstants htmlMediaElementProtoValue |> ignore
    publishCtor (JsHeap.nameLiteral "HTMLVideoElement") htmlVideoElementCtor
    publishCtor (JsHeap.nameLiteral "HTMLAudioElement") htmlAudioElementCtor
    publishCtor (JsHeap.nameLiteral "Audio") htmlAudioElementCtor
    publishCtor (JsHeap.nameLiteral "Text") (JsClass.classConstructor textClass)
    publishCtor (JsHeap.nameLiteral "CharacterData") (JsClass.classConstructor textClass)
    publishCtor (JsHeap.nameLiteral "Comment") (JsClass.classConstructor textClass)
    publishCtor (JsHeap.nameLiteral "DocumentFragment") (JsClass.classConstructor documentFragmentClass)
    publishCtor (JsHeap.nameLiteral "ShadowRoot") (JsClass.classConstructor shadowRootClass)
    publishCtor (JsHeap.nameLiteral "Document") (JsClass.classConstructor documentClass)
    publishCtor (JsHeap.nameLiteral "DOMParser") (JsClass.classConstructor domParserClass)
    publishCtor (JsHeap.nameLiteral "ImageData") imageDataCtorValue
    publishCtor (JsHeap.nameLiteral "MediaSource") (JsClass.classConstructor mediaSourceClass)
    let defineMediaErrorConstants (target: JsHeap.Value) =
        JsHeap.defineOwnData target (JsHeap.nameLiteral "MEDIA_ERR_ABORTED") (JsHeap.int 1L) |> ignore
        JsHeap.defineOwnData target (JsHeap.nameLiteral "MEDIA_ERR_NETWORK") (JsHeap.int 2L) |> ignore
        JsHeap.defineOwnData target (JsHeap.nameLiteral "MEDIA_ERR_DECODE") (JsHeap.int 3L) |> ignore
        JsHeap.defineOwnData target (JsHeap.nameLiteral "MEDIA_ERR_SRC_NOT_SUPPORTED") (JsHeap.int 4L) |> ignore
        target
    publishCtor (JsHeap.nameLiteral "MediaError") (JsClass.classConstructor mediaErrorClass)
    defineMediaErrorConstants (JsClass.classConstructor mediaErrorClass) |> ignore
    defineMediaErrorConstants (mediaErrorClass |> JsClass.classPrototype |> JsClass.prototypeValue) |> ignore
    publishCtor (JsHeap.nameLiteral "SourceBuffer") (JsClass.classConstructor sourceBufferClass)
    publishCtor (JsHeap.nameLiteral "URL") (JsClass.classConstructor urlClass)
    publishCtor (JsHeap.nameLiteral "URLSearchParams") (JsClass.classConstructor urlSearchParamsClass)
    publishCtor (JsHeap.nameLiteral "History") (JsClass.classConstructor historyClass)
    publishCtor (JsHeap.nameLiteral "CustomElementRegistry") (JsClass.classConstructor customElementRegistryClass)
    publishCtor (JsHeap.nameLiteral "MutationObserver") (JsClass.classConstructor mutationObserverClass)
    publishCtor (JsHeap.nameLiteral "IntersectionObserver") (JsClass.classConstructor intersectionObserverClass)
    publishCtor (JsHeap.nameLiteral "IntersectionObserverEntry") (JsClass.classConstructor intersectionObserverEntryClass)
    JsHeap.setGlobal (JsHeap.nameLiteral "customElements") customElementsObject |> ignore
    JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "customElements") customElementsObject |> ignore
    JsHeap.setGlobal (JsHeap.nameLiteral "NodeFilter") nodeFilterObj |> ignore
    JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "NodeFilter") nodeFilterObj |> ignore
    publishCtor (JsHeap.nameLiteral "TreeWalker") (JsClass.classConstructor treeWalkerClass)
    publishCtor (JsHeap.nameLiteral "CSSStyleDeclaration") (JsClass.classConstructor cssStyleDeclarationClass)
    let getComputedStyleFn = JsHeap.functionValue windowGetComputedStyle (JsHeap.nameLiteral "window.getComputedStyle")
    JsHeap.setGlobal (JsHeap.nameLiteral "getComputedStyle") getComputedStyleFn |> ignore
    JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "getComputedStyle") getComputedStyleFn |> ignore
    JsHeap.undefined ()
@>

/// The element interfaces (HTMLDivElement, HTMLIFrameElement, ...), each a function object whose
/// prototype is under HTMLElement.prototype, and the table of their prototypes by tag that the
/// VM nodes take by tag (mediaPrototypeForTag). This separate installer keeps
/// the core surface's compilation independent of the interface list.
let elementInterfacesQuotation : Expr<JsHeap.Value> = <@
    let globalObj = JsHeap.globalThis ()
    let nativePromiseCtor = JsHeap.get globalObj (JsHeap.nameLiteral "Promise")
    let vmOperations = JsHeap.get globalObj (JsHeap.nameLiteral "__browserVmDomOperations")
    let htmlElementProto = JsHeap.get (JsHeap.get globalObj (JsHeap.nameLiteral "HTMLElement")) (JsHeap.nameLiteral "prototype")
    let table = JsHeap.newObject ()
    let linkInterface (ctor: JsHeap.Value) =
        let proto = JsHeap.newObjectWithPrototype htmlElementProto
        JsHeap.defineOwnData ctor (JsHeap.nameLiteral "prototype") proto |> ignore
        JsHeap.defineOwnData proto (JsHeap.nameLiteral "constructor") ctor |> ignore
        proto
    let publishInterface (name: JsHeap.Name) (ctor: JsHeap.Value) =
        JsHeap.setGlobal name ctor |> ignore
        JsHeap.defineOwnData globalObj name ctor |> ignore
    let ctorDiv (thisArg: JsHeap.Value) = thisArg
    let htmlDiv = JsHeap.functionValue ctorDiv (JsHeap.nameLiteral "HTMLDivElement")
    let protoDiv = linkInterface htmlDiv
    publishInterface (JsHeap.nameLiteral "HTMLDivElement") htmlDiv
    JsHeap.defineOwnData table (JsHeap.nameLiteral "div") protoDiv |> ignore
    let ctorSpan (thisArg: JsHeap.Value) = thisArg
    let htmlSpan = JsHeap.functionValue ctorSpan (JsHeap.nameLiteral "HTMLSpanElement")
    let protoSpan = linkInterface htmlSpan
    publishInterface (JsHeap.nameLiteral "HTMLSpanElement") htmlSpan
    JsHeap.defineOwnData table (JsHeap.nameLiteral "span") protoSpan |> ignore
    let ctorAnchor (thisArg: JsHeap.Value) = thisArg
    let htmlAnchor = JsHeap.functionValue ctorAnchor (JsHeap.nameLiteral "HTMLAnchorElement")
    let protoAnchor = linkInterface htmlAnchor
    publishInterface (JsHeap.nameLiteral "HTMLAnchorElement") htmlAnchor
    JsHeap.defineOwnData table (JsHeap.nameLiteral "a") protoAnchor |> ignore
    let ctorParagraph (thisArg: JsHeap.Value) = thisArg
    let htmlParagraph = JsHeap.functionValue ctorParagraph (JsHeap.nameLiteral "HTMLParagraphElement")
    let protoParagraph = linkInterface htmlParagraph
    publishInterface (JsHeap.nameLiteral "HTMLParagraphElement") htmlParagraph
    JsHeap.defineOwnData table (JsHeap.nameLiteral "p") protoParagraph |> ignore
    let ctorLI (thisArg: JsHeap.Value) = thisArg
    let htmlLI = JsHeap.functionValue ctorLI (JsHeap.nameLiteral "HTMLLIElement")
    let protoLI = linkInterface htmlLI
    publishInterface (JsHeap.nameLiteral "HTMLLIElement") htmlLI
    JsHeap.defineOwnData table (JsHeap.nameLiteral "li") protoLI |> ignore
    // new Image(width, height): an <img> element (detached), as document.createElement('img').
    let ctorImage (_thisArg: JsHeap.Value) (width: JsHeap.Value) (height: JsHeap.Value) =
        let document = JsHeap.getInvokingAccessors globalObj (JsHeap.nameLiteral "document")
        let createElement = JsHeap.get document (JsHeap.nameLiteral "createElement")
        let img = JsHeap.call1 createElement document (JsHeap.stringLiteral "img")
        let setAttribute = JsHeap.get img (JsHeap.nameLiteral "setAttribute")
        if JsHeap.kind width <> JsHeap.ValueKind.undefined then
            JsHeap.call2 setAttribute img (JsHeap.stringLiteral "width") (JsHeap.toString width) |> ignore
        if JsHeap.kind height <> JsHeap.ValueKind.undefined then
            JsHeap.call2 setAttribute img (JsHeap.stringLiteral "height") (JsHeap.toString height) |> ignore
        img
    let htmlImage = JsHeap.functionValue ctorImage (JsHeap.nameLiteral "HTMLImageElement")
    let protoImage = linkInterface htmlImage
    // The VM document supplies current image state for the shared node.
    let imageStateOf (thisArg: JsHeap.Value) =
        let operation = JsHeap.get vmOperations (JsHeap.nameLiteral "imageState")
        if JsHeap.kind operation <> JsHeap.ValueKind.function_ then
            JsHeap.throwValue (JsHeap.stringLiteral "Missing shared DOM operation: imageState") |> ignore
        // The host sends a packed integer above the Smi range as an exact JS number.
        Float.toInt (JsHeap.float64Bits (JsHeap.call1 operation vmOperations thisArg))
    let imageComplete (thisArg: JsHeap.Value) =
        JsHeap.bool ((imageStateOf thisArg >>> 40) <> 1L)
    let imageNaturalWidth (thisArg: JsHeap.Value) =
        let state = imageStateOf thisArg
        if (state >>> 40) = 2L then JsHeap.int ((state >>> 20) &&& 1048575L) else JsHeap.int 0L
    let imageNaturalHeight (thisArg: JsHeap.Value) =
        let state = imageStateOf thisArg
        if (state >>> 40) = 2L then JsHeap.int (state &&& 1048575L) else JsHeap.int 0L
    let imageEncodingError () =
        let message = JsHeap.stringLiteral "The source image cannot be decoded."
        let name = JsHeap.stringLiteral "EncodingError"
        let ctor = JsHeap.get globalObj (JsHeap.nameLiteral "DOMException")
        if JsHeap.kind ctor = JsHeap.ValueKind.function_ then
            let proto = JsHeap.get ctor (JsHeap.nameLiteral "prototype")
            let obj =
                if JsHeap.kind proto = JsHeap.ValueKind.object then JsHeap.newObjectWithPrototype proto
                else JsHeap.newObject()
            let result = JsHeap.call2 ((%JsHeap.constructTargetQuotation) ctor) obj message name
            if JsHeap.kind result = JsHeap.ValueKind.object then result else obj
        else
            let err = JsHeap.newObject()
            JsHeap.set err (JsHeap.nameLiteral "name") name |> ignore
            JsHeap.set err (JsHeap.nameLiteral "message") message |> ignore
            err
    let imageDecode (thisArg: JsHeap.Value) =
        let promiseMethod (name: JsHeap.Name) =
            let promiseCtor = JsHeap.get globalObj (JsHeap.nameLiteral "Promise")
            let methodFn = JsHeap.get promiseCtor name
            if JsHeap.kind methodFn = JsHeap.ValueKind.function_ then promiseCtor, methodFn
            else nativePromiseCtor, JsHeap.get nativePromiseCtor name
        let status = imageStateOf thisArg >>> 40
        if status = 2L then
            let ctor, resolveFn = promiseMethod (JsHeap.nameLiteral "resolve")
            JsHeap.call1 resolveFn ctor (JsHeap.undefined())
        elif status = 1L then
            let ctor, withResolversFn = promiseMethod (JsHeap.nameLiteral "withResolvers")
            let resolvers = JsHeap.call0 withResolversFn ctor
            let resolve = JsHeap.get resolvers (JsHeap.nameLiteral "resolve")
            let reject = JsHeap.get resolvers (JsHeap.nameLiteral "reject")
            let onLoad (_target: JsHeap.Value) (_event: JsHeap.Value) =
                JsHeap.call1 resolve (JsHeap.undefined()) (JsHeap.undefined()) |> ignore
                JsHeap.undefined()
            let onError (_target: JsHeap.Value) (_event: JsHeap.Value) =
                JsHeap.call1 reject (JsHeap.undefined()) (imageEncodingError ()) |> ignore
                JsHeap.undefined()
            let options = JsHeap.newObject()
            JsHeap.set options (JsHeap.nameLiteral "once") (JsHeap.bool true) |> ignore
            let addEventListener = JsHeap.get thisArg (JsHeap.nameLiteral "addEventListener")
            JsHeap.call3 addEventListener thisArg (JsHeap.stringLiteral "load")
                (JsHeap.functionValue onLoad (JsHeap.nameLiteral "HTMLImageElement.decode.load")) options |> ignore
            JsHeap.call3 addEventListener thisArg (JsHeap.stringLiteral "error")
                (JsHeap.functionValue onError (JsHeap.nameLiteral "HTMLImageElement.decode.error")) options |> ignore
            JsHeap.get resolvers (JsHeap.nameLiteral "promise")
        else
            let ctor, rejectFn = promiseMethod (JsHeap.nameLiteral "reject")
            JsHeap.call1 rejectFn ctor (imageEncodingError ())
    JsObjectDef.ofValue<ThinHTMLElementBrand> protoImage
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "complete") (JsHeap.functionValue imageComplete (JsHeap.nameLiteral "HTMLImageElement.complete.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "naturalWidth") (JsHeap.functionValue imageNaturalWidth (JsHeap.nameLiteral "HTMLImageElement.naturalWidth.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "naturalHeight") (JsHeap.functionValue imageNaturalHeight (JsHeap.nameLiteral "HTMLImageElement.naturalHeight.get")) true true
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "decode") (JsHeap.nameLiteral "HTMLImageElement.decode") imageDecode
    |> JsObjectDef.value
    |> ignore
    let currentSrc = JsHeap.get vmOperations (JsHeap.nameLiteral "imageCurrentSrc")
    let imageCurrentSrc (thisArg: JsHeap.Value) = JsHeap.call1 currentSrc vmOperations thisArg
    JsObjectDef.ofValue<ThinHTMLElementBrand> protoImage
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "currentSrc") (JsHeap.functionValue imageCurrentSrc (JsHeap.nameLiteral "HTMLImageElement.currentSrc.get")) true true
    |> JsObjectDef.value
    |> ignore
    publishInterface (JsHeap.nameLiteral "HTMLImageElement") htmlImage
    JsHeap.defineOwnData table (JsHeap.nameLiteral "img") protoImage |> ignore
    let ctorUList (thisArg: JsHeap.Value) = thisArg
    let htmlUList = JsHeap.functionValue ctorUList (JsHeap.nameLiteral "HTMLUListElement")
    let protoUList = linkInterface htmlUList
    publishInterface (JsHeap.nameLiteral "HTMLUListElement") htmlUList
    JsHeap.defineOwnData table (JsHeap.nameLiteral "ul") protoUList |> ignore
    let ctorOList (thisArg: JsHeap.Value) = thisArg
    let htmlOList = JsHeap.functionValue ctorOList (JsHeap.nameLiteral "HTMLOListElement")
    let protoOList = linkInterface htmlOList
    publishInterface (JsHeap.nameLiteral "HTMLOListElement") htmlOList
    JsHeap.defineOwnData table (JsHeap.nameLiteral "ol") protoOList |> ignore
    let ctorHeading (thisArg: JsHeap.Value) = thisArg
    let htmlHeading = JsHeap.functionValue ctorHeading (JsHeap.nameLiteral "HTMLHeadingElement")
    let protoHeading = linkInterface htmlHeading
    publishInterface (JsHeap.nameLiteral "HTMLHeadingElement") htmlHeading
    JsHeap.defineOwnData table (JsHeap.nameLiteral "h1") protoHeading |> ignore
    JsHeap.defineOwnData table (JsHeap.nameLiteral "h2") protoHeading |> ignore
    JsHeap.defineOwnData table (JsHeap.nameLiteral "h3") protoHeading |> ignore
    JsHeap.defineOwnData table (JsHeap.nameLiteral "h4") protoHeading |> ignore
    JsHeap.defineOwnData table (JsHeap.nameLiteral "h5") protoHeading |> ignore
    JsHeap.defineOwnData table (JsHeap.nameLiteral "h6") protoHeading |> ignore
    let ctorButton (thisArg: JsHeap.Value) = thisArg
    let htmlButton = JsHeap.functionValue ctorButton (JsHeap.nameLiteral "HTMLButtonElement")
    let protoButton = linkInterface htmlButton
    publishInterface (JsHeap.nameLiteral "HTMLButtonElement") htmlButton
    JsHeap.defineOwnData table (JsHeap.nameLiteral "button") protoButton |> ignore
    let ctorInput (thisArg: JsHeap.Value) = thisArg
    let htmlInput = JsHeap.functionValue ctorInput (JsHeap.nameLiteral "HTMLInputElement")
    let protoInput = linkInterface htmlInput
    publishInterface (JsHeap.nameLiteral "HTMLInputElement") htmlInput
    JsHeap.defineOwnData table (JsHeap.nameLiteral "input") protoInput |> ignore
    let ctorScript (thisArg: JsHeap.Value) = thisArg
    let htmlScript = JsHeap.functionValue ctorScript (JsHeap.nameLiteral "HTMLScriptElement")
    let protoScript = linkInterface htmlScript
    let hasAttr = JsHeap.get htmlElementProto (JsHeap.nameLiteral "hasAttribute")
    let getAttr = JsHeap.get htmlElementProto (JsHeap.nameLiteral "getAttribute")
    let setAttr = JsHeap.get htmlElementProto (JsHeap.nameLiteral "setAttribute")
    let removeAttr = JsHeap.get htmlElementProto (JsHeap.nameLiteral "removeAttribute")
    let booleanCtor = JsHeap.get globalObj (JsHeap.nameLiteral "Boolean")
    let noModuleGet (thisArg: JsHeap.Value) =
        JsHeap.call1 hasAttr thisArg (JsHeap.stringLiteral "nomodule")
    let noModuleSet (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        if JsHeap.call1 booleanCtor (JsHeap.undefined()) value = JsHeap.bool true then
            JsHeap.call2 setAttr thisArg (JsHeap.stringLiteral "nomodule") (JsHeap.stringLiteral "")
        else JsHeap.call1 removeAttr thisArg (JsHeap.stringLiteral "nomodule")
    JsObjectDef.ofValue<ThinHTMLElementBrand> protoScript
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "noModule")
        (JsHeap.functionValue noModuleGet (JsHeap.nameLiteral "HTMLScriptElement.noModule.get"))
        (JsHeap.functionValue noModuleSet (JsHeap.nameLiteral "HTMLScriptElement.noModule.set")) true true
    |> JsObjectDef.value |> ignore
    publishInterface (JsHeap.nameLiteral "HTMLScriptElement") htmlScript
    JsHeap.defineOwnData table (JsHeap.nameLiteral "script") protoScript |> ignore
    let ctorLink (thisArg: JsHeap.Value) = thisArg
    let htmlLink = JsHeap.functionValue ctorLink (JsHeap.nameLiteral "HTMLLinkElement")
    let protoLink = linkInterface htmlLink
    let resolveUrl = JsHeap.get vmOperations (JsHeap.nameLiteral "resolveUrl")
    let linkHrefGet (thisArg: JsHeap.Value) =
        let raw = JsHeap.call1 getAttr thisArg (JsHeap.stringLiteral "href")
        if raw = JsHeap.null_() then JsHeap.stringLiteral ""
        else JsHeap.call1 resolveUrl vmOperations raw
    let linkHrefSet (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        JsHeap.call2 setAttr thisArg (JsHeap.stringLiteral "href") value
    JsObjectDef.ofValue<ThinHTMLElementBrand> protoLink
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "href")
        (JsHeap.functionValue linkHrefGet (JsHeap.nameLiteral "HTMLLinkElement.href.get"))
        (JsHeap.functionValue linkHrefSet (JsHeap.nameLiteral "HTMLLinkElement.href.set")) true true
    |> JsObjectDef.value |> ignore
    publishInterface (JsHeap.nameLiteral "HTMLLinkElement") htmlLink
    JsHeap.defineOwnData table (JsHeap.nameLiteral "link") protoLink |> ignore
    let ctorStyle (thisArg: JsHeap.Value) = thisArg
    let htmlStyle = JsHeap.functionValue ctorStyle (JsHeap.nameLiteral "HTMLStyleElement")
    let protoStyle = linkInterface htmlStyle
    publishInterface (JsHeap.nameLiteral "HTMLStyleElement") htmlStyle
    JsHeap.defineOwnData table (JsHeap.nameLiteral "style") protoStyle |> ignore
    let ctorMeta (thisArg: JsHeap.Value) = thisArg
    let htmlMeta = JsHeap.functionValue ctorMeta (JsHeap.nameLiteral "HTMLMetaElement")
    let protoMeta = linkInterface htmlMeta
    let metaContentGet (thisArg: JsHeap.Value) =
        let value = JsHeap.call1 getAttr thisArg (JsHeap.stringLiteral "content")
        if value = JsHeap.null_() then JsHeap.stringLiteral "" else value
    let metaContentSet (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        JsHeap.call2 setAttr thisArg (JsHeap.stringLiteral "content") value
    JsObjectDef.ofValue<ThinHTMLElementBrand> protoMeta
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "content")
        (JsHeap.functionValue metaContentGet (JsHeap.nameLiteral "HTMLMetaElement.content.get"))
        (JsHeap.functionValue metaContentSet (JsHeap.nameLiteral "HTMLMetaElement.content.set")) true true
    |> JsObjectDef.value |> ignore
    publishInterface (JsHeap.nameLiteral "HTMLMetaElement") htmlMeta
    JsHeap.defineOwnData table (JsHeap.nameLiteral "meta") protoMeta |> ignore
    let ctorHead (thisArg: JsHeap.Value) = thisArg
    let htmlHead = JsHeap.functionValue ctorHead (JsHeap.nameLiteral "HTMLHeadElement")
    let protoHead = linkInterface htmlHead
    publishInterface (JsHeap.nameLiteral "HTMLHeadElement") htmlHead
    JsHeap.defineOwnData table (JsHeap.nameLiteral "head") protoHead |> ignore
    let ctorBody (thisArg: JsHeap.Value) = thisArg
    let htmlBody = JsHeap.functionValue ctorBody (JsHeap.nameLiteral "HTMLBodyElement")
    let protoBody = linkInterface htmlBody
    publishInterface (JsHeap.nameLiteral "HTMLBodyElement") htmlBody
    JsHeap.defineOwnData table (JsHeap.nameLiteral "body") protoBody |> ignore
    let ctorHtml (thisArg: JsHeap.Value) = thisArg
    let htmlHtml = JsHeap.functionValue ctorHtml (JsHeap.nameLiteral "HTMLHtmlElement")
    let protoHtml = linkInterface htmlHtml
    publishInterface (JsHeap.nameLiteral "HTMLHtmlElement") htmlHtml
    JsHeap.defineOwnData table (JsHeap.nameLiteral "html") protoHtml |> ignore
    let ctorIFrame (thisArg: JsHeap.Value) = thisArg
    let htmlIFrame = JsHeap.functionValue ctorIFrame (JsHeap.nameLiteral "HTMLIFrameElement")
    let protoIFrame = linkInterface htmlIFrame
    publishInterface (JsHeap.nameLiteral "HTMLIFrameElement") htmlIFrame
    JsHeap.defineOwnData table (JsHeap.nameLiteral "iframe") protoIFrame |> ignore
    let ctorForm (thisArg: JsHeap.Value) = thisArg
    let htmlForm = JsHeap.functionValue ctorForm (JsHeap.nameLiteral "HTMLFormElement")
    let protoForm = linkInterface htmlForm
    publishInterface (JsHeap.nameLiteral "HTMLFormElement") htmlForm
    JsHeap.defineOwnData table (JsHeap.nameLiteral "form") protoForm |> ignore
    let ctorLabel (thisArg: JsHeap.Value) = thisArg
    let htmlLabel = JsHeap.functionValue ctorLabel (JsHeap.nameLiteral "HTMLLabelElement")
    let protoLabel = linkInterface htmlLabel
    publishInterface (JsHeap.nameLiteral "HTMLLabelElement") htmlLabel
    JsHeap.defineOwnData table (JsHeap.nameLiteral "label") protoLabel |> ignore
    let ctorSelect (thisArg: JsHeap.Value) = thisArg
    let htmlSelect = JsHeap.functionValue ctorSelect (JsHeap.nameLiteral "HTMLSelectElement")
    let protoSelect = linkInterface htmlSelect
    publishInterface (JsHeap.nameLiteral "HTMLSelectElement") htmlSelect
    JsHeap.defineOwnData table (JsHeap.nameLiteral "select") protoSelect |> ignore
    let ctorOption (thisArg: JsHeap.Value) = thisArg
    let htmlOption = JsHeap.functionValue ctorOption (JsHeap.nameLiteral "HTMLOptionElement")
    let protoOption = linkInterface htmlOption
    publishInterface (JsHeap.nameLiteral "HTMLOptionElement") htmlOption
    JsHeap.defineOwnData table (JsHeap.nameLiteral "option") protoOption |> ignore
    let ctorTextArea (thisArg: JsHeap.Value) = thisArg
    let htmlTextArea = JsHeap.functionValue ctorTextArea (JsHeap.nameLiteral "HTMLTextAreaElement")
    let protoTextArea = linkInterface htmlTextArea
    publishInterface (JsHeap.nameLiteral "HTMLTextAreaElement") htmlTextArea
    JsHeap.defineOwnData table (JsHeap.nameLiteral "textarea") protoTextArea |> ignore
    let ctorTable (thisArg: JsHeap.Value) = thisArg
    let htmlTable = JsHeap.functionValue ctorTable (JsHeap.nameLiteral "HTMLTableElement")
    let protoTable = linkInterface htmlTable
    publishInterface (JsHeap.nameLiteral "HTMLTableElement") htmlTable
    JsHeap.defineOwnData table (JsHeap.nameLiteral "table") protoTable |> ignore
    let ctorTableRow (thisArg: JsHeap.Value) = thisArg
    let htmlTableRow = JsHeap.functionValue ctorTableRow (JsHeap.nameLiteral "HTMLTableRowElement")
    let protoTableRow = linkInterface htmlTableRow
    publishInterface (JsHeap.nameLiteral "HTMLTableRowElement") htmlTableRow
    JsHeap.defineOwnData table (JsHeap.nameLiteral "tr") protoTableRow |> ignore
    let ctorTableCell (thisArg: JsHeap.Value) = thisArg
    let htmlTableCell = JsHeap.functionValue ctorTableCell (JsHeap.nameLiteral "HTMLTableCellElement")
    let protoTableCell = linkInterface htmlTableCell
    publishInterface (JsHeap.nameLiteral "HTMLTableCellElement") htmlTableCell
    JsHeap.defineOwnData table (JsHeap.nameLiteral "td") protoTableCell |> ignore
    JsHeap.defineOwnData table (JsHeap.nameLiteral "th") protoTableCell |> ignore
    let ctorPre (thisArg: JsHeap.Value) = thisArg
    let htmlPre = JsHeap.functionValue ctorPre (JsHeap.nameLiteral "HTMLPreElement")
    let protoPre = linkInterface htmlPre
    publishInterface (JsHeap.nameLiteral "HTMLPreElement") htmlPre
    JsHeap.defineOwnData table (JsHeap.nameLiteral "pre") protoPre |> ignore
    let ctorHR (thisArg: JsHeap.Value) = thisArg
    let htmlHR = JsHeap.functionValue ctorHR (JsHeap.nameLiteral "HTMLHRElement")
    let protoHR = linkInterface htmlHR
    publishInterface (JsHeap.nameLiteral "HTMLHRElement") htmlHR
    JsHeap.defineOwnData table (JsHeap.nameLiteral "hr") protoHR |> ignore
    let ctorBR (thisArg: JsHeap.Value) = thisArg
    let htmlBR = JsHeap.functionValue ctorBR (JsHeap.nameLiteral "HTMLBRElement")
    let protoBR = linkInterface htmlBR
    publishInterface (JsHeap.nameLiteral "HTMLBRElement") htmlBR
    JsHeap.defineOwnData table (JsHeap.nameLiteral "br") protoBR |> ignore
    let ctorQuote (thisArg: JsHeap.Value) = thisArg
    let htmlQuote = JsHeap.functionValue ctorQuote (JsHeap.nameLiteral "HTMLQuoteElement")
    let protoQuote = linkInterface htmlQuote
    publishInterface (JsHeap.nameLiteral "HTMLQuoteElement") htmlQuote
    JsHeap.defineOwnData table (JsHeap.nameLiteral "q") protoQuote |> ignore
    JsHeap.defineOwnData table (JsHeap.nameLiteral "blockquote") protoQuote |> ignore
    let ctorSource (thisArg: JsHeap.Value) = thisArg
    let htmlSource = JsHeap.functionValue ctorSource (JsHeap.nameLiteral "HTMLSourceElement")
    let protoSource = linkInterface htmlSource
    publishInterface (JsHeap.nameLiteral "HTMLSourceElement") htmlSource
    JsHeap.defineOwnData table (JsHeap.nameLiteral "source") protoSource |> ignore
    let ctorCanvas (thisArg: JsHeap.Value) = thisArg
    let htmlCanvas = JsHeap.functionValue ctorCanvas (JsHeap.nameLiteral "HTMLCanvasElement")
    let protoCanvas = linkInterface htmlCanvas
    publishInterface (JsHeap.nameLiteral "HTMLCanvasElement") htmlCanvas
    JsHeap.defineOwnData table (JsHeap.nameLiteral "canvas") protoCanvas |> ignore
    let ctorTemplate (thisArg: JsHeap.Value) = thisArg
    let htmlTemplate = JsHeap.functionValue ctorTemplate (JsHeap.nameLiteral "HTMLTemplateElement")
    let protoTemplate = linkInterface htmlTemplate
    let templateContent = JsHeap.get vmOperations (JsHeap.nameLiteral "templateContent")
    let templateContentGet (thisArg: JsHeap.Value) = JsHeap.call1 templateContent vmOperations thisArg
    JsObjectDef.ofValue<ThinHTMLElementBrand> protoTemplate
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "content")
        (JsHeap.functionValue templateContentGet (JsHeap.nameLiteral "HTMLTemplateElement.content.get")) true true
    |> JsObjectDef.value |> ignore
    publishInterface (JsHeap.nameLiteral "HTMLTemplateElement") htmlTemplate
    JsHeap.defineOwnData table (JsHeap.nameLiteral "template") protoTemplate |> ignore
    // Interfaces with no members of their own here yet: `instanceof`, `extends` and the
    // prototype by tag (reddit extends HTMLDataElement).
    let ctorData (thisArg: JsHeap.Value) = thisArg
    let htmlData = JsHeap.functionValue ctorData (JsHeap.nameLiteral "HTMLDataElement")
    let protoData = linkInterface htmlData
    publishInterface (JsHeap.nameLiteral "HTMLDataElement") htmlData
    JsHeap.defineOwnData table (JsHeap.nameLiteral "data") protoData |> ignore
    let ctorTime (thisArg: JsHeap.Value) = thisArg
    let htmlTime = JsHeap.functionValue ctorTime (JsHeap.nameLiteral "HTMLTimeElement")
    let protoTime = linkInterface htmlTime
    publishInterface (JsHeap.nameLiteral "HTMLTimeElement") htmlTime
    JsHeap.defineOwnData table (JsHeap.nameLiteral "time") protoTime |> ignore
    let ctorSlot (thisArg: JsHeap.Value) = thisArg
    let htmlSlot = JsHeap.functionValue ctorSlot (JsHeap.nameLiteral "HTMLSlotElement")
    let protoSlot = linkInterface htmlSlot
    publishInterface (JsHeap.nameLiteral "HTMLSlotElement") htmlSlot
    JsHeap.defineOwnData table (JsHeap.nameLiteral "slot") protoSlot |> ignore
    let ctorDialog (thisArg: JsHeap.Value) = thisArg
    let htmlDialog = JsHeap.functionValue ctorDialog (JsHeap.nameLiteral "HTMLDialogElement")
    let protoDialog = linkInterface htmlDialog
    publishInterface (JsHeap.nameLiteral "HTMLDialogElement") htmlDialog
    JsHeap.defineOwnData table (JsHeap.nameLiteral "dialog") protoDialog |> ignore
    let ctorDetails (thisArg: JsHeap.Value) = thisArg
    let htmlDetails = JsHeap.functionValue ctorDetails (JsHeap.nameLiteral "HTMLDetailsElement")
    let protoDetails = linkInterface htmlDetails
    publishInterface (JsHeap.nameLiteral "HTMLDetailsElement") htmlDetails
    JsHeap.defineOwnData table (JsHeap.nameLiteral "details") protoDetails |> ignore
    let ctorTableSection (thisArg: JsHeap.Value) = thisArg
    let htmlTableSection = JsHeap.functionValue ctorTableSection (JsHeap.nameLiteral "HTMLTableSectionElement")
    let protoTableSection = linkInterface htmlTableSection
    publishInterface (JsHeap.nameLiteral "HTMLTableSectionElement") htmlTableSection
    JsHeap.defineOwnData table (JsHeap.nameLiteral "thead") protoTableSection |> ignore
    JsHeap.defineOwnData table (JsHeap.nameLiteral "tbody") protoTableSection |> ignore
    JsHeap.defineOwnData table (JsHeap.nameLiteral "tfoot") protoTableSection |> ignore
    let ctorTableCaption (thisArg: JsHeap.Value) = thisArg
    let htmlTableCaption = JsHeap.functionValue ctorTableCaption (JsHeap.nameLiteral "HTMLTableCaptionElement")
    let protoTableCaption = linkInterface htmlTableCaption
    publishInterface (JsHeap.nameLiteral "HTMLTableCaptionElement") htmlTableCaption
    JsHeap.defineOwnData table (JsHeap.nameLiteral "caption") protoTableCaption |> ignore
    let ctorTableCol (thisArg: JsHeap.Value) = thisArg
    let htmlTableCol = JsHeap.functionValue ctorTableCol (JsHeap.nameLiteral "HTMLTableColElement")
    let protoTableCol = linkInterface htmlTableCol
    publishInterface (JsHeap.nameLiteral "HTMLTableColElement") htmlTableCol
    JsHeap.defineOwnData table (JsHeap.nameLiteral "col") protoTableCol |> ignore
    JsHeap.defineOwnData table (JsHeap.nameLiteral "colgroup") protoTableCol |> ignore
    let ctorFieldSet (thisArg: JsHeap.Value) = thisArg
    let htmlFieldSet = JsHeap.functionValue ctorFieldSet (JsHeap.nameLiteral "HTMLFieldSetElement")
    let protoFieldSet = linkInterface htmlFieldSet
    publishInterface (JsHeap.nameLiteral "HTMLFieldSetElement") htmlFieldSet
    JsHeap.defineOwnData table (JsHeap.nameLiteral "fieldset") protoFieldSet |> ignore
    let ctorLegend (thisArg: JsHeap.Value) = thisArg
    let htmlLegend = JsHeap.functionValue ctorLegend (JsHeap.nameLiteral "HTMLLegendElement")
    let protoLegend = linkInterface htmlLegend
    publishInterface (JsHeap.nameLiteral "HTMLLegendElement") htmlLegend
    JsHeap.defineOwnData table (JsHeap.nameLiteral "legend") protoLegend |> ignore
    let ctorOutput (thisArg: JsHeap.Value) = thisArg
    let htmlOutput = JsHeap.functionValue ctorOutput (JsHeap.nameLiteral "HTMLOutputElement")
    let protoOutput = linkInterface htmlOutput
    publishInterface (JsHeap.nameLiteral "HTMLOutputElement") htmlOutput
    JsHeap.defineOwnData table (JsHeap.nameLiteral "output") protoOutput |> ignore
    let ctorProgress (thisArg: JsHeap.Value) = thisArg
    let htmlProgress = JsHeap.functionValue ctorProgress (JsHeap.nameLiteral "HTMLProgressElement")
    let protoProgress = linkInterface htmlProgress
    publishInterface (JsHeap.nameLiteral "HTMLProgressElement") htmlProgress
    JsHeap.defineOwnData table (JsHeap.nameLiteral "progress") protoProgress |> ignore
    let ctorMeter (thisArg: JsHeap.Value) = thisArg
    let htmlMeter = JsHeap.functionValue ctorMeter (JsHeap.nameLiteral "HTMLMeterElement")
    let protoMeter = linkInterface htmlMeter
    publishInterface (JsHeap.nameLiteral "HTMLMeterElement") htmlMeter
    JsHeap.defineOwnData table (JsHeap.nameLiteral "meter") protoMeter |> ignore
    let ctorMap (thisArg: JsHeap.Value) = thisArg
    let htmlMap = JsHeap.functionValue ctorMap (JsHeap.nameLiteral "HTMLMapElement")
    let protoMap = linkInterface htmlMap
    publishInterface (JsHeap.nameLiteral "HTMLMapElement") htmlMap
    JsHeap.defineOwnData table (JsHeap.nameLiteral "map") protoMap |> ignore
    let ctorArea (thisArg: JsHeap.Value) = thisArg
    let htmlArea = JsHeap.functionValue ctorArea (JsHeap.nameLiteral "HTMLAreaElement")
    let protoArea = linkInterface htmlArea
    publishInterface (JsHeap.nameLiteral "HTMLAreaElement") htmlArea
    JsHeap.defineOwnData table (JsHeap.nameLiteral "area") protoArea |> ignore
    let ctorObject (thisArg: JsHeap.Value) = thisArg
    let htmlObject = JsHeap.functionValue ctorObject (JsHeap.nameLiteral "HTMLObjectElement")
    let protoObject = linkInterface htmlObject
    publishInterface (JsHeap.nameLiteral "HTMLObjectElement") htmlObject
    JsHeap.defineOwnData table (JsHeap.nameLiteral "object") protoObject |> ignore
    let ctorEmbed (thisArg: JsHeap.Value) = thisArg
    let htmlEmbed = JsHeap.functionValue ctorEmbed (JsHeap.nameLiteral "HTMLEmbedElement")
    let protoEmbed = linkInterface htmlEmbed
    publishInterface (JsHeap.nameLiteral "HTMLEmbedElement") htmlEmbed
    JsHeap.defineOwnData table (JsHeap.nameLiteral "embed") protoEmbed |> ignore
    let ctorPicture (thisArg: JsHeap.Value) = thisArg
    let htmlPicture = JsHeap.functionValue ctorPicture (JsHeap.nameLiteral "HTMLPictureElement")
    let protoPicture = linkInterface htmlPicture
    publishInterface (JsHeap.nameLiteral "HTMLPictureElement") htmlPicture
    JsHeap.defineOwnData table (JsHeap.nameLiteral "picture") protoPicture |> ignore
    let ctorTrack (thisArg: JsHeap.Value) = thisArg
    let htmlTrack = JsHeap.functionValue ctorTrack (JsHeap.nameLiteral "HTMLTrackElement")
    let protoTrack = linkInterface htmlTrack
    let eventTargetProto = JsHeap.get (JsHeap.get globalObj (JsHeap.nameLiteral "EventTarget")) (JsHeap.nameLiteral "prototype")
    let trackCueAdd (thisArg: JsHeap.Value) (cue: JsHeap.Value) =
        let cues = JsHeap.get thisArg (JsHeap.nameLiteral "cues")
        if JsHeap.kind cues = JsHeap.ValueKind.array then
            JsHeap.arrayPush cues cue |> ignore
        JsHeap.undefined()
    let trackCueRemove (thisArg: JsHeap.Value) (cue: JsHeap.Value) =
        let cues = JsHeap.get thisArg (JsHeap.nameLiteral "cues")
        if JsHeap.kind cues = JsHeap.ValueKind.array then
            let filtered = JsHeap.newArray 0L
            let n = JsHeap.arrayLength cues
            let mutable i = 0L
            while i < n do
                let item = JsHeap.arrayGet cues i
                if JsHeap.kind (JsHeap.strictEquals item cue) <> JsHeap.ValueKind.true_ then
                    JsHeap.arrayPush filtered item |> ignore
                i <- i + 1L
            JsHeap.set thisArg (JsHeap.nameLiteral "cues") filtered |> ignore
        JsHeap.undefined()
    let trackGetter (thisArg: JsHeap.Value) =
        let existing = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.mediaTextTracks
        let kExisting = JsHeap.kind existing
        if kExisting <> JsHeap.ValueKind.undefined && kExisting <> JsHeap.ValueKind.null_ then
            existing
        else
            let rawKind = JsHeap.call1 getAttr thisArg (JsHeap.stringLiteral "kind")
            let kindVal =
                if JsHeap.kind rawKind = JsHeap.ValueKind.string && JsHeap.stringLength rawKind > 0L then rawKind
                else JsHeap.stringLiteral "subtitles"
            let rawLabel = JsHeap.call1 getAttr thisArg (JsHeap.stringLiteral "label")
            let labelVal = if JsHeap.kind rawLabel = JsHeap.ValueKind.string then rawLabel else JsHeap.stringLiteral ""
            let rawLang = JsHeap.call1 getAttr thisArg (JsHeap.stringLiteral "srclang")
            let langVal = if JsHeap.kind rawLang = JsHeap.ValueKind.string then rawLang else JsHeap.stringLiteral ""
            let rawId = JsHeap.call1 getAttr thisArg (JsHeap.stringLiteral "id")
            let idVal = if JsHeap.kind rawId = JsHeap.ValueKind.string then rawId else JsHeap.stringLiteral ""
            let rawDefault = JsHeap.call1 getAttr thisArg (JsHeap.stringLiteral "default")
            let modeVal =
                if JsHeap.kind rawDefault <> JsHeap.ValueKind.null_ && JsHeap.kind rawDefault <> JsHeap.ValueKind.undefined then
                    JsHeap.stringLiteral "showing"
                else JsHeap.stringLiteral "disabled"
            let track =
                JsObjectDef.ofValue<ThinHTMLElementBrand> (JsHeap.newObjectWithPrototype eventTargetProto)
                |> JsObjectDef.defineData (JsHeap.nameLiteral "kind") kindVal
                |> JsObjectDef.defineData (JsHeap.nameLiteral "label") labelVal
                |> JsObjectDef.defineData (JsHeap.nameLiteral "language") langVal
                |> JsObjectDef.defineData (JsHeap.nameLiteral "id") idVal
                |> JsObjectDef.defineData (JsHeap.nameLiteral "mode") modeVal
                |> JsObjectDef.defineData (JsHeap.nameLiteral "cues") (JsHeap.newArray 0L)
                |> JsObjectDef.defineData (JsHeap.nameLiteral "activeCues") (JsHeap.newArray 0L)
                |> JsObjectDef.defineData (JsHeap.nameLiteral "oncuechange") (JsHeap.null_())
                |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "addCue") (JsHeap.nameLiteral "TextTrack.addCue") trackCueAdd
                |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "removeCue") (JsHeap.nameLiteral "TextTrack.removeCue") trackCueRemove
                |> JsObjectDef.value
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.mediaTextTracks track |> ignore
            track
    let trackReadyStateGet (_thisArg: JsHeap.Value) = JsHeap.int 0L
    let trackDefaultGet (thisArg: JsHeap.Value) =
        let v = JsHeap.call1 getAttr thisArg (JsHeap.stringLiteral "default")
        JsHeap.bool (JsHeap.kind v <> JsHeap.ValueKind.null_ && JsHeap.kind v <> JsHeap.ValueKind.undefined)
    let trackDefaultSet (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        if JsHeap.call1 booleanCtor (JsHeap.undefined()) value = JsHeap.bool true then
            JsHeap.call2 setAttr thisArg (JsHeap.stringLiteral "default") (JsHeap.stringLiteral "")
        else
            JsHeap.call1 removeAttr thisArg (JsHeap.stringLiteral "default")
    let trackKindGet (thisArg: JsHeap.Value) =
        let v = JsHeap.call1 getAttr thisArg (JsHeap.stringLiteral "kind")
        if JsHeap.kind v = JsHeap.ValueKind.string then v else JsHeap.stringLiteral ""
    let trackKindSet (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        JsHeap.call2 setAttr thisArg (JsHeap.stringLiteral "kind") value
    let trackLabelGet (thisArg: JsHeap.Value) =
        let v = JsHeap.call1 getAttr thisArg (JsHeap.stringLiteral "label")
        if JsHeap.kind v = JsHeap.ValueKind.string then v else JsHeap.stringLiteral ""
    let trackLabelSet (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        JsHeap.call2 setAttr thisArg (JsHeap.stringLiteral "label") value
    let trackSrclangGet (thisArg: JsHeap.Value) =
        let v = JsHeap.call1 getAttr thisArg (JsHeap.stringLiteral "srclang")
        if JsHeap.kind v = JsHeap.ValueKind.string then v else JsHeap.stringLiteral ""
    let trackSrclangSet (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        JsHeap.call2 setAttr thisArg (JsHeap.stringLiteral "srclang") value
    JsObjectDef.ofValue<ThinHTMLElementBrand> protoTrack
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "track")
        (JsHeap.functionValue trackGetter (JsHeap.nameLiteral "HTMLTrackElement.track.get"))
        true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "readyState")
        (JsHeap.functionValue trackReadyStateGet (JsHeap.nameLiteral "HTMLTrackElement.readyState.get"))
        true true
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "default")
        (JsHeap.functionValue trackDefaultGet (JsHeap.nameLiteral "HTMLTrackElement.default.get"))
        (JsHeap.functionValue trackDefaultSet (JsHeap.nameLiteral "HTMLTrackElement.default.set"))
        true true
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "kind")
        (JsHeap.functionValue trackKindGet (JsHeap.nameLiteral "HTMLTrackElement.kind.get"))
        (JsHeap.functionValue trackKindSet (JsHeap.nameLiteral "HTMLTrackElement.kind.set"))
        true true
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "label")
        (JsHeap.functionValue trackLabelGet (JsHeap.nameLiteral "HTMLTrackElement.label.get"))
        (JsHeap.functionValue trackLabelSet (JsHeap.nameLiteral "HTMLTrackElement.label.set"))
        true true
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "srclang")
        (JsHeap.functionValue trackSrclangGet (JsHeap.nameLiteral "HTMLTrackElement.srclang.get"))
        (JsHeap.functionValue trackSrclangSet (JsHeap.nameLiteral "HTMLTrackElement.srclang.set"))
        true true
    |> JsObjectDef.value |> ignore
    publishInterface (JsHeap.nameLiteral "HTMLTrackElement") htmlTrack
    JsHeap.defineOwnData table (JsHeap.nameLiteral "track") protoTrack |> ignore
    let ctorMenu (thisArg: JsHeap.Value) = thisArg
    let htmlMenu = JsHeap.functionValue ctorMenu (JsHeap.nameLiteral "HTMLMenuElement")
    let protoMenu = linkInterface htmlMenu
    publishInterface (JsHeap.nameLiteral "HTMLMenuElement") htmlMenu
    JsHeap.defineOwnData table (JsHeap.nameLiteral "menu") protoMenu |> ignore
    let ctorDList (thisArg: JsHeap.Value) = thisArg
    let htmlDList = JsHeap.functionValue ctorDList (JsHeap.nameLiteral "HTMLDListElement")
    let protoDList = linkInterface htmlDList
    publishInterface (JsHeap.nameLiteral "HTMLDListElement") htmlDList
    JsHeap.defineOwnData table (JsHeap.nameLiteral "dl") protoDList |> ignore
    let ctorMod (thisArg: JsHeap.Value) = thisArg
    let htmlMod = JsHeap.functionValue ctorMod (JsHeap.nameLiteral "HTMLModElement")
    let protoMod = linkInterface htmlMod
    publishInterface (JsHeap.nameLiteral "HTMLModElement") htmlMod
    JsHeap.defineOwnData table (JsHeap.nameLiteral "ins") protoMod |> ignore
    JsHeap.defineOwnData table (JsHeap.nameLiteral "del") protoMod |> ignore
    let ctorTitle (thisArg: JsHeap.Value) = thisArg
    let htmlTitle = JsHeap.functionValue ctorTitle (JsHeap.nameLiteral "HTMLTitleElement")
    let protoTitle = linkInterface htmlTitle
    publishInterface (JsHeap.nameLiteral "HTMLTitleElement") htmlTitle
    JsHeap.defineOwnData table (JsHeap.nameLiteral "title") protoTitle |> ignore
    let ctorBase (thisArg: JsHeap.Value) = thisArg
    let htmlBase = JsHeap.functionValue ctorBase (JsHeap.nameLiteral "HTMLBaseElement")
    let protoBase = linkInterface htmlBase
    publishInterface (JsHeap.nameLiteral "HTMLBaseElement") htmlBase
    JsHeap.defineOwnData table (JsHeap.nameLiteral "base") protoBase |> ignore
    let ctorOptGroup (thisArg: JsHeap.Value) = thisArg
    let htmlOptGroup = JsHeap.functionValue ctorOptGroup (JsHeap.nameLiteral "HTMLOptGroupElement")
    let protoOptGroup = linkInterface htmlOptGroup
    publishInterface (JsHeap.nameLiteral "HTMLOptGroupElement") htmlOptGroup
    JsHeap.defineOwnData table (JsHeap.nameLiteral "optgroup") protoOptGroup |> ignore
    let ctorDataList (thisArg: JsHeap.Value) = thisArg
    let htmlDataList = JsHeap.functionValue ctorDataList (JsHeap.nameLiteral "HTMLDataListElement")
    let protoDataList = linkInterface htmlDataList
    publishInterface (JsHeap.nameLiteral "HTMLDataListElement") htmlDataList
    JsHeap.defineOwnData table (JsHeap.nameLiteral "datalist") protoDataList |> ignore
    let ctorParam (thisArg: JsHeap.Value) = thisArg
    let htmlParam = JsHeap.functionValue ctorParam (JsHeap.nameLiteral "HTMLParamElement")
    let protoParam = linkInterface htmlParam
    publishInterface (JsHeap.nameLiteral "HTMLParamElement") htmlParam
    JsHeap.defineOwnData table (JsHeap.nameLiteral "param") protoParam |> ignore
    let ctorDirectory (thisArg: JsHeap.Value) = thisArg
    let htmlDirectory = JsHeap.functionValue ctorDirectory (JsHeap.nameLiteral "HTMLDirectoryElement")
    let protoDirectory = linkInterface htmlDirectory
    publishInterface (JsHeap.nameLiteral "HTMLDirectoryElement") htmlDirectory
    JsHeap.defineOwnData table (JsHeap.nameLiteral "dir") protoDirectory |> ignore
    let ctorFont (thisArg: JsHeap.Value) = thisArg
    let htmlFont = JsHeap.functionValue ctorFont (JsHeap.nameLiteral "HTMLFontElement")
    let protoFont = linkInterface htmlFont
    publishInterface (JsHeap.nameLiteral "HTMLFontElement") htmlFont
    JsHeap.defineOwnData table (JsHeap.nameLiteral "font") protoFont |> ignore
    let ctorFrame (thisArg: JsHeap.Value) = thisArg
    let htmlFrame = JsHeap.functionValue ctorFrame (JsHeap.nameLiteral "HTMLFrameElement")
    let protoFrame = linkInterface htmlFrame
    publishInterface (JsHeap.nameLiteral "HTMLFrameElement") htmlFrame
    JsHeap.defineOwnData table (JsHeap.nameLiteral "frame") protoFrame |> ignore
    let ctorFrameSet (thisArg: JsHeap.Value) = thisArg
    let htmlFrameSet = JsHeap.functionValue ctorFrameSet (JsHeap.nameLiteral "HTMLFrameSetElement")
    let protoFrameSet = linkInterface htmlFrameSet
    publishInterface (JsHeap.nameLiteral "HTMLFrameSetElement") htmlFrameSet
    JsHeap.defineOwnData table (JsHeap.nameLiteral "frameset") protoFrameSet |> ignore
    publishInterface (JsHeap.nameLiteral "Image") htmlImage
    JsHeap.setGlobal (JsHeap.nameLiteral "__browserElementPrototypes") table |> ignore
    JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "__browserElementPrototypes") table |> ignore
    JsHeap.undefined ()
@>
