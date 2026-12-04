/// One QuoteLang browser DOM surface with two primitive providers.
///
/// The VM provider operates on the same traced JavaScript node objects that
/// typed F# reads and mutates. The managed development provider still uses the
/// legacy DOM command ring and handle-backed weak wrapper table. Prototype,
/// event, custom-element, CSSOM and observer behavior is shared by both paths.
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
module DomRing = Js.QuoteLang.DomRing
module Layout = Js.QuoteLang.DomRingLayout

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
type ThinLocationBrand = ThinLocationBrand
type ThinHistoryBrand = ThinHistoryBrand
type ThinScreenBrand = ThinScreenBrand
type ThinNavigatorBrand = ThinNavigatorBrand
type ThinMediaCapabilitiesBrand = ThinMediaCapabilitiesBrand
type ThinBatteryManagerBrand = ThinBatteryManagerBrand
type ThinUserActivationBrand = ThinUserActivationBrand
type ThinStorageBrand = ThinStorageBrand
type ThinCacheStorageBrand = ThinCacheStorageBrand
type ThinCacheBrand = ThinCacheBrand
type ThinCryptoBrand = ThinCryptoBrand
type ThinTrustedTypesBrand = ThinTrustedTypesBrand
type ThinTrustedTypePolicyBrand = ThinTrustedTypePolicyBrand
type ThinMediaQueryListBrand = ThinMediaQueryListBrand
type ThinFontFaceSetBrand = ThinFontFaceSetBrand
type ThinYtcsiBrand = ThinYtcsiBrand
type ThinDOMParserBrand = ThinDOMParserBrand
type ThinImageDataBrand = ThinImageDataBrand

/// The managed and VM installers share one quotation and one high-level DOM
/// surface. Only the primitive provider changes; VM nodes are actual JS objects.
let private domGlobalsQuotation (operationsExpr: Expr<JsHeap.Value>) : Expr<JsHeap.Value> = <@
    let vmOperations = (%operationsExpr)
    let vmMode = JsHeap.bool (JsHeap.kind vmOperations = JsHeap.ValueKind.object)
    let reportDomError (error: JsHeap.Value) =
        let globalObj = JsHeap.globalThis()
        let reporter = JsHeap.get globalObj (JsHeap.nameLiteral "reportError")
        if JsHeap.kind reporter = JsHeap.ValueKind.function_ then
            JsHeap.call1Protected reporter globalObj error |> ignore
            if JsHeap.hasException() then JsHeap.takeException() |> ignore
        else
            let console = JsHeap.get globalObj (JsHeap.nameLiteral "console")
            let errorMethod = JsHeap.get console (JsHeap.nameLiteral "error")
            if JsHeap.kind errorMethod = JsHeap.ValueKind.function_ then
                JsHeap.call1Protected errorMethod console error |> ignore
                if JsHeap.hasException() then JsHeap.takeException() |> ignore
        JsHeap.undefined()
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
        if vmMode = JsHeap.bool true then vmCall1 (JsHeap.nameLiteral "locationComponent") (JsHeap.int part)
        else textFromChain (HostDom.locationComponentChain part)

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

    // id -> wrapper via the native WEAK table (DomRing.weakGet/weakSet): entries
    // hold no strong ref; the minor collector forwards live entries (identity
    // survives moves) and clears dead ones into the drop ring (the GC cleaner).
    let idOf (v: JsHeap.Value) =
        let direct = JsHeap.hiddenGet v JsHeap.HiddenSlot.domNodeId
        if JsHeap.kind direct = JsHeap.ValueKind.number then
            JsHeap.intValue direct
        else
            // Legacy-wrapper interop (e.g. media elements): resolve through the
            // host handle so legacy wrappers can be arguments to thin methods.
            let h = JsHeap.hiddenGet v JsHeap.HiddenSlot.hostHandle
            if JsHeap.kind h = JsHeap.ValueKind.number then
                DomRing.handleToId (JsHeap.intValue h)
            else 0L

    let handleOf (value: JsHeap.Value) =
        let raw = JsHeap.hiddenGet value JsHeap.HiddenSlot.hostHandle
        if JsHeap.kind raw = JsHeap.ValueKind.number then
            HostDom.nodeHandle (JsHeap.intValue raw)
        else
            let nodeId = idOf value
            if nodeId > 0L then
                HostDom.nodeHandle (DomRing.idToHandle nodeId)
            else
                HostDom.nodeHandle 0L

    let wrapId (proto: JsHeap.Value) (id: int64) =
        if id <= 0L then JsHeap.null_()
        else
            let existing = DomRing.weakGet id
            if isObjectLike existing then existing
            else
                let w = JsHeap.newObjectWithPrototype proto
                JsHeap.hiddenSet w JsHeap.HiddenSlot.domNodeId (JsHeap.int id) |> ignore
                DomRing.weakSet id w |> ignore
                w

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
                    if (vmMode = JsHeap.bool true) then vmCall1 (JsHeap.nameLiteral "tagName") element
                    else textFromChain (DomRing.tagName (idOf element))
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

    let attributeValueOrNull (nodeId: int64) (name: JsHeap.Value) =
        if DomRing.hasAttribute nodeId (textChainId name) <> 0L then
            textFromChain (DomRing.getAttribute nodeId (textChainId name))
        else
            JsHeap.null_()
    let attributeValueOrNullNode (node: JsHeap.Value) (name: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then
            let value = vmCall2 (JsHeap.nameLiteral "getAttribute") node name
            if usable value then value else JsHeap.null_()
        else attributeValueOrNull (idOf node) name

    let customElementsHasDefinitions (registry: JsHeap.Value) =
        if isObjectLike registry then
            let hasDefinitions = JsHeap.get registry (JsHeap.nameLiteral "__hasDefinitions")
            isFunction hasDefinitions && JsHeap.call0 hasDefinitions registry = JsHeap.bool true
        else
            false

    let customElementsUpgradeRoot (root: JsHeap.Value) =
        let registry = customElementsRegistry()
        if isObjectLike registry && isObjectLike root then
            let upgrade = JsHeap.get registry (JsHeap.nameLiteral "upgrade")
            if isFunction upgrade then
                JsHeap.call1 upgrade registry root |> ignore
        JsHeap.undefined ()

    let customElementsConnectSubtree (root: JsHeap.Value) =
        let registry = customElementsRegistry()
        if isObjectLike registry && isObjectLike root && customElementsHasDefinitions registry then
            if not (vmMode = JsHeap.bool true) then DomRing.isConnected (idOf root) |> ignore
            let connect = JsHeap.get registry (JsHeap.nameLiteral "__connectSubtree")
            if isFunction connect then
                JsHeap.call1 connect registry root |> ignore
        JsHeap.undefined ()

    let customElementsDisconnectSubtree (root: JsHeap.Value) =
        let registry = customElementsRegistry()
        if isObjectLike registry && isObjectLike root && customElementsHasDefinitions registry then
            let disconnect = JsHeap.get registry (JsHeap.nameLiteral "__disconnectSubtree")
            if isFunction disconnect then
                JsHeap.call1 disconnect registry root |> ignore
        JsHeap.undefined ()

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

    // Wrapping protos: element wrappers sit at the chain head; text under Node.
    // (Binding names kept from the flat-proto era to keep wrap sites unchanged.)
    let elementProto = htmlElementProtoValue
    let textProto = textProtoValue

    let nodeTagLower (nodeId: int64) =
        if nodeId <= 0L then JsHeap.stringLiteral ""
        else lowerText (textFromChain (DomRing.tagName nodeId))

    let isShadowRootId (nodeId: int64) =
        stringValueEquals (nodeTagLower nodeId) (JsHeap.stringLiteral "#shadow-root")

    let isShadowRootWrapper (value: JsHeap.Value) =
        usable (JsHeap.hiddenGet value JsHeap.HiddenSlot.shadowHost)
        || (isObjectLike value
            && (if (vmMode = JsHeap.bool true) then stringValueEquals (vmCall1 (JsHeap.nameLiteral "tagName") value) (JsHeap.stringLiteral "#shadow-root")
                else isShadowRootId (idOf value)))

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
        if (vmMode = JsHeap.bool true) then lowerText (vmCall1 (JsHeap.nameLiteral "tagName") node)
        else nodeTagLower (idOf node)
    let nodeKindValue (node: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then JsHeap.intValue (vmCall1 (JsHeap.nameLiteral "nodeType") node)
        else DomRing.nodeKind (idOf node)

    let timeRangesZero (_thisArg: JsHeap.Value) (_index: JsHeap.Value) =
        JsHeap.int 0L

    let emptyTimeRanges () =
        JsObjectDef.ofValue<ThinTimeRangesBrand> (JsHeap.newObject())
        |> JsObjectDef.defineData (JsHeap.nameLiteral "length") (JsHeap.int 0L)
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "start") (JsHeap.nameLiteral "TimeRanges.start") timeRangesZero
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "end") (JsHeap.nameLiteral "TimeRanges.end") timeRangesZero
        |> JsObjectDef.value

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
            |> JsObjectDef.defineData (JsHeap.nameLiteral "muted") (JsHeap.bool false)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "volume") (JsHeap.int 1L)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "playbackRate") (JsHeap.int 1L)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "defaultPlaybackRate") (JsHeap.int 1L)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "loop") (JsHeap.bool false)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "autoplay") (JsHeap.bool false)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "controls") (JsHeap.bool false)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "preload") (JsHeap.stringLiteral "metadata")
            |> JsObjectDef.defineData (JsHeap.nameLiteral "playsInline") (JsHeap.bool false)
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
            |> JsObjectDef.defineData (JsHeap.nameLiteral "srcObject") (JsHeap.null_())
            |> JsObjectDef.defineData (JsHeap.nameLiteral "disableRemotePlayback") (JsHeap.bool false)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "disablePictureInPicture") (JsHeap.bool false)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "webkitCurrentPlaybackTargetIsWireless") (JsHeap.bool false)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "webkitPresentationMode") (JsHeap.stringLiteral "inline")
            |> JsObjectDef.value
            |> ignore
        element
    let inlineAttributeName (name: JsHeap.Value) =
        let normalized = lowerText name
        JsHeap.stringLength normalized > 2L
        && JsHeap.stringCharCodeAt normalized 0L = 111L
        && JsHeap.stringCharCodeAt normalized 1L = 110L

    let installInlineAttribute (node: JsHeap.Value) (name: JsHeap.Value) (value: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) && inlineAttributeName name then
            let property = lowerText name
            let handler =
                if isUndefinedOrNull value then JsHeap.null_()
                else
                    let body = JsHeap.toString value
                    let source =
                        JsHeap.concat (JsHeap.stringLiteral "(function(event){\n")
                            (JsHeap.concat body (JsHeap.stringLiteral "\n})"))
                    let fn =
                        JsHeap.executeClassicScript (textChainId source) classicSyntaxErrorFactory
                    if JsHeap.hasException() then
                        reportDomError (JsHeap.takeException()) |> ignore
                        JsHeap.null_()
                    else fn
            JsHeap.setByValue node property handler |> ignore
        JsHeap.undefined()
    let inlineAttributeChanged (_table: JsHeap.Value) (node: JsHeap.Value) (name: JsHeap.Value) (value: JsHeap.Value) =
        installInlineAttribute node name value


    let initializeNode (_thisArg: JsHeap.Value) (node: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) && isObjectLike node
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
            if kind = 1L then
                if isHtml && tagNameIsMedia (vmCall1 (JsHeap.nameLiteral "tagName") node) then
                    initMediaElementSurface node |> ignore
                let names = vmCall1 (JsHeap.nameLiteral "attributeNames") node
                let mutable index = 0L
                while index < JsHeap.arrayLength names do
                    let name = JsHeap.arrayGetIndex names index
                    if inlineAttributeName name then
                        installInlineAttribute node name (vmCall2 (JsHeap.nameLiteral "getAttribute") node name) |> ignore
                    index <- index + 1L
        node

    let wrapNodeId (nodeId: int64) =
        if nodeId <= 0L then JsHeap.null_()
        else
            let kind = DomRing.nodeKind nodeId
            if kind = 3L || kind = 8L then
                wrapId textProto nodeId
            elif isShadowRootId nodeId then
                let wrapped = wrapId shadowRootProtoValue nodeId
                if isObjectLike wrapped then JsHeap.setPrototype wrapped shadowRootProtoValue |> ignore
                wrapped
            elif kind = 11L then
                let wrapped = wrapId documentFragmentProtoValue nodeId
                if isObjectLike wrapped then JsHeap.setPrototype wrapped documentFragmentProtoValue |> ignore
                wrapped
            else
                let existing = DomRing.weakGet nodeId
                if isObjectLike existing then existing
                else
                    let tagName = textFromChain (DomRing.tagName nodeId)
                    let wrapped = wrapId (mediaPrototypeForTag tagName) nodeId
                    if tagNameIsMedia tagName then initMediaElementSurface wrapped |> ignore
                    wrapped

    // --- node mutation methods (enqueue-only; no crossing) ---
    let elementAppendChild (thisArg: JsHeap.Value) (child: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then vmCall2 (JsHeap.nameLiteral "appendChild") thisArg child |> ignore
        else DomRing.push3 Layout.OP_APPEND_CHILD (idOf thisArg) (idOf child) |> ignore
        customElementsConnectSubtree child |> ignore
        child

    let elementInsertBefore (thisArg: JsHeap.Value) (newChild: JsHeap.Value) (refChild: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then vmCall3 (JsHeap.nameLiteral "insertBefore") thisArg newChild refChild |> ignore
        else DomRing.push4 Layout.OP_INSERT_BEFORE (idOf thisArg) (idOf newChild) (idOf refChild) |> ignore
        customElementsConnectSubtree newChild |> ignore
        newChild

    let elementRemove (thisArg: JsHeap.Value) =
        customElementsDisconnectSubtree thisArg |> ignore
        if (vmMode = JsHeap.bool true) then
            let parent = vmCall1 (JsHeap.nameLiteral "parent") thisArg
            if isObjectLike parent then vmCall2 (JsHeap.nameLiteral "removeChild") parent thisArg |> ignore
        else DomRing.push2 Layout.OP_REMOVE (idOf thisArg) |> ignore
        JsHeap.undefined ()

    let elementSetAttribute (thisArg: JsHeap.Value) (name: JsHeap.Value) (value: JsHeap.Value) =
        let attrName = lowerText name
        let attrValue = JsHeap.toString value
        let oldValue = attributeValueOrNullNode thisArg attrName
        if (vmMode = JsHeap.bool true) then vmCall3 (JsHeap.nameLiteral "setAttribute") thisArg attrName attrValue |> ignore
        else DomRing.push4 Layout.OP_SET_ATTR (idOf thisArg) (textChainId attrName) (textChainId attrValue) |> ignore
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

    let elementSetAttributeNS (thisArg: JsHeap.Value) (_ns: JsHeap.Value) (qualifiedName: JsHeap.Value) (value: JsHeap.Value) =
        let attrName = localNameFromQualifiedName qualifiedName
        let attrValue = JsHeap.toString value
        let oldValue = attributeValueOrNullNode thisArg attrName
        if (vmMode = JsHeap.bool true) then vmCall3 (JsHeap.nameLiteral "setAttribute") thisArg attrName attrValue |> ignore
        else DomRing.push4 Layout.OP_SET_ATTR (idOf thisArg) (textChainId attrName) (textChainId attrValue) |> ignore
        customElementMaybeAttributeChanged thisArg attrName oldValue attrValue |> ignore
        JsHeap.undefined ()

    let elementRemoveAttribute (thisArg: JsHeap.Value) (name: JsHeap.Value) =
        let attrName = lowerText name
        let oldValue = attributeValueOrNullNode thisArg attrName
        if (vmMode = JsHeap.bool true) then vmCall2 (JsHeap.nameLiteral "removeAttribute") thisArg attrName |> ignore
        else DomRing.push3 Layout.OP_REMOVE_ATTR (idOf thisArg) (textChainId attrName) |> ignore
        customElementMaybeAttributeChanged thisArg attrName oldValue (JsHeap.null_()) |> ignore
        JsHeap.undefined ()

    let elementRemoveAttributeNS (thisArg: JsHeap.Value) (_ns: JsHeap.Value) (localName: JsHeap.Value) =
        elementRemoveAttribute thisArg (localNameFromQualifiedName localName)

    // --- events: listener maps live on hidden slots; node targets are pinned by
    // id so registrations survive wrapper cache collection.
    let globalObjEarly = JsHeap.globalThis ()
    let listenerPins = JsHeap.newObject ()

    let eventListenerMap (target: JsHeap.Value) =
        let existing = JsHeap.hiddenGet target JsHeap.HiddenSlot.eventListeners
        if isObjectLike existing then
            existing
        else
            let created = JsHeap.newObject()
            JsHeap.hiddenSet target JsHeap.HiddenSlot.eventListeners created |> ignore
            created

    let eventListenerArray (target: JsHeap.Value) (eventType: JsHeap.Value) =
        let map = eventListenerMap target
        let existing = JsHeap.getByValue map eventType
        if JsHeap.kind existing = JsHeap.ValueKind.array then
            existing
        else
            let created = JsHeap.newArray 0L
            JsHeap.setByValue map eventType created |> ignore
            created

    let eventListenerCallable (listener: JsHeap.Value) =
        let kind = JsHeap.kind listener
        kind = JsHeap.ValueKind.function_ || kind = JsHeap.ValueKind.object

    let listenerCaptureOption (options: JsHeap.Value) =
        if options = JsHeap.bool true then
            true
        elif isObjectLike options then
            truthyValue (JsHeap.get options (JsHeap.nameLiteral "capture"))
        else
            false

    let listenerOnceOption (options: JsHeap.Value) =
        isObjectLike options && truthyValue (JsHeap.get options (JsHeap.nameLiteral "once"))

    let listenerCallbackOf (entry: JsHeap.Value) =
        JsHeap.get entry (JsHeap.nameLiteral "callback")

    let listenerCaptureOf (entry: JsHeap.Value) =
        JsHeap.get entry (JsHeap.nameLiteral "capture") = JsHeap.bool true

    let listenerRemovedOf (entry: JsHeap.Value) =
        JsHeap.get entry (JsHeap.nameLiteral "removed") = JsHeap.bool true

    let createListenerEntry (listener: JsHeap.Value) (capture: bool) (once: bool) =
        let entry = JsHeap.newObject()
        JsHeap.set entry (JsHeap.nameLiteral "callback") listener |> ignore
        JsHeap.set entry (JsHeap.nameLiteral "capture") (JsHeap.bool capture) |> ignore
        JsHeap.set entry (JsHeap.nameLiteral "once") (JsHeap.bool once) |> ignore
        JsHeap.set entry (JsHeap.nameLiteral "removed") (JsHeap.bool false) |> ignore
        entry

    let windowEventTarget () =
        JsHeap.globalThis()

    let documentEventTarget () =
        JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "document")

    let parentEventTargetOf (target: JsHeap.Value) =
        if target = documentEventTarget() then windowEventTarget()
        elif target = windowEventTarget() then JsHeap.null_()
        elif (vmMode = JsHeap.bool true) then
            let parent = vmNode (vmCall1 (JsHeap.nameLiteral "parent") target)
            if isObjectLike parent then parent
            elif vmCall1 (JsHeap.nameLiteral "isConnected") target = JsHeap.bool true then documentEventTarget()
            else JsHeap.null_()
        else
            let nodeId = idOf target
            if nodeId > 0L then
                let parentId = DomRing.parent nodeId
                if parentId > 0L then wrapNodeId parentId else documentEventTarget()
            else JsHeap.null_()

    let eventDispatchPath (target: JsHeap.Value) =
        let path = JsHeap.newArray 0L
        let mutable current = parentEventTargetOf target
        let mutable guard = 0L
        while usable current && guard < 1024L do
            JsHeap.arrayPush path current |> ignore
            let next = parentEventTargetOf current
            current <- if next = current then JsHeap.null_() else next
            guard <- guard + 1L
        path

    let callEventListener (target: JsHeap.Value) (listener: JsHeap.Value) (eventObj: JsHeap.Value) =
        if JsHeap.kind listener = JsHeap.ValueKind.function_ then
            JsHeap.call1Protected listener target eventObj |> ignore
            if JsHeap.hasException() then
                reportDomError (JsHeap.takeException()) |> ignore
        elif isObjectLike listener then
            let handleEvent = JsHeap.get listener (JsHeap.nameLiteral "handleEvent")
            if JsHeap.kind handleEvent = JsHeap.ValueKind.function_ then
                JsHeap.call1Protected handleEvent listener eventObj |> ignore
                if JsHeap.hasException() then
                    reportDomError (JsHeap.takeException()) |> ignore

    let invokeEventListenerEntries (target: JsHeap.Value) (eventObj: JsHeap.Value) (typeText: JsHeap.Value) (capture: bool) (includeInline: bool) =
        let map = eventListenerMap target
        let listeners = JsHeap.getByValue map typeText
        if JsHeap.kind listeners = JsHeap.ValueKind.array then
            let len = JsHeap.arrayLength listeners
            let mutable i = 0L
            while i < len && JsHeap.hiddenGet eventObj JsHeap.HiddenSlot.eventStopImmediatePropagation <> JsHeap.bool true do
                let entry = JsHeap.arrayGetIndex listeners i
                if isObjectLike entry
                   && not (listenerRemovedOf entry)
                   && listenerCaptureOf entry = capture then
                    let listener = listenerCallbackOf entry
                    if eventListenerCallable listener then
                        callEventListener target listener eventObj
                    if JsHeap.get entry (JsHeap.nameLiteral "once") = JsHeap.bool true then
                        JsHeap.set entry (JsHeap.nameLiteral "removed") (JsHeap.bool true) |> ignore
                i <- i + 1L
        let inlineHandler = JsHeap.getByValue target (JsHeap.concat (JsHeap.stringLiteral "on") typeText)
        if includeInline
           && JsHeap.kind inlineHandler = JsHeap.ValueKind.function_
           && JsHeap.hiddenGet eventObj JsHeap.HiddenSlot.eventStopImmediatePropagation <> JsHeap.bool true then
            let returned = JsHeap.call1Protected inlineHandler target eventObj
            if JsHeap.hasException() then
                reportDomError (JsHeap.takeException()) |> ignore
            elif returned = JsHeap.bool false then
                let preventDefault = JsHeap.get eventObj (JsHeap.nameLiteral "preventDefault")
                if isFunction preventDefault then JsHeap.call0 preventDefault eventObj |> ignore

    let dispatchAtTarget (target: JsHeap.Value) (eventObj: JsHeap.Value) (typeText: JsHeap.Value) (phase: int64) (capture: bool) (includeInline: bool) =
        JsHeap.set eventObj (JsHeap.nameLiteral "currentTarget") target |> ignore
        JsHeap.set eventObj (JsHeap.nameLiteral "eventPhase") (JsHeap.int phase) |> ignore
        invokeEventListenerEntries target eventObj typeText capture includeInline

    let thinAddEventListener (thisArg: JsHeap.Value) (eventType: JsHeap.Value) (listener: JsHeap.Value) (options: JsHeap.Value) =
        if eventListenerCallable listener then
            let target = if usable thisArg then thisArg else windowEventTarget()
            if not (vmMode = JsHeap.bool true) then
                let nodeId = idOf target
                if nodeId > 0L then
                    JsHeap.setByValue listenerPins (JsHeap.int nodeId) target |> ignore
            let typeText = JsHeap.toString eventType
            let listeners = eventListenerArray target typeText
            let capture = listenerCaptureOption options
            let len = JsHeap.arrayLength listeners
            let mutable found = false
            let mutable i = 0L
            while i < len do
                let entry = JsHeap.arrayGetIndex listeners i
                if isObjectLike entry
                   && not (listenerRemovedOf entry)
                   && listenerCallbackOf entry = listener
                   && listenerCaptureOf entry = capture then
                    found <- true
                i <- i + 1L
            if not found then
                JsHeap.arrayPush listeners (createListenerEntry listener capture (listenerOnceOption options)) |> ignore
        JsHeap.undefined()

    let thinRemoveEventListener (thisArg: JsHeap.Value) (eventType: JsHeap.Value) (listener: JsHeap.Value) (options: JsHeap.Value) =
        let target = if usable thisArg then thisArg else windowEventTarget()
        let typeText = JsHeap.toString eventType
        let capture = listenerCaptureOption options
        let map = eventListenerMap target
        let listeners = JsHeap.getByValue map typeText
        if JsHeap.kind listeners = JsHeap.ValueKind.array then
            let len = JsHeap.arrayLength listeners
            let mutable i = 0L
            while i < len do
                let entry = JsHeap.arrayGetIndex listeners i
                if isObjectLike entry
                   && listenerCallbackOf entry = listener
                   && listenerCaptureOf entry = capture then
                    JsHeap.set entry (JsHeap.nameLiteral "removed") (JsHeap.bool true) |> ignore
                i <- i + 1L
        JsHeap.undefined()

    let thinDispatchEvent (thisArg: JsHeap.Value) (eventObj: JsHeap.Value) =
        if not (isObjectLike eventObj) then
            JsHeap.bool true
        else
            let target = if usable thisArg then thisArg else windowEventTarget()
            let typeText = JsHeap.toString (JsHeap.get eventObj (JsHeap.nameLiteral "type"))
            JsHeap.set eventObj (JsHeap.nameLiteral "target") target |> ignore
            JsHeap.set eventObj (JsHeap.nameLiteral "cancelBubble") (JsHeap.bool false) |> ignore
            JsHeap.hiddenSet eventObj JsHeap.HiddenSlot.eventStopImmediatePropagation (JsHeap.bool false) |> ignore
            let path = eventDispatchPath target
            JsHeap.hiddenSet eventObj JsHeap.HiddenSlot.eventDispatchPath path |> ignore
            let mutable i = JsHeap.arrayLength path - 1L
            let mutable continueCapture = true
            while i >= 0L && continueCapture do
                JsHeap.hiddenSet eventObj JsHeap.HiddenSlot.eventStopImmediatePropagation (JsHeap.bool false) |> ignore
                dispatchAtTarget (JsHeap.arrayGetIndex path i) eventObj typeText 1L true false
                if JsHeap.get eventObj (JsHeap.nameLiteral "cancelBubble") = JsHeap.bool true then
                    continueCapture <- false
                i <- i - 1L
            if continueCapture then
                JsHeap.hiddenSet eventObj JsHeap.HiddenSlot.eventStopImmediatePropagation (JsHeap.bool false) |> ignore
                dispatchAtTarget target eventObj typeText 2L true false
                if JsHeap.hiddenGet eventObj JsHeap.HiddenSlot.eventStopImmediatePropagation <> JsHeap.bool true then
                    dispatchAtTarget target eventObj typeText 2L false true
                if JsHeap.get eventObj (JsHeap.nameLiteral "cancelBubble") <> JsHeap.bool true then
                    let mutable j = 0L
                    let bubble = JsHeap.get eventObj (JsHeap.nameLiteral "bubbles") = JsHeap.bool true
                    while bubble && j < JsHeap.arrayLength path && JsHeap.get eventObj (JsHeap.nameLiteral "cancelBubble") <> JsHeap.bool true do
                        JsHeap.hiddenSet eventObj JsHeap.HiddenSlot.eventStopImmediatePropagation (JsHeap.bool false) |> ignore
                        dispatchAtTarget (JsHeap.arrayGetIndex path j) eventObj typeText 3L false true
                        j <- j + 1L
            JsHeap.set eventObj (JsHeap.nameLiteral "currentTarget") (JsHeap.null_()) |> ignore
            JsHeap.set eventObj (JsHeap.nameLiteral "eventPhase") (JsHeap.int 0L) |> ignore
            JsHeap.bool (JsHeap.get eventObj (JsHeap.nameLiteral "defaultPrevented") <> JsHeap.bool true)

    let constructEvent (eventType: JsHeap.Value) (init: JsHeap.Value) =
        let proto = JsClass.classPrototype eventClass |> JsClass.prototypeValue
        let obj = JsHeap.newObjectWithPrototype proto
        eventCtor obj eventType init

    let dispatchSimpleEvent (target: JsHeap.Value) (eventType: JsHeap.Value) =
        thinDispatchEvent target (constructEvent eventType (JsHeap.newObject())) |> ignore
        JsHeap.undefined()

    // Ring-event target resolution: replace the legacy nodeForHandle callback so
    // event targets materialize as THIN wrappers (weak-cache identity included).
    let thinNodeForHandle (_thisArg: JsHeap.Value) (handleNum: JsHeap.Value) =
        wrapNodeId (DomRing.handleToId (JsHeap.intValue handleNum))

    // --- read delegates + text accessors (second pass so the closures can
    //     reference the now-bound prototypes) ---
    let getAttributeMethod (thisArg: JsHeap.Value) (name: JsHeap.Value) =
        attributeValueOrNullNode thisArg (JsHeap.toString name)

    let getAttributeNSMethod (thisArg: JsHeap.Value) (_ns: JsHeap.Value) (localName: JsHeap.Value) =
        attributeValueOrNullNode thisArg (localNameFromQualifiedName localName)

    let attributeNamesArray (thisArg: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then vmCall1 (JsHeap.nameLiteral "attributeNames") thisArg
        else
            let nodeId = idOf thisArg
            DomRing.hasAttribute nodeId (textChainId (JsHeap.stringLiteral "__thin_dom_flush__")) |> ignore
            let handle = HostDom.nodeHandle (DomRing.idToHandle nodeId)
            let result = JsHeap.newArray 0L
            let count = HostDom.attributeCount handle
            let mutable i = 0L
            while i < count do
                JsHeap.arrayPush result (textFromChain (HostDom.attributeNameChain handle i)) |> ignore
                i <- i + 1L
            result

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
        if (vmMode = JsHeap.bool true) then vmCall1 (JsHeap.nameLiteral "textContent") thisArg
        else textFromChain (DomRing.textContent (idOf thisArg))

    let textContentSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then vmCall2 (JsHeap.nameLiteral "setTextContent") thisArg (JsHeap.toString value) |> ignore
        else DomRing.push3 Layout.OP_SET_TEXT (idOf thisArg) (textChainId value) |> ignore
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
        elif (vmMode = JsHeap.bool true) then vmNode (vmCall1 (JsHeap.nameLiteral "parent") thisArg)
        else wrapNodeId (DomRing.parent (idOf thisArg))

    // childAt packs (kind <<< 32) ||| id; text/comment children get textProto.
    let wrapPacked (packed: int64) =
        if packed <= 0L then JsHeap.null_()
        else
            let kind = packed >>> 32
            let id = packed &&& 0xFFFFFFFFL
            if kind = 3L || kind = 8L then wrapId textProto id else wrapNodeId id
    let childCountValue (node: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then JsHeap.intValue (vmCall1 (JsHeap.nameLiteral "childCount") node)
        else DomRing.childCount (idOf node)
    let childAtValue (node: JsHeap.Value) (index: int64) =
        if (vmMode = JsHeap.bool true) then vmNode (vmCall2 (JsHeap.nameLiteral "childAt") node (JsHeap.int index))
        else wrapPacked (DomRing.childAt (idOf node) index)

    let childSnapshot (node: JsHeap.Value) (elementsOnly: bool) =
        if vmMode = JsHeap.bool true then
            vmCall2 (JsHeap.nameLiteral "childSnapshot") node (JsHeap.bool elementsOnly)
        else
            let parentId = idOf node
            let arr = JsHeap.newArray (if elementsOnly then 0L else DomRing.childCount parentId)
            let mutable packed = DomRing.childAt parentId 0L
            let mutable index = 0L
            while packed > 0L do
                if not elementsOnly then
                    JsHeap.arraySet arr index (wrapPacked packed) |> ignore
                    index <- index + 1L
                elif (packed >>> 32) = 1L then
                    JsHeap.arrayPush arr (wrapPacked packed) |> ignore
                packed <- DomRing.nextSibling (packed &&& 0xFFFFFFFFL)
            arr

    let childNodesGetter (thisArg: JsHeap.Value) = childSnapshot thisArg false
    let childrenGetter (thisArg: JsHeap.Value) = childSnapshot thisArg true

    let childElementCountGetter (thisArg: JsHeap.Value) =
        JsHeap.int (JsHeap.arrayLength (childrenGetter thisArg))

    // Scoped queries (this = root). Multi-result queries park the list managed-
    // side (count) and read ids back (nth); results are elements.
    let elementQuerySelector (thisArg: JsHeap.Value) (selector: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then vmNode (vmCall2 (JsHeap.nameLiteral "querySelector") thisArg (JsHeap.toString selector))
        else wrapNodeId (DomRing.queryScoped (idOf thisArg) (textChainId selector))

    let elementMatches (thisArg: JsHeap.Value) (selector: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then vmCall2 (JsHeap.nameLiteral "matches") thisArg (JsHeap.toString selector)
        else JsHeap.bool (DomRing.matches (idOf thisArg) (textChainId selector) <> 0L)

    let queryAllToArray (node: JsHeap.Value) (mode: int64) (arg: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then
            let selector =
                if mode = 1L then JsHeap.toString arg
                elif mode = 2L then JsHeap.concat (JsHeap.stringLiteral ".") (JsHeap.toString arg)
                else JsHeap.toString arg
            vmCall2 (JsHeap.nameLiteral "querySelectorAll") node selector
        else
            let n = DomRing.queryAllCount (idOf node) mode (textChainId arg)
            let arr = JsHeap.newArray n
            let mutable i = 0L
            while i < n do
                JsHeap.arraySet arr i (wrapNodeId (DomRing.queryAllNth i)) |> ignore
                i <- i + 1L
            arr

    let elementQuerySelectorAll (thisArg: JsHeap.Value) (selector: JsHeap.Value) =
        queryAllToArray thisArg 0L selector

    let elementGetElementsByTagName (thisArg: JsHeap.Value) (tag: JsHeap.Value) =
        queryAllToArray thisArg 1L tag

    let elementGetElementsByClassName (thisArg: JsHeap.Value) (cls: JsHeap.Value) =
        queryAllToArray thisArg 2L cls

    let elementHasAttributes (thisArg: JsHeap.Value) =
        JsHeap.bool (JsHeap.arrayLength (attributeNamesArray thisArg) > 0L)

    let innerHtmlTargetId (thisArg: JsHeap.Value) =
        let nodeId = idOf thisArg
        if stringValueEquals (nodeTagLower nodeId) (JsHeap.stringLiteral "template") then
            let fragId = DomRing.templateContent nodeId
            if fragId > 0L then fragId else nodeId
        else
            nodeId

    // innerHTML: get serializes managed-side; set parses + rebuilds the subtree
    // managed-side (a sync crossing, so ring ordering is preserved by the flush).
    let innerHtmlGetter (thisArg: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then vmCall1 (JsHeap.nameLiteral "innerHTML") thisArg
        else textFromChain (DomRing.innerHtmlGet (innerHtmlTargetId thisArg))

    let innerHtmlSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then
            vmCall2 (JsHeap.nameLiteral "setInnerHTML") thisArg (JsHeap.toString value) |> ignore
            customElementsUpgradeRoot thisArg |> ignore
        elif DomRing.innerHtmlSet (innerHtmlTargetId thisArg) (textChainId value) <> 0L then
            customElementsUpgradeRoot thisArg |> ignore
        JsHeap.undefined ()

    // outerHTML on top of operations both DOM providers have: serialize a deep clone through a
    // detached container's innerHTML; replace by inserting the markup before the element and
    // removing it.
    let callMethod (target: JsHeap.Value) (name: JsHeap.Name) (args: JsHeap.Value) =
        JsHeap.call (JsHeap.get target name) target args

    let outerHtmlGetter (thisArg: JsHeap.Value) =
        let document = JsHeap.get (JsHeap.globalThis ()) (JsHeap.nameLiteral "document")
        let tagArgs = JsHeap.newArray 0L
        JsHeap.arrayPush tagArgs (JsHeap.stringLiteral "div") |> ignore
        let container = callMethod document (JsHeap.nameLiteral "createElement") tagArgs
        let deepArgs = JsHeap.newArray 0L
        JsHeap.arrayPush deepArgs (JsHeap.bool true) |> ignore
        let clone = callMethod thisArg (JsHeap.nameLiteral "cloneNode") deepArgs
        let appendArgs = JsHeap.newArray 0L
        JsHeap.arrayPush appendArgs clone |> ignore
        callMethod container (JsHeap.nameLiteral "appendChild") appendArgs |> ignore
        JsHeap.getInvokingAccessors container (JsHeap.nameLiteral "innerHTML")

    let outerHtmlSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        let parent = JsHeap.getInvokingAccessors thisArg (JsHeap.nameLiteral "parentNode")
        let kind = JsHeap.kind parent
        if kind <> JsHeap.ValueKind.undefined && kind <> JsHeap.ValueKind.null_ then
            let insertArgs = JsHeap.newArray 0L
            JsHeap.arrayPush insertArgs (JsHeap.stringLiteral "beforebegin") |> ignore
            JsHeap.arrayPush insertArgs (JsHeap.toString value) |> ignore
            callMethod thisArg (JsHeap.nameLiteral "insertAdjacentHTML") insertArgs |> ignore
            let removeArgs = JsHeap.newArray 0L
            JsHeap.arrayPush removeArgs thisArg |> ignore
            callMethod parent (JsHeap.nameLiteral "removeChild") removeArgs |> ignore
        JsHeap.undefined ()

    // Form controls. What the user typed and a checkbox's state live with the tab (managed
    // FormValues), so paint and form submission see what scripts set and scripts see what the user
    // typed. Without a stored value the content attribute is the default. The VM DOM has no form
    // state yet: there the attribute is the value.
    let isTag (tag: JsHeap.Value) (name: JsHeap.Value) = stringValueEquals tag name
    let isFormControlTag (tag: JsHeap.Value) =
        isTag tag (JsHeap.stringLiteral "input") || isTag tag (JsHeap.stringLiteral "textarea") || isTag tag (JsHeap.stringLiteral "select")
    let storedFormValue (thisArg: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then -1L else DomRing.formValueGet (idOf thisArg)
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
            let stored = storedFormValue thisArg
            if stored >= 0L then textFromChain stored
            elif isTag tag (JsHeap.stringLiteral "textarea") then JsHeap.getInvokingAccessors thisArg (JsHeap.nameLiteral "textContent")
            else attributeOr thisArg (JsHeap.stringLiteral "value") (JsHeap.stringLiteral "")
        elif isTag tag (JsHeap.stringLiteral "option") then
            attributeOr thisArg (JsHeap.stringLiteral "value") (JsHeap.getInvokingAccessors thisArg (JsHeap.nameLiteral "textContent"))
        elif isTag tag (JsHeap.stringLiteral "button") || isTag tag (JsHeap.stringLiteral "data") || isTag tag (JsHeap.stringLiteral "param") then
            attributeOr thisArg (JsHeap.stringLiteral "value") (JsHeap.stringLiteral "")
        else
            JsHeap.undefined ()

    let formValueSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        let tag = nodeTagLowerValue thisArg
        if isFormControlTag tag && not (isTag tag (JsHeap.stringLiteral "input") && inputTypeIsCheckable thisArg)
           && not (vmMode = JsHeap.bool true) then
            DomRing.formValueSet (idOf thisArg) (textChainId value) |> ignore
            JsHeap.undefined ()
        else
            elementSetAttribute thisArg (JsHeap.stringLiteral "value") (JsHeap.toString value)

    let checkedGetter (thisArg: JsHeap.Value) =
        let stored = storedFormValue thisArg
        if stored >= 0L then
            JsHeap.bool (stringValueEquals (textFromChain stored) (JsHeap.stringLiteral "true"))
        else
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
        if (vmMode = JsHeap.bool true) then
            if on then
                elementSetAttribute thisArg (JsHeap.stringLiteral "checked") (JsHeap.stringLiteral "") |> ignore
            else
                elementRemoveAttribute thisArg (JsHeap.stringLiteral "checked") |> ignore
        else
            DomRing.formValueSet (idOf thisArg) (textChainId (if on then JsHeap.stringLiteral "true" else JsHeap.stringLiteral "false")) |> ignore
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

    let elementInsertAdjacentHtml (thisArg: JsHeap.Value) (position: JsHeap.Value) (html: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then
            vmCall3 (JsHeap.nameLiteral "insertAdjacentHTML") thisArg (JsHeap.toString position) (JsHeap.toString html) |> ignore
            customElementsUpgradeRoot thisArg |> ignore
        elif HostDom.insertAdjacentHtml (handleOf thisArg) (textChain position) (textChain html) <> 0L then
            customElementsUpgradeRoot thisArg |> ignore
        JsHeap.undefined()

    let elementClosest (thisArg: JsHeap.Value) (selector: JsHeap.Value) =
        let mutable current = thisArg
        let mutable result = JsHeap.null_()
        let mutable guard = 0L
        while not (usable result) && isObjectLike current && ((vmMode = JsHeap.bool true) || idOf current > 0L) && guard < 1024L do
            if elementMatches current selector = JsHeap.bool true then
                result <- current
            else current <- parentNodeGetter current
            guard <- guard + 1L
        result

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

    let resolveUrlAttributeValue (rawValue: JsHeap.Value) =
        let raw = domStringValue rawValue
        let len = JsHeap.stringLength raw
        if len = 0L
           || stringValueStartsWith raw (JsHeap.stringLiteral "http://")
           || stringValueStartsWith raw (JsHeap.stringLiteral "https://")
           || stringValueStartsWith raw (JsHeap.stringLiteral "file://")
           || stringValueStartsWith raw (JsHeap.stringLiteral "blob:")
           || stringValueStartsWith raw (JsHeap.stringLiteral "data:")
           || stringValueStartsWith raw (JsHeap.stringLiteral "about:") then
            raw
        elif (vmMode = JsHeap.bool true) then
            vmCall1 (JsHeap.nameLiteral "resolveUrl") raw
        elif stringValueStartsWith raw (JsHeap.stringLiteral "//") then
            JsHeap.concat (locationComponent 2L) raw
        elif JsHeap.stringCharCodeAt raw 0L = 47L then
            JsHeap.concat (locationComponent 9L) raw
        else
            let href = locationComponent 1L
            let hrefLen = JsHeap.stringLength href
            let queryStart = stringIndexOfCharFrom href 63L 0L
            let hashStart = stringIndexOfCharFrom href 35L 0L
            let pathEnd =
                if queryStart >= 0L && hashStart >= 0L then
                    if queryStart < hashStart then queryStart else hashStart
                elif queryStart >= 0L then queryStart
                elif hashStart >= 0L then hashStart
                else hrefLen
            let slash = stringLastIndexOfCharUntil href 47L pathEnd
            let baseText =
                if slash >= 0L then
                    JsHeap.stringSlice href 0L (slash + 1L)
                else
                    JsHeap.concat (locationComponent 9L) (JsHeap.stringLiteral "/")
            JsHeap.concat baseText raw

    let absoluteOrSpecialUrl (raw: JsHeap.Value) =
        let len = JsHeap.stringLength raw
        len = 0L
        || stringValueStartsWith raw (JsHeap.stringLiteral "http://")
        || stringValueStartsWith raw (JsHeap.stringLiteral "https://")
        || stringValueStartsWith raw (JsHeap.stringLiteral "file://")
        || stringValueStartsWith raw (JsHeap.stringLiteral "blob:")
        || stringValueStartsWith raw (JsHeap.stringLiteral "data:")
        || stringValueStartsWith raw (JsHeap.stringLiteral "about:")

    let urlBaseDirectory (baseText: JsHeap.Value) =
        let href =
            if absoluteOrSpecialUrl baseText then baseText else locationComponent 1L
        let hrefLen = JsHeap.stringLength href
        let queryStart = stringIndexOfCharFrom href 63L 0L
        let hashStart = stringIndexOfCharFrom href 35L 0L
        let pathEnd =
            if queryStart >= 0L && hashStart >= 0L then
                if queryStart < hashStart then queryStart else hashStart
            elif queryStart >= 0L then queryStart
            elif hashStart >= 0L then hashStart
            else hrefLen
        let slash = stringLastIndexOfCharUntil href 47L pathEnd
        if slash >= 0L then
            JsHeap.stringSlice href 0L (slash + 1L)
        else
            JsHeap.concat (locationComponent 9L) (JsHeap.stringLiteral "/")

    let resolveUrlConstructorValue (urlValue: JsHeap.Value) (baseValue: JsHeap.Value) =
        let raw = domStringValue urlValue
        if not (usable baseValue) then
            resolveUrlAttributeValue raw
        elif absoluteOrSpecialUrl raw then
            raw
        elif stringValueStartsWith raw (JsHeap.stringLiteral "//") then
            JsHeap.concat (locationComponent 2L) raw
        elif JsHeap.stringLength raw > 0L && JsHeap.stringCharCodeAt raw 0L = 47L then
            JsHeap.concat (locationComponent 9L) raw
        else
            let baseText =
                if isObjectLike baseValue then
                    let href = JsHeap.get baseValue (JsHeap.nameLiteral "href")
                    if usable href then JsHeap.toString href else JsHeap.toString baseValue
                else
                    JsHeap.toString baseValue
            let baseDir = urlBaseDirectory baseText
            let rawLen = JsHeap.stringLength raw
            if stringValueEquals raw (JsHeap.stringLiteral ".")
               || stringValueEquals raw (JsHeap.stringLiteral "./") then
                baseDir
            elif stringValueStartsWith raw (JsHeap.stringLiteral "./") then
                JsHeap.concat baseDir (JsHeap.stringSlice raw 2L (rawLen - 2L))
            else
                JsHeap.concat baseDir raw

    let urlSchemeColon (raw: JsHeap.Value) =
        let colon = stringIndexOfCharFrom raw 58L 0L
        let slash = stringIndexOfCharFrom raw 47L 0L
        if colon >= 0L && (slash < 0L || colon < slash) then colon else -1L

    let urlFirstOf3From (raw: JsHeap.Value) (start: int64) (a: int64) (b: int64) (c: int64) =
        let len = JsHeap.stringLength raw
        let mutable i = if start < 0L then 0L else start
        let mutable found = -1L
        while i < len && found < 0L do
            let ch = JsHeap.stringCharCodeAt raw i
            if ch = a || ch = b || ch = c then found <- i
            i <- i + 1L
        found

    let urlComponentEnd (raw: JsHeap.Value) =
        let len = JsHeap.stringLength raw
        let queryStart = stringIndexOfCharFrom raw 63L 0L
        let hashStart = stringIndexOfCharFrom raw 35L 0L
        if queryStart >= 0L && hashStart >= 0L then
            if queryStart < hashStart then queryStart else hashStart
        elif queryStart >= 0L then queryStart
        elif hashStart >= 0L then hashStart
        else len

    let urlAuthorityStart (raw: JsHeap.Value) =
        let colon = urlSchemeColon raw
        let len = JsHeap.stringLength raw
        if colon >= 0L
           && colon + 2L < len
           && JsHeap.stringCharCodeAt raw (colon + 1L) = 47L
           && JsHeap.stringCharCodeAt raw (colon + 2L) = 47L then
            colon + 3L
        else
            -1L

    let urlHostEnd (raw: JsHeap.Value) =
        let authStart = urlAuthorityStart raw
        if authStart < 0L then -1L
        else
            let endAt = urlFirstOf3From raw authStart 47L 63L 35L
            if endAt >= 0L then endAt else JsHeap.stringLength raw

    let urlProtocol (raw: JsHeap.Value) =
        let colon = urlSchemeColon raw
        if colon >= 0L then JsHeap.stringSlice raw 0L (colon + 1L) else JsHeap.stringLiteral ""

    let urlHost (raw: JsHeap.Value) =
        let authStart = urlAuthorityStart raw
        let hostEnd = urlHostEnd raw
        if authStart >= 0L && hostEnd >= authStart then JsHeap.stringSlice raw authStart (hostEnd - authStart)
        else JsHeap.stringLiteral ""

    let urlHostname (raw: JsHeap.Value) =
        let host = urlHost raw
        let colon = stringIndexOfCharFrom host 58L 0L
        if colon >= 0L then JsHeap.stringSlice host 0L colon else host

    let urlPathname (raw: JsHeap.Value) =
        let componentEnd = urlComponentEnd raw
        let authStart = urlAuthorityStart raw
        let pathStart =
            if authStart >= 0L then
                let slash = stringIndexOfCharFrom raw 47L authStart
                if slash >= 0L && slash < componentEnd then slash else componentEnd
            else
                let colon = urlSchemeColon raw
                if colon >= 0L then colon + 1L else 0L
        if pathStart >= componentEnd then
            JsHeap.stringLiteral "/"
        else
            let path = JsHeap.stringSlice raw pathStart (componentEnd - pathStart)
            if JsHeap.stringLength path = 0L then JsHeap.stringLiteral "/" else path

    let urlHash (raw: JsHeap.Value) =
        let hashStart = stringIndexOfCharFrom raw 35L 0L
        if hashStart >= 0L then JsHeap.stringSlice raw hashStart (JsHeap.stringLength raw - hashStart)
        else JsHeap.stringLiteral ""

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

    // There is no video or audio decoder, so no media type is supported: canPlayType
    // answers "", MediaSource.isTypeSupported false, addSourceBuffer throws
    // NotSupportedError, decodingInfo reports supported: false, and a src load ends
    // in MEDIA_ERR_SRC_NOT_SUPPORTED (the host answers HostDom.mediaLoadSrc with an
    // error event). A decoder makes this answer per type.
    let mediaTypeSupported (_mediaType: JsHeap.Value) = false

    let mediaSourceIsTypeSupported (_thisArg: JsHeap.Value) (mimeType: JsHeap.Value) =
        JsHeap.bool (mediaTypeSupported mimeType)

    // A DOMException when the global exists, else an Error with the DOMException name and code.
    let domExceptionValue (name: JsHeap.Value) (code: int64) (message: JsHeap.Value) =
        let domExceptionCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "DOMException")
        if isFunction domExceptionCtor then
            let proto = JsHeap.get domExceptionCtor (JsHeap.nameLiteral "prototype")
            let obj = if isObjectLike proto then JsHeap.newObjectWithPrototype proto else JsHeap.newObject()
            let result = JsHeap.call2 domExceptionCtor obj message name
            if isObjectLike result then result else obj
        else
            let errorCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Error")
            let proto = JsHeap.get errorCtor (JsHeap.nameLiteral "prototype")
            let obj = if isObjectLike proto then JsHeap.newObjectWithPrototype proto else JsHeap.newObject()
            let created = JsHeap.call1 errorCtor obj message
            let err = if isObjectLike created then created else obj
            JsHeap.set err (JsHeap.nameLiteral "name") name |> ignore
            JsHeap.set err (JsHeap.nameLiteral "code") (JsHeap.int code) |> ignore
            err

    let typeErrorValue (message: JsHeap.Value) =
        let ctor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "TypeError")
        let proto = JsHeap.get ctor (JsHeap.nameLiteral "prototype")
        let obj = if isObjectLike proto then JsHeap.newObjectWithPrototype proto else JsHeap.newObject()
        let created = JsHeap.call1 ctor obj message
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

    let sourceBufferAppendBuffer (thisArg: JsHeap.Value) (data: JsHeap.Value) =
        JsHeap.set thisArg (JsHeap.nameLiteral "updating") (JsHeap.bool true) |> ignore
        dispatchSimpleEvent thisArg (JsHeap.stringLiteral "updatestart") |> ignore
        if JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.sourceBufferAppendVideo = JsHeap.bool true then
            let owner = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.mediaSourceOwner
            if isMediaSource owner && JsHeap.hiddenGet owner JsHeap.HiddenSlot.mediaSourceDetached <> JsHeap.bool true then
                let mseId = JsHeap.hiddenGet owner JsHeap.HiddenSlot.mediaSourceId
                if JsHeap.kind mseId = JsHeap.ValueKind.number then
                    HostDom.mediaMseAppend (JsHeap.intValue mseId) (byteChain data) |> ignore
        queueSourceBufferUpdateEnd thisArg

    let sourceBufferCtor (thisArg: JsHeap.Value) =
        let self = constructorTarget thisArg (JsHeap.nameLiteral "SourceBuffer")
        JsObjectDef.ofValue<ThinSourceBufferBrand> self
        |> JsObjectDef.defineData (JsHeap.nameLiteral "updating") (JsHeap.bool false)
        |> JsObjectDef.defineData (JsHeap.nameLiteral "buffered") (emptyTimeRanges())
        |> JsObjectDef.defineData (JsHeap.nameLiteral "timestampOffset") (JsHeap.int 0L)
        |> JsObjectDef.defineData (JsHeap.nameLiteral "appendWindowStart") (JsHeap.int 0L)
        |> JsObjectDef.defineData (JsHeap.nameLiteral "appendWindowEnd") (JsHeap.int 0L)
        |> JsObjectDef.defineData (JsHeap.nameLiteral "mode") (JsHeap.stringLiteral "segments")
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "appendBuffer") (JsHeap.nameLiteral "SourceBuffer.appendBuffer") sourceBufferAppendBuffer
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "remove") (JsHeap.nameLiteral "SourceBuffer.remove") sourceBufferRemove
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "abort") (JsHeap.nameLiteral "SourceBuffer.abort") sourceBufferAbort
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

    let mediaSourceCtor (thisArg: JsHeap.Value) =
        let self = constructorTarget thisArg (JsHeap.nameLiteral "MediaSource")
        let buffers = JsHeap.newArray 0L
        let activeBuffers = JsHeap.newArray 0L
        let result =
            JsObjectDef.ofValue<ThinMediaSourceBrand> self
            |> JsObjectDef.defineData (JsHeap.nameLiteral "readyState") (JsHeap.stringLiteral "closed")
            |> JsObjectDef.defineData (JsHeap.nameLiteral "duration") (JsHeap.int 0L)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "sourceBuffers") buffers
            |> JsObjectDef.defineData (JsHeap.nameLiteral "activeSourceBuffers") activeBuffers
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "addSourceBuffer") (JsHeap.nameLiteral "MediaSource.addSourceBuffer") mediaSourceAddSourceBuffer
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "removeSourceBuffer") (JsHeap.nameLiteral "MediaSource.removeSourceBuffer") mediaSourceRemoveSourceBuffer
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "endOfStream") (JsHeap.nameLiteral "MediaSource.endOfStream") mediaSourceEndOfStream
            |> JsObjectDef.value
        JsHeap.hiddenSet result JsHeap.HiddenSlot.mediaSource (JsHeap.bool true) |> ignore
        JsHeap.hiddenSet result JsHeap.HiddenSlot.mediaSourceId (JsHeap.int (HostDom.mediaMseCreate())) |> ignore
        result

    let resolvedPromise (value: JsHeap.Value) =
        let promiseCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Promise")
        let resolve = JsHeap.get promiseCtor (JsHeap.nameLiteral "resolve")
        if isFunction resolve then
            JsHeap.call1 resolve promiseCtor value
        else
            JsHeap.undefined()

    let rejectedPromise (reason: JsHeap.Value) =
        let promiseCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Promise")
        let reject = JsHeap.get promiseCtor (JsHeap.nameLiteral "reject")
        if isFunction reject then
            JsHeap.call1 reject promiseCtor reason
        else
            JsHeap.undefined()

    let mediaElementSourceText (thisArg: JsHeap.Value) =
        let currentSrc = JsHeap.get thisArg (JsHeap.nameLiteral "currentSrc")
        let currentText = if usable currentSrc then JsHeap.toString currentSrc else JsHeap.stringLiteral ""
        if JsHeap.stringLength currentText > 0L then
            currentText
        else
            resolveUrlAttributeValue (reflectedStringAttributeGetter thisArg (JsHeap.stringLiteral "src"))

    let mediaElementMediaSourceTarget (thisArg: JsHeap.Value) =
        let raw = reflectedStringAttributeGetter thisArg (JsHeap.stringLiteral "src")
        let rawTarget = objectUrlTarget raw
        if isMediaSource rawTarget then rawTarget else objectUrlTarget (mediaElementSourceText thisArg)

    let mediaElementLoad (thisArg: JsHeap.Value) =
        let sourceText = mediaElementSourceText thisArg
        let linkedMediaSource = mediaElementMediaSourceTarget thisArg
        if JsHeap.stringLength sourceText = 0L then
            JsHeap.set thisArg (JsHeap.nameLiteral "networkState") (JsHeap.int 0L) |> ignore
            JsHeap.defineOwnData thisArg (JsHeap.nameLiteral "readyState") (JsHeap.int 0L) |> ignore
            dispatchSimpleEvent thisArg (JsHeap.stringLiteral "emptied")
        elif isMediaSource linkedMediaSource then
            JsHeap.set thisArg (JsHeap.nameLiteral "networkState") (JsHeap.int 2L) |> ignore
            JsHeap.defineOwnData thisArg (JsHeap.nameLiteral "readyState") (JsHeap.int 0L) |> ignore
            dispatchSimpleEvent thisArg (JsHeap.stringLiteral "loadstart")
        else
            // Resource load: the host queues loadstart, then (no decoder) the error
            // event with MEDIA_ERR_SRC_NOT_SUPPORTED, networkState NETWORK_NO_SOURCE.
            JsHeap.set thisArg (JsHeap.nameLiteral "networkState") (JsHeap.int 2L) |> ignore
            JsHeap.defineOwnData thisArg (JsHeap.nameLiteral "readyState") (JsHeap.int 0L) |> ignore
            JsHeap.defineOwnData thisArg (JsHeap.nameLiteral "error") (JsHeap.null_()) |> ignore
            if (vmMode = JsHeap.bool true) then vmCall2 (JsHeap.nameLiteral "mediaLoadSrc") thisArg sourceText |> ignore
            else HostDom.mediaLoadSrc (handleOf thisArg) (textChain sourceText) |> ignore
            JsHeap.undefined()

    let mediaElementPlay (thisArg: JsHeap.Value) =
        let sourceText = mediaElementSourceText thisArg
        let linkedMediaSource = mediaElementMediaSourceTarget thisArg
        if (vmMode = JsHeap.bool true) || (JsHeap.stringLength sourceText > 0L && not (isMediaSource linkedMediaSource)) then
            // Neither the VM nor the current host has a decoder. Do not claim
            // playback has started or resolve the play promise without frames.
            rejectedPromise (notSupportedErrorValue (JsHeap.stringLiteral "The element has no supported sources."))
        else
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.mediaPendingPlay (JsHeap.bool true) |> ignore
            if JsHeap.stringLength sourceText > 0L then
                HostDom.mediaPlay (handleOf thisArg) |> ignore
            JsHeap.set thisArg (JsHeap.nameLiteral "paused") (JsHeap.bool false) |> ignore
            JsHeap.set thisArg (JsHeap.nameLiteral "ended") (JsHeap.bool false) |> ignore
            if JsHeap.stringLength sourceText = 0L then
                JsHeap.set thisArg (JsHeap.nameLiteral "networkState") (JsHeap.int 0L) |> ignore
                JsHeap.defineOwnData thisArg (JsHeap.nameLiteral "readyState") (JsHeap.int 0L) |> ignore
                dispatchSimpleEvent thisArg (JsHeap.stringLiteral "play") |> ignore
            else
                JsHeap.set thisArg (JsHeap.nameLiteral "networkState") (JsHeap.int 2L) |> ignore
                JsHeap.defineOwnData thisArg (JsHeap.nameLiteral "readyState") (JsHeap.int 0L) |> ignore
                dispatchSimpleEvent thisArg (JsHeap.stringLiteral "play") |> ignore
            resolvedPromise (JsHeap.undefined())

    let mediaElementPause (thisArg: JsHeap.Value) =
        JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.mediaPendingPlay (JsHeap.bool false) |> ignore
        if (vmMode = JsHeap.bool true) then vmCall1 (JsHeap.nameLiteral "mediaPause") thisArg |> ignore
        else HostDom.mediaPause (handleOf thisArg) |> ignore
        if JsHeap.get thisArg (JsHeap.nameLiteral "paused") = JsHeap.bool true then
            JsHeap.undefined()
        else
            JsHeap.set thisArg (JsHeap.nameLiteral "paused") (JsHeap.bool true) |> ignore
            dispatchSimpleEvent thisArg (JsHeap.stringLiteral "pause")

    let mediaElementCanPlayType (_thisArg: JsHeap.Value) (mediaType: JsHeap.Value) =
        if mediaTypeSupported mediaType then
            JsHeap.stringLiteral "maybe"
        else
            JsHeap.stringLiteral ""

    let mediaElementNoop0 (_thisArg: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then JsHeap.throwValue (notSupportedErrorValue (JsHeap.stringLiteral "Wireless playback is not supported."))
        else JsHeap.undefined()

    let mediaElementNoop1 (_thisArg: JsHeap.Value) (_arg: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then JsHeap.throwValue (notSupportedErrorValue (JsHeap.stringLiteral "Presentation modes are not supported."))
        else JsHeap.undefined()

    let mediaElementGetVideoPlaybackQuality (_thisArg: JsHeap.Value) =
        JsObjectDef.ofValue<ThinElementBrand> (JsHeap.newObject())
        |> JsObjectDef.defineData (JsHeap.nameLiteral "totalVideoFrames") (JsHeap.int 0L)
        |> JsObjectDef.defineData (JsHeap.nameLiteral "droppedVideoFrames") (JsHeap.int 0L)
        |> JsObjectDef.defineData (JsHeap.nameLiteral "corruptedVideoFrames") (JsHeap.int 0L)
        |> JsObjectDef.value

    let elementSrcGetter (thisArg: JsHeap.Value) =
        resolveUrlAttributeValue (reflectedStringAttributeGetter thisArg (JsHeap.stringLiteral "src"))

    let elementSrcSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        let previousText = reflectedStringAttributeGetter thisArg (JsHeap.stringLiteral "src")
        let previousLinked = objectUrlTarget previousText
        let rawText = domStringValue value
        let text = resolveUrlAttributeValue rawText
        reflectedStringAttributeSetter thisArg (JsHeap.stringLiteral "src") rawText |> ignore
        JsHeap.set thisArg (JsHeap.nameLiteral "currentSrc") text |> ignore
        let linked = objectUrlTarget rawText
        if isMediaSource previousLinked && previousLinked <> linked then
            JsHeap.hiddenSet previousLinked JsHeap.HiddenSlot.mediaSourceDetached (JsHeap.bool true) |> ignore
            JsHeap.set previousLinked (JsHeap.nameLiteral "readyState") (JsHeap.stringLiteral "closed") |> ignore
            dispatchSimpleEvent previousLinked (JsHeap.stringLiteral "sourceclose") |> ignore
        if isMediaSource linked then
            JsHeap.hiddenSet linked JsHeap.HiddenSlot.mediaSourceDetached (JsHeap.bool false) |> ignore
            let mseId = JsHeap.hiddenGet linked JsHeap.HiddenSlot.mediaSourceId
            if JsHeap.kind mseId = JsHeap.ValueKind.number then
                if (vmMode = JsHeap.bool true) then vmCall2 (JsHeap.nameLiteral "mediaMseAttach") thisArg mseId |> ignore
                else HostDom.mediaMseAttach (handleOf thisArg) (JsHeap.intValue mseId) |> ignore
                if JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.mediaPendingPlay = JsHeap.bool true then
                    if (vmMode = JsHeap.bool true) then vmCall1 (JsHeap.nameLiteral "mediaPlay") thisArg |> ignore
                    else HostDom.mediaPlay (handleOf thisArg) |> ignore
            queueMediaSourceOpen linked |> ignore
        elif tagNameIsMedia (nodeTagLowerValue thisArg) then
            if JsHeap.stringLength text > 0L then
                JsHeap.set thisArg (JsHeap.nameLiteral "networkState") (JsHeap.int 2L) |> ignore
                JsHeap.defineOwnData thisArg (JsHeap.nameLiteral "readyState") (JsHeap.int 0L) |> ignore
                JsHeap.defineOwnData thisArg (JsHeap.nameLiteral "error") (JsHeap.null_()) |> ignore
            if (vmMode = JsHeap.bool true) then vmCall2 (JsHeap.nameLiteral "mediaLoadSrc") thisArg text |> ignore
            else HostDom.mediaLoadSrc (handleOf thisArg) (textChain text) |> ignore
        text

    let srcGetter (thisArg: JsHeap.Value) =
        elementSrcGetter thisArg
    let srcSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        elementSrcSetter thisArg value |> ignore
        JsHeap.undefined()

    // classList: a small object carrying the owner id in its own domNodeId slot;
    // add/remove enqueue (no crossing), contains/toggle are sync crossings.
    // DOMTokenList is iterable: its tokens are the whitespace-separated words of
    // the owner's class attribute, handed out through an Array Iterator.
    let classListTokens (thisArg: JsHeap.Value) =
        let owner = if (vmMode = JsHeap.bool true) then JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.domOwnerNode else thisArg
        let attr = attributeValueOrNullNode owner (JsHeap.stringLiteral "class")
        let text = if usable attr then attr else JsHeap.stringLiteral ""
        let result = JsHeap.newArray 0L
        let len = JsHeap.stringLength text
        let mutable start = -1L
        let mutable i = 0L
        while i <= len do
            let code = if i < len then JsHeap.stringCharCodeAt text i else 32L
            if code = 32L || code = 9L || code = 10L || code = 12L || code = 13L then
                if start >= 0L then
                    JsHeap.arrayPush result (JsHeap.stringSlice text start (i - start)) |> ignore
                    start <- -1L
            elif start < 0L then
                start <- i
            i <- i + 1L
        result
    let classListContains (thisArg: JsHeap.Value) (cls: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then
            let tokens = classListTokens thisArg
            let value = JsHeap.toString cls
            let mutable found = false
            let mutable i = 0L
            while not found && i < JsHeap.arrayLength tokens do
                found <- JsHeap.strictEquals (JsHeap.arrayGetIndex tokens i) value = JsHeap.bool true
                i <- i + 1L
            JsHeap.bool found
        else JsHeap.bool (DomRing.hasClass (idOf thisArg) (textChainId cls) <> 0L)
    let classListAdd (thisArg: JsHeap.Value) (cls: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then
            if classListContains thisArg cls <> JsHeap.bool true then
                let owner = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.domOwnerNode
                let previous = attributeValueOrNullNode owner (JsHeap.stringLiteral "class")
                let value =
                    if usable previous && JsHeap.stringLength previous > 0L then
                        JsHeap.concat (JsHeap.concat previous (JsHeap.stringLiteral " ")) (JsHeap.toString cls)
                    else JsHeap.toString cls
                elementSetAttribute owner (JsHeap.stringLiteral "class") value |> ignore
        else DomRing.push3 Layout.OP_ADD_CLASS (idOf thisArg) (textChainId cls) |> ignore
        JsHeap.undefined ()
    let classListRemove (thisArg: JsHeap.Value) (cls: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then
            let tokens = classListTokens thisArg
            let removed = JsHeap.toString cls
            let mutable value = JsHeap.stringLiteral ""
            let mutable i = 0L
            while i < JsHeap.arrayLength tokens do
                let token = JsHeap.arrayGetIndex tokens i
                if JsHeap.strictEquals token removed <> JsHeap.bool true then
                    if JsHeap.stringLength value > 0L then value <- JsHeap.concat value (JsHeap.stringLiteral " ")
                    value <- JsHeap.concat value token
                i <- i + 1L
            elementSetAttribute (JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.domOwnerNode) (JsHeap.stringLiteral "class") value |> ignore
        else DomRing.push3 Layout.OP_REMOVE_CLASS (idOf thisArg) (textChainId cls) |> ignore
        JsHeap.undefined ()
    let classListToggle (thisArg: JsHeap.Value) (cls: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then
            if classListContains thisArg cls = JsHeap.bool true then
                classListRemove thisArg cls |> ignore
                JsHeap.bool false
            else
                classListAdd thisArg cls |> ignore
                JsHeap.bool true
        else JsHeap.bool (DomRing.toggleClass (idOf thisArg) (textChainId cls) <> 0L)

    let classListValues (thisArg: JsHeap.Value) =
        JsHeap.call0
            (JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.arrayIteratorFunction)
            (classListTokens thisArg)

    let classListProto =
        JsObjectDef.ofValue<ThinElementBrand> (JsHeap.newObject())
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "values") (JsHeap.nameLiteral "values") classListValues
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "@@1") (JsHeap.nameLiteral "[Symbol.iterator]") classListValues
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "add") (JsHeap.nameLiteral "DOMTokenList.add") classListAdd
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "remove") (JsHeap.nameLiteral "DOMTokenList.remove") classListRemove
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "contains") (JsHeap.nameLiteral "DOMTokenList.contains") classListContains
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "toggle") (JsHeap.nameLiteral "DOMTokenList.toggle") classListToggle
        |> JsObjectDef.value

    // Cached per-wrapper in the (legacy-numbered, surface-disjoint) classListOwner slot.
    let classListGetter (thisArg: JsHeap.Value) =
        let existing = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.classListOwner
        if isObjectLike existing then existing
        else
            let cl = JsHeap.newObjectWithPrototype classListProto
            if (vmMode = JsHeap.bool true) then JsHeap.hiddenSet cl JsHeap.HiddenSlot.domOwnerNode thisArg |> ignore
            else JsHeap.hiddenSet cl JsHeap.HiddenSlot.domNodeId (JsHeap.int (idOf thisArg)) |> ignore
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.classListOwner cl |> ignore
            cl

    // A method read from a style Proxy receives the wrapper as `this`; private
    // style data is on its ordinary target, never in the Proxy's handler slot.
    let styleTarget (value: JsHeap.Value) =
        let target = JsHeap.proxyTarget value
        if isObjectLike target then target else value
    let styleNode (value: JsHeap.Value) =
        let target = styleTarget value
        if (vmMode = JsHeap.bool true) then JsHeap.hiddenGet target JsHeap.HiddenSlot.domOwnerNode
        else target
    let thinStyleSetProperty (thisArg: JsHeap.Value) (name: JsHeap.Value) (value: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then
            if JsHeap.hiddenGet (styleTarget thisArg) JsHeap.HiddenSlot.styleComputed = JsHeap.bool true then
                JsHeap.throwValue (typeErrorValue (JsHeap.stringLiteral "Cannot modify computed style")) |> ignore
            else vmCall3 (JsHeap.nameLiteral "styleSet") (styleNode thisArg) (JsHeap.toString name) (JsHeap.toString value) |> ignore
        else DomRing.push4 Layout.OP_SET_STYLE (idOf (styleNode thisArg)) (textChainId name) (textChainId value) |> ignore
        JsHeap.undefined ()

    let thinStyleGetPropertyValue (thisArg: JsHeap.Value) (name: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then
            if JsHeap.hiddenGet (styleTarget thisArg) JsHeap.HiddenSlot.styleComputed = JsHeap.bool true then
                vmCall2 (JsHeap.nameLiteral "getComputedStyle") (styleNode thisArg) (JsHeap.toString name)
            else vmCall2 (JsHeap.nameLiteral "styleGet") (styleNode thisArg) (JsHeap.toString name)
        else textFromChain (DomRing.styleGet (idOf (styleNode thisArg)) (textChainId name))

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
        if (vmMode = JsHeap.bool true) && JsHeap.hiddenGet target JsHeap.HiddenSlot.styleComputed = JsHeap.bool true then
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

    // Cached per-wrapper in the styleOwner slot (legacy-numbered, surface-disjoint).
    let styleGetter (thisArg: JsHeap.Value) =
        let existing = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.styleOwner
        if isObjectLike existing then existing
        else
            let target =
                JsObjectDef.ofValue<ThinElementBrand> (JsHeap.newObject ())
                |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "setProperty") (JsHeap.nameLiteral "CSSStyleDeclaration.setProperty") thinStyleSetProperty
                |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getPropertyValue") (JsHeap.nameLiteral "CSSStyleDeclaration.getPropertyValue") thinStyleGetPropertyValue
                |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "removeProperty") (JsHeap.nameLiteral "CSSStyleDeclaration.removeProperty") thinStyleRemoveProperty
                |> JsObjectDef.value
            if (vmMode = JsHeap.bool true) then JsHeap.hiddenSet target JsHeap.HiddenSlot.domOwnerNode thisArg |> ignore
            else JsHeap.hiddenSet target JsHeap.HiddenSlot.domNodeId (JsHeap.int (idOf thisArg)) |> ignore
            let handler = JsHeap.newObjectWithPrototype (JsHeap.null_ ())
            JsHeap.set handler (JsHeap.nameLiteral "get") (JsHeap.functionValue thinStyleGet (JsHeap.nameLiteral "ThinStyle.[[Get]]")) |> ignore
            JsHeap.set handler (JsHeap.nameLiteral "set") (JsHeap.functionValue thinStyleSet (JsHeap.nameLiteral "ThinStyle.[[Set]]")) |> ignore
            JsHeap.set handler (JsHeap.nameLiteral "has") (JsHeap.functionValue thinStyleHas (JsHeap.nameLiteral "ThinStyle.[[Has]]")) |> ignore
            let proxy = JsHeap.proxyCreate target handler
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.styleOwner proxy |> ignore
            proxy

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
            let owner = if (vmMode = JsHeap.bool true) then JsHeap.hiddenGet target JsHeap.HiddenSlot.domOwnerNode else target
            let value = attributeValueOrNullNode owner (datasetAttrName prop)
            if usable value then value else JsHeap.undefined ()
        else
            JsHeap.undefined ()

    let thinDatasetSet (_thisArg: JsHeap.Value) (target: JsHeap.Value) (prop: JsHeap.Value) (value: JsHeap.Value) (_receiver: JsHeap.Value) =
        if JsHeap.kind prop = JsHeap.ValueKind.string && datasetIsValidPropName prop then
            // Through the element's own setAttribute so attributeChangedCallback
            // observers see dataset writes like any other attribute write.
            let owner = if (vmMode = JsHeap.bool true) then JsHeap.hiddenGet target JsHeap.HiddenSlot.domOwnerNode else wrapNodeId (idOf target)
            elementSetAttribute owner (datasetAttrName prop) value |> ignore
        else
            JsHeap.setByValue target prop value |> ignore
        JsHeap.bool true

    let thinDatasetHas (_thisArg: JsHeap.Value) (target: JsHeap.Value) (prop: JsHeap.Value) =
        let direct = JsHeap.getByValue target prop
        if usable direct then JsHeap.bool true
        elif JsHeap.kind prop = JsHeap.ValueKind.string && datasetIsValidPropName prop then
            let owner = if (vmMode = JsHeap.bool true) then JsHeap.hiddenGet target JsHeap.HiddenSlot.domOwnerNode else target
            JsHeap.bool (usable (attributeValueOrNullNode owner (datasetAttrName prop)))
        else
            JsHeap.bool false

    let datasetGetter (thisArg: JsHeap.Value) =
        let existing = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.datasetOwner
        if isObjectLike existing then existing
        else
            let target = JsHeap.newObject ()
            if (vmMode = JsHeap.bool true) then JsHeap.hiddenSet target JsHeap.HiddenSlot.domOwnerNode thisArg |> ignore
            else JsHeap.hiddenSet target JsHeap.HiddenSlot.domNodeId (JsHeap.int (idOf thisArg)) |> ignore
            let handler = JsHeap.newObjectWithPrototype (JsHeap.null_ ())
            JsHeap.set handler (JsHeap.nameLiteral "get") (JsHeap.functionValue thinDatasetGet (JsHeap.nameLiteral "DOMStringMap.[[Get]]")) |> ignore
            JsHeap.set handler (JsHeap.nameLiteral "set") (JsHeap.functionValue thinDatasetSet (JsHeap.nameLiteral "DOMStringMap.[[Set]]")) |> ignore
            JsHeap.set handler (JsHeap.nameLiteral "has") (JsHeap.functionValue thinDatasetHas (JsHeap.nameLiteral "DOMStringMap.[[HasProperty]]")) |> ignore
            let proxy = JsHeap.proxyCreate target handler
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.datasetOwner proxy |> ignore
            proxy

    // Script state is VM-owned and must not be reflected into author attributes:
    // such writes would be visible to scripts and MutationObserver. The managed
    // development path keeps its existing attribute-backed load markers.
    let elementReadyStateGetter (thisArg: JsHeap.Value) =
        if stringValueEquals (nodeTagLowerValue thisArg) (JsHeap.stringLiteral "script") then
            if (vmMode = JsHeap.bool true) then vmCall1 (JsHeap.nameLiteral "scriptReadyState") thisArg
            elif stringValueEquals (attributeValueOrNullNode thisArg (JsHeap.stringLiteral "data-loaded")) (JsHeap.stringLiteral "true")
                 || stringValueEquals (attributeValueOrNullNode thisArg (JsHeap.stringLiteral "data-error")) (JsHeap.stringLiteral "true") then
                JsHeap.stringLiteral "complete"
            else JsHeap.stringLiteral "loading"
        else JsHeap.undefined()

    // Node basics.
    let nodeTypeGetter (thisArg: JsHeap.Value) =
        JsHeap.int (nodeKindValue thisArg)

    let tagNameGetter (thisArg: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then vmCall1 (JsHeap.nameLiteral "tagName") thisArg
        else textFromChain (DomRing.tagName (idOf thisArg))

    let localNameGetter (thisArg: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then
            let namespaceUri = vmCall1 (JsHeap.nameLiteral "namespace") thisArg
            let tag = tagNameGetter thisArg
            if stringValueEquals namespaceUri (JsHeap.stringLiteral "http://www.w3.org/1999/xhtml") then lowerText tag
            else localNameFromQualifiedName tag
        else
            let stored = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.domLocalName
            if JsHeap.kind stored = JsHeap.ValueKind.string then stored else tagNameGetter thisArg

    let namespaceUriGetter (thisArg: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then vmCall1 (JsHeap.nameLiteral "namespace") thisArg
        else
            let stored = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.namespaceUri
            if JsHeap.kind stored = JsHeap.ValueKind.string then stored else JsHeap.stringLiteral "http://www.w3.org/1999/xhtml"

    let prefixGetter (thisArg: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then
            let tag = tagNameGetter thisArg
            let mutable index = 0L
            let mutable colon = -1L
            while index < JsHeap.stringLength tag && colon < 0L do
                if JsHeap.stringCharCodeAt tag index = 58L then colon <- index
                index <- index + 1L
            if colon > 0L then JsHeap.stringSlice tag 0L colon else JsHeap.null_()
        else JsHeap.null_()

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
        if (vmMode = JsHeap.bool true) then
            vmNode (vmCall3 (JsHeap.nameLiteral "sibling") node (JsHeap.int step) (JsHeap.bool elementsOnly))
        else
            let mutable nodeId = idOf node
            let mutable result = JsHeap.null_()
            let mutable searching = true
            while searching do
                let packed = if step > 0L then DomRing.nextSibling nodeId else DomRing.prevSibling nodeId
                if packed <= 0L then searching <- false
                elif not elementsOnly || (packed >>> 32) = 1L then
                    result <- wrapPacked packed
                    searching <- false
                else nodeId <- packed &&& 0xFFFFFFFFL
            result

    let nextSiblingGetter (thisArg: JsHeap.Value) = siblingOf thisArg 1L false
    let previousSiblingGetter (thisArg: JsHeap.Value) = siblingOf thisArg -1L false
    let nextElementSiblingGetter (thisArg: JsHeap.Value) = siblingOf thisArg 1L true
    let previousElementSiblingGetter (thisArg: JsHeap.Value) = siblingOf thisArg -1L true

    let elementRemoveChild (thisArg: JsHeap.Value) (child: JsHeap.Value) =
        customElementsDisconnectSubtree child |> ignore
        if (vmMode = JsHeap.bool true) then vmCall2 (JsHeap.nameLiteral "removeChild") thisArg child |> ignore
        else DomRing.push2 Layout.OP_REMOVE (idOf child) |> ignore
        child

    let elementReplaceChild (thisArg: JsHeap.Value) (newChild: JsHeap.Value) (oldChild: JsHeap.Value) =
        customElementsDisconnectSubtree oldChild |> ignore
        if (vmMode = JsHeap.bool true) then
            vmCall3 (JsHeap.nameLiteral "insertBefore") thisArg newChild oldChild |> ignore
            vmCall2 (JsHeap.nameLiteral "removeChild") thisArg oldChild |> ignore
        else
            DomRing.push4 Layout.OP_INSERT_BEFORE (idOf thisArg) (idOf newChild) (idOf oldChild) |> ignore
            DomRing.push2 Layout.OP_REMOVE (idOf oldChild) |> ignore
        customElementsConnectSubtree newChild |> ignore
        oldChild

    let elementHasAttribute (thisArg: JsHeap.Value) (name: JsHeap.Value) =
        JsHeap.bool (usable (attributeValueOrNullNode thisArg name))

    let elementHasAttributeNS (thisArg: JsHeap.Value) (_ns: JsHeap.Value) (localName: JsHeap.Value) =
        elementHasAttribute thisArg (localNameFromQualifiedName localName)

    let elementAttachShadow (thisArg: JsHeap.Value) (init: JsHeap.Value) =
        let existing = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.shadowRoot
        if usable existing then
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
                if (vmMode = JsHeap.bool true) then vmNode (vmCall2 (JsHeap.nameLiteral "attachShadow") thisArg normalizedMode)
                else
                    let hostId = idOf thisArg
                    DomRing.hasAttribute hostId (textChainId (JsHeap.stringLiteral "__thin_dom_flush__")) |> ignore
                    let shadowHandle = HostDom.createShadowRoot (textChain normalizedMode)
                    let shadowId = DomRing.handleToId (HostDom.id shadowHandle)
                    let root = wrapId shadowRootProtoValue shadowId
                    HostDom.attachShadowRoot (HostDom.nodeHandle (DomRing.idToHandle hostId)) shadowHandle |> ignore
                    root
            if isObjectLike shadowRoot then JsHeap.setPrototype shadowRoot shadowRootProtoValue |> ignore
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.shadowRoot shadowRoot |> ignore
            JsHeap.hiddenSet shadowRoot JsHeap.HiddenSlot.shadowHost thisArg |> ignore
            JsHeap.hiddenSet shadowRoot JsHeap.HiddenSlot.shadowMode normalizedMode |> ignore
            JsObjectDef.ofValue<ThinShadowRootBrand> shadowRoot
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "host") thisArg false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "mode") normalizedMode false true true
            |> JsObjectDef.value
            |> ignore
            shadowRoot

    let elementShadowRootGetter (thisArg: JsHeap.Value) =
        let root = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.shadowRoot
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

    let rec equalNodeTrees (left: JsHeap.Value) (right: JsHeap.Value) =
        if left = right then true
        else
            let kind = nodeKindValue left
            let mutable equal = kind = nodeKindValue right
            if equal && (kind = 3L || kind = 8L) then
                equal <- stringValueEquals (textContentGetter left) (textContentGetter right)
            elif equal && kind = 1L then
                let leftNs = namespaceUriGetter left
                let rightNs = namespaceUriGetter right
                equal <- stringValueEquals (tagNameGetter left) (tagNameGetter right)
                         && (leftNs = rightNs || (usable leftNs && usable rightNs && stringValueEquals leftNs rightNs))
                if equal then
                    let names = attributeNamesArray left
                    let count = JsHeap.arrayLength names
                    equal <- count = JsHeap.arrayLength (attributeNamesArray right)
                    let mutable i = 0L
                    while equal && i < count do
                        let name = JsHeap.arrayGetIndex names i
                        let value = attributeValueOrNullNode right name
                        equal <- usable value && stringValueEquals (attributeValueOrNullNode left name) value
                        i <- i + 1L
            if equal then
                let count = childCountValue left
                equal <- count = childCountValue right
                let mutable i = 0L
                while equal && i < count do
                    equal <- equalNodeTrees (childAtValue left i) (childAtValue right i)
                    i <- i + 1L
            equal

    let nodeIsEqualNode (thisArg: JsHeap.Value) (other: JsHeap.Value) =
        if isUndefinedOrNull other then JsHeap.bool false
        elif not (isObjectLike other)
             || (if vmMode = JsHeap.bool true then JsHeap.hiddenGet other JsHeap.HiddenSlot.domInitialized <> JsHeap.bool true
                 else idOf other = 0L) then
            JsHeap.throwValue (typeErrorValue (JsHeap.stringLiteral "Expected a Node"))
        else JsHeap.bool (equalNodeTrees thisArg other)

    let nodeContains (thisArg: JsHeap.Value) (other: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then vmCall2 (JsHeap.nameLiteral "contains") thisArg other
        else JsHeap.bool (DomRing.containsNode (idOf thisArg) (idOf other) <> 0L)

    let isConnectedGetter (thisArg: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then vmCall1 (JsHeap.nameLiteral "isConnected") thisArg
        else JsHeap.bool (DomRing.isConnected (idOf thisArg) <> 0L)

    let nodeCloneNode (thisArg: JsHeap.Value) (deep: JsHeap.Value) =
        let deepI =
            let k = JsHeap.kind deep
            if k = JsHeap.ValueKind.true_ then 1L
            elif k = JsHeap.ValueKind.number && JsHeap.intValue deep <> 0L then 1L
            else 0L
        if (vmMode = JsHeap.bool true) then vmNode (vmCall2 (JsHeap.nameLiteral "cloneNode") thisArg (JsHeap.bool (deepI <> 0L)))
        else wrapPacked (DomRing.cloneNode (idOf thisArg) deepI)

    let templateContentGetter (thisArg: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then vmCall1 (JsHeap.nameLiteral "templateContent") thisArg
        else
            let fragId = DomRing.templateContent (idOf thisArg)
            if fragId > 0L then wrapId documentFragmentProtoValue fragId else JsHeap.undefined ()

    let documentImportNode (_thisArg: JsHeap.Value) (node: JsHeap.Value) (deep: JsHeap.Value) =
        nodeCloneNode node deep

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

    // --- distribute members across the chain at their spec-correct homes, so
    //     polyfill patching (e.g. ShadyDOM wrapping Node.prototype.appendChild)
    //     intercepts the same methods our wrappers resolve. ---
    JsObjectDef.ofValue<ThinEventTargetBrand> eventTargetProtoValue
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "addEventListener") (JsHeap.nameLiteral "EventTarget.addEventListener") thinAddEventListener
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "removeEventListener") (JsHeap.nameLiteral "EventTarget.removeEventListener") thinRemoveEventListener
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "dispatchEvent") (JsHeap.nameLiteral "EventTarget.dispatchEvent") thinDispatchEvent
    |> JsObjectDef.value
    |> ignore

    JsObjectDef.ofValue<ThinNodeBrand> nodeProtoValue
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "appendChild") (JsHeap.nameLiteral "Node.appendChild") elementAppendChild
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "insertBefore") (JsHeap.nameLiteral "Node.insertBefore") elementInsertBefore
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "removeChild") (JsHeap.nameLiteral "Node.removeChild") elementRemoveChild
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "replaceChild") (JsHeap.nameLiteral "Node.replaceChild") elementReplaceChild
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
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "nodeName") (JsHeap.functionValue tagNameGetter (JsHeap.nameLiteral "Node.nodeName.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "firstChild") (JsHeap.functionValue firstChildGetter (JsHeap.nameLiteral "Node.firstChild.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "lastChild") (JsHeap.functionValue lastChildGetter (JsHeap.nameLiteral "Node.lastChild.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "nextSibling") (JsHeap.functionValue nextSiblingGetter (JsHeap.nameLiteral "Node.nextSibling.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "previousSibling") (JsHeap.functionValue previousSiblingGetter (JsHeap.nameLiteral "Node.previousSibling.get")) true true
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "cloneNode") (JsHeap.nameLiteral "Node.cloneNode") nodeCloneNode
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "contains") (JsHeap.nameLiteral "Node.contains") nodeContains
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "isEqualNode") (JsHeap.nameLiteral "Node.isEqualNode") nodeIsEqualNode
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
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "setAttributeNS") (JsHeap.nameLiteral "Element.setAttributeNS") elementSetAttributeNS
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
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "remove") (JsHeap.nameLiteral "Element.remove") elementRemove
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "querySelector") (JsHeap.nameLiteral "Element.querySelector") elementQuerySelector
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "querySelectorAll") (JsHeap.nameLiteral "Element.querySelectorAll") elementQuerySelectorAll
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "matches") (JsHeap.nameLiteral "Element.matches") elementMatches
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "closest") (JsHeap.nameLiteral "Element.closest") elementClosest
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "matchesSelector") (JsHeap.nameLiteral "Element.matchesSelector") elementMatches
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "webkitMatchesSelector") (JsHeap.nameLiteral "Element.webkitMatchesSelector") elementMatches
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "mozMatchesSelector") (JsHeap.nameLiteral "Element.mozMatchesSelector") elementMatches
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "msMatchesSelector") (JsHeap.nameLiteral "Element.msMatchesSelector") elementMatches
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "oMatchesSelector") (JsHeap.nameLiteral "Element.oMatchesSelector") elementMatches
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "insertAdjacentHTML") (JsHeap.nameLiteral "Element.insertAdjacentHTML") elementInsertAdjacentHtml
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getElementsByTagName") (JsHeap.nameLiteral "Element.getElementsByTagName") elementGetElementsByTagName
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getElementsByClassName") (JsHeap.nameLiteral "Element.getElementsByClassName") elementGetElementsByClassName
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "load") (JsHeap.nameLiteral "HTMLMediaElement.load") mediaElementLoad
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "play") (JsHeap.nameLiteral "HTMLMediaElement.play") mediaElementPlay
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "pause") (JsHeap.nameLiteral "HTMLMediaElement.pause") mediaElementPause
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "canPlayType") (JsHeap.nameLiteral "HTMLMediaElement.canPlayType") mediaElementCanPlayType
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "webkitShowPlaybackTargetPicker") (JsHeap.nameLiteral "HTMLMediaElement.webkitShowPlaybackTargetPicker") mediaElementNoop0
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "webkitSetPresentationMode") (JsHeap.nameLiteral "HTMLMediaElement.webkitSetPresentationMode") mediaElementNoop1
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "children") (JsHeap.functionValue childrenGetter (JsHeap.nameLiteral "Element.children.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "childElementCount") (JsHeap.functionValue childElementCountGetter (JsHeap.nameLiteral "Element.childElementCount.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "firstElementChild") (JsHeap.functionValue firstElementChildGetter (JsHeap.nameLiteral "Element.firstElementChild.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "lastElementChild") (JsHeap.functionValue lastElementChildGetter (JsHeap.nameLiteral "Element.lastElementChild.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "nextElementSibling") (JsHeap.functionValue nextElementSiblingGetter (JsHeap.nameLiteral "Element.nextElementSibling.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "previousElementSibling") (JsHeap.functionValue previousElementSiblingGetter (JsHeap.nameLiteral "Element.previousElementSibling.get")) true true
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "innerHTML")
        (JsHeap.functionValue innerHtmlGetter (JsHeap.nameLiteral "Element.innerHTML.get"))
        (JsHeap.functionValue innerHtmlSetter (JsHeap.nameLiteral "Element.innerHTML.set"))
        true true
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
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "focus") (JsHeap.nameLiteral "HTMLElement.focus") elementFocusNoop
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "blur") (JsHeap.nameLiteral "HTMLElement.blur") elementFocusNoop
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "outerHTML")
        (JsHeap.functionValue outerHtmlGetter (JsHeap.nameLiteral "Element.outerHTML.get"))
        (JsHeap.functionValue outerHtmlSetter (JsHeap.nameLiteral "Element.outerHTML.set"))
        true true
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
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "classList") (JsHeap.functionValue classListGetter (JsHeap.nameLiteral "Element.classList.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "dataset") (JsHeap.functionValue datasetGetter (JsHeap.nameLiteral "HTMLElement.dataset.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "readyState") (JsHeap.functionValue elementReadyStateGetter (JsHeap.nameLiteral "Element.readyState.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "tagName") (JsHeap.functionValue tagNameGetter (JsHeap.nameLiteral "Element.tagName.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "localName") (JsHeap.functionValue localNameGetter (JsHeap.nameLiteral "Element.localName.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "namespaceURI") (JsHeap.functionValue namespaceUriGetter (JsHeap.nameLiteral "Element.namespaceURI.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "prefix") (JsHeap.functionValue prefixGetter (JsHeap.nameLiteral "Element.prefix.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "shadowRoot") (JsHeap.functionValue elementShadowRootGetter (JsHeap.nameLiteral "Element.shadowRoot.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "content") (JsHeap.functionValue templateContentGetter (JsHeap.nameLiteral "HTMLTemplateElement.content.get")) true true
    |> JsObjectDef.value
    |> ignore
    if (vmMode = JsHeap.bool true) then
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

    // The managed development path retains its legacy canvas probe surface.
    // The VM does not advertise a drawable context without a real renderer.
    let stubGetImageData (_thisArg: JsHeap.Value) (_x: JsHeap.Value) (_y: JsHeap.Value) (_w: JsHeap.Value) (_h: JsHeap.Value) =
        let data = JsHeap.newArray 4L
        JsHeap.arraySet data 0L (JsHeap.int 0L) |> ignore
        JsHeap.arraySet data 1L (JsHeap.int 0L) |> ignore
        JsHeap.arraySet data 2L (JsHeap.int 0L) |> ignore
        JsHeap.arraySet data 3L (JsHeap.int 0L) |> ignore
        JsObjectDef.ofValue<ThinElementBrand> (JsHeap.newObject ())
        |> JsObjectDef.defineData (JsHeap.nameLiteral "data") data
        |> JsObjectDef.value

    let stubNoop4 (_thisArg: JsHeap.Value) (_a: JsHeap.Value) (_b: JsHeap.Value) (_c: JsHeap.Value) (_d: JsHeap.Value) =
        JsHeap.undefined ()

    let elementGetContext (thisArg: JsHeap.Value) (_kind: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then
            JsHeap.throwValue (notSupportedErrorValue (JsHeap.stringLiteral "Canvas rendering is not available in this VM."))
        else
            let existing = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.canvasContext2d
            if isObjectLike existing then existing
            else
                let ctx =
                    JsObjectDef.ofValue<ThinElementBrand> (JsHeap.newObject ())
                    |> JsObjectDef.defineData (JsHeap.nameLiteral "fillStyle") (JsHeap.stringLiteral "")
                    |> JsObjectDef.defineData (JsHeap.nameLiteral "strokeStyle") (JsHeap.stringLiteral "")
                    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "fillRect") (JsHeap.nameLiteral "CanvasStub.fillRect") stubNoop4
                    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "clearRect") (JsHeap.nameLiteral "CanvasStub.clearRect") stubNoop4
                    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getImageData") (JsHeap.nameLiteral "CanvasStub.getImageData") stubGetImageData
                    |> JsObjectDef.value
                JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.canvasContext2d ctx |> ignore
                ctx

    JsObjectDef.ofValue<ThinHTMLElementBrand> htmlElementProtoValue
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "style") (JsHeap.functionValue styleGetter (JsHeap.nameLiteral "HTMLElement.style.get")) true true
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getContext") (JsHeap.nameLiteral "HTMLCanvasElement.getContext") elementGetContext
    |> JsObjectDef.value
    |> ignore
    if (vmMode = JsHeap.bool true) then
        JsObjectDef.ofValue<ThinElementBrand> elementProtoChainValue
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "style") (JsHeap.functionValue styleGetter (JsHeap.nameLiteral "Element.style.get")) true true
        |> JsObjectDef.value
        |> ignore


    JsObjectDef.ofValue<ThinHTMLMediaElementBrand> htmlMediaElementProtoValue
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
    |> JsObjectDef.value
    |> ignore

    if not (vmMode = JsHeap.bool true) then
        HostDom.setNodeForHandleCallback
            (JsHeap.functionValue thinNodeForHandle (JsHeap.nameLiteral "ThinDom.nodeForHandle"))
        |> ignore

    // --- document (creates enqueue; reads delegate, flushing first) ---
    let strEqualsLower5 (v: JsHeap.Value) (c0: int64) (c1: int64) (c2: int64) (c3: int64) (c4: int64) =
        let s = JsHeap.toString v
        JsHeap.stringLength s = 5L
        && (JsHeap.stringCharCodeAt s 0L ||| 32L) = c0
        && (JsHeap.stringCharCodeAt s 1L ||| 32L) = c1
        && (JsHeap.stringCharCodeAt s 2L ||| 32L) = c2
        && (JsHeap.stringCharCodeAt s 3L ||| 32L) = c3
        && (JsHeap.stringCharCodeAt s 4L ||| 32L) = c4

    let documentCreateElement (thisArg: JsHeap.Value) (tag: JsHeap.Value) =
        let tagText = JsHeap.toString tag
        let ns = JsHeap.stringLiteral "http://www.w3.org/1999/xhtml"
        let result =
            if (vmMode = JsHeap.bool true) then vmCall3 (JsHeap.nameLiteral "createElement") thisArg tagText ns
            else wrapId (mediaPrototypeForTag tagText) (DomRing.create Layout.OP_CREATE_ELEMENT (textChainId tag))
        if not (vmMode = JsHeap.bool true) then
            JsHeap.hiddenSet result JsHeap.HiddenSlot.domLocalName tagText |> ignore
            JsHeap.hiddenSet result JsHeap.HiddenSlot.namespaceUri ns |> ignore
            if tagNameIsMedia tagText then initMediaElementSurface result |> ignore
        customElementsUpgradeRoot result |> ignore
        result

    let documentCreateTextNode (thisArg: JsHeap.Value) (text: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then vmCall2 (JsHeap.nameLiteral "createTextNode") thisArg (JsHeap.toString text)
        else wrapId textProto (DomRing.create Layout.OP_CREATE_TEXT (textChainId text))

    let documentGetElementById (thisArg: JsHeap.Value) (idStr: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then vmCall2 (JsHeap.nameLiteral "getElementById") thisArg (JsHeap.toString idStr)
        else wrapNodeId (DomRing.getElementById (textChainId idStr))

    let documentQuerySelector (thisArg: JsHeap.Value) (selector: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then elementQuerySelector thisArg selector
        else wrapNodeId (DomRing.querySelector (textChainId selector))

    let documentBodyGetter (thisArg: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then elementQuerySelector thisArg (JsHeap.stringLiteral "body")
        else wrapNodeId (DomRing.read 4L)

    let documentElementGetter (thisArg: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then
            let mutable index = 0L
            let count = childCountValue thisArg
            let mutable found = JsHeap.null_()
            while index < count && not (isObjectLike found) do
                let child = childAtValue thisArg index
                if isObjectLike child && nodeKindValue child = 1L then found <- child
                index <- index + 1L
            found
        else wrapNodeId (DomRing.read 5L)

    let documentHeadGetter (thisArg: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then elementQuerySelector thisArg (JsHeap.stringLiteral "head")
        else wrapNodeId (DomRing.read 6L)

    let documentNodeTypeGetter (_thisArg: JsHeap.Value) =
        JsHeap.int 9L

    let documentNodeNameGetter (_thisArg: JsHeap.Value) =
        JsHeap.stringLiteral "#document"

    let documentNullGetter (_thisArg: JsHeap.Value) =
        JsHeap.null_()

    let documentCreateDocumentFragment (thisArg: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then vmCall1 (JsHeap.nameLiteral "createFragment") thisArg
        else wrapId documentFragmentProtoValue (DomRing.create Layout.OP_CREATE_FRAGMENT 0L)

    let documentQuerySelectorAll (thisArg: JsHeap.Value) (selector: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then queryAllToArray thisArg 0L selector
        else queryAllToArray (wrapNodeId (DomRing.read 5L)) 0L selector

    let documentGetElementsByTagName (thisArg: JsHeap.Value) (tag: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then queryAllToArray thisArg 1L tag
        else queryAllToArray (wrapNodeId (DomRing.read 5L)) 1L tag

    let documentGetElementsByClassName (thisArg: JsHeap.Value) (cls: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then queryAllToArray thisArg 2L cls
        else queryAllToArray (wrapNodeId (DomRing.read 5L)) 2L cls

    let documentCreateComment (thisArg: JsHeap.Value) (text: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then vmCall2 (JsHeap.nameLiteral "createComment") thisArg (JsHeap.toString text)
        else wrapId textProto (DomRing.create Layout.OP_CREATE_COMMENT (textChainId text))

    // Namespace is stored on the JS wrapper; the managed model keeps the same
    // lightweight tag/attribute storage.
    let documentCreateElementNS (thisArg: JsHeap.Value) (ns: JsHeap.Value) (tag: JsHeap.Value) =
        let tagText = JsHeap.toString tag
        let result =
            if (vmMode = JsHeap.bool true) then vmCall3 (JsHeap.nameLiteral "createElement") thisArg tagText (if isUndefinedOrNull ns then JsHeap.null_() else JsHeap.toString ns)
            else wrapId (mediaPrototypeForTag tagText) (DomRing.create Layout.OP_CREATE_ELEMENT (textChainId tag))
        if not (vmMode = JsHeap.bool true) then
            JsHeap.hiddenSet result JsHeap.HiddenSlot.domLocalName tagText |> ignore
            JsHeap.hiddenSet result JsHeap.HiddenSlot.namespaceUri (JsHeap.toString ns) |> ignore
            if tagNameIsMedia tagText then initMediaElementSurface result |> ignore
        customElementsUpgradeRoot result |> ignore
        result

    let documentReadyStateGetter (thisArg: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then vmCall1 (JsHeap.nameLiteral "readyState") thisArg
        else
            let state = HostDom.readyState ()
            if state <= 0L then JsHeap.stringLiteral "loading"
            elif state = 1L then JsHeap.stringLiteral "interactive"
            else JsHeap.stringLiteral "complete"

    let documentHiddenGetter (_thisArg: JsHeap.Value) =
        JsHeap.bool false

    let documentVisibilityStateGetter (_thisArg: JsHeap.Value) =
        JsHeap.stringLiteral "visible"

    let documentCurrentScriptGetter (thisArg: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then vmCall1 (JsHeap.nameLiteral "currentScript") thisArg
        else wrapNodeId (DomRing.handleToId (HostDom.id (HostDom.currentScriptHandle ())))

    // Cookie: enough surface for feature checks (string ops never throw).
    let documentCookieGetter (_thisArg: JsHeap.Value) = JsHeap.stringLiteral ""
    let documentCookieSetter (_thisArg: JsHeap.Value) (_value: JsHeap.Value) = JsHeap.undefined ()

    // The thin document overlays the legacy document object, so keep the common
    // document URL aliases wired to the already-published global Location object.
    let documentLocationGetter (_thisArg: JsHeap.Value) =
        JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "location")

    let documentUrlGetter (_thisArg: JsHeap.Value) =
        locationComponent 1L

    let documentDefaultViewGetter (_thisArg: JsHeap.Value) =
        JsHeap.globalThis()

    let documentTagCollection (document: JsHeap.Value) (tag: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then queryAllToArray document 1L tag
        else queryAllToArray (wrapNodeId (DomRing.read 5L)) 1L tag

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

    let documentHasFocus (_thisArg: JsHeap.Value) =
        JsHeap.bool false

    let documentTitleElement (document: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then elementQuerySelector document (JsHeap.stringLiteral "title")
        else wrapNodeId (DomRing.querySelector (textChainId (JsHeap.stringLiteral "title")))

    let documentTitleGetter (thisArg: JsHeap.Value) =
        let title = documentTitleElement thisArg
        if usable title then textContentGetter title else JsHeap.stringLiteral ""

    let documentTitleSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        let title = documentTitleElement thisArg
        if usable title then
            textContentSetter title value |> ignore
        JsHeap.undefined()

    // An inert document on the DOM ring: a detached <html> with <head> and <body>, whose
    // creates enqueue normally but whose nodes stay detached, which is exactly inert
    // semantics (ShadyDOM parses template content through one of these; jQuery's start-up
    // test writes body.innerHTML; DOMParser documents are read through body / querySelector).
    let inertRoot (thisArg: JsHeap.Value) = JsHeap.get thisArg (JsHeap.nameLiteral "documentElement")
    let inertQuerySelector (thisArg: JsHeap.Value) (selector: JsHeap.Value) =
        elementQuerySelector (inertRoot thisArg) selector
    let inertQuerySelectorAll (thisArg: JsHeap.Value) (selector: JsHeap.Value) =
        queryAllToArray (inertRoot thisArg) 0L selector
    let inertGetElementsByTagName (thisArg: JsHeap.Value) (tag: JsHeap.Value) =
        queryAllToArray (inertRoot thisArg) 1L tag
    let inertGetElementsByClassName (thisArg: JsHeap.Value) (cls: JsHeap.Value) =
        queryAllToArray (inertRoot thisArg) 2L cls
    let inertGetElementById (thisArg: JsHeap.Value) (idStr: JsHeap.Value) =
        let selector =
            JsHeap.concat (JsHeap.concat (JsHeap.stringLiteral "[id=\"") (JsHeap.toString idStr)) (JsHeap.stringLiteral "\"]")
        elementQuerySelector (inertRoot thisArg) selector

    let ringInertDocument () =
        let document = JsHeap.get (JsHeap.globalThis ()) (JsHeap.nameLiteral "document")
        let html = documentCreateElement document (JsHeap.stringLiteral "html")
        let head = documentCreateElement document (JsHeap.stringLiteral "head")
        let body = documentCreateElement document (JsHeap.stringLiteral "body")
        elementAppendChild html head |> ignore
        elementAppendChild html body |> ignore
        JsObjectDef.ofValue<ThinDocumentBrand> (JsHeap.newObject ())
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "createElement") (JsHeap.nameLiteral "InertDocument.createElement") documentCreateElement
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "createElementNS") (JsHeap.nameLiteral "InertDocument.createElementNS") documentCreateElementNS
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "createTextNode") (JsHeap.nameLiteral "InertDocument.createTextNode") documentCreateTextNode
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "createComment") (JsHeap.nameLiteral "InertDocument.createComment") documentCreateComment
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "createDocumentFragment") (JsHeap.nameLiteral "InertDocument.createDocumentFragment") documentCreateDocumentFragment
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "querySelector") (JsHeap.nameLiteral "InertDocument.querySelector") inertQuerySelector
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "querySelectorAll") (JsHeap.nameLiteral "InertDocument.querySelectorAll") inertQuerySelectorAll
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getElementsByTagName") (JsHeap.nameLiteral "InertDocument.getElementsByTagName") inertGetElementsByTagName
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getElementsByClassName") (JsHeap.nameLiteral "InertDocument.getElementsByClassName") inertGetElementsByClassName
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getElementById") (JsHeap.nameLiteral "InertDocument.getElementById") inertGetElementById
        |> JsObjectDef.defineData (JsHeap.nameLiteral "documentElement") html
        |> JsObjectDef.defineData (JsHeap.nameLiteral "head") head
        |> JsObjectDef.defineData (JsHeap.nameLiteral "body") body
        |> JsObjectDef.defineData (JsHeap.nameLiteral "nodeType") (JsHeap.int 9L)
        |> JsObjectDef.defineData (JsHeap.nameLiteral "nodeName") (JsHeap.stringLiteral "#document")
        |> JsObjectDef.defineData (JsHeap.nameLiteral "namespaceURI") (JsHeap.stringLiteral "http://www.w3.org/1999/xhtml")
        |> JsObjectDef.value

    // On the ring a parsed document is an inert one with the markup parsed into its body
    // (head content included: the fragment parser keeps title / meta / style elements).
    let domParserParseFromString (_thisArg: JsHeap.Value) (html: JsHeap.Value) (_mimeType: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then vmCall2 (JsHeap.nameLiteral "parseHtml") (JsHeap.get vmOperations (JsHeap.nameLiteral "document")) (JsHeap.toString html)
        else
            let document = ringInertDocument ()
            innerHtmlSetter (JsHeap.get document (JsHeap.nameLiteral "body")) html |> ignore
            document

    let implementationCreateHTMLDocument (_thisArg: JsHeap.Value) (_title: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then
            vmCall2 (JsHeap.nameLiteral "parseHtml") (JsHeap.get vmOperations (JsHeap.nameLiteral "document"))
                (JsHeap.stringLiteral "<!doctype html><html><head></head><body></body></html>")
        else ringInertDocument ()

    let implementationObj =
        JsObjectDef.ofValue<ThinDocumentBrand> (JsHeap.newObject ())
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "createHTMLDocument") (JsHeap.nameLiteral "DOMImplementation.createHTMLDocument") implementationCreateHTMLDocument
        |> JsObjectDef.value

    // document.contains(node) = is the node attached to this document's tree.
    let documentContains (thisArg: JsHeap.Value) (node: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then vmCall2 (JsHeap.nameLiteral "contains") thisArg node
        else JsHeap.bool (DomRing.isConnected (idOf node) <> 0L)
    let documentWrite (thisArg: JsHeap.Value) (html: JsHeap.Value) =
        vmCall2 (JsHeap.nameLiteral "documentWrite") thisArg (JsHeap.toString html) |> ignore
        JsHeap.undefined()

    // Listeners live on the THIN document itself: both the bubble path
    // (documentEventTarget() resolves through the global, which the thin
    // install replaces) and lifecycle dispatch reach this object.
    let documentAddEventListener (thisArg: JsHeap.Value) (eventType: JsHeap.Value) (listener: JsHeap.Value) (options: JsHeap.Value) =
        thinAddEventListener thisArg eventType listener options

    let documentRemoveEventListener (thisArg: JsHeap.Value) (eventType: JsHeap.Value) (listener: JsHeap.Value) (options: JsHeap.Value) =
        thinRemoveEventListener thisArg eventType listener options

    let documentDispatchEvent (thisArg: JsHeap.Value) (eventObj: JsHeap.Value) =
        thinDispatchEvent thisArg eventObj

    let documentObj =
        let sharedDocument = if (vmMode = JsHeap.bool true) then JsHeap.get vmOperations (JsHeap.nameLiteral "document") else JsHeap.newObjectWithPrototype documentProtoValue
        if (vmMode = JsHeap.bool true) then JsHeap.setPrototype sharedDocument documentProtoValue |> ignore
        JsObjectDef.ofValue<ThinDocumentBrand> sharedDocument
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "createElement") (JsHeap.nameLiteral "Document.createElement") documentCreateElement
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "createTextNode") (JsHeap.nameLiteral "Document.createTextNode") documentCreateTextNode
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getElementById") (JsHeap.nameLiteral "Document.getElementById") documentGetElementById
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "querySelector") (JsHeap.nameLiteral "Document.querySelector") documentQuerySelector
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "querySelectorAll") (JsHeap.nameLiteral "Document.querySelectorAll") documentQuerySelectorAll
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getElementsByTagName") (JsHeap.nameLiteral "Document.getElementsByTagName") documentGetElementsByTagName
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getElementsByClassName") (JsHeap.nameLiteral "Document.getElementsByClassName") documentGetElementsByClassName
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "createDocumentFragment") (JsHeap.nameLiteral "Document.createDocumentFragment") documentCreateDocumentFragment
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "createComment") (JsHeap.nameLiteral "Document.createComment") documentCreateComment
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "importNode") (JsHeap.nameLiteral "Document.importNode") documentImportNode
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "contains") (JsHeap.nameLiteral "Document.contains") documentContains
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "createElementNS") (JsHeap.nameLiteral "Document.createElementNS") documentCreateElementNS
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
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "location") (JsHeap.functionValue documentLocationGetter (JsHeap.nameLiteral "Document.location.get")) true true
        |> JsObjectDef.defineData (JsHeap.nameLiteral "implementation") implementationObj
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "documentElement") (JsHeap.functionValue documentElementGetter (JsHeap.nameLiteral "Document.documentElement.get")) true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "scrollingElement") (JsHeap.functionValue documentElementGetter (JsHeap.nameLiteral "Document.scrollingElement.get")) true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "head") (JsHeap.functionValue documentHeadGetter (JsHeap.nameLiteral "Document.head.get")) true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "nodeType") (JsHeap.functionValue documentNodeTypeGetter (JsHeap.nameLiteral "Document.nodeType.get")) true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "nodeName") (JsHeap.functionValue documentNodeNameGetter (JsHeap.nameLiteral "Document.nodeName.get")) true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "ownerDocument") (JsHeap.functionValue documentNullGetter (JsHeap.nameLiteral "Document.ownerDocument.get")) true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "parentNode") (JsHeap.functionValue documentNullGetter (JsHeap.nameLiteral "Document.parentNode.get")) true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "parentElement") (JsHeap.functionValue documentNullGetter (JsHeap.nameLiteral "Document.parentElement.get")) true true
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "addEventListener") (JsHeap.nameLiteral "Document.addEventListener") documentAddEventListener
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "removeEventListener") (JsHeap.nameLiteral "Document.removeEventListener") documentRemoveEventListener
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "dispatchEvent") (JsHeap.nameLiteral "Document.dispatchEvent") documentDispatchEvent
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "body") (JsHeap.functionValue documentBodyGetter (JsHeap.nameLiteral "Document.body.get")) true true
        |> JsObjectDef.value

    JsObjectDef.ofValue<ThinDocumentBrand> documentProtoValue
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "createElement") (JsHeap.nameLiteral "Document.createElement") documentCreateElement
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "createTextNode") (JsHeap.nameLiteral "Document.createTextNode") documentCreateTextNode
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getElementById") (JsHeap.nameLiteral "Document.getElementById") documentGetElementById
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "querySelector") (JsHeap.nameLiteral "Document.querySelector") documentQuerySelector
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "querySelectorAll") (JsHeap.nameLiteral "Document.querySelectorAll") documentQuerySelectorAll
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getElementsByTagName") (JsHeap.nameLiteral "Document.getElementsByTagName") documentGetElementsByTagName
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getElementsByClassName") (JsHeap.nameLiteral "Document.getElementsByClassName") documentGetElementsByClassName
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "createDocumentFragment") (JsHeap.nameLiteral "Document.createDocumentFragment") documentCreateDocumentFragment
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "createComment") (JsHeap.nameLiteral "Document.createComment") documentCreateComment
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "importNode") (JsHeap.nameLiteral "Document.importNode") documentImportNode
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "contains") (JsHeap.nameLiteral "Document.contains") documentContains
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "createElementNS") (JsHeap.nameLiteral "Document.createElementNS") documentCreateElementNS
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
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "location") (JsHeap.functionValue documentLocationGetter (JsHeap.nameLiteral "Document.location.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "documentElement") (JsHeap.functionValue documentElementGetter (JsHeap.nameLiteral "Document.documentElement.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "scrollingElement") (JsHeap.functionValue documentElementGetter (JsHeap.nameLiteral "Document.scrollingElement.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "head") (JsHeap.functionValue documentHeadGetter (JsHeap.nameLiteral "Document.head.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "body") (JsHeap.functionValue documentBodyGetter (JsHeap.nameLiteral "Document.body.get")) true true
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "addEventListener") (JsHeap.nameLiteral "Document.addEventListener") documentAddEventListener
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "removeEventListener") (JsHeap.nameLiteral "Document.removeEventListener") documentRemoveEventListener
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "dispatchEvent") (JsHeap.nameLiteral "Document.dispatchEvent") documentDispatchEvent
    |> JsObjectDef.value
    |> ignore
    if (vmMode = JsHeap.bool true) then
        JsObjectDef.ofValue<ThinDocumentBrand> documentProtoValue
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "write") (JsHeap.nameLiteral "Document.write") documentWrite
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
            JsHeap.call0 ctor element |> ignore
            customElementInvokeExistingAttributeCallbacks element ctor |> ignore
            if isConnectedGetter element = JsHeap.bool true then
                customElementConnected element |> ignore
        element

    let customElementUpgradeRootByName (root: JsHeap.Value) (name: JsHeap.Value) (ctor: JsHeap.Value) =
        if isFunction ctor && isObjectLike root then
            if ((vmMode = JsHeap.bool true) || idOf root > 0L) && elementMatches root name = JsHeap.bool true then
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

    let urlCtor (thisArg: JsHeap.Value) (urlValue: JsHeap.Value) (baseValue: JsHeap.Value) =
        let self = constructorTarget thisArg (JsHeap.nameLiteral "URL")
        let raw = resolveUrlConstructorValue urlValue baseValue
        let queryStart = stringIndexOfCharFrom raw 63L 0L
        let hashStart = stringIndexOfCharFrom raw 35L 0L
        let searchEnd = if hashStart >= 0L then hashStart else JsHeap.stringLength raw
        let search =
            if queryStart >= 0L && queryStart < searchEnd then JsHeap.stringSlice raw queryStart (searchEnd - queryStart)
            else JsHeap.stringLiteral ""
        let searchParams = urlSearchParamsCtor (JsHeap.newObjectWithPrototype (prototypeForGlobal (JsHeap.nameLiteral "URLSearchParams"))) search
        let protocol = urlProtocol raw
        let host = urlHost raw
        JsObjectDef.ofValue<ThinURLBrand> self
        |> JsObjectDef.defineData (JsHeap.nameLiteral "href") raw
        |> JsObjectDef.defineData (JsHeap.nameLiteral "protocol") protocol
        |> JsObjectDef.defineData (JsHeap.nameLiteral "host") host
        |> JsObjectDef.defineData (JsHeap.nameLiteral "hostname") (urlHostname raw)
        |> JsObjectDef.defineData (JsHeap.nameLiteral "pathname") (urlPathname raw)
        |> JsObjectDef.defineData (JsHeap.nameLiteral "search") search
        |> JsObjectDef.defineData (JsHeap.nameLiteral "hash") (urlHash raw)
        |> JsObjectDef.defineData (JsHeap.nameLiteral "searchParams") searchParams
        |> JsObjectDef.defineData (JsHeap.nameLiteral "origin")
            (if JsHeap.stringLength protocol > 0L && JsHeap.stringLength host > 0L then
                JsHeap.concat (JsHeap.concat protocol (JsHeap.stringLiteral "//")) host
             else
                locationComponent 9L)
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
                    if (vmMode = JsHeap.bool true) && JsHeap.arrayLength mutationObservers = 1L then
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
        if (vmMode = JsHeap.bool true) && i > 0L && JsHeap.arrayLength remaining = 0L then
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
                        let mutable ancestor = parentEventTargetOf target
                        let mutable matchFound = false
                        let mutable guard = 0L
                        while isObjectLike ancestor && not matchFound && guard < 1024L do
                            if ancestor = root then matchFound <- true
                            else ancestor <- parentEventTargetOf ancestor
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
        if (vmMode = JsHeap.bool true) && JsHeap.arrayLength mutationObservers > 0L then
            vmCall1 (JsHeap.nameLiteral "setMutationRecording") (JsHeap.bool false) |> ignore
        mutationObservers <- JsHeap.newArray 0L
        if vmMode = JsHeap.bool true then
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
        let owner = JsHeap.hiddenGet (styleTarget thisArg) JsHeap.HiddenSlot.styleOwner
        if (vmMode = JsHeap.bool true) then vmCall2 (JsHeap.nameLiteral "getComputedStyle") (styleNode thisArg) (JsHeap.toString name)
        else
            let handle = if isObjectLike owner then handleOf owner else HostDom.nodeHandle 0L
            textFromChain (HostDom.getComputedStylePropertyChain handle (textChain name))

    let computedStyleNoop2 (thisArg: JsHeap.Value) (name: JsHeap.Value) (value: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then thinStyleSetProperty thisArg name value
        else JsHeap.undefined()

    let windowGetComputedStyle (_thisArg: JsHeap.Value) (element: JsHeap.Value) (_pseudo: JsHeap.Value) =
        let style =
            JsObjectDef.ofValue<ThinElementBrand> (JsHeap.newObject())
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getPropertyValue") (JsHeap.nameLiteral "CSSStyleDeclaration.getPropertyValue") computedStyleGetPropertyValue
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "setProperty") (JsHeap.nameLiteral "CSSStyleDeclaration.setProperty") computedStyleNoop2
            |> JsObjectDef.value
        JsHeap.hiddenSet style JsHeap.HiddenSlot.styleOwner element |> ignore
        JsHeap.hiddenSet style JsHeap.HiddenSlot.styleComputed (JsHeap.bool true) |> ignore
        if (vmMode = JsHeap.bool true) then
            JsHeap.hiddenSet style JsHeap.HiddenSlot.domOwnerNode element |> ignore
            let handler = JsHeap.newObjectWithPrototype (JsHeap.null_ ())
            JsHeap.set handler (JsHeap.nameLiteral "get") (JsHeap.functionValue thinStyleGet (JsHeap.nameLiteral "ComputedStyle.[[Get]]")) |> ignore
            JsHeap.set handler (JsHeap.nameLiteral "set") (JsHeap.functionValue thinStyleSet (JsHeap.nameLiteral "ComputedStyle.[[Set]]")) |> ignore
            JsHeap.set handler (JsHeap.nameLiteral "has") (JsHeap.functionValue thinStyleHas (JsHeap.nameLiteral "ComputedStyle.[[Has]]")) |> ignore
            JsHeap.proxyCreate style handler
        else style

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

    let identity1 (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
        value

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

    let mediaCapabilitiesDecodingInfo (_thisArg: JsHeap.Value) (config: JsHeap.Value) =
        let supportedTrack (track: JsHeap.Value) =
            if isObjectLike track then
                let contentType = JsHeap.get track (JsHeap.nameLiteral "contentType")
                usable contentType && mediaTypeSupported contentType
            else
                false
        let supported =
            if isObjectLike config then
                let configType = lowerText (JsHeap.get config (JsHeap.nameLiteral "type"))
                let typeOk =
                    stringValueStartsWith configType (JsHeap.stringLiteral "media-source")
                    || stringValueStartsWith configType (JsHeap.stringLiteral "file")
                let video = JsHeap.get config (JsHeap.nameLiteral "video")
                let audio = JsHeap.get config (JsHeap.nameLiteral "audio")
                let hasVideo = isObjectLike video
                let hasAudio = isObjectLike audio
                typeOk
                && (hasVideo || hasAudio)
                && (not hasVideo || supportedTrack video)
                && (not hasAudio || supportedTrack audio)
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

    let storageData (thisArg: JsHeap.Value) =
        let existing = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.storageData
        if isObjectLike existing then
            existing
        else
            let created = JsHeap.newObject()
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.storageData created |> ignore
            created

    let storageGetItem (thisArg: JsHeap.Value) (keyValue: JsHeap.Value) =
        let value = JsHeap.getOwnValueByKey (storageData thisArg) (JsHeap.toString keyValue)
        if usable value then value else JsHeap.null_()

    let storageSetItem (thisArg: JsHeap.Value) (keyValue: JsHeap.Value) (value: JsHeap.Value) =
        let key = JsHeap.toString keyValue
        let text = JsHeap.toString value
        JsHeap.setByValue (storageData thisArg) key text |> ignore
        JsHeap.setByValue thisArg key text |> ignore
        JsHeap.undefined()

    let storageRemoveItem (thisArg: JsHeap.Value) (keyValue: JsHeap.Value) =
        let key = JsHeap.toString keyValue
        JsHeap.setByValue (storageData thisArg) key (JsHeap.undefined()) |> ignore
        JsHeap.setByValue thisArg key (JsHeap.undefined()) |> ignore
        JsHeap.undefined()

    let storageClear (thisArg: JsHeap.Value) =
        let data = storageData thisArg
        let keys = JsHeap.ownEnumerableStringKeys data
        let len = JsHeap.arrayLength keys
        let mutable i = 0L
        while i < len do
            let key = JsHeap.arrayGetIndex keys i
            JsHeap.setByValue data key (JsHeap.undefined()) |> ignore
            JsHeap.setByValue thisArg key (JsHeap.undefined()) |> ignore
            i <- i + 1L
        JsHeap.undefined()

    let storageLengthGetter (thisArg: JsHeap.Value) =
        let data = storageData thisArg
        let keys = JsHeap.ownEnumerableStringKeys data
        let len = JsHeap.arrayLength keys
        let mutable i = 0L
        let mutable count = 0L
        while i < len do
            if usable (JsHeap.getOwnValueByKey data (JsHeap.arrayGetIndex keys i)) then
                count <- count + 1L
            i <- i + 1L
        JsHeap.int count

    let storageKey (thisArg: JsHeap.Value) (index: JsHeap.Value) =
        let target = numericInt index
        let data = storageData thisArg
        let keys = JsHeap.ownEnumerableStringKeys data
        let len = JsHeap.arrayLength keys
        let mutable i = 0L
        let mutable count = 0L
        let mutable found = JsHeap.null_()
        while i < len do
            let key = JsHeap.arrayGetIndex keys i
            if usable (JsHeap.getOwnValueByKey data key) then
                if count = target then
                    found <- key
                count <- count + 1L
            i <- i + 1L
        found

    let createStorageObject () =
        let storage =
            JsObjectDef.defineDefault<ThinStorageBrand> [
                JsObjectDef.namedMethod (JsHeap.nameLiteral "getItem") (JsHeap.nameLiteral "Storage.getItem") storageGetItem
                JsObjectDef.namedMethod (JsHeap.nameLiteral "setItem") (JsHeap.nameLiteral "Storage.setItem") storageSetItem
                JsObjectDef.namedMethod (JsHeap.nameLiteral "removeItem") (JsHeap.nameLiteral "Storage.removeItem") storageRemoveItem
                JsObjectDef.namedMethod (JsHeap.nameLiteral "clear") (JsHeap.nameLiteral "Storage.clear") storageClear
                JsObjectDef.namedMethod (JsHeap.nameLiteral "key") (JsHeap.nameLiteral "Storage.key") storageKey
            ]
            |> JsObjectDef.defineGetter
                (JsHeap.nameLiteral "length")
                (JsHeap.functionValue storageLengthGetter (JsHeap.nameLiteral "Storage.length.get"))
                true
                true
            |> JsObjectDef.value
        JsHeap.hiddenSet storage JsHeap.HiddenSlot.storageData (JsHeap.newObject()) |> ignore
        storage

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

    let cryptoGetRandomValues (_thisArg: JsHeap.Value) (arrayValue: JsHeap.Value) =
        let len = numericInt (JsHeap.get arrayValue (JsHeap.nameLiteral "length"))
        let mutable i = 0L
        while i < len do
            let byteValue = ((i * 1103515245L) + 12345L) &&& 255L
            JsHeap.setByValue arrayValue (JsHeap.int i) (JsHeap.int byteValue) |> ignore
            i <- i + 1L
        arrayValue

    let cryptoRandomUuid (_thisArg: JsHeap.Value) =
        JsHeap.stringLiteral "00000000-0000-4000-8000-000000000000"

    let createCryptoObject () =
        JsObjectDef.defineDefault<ThinCryptoBrand> [
            JsObjectDef.namedMethod (JsHeap.nameLiteral "getRandomValues") (JsHeap.nameLiteral "crypto.getRandomValues") cryptoGetRandomValues
            JsObjectDef.namedMethod (JsHeap.nameLiteral "randomUUID") (JsHeap.nameLiteral "crypto.randomUUID") cryptoRandomUuid
        ]
        |> JsObjectDef.value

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

    let windowMatchMedia (_thisArg: JsHeap.Value) (query: JsHeap.Value) =
        let matches =
            if vmMode = JsHeap.bool true then vmCall1 (JsHeap.nameLiteral "matchMedia") query = JsHeap.bool true
            else HostDom.matchMedia (textChain query) <> 0L
        let list =
            JsObjectDef.defineDefault<ThinMediaQueryListBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "matches") (JsHeap.bool matches)
                JsObjectDef.data (JsHeap.nameLiteral "media") (JsHeap.toString query)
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

    let fontsLoad (_thisArg: JsHeap.Value) (_query: JsHeap.Value) =
        resolvedPromise (JsHeap.newArray 0L)

    let createFontsObject () =
        let ready = resolvedPromise (JsHeap.newArray 0L)
        JsObjectDef.defineDefault<ThinFontFaceSetBrand> [
            JsObjectDef.data (JsHeap.nameLiteral "ready") ready
            JsObjectDef.data (JsHeap.nameLiteral "status") (JsHeap.stringLiteral "loaded")
            JsObjectDef.namedMethod (JsHeap.nameLiteral "addEventListener") (JsHeap.nameLiteral "FontFaceSet.addEventListener") noop2
            JsObjectDef.namedMethod (JsHeap.nameLiteral "removeEventListener") (JsHeap.nameLiteral "FontFaceSet.removeEventListener") noop2
            JsObjectDef.namedMethod (JsHeap.nameLiteral "dispatchEvent") (JsHeap.nameLiteral "FontFaceSet.dispatchEvent") returnFalse0
            JsObjectDef.namedMethod (JsHeap.nameLiteral "check") (JsHeap.nameLiteral "FontFaceSet.check") returnTrue0
            JsObjectDef.namedMethod (JsHeap.nameLiteral "load") (JsHeap.nameLiteral "FontFaceSet.load") fontsLoad
        ]
        |> JsObjectDef.value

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

    let dynamicImportStub (_thisArg: JsHeap.Value) (_specifier: JsHeap.Value) =
        resolvedPromise (JsHeap.undefined())

    let locationToString (thisArg: JsHeap.Value) =
        let overrideHref = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.locationHref
        if vmMode = JsHeap.bool true then locationComponent 1L
        elif usable overrideHref then JsHeap.toString overrideHref else locationComponent 1L

    let locationHrefGetter (thisArg: JsHeap.Value) =
        locationToString thisArg

    let locationHrefSetter (thisArg: JsHeap.Value) (href: JsHeap.Value) =
        let text = JsHeap.toString href
        JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.locationHref text |> ignore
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

    let locationReplace (thisArg: JsHeap.Value) (href: JsHeap.Value) =
        let text = JsHeap.toString href
        JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.locationHref text |> ignore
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
            let target = if vmMode = JsHeap.bool true then vmCall1 (JsHeap.nameLiteral "historyUrlChanged") url else url
            HostDom.history 1L 0L (textChain target) |> ignore
        JsHeap.undefined()

    let historyReplaceState (thisArg: JsHeap.Value) (state: JsHeap.Value) (_title: JsHeap.Value) (url: JsHeap.Value) =
        JsHeap.set thisArg (JsHeap.nameLiteral "state") state |> ignore
        if usable url then
            let target = if vmMode = JsHeap.bool true then vmCall1 (JsHeap.nameLiteral "historyUrlChanged") url else url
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

    // Parent-resolver hook for the event dispatch path (see parentEventTargetOf
    // in the legacy runtime): called as fn(target) -> parent wrapper or null.
    let thinParentOf (_thisArg: JsHeap.Value) (node: JsHeap.Value) =
        wrapNodeId (DomRing.parent (idOf node))

    // Registry id -> HandleTable handle, callable from thin runtime helpers.
    let thinIdToHandle (_thisArg: JsHeap.Value) (idVal: JsHeap.Value) =
        JsHeap.int (DomRing.idToHandle (JsHeap.intValue idVal))

    let installThinDomInteropHooks (target: JsHeap.Value) =
        if isObjectLike target then
            JsHeap.hiddenSet target JsHeap.HiddenSlot.domThinParentFn
                (JsHeap.functionValue thinParentOf (JsHeap.nameLiteral "ThinDom.parentOf"))
            |> ignore
            JsHeap.hiddenSet target JsHeap.HiddenSlot.domThinIdToHandleFn
                (JsHeap.functionValue thinIdToHandle (JsHeap.nameLiteral "ThinDom.idToHandle"))
            |> ignore

    if not (vmMode = JsHeap.bool true) then installThinDomInteropHooks documentObj

    // TreeWalker traverses node values on both providers. Only the managed
    // provider translates those values to registry ids inside its primitives.
    let walkerShowAll (thisArg: JsHeap.Value) =
        JsHeap.intValue (JsHeap.get thisArg (JsHeap.nameLiteral "whatToShow")) <> 1L

    let walkerCurrent (thisArg: JsHeap.Value) =
        JsHeap.get thisArg (JsHeap.nameLiteral "currentNode")

    let walkerAccept (thisArg: JsHeap.Value) (node: JsHeap.Value) =
        isObjectLike node && (walkerShowAll thisArg || nodeKindValue node = 1L)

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
                while not (isObjectLike next) && ancestor <> root do
                    ancestor <- parentNodeGetter ancestor
                    if isObjectLike ancestor && ancestor <> root then next <- nextSiblingGetter ancestor
                    else next <- JsHeap.null_()
                current <- next
            if not (isObjectLike current) then searching <- false
            elif walkerAccept thisArg current then
                result <- current
                searching <- false
        walkerMove thisArg result

    let documentCreateTreeWalker (_thisArg: JsHeap.Value) (root: JsHeap.Value) (whatToShow: JsHeap.Value) (_filter: JsHeap.Value) (_expand: JsHeap.Value) =
        let mask =
            if JsHeap.kind whatToShow = JsHeap.ValueKind.number then JsHeap.intValue whatToShow else -1L
        JsObjectDef.ofValue<ThinDocumentBrand> (JsHeap.newObject ())
        |> JsObjectDef.defineData (JsHeap.nameLiteral "root") root
        |> JsObjectDef.defineData (JsHeap.nameLiteral "currentNode") root
        |> JsObjectDef.defineData (JsHeap.nameLiteral "whatToShow") (JsHeap.int mask)
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "parentNode") (JsHeap.nameLiteral "TreeWalker.parentNode") treeWalkerParentNode
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "firstChild") (JsHeap.nameLiteral "TreeWalker.firstChild") treeWalkerFirstChild
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "lastChild") (JsHeap.nameLiteral "TreeWalker.lastChild") treeWalkerLastChild
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "nextSibling") (JsHeap.nameLiteral "TreeWalker.nextSibling") treeWalkerNextSibling
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "previousSibling") (JsHeap.nameLiteral "TreeWalker.previousSibling") treeWalkerPreviousSibling
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "nextNode") (JsHeap.nameLiteral "TreeWalker.nextNode") treeWalkerNextNode
        |> JsObjectDef.value

    JsObjectDef.ofValue<ThinDocumentBrand> documentObj
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "createTreeWalker") (JsHeap.nameLiteral "Document.createTreeWalker") documentCreateTreeWalker
    |> JsObjectDef.value
    |> ignore
    JsObjectDef.ofValue<ThinDocumentBrand> documentProtoValue
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "createTreeWalker") (JsHeap.nameLiteral "Document.createTreeWalker") documentCreateTreeWalker
    |> JsObjectDef.value
    |> ignore

    // ownerDocument / parentElement (late: they close over documentObj).
    let ownerDocumentGetter (thisArg: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then vmCall1 (JsHeap.nameLiteral "ownerDocument") thisArg
        else documentObj
    let nodeGetRootNode (thisArg: JsHeap.Value) =
        let mutable current = thisArg
        let mutable keepGoing = (vmMode = JsHeap.bool true) || idOf current > 0L
        let mutable guard = 0L
        while keepGoing && guard < 1024L do
            let parent = parentNodeGetter current
            if usable parent then
                current <- parent
                guard <- guard + 1L
            else keepGoing <- false
        if isShadowRootWrapper current then current
        elif (vmMode = JsHeap.bool true) then current
        elif idOf current > 0L && DomRing.isConnected (idOf current) <> 0L then documentObj
        else current
    let parentElementGetter (thisArg: JsHeap.Value) =
        if isShadowRootWrapper thisArg then JsHeap.null_()
        else
            let parent = parentNodeGetter thisArg
            if isObjectLike parent && nodeKindValue parent = 1L then parent else JsHeap.null_()
    JsObjectDef.ofValue<ThinNodeBrand> nodeProtoValue
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "ownerDocument") (JsHeap.functionValue ownerDocumentGetter (JsHeap.nameLiteral "Node.ownerDocument.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "parentElement") (JsHeap.functionValue parentElementGetter (JsHeap.nameLiteral "Node.parentElement.get")) true true
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getRootNode") (JsHeap.nameLiteral "Node.getRootNode") nodeGetRootNode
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
    let applyMediaState (_thisArg: JsHeap.Value) (node: JsHeap.Value) (readyState: JsHeap.Value)
                        (networkState: JsHeap.Value) (errorCode: JsHeap.Value) (message: JsHeap.Value) =
        JsHeap.defineOwnData node (JsHeap.nameLiteral "readyState") readyState |> ignore
        JsHeap.set node (JsHeap.nameLiteral "networkState") networkState |> ignore
        let error =
            if JsHeap.kind errorCode = JsHeap.ValueKind.number && JsHeap.intValue errorCode <> 0L then
                let value = JsHeap.newObject()
                JsHeap.defineOwnData value (JsHeap.nameLiteral "code") errorCode |> ignore
                JsHeap.defineOwnData value (JsHeap.nameLiteral "message") message |> ignore
                value
            else JsHeap.null_()
        JsHeap.defineOwnData node (JsHeap.nameLiteral "error") error |> ignore
        JsHeap.undefined()
    let dispatchInput (_thisArg: JsHeap.Value) (node: JsHeap.Value) (details: JsHeap.Value) =
        let eventType = JsHeap.get details (JsHeap.nameLiteral "type")
        let event = constructEvent eventType details
        let copyField name =
            let value = JsHeap.get details name
            if usable value then JsHeap.set event name value |> ignore
        copyField (JsHeap.nameLiteral "key")
        copyField (JsHeap.nameLiteral "shiftKey")
        copyField (JsHeap.nameLiteral "ctrlKey")
        copyField (JsHeap.nameLiteral "clientX")
        copyField (JsHeap.nameLiteral "clientY")
        copyField (JsHeap.nameLiteral "button")
        copyField (JsHeap.nameLiteral "relatedTarget")
        thinDispatchEvent node event
    let dispatchLifecycle (_thisArg: JsHeap.Value) (target: JsHeap.Value) (eventType: JsHeap.Value) (bubbles: JsHeap.Value) =
        let options = JsHeap.newObject()
        JsHeap.set options (JsHeap.nameLiteral "bubbles") bubbles |> ignore
        thinDispatchEvent target (constructEvent eventType options)
    let executeScript (_thisArg: JsHeap.Value) (source: JsHeap.Value) =
        JsHeap.executeClassicScript (textChainId source) classicSyntaxErrorFactory |> ignore
        if JsHeap.hasException() then
            reportDomError (JsHeap.takeException()) |> ignore
            JsHeap.bool false
        else JsHeap.bool true
    // The private VM operations table receives either inline text or the document's borrowed
    // body handle. The compiler consumes its own reference even when compilation fails.
    let scriptChain (source: JsHeap.Value) =
        if JsHeap.kind source = JsHeap.ValueKind.number then
            let id = JsHeap.intValue source
            if id > 0L && HostBuffer.retain (HostBuffer.ofInt id) = 0L then -1L else id
        else textChainId source
    let executePageScript (_thisArg: JsHeap.Value) (source: JsHeap.Value) =
        JsHeap.executePageScript (scriptChain source) classicSyntaxErrorFactory |> ignore
        if JsHeap.hasException() then
            reportDomError (JsHeap.takeException()) |> ignore
            JsHeap.bool false
        else JsHeap.bool true
    let executeModuleScript (_thisArg: JsHeap.Value) (source: JsHeap.Value) (url: JsHeap.Value) =
        let prefix = JsHeap.concat (JsHeap.toString url) (JsHeap.stringLiteral "\n")
        let tailId = scriptChain source
        let header = HostBuffer.fromString prefix
        // Append makes a new view retaining its components, not a VM string the size of the module.
        let payload =
            if HostBuffer.id header <= 0L || tailId < 0L then -1L
            else HostBuffer.id (HostBuffer.append header (HostBuffer.ofInt tailId))
        if HostBuffer.id header > 0L then HostBuffer.release header |> ignore
        if tailId > 0L then HostBuffer.release (HostBuffer.ofInt tailId) |> ignore
        JsHeap.executeModuleScript payload classicSyntaxErrorFactory |> ignore
        if JsHeap.hasException() then
            reportDomError (JsHeap.takeException()) |> ignore
            JsHeap.bool false
        else JsHeap.bool true
    let navigationPending (_thisArg: JsHeap.Value) =
        JsHeap.bool (HostTimer.vmHasNavigation() <> 0L)

    if (vmMode = JsHeap.bool true) then
        JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.domState vmOperations |> ignore
        JsHeap.set (JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.browserTimerState)
            (JsHeap.nameLiteral "__vmTurn") (JsHeap.bool true) |> ignore
        JsHeap.set vmOperations (JsHeap.nameLiteral "initializeNode")
            (JsHeap.functionValue initializeNode (JsHeap.nameLiteral "BrowserDom.initializeNode")) |> ignore
        JsHeap.set vmOperations (JsHeap.nameLiteral "attributeChanged")
            (JsHeap.functionValue inlineAttributeChanged (JsHeap.nameLiteral "BrowserDom.attributeChanged")) |> ignore
        JsHeap.set vmOperations (JsHeap.nameLiteral "record")
            (JsHeap.functionValue mutationRecord (JsHeap.nameLiteral "BrowserDom.recordMutation")) |> ignore
        JsHeap.set vmOperations (JsHeap.nameLiteral "checkpoint")
            (JsHeap.functionValue mutationCheckpoint (JsHeap.nameLiteral "BrowserDom.mutationCheckpoint")) |> ignore
        JsHeap.set vmOperations (JsHeap.nameLiteral "sampleIntersections")
            (JsHeap.functionValue sampleIntersections (JsHeap.nameLiteral "BrowserDom.sampleIntersections")) |> ignore
        JsHeap.set vmOperations (JsHeap.nameLiteral "teardown")
            (JsHeap.functionValue mutationTeardown (JsHeap.nameLiteral "BrowserDom.mutationTeardown")) |> ignore
        JsHeap.set vmOperations (JsHeap.nameLiteral "dispatchInput")
            (JsHeap.functionValue dispatchInput (JsHeap.nameLiteral "BrowserDom.dispatchInput")) |> ignore
        JsHeap.set vmOperations (JsHeap.nameLiteral "dispatchLifecycle")
            (JsHeap.functionValue dispatchLifecycle (JsHeap.nameLiteral "BrowserDom.dispatchLifecycle")) |> ignore
        JsHeap.set vmOperations (JsHeap.nameLiteral "applyMediaState")
            (JsHeap.functionValue applyMediaState (JsHeap.nameLiteral "BrowserDom.applyMediaState")) |> ignore
        JsHeap.set vmOperations (JsHeap.nameLiteral "executeScript")
            (JsHeap.functionValue executeScript (JsHeap.nameLiteral "BrowserDom.executeScript")) |> ignore
        JsHeap.set vmOperations (JsHeap.nameLiteral "executePageScript")
            (JsHeap.functionValue executePageScript (JsHeap.nameLiteral "BrowserDom.executePageScript")) |> ignore
        JsHeap.set vmOperations (JsHeap.nameLiteral "executeModuleScript")
            (JsHeap.functionValue executeModuleScript (JsHeap.nameLiteral "BrowserDom.executeModuleScript")) |> ignore
        JsHeap.set vmOperations (JsHeap.nameLiteral "navigationPending")
            (JsHeap.functionValue navigationPending (JsHeap.nameLiteral "BrowserDom.navigationPending")) |> ignore

    // ShadyDOM saves "native" window listener methods via the window's
    // prototype chain (window -> Window.prototype), which this engine's global
    // object doesn't have. ShadyDOM's own guard (`window.__shady_native_X ===
    // void 0 && ...`) makes pre-seeding them the sanctioned escape hatch.
    let windowAddEventListener = JsHeap.functionValue thinAddEventListener (JsHeap.nameLiteral "Window.addEventListener")
    let windowRemoveEventListener = JsHeap.functionValue thinRemoveEventListener (JsHeap.nameLiteral "Window.removeEventListener")
    let windowDispatchEvent = JsHeap.functionValue thinDispatchEvent (JsHeap.nameLiteral "Window.dispatchEvent")
    JsHeap.setGlobal (JsHeap.nameLiteral "addEventListener") windowAddEventListener |> ignore
    JsHeap.setGlobal (JsHeap.nameLiteral "removeEventListener") windowRemoveEventListener |> ignore
    JsHeap.setGlobal (JsHeap.nameLiteral "dispatchEvent") windowDispatchEvent |> ignore
    JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "addEventListener") windowAddEventListener |> ignore
    JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "removeEventListener") windowRemoveEventListener |> ignore
    JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "dispatchEvent") windowDispatchEvent |> ignore
    JsHeap.setGlobal (JsHeap.nameLiteral "__shady_native_addEventListener") windowAddEventListener |> ignore
    JsHeap.setGlobal (JsHeap.nameLiteral "__shady_native_removeEventListener") windowRemoveEventListener |> ignore
    JsHeap.setGlobal (JsHeap.nameLiteral "__shady_native_dispatchEvent") windowDispatchEvent |> ignore
    JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "__shady_native_addEventListener") windowAddEventListener |> ignore
    JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "__shady_native_removeEventListener") windowRemoveEventListener |> ignore
    JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "__shady_native_dispatchEvent") windowDispatchEvent |> ignore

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

    let historyObj =
        JsObjectDef.defineDefault<ThinHistoryBrand> [
            JsObjectDef.data (JsHeap.nameLiteral "length") (JsHeap.int 1L)
            JsObjectDef.data (JsHeap.nameLiteral "state") (JsHeap.null_())
            JsObjectDef.namedMethod (JsHeap.nameLiteral "back") (JsHeap.nameLiteral "History.back") historyBack
            JsObjectDef.namedMethod (JsHeap.nameLiteral "forward") (JsHeap.nameLiteral "History.forward") historyForward
            JsObjectDef.namedMethod (JsHeap.nameLiteral "go") (JsHeap.nameLiteral "History.go") historyGo
            JsObjectDef.namedMethod (JsHeap.nameLiteral "pushState") (JsHeap.nameLiteral "History.pushState") historyPushState
            JsObjectDef.namedMethod (JsHeap.nameLiteral "replaceState") (JsHeap.nameLiteral "History.replaceState") historyReplaceState
        ]
        |> JsObjectDef.value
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
        ]
        |> JsObjectDef.value
    publish (JsHeap.nameLiteral "navigator") navigatorObj |> ignore

    publish (JsHeap.nameLiteral "localStorage") (createStorageObject()) |> ignore
    publish (JsHeap.nameLiteral "sessionStorage") (createStorageObject()) |> ignore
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
    publish (JsHeap.nameLiteral "structuredClone") (JsHeap.functionValue identity1 (JsHeap.nameLiteral "window.structuredClone")) |> ignore
    publish (JsHeap.nameLiteral "crypto") (createCryptoObject()) |> ignore
    publish (JsHeap.nameLiteral "trustedTypes") (createTrustedTypesObject()) |> ignore
    publish (JsHeap.nameLiteral "matchMedia") (JsHeap.functionValue windowMatchMedia (JsHeap.nameLiteral "window.matchMedia")) |> ignore
    if vmMode = JsHeap.bool true then
        let widthGetter (_thisArg: JsHeap.Value) = vmCall0 (JsHeap.nameLiteral "viewportWidth")
        let heightGetter (_thisArg: JsHeap.Value) = vmCall0 (JsHeap.nameLiteral "viewportHeight")
        JsObjectDef.ofValue<ThinLocationBrand> globalObj
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "innerWidth") (JsHeap.functionValue widthGetter (JsHeap.nameLiteral "Window.innerWidth.get")) true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "innerHeight") (JsHeap.functionValue heightGetter (JsHeap.nameLiteral "Window.innerHeight.get")) true true
        |> JsObjectDef.value |> ignore
    else
        publish (JsHeap.nameLiteral "innerWidth") (JsHeap.int (HostDom.viewportWidth())) |> ignore
        publish (JsHeap.nameLiteral "innerHeight") (JsHeap.int (HostDom.viewportHeight())) |> ignore
    publish (JsHeap.nameLiteral "scrollTo") (JsHeap.functionValue windowScrollTo (JsHeap.nameLiteral "window.scrollTo")) |> ignore
    publish (JsHeap.nameLiteral "scroll") (JsHeap.functionValue windowScrollTo (JsHeap.nameLiteral "window.scroll")) |> ignore
    publish (JsHeap.nameLiteral "scrollBy") (JsHeap.functionValue windowScrollBy (JsHeap.nameLiteral "window.scrollBy")) |> ignore
    publish (JsHeap.nameLiteral "ytcsi") (createYtcsiObject()) |> ignore
    publish (JsHeap.nameLiteral "dynamicImportImpl") (JsHeap.functionValue dynamicImportStub (JsHeap.nameLiteral "dynamicImportImpl")) |> ignore
    publish (JsHeap.nameLiteral "jsInstanceOfOp") (JsHeap.functionValue quoteLangInstanceOf (JsHeap.nameLiteral "jsInstanceOfOp")) |> ignore
    JsHeap.defineOwnData documentObj (JsHeap.nameLiteral "fonts") (createFontsObject()) |> ignore

    // Publish the thin ctor globals (overwriting the legacy ones) so polyfill
    // prototype surgery and instanceof land on the protos thin wrappers use.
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
    publishCtor (JsHeap.nameLiteral "CustomElementRegistry") (JsClass.classConstructor customElementRegistryClass)
    publishCtor (JsHeap.nameLiteral "MutationObserver") (JsClass.classConstructor mutationObserverClass)
    if vmMode = JsHeap.bool true then
        publishCtor (JsHeap.nameLiteral "IntersectionObserver") (JsClass.classConstructor intersectionObserverClass)
        publishCtor (JsHeap.nameLiteral "IntersectionObserverEntry") (JsClass.classConstructor intersectionObserverEntryClass)
    JsHeap.setGlobal (JsHeap.nameLiteral "customElements") customElementsObject |> ignore
    JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "customElements") customElementsObject |> ignore
    JsHeap.setGlobal (JsHeap.nameLiteral "NodeFilter") nodeFilterObj |> ignore
    JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "NodeFilter") nodeFilterObj |> ignore
    let getComputedStyleFn = JsHeap.functionValue windowGetComputedStyle (JsHeap.nameLiteral "window.getComputedStyle")
    JsHeap.setGlobal (JsHeap.nameLiteral "getComputedStyle") getComputedStyleFn |> ignore
    JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "getComputedStyle") getComputedStyleFn |> ignore
    JsHeap.undefined ()
@>

let thinDomGlobalsQuotation : Expr<JsHeap.Value> =
    domGlobalsQuotation <@ JsHeap.undefined() @>

/// Installs the same DOM surface with direct shared-node operations. The table
/// must be installed before the quotation runs and may be removed afterwards:
/// every closure retains the provider as a traced JS value.
let vmDomGlobalsQuotation : Expr<JsHeap.Value> =
    domGlobalsQuotation <@ JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "__browserVmDomOperations") @>

let thinDomProbeQuotation : Expr<JsHeap.Value> = <@
    // Coerce a JS value to a string and copy it into a fresh shared-buffer chain;
    // returns the chain id the applier reads at flush.
    let textChainId (value: JsHeap.Value) =
        HostBuffer.id (HostBuffer.fromString (JsHeap.toString value))

    let createEl (_this: JsHeap.Value) (tag: JsHeap.Value) =
        JsHeap.int (DomRing.create Layout.OP_CREATE_ELEMENT (textChainId tag))

    let createText (_this: JsHeap.Value) (text: JsHeap.Value) =
        JsHeap.int (DomRing.create Layout.OP_CREATE_TEXT (textChainId text))

    let appendChild (_this: JsHeap.Value) (parent: JsHeap.Value) (child: JsHeap.Value) =
        DomRing.push3 Layout.OP_APPEND_CHILD (JsHeap.intValue parent) (JsHeap.intValue child) |> ignore
        child

    let setAttr (_this: JsHeap.Value) (node: JsHeap.Value) (name: JsHeap.Value) (value: JsHeap.Value) =
        DomRing.push4 Layout.OP_SET_ATTR (JsHeap.intValue node) (textChainId name) (textChainId value) |> ignore
        JsHeap.undefined ()

    let setText (_this: JsHeap.Value) (node: JsHeap.Value) (text: JsHeap.Value) =
        DomRing.push3 Layout.OP_SET_TEXT (JsHeap.intValue node) (textChainId text) |> ignore
        JsHeap.undefined ()

    // Header slot 4 = bodyIdAddr (HeaderBase + 32); the managed install seeds it.
    let bodyId (_this: JsHeap.Value) =
        JsHeap.int (DomRing.read 4L)

    JsHeap.setGlobal (JsHeap.nameLiteral "__domCreateEl") (JsHeap.functionValue createEl (JsHeap.nameLiteral "__domCreateEl")) |> ignore
    JsHeap.setGlobal (JsHeap.nameLiteral "__domCreateText") (JsHeap.functionValue createText (JsHeap.nameLiteral "__domCreateText")) |> ignore
    JsHeap.setGlobal (JsHeap.nameLiteral "__domAppendChild") (JsHeap.functionValue appendChild (JsHeap.nameLiteral "__domAppendChild")) |> ignore
    JsHeap.setGlobal (JsHeap.nameLiteral "__domSetAttr") (JsHeap.functionValue setAttr (JsHeap.nameLiteral "__domSetAttr")) |> ignore
    JsHeap.setGlobal (JsHeap.nameLiteral "__domSetText") (JsHeap.functionValue setText (JsHeap.nameLiteral "__domSetText")) |> ignore
    JsHeap.setGlobal (JsHeap.nameLiteral "__domBodyId") (JsHeap.functionValue bodyId (JsHeap.nameLiteral "__domBodyId")) |> ignore
    JsHeap.undefined ()
@>

/// The element interfaces (HTMLDivElement, HTMLIFrameElement, ...), each a function object whose
/// prototype is under HTMLElement.prototype, and the table of their prototypes by tag that the
/// thin DOM's wrappers take (mediaPrototypeForTag). Every HTML*Element name was HTMLElement itself,
/// so any element was an HTMLIFrameElement: webpack's style-loader (BBC) read the <head> as an
/// iframe, took its contentDocument and failed to find its style target. Its own small installer,
/// run after the thin DOM install: inside that one, the 34 interfaces made its compile 70% longer.
let elementInterfacesQuotation : Expr<JsHeap.Value> = <@
    let globalObj = JsHeap.globalThis ()
    let vmOperations = JsHeap.get globalObj (JsHeap.nameLiteral "__browserVmDomOperations")
    let vmMode = JsHeap.bool (JsHeap.kind vmOperations = JsHeap.ValueKind.object)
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
        let document = JsHeap.get globalObj (JsHeap.nameLiteral "document")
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
    // Both installers use this interface surface. In the VM the captured provider
    // reads image state on the actual node; only the managed branch uses ring ids.
    let imageStateOf (thisArg: JsHeap.Value) =
        if (vmMode = JsHeap.bool true) then
            let operation = JsHeap.get vmOperations (JsHeap.nameLiteral "imageState")
            if JsHeap.kind operation <> JsHeap.ValueKind.function_ then
                JsHeap.throwValue (JsHeap.stringLiteral "Missing shared DOM operation: imageState") |> ignore
            // The host sends a packed integer above the Smi range as an exact JS number.
            Float.toInt (JsHeap.float64Bits (JsHeap.call1 operation vmOperations thisArg))
        else
            let direct = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.domNodeId
            if JsHeap.kind direct = JsHeap.ValueKind.number && JsHeap.intValue direct > 0L then
                DomRing.imageState (JsHeap.intValue direct)
            else 0L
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
            let result = JsHeap.call2 ctor obj message name
            if JsHeap.kind result = JsHeap.ValueKind.object then result else obj
        else
            let err = JsHeap.newObject()
            JsHeap.set err (JsHeap.nameLiteral "name") name |> ignore
            JsHeap.set err (JsHeap.nameLiteral "message") message |> ignore
            err
    let imageDecode (thisArg: JsHeap.Value) =
        let promiseCtor = JsHeap.get globalObj (JsHeap.nameLiteral "Promise")
        let status = imageStateOf thisArg >>> 40
        if status = 2L then
            JsHeap.call1 (JsHeap.get promiseCtor (JsHeap.nameLiteral "resolve")) promiseCtor (JsHeap.undefined())
        elif status = 1L then
            let resolvers = JsHeap.call0 (JsHeap.get promiseCtor (JsHeap.nameLiteral "withResolvers")) promiseCtor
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
            JsHeap.call1 (JsHeap.get promiseCtor (JsHeap.nameLiteral "reject")) promiseCtor (imageEncodingError ())
    JsObjectDef.ofValue<ThinHTMLElementBrand> protoImage
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "complete") (JsHeap.functionValue imageComplete (JsHeap.nameLiteral "HTMLImageElement.complete.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "naturalWidth") (JsHeap.functionValue imageNaturalWidth (JsHeap.nameLiteral "HTMLImageElement.naturalWidth.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "naturalHeight") (JsHeap.functionValue imageNaturalHeight (JsHeap.nameLiteral "HTMLImageElement.naturalHeight.get")) true true
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "decode") (JsHeap.nameLiteral "HTMLImageElement.decode") imageDecode
    |> JsObjectDef.value
    |> ignore
    if vmMode = JsHeap.bool true then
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
    publishInterface (JsHeap.nameLiteral "HTMLTemplateElement") htmlTemplate
    JsHeap.defineOwnData table (JsHeap.nameLiteral "template") protoTemplate |> ignore
    publishInterface (JsHeap.nameLiteral "Image") htmlImage
    JsHeap.setGlobal (JsHeap.nameLiteral "__browserElementPrototypes") table |> ignore
    JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "__browserElementPrototypes") table |> ignore
    JsHeap.undefined ()
@>
