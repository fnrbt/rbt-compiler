/// GC-mode QuoteLang DOM surface.
///
/// This module owns the JS-visible DOM object graph. Managed code receives
/// only primitive host handles and immutable buffer-chain handles through
/// HostDom.
module Js.QuoteLang.BrowserDomRuntime

open Microsoft.FSharp.Quotations
module HostDom = Js.QuoteLang.HostDom
module HostCanvas = Js.QuoteLang.HostCanvas
module HostBuffer = Js.QuoteLang.HostBuffer
module HostTimer = Js.QuoteLang.HostTimer
module JsArgs = Js.QuoteLang.JsArgs
module JsClass = Js.QuoteLang.JsClass
module JsHeap = Js.QuoteLang.JsHeap
module JsObjectDef = Js.QuoteLang.JsObjectDef

type EventTargetBrand = EventTargetBrand
type DOMExceptionBrand = DOMExceptionBrand
type EventBrand = EventBrand
type CustomEventBrand = CustomEventBrand
type MouseEventBrand = MouseEventBrand
type KeyboardEventBrand = KeyboardEventBrand
type MessageEventBrand = MessageEventBrand
type InputEventBrand = InputEventBrand
type WheelEventBrand = WheelEventBrand
type NodeBrand = NodeBrand
type ElementBrand = ElementBrand
type HTMLElementBrand = HTMLElementBrand
type HTMLMediaElementBrand = HTMLMediaElementBrand
type HTMLVideoElementBrand = HTMLVideoElementBrand
type HTMLAudioElementBrand = HTMLAudioElementBrand
type TextBrand = TextBrand
type CommentBrand = CommentBrand
type DocumentFragmentBrand = DocumentFragmentBrand
type ShadowRootBrand = ShadowRootBrand
type RangeBrand = RangeBrand
type SelectionBrand = SelectionBrand
type DocumentBrand = DocumentBrand
type DomStateBrand = DomStateBrand
type DOMTokenListBrand = DOMTokenListBrand
type DOMStringMapBrand = DOMStringMapBrand
type CSSStyleDeclarationBrand = CSSStyleDeclarationBrand
type AttrBrand = AttrBrand
type WindowBrand = WindowBrand
type LocationBrand = LocationBrand
type HistoryBrand = HistoryBrand
type ScreenBrand = ScreenBrand
type NavigatorBrand = NavigatorBrand
type MediaCapabilitiesBrand = MediaCapabilitiesBrand
type BatteryManagerBrand = BatteryManagerBrand
type UserActivationBrand = UserActivationBrand
type NodeFilterBrand = NodeFilterBrand
type TreeWalkerBrand = TreeWalkerBrand
type DomRectBrand = DomRectBrand
type MutationObserverBrand = MutationObserverBrand
type CustomElementRegistryBrand = CustomElementRegistryBrand
type IntersectionObserverBrand = IntersectionObserverBrand
type IntersectionObserverEntryBrand = IntersectionObserverEntryBrand
type AnimationBrand = AnimationBrand
type AnimationEffectBrand = AnimationEffectBrand
type AnimationTimelineBrand = AnimationTimelineBrand
type DocumentTimelineBrand = DocumentTimelineBrand
type KeyframeEffectBrand = KeyframeEffectBrand
type MediaSourceBrand = MediaSourceBrand
type SourceBufferBrand = SourceBufferBrand
type BufferBrand = BufferBrand
type TimeRangesBrand = TimeRangesBrand
type VideoPlaybackQualityBrand = VideoPlaybackQualityBrand
type URLBrand = URLBrand
type URLSearchParamsBrand = URLSearchParamsBrand
type FormDataBrand = FormDataBrand
type BlobBrand = BlobBrand
type FileBrand = FileBrand
type FileReaderBrand = FileReaderBrand
type FileReaderJobBrand = FileReaderJobBrand
type DOMParserBrand = DOMParserBrand
type XMLSerializerBrand = XMLSerializerBrand
type DOMImplementationBrand = DOMImplementationBrand
type ParsedDocumentBrand = ParsedDocumentBrand
type ConsoleBrand = ConsoleBrand
type StorageBrand = StorageBrand
type CacheStorageBrand = CacheStorageBrand
type CacheBrand = CacheBrand
type CryptoBrand = CryptoBrand
type TrustedTypesBrand = TrustedTypesBrand
type TrustedTypePolicyBrand = TrustedTypePolicyBrand
type TextEncoderBrand = TextEncoderBrand
type TextDecoderBrand = TextDecoderBrand
type TextEncodeIntoResultBrand = TextEncodeIntoResultBrand
type AbortControllerBrand = AbortControllerBrand
type AbortSignalBrand = AbortSignalBrand
type MediaQueryListBrand = MediaQueryListBrand
type FontFaceSetBrand = FontFaceSetBrand
type YtcsiBrand = YtcsiBrand
type IntlBrand = IntlBrand
type IntlDateTimeFormatBrand = IntlDateTimeFormatBrand
type IntlNumberFormatBrand = IntlNumberFormatBrand
type CanvasRenderingContext2DBrand = CanvasRenderingContext2DBrand
type CanvasTextMetricsBrand = CanvasTextMetricsBrand

let domGlobalsQuotation : Expr<JsHeap.Value> =
    <@
        let rec isUndefinedOrNull (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_

        and usable (value: JsHeap.Value) =
            not (isUndefinedOrNull value)

        and isObjectLike (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.object || kind = JsHeap.ValueKind.array || kind = JsHeap.ValueKind.function_

        and isFunction (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.function_

        and domStringValue (value: JsHeap.Value) =
            if isObjectLike value then
                let toStringFn = JsHeap.get value (JsHeap.nameLiteral "toString")
                if isFunction toStringFn then
                    let result = JsHeap.call0 toStringFn value
                    if isObjectLike result then
                        let valueOfFn = JsHeap.get value (JsHeap.nameLiteral "valueOf")
                        if isFunction valueOfFn then
                            let valueOfResult = JsHeap.call0 valueOfFn value
                            if isObjectLike valueOfResult then
                                JsHeap.toString value
                            else
                                JsHeap.toString valueOfResult
                        else
                            JsHeap.toString value
                    else
                        JsHeap.toString result
                else
                    let valueOfFn = JsHeap.get value (JsHeap.nameLiteral "valueOf")
                    if isFunction valueOfFn then
                        let valueOfResult = JsHeap.call0 valueOfFn value
                        if isObjectLike valueOfResult then JsHeap.toString value else JsHeap.toString valueOfResult
                    else
                        JsHeap.toString value
            else
                JsHeap.toString value

        and ensureGlobalAliases () =
            let globalObj = JsHeap.globalThis()
            JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "window") globalObj |> ignore
            JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "self") globalObj |> ignore
            JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "top") globalObj |> ignore
            JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "parent") globalObj |> ignore
            JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "globalThis") globalObj |> ignore
            globalObj

        and repairGlobalAliases () =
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
            globalObj

        and repairWindowEventTargetMethods () =
            let globalObj = JsHeap.globalThis()
            JsHeap.set
                globalObj
                (JsHeap.nameLiteral "addEventListener")
                (JsHeap.functionValue eventTargetAddEventListener (JsHeap.nameLiteral "Window.addEventListener"))
            |> ignore
            JsHeap.set
                globalObj
                (JsHeap.nameLiteral "removeEventListener")
                (JsHeap.functionValue eventTargetRemoveEventListener (JsHeap.nameLiteral "Window.removeEventListener"))
            |> ignore
            JsHeap.set
                globalObj
                (JsHeap.nameLiteral "dispatchEvent")
                (JsHeap.functionValue eventTargetDispatchEvent (JsHeap.nameLiteral "Window.dispatchEvent"))
            |> ignore
            globalObj

        and publish (name: JsHeap.Name) (value: JsHeap.Value) =
            let globalObj = ensureGlobalAliases()
            JsHeap.setGlobal name value |> ignore
            JsHeap.defineOwnData globalObj name value |> ignore
            let win = JsHeap.get globalObj (JsHeap.nameLiteral "window")
            if usable win then
                JsHeap.set win name value |> ignore
                JsHeap.defineOwnData win name value |> ignore
            value

        and createDomState () =
            JsObjectDef.defineDefault<DomStateBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "objectCache") (JsHeap.newArray 16384L)
                JsObjectDef.data (JsHeap.nameLiteral "customElementDefinitions") (JsHeap.newObject())
                JsObjectDef.data (JsHeap.nameLiteral "customElementNames") (JsHeap.newArray 0L)
                JsObjectDef.data (JsHeap.nameLiteral "customElementConstructionStack") (JsHeap.newArray 0L)
                JsObjectDef.data (JsHeap.nameLiteral "customElementConstructionDepth") (JsHeap.int 0L)
            ]
            |> JsObjectDef.value

        and resetDomState () =
            let state = createDomState()
            JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.domState state |> ignore
            state

        and domState () =
            let existing = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.domState
            if usable existing then
                existing
            else
                resetDomState()

        and objectCache () =
            JsHeap.get (domState()) (JsHeap.nameLiteral "objectCache")

        and prototypeForGlobal (name: JsHeap.Name) =
            let ctor = JsHeap.get (ensureGlobalAliases()) name
            let prototype = JsHeap.get ctor (JsHeap.nameLiteral "prototype")
            if usable prototype then prototype else JsHeap.null_()

        and finishArrayBufferSurface (buffer: JsHeap.Value) =
            let prototype = prototypeForGlobal (JsHeap.nameLiteral "ArrayBuffer")
            if isObjectLike prototype then JsHeap.setPrototype buffer prototype |> ignore
            buffer

        and currentElementPrototype () =
            prototypeForGlobal (JsHeap.nameLiteral "Element")

        and currentHTMLElementPrototype () =
            let prototype = prototypeForGlobal (JsHeap.nameLiteral "HTMLElement")
            if usable prototype then prototype else currentElementPrototype()

        and currentHTMLMediaElementPrototype () =
            let prototype = prototypeForGlobal (JsHeap.nameLiteral "HTMLMediaElement")
            if usable prototype then prototype else currentHTMLElementPrototype()

        and currentHTMLVideoElementPrototype () =
            let prototype = prototypeForGlobal (JsHeap.nameLiteral "HTMLVideoElement")
            if usable prototype then prototype else currentHTMLMediaElementPrototype()

        and currentHTMLAudioElementPrototype () =
            let prototype = prototypeForGlobal (JsHeap.nameLiteral "HTMLAudioElement")
            if usable prototype then prototype else currentHTMLMediaElementPrototype()

        and prototypeForElementTag (tagName: JsHeap.Value) =
            if stringValueEquals tagName (JsHeap.stringLiteral "video") then
                currentHTMLVideoElementPrototype()
            elif stringValueEquals tagName (JsHeap.stringLiteral "audio") then
                currentHTMLAudioElementPrototype()
            else
                currentHTMLElementPrototype()

        and currentTextPrototype () =
            prototypeForGlobal (JsHeap.nameLiteral "Text")

        and currentCommentPrototype () =
            prototypeForGlobal (JsHeap.nameLiteral "Comment")

        and currentDocumentFragmentPrototype () =
            prototypeForGlobal (JsHeap.nameLiteral "DocumentFragment")

        and currentShadowRootPrototype () =
            let prototype = prototypeForGlobal (JsHeap.nameLiteral "ShadowRoot")
            if usable prototype then prototype else currentDocumentFragmentPrototype()

        and currentRangePrototype () =
            prototypeForGlobal (JsHeap.nameLiteral "Range")

        and currentSelectionPrototype () =
            prototypeForGlobal (JsHeap.nameLiteral "Selection")

        and textChain (value: JsHeap.Value) =
            let text = domStringValue value
            let builder = HostBuffer.beginBuilder()
            let len = JsHeap.stringLength text
            let mutable ok = 1L
            let mutable i = 0L
            while i < len && ok <> 0L do
                ok <- HostBuffer.writeBuilderCodeUnit builder (JsHeap.stringCharCodeAt text i)
                i <- i + 1L
            if ok = 0L then
                HostBuffer.abortBuilder builder |> ignore
                HostBuffer.none()
            else
                HostBuffer.commitBuilder builder

        and arrayBufferData (value: JsHeap.Value) =
            JsHeap.hiddenGet value JsHeap.HiddenSlot.arrayBufferData

        and byteChain (value: JsHeap.Value) =
            let byteLengthValue = JsHeap.get value (JsHeap.nameLiteral "byteLength")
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
            let byteOffsetValue = JsHeap.get value (JsHeap.nameLiteral "byteOffset")
            let byteOffset =
                if JsHeap.kind byteOffsetValue = JsHeap.ValueKind.number then
                    JsHeap.intValue byteOffsetValue
                else
                    0L
            let buffer = JsHeap.get value (JsHeap.nameLiteral "buffer")
            let bufferData =
                if usable buffer then
                    arrayBufferData buffer
                else
                    JsHeap.undefined()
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
                    if usable bufferData then
                        bufferData
                    elif usable directData then
                        directData
                    else
                        value
                let sourceOffset =
                    if usable bufferData then
                        byteOffset
                    else
                        0L
                let builder = HostBuffer.beginBuilder()
                let mutable ok = 1L
                let mutable i = 0L
                while i < len && ok <> 0L do
                    let raw = JsHeap.getByValue source (JsHeap.int (sourceOffset + i))
                    let byte =
                        if JsHeap.kind raw = JsHeap.ValueKind.number then
                            JsHeap.intValue raw
                        else
                            0L
                    ok <- HostBuffer.writeBuilderByte builder byte
                    i <- i + 1L
                if ok = 0L then
                    HostBuffer.abortBuilder builder |> ignore
                    HostBuffer.none()
                else
                    HostBuffer.commitBuilder builder

        and textFromChainAndRelease (chainId: int64) =
            if chainId <= 0L then
                JsHeap.stringLiteral ""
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

        and nullableTextFromChainAndRelease (chainId: int64) =
            if chainId <= 0L then JsHeap.null_()
            else textFromChainAndRelease chainId

        and locationComponent (part: int64) =
            textFromChainAndRelease (HostDom.locationComponentChain part)

        and viewportWidthValue (_thisArg: JsHeap.Value) =
            JsHeap.int (HostDom.viewportWidth())

        and viewportHeightValue (_thisArg: JsHeap.Value) =
            JsHeap.int (HostDom.viewportHeight())

        and scrollCoordinate (arg0: JsHeap.Value) (arg1: JsHeap.Value) (name: JsHeap.Name) =
            let nested = JsHeap.get arg0 name
            if usable nested then nested else arg1

        and windowScrollTo (_thisArg: JsHeap.Value) =
            let args = JsArgs.current()
            let first = JsArgs.at args 0L
            let x =
                if isObjectLike first then
                    scrollCoordinate first (JsHeap.int 0L) (JsHeap.nameLiteral "left")
                else
                    first
            let y =
                if isObjectLike first then
                    scrollCoordinate first (JsHeap.int 0L) (JsHeap.nameLiteral "top")
                else
                    JsArgs.at args 1L
            HostDom.scrollTo (JsHeap.float64Bits x) (JsHeap.float64Bits y) |> ignore
            JsHeap.undefined()

        and windowScrollBy (_thisArg: JsHeap.Value) =
            let args = JsArgs.current()
            let first = JsArgs.at args 0L
            let x =
                if isObjectLike first then
                    scrollCoordinate first (JsHeap.int 0L) (JsHeap.nameLiteral "left")
                else
                    first
            let y =
                if isObjectLike first then
                    scrollCoordinate first (JsHeap.int 0L) (JsHeap.nameLiteral "top")
                else
                    JsArgs.at args 1L
            HostDom.scrollBy (JsHeap.float64Bits x) (JsHeap.float64Bits y) |> ignore
            JsHeap.undefined()

        and handleOf (value: JsHeap.Value) =
            let raw = JsHeap.hiddenGet value JsHeap.HiddenSlot.hostHandle
            if JsHeap.kind raw = JsHeap.ValueKind.number then
                HostDom.nodeHandle (JsHeap.intValue raw)
            else
                // Thin-DOM wrapper: bridge its registry id to a HandleTable
                // handle so ALL legacy handle-based machinery (computed style,
                // custom-element upgrade, observers, rects) works on it. Gated
                // on the thin-active header flag (slot 9): when thin is off the
                // managed primitive is not registered.
                let thinId = JsHeap.hiddenGet value JsHeap.HiddenSlot.domNodeId
                if JsHeap.kind thinId = JsHeap.ValueKind.number && JsHeap.intValue thinId > 0L then
                    let resolver = JsHeap.hiddenGet (documentObject()) JsHeap.HiddenSlot.domThinIdToHandleFn
                    if isFunction resolver then
                        HostDom.nodeHandle (JsHeap.intValue (JsHeap.call1 resolver (JsHeap.globalThis()) thinId))
                    else
                        HostDom.nodeHandle 0L
                else
                    HostDom.nodeHandle 0L

        and numericInt (value: JsHeap.Value) =
            if JsHeap.kind value = JsHeap.ValueKind.number then
                JsHeap.intValue value
            else
                0L

        and lowerText (value: JsHeap.Value) =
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

        and stringValueEquals (left: JsHeap.Value) (right: JsHeap.Value) =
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

        and stringValueStartsWith (left: JsHeap.Value) (prefix: JsHeap.Value) =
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

        and stringValueIndexOf (left: JsHeap.Value) (needle: JsHeap.Value) =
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

        and stringValueContains (left: JsHeap.Value) (needle: JsHeap.Value) =
            stringValueIndexOf left needle >= 0L

        and numberAfterMarkerOrNegative (text: JsHeap.Value) (marker: JsHeap.Value) =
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

        and noop0 (_thisArg: JsHeap.Value) =
            JsHeap.undefined()

        and noop1 (_thisArg: JsHeap.Value) (_arg0: JsHeap.Value) =
            JsHeap.undefined()

        and noop2 (_thisArg: JsHeap.Value) (_arg0: JsHeap.Value) (_arg1: JsHeap.Value) =
            JsHeap.undefined()

        and consoleWriteArgs (_thisArg: JsHeap.Value) =
            let args = JsArgs.current()
            let argc = JsArgs.count args
            let mutable i = 0L
            while i < argc do
                if i > 0L then
                    JsHeap.consoleLogSpace() |> ignore
                JsHeap.consoleLogValue (JsArgs.at args i) |> ignore
                i <- i + 1L
            JsHeap.consoleLogNewline() |> ignore
            JsHeap.undefined()

        and returnNull0 (_thisArg: JsHeap.Value) =
            JsHeap.null_()

        and returnTrue0 (_thisArg: JsHeap.Value) =
            JsHeap.bool true

        and returnFalse0 (_thisArg: JsHeap.Value) =
            JsHeap.bool false

        and identity1 (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            value

        and quoteLangInstanceOf (_thisArg: JsHeap.Value) (obj: JsHeap.Value) (ctor: JsHeap.Value) =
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

        and promiseResolveValue (value: JsHeap.Value) =
            let promise = JsHeap.get (ensureGlobalAliases()) (JsHeap.nameLiteral "Promise")
            let resolve = JsHeap.get promise (JsHeap.nameLiteral "resolve")
            if JsHeap.kind resolve = JsHeap.ValueKind.function_ then
                JsHeap.call1 resolve promise value
            else
                value

        and navigatorGetBattery (_thisArg: JsHeap.Value) =
            let battery =
                JsObjectDef.defineDefault<BatteryManagerBrand> [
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
            promiseResolveValue battery

        and navigatorGetAutoplayPolicy (_thisArg: JsHeap.Value) (target: JsHeap.Value) =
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

        and mediaCapabilitiesDecodingInfo (_thisArg: JsHeap.Value) (config: JsHeap.Value) =
            let supportedTrack (track: JsHeap.Value) =
                if isObjectLike track then
                    let contentType = JsHeap.get track (JsHeap.nameLiteral "contentType")
                    usable contentType && mediaTypeSupportScore false contentType > 0L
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
                JsObjectDef.defineDefault<MediaCapabilitiesBrand> [
                    JsObjectDef.data (JsHeap.nameLiteral "supported") (JsHeap.bool supported)
                    JsObjectDef.data (JsHeap.nameLiteral "smooth") (JsHeap.bool supported)
                    JsObjectDef.data (JsHeap.nameLiteral "powerEfficient") (JsHeap.bool supported)
                    JsObjectDef.data (JsHeap.nameLiteral "keySystemAccess") (JsHeap.null_())
                ]
                |> JsObjectDef.value
            promiseResolveValue result

        and createUserActivation () =
            JsObjectDef.defineDefault<UserActivationBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "isActive") (JsHeap.bool true)
                JsObjectDef.data (JsHeap.nameLiteral "hasBeenActive") (JsHeap.bool true)
            ]
            |> JsObjectDef.value

        and windowAtob (_thisArg: JsHeap.Value) (inputValue: JsHeap.Value) =
            let input = JsHeap.toString inputValue
            JsHeap.base64DecodeLatin1 input

        and windowBtoa (_thisArg: JsHeap.Value) (inputValue: JsHeap.Value) =
            let input = JsHeap.toString inputValue
            JsHeap.base64EncodeLatin1 input

        and createByteArray (_capacity: int64) =
            JsHeap.newArray 0L

        and setByteArrayLength (arrayValue: JsHeap.Value) (_len: int64) =
            arrayValue

        and byteArrayWrite (arrayValue: JsHeap.Value) (index: int64) (byteValue: int64) =
            if index = JsHeap.arrayLength arrayValue then
                JsHeap.arrayPush arrayValue (JsHeap.int (byteValue &&& 255L)) |> ignore
            else
                JsHeap.setByValue arrayValue (JsHeap.int index) (JsHeap.int (byteValue &&& 255L)) |> ignore
            index + 1L

        and byteArrayRead (arrayValue: JsHeap.Value) (index: int64) =
            numericInt (JsHeap.getByValue arrayValue (JsHeap.int index)) &&& 255L

        and textEncoderCtor (thisArg: JsHeap.Value) =
            let self = constructorTarget thisArg (JsHeap.nameLiteral "TextEncoder")
            JsHeap.set self (JsHeap.nameLiteral "encoding") (JsHeap.stringLiteral "utf-8") |> ignore
            self

        and textEncoderEncode (_thisArg: JsHeap.Value) (inputValue: JsHeap.Value) =
            let text = JsHeap.toString inputValue
            let len = JsHeap.stringLength text
            let bytes = createByteArray (len * 4L)
            let mutable outIndex = 0L
            let mutable i = 0L
            while i < len do
                let code = JsHeap.stringCharCodeAt text i
                let mutable cp = code
                if code >= 55296L && code <= 56319L && i + 1L < len then
                    let low = JsHeap.stringCharCodeAt text (i + 1L)
                    if low >= 56320L && low <= 57343L then
                        cp <- 65536L + ((code - 55296L) <<< 10) + (low - 56320L)
                        i <- i + 1L
                if cp < 128L then
                    outIndex <- byteArrayWrite bytes outIndex cp
                elif cp < 2048L then
                    outIndex <- byteArrayWrite bytes outIndex (192L ||| (cp >>> 6))
                    outIndex <- byteArrayWrite bytes outIndex (128L ||| (cp &&& 63L))
                elif cp < 65536L then
                    outIndex <- byteArrayWrite bytes outIndex (224L ||| (cp >>> 12))
                    outIndex <- byteArrayWrite bytes outIndex (128L ||| ((cp >>> 6) &&& 63L))
                    outIndex <- byteArrayWrite bytes outIndex (128L ||| (cp &&& 63L))
                else
                    outIndex <- byteArrayWrite bytes outIndex (240L ||| (cp >>> 18))
                    outIndex <- byteArrayWrite bytes outIndex (128L ||| ((cp >>> 12) &&& 63L))
                    outIndex <- byteArrayWrite bytes outIndex (128L ||| ((cp >>> 6) &&& 63L))
                    outIndex <- byteArrayWrite bytes outIndex (128L ||| (cp &&& 63L))
                i <- i + 1L
            setByteArrayLength bytes outIndex

        and textEncoderEncodeInto (thisArg: JsHeap.Value) (source: JsHeap.Value) (destination: JsHeap.Value) =
            let encoded = textEncoderEncode thisArg source
            let encodedLen = numericInt (JsHeap.get encoded (JsHeap.nameLiteral "length"))
            let destLen = numericInt (JsHeap.get destination (JsHeap.nameLiteral "length"))
            let mutable written = 0L
            while written < encodedLen && written < destLen do
                byteArrayWrite destination written (byteArrayRead encoded written) |> ignore
                written <- written + 1L
            JsObjectDef.defineDefault<TextEncodeIntoResultBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "read") (JsHeap.int (JsHeap.stringLength (JsHeap.toString source)))
                JsObjectDef.data (JsHeap.nameLiteral "written") (JsHeap.int written)
            ]
            |> JsObjectDef.value

        and textDecoderCtor (thisArg: JsHeap.Value) (_label: JsHeap.Value) (_options: JsHeap.Value) =
            let self = constructorTarget thisArg (JsHeap.nameLiteral "TextDecoder")
            JsHeap.set self (JsHeap.nameLiteral "encoding") (JsHeap.stringLiteral "utf-8") |> ignore
            JsHeap.set self (JsHeap.nameLiteral "fatal") (JsHeap.bool false) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "ignoreBOM") (JsHeap.bool false) |> ignore
            self

        and textDecoderDecode (_thisArg: JsHeap.Value) (inputValue: JsHeap.Value) =
            if not (usable inputValue) then
                JsHeap.stringLiteral ""
            else
                let chain = byteChain inputValue
                textFromChainAndRelease (HostBuffer.id chain)

        and bytesFromText (text: JsHeap.Value) =
            let len = JsHeap.stringLength text
            let bytes = createByteArray len
            let mutable i = 0L
            while i < len do
                byteArrayWrite bytes i (JsHeap.stringCharCodeAt text i &&& 255L) |> ignore
                i <- i + 1L
            bytes

        and emptyArrayBuffer () =
            let data = JsHeap.newArray 0L
            let buffer =
                JsObjectDef.defineDefault<BufferBrand> [
                    JsObjectDef.data (JsHeap.nameLiteral "byteLength") (JsHeap.int 0L)
                ]
                |> JsObjectDef.value
                |> finishArrayBufferSurface
            JsHeap.hiddenSet buffer JsHeap.HiddenSlot.arrayBufferData data |> ignore
            buffer

        and chainBackedArrayBuffer (chainId: int64) =
            if chainId <= 0L then
                emptyArrayBuffer()
            else
                let chain = HostBuffer.ofInt chainId
                let len = HostBuffer.length chain
                let data = JsHeap.undefined()
                let buffer =
                    JsObjectDef.defineDefault<BufferBrand> [
                        JsObjectDef.data (JsHeap.nameLiteral "byteLength") (JsHeap.int len)
                    ]
                    |> JsObjectDef.value
                    |> finishArrayBufferSurface
                JsHeap.hiddenSet buffer JsHeap.HiddenSlot.arrayBufferData data |> ignore
                JsHeap.hiddenSet buffer JsHeap.HiddenSlot.arrayBufferHostChain (JsHeap.int chainId) |> ignore
                JsHeap.hiddenSet buffer JsHeap.HiddenSlot.arrayBufferHostOffset (JsHeap.int 0L) |> ignore
                JsHeap.hiddenSet buffer JsHeap.HiddenSlot.arrayBufferHostLength (JsHeap.int len) |> ignore
                buffer

        and hiddenChainId (value: JsHeap.Value) (slot: int64) =
            let chainValue = JsHeap.hiddenGet value slot
            if JsHeap.kind chainValue = JsHeap.ValueKind.number then JsHeap.intValue chainValue else 0L

        and retainChainById (chainId: int64) =
            if chainId <= 0L then
                HostBuffer.none()
            else
                let chain = HostBuffer.ofInt chainId
                if HostBuffer.retain chain <> 0L then chain else HostBuffer.none()

        and byteBackedValue (value: JsHeap.Value) =
            if not (usable value) then
                false
            else
                let byteLengthValue = JsHeap.get value (JsHeap.nameLiteral "byteLength")
                let buffer = JsHeap.get value (JsHeap.nameLiteral "buffer")
                let bufferData =
                    if usable buffer then arrayBufferData buffer
                    else JsHeap.undefined()
                let directData = arrayBufferData value
                let directHostChainId = hiddenChainId value JsHeap.HiddenSlot.arrayBufferHostChain
                let bufferHostChainId =
                    if usable buffer then hiddenChainId buffer JsHeap.HiddenSlot.arrayBufferHostChain
                    else 0L
                JsHeap.kind byteLengthValue = JsHeap.ValueKind.number
                || usable bufferData
                || usable directData
                || directHostChainId > 0L
                || bufferHostChainId > 0L

        and blobByteChainIdOf (value: JsHeap.Value) =
            hiddenChainId value JsHeap.HiddenSlot.blobByteChain

        and blobByteChainOf (value: JsHeap.Value) =
            let blobChainId = blobByteChainIdOf value
            if blobChainId > 0L then
                retainChainById blobChainId
            elif byteBackedValue value then
                byteChain value
            else
                textChain (blobTextOf value)

        and appendBlobPartChain (left: HostBuffer.Chain) (right: HostBuffer.Chain) =
            let leftId = HostBuffer.id left
            let rightId = HostBuffer.id right
            if leftId <= 0L then
                right
            elif rightId <= 0L then
                left
            else
                let appended = HostBuffer.append left right
                HostBuffer.release left |> ignore
                HostBuffer.release right |> ignore
                appended

        and blobTextOf (value: JsHeap.Value) =
            let qlText = JsHeap.hiddenGet value JsHeap.HiddenSlot.blobText
            if usable qlText then
                qlText
            else
                let blobChainId = blobByteChainIdOf value
                if blobChainId > 0L then
                    let retained = retainChainById blobChainId
                    let text = textFromChainAndRelease (HostBuffer.id retained)
                    JsHeap.hiddenSet value JsHeap.HiddenSlot.blobText text |> ignore
                    text
                else
                    let responseText = JsHeap.hiddenGet value JsHeap.HiddenSlot.responseText
                    if usable responseText then responseText
                    else if usable value then JsHeap.toString value
                    else JsHeap.stringLiteral ""

        and blobTypeOf (value: JsHeap.Value) =
            let typ = JsHeap.get value (JsHeap.nameLiteral "type")
            if usable typ then JsHeap.toString typ else JsHeap.stringLiteral ""

        and initBlobFromText (self: JsHeap.Value) (text: JsHeap.Value) (typ: JsHeap.Value) =
            let chain = textChain text
            let result = initBlobFromChain self chain typ
            JsHeap.hiddenSet result JsHeap.HiddenSlot.blobText text |> ignore
            result

        and initBlobFromChain (self: JsHeap.Value) (chain: HostBuffer.Chain) (typ: JsHeap.Value) =
            let chainId = HostBuffer.id chain
            let size = if chainId > 0L then HostBuffer.length chain else 0L
            let result =
                JsObjectDef.ofValue<BlobBrand> self
                |> JsObjectDef.defineData (JsHeap.nameLiteral "size") (JsHeap.int size)
                |> JsObjectDef.defineData (JsHeap.nameLiteral "type") typ
                |> JsObjectDef.value
            JsHeap.hiddenSet result JsHeap.HiddenSlot.blobByteChain (JsHeap.int chainId) |> ignore
            result

        and collectBlobPartsChain (parts: JsHeap.Value) =
            let mutable chain = HostBuffer.none()
            if usable parts then
                let len = numericInt (JsHeap.get parts (JsHeap.nameLiteral "length"))
                if len > 0L && canJoinBlobPartsFast parts len then
                    chain <- textChain (JsHeap.arrayJoinFast parts (JsHeap.stringLiteral ""))
                else
                    let mutable i = 0L
                    while i < len do
                        let part = JsHeap.getByValue parts (JsHeap.int i)
                        let partChain = blobByteChainOf part
                        chain <- appendBlobPartChain chain partChain
                        i <- i + 1L
            chain

        and collectBlobParts (parts: JsHeap.Value) =
            let mutable text = JsHeap.stringLiteral ""
            if usable parts then
                let len = numericInt (JsHeap.get parts (JsHeap.nameLiteral "length"))
                if len > 0L && canJoinBlobPartsFast parts len then
                    text <- JsHeap.arrayJoinFast parts (JsHeap.stringLiteral "")
                else
                    let mutable i = 0L
                    while i < len do
                        text <- JsHeap.concat text (blobTextOf (JsHeap.getByValue parts (JsHeap.int i)))
                        i <- i + 1L
            text

        and canJoinBlobPartsFast (parts: JsHeap.Value) (len: int64) =
            if JsHeap.kind parts <> JsHeap.ValueKind.array then
                false
            else
                let mutable ok = true
                let mutable i = 0L
                while ok && i < len do
                    let partKind = JsHeap.kind (JsHeap.getByValue parts (JsHeap.int i))
                    if partKind <> JsHeap.ValueKind.string &&
                       partKind <> JsHeap.ValueKind.undefined &&
                       partKind <> JsHeap.ValueKind.null_ then
                        ok <- false
                    i <- i + 1L
                ok

        and blobOptionsType (options: JsHeap.Value) =
            if usable options then
                let typ = JsHeap.get options (JsHeap.nameLiteral "type")
                if usable typ then JsHeap.toString typ else JsHeap.stringLiteral ""
            else
                JsHeap.stringLiteral ""

        and blobCtor (thisArg: JsHeap.Value) (parts: JsHeap.Value) (options: JsHeap.Value) =
            let self = constructorTarget thisArg (JsHeap.nameLiteral "Blob")
            initBlobFromChain self (collectBlobPartsChain parts) (blobOptionsType options)

        and blobText (thisArg: JsHeap.Value) =
            promiseResolveValue (blobTextOf thisArg)

        and blobArrayBuffer (thisArg: JsHeap.Value) =
            let chain = blobByteChainOf thisArg
            promiseResolveValue (chainBackedArrayBuffer (HostBuffer.id chain))

        and blobSlice (thisArg: JsHeap.Value) (startValue: JsHeap.Value) (endValue: JsHeap.Value) (contentType: JsHeap.Value) =
            let sourceChainId = blobByteChainIdOf thisArg
            let text = if sourceChainId > 0L then JsHeap.undefined() else blobTextOf thisArg
            let len =
                if sourceChainId > 0L then
                    let chain = HostBuffer.ofInt sourceChainId
                    HostBuffer.length chain
                else
                    JsHeap.stringLength text
            let rawStart = numericInt startValue
            let rawEnd = if usable endValue then numericInt endValue else len
            let start =
                if rawStart < 0L then
                    let adjusted = len + rawStart
                    if adjusted < 0L then 0L else adjusted
                elif rawStart > len then len
                else rawStart
            let finish =
                if rawEnd < 0L then
                    let adjusted = len + rawEnd
                    if adjusted < 0L then 0L else adjusted
                elif rawEnd > len then len
                else rawEnd
            let sliceLen = if finish > start then finish - start else 0L
            let typ = if usable contentType then JsHeap.toString contentType else blobTypeOf thisArg
            let result = JsHeap.newObjectWithPrototype (prototypeForGlobal (JsHeap.nameLiteral "Blob"))
            if sourceChainId > 0L then
                initBlobFromChain result (HostBuffer.slice (HostBuffer.ofInt sourceChainId) start sliceLen) typ
            else
                let sliced = JsHeap.stringSlice text start sliceLen
                initBlobFromText result sliced typ

        and fileCtor (thisArg: JsHeap.Value) (parts: JsHeap.Value) (name: JsHeap.Value) (options: JsHeap.Value) =
            let self = constructorTarget thisArg (JsHeap.nameLiteral "File")
            initBlobFromChain self (collectBlobPartsChain parts) (blobOptionsType options) |> ignore
            let lastModified =
                if usable options then
                    let lm = JsHeap.get options (JsHeap.nameLiteral "lastModified")
                    if usable lm then JsHeap.int (numericInt lm) else JsHeap.int (HostTimer.nowMs())
                else
                    JsHeap.int (HostTimer.nowMs())
            JsObjectDef.ofValue<FileBrand> self
            |> JsObjectDef.defineData (JsHeap.nameLiteral "name") (if usable name then JsHeap.toString name else JsHeap.stringLiteral "")
            |> JsObjectDef.defineData (JsHeap.nameLiteral "lastModified") lastModified
            |> JsObjectDef.value

        and fileReaderQueue () =
            let existing = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.fileReaderQueue
            if JsHeap.kind existing = JsHeap.ValueKind.array then
                existing
            else
                let created = JsHeap.newArray 0L
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.fileReaderQueue created |> ignore
                created

        and dispatchFileReaderEvent (reader: JsHeap.Value) (eventType: JsHeap.Value) =
            let eventObj = makeEvent (JsHeap.nameLiteral "Event") eventType (JsHeap.newObject())
            eventTargetDispatchEvent reader eventObj |> ignore
            JsHeap.undefined()

        and drainFileReaderQueue (_thisArg: JsHeap.Value) =
            let queue = fileReaderQueue()
            let len = JsHeap.arrayLength queue
            JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.fileReaderQueue (JsHeap.newArray 0L) |> ignore
            let mutable i = 0L
            while i < len do
                let job = JsHeap.arrayGetIndex queue i
                let reader = JsHeap.get job (JsHeap.nameLiteral "reader")
                let result = JsHeap.get job (JsHeap.nameLiteral "result")
                let token = JsHeap.get job (JsHeap.nameLiteral "token")
                if usable reader then
                    let currentToken = JsHeap.hiddenGet reader JsHeap.HiddenSlot.fileReaderToken
                    if numericInt token = numericInt currentToken then
                        JsHeap.set reader (JsHeap.nameLiteral "result") result |> ignore
                        JsHeap.set reader (JsHeap.nameLiteral "readyState") (JsHeap.int 2L) |> ignore
                        dispatchFileReaderEvent reader (JsHeap.stringLiteral "load") |> ignore
                        dispatchFileReaderEvent reader (JsHeap.stringLiteral "loadend") |> ignore
                i <- i + 1L
            JsHeap.undefined()

        and queueFileReaderResult (reader: JsHeap.Value) (result: JsHeap.Value) =
            let currentTokenValue = JsHeap.hiddenGet reader JsHeap.HiddenSlot.fileReaderToken
            let currentToken = if usable currentTokenValue then numericInt currentTokenValue else 0L
            let token = currentToken + 1L
            JsHeap.hiddenSet reader JsHeap.HiddenSlot.fileReaderToken (JsHeap.int token) |> ignore
            JsHeap.set reader (JsHeap.nameLiteral "readyState") (JsHeap.int 1L) |> ignore
            JsHeap.set reader (JsHeap.nameLiteral "result") (JsHeap.null_()) |> ignore
            let job =
                JsObjectDef.defineDefault<FileReaderJobBrand> [
                    JsObjectDef.data (JsHeap.nameLiteral "reader") reader
                    JsObjectDef.data (JsHeap.nameLiteral "result") result
                    JsObjectDef.data (JsHeap.nameLiteral "token") (JsHeap.int token)
                ]
                |> JsObjectDef.value
            JsHeap.arrayPush (fileReaderQueue()) job |> ignore
            HostTimer.enqueueMicrotask (JsHeap.functionValue drainFileReaderQueue (JsHeap.nameLiteral "FileReader.drain")) |> ignore
            JsHeap.undefined()

        and fileReaderCtor (thisArg: JsHeap.Value) =
            let self = constructorTarget thisArg (JsHeap.nameLiteral "FileReader")
            let result =
                JsObjectDef.ofValue<FileReaderBrand> self
                |> JsObjectDef.defineData (JsHeap.nameLiteral "readyState") (JsHeap.int 0L)
                |> JsObjectDef.defineData (JsHeap.nameLiteral "result") (JsHeap.null_())
                |> JsObjectDef.defineData (JsHeap.nameLiteral "error") (JsHeap.null_())
                |> JsObjectDef.defineData (JsHeap.nameLiteral "onload") (JsHeap.null_())
                |> JsObjectDef.defineData (JsHeap.nameLiteral "onerror") (JsHeap.null_())
                |> JsObjectDef.defineData (JsHeap.nameLiteral "onloadend") (JsHeap.null_())
                |> JsObjectDef.defineData (JsHeap.nameLiteral "onabort") (JsHeap.null_())
                |> JsObjectDef.value
            JsHeap.hiddenSet result JsHeap.HiddenSlot.fileReaderToken (JsHeap.int 0L) |> ignore
            result

        and fileReaderReadAsText (thisArg: JsHeap.Value) (blob: JsHeap.Value) =
            queueFileReaderResult thisArg (blobTextOf blob)

        and fileReaderReadAsDataUrl (thisArg: JsHeap.Value) (blob: JsHeap.Value) =
            let typ = blobTypeOf blob
            let contentType = if JsHeap.stringLength typ > 0L then typ else JsHeap.stringLiteral "application/octet-stream"
            let payload = windowBtoa (JsHeap.undefined()) (blobTextOf blob)
            let result =
                JsHeap.concat
                    (JsHeap.concat (JsHeap.concat (JsHeap.stringLiteral "data:") contentType) (JsHeap.stringLiteral ";base64,"))
                    payload
            queueFileReaderResult thisArg result

        and fileReaderReadAsArrayBuffer (thisArg: JsHeap.Value) (blob: JsHeap.Value) =
            let chain = blobByteChainOf blob
            queueFileReaderResult thisArg (chainBackedArrayBuffer (HostBuffer.id chain))

        and fileReaderAbort (thisArg: JsHeap.Value) =
            let currentTokenValue = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.fileReaderToken
            let currentToken = if usable currentTokenValue then numericInt currentTokenValue else 0L
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.fileReaderToken (JsHeap.int (currentToken + 1L)) |> ignore
            JsHeap.set thisArg (JsHeap.nameLiteral "readyState") (JsHeap.int 2L) |> ignore
            JsHeap.set thisArg (JsHeap.nameLiteral "result") (JsHeap.null_()) |> ignore
            dispatchFileReaderEvent thisArg (JsHeap.stringLiteral "abort") |> ignore
            dispatchFileReaderEvent thisArg (JsHeap.stringLiteral "loadend") |> ignore
            JsHeap.undefined()

        and abortSignalThrowIfAborted (_thisArg: JsHeap.Value) =
            JsHeap.undefined()

        and createAbortSignal (aborted: bool) (reason: JsHeap.Value) =
            JsObjectDef.defineDefault<AbortSignalBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "aborted") (JsHeap.bool aborted)
                JsObjectDef.data (JsHeap.nameLiteral "reason") reason
                JsObjectDef.data (JsHeap.nameLiteral "onabort") (JsHeap.null_())
                JsObjectDef.namedMethod (JsHeap.nameLiteral "addEventListener") (JsHeap.nameLiteral "AbortSignal.addEventListener") noop2
                JsObjectDef.namedMethod (JsHeap.nameLiteral "removeEventListener") (JsHeap.nameLiteral "AbortSignal.removeEventListener") noop2
                JsObjectDef.namedMethod (JsHeap.nameLiteral "dispatchEvent") (JsHeap.nameLiteral "AbortSignal.dispatchEvent") returnFalse0
                JsObjectDef.namedMethod (JsHeap.nameLiteral "throwIfAborted") (JsHeap.nameLiteral "AbortSignal.throwIfAborted") abortSignalThrowIfAborted
            ]
            |> JsObjectDef.value

        and abortSignalCtor (thisArg: JsHeap.Value) =
            let self = constructorTarget thisArg (JsHeap.nameLiteral "AbortSignal")
            JsObjectDef.ofValue<AbortSignalBrand> self
            |> JsObjectDef.defineData (JsHeap.nameLiteral "aborted") (JsHeap.bool false)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "reason") (JsHeap.undefined())
            |> JsObjectDef.defineData (JsHeap.nameLiteral "onabort") (JsHeap.null_())
            |> JsObjectDef.value

        and abortControllerCtor (thisArg: JsHeap.Value) =
            let self = constructorTarget thisArg (JsHeap.nameLiteral "AbortController")
            JsHeap.set self (JsHeap.nameLiteral "signal") (createAbortSignal false (JsHeap.undefined())) |> ignore
            self

        and abortControllerAbort (thisArg: JsHeap.Value) (reason: JsHeap.Value) =
            let signal = JsHeap.get thisArg (JsHeap.nameLiteral "signal")
            if usable signal then
                JsHeap.set signal (JsHeap.nameLiteral "aborted") (JsHeap.bool true) |> ignore
                JsHeap.set signal (JsHeap.nameLiteral "reason") (if usable reason then reason else JsHeap.stringLiteral "AbortError") |> ignore
            JsHeap.undefined()

        and abortSignalAbort (_thisArg: JsHeap.Value) (reason: JsHeap.Value) =
            createAbortSignal true (if usable reason then reason else JsHeap.stringLiteral "AbortError")

        and abortSignalTimeout (_thisArg: JsHeap.Value) (_milliseconds: JsHeap.Value) =
            createAbortSignal false (JsHeap.undefined())

        and abortSignalAny (_thisArg: JsHeap.Value) (signals: JsHeap.Value) =
            let mutable aborted = false
            let mutable reason = JsHeap.undefined()
            if JsHeap.kind signals = JsHeap.ValueKind.array then
                let len = JsHeap.arrayLength signals
                let mutable i = 0L
                while i < len && not aborted do
                    let signal = JsHeap.arrayGet signals i
                    if usable signal && JsHeap.kind (JsHeap.get signal (JsHeap.nameLiteral "aborted")) = JsHeap.ValueKind.true_ then
                        aborted <- true
                        reason <- JsHeap.get signal (JsHeap.nameLiteral "reason")
                    i <- i + 1L
            createAbortSignal aborted reason

        and storageData (thisArg: JsHeap.Value) =
            JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.storageData

        and storageGetItem (thisArg: JsHeap.Value) (key: JsHeap.Value) =
            let value = JsHeap.getByValue (storageData thisArg) (JsHeap.toString key)
            if usable value then value else JsHeap.null_()

        and storageSetItem (thisArg: JsHeap.Value) (key: JsHeap.Value) (value: JsHeap.Value) =
            JsHeap.setByValue (storageData thisArg) (JsHeap.toString key) (JsHeap.toString value) |> ignore
            JsHeap.undefined()

        and storageRemoveItem (thisArg: JsHeap.Value) (key: JsHeap.Value) =
            JsHeap.setByValue (storageData thisArg) (JsHeap.toString key) (JsHeap.undefined()) |> ignore
            JsHeap.undefined()

        and storageClear (thisArg: JsHeap.Value) =
            let data = storageData thisArg
            let keys = JsHeap.ownEnumerableStringKeys data
            let len = JsHeap.arrayLength keys
            let mutable i = 0L
            while i < len do
                JsHeap.setByValue data (JsHeap.arrayGetIndex keys i) (JsHeap.undefined()) |> ignore
                i <- i + 1L
            JsHeap.undefined()

        and storageLengthGetter (thisArg: JsHeap.Value) =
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

        and storageKey (thisArg: JsHeap.Value) (index: JsHeap.Value) =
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

        and createStorageObject () =
            let data = JsHeap.newObject()
            let storage =
                JsObjectDef.defineDefault<StorageBrand> [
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
            JsHeap.hiddenSet storage JsHeap.HiddenSlot.storageData data |> ignore
            storage

        and cacheStorageEntries (thisArg: JsHeap.Value) =
            let existing = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.cacheStorageEntries
            if usable existing then
                existing
            else
                let entries = JsHeap.newObject()
                JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.cacheStorageEntries entries |> ignore
                entries

        and cacheEntries (thisArg: JsHeap.Value) =
            let existing = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.cacheEntries
            if usable existing then
                existing
            else
                let entries = JsHeap.newObject()
                JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.cacheEntries entries |> ignore
                entries

        and cacheRequestKey (request: JsHeap.Value) =
            if isObjectLike request then
                let url = JsHeap.get request (JsHeap.nameLiteral "url")
                if usable url then JsHeap.toString url else JsHeap.toString request
            else
                JsHeap.toString request

        and cacheMatchValue (thisArg: JsHeap.Value) (request: JsHeap.Value) =
            let key = cacheRequestKey request
            let value = JsHeap.getOwnValueByKey (cacheEntries thisArg) key
            if usable value then value else JsHeap.undefined()

        and cacheMatch (thisArg: JsHeap.Value) (request: JsHeap.Value) (_options: JsHeap.Value) =
            promiseResolveValue (cacheMatchValue thisArg request)

        and cacheMatchAll (thisArg: JsHeap.Value) (request: JsHeap.Value) (_options: JsHeap.Value) =
            let result = JsHeap.newArray 0L
            let value = cacheMatchValue thisArg request
            if usable value then
                JsHeap.arrayPush result value |> ignore
            promiseResolveValue result

        and cachePut (thisArg: JsHeap.Value) (request: JsHeap.Value) (response: JsHeap.Value) =
            JsHeap.setByValue (cacheEntries thisArg) (cacheRequestKey request) response |> ignore
            promiseResolveValue (JsHeap.undefined())

        and cacheDelete (thisArg: JsHeap.Value) (request: JsHeap.Value) (_options: JsHeap.Value) =
            let entries = cacheEntries thisArg
            let key = cacheRequestKey request
            let existing = JsHeap.getOwnValueByKey entries key
            let had = usable existing
            if had then
                JsHeap.setByValue entries key (JsHeap.undefined()) |> ignore
            promiseResolveValue (JsHeap.bool had)

        and cacheKeys (thisArg: JsHeap.Value) (_request: JsHeap.Value) (_options: JsHeap.Value) =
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
            promiseResolveValue result

        and cacheAdd (_thisArg: JsHeap.Value) (_request: JsHeap.Value) =
            promiseResolveValue (JsHeap.undefined())

        and cacheAddAll (_thisArg: JsHeap.Value) (_requests: JsHeap.Value) =
            promiseResolveValue (JsHeap.undefined())

        and createCacheObject (nameValue: JsHeap.Value) =
            let cache =
                JsObjectDef.defineDefault<CacheBrand> [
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

        and cacheStorageMatch (thisArg: JsHeap.Value) (request: JsHeap.Value) (options: JsHeap.Value) =
            let entries = cacheStorageEntries thisArg
            let optionsObj = if usable options then options else JsHeap.newObject()
            let cacheName = JsHeap.get optionsObj (JsHeap.nameLiteral "cacheName")
            let mutable found = JsHeap.undefined()
            if usable cacheName then
                let cache = JsHeap.getOwnValueByKey entries (JsHeap.toString cacheName)
                if usable cache then
                    found <- cacheMatchValue cache request
            else
                let names = JsHeap.ownEnumerableStringKeys entries
                let len = JsHeap.arrayLength names
                let mutable i = 0L
                while i < len && not (usable found) do
                    let cache = JsHeap.getOwnValueByKey entries (JsHeap.arrayGetIndex names i)
                    if usable cache then
                        found <- cacheMatchValue cache request
                    i <- i + 1L
            promiseResolveValue found

        and cacheStorageOpen (thisArg: JsHeap.Value) (nameValue: JsHeap.Value) =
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
            promiseResolveValue cache

        and cacheStorageDelete (thisArg: JsHeap.Value) (nameValue: JsHeap.Value) =
            let entries = cacheStorageEntries thisArg
            let name = JsHeap.toString nameValue
            let existing = JsHeap.getOwnValueByKey entries name
            let had = usable existing
            if had then
                JsHeap.setByValue entries name (JsHeap.undefined()) |> ignore
            promiseResolveValue (JsHeap.bool had)

        and cacheStorageHas (thisArg: JsHeap.Value) (nameValue: JsHeap.Value) =
            let cache = JsHeap.getOwnValueByKey (cacheStorageEntries thisArg) (JsHeap.toString nameValue)
            promiseResolveValue (JsHeap.bool (usable cache))

        and cacheStorageKeys (thisArg: JsHeap.Value) =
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
            promiseResolveValue result

        and createCacheStorageObject () =
            let cacheStorage =
                JsObjectDef.defineDefault<CacheStorageBrand> [
                    JsObjectDef.namedMethod (JsHeap.nameLiteral "match") (JsHeap.nameLiteral "CacheStorage.match") cacheStorageMatch
                    JsObjectDef.namedMethod (JsHeap.nameLiteral "open") (JsHeap.nameLiteral "CacheStorage.open") cacheStorageOpen
                    JsObjectDef.namedMethod (JsHeap.nameLiteral "delete") (JsHeap.nameLiteral "CacheStorage.delete") cacheStorageDelete
                    JsObjectDef.namedMethod (JsHeap.nameLiteral "has") (JsHeap.nameLiteral "CacheStorage.has") cacheStorageHas
                    JsObjectDef.namedMethod (JsHeap.nameLiteral "keys") (JsHeap.nameLiteral "CacheStorage.keys") cacheStorageKeys
                ]
                |> JsObjectDef.value
            JsHeap.hiddenSet cacheStorage JsHeap.HiddenSlot.cacheStorageEntries (JsHeap.newObject()) |> ignore
            cacheStorage

        and createConsoleObject () =
            JsObjectDef.defineDefault<ConsoleBrand> [
                JsObjectDef.namedMethod (JsHeap.nameLiteral "log") (JsHeap.nameLiteral "console.log") consoleWriteArgs
                JsObjectDef.namedMethod (JsHeap.nameLiteral "warn") (JsHeap.nameLiteral "console.warn") consoleWriteArgs
                JsObjectDef.namedMethod (JsHeap.nameLiteral "error") (JsHeap.nameLiteral "console.error") consoleWriteArgs
                JsObjectDef.namedMethod (JsHeap.nameLiteral "info") (JsHeap.nameLiteral "console.info") consoleWriteArgs
                JsObjectDef.namedMethod (JsHeap.nameLiteral "debug") (JsHeap.nameLiteral "console.debug") consoleWriteArgs
                JsObjectDef.namedMethod (JsHeap.nameLiteral "dir") (JsHeap.nameLiteral "console.dir") consoleWriteArgs
                JsObjectDef.namedMethod (JsHeap.nameLiteral "table") (JsHeap.nameLiteral "console.table") consoleWriteArgs
                JsObjectDef.namedMethod (JsHeap.nameLiteral "time") (JsHeap.nameLiteral "console.time") consoleWriteArgs
                JsObjectDef.namedMethod (JsHeap.nameLiteral "timeEnd") (JsHeap.nameLiteral "console.timeEnd") consoleWriteArgs
                JsObjectDef.namedMethod (JsHeap.nameLiteral "timeLog") (JsHeap.nameLiteral "console.timeLog") consoleWriteArgs
                JsObjectDef.namedMethod (JsHeap.nameLiteral "assert") (JsHeap.nameLiteral "console.assert") noop2
                JsObjectDef.namedMethod (JsHeap.nameLiteral "count") (JsHeap.nameLiteral "console.count") consoleWriteArgs
                JsObjectDef.namedMethod (JsHeap.nameLiteral "countReset") (JsHeap.nameLiteral "console.countReset") consoleWriteArgs
                JsObjectDef.namedMethod (JsHeap.nameLiteral "group") (JsHeap.nameLiteral "console.group") consoleWriteArgs
                JsObjectDef.namedMethod (JsHeap.nameLiteral "groupCollapsed") (JsHeap.nameLiteral "console.groupCollapsed") consoleWriteArgs
                JsObjectDef.namedMethod (JsHeap.nameLiteral "groupEnd") (JsHeap.nameLiteral "console.groupEnd") noop0
                JsObjectDef.namedMethod (JsHeap.nameLiteral "clear") (JsHeap.nameLiteral "console.clear") noop0
                JsObjectDef.namedMethod (JsHeap.nameLiteral "trace") (JsHeap.nameLiteral "console.trace") consoleWriteArgs
            ]
            |> JsObjectDef.value

        and cryptoGetRandomValues (_thisArg: JsHeap.Value) (arrayValue: JsHeap.Value) =
            let len = numericInt (JsHeap.get arrayValue (JsHeap.nameLiteral "length"))
            let mutable i = 0L
            while i < len do
                let byteValue = ((i * 1103515245L) + 12345L) &&& 255L
                JsHeap.setByValue arrayValue (JsHeap.int i) (JsHeap.int byteValue) |> ignore
                i <- i + 1L
            arrayValue

        and cryptoRandomUuid (_thisArg: JsHeap.Value) =
            JsHeap.stringLiteral "00000000-0000-4000-8000-000000000000"

        and createCryptoObject () =
            JsObjectDef.defineDefault<CryptoBrand> [
                JsObjectDef.namedMethod (JsHeap.nameLiteral "getRandomValues") (JsHeap.nameLiteral "crypto.getRandomValues") cryptoGetRandomValues
                JsObjectDef.namedMethod (JsHeap.nameLiteral "randomUUID") (JsHeap.nameLiteral "crypto.randomUUID") cryptoRandomUuid
            ]
            |> JsObjectDef.value

        and trustedResourceWrappedValue (value: JsHeap.Value) =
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

        and trustedTypePolicyApply (thisArg: JsHeap.Value) (methodName: JsHeap.Value) (value: JsHeap.Value) =
            let rules = JsHeap.get thisArg (JsHeap.nameLiteral "__trustedTypesRules")
            let callback = if isObjectLike rules then JsHeap.getByValue rules methodName else JsHeap.undefined()
            let input = domStringValue (trustedResourceWrappedValue value)
            let result =
                if isFunction callback then
                    JsHeap.call1 callback rules input
                else
                    input
            domStringValue (trustedResourceWrappedValue result)

        and trustedTypePolicyCreateHtml (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            trustedTypePolicyApply thisArg (JsHeap.stringLiteral "createHTML") value

        and trustedTypePolicyCreateScript (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            trustedTypePolicyApply thisArg (JsHeap.stringLiteral "createScript") value

        and trustedTypePolicyCreateScriptUrl (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            trustedTypePolicyApply thisArg (JsHeap.stringLiteral "createScriptURL") value

        and createTrustedTypePolicyObject () =
            JsObjectDef.defineDefault<TrustedTypePolicyBrand> [
                JsObjectDef.namedMethod (JsHeap.nameLiteral "createHTML") (JsHeap.nameLiteral "TrustedTypePolicy.createHTML") trustedTypePolicyCreateHtml
                JsObjectDef.namedMethod (JsHeap.nameLiteral "createScript") (JsHeap.nameLiteral "TrustedTypePolicy.createScript") trustedTypePolicyCreateScript
                JsObjectDef.namedMethod (JsHeap.nameLiteral "createScriptURL") (JsHeap.nameLiteral "TrustedTypePolicy.createScriptURL") trustedTypePolicyCreateScriptUrl
            ]
            |> JsObjectDef.value

        and trustedTypesCreatePolicy (_thisArg: JsHeap.Value) (_name: JsHeap.Value) (rules: JsHeap.Value) =
            let policy = createTrustedTypePolicyObject()
            JsHeap.defineOwnData policy (JsHeap.nameLiteral "__trustedTypesRules") rules |> ignore
            JsHeap.defineOwnData policy (JsHeap.nameLiteral "name") (domStringValue _name) |> ignore
            policy

        and trustedTypesIsTypedValue (_thisArg: JsHeap.Value) (_value: JsHeap.Value) =
            JsHeap.bool false

        and createTrustedTypesObject () =
            JsObjectDef.defineDefault<TrustedTypesBrand> [
                JsObjectDef.namedMethod (JsHeap.nameLiteral "createPolicy") (JsHeap.nameLiteral "trustedTypes.createPolicy") trustedTypesCreatePolicy
                JsObjectDef.namedMethod (JsHeap.nameLiteral "isHTML") (JsHeap.nameLiteral "trustedTypes.isHTML") trustedTypesIsTypedValue
                JsObjectDef.namedMethod (JsHeap.nameLiteral "isScript") (JsHeap.nameLiteral "trustedTypes.isScript") trustedTypesIsTypedValue
                JsObjectDef.namedMethod (JsHeap.nameLiteral "isScriptURL") (JsHeap.nameLiteral "trustedTypes.isScriptURL") trustedTypesIsTypedValue
            ]
            |> JsObjectDef.value

        and mediaQueryAddListener (thisArg: JsHeap.Value) (listener: JsHeap.Value) =
            JsHeap.arrayPush (JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.mediaQueryListeners) listener |> ignore
            JsHeap.undefined()

        and mediaQueryRemoveListener (_thisArg: JsHeap.Value) (_listener: JsHeap.Value) =
            JsHeap.undefined()

        and mediaQueryAddEventListener (thisArg: JsHeap.Value) (_typeName: JsHeap.Value) (listener: JsHeap.Value) =
            mediaQueryAddListener thisArg listener

        and mediaQueryRemoveEventListener (_thisArg: JsHeap.Value) (_typeName: JsHeap.Value) (_listener: JsHeap.Value) =
            JsHeap.undefined()

        and windowMatchMedia (_thisArg: JsHeap.Value) (query: JsHeap.Value) =
            let matches = HostDom.matchMedia (textChain query) <> 0L
            let list =
                JsObjectDef.defineDefault<MediaQueryListBrand> [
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

        and windowGetComputedStyle (_thisArg: JsHeap.Value) (element: JsHeap.Value) =
            if usable element then computedStyleObjectForOwner element else computedStyleObjectForOwner (JsHeap.undefined())

        and fontsLoad (_thisArg: JsHeap.Value) (_query: JsHeap.Value) =
            promiseResolveValue (JsHeap.newArray 0L)

        and createFontsObject () =
            let ready = promiseResolveValue (JsHeap.newArray 0L)
            JsObjectDef.defineDefault<FontFaceSetBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "ready") ready
                JsObjectDef.data (JsHeap.nameLiteral "status") (JsHeap.stringLiteral "loaded")
                JsObjectDef.namedMethod (JsHeap.nameLiteral "addEventListener") (JsHeap.nameLiteral "FontFaceSet.addEventListener") noop2
                JsObjectDef.namedMethod (JsHeap.nameLiteral "removeEventListener") (JsHeap.nameLiteral "FontFaceSet.removeEventListener") noop2
                JsObjectDef.namedMethod (JsHeap.nameLiteral "dispatchEvent") (JsHeap.nameLiteral "FontFaceSet.dispatchEvent") returnFalse0
                JsObjectDef.namedMethod (JsHeap.nameLiteral "check") (JsHeap.nameLiteral "FontFaceSet.check") returnTrue0
                JsObjectDef.namedMethod (JsHeap.nameLiteral "load") (JsHeap.nameLiteral "FontFaceSet.load") fontsLoad
            ]
            |> JsObjectDef.value

        and ytcsiNamespace () =
            JsObjectDef.defineDefault<YtcsiBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "tick") (JsHeap.newObject())
                JsObjectDef.data (JsHeap.nameLiteral "info") (JsHeap.newObject())
                JsObjectDef.data (JsHeap.nameLiteral "gel") (JsHeap.newObject())
            ]
            |> JsObjectDef.value

        and ytcsiGt (thisArg: JsHeap.Value) (name: JsHeap.Value) =
            let key = JsHeap.concat (JsHeap.toString name) (JsHeap.stringLiteral "data_")
            let existing = JsHeap.getByValue thisArg key
            if usable existing then
                existing
            else
                let ns = ytcsiNamespace()
                JsHeap.setByValue thisArg key ns |> ignore
                ns

        and ytcsiNow (_thisArg: JsHeap.Value) =
            JsHeap.int 0L

        and ytcsiTick (thisArg: JsHeap.Value) (label: JsHeap.Value) (timeValue: JsHeap.Value) (nsName: JsHeap.Value) =
            let ns = ytcsiGt thisArg nsName
            JsHeap.set (JsHeap.get ns (JsHeap.nameLiteral "tick")) (JsHeap.nameLiteral "last") (JsHeap.toString label) |> ignore
            JsHeap.setByValue (JsHeap.get ns (JsHeap.nameLiteral "tick")) (JsHeap.toString label) timeValue |> ignore
            JsHeap.undefined()

        and ytcsiInfo (thisArg: JsHeap.Value) (key: JsHeap.Value) (value: JsHeap.Value) (nsName: JsHeap.Value) =
            let ns = ytcsiGt thisArg nsName
            let info = JsHeap.get ns (JsHeap.nameLiteral "info")
            JsHeap.setByValue info (JsHeap.toString key) value |> ignore
            info

        and ytcsiInfoGel (thisArg: JsHeap.Value) (payload: JsHeap.Value) (nsName: JsHeap.Value) =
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

        and createYtcsiObject () =
            JsObjectDef.defineDefault<YtcsiBrand> [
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

        and intlSupportedLocalesOf (_thisArg: JsHeap.Value) (locales: JsHeap.Value) =
            let result = JsHeap.newArray 0L
            if JsHeap.kind locales = JsHeap.ValueKind.array then
                let mutable i = 0L
                let len = JsHeap.arrayLength locales
                while i < len do
                    let locale = JsHeap.arrayGet locales i
                    if usable locale then
                        JsHeap.arrayPush result (JsHeap.toString locale) |> ignore
                    i <- i + 1L
            elif usable locales then
                JsHeap.arrayPush result (JsHeap.toString locales) |> ignore
            result

        and intlDateTimeFormatResolvedOptions (_thisArg: JsHeap.Value) =
            JsObjectDef.defineDefault<IntlDateTimeFormatBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "locale") (JsHeap.stringLiteral "en-US")
                JsObjectDef.data (JsHeap.nameLiteral "calendar") (JsHeap.stringLiteral "gregory")
                JsObjectDef.data (JsHeap.nameLiteral "numberingSystem") (JsHeap.stringLiteral "latn")
                JsObjectDef.data (JsHeap.nameLiteral "timeZone") (JsHeap.stringLiteral "UTC")
            ]
            |> JsObjectDef.value

        and intlDateTimeFormatFormat (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            JsHeap.toString value

        and intlDateTimeFormatCtor (thisArg: JsHeap.Value) =
            let self = if isObjectLike thisArg then thisArg else JsHeap.newObject()
            JsObjectDef.ofValue<IntlDateTimeFormatBrand> self
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "resolvedOptions")
                (JsHeap.nameLiteral "Intl.DateTimeFormat.resolvedOptions")
                intlDateTimeFormatResolvedOptions
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "format")
                (JsHeap.nameLiteral "Intl.DateTimeFormat.format")
                intlDateTimeFormatFormat
            |> JsObjectDef.value

        and intlNumberFormatResolvedOptions (_thisArg: JsHeap.Value) =
            JsObjectDef.defineDefault<IntlNumberFormatBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "locale") (JsHeap.stringLiteral "en-US")
                JsObjectDef.data (JsHeap.nameLiteral "numberingSystem") (JsHeap.stringLiteral "latn")
                JsObjectDef.data (JsHeap.nameLiteral "style") (JsHeap.stringLiteral "decimal")
            ]
            |> JsObjectDef.value

        and intlNumberFormatFormat (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            JsHeap.toString value

        and intlNumberFormatCtor (thisArg: JsHeap.Value) =
            let self = if isObjectLike thisArg then thisArg else JsHeap.newObject()
            JsObjectDef.ofValue<IntlNumberFormatBrand> self
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "resolvedOptions")
                (JsHeap.nameLiteral "Intl.NumberFormat.resolvedOptions")
                intlNumberFormatResolvedOptions
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "format")
                (JsHeap.nameLiteral "Intl.NumberFormat.format")
                intlNumberFormatFormat
            |> JsObjectDef.value

        and createIntlObject () =
            let dateTimeFormat = JsHeap.functionValue intlDateTimeFormatCtor (JsHeap.nameLiteral "Intl.DateTimeFormat")
            JsHeap.defineOwnData
                dateTimeFormat
                (JsHeap.nameLiteral "supportedLocalesOf")
                (JsHeap.functionValue intlSupportedLocalesOf (JsHeap.nameLiteral "Intl.DateTimeFormat.supportedLocalesOf"))
            |> ignore
            let numberFormat = JsHeap.functionValue intlNumberFormatCtor (JsHeap.nameLiteral "Intl.NumberFormat")
            JsHeap.defineOwnData
                numberFormat
                (JsHeap.nameLiteral "supportedLocalesOf")
                (JsHeap.functionValue intlSupportedLocalesOf (JsHeap.nameLiteral "Intl.NumberFormat.supportedLocalesOf"))
            |> ignore
            JsObjectDef.defineDefault<IntlBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "DateTimeFormat") dateTimeFormat
                JsObjectDef.data (JsHeap.nameLiteral "NumberFormat") numberFormat
            ]
            |> JsObjectDef.value

        and dynamicImportStub (_thisArg: JsHeap.Value) (_specifier: JsHeap.Value) =
            promiseResolveValue (JsHeap.undefined())

        and customElementDefinitions () =
            let state = domState()
            let existing = JsHeap.get state (JsHeap.nameLiteral "customElementDefinitions")
            if isObjectLike existing then
                existing
            else
                let created = JsHeap.newObject()
                JsHeap.set state (JsHeap.nameLiteral "customElementDefinitions") created |> ignore
                created

        and customElementNames () =
            let state = domState()
            let existing = JsHeap.get state (JsHeap.nameLiteral "customElementNames")
            if JsHeap.kind existing = JsHeap.ValueKind.array then
                existing
            else
                let created = JsHeap.newArray 0L
                JsHeap.set state (JsHeap.nameLiteral "customElementNames") created |> ignore
                created

        and customElementConstructionStack () =
            let state = domState()
            let existing = JsHeap.get state (JsHeap.nameLiteral "customElementConstructionStack")
            if JsHeap.kind existing = JsHeap.ValueKind.array then
                existing
            else
                let created = JsHeap.newArray 0L
                JsHeap.set state (JsHeap.nameLiteral "customElementConstructionStack") created |> ignore
                created

        and customElementConstructionDepth () =
            let value = JsHeap.get (domState()) (JsHeap.nameLiteral "customElementConstructionDepth")
            if JsHeap.kind value = JsHeap.ValueKind.number then
                let depth = JsHeap.intValue value
                if depth > 0L then depth else 0L
            else
                0L

        and customElementSetConstructionDepth (depth: int64) =
            JsHeap.set
                (domState())
                (JsHeap.nameLiteral "customElementConstructionDepth")
                (JsHeap.int (if depth > 0L then depth else 0L))
            |> ignore

        and customElementPushConstruction (element: JsHeap.Value) =
            let depth = customElementConstructionDepth()
            JsHeap.arraySet (customElementConstructionStack()) depth element |> ignore
            customElementSetConstructionDepth (depth + 1L)

        and customElementPopConstruction () =
            let depth = customElementConstructionDepth()
            if depth > 0L then
                let nextDepth = depth - 1L
                JsHeap.arraySet (customElementConstructionStack()) nextDepth (JsHeap.undefined()) |> ignore
                customElementSetConstructionDepth nextDepth

        and customElementConstructingElement () =
            let depth = customElementConstructionDepth()
            if depth > 0L then
                let value = JsHeap.arrayGetIndex (customElementConstructionStack()) (depth - 1L)
                if isObjectLike value then value else JsHeap.undefined()
            else
                JsHeap.undefined()

        and customElementName (value: JsHeap.Value) =
            lowerText value

        and customElementNameHasHyphen (name: JsHeap.Value) =
            let len = JsHeap.stringLength name
            let mutable i = 0L
            let mutable found = false
            while i < len && not found do
                if JsHeap.stringCharCodeAt name i = 45L then
                    found <- true
                i <- i + 1L
            found

        and customElementCtorForName (name: JsHeap.Value) =
            if not (customElementNameHasHyphen name) then
                JsHeap.undefined()
            else
                let definitions = customElementDefinitions()
                let ctor = JsHeap.getByValue definitions name
                if isFunction ctor then ctor else JsHeap.undefined()

        and customElementNameForCtor (ctor: JsHeap.Value) =
            let names = customElementNames()
            let definitions = customElementDefinitions()
            let length = JsHeap.arrayLength names
            let mutable i = 0L
            let mutable found = JsHeap.stringLiteral ""
            while i < length && JsHeap.stringLength found = 0L do
                let name = JsHeap.arrayGetIndex names i
                let candidate = JsHeap.getByValue definitions name
                if isFunction candidate && candidate = ctor then
                    found <- name
                i <- i + 1L
            found

        and customElementPrototypeForCtor (ctor: JsHeap.Value) =
            if isFunction ctor then
                let prototype = JsHeap.get ctor (JsHeap.nameLiteral "prototype")
                if isObjectLike prototype then prototype else currentHTMLElementPrototype()
            else
                currentHTMLElementPrototype()

        and setObjectPrototypeIfPossible (obj: JsHeap.Value) (prototype: JsHeap.Value) =
            if isObjectLike obj && isObjectLike prototype then
                JsHeap.setPrototype obj prototype |> ignore
            obj

        and customElementTagName (element: JsHeap.Value) =
            let handle = handleOf element
            if HostDom.id handle > 0L then
                elementLocalNameText element
            else
                customElementName (JsHeap.get element (JsHeap.nameLiteral "tagName"))

        and customElementIsUpgraded (element: JsHeap.Value) =
            JsHeap.hiddenGet element JsHeap.HiddenSlot.customElementUpgraded = JsHeap.bool true

        and customElementMarkUpgraded (element: JsHeap.Value) =
            JsHeap.hiddenSet element JsHeap.HiddenSlot.customElementUpgraded (JsHeap.bool true) |> ignore
            JsHeap.hiddenSet element JsHeap.HiddenSlot.customElementState (JsHeap.int 1L) |> ignore

        and customElementDisableUpgradeActive (element: JsHeap.Value) =
            if JsHeap.get element (JsHeap.nameLiteral "__isUpgradeDisabled") <> JsHeap.bool true then
                false
            else
                let hasAttribute = JsHeap.get element (JsHeap.nameLiteral "hasAttribute")
                if isFunction hasAttribute then
                    JsHeap.call1 hasAttribute element (JsHeap.stringLiteral "disable-upgrade") = JsHeap.bool true
                else
                    false

        and customElementInvokeLifecycle (element: JsHeap.Value) (callbackName: JsHeap.Name) =
            if customElementIsUpgraded element then
                let callback = JsHeap.get element callbackName
                if isFunction callback then
                    JsHeap.call0 callback element |> ignore
            JsHeap.undefined()

        and customElementPatchedLifecycleController (element: JsHeap.Value) =
            if truthyForReflectedAttribute (JsHeap.get element (JsHeap.nameLiteral "usePatchedLifecycles")) then
                let controller = JsHeap.get element (JsHeap.nameLiteral "polymerController")
                if isObjectLike controller then controller else element
            else
                JsHeap.undefined()

        and customElementInvokePatchedConnected (element: JsHeap.Value) =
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

        and customElementInvokePatchedDisconnected (element: JsHeap.Value) =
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

        and customElementConnected (element: JsHeap.Value) =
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

        and customElementDisconnected (element: JsHeap.Value) =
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

        and customElementHandleIsConnected (handle: HostDom.NodeHandle) =
            let documentElementHandle = cachedDocumentElementHandle()
            let bodyHandle = cachedDocumentBodyHandle()
            let raw = HostDom.id handle
            let documentElementRaw = HostDom.id documentElementHandle
            let bodyRaw = HostDom.id bodyHandle
            let mutable current = handle
            let mutable currentRaw = raw
            let mutable connected = false
            let mutable guard = 0L
            while currentRaw > 0L && not connected && guard < 1024L do
                connected <-
                    (documentElementRaw > 0L && currentRaw = documentElementRaw)
                    || (bodyRaw > 0L && currentRaw = bodyRaw)
                if not connected then
                    current <- HostDom.parentNode current
                    currentRaw <- HostDom.id current
                    guard <- guard + 1L
            connected

        and customElementConnectedSubtree (handle: HostDom.NodeHandle) =
            if HostDom.id handle > 0L then
                if cachedNodeTypeOfHandle handle = 1L then
                    let name = lowerText (textFromChainAndRelease (HostDom.tagNameChain handle))
                    let ctor = customElementCtorForName name
                    let element = customElementObjectForHandle (customElementPrototypeForCtor ctor) handle 1L
                    let alreadyUpgraded = customElementIsUpgraded element
                    if isFunction ctor then
                        customElementUpgradeElement element name ctor |> ignore
                    if alreadyUpgraded && customElementIsUpgraded element then
                        customElementConnected element |> ignore

                let mutable child = HostDom.firstChild handle
                while HostDom.id child > 0L do
                    let next = HostDom.nextSibling child
                    customElementConnectedSubtree child |> ignore
                    child <- next
            JsHeap.undefined()

        and customElementDisconnectedSubtree (handle: HostDom.NodeHandle) =
            if HostDom.id handle > 0L then
                if cachedNodeTypeOfHandle handle = 1L then
                    let element = customElementObjectForHandle (currentHTMLElementPrototype()) handle 1L
                    customElementDisconnected element |> ignore

                let mutable child = HostDom.firstChild handle
                while HostDom.id child > 0L do
                    let next = HostDom.nextSibling child
                    customElementDisconnectedSubtree child |> ignore
                    child <- next
            JsHeap.undefined()

        and customElementApplyConnectionChange (handle: HostDom.NodeHandle) (wasConnected: bool) (isConnectedNow: bool) =
            if wasConnected && not isConnectedNow then
                customElementDisconnectedSubtree handle |> ignore
            elif not wasConnected && isConnectedNow then
                customElementConnectedSubtree handle |> ignore
            JsHeap.undefined()

        and customElementObservedListLike (value: JsHeap.Value) =
            let valueKind = JsHeap.kind value
            if valueKind = JsHeap.ValueKind.array then
                true
            elif isObjectLike value then
                let lengthValue = JsHeap.get value (JsHeap.nameLiteral "length")
                JsHeap.kind lengthValue = JsHeap.ValueKind.number && JsHeap.intValue lengthValue >= 0L
            else
                false

        and customElementObservedDescriptor (ctor: JsHeap.Value) (key: JsHeap.Value) =
            let mutable current = ctor
            let mutable descriptor = JsHeap.undefined()
            let mutable guard = 0L
            while isObjectLike current && not (usable descriptor) && guard < 32L do
                descriptor <- JsHeap.getOwnPropertyDescriptor current key
                if not (usable descriptor) then
                    current <- JsHeap.prototypeOf current
                guard <- guard + 1L
            descriptor

        and customElementObservedValueFromDescriptor (descriptor: JsHeap.Value) (thisArg: JsHeap.Value) =
            if not (usable descriptor) then
                JsHeap.undefined()
            else
                let getter = JsHeap.get descriptor (JsHeap.nameLiteral "get")
                if isFunction getter then
                    JsHeap.call0 getter thisArg
                else
                    let value = JsHeap.get descriptor (JsHeap.nameLiteral "value")
                    if usable value then value else JsHeap.undefined()

        and customElementObservedAttributes (ctor: JsHeap.Value) =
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
                    elif usable observedByName then
                        observedByName
                    else
                        descriptorValue

        and customElementObservedContains (ctor: JsHeap.Value) (name: JsHeap.Value) =
            let observed = customElementObservedAttributes ctor
            if not (usable observed) then
                true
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
                let mutable i = 0L
                let mutable found = false
                while i < length && not found do
                    let itemValue =
                        if observedKind = JsHeap.ValueKind.array then
                            JsHeap.arrayGetIndex observed i
                        else
                            JsHeap.getByValue observed (JsHeap.int i)
                    let item = lowerText itemValue
                    if stringValueEquals item name then
                        found <- true
                    i <- i + 1L
                found

        and customElementMaybeAttributeChanged (element: JsHeap.Value) (name: JsHeap.Value) (oldValue: JsHeap.Value) (newValue: JsHeap.Value) =
            if customElementIsUpgraded element then
                let ctor = customElementCtorForName (customElementTagName element)
                if isFunction ctor && customElementObservedContains ctor name then
                    let callback = JsHeap.get element (JsHeap.nameLiteral "attributeChangedCallback")
                    if isFunction callback then
                        JsHeap.call3 callback element name oldValue newValue |> ignore
            JsHeap.undefined()

        and elementAttributeValueOrNull (element: JsHeap.Value) (name: JsHeap.Value) =
            let handle = handleOf element
            if HostDom.hasAttribute handle (textChain name) <> 0L then
                textFromChainAndRelease (HostDom.getAttributeChain handle (textChain name))
            else
                JsHeap.null_()

        and customElementInvokeExistingAttributeCallbacks (element: JsHeap.Value) (ctor: JsHeap.Value) =
            if customElementIsUpgraded element && isFunction ctor then
                let handle = handleOf element
                let callback = JsHeap.get element (JsHeap.nameLiteral "attributeChangedCallback")
                if HostDom.id handle > 0L && isFunction callback then
                    let names = JsHeap.newArray 0L
                    let values = JsHeap.newArray 0L
                    let count = HostDom.attributeCount handle
                    let mutable i = 0L
                    while i < count do
                        let name = textFromChainAndRelease (HostDom.attributeNameChain handle i)
                        if customElementObservedContains ctor name then
                            let value = textFromChainAndRelease (HostDom.getAttributeChain handle (textChain name))
                            JsHeap.arrayPush names name |> ignore
                            JsHeap.arrayPush values value |> ignore
                        i <- i + 1L
                    let length = JsHeap.arrayLength names
                    let mutable j = 0L
                    while j < length do
                        JsHeap.call3 callback element (JsHeap.arrayGetIndex names j) (JsHeap.null_()) (JsHeap.arrayGetIndex values j) |> ignore
                        j <- j + 1L
            JsHeap.undefined()

        and customElementIsConnected (element: JsHeap.Value) =
            customElementHandleIsConnected (handleOf element)

        and customElementRemoveOwnDomSurface (element: JsHeap.Value) =
            let deleteOwn (name: JsHeap.Name) =
                JsHeap.deleteOwn element name |> ignore

            deleteOwn (JsHeap.nameLiteral "addEventListener")
            deleteOwn (JsHeap.nameLiteral "removeEventListener")
            deleteOwn (JsHeap.nameLiteral "dispatchEvent")
            deleteOwn (JsHeap.nameLiteral "appendChild")
            deleteOwn (JsHeap.nameLiteral "removeChild")
            deleteOwn (JsHeap.nameLiteral "insertBefore")
            deleteOwn (JsHeap.nameLiteral "replaceChild")
            deleteOwn (JsHeap.nameLiteral "cloneNode")
            deleteOwn (JsHeap.nameLiteral "contains")
            deleteOwn (JsHeap.nameLiteral "getRootNode")
            deleteOwn (JsHeap.nameLiteral "childNodes")
            deleteOwn (JsHeap.nameLiteral "parentNode")
            deleteOwn (JsHeap.nameLiteral "parentElement")
            deleteOwn (JsHeap.nameLiteral "ownerDocument")
            deleteOwn (JsHeap.nameLiteral "firstChild")
            deleteOwn (JsHeap.nameLiteral "lastChild")
            deleteOwn (JsHeap.nameLiteral "nextSibling")
            deleteOwn (JsHeap.nameLiteral "previousSibling")
            deleteOwn (JsHeap.nameLiteral "nodeType")
            deleteOwn (JsHeap.nameLiteral "nodeName")
            deleteOwn (JsHeap.nameLiteral "isConnected")
            deleteOwn (JsHeap.nameLiteral "textContent")
            deleteOwn (JsHeap.nameLiteral "setAttribute")
            deleteOwn (JsHeap.nameLiteral "getAttribute")
            deleteOwn (JsHeap.nameLiteral "getAttributeNames")
            deleteOwn (JsHeap.nameLiteral "hasAttribute")
            deleteOwn (JsHeap.nameLiteral "removeAttribute")
            deleteOwn (JsHeap.nameLiteral "setStyle")
            deleteOwn (JsHeap.nameLiteral "querySelector")
            deleteOwn (JsHeap.nameLiteral "querySelectorAll")
            deleteOwn (JsHeap.nameLiteral "getElementsByClassName")
            deleteOwn (JsHeap.nameLiteral "getElementsByTagName")
            deleteOwn (JsHeap.nameLiteral "matches")
            deleteOwn (JsHeap.nameLiteral "closest")
            deleteOwn (JsHeap.nameLiteral "insertAdjacentHTML")
            deleteOwn (JsHeap.nameLiteral "getContext")
            deleteOwn (JsHeap.nameLiteral "animate")
            deleteOwn (JsHeap.nameLiteral "getAnimations")
            deleteOwn (JsHeap.nameLiteral "attachShadow")
            deleteOwn (JsHeap.nameLiteral "id")
            deleteOwn (JsHeap.nameLiteral "className")
            deleteOwn (JsHeap.nameLiteral "src")
            deleteOwn (JsHeap.nameLiteral "href")
            deleteOwn (JsHeap.nameLiteral "value")
            deleteOwn (JsHeap.nameLiteral "type")
            deleteOwn (JsHeap.nameLiteral "rel")
            deleteOwn (JsHeap.nameLiteral "name")
            deleteOwn (JsHeap.nameLiteral "title")
            deleteOwn (JsHeap.nameLiteral "alt")
            deleteOwn (JsHeap.nameLiteral "placeholder")
            deleteOwn (JsHeap.nameLiteral "disabled")
            deleteOwn (JsHeap.nameLiteral "checked")
            deleteOwn (JsHeap.nameLiteral "selected")
            deleteOwn (JsHeap.nameLiteral "multiple")
            deleteOwn (JsHeap.nameLiteral "required")
            deleteOwn (JsHeap.nameLiteral "async")
            deleteOwn (JsHeap.nameLiteral "defer")
            deleteOwn (JsHeap.nameLiteral "hidden")
            deleteOwn (JsHeap.nameLiteral "tagName")
            deleteOwn (JsHeap.nameLiteral "localName")
            deleteOwn (JsHeap.nameLiteral "namespaceURI")
            deleteOwn (JsHeap.nameLiteral "prefix")
            deleteOwn (JsHeap.nameLiteral "children")
            deleteOwn (JsHeap.nameLiteral "firstElementChild")
            deleteOwn (JsHeap.nameLiteral "lastElementChild")
            deleteOwn (JsHeap.nameLiteral "nextElementSibling")
            deleteOwn (JsHeap.nameLiteral "previousElementSibling")
            deleteOwn (JsHeap.nameLiteral "classList")
            deleteOwn (JsHeap.nameLiteral "dataset")
            deleteOwn (JsHeap.nameLiteral "attributes")
            deleteOwn (JsHeap.nameLiteral "style")
            deleteOwn (JsHeap.nameLiteral "shadowRoot")
            deleteOwn (JsHeap.nameLiteral "text")
            deleteOwn (JsHeap.nameLiteral "clientWidth")
            deleteOwn (JsHeap.nameLiteral "clientHeight")
            deleteOwn (JsHeap.nameLiteral "offsetWidth")
            deleteOwn (JsHeap.nameLiteral "offsetHeight")
            deleteOwn (JsHeap.nameLiteral "readyState")
            deleteOwn (JsHeap.nameLiteral "innerHTML")
            deleteOwn (JsHeap.nameLiteral "content")
            deleteOwn (JsHeap.nameLiteral "outerHTML")
            deleteOwn (JsHeap.nameLiteral "currentTime")
            deleteOwn (JsHeap.nameLiteral "duration")
            deleteOwn (JsHeap.nameLiteral "paused")
            deleteOwn (JsHeap.nameLiteral "ended")
            deleteOwn (JsHeap.nameLiteral "networkState")
            deleteOwn (JsHeap.nameLiteral "load")
            deleteOwn (JsHeap.nameLiteral "play")
            deleteOwn (JsHeap.nameLiteral "pause")
            deleteOwn (JsHeap.nameLiteral "canPlayType")
            element

        and customElementUpgradeElement (element: JsHeap.Value) (name: JsHeap.Value) (ctor: JsHeap.Value) =
            if isObjectLike element && isFunction ctor && not (customElementIsUpgraded element) then
                let prototype = customElementPrototypeForCtor ctor
                setObjectPrototypeIfPossible element prototype |> ignore
                customElementRemoveOwnDomSurface element |> ignore
                customElementMarkUpgraded element
                customElementPushConstruction element
                JsHeap.call0 ctor element |> ignore
                customElementPopConstruction()
                customElementInvokeExistingAttributeCallbacks element ctor |> ignore
                if customElementIsConnected element then
                    customElementConnected element |> ignore
            element

        and customElementObjectForHandle (prototype: JsHeap.Value) (handle: HostDom.NodeHandle) (nodeKind: int64) =
            let raw = HostDom.id handle
            if raw > 0L then
                let wrap = HostDom.nodeForHandleCallback()
                let currentWrapper =
                    if isFunction wrap then
                        JsHeap.call1 wrap (JsHeap.globalThis()) (JsHeap.int raw)
                    else
                        JsHeap.undefined()
                if isObjectLike currentWrapper then
                    currentWrapper
                else
                    objectForHandleWithNodeType prototype handle nodeKind
            else
                JsHeap.null_()

        and customElementUpgradeHandle (handle: HostDom.NodeHandle) (name: JsHeap.Value) (ctor: JsHeap.Value) =
            if HostDom.id handle > 0L then
                customElementUpgradeElement (customElementObjectForHandle (customElementPrototypeForCtor ctor) handle 1L) name ctor |> ignore
            JsHeap.undefined()

        and customElementUpgradeRootByName (root: JsHeap.Value) (name: JsHeap.Value) (ctor: JsHeap.Value) =
            if isFunction ctor then
                let rootHandle0 = handleOf root
                let rootHandle =
                    if HostDom.id rootHandle0 > 0L then rootHandle0 else cachedDocumentElementHandle()
                if HostDom.id rootHandle > 0L then
                    if cachedNodeTypeOfHandle rootHandle = 1L then
                        let rootName = lowerText (textFromChainAndRelease (HostDom.tagNameChain rootHandle))
                        if stringValueEquals rootName name then
                            customElementUpgradeHandle rootHandle name ctor |> ignore
                    let count = HostDom.querySelectorAllCount rootHandle (textChain name)
                    let mutable i = 0L
                    while i < count do
                        customElementUpgradeHandle (HostDom.querySelectorAllNth rootHandle (textChain name) i) name ctor |> ignore
                        i <- i + 1L
                let querySelector = JsHeap.get root (JsHeap.nameLiteral "querySelector")
                if isFunction querySelector then
                    let element = JsHeap.call1 querySelector root name
                    if isObjectLike element then
                        customElementUpgradeElement element name ctor |> ignore
                let querySelectorAll = JsHeap.get root (JsHeap.nameLiteral "querySelectorAll")
                if isFunction querySelectorAll then
                    let matches = JsHeap.call1 querySelectorAll root name
                    if isObjectLike matches then
                        let lengthValue = JsHeap.get matches (JsHeap.nameLiteral "length")
                        let length =
                            if JsHeap.kind lengthValue = JsHeap.ValueKind.number then
                                JsHeap.intValue lengthValue
                            elif JsHeap.kind matches = JsHeap.ValueKind.array then
                                JsHeap.arrayLength matches
                            else
                                0L
                        let mutable j = 0L
                        while j < length do
                            let element =
                                if JsHeap.kind matches = JsHeap.ValueKind.array then
                                    JsHeap.arrayGetIndex matches j
                                else
                                    JsHeap.getByValue matches (JsHeap.int j)
                            if isObjectLike element then
                                customElementUpgradeElement element name ctor |> ignore
                            j <- j + 1L
            JsHeap.undefined()

        and customElementUpgradeAll (root: JsHeap.Value) =
            let names = customElementNames()
            let definitions = customElementDefinitions()
            let length = JsHeap.arrayLength names
            let mutable i = 0L
            while i < length do
                let name = JsHeap.arrayGetIndex names i
                let ctor = JsHeap.getByValue definitions name
                if isFunction ctor then
                    customElementUpgradeRootByName root name ctor |> ignore
                i <- i + 1L
            JsHeap.undefined()

        and customElementUpgradeDefinedSubtree (handle: HostDom.NodeHandle) =
            if HostDom.id handle > 0L then
                if cachedNodeTypeOfHandle handle = 1L then
                    let name = lowerText (textFromChainAndRelease (HostDom.tagNameChain handle))
                    let ctor = customElementCtorForName name
                    if isFunction ctor then
                        let element = customElementObjectForHandle (customElementPrototypeForCtor ctor) handle 1L
                        customElementUpgradeElement element name ctor |> ignore

                let mutable child = HostDom.firstChild handle
                while HostDom.id child > 0L do
                    let next = HostDom.nextSibling child
                    customElementUpgradeDefinedSubtree child |> ignore
                    child <- next
            JsHeap.undefined()

        and activeDocumentObject () =
            let active = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "document")
            if isObjectLike active then active else documentObject()

        and customElementUpgradeDocumentRootsByName (document: JsHeap.Value) (name: JsHeap.Value) (ctor: JsHeap.Value) =
            if isObjectLike document then
                customElementUpgradeRootByName document name ctor |> ignore
                let documentElement = JsHeap.get document (JsHeap.nameLiteral "documentElement")
                if isObjectLike documentElement then
                    customElementUpgradeRootByName documentElement name ctor |> ignore
                let body = JsHeap.get document (JsHeap.nameLiteral "body")
                if isObjectLike body then
                    customElementUpgradeRootByName body name ctor |> ignore
            JsHeap.undefined()

        and customElementUpgradeActiveRootsByName (name: JsHeap.Value) (ctor: JsHeap.Value) =
            let document = documentObject()
            customElementUpgradeDocumentRootsByName document name ctor |> ignore
            let activeDocument = activeDocumentObject()
            if activeDocument <> document then
                customElementUpgradeDocumentRootsByName activeDocument name ctor |> ignore
            JsHeap.undefined()

        and customElementUpgradeDefinedRoot (root: JsHeap.Value) =
            let rootHandle0 = handleOf root
            let rootHandle =
                if HostDom.id rootHandle0 > 0L then rootHandle0 else cachedDocumentElementHandle()
            if HostDom.id rootHandle > 0L then
                customElementUpgradeDefinedSubtree rootHandle |> ignore
            JsHeap.undefined()

        and customElementUpgradeDefinedDocumentRoots (document: JsHeap.Value) =
            if isObjectLike document then
                customElementUpgradeDefinedRoot document |> ignore
                let documentElement = JsHeap.get document (JsHeap.nameLiteral "documentElement")
                if isObjectLike documentElement then
                    customElementUpgradeDefinedRoot documentElement |> ignore
                let body = JsHeap.get document (JsHeap.nameLiteral "body")
                if isObjectLike body then
                    customElementUpgradeDefinedRoot body |> ignore
            JsHeap.undefined()

        and customElementUpgradeDefinedActiveRoots () =
            let document = documentObject()
            customElementUpgradeDefinedDocumentRoots document |> ignore
            let activeDocument = activeDocumentObject()
            if activeDocument <> document then
                customElementUpgradeDefinedDocumentRoots activeDocument |> ignore
            JsHeap.undefined()

        and customElementUpgradeAllDocumentRoots (document: JsHeap.Value) =
            if isObjectLike document then
                customElementUpgradeAll document |> ignore
                let documentElement = JsHeap.get document (JsHeap.nameLiteral "documentElement")
                if isObjectLike documentElement then
                    customElementUpgradeAll documentElement |> ignore
                let body = JsHeap.get document (JsHeap.nameLiteral "body")
                if isObjectLike body then
                    customElementUpgradeAll body |> ignore
            JsHeap.undefined()

        and customElementUpgradeAllActiveRoots () =
            let document = documentObject()
            customElementUpgradeAllDocumentRoots document |> ignore
            let activeDocument = activeDocumentObject()
            if activeDocument <> document then
                customElementUpgradeAllDocumentRoots activeDocument |> ignore
            JsHeap.undefined()

        and customElementRegistryCtor (thisArg: JsHeap.Value) =
            let self = constructorTarget thisArg (JsHeap.nameLiteral "CustomElementRegistry")
            self

        and customElementRegistryDefine (thisArg: JsHeap.Value) (nameValue: JsHeap.Value) (ctor: JsHeap.Value) (_options: JsHeap.Value) =
            let name = customElementName nameValue
            if JsHeap.stringLength name > 0L && customElementNameHasHyphen name && isFunction ctor then
                let definitions = customElementDefinitions()
                let existing = JsHeap.getByValue definitions name
                if not (usable existing) then
                    JsHeap.arrayPush (customElementNames()) name |> ignore
                JsHeap.setByValue definitions name ctor |> ignore
                customElementUpgradeActiveRootsByName name ctor |> ignore
                customElementUpgradeDefinedActiveRoots() |> ignore
            JsHeap.undefined()

        and customElementRegistryGet (_thisArg: JsHeap.Value) (nameValue: JsHeap.Value) =
            customElementCtorForName (customElementName nameValue)

        and customElementRegistryUpgrade (_thisArg: JsHeap.Value) (root: JsHeap.Value) =
            customElementUpgradeAll root

        and customElementRegistryConnectSubtree (_thisArg: JsHeap.Value) (root: JsHeap.Value) =
            let handle = handleOf root
            if HostDom.id handle > 0L then
                customElementConnectedSubtree handle |> ignore
            JsHeap.undefined()

        and customElementRegistryHasDefinitions (_thisArg: JsHeap.Value) =
            JsHeap.bool (JsHeap.arrayLength (customElementNames()) > 0L)

        and customElementRegistryFlush (thisArg: JsHeap.Value) =
            let callback = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.customElementFlushCallback
            if isFunction callback then
                JsHeap.call0 callback thisArg |> ignore
            customElementUpgradeAllActiveRoots() |> ignore
            customElementUpgradeDefinedActiveRoots()

        and customElementRegistryPolyfillWrapFlushCallback (thisArg: JsHeap.Value) (callback: JsHeap.Value) =
            let value =
                if isFunction callback then callback else JsHeap.null_()
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.customElementFlushCallback value |> ignore
            JsHeap.undefined()

        and customElementRegistryWhenDefined (thisArg: JsHeap.Value) (nameValue: JsHeap.Value) =
            promiseResolveValue (customElementRegistryGet thisArg nameValue)

        and cachedObjectForRaw (raw: int64) =
            if raw <= 0L then
                JsHeap.undefined()
            else
                let slot = raw &&& 0x3FFFL
                let existing = JsHeap.arrayGetIndex (objectCache()) slot
                if isObjectLike existing && HostDom.id (handleOf existing) = raw then
                    existing
                else
                    JsHeap.undefined()

        and cachedNodeTypeOfHandle (handle: HostDom.NodeHandle) =
            let existing = cachedObjectForRaw (HostDom.id handle)
            if usable existing then
                let cached = JsHeap.hiddenGet existing JsHeap.HiddenSlot.domNodeType
                if JsHeap.kind cached = JsHeap.ValueKind.number then
                    JsHeap.intValue cached
                else
                    HostDom.nodeType handle
            else
                HostDom.nodeType handle

        and objectForHandleWithNodeType (prototypeValue: JsHeap.Value) (handle: HostDom.NodeHandle) (nodeKind: int64) =
            let raw = HostDom.id handle
            if raw <= 0L then
                JsHeap.null_()
            else
                let existing = cachedObjectForRaw raw
                if usable existing then
                    existing
                else
                    let slot = raw &&& 0x3FFFL
                    let createdNodeObj = JsHeap.newObjectWithPrototype prototypeValue
                    let handledNodeObj =
                        if nodeKind = 1L && tagNameIsMedia (tagNameLowerFromHandle handle) then
                            JsObjectDef.ofValue<ElementBrand> createdNodeObj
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
                        else
                            createdNodeObj
                    JsHeap.hiddenSet handledNodeObj JsHeap.HiddenSlot.hostHandle (JsHeap.int raw) |> ignore
                    JsHeap.hiddenSet handledNodeObj JsHeap.HiddenSlot.domNodeType (JsHeap.int nodeKind) |> ignore
                    JsHeap.arraySet (objectCache()) slot handledNodeObj |> ignore
                    handledNodeObj

        and objectForAnyHandle (handle: HostDom.NodeHandle) =
            let raw = HostDom.id handle
            if raw <= 0L then
                JsHeap.null_()
            else
                let existing = cachedObjectForRaw raw
                if usable existing then
                    let cachedType = JsHeap.hiddenGet existing JsHeap.HiddenSlot.domNodeType
                    if JsHeap.kind cachedType = JsHeap.ValueKind.number
                       && JsHeap.intValue cachedType = 1L
                       && not (customElementIsUpgraded existing) then
                        let name = lowerText (textFromChainAndRelease (HostDom.tagNameChain handle))
                        let ctor = customElementCtorForName name
                        if isFunction ctor then
                            customElementUpgradeElement existing name ctor |> ignore
                    existing
                else
                    let nodeType = HostDom.nodeType handle
                    if nodeType = 3L then
                        objectForHandleWithNodeType (currentTextPrototype()) handle nodeType
                    elif nodeType = 8L then
                        objectForHandleWithNodeType (currentCommentPrototype()) handle nodeType
                    elif nodeType = 11L then
                        let tag = lowerText (textFromChainAndRelease (HostDom.tagNameChain handle))
                        if stringValueEquals tag (JsHeap.stringLiteral "#shadow-root") then
                            objectForHandleWithNodeType (currentShadowRootPrototype()) handle nodeType
                        else
                            objectForHandleWithNodeType (currentDocumentFragmentPrototype()) handle nodeType
                    else
                        let name = lowerText (textFromChainAndRelease (HostDom.tagNameChain handle))
                        let ctor = customElementCtorForName name
                        let prototype =
                            if isFunction ctor then customElementPrototypeForCtor ctor
                            else prototypeForElementTag name
                        let element = objectForHandleWithNodeType prototype handle nodeType
                        if isFunction ctor then
                            customElementUpgradeElement element name ctor |> ignore
                        element

        and pushHandleArrayItem (arrayValue: JsHeap.Value) (handle: HostDom.NodeHandle) =
            if HostDom.id handle > 0L then
                JsHeap.arrayPush arrayValue (objectForAnyHandle handle) |> ignore
            arrayValue

        and querySelectorAllArray (root: HostDom.NodeHandle) (selector: JsHeap.Value) =
            let result = JsHeap.newArray 0L
            let count = HostDom.querySelectorAllCount root (textChain selector)
            let mutable i = 0L
            while i < count do
                let handle = HostDom.querySelectorAllNth root (textChain selector) i
                pushHandleArrayItem result handle |> ignore
                i <- i + 1L
            result

        and classNameArray (root: HostDom.NodeHandle) (className: JsHeap.Value) =
            let result = JsHeap.newArray 0L
            let count = HostDom.getElementsByClassNameCount root (textChain className)
            let mutable i = 0L
            while i < count do
                let handle = HostDom.getElementsByClassNameNth root (textChain className) i
                pushHandleArrayItem result handle |> ignore
                i <- i + 1L
            result

        and tagNameArray (root: HostDom.NodeHandle) (tagName: JsHeap.Value) =
            let result = JsHeap.newArray 0L
            let count = HostDom.getElementsByTagNameCount root (textChain tagName)
            let mutable i = 0L
            while i < count do
                let handle = HostDom.getElementsByTagNameNth root (textChain tagName) i
                pushHandleArrayItem result handle |> ignore
                i <- i + 1L
            result

        and childNodesArray (node: HostDom.NodeHandle) =
            let result = JsHeap.newArray 0L
            let count = HostDom.childNodesCount node
            let mutable i = 0L
            while i < count do
                let handle = HostDom.childNodesNth node i
                pushHandleArrayItem result handle |> ignore
                i <- i + 1L
            result

        and childrenArray (node: HostDom.NodeHandle) =
            let result = JsHeap.newArray 0L
            let count = HostDom.childrenCount node
            let mutable i = 0L
            while i < count do
                let handle = HostDom.childrenNth node i
                pushHandleArrayItem result handle |> ignore
                i <- i + 1L
            result

        and attributeNamesArray (node: HostDom.NodeHandle) =
            let result = JsHeap.newArray 0L
            let count = HostDom.attributeCount node
            let mutable i = 0L
            while i < count do
                JsHeap.arrayPush result (textFromChainAndRelease (HostDom.attributeNameChain node i)) |> ignore
                i <- i + 1L
            result

        and attributeObjectsArray (node: HostDom.NodeHandle) =
            let result = JsHeap.newArray 0L
            let count = HostDom.attributeCount node
            let mutable i = 0L
            while i < count do
                let name = textFromChainAndRelease (HostDom.attributeNameChain node i)
                let value = textFromChainAndRelease (HostDom.getAttributeChain node (textChain name))
                let attr =
                    JsObjectDef.defineDefault<AttrBrand> [
                        JsObjectDef.data (JsHeap.nameLiteral "name") name
                        JsObjectDef.data (JsHeap.nameLiteral "nodeName") name
                        JsObjectDef.data (JsHeap.nameLiteral "value") value
                        JsObjectDef.data (JsHeap.nameLiteral "nodeValue") value
                    ]
                    |> JsObjectDef.value
                JsHeap.arrayPush result attr |> ignore
                i <- i + 1L
            result

        and eventListenerMap (target: JsHeap.Value) =
            let existing = JsHeap.hiddenGet target JsHeap.HiddenSlot.eventListeners
            if isObjectLike existing then
                existing
            else
                let created = JsHeap.newObject()
                JsHeap.hiddenSet target JsHeap.HiddenSlot.eventListeners created |> ignore
                created

        and eventListenerArray (target: JsHeap.Value) (eventType: JsHeap.Value) =
            let map = eventListenerMap target
            let existing = JsHeap.getByValue map eventType
            if JsHeap.kind existing = JsHeap.ValueKind.array then
                existing
            else
                let created = JsHeap.newArray 0L
                JsHeap.setByValue map eventType created |> ignore
                created

        and eventListenerCallable (listener: JsHeap.Value) =
            let kind = JsHeap.kind listener
            kind = JsHeap.ValueKind.function_ || kind = JsHeap.ValueKind.object

        and listenerCaptureOption (options: JsHeap.Value) =
            if options = JsHeap.bool true then
                true
            elif isObjectLike options then
                truthyForReflectedAttribute (JsHeap.get options (JsHeap.nameLiteral "capture"))
            else
                false

        and listenerOnceOption (options: JsHeap.Value) =
            isObjectLike options && truthyForReflectedAttribute (JsHeap.get options (JsHeap.nameLiteral "once"))

        and listenerPassiveOption (options: JsHeap.Value) =
            isObjectLike options && truthyForReflectedAttribute (JsHeap.get options (JsHeap.nameLiteral "passive"))

        and listenerCallbackOf (entry: JsHeap.Value) =
            JsHeap.get entry (JsHeap.nameLiteral "callback")

        and listenerCaptureOf (entry: JsHeap.Value) =
            JsHeap.get entry (JsHeap.nameLiteral "capture") = JsHeap.bool true

        and listenerRemovedOf (entry: JsHeap.Value) =
            JsHeap.get entry (JsHeap.nameLiteral "removed") = JsHeap.bool true

        and createListenerEntry (listener: JsHeap.Value) (capture: bool) (once: bool) (passive: bool) =
            let entry = JsHeap.newObject()
            JsHeap.set entry (JsHeap.nameLiteral "callback") listener |> ignore
            JsHeap.set entry (JsHeap.nameLiteral "capture") (JsHeap.bool capture) |> ignore
            JsHeap.set entry (JsHeap.nameLiteral "once") (JsHeap.bool once) |> ignore
            JsHeap.set entry (JsHeap.nameLiteral "passive") (JsHeap.bool passive) |> ignore
            JsHeap.set entry (JsHeap.nameLiteral "removed") (JsHeap.bool false) |> ignore
            entry

        and eventTargetAddEventListener (thisArg: JsHeap.Value) (eventType: JsHeap.Value) (listener: JsHeap.Value) (options: JsHeap.Value) =
            if eventListenerCallable listener then
                let target = if usable thisArg then thisArg else windowEventTarget()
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
                    JsHeap.arrayPush listeners (createListenerEntry listener capture (listenerOnceOption options) (listenerPassiveOption options)) |> ignore
            JsHeap.undefined()

        and eventTargetRemoveEventListener (thisArg: JsHeap.Value) (eventType: JsHeap.Value) (listener: JsHeap.Value) (options: JsHeap.Value) =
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

        and eventTypeOf (eventObj: JsHeap.Value) =
            JsHeap.toString (JsHeap.get eventObj (JsHeap.nameLiteral "type"))

        and construct2 (ctor: JsHeap.Value) (arg0: JsHeap.Value) (arg1: JsHeap.Value) =
            let proto = JsHeap.get ctor (JsHeap.nameLiteral "prototype")
            let obj = if isObjectLike proto then JsHeap.newObjectWithPrototype proto else JsHeap.newObject()
            let result = JsHeap.call2 ctor obj arg0 arg1
            if isObjectLike result then result else obj

        and makeEvent (ctorName: JsHeap.Name) (eventType: JsHeap.Value) (init: JsHeap.Value) =
            let ctor = JsHeap.get (ensureGlobalAliases()) ctorName
            if JsHeap.kind ctor = JsHeap.ValueKind.function_ then
                construct2 ctor eventType init
            else
                JsHeap.set init (JsHeap.nameLiteral "type") eventType |> ignore
                init

        and postMessageQueue () =
            let existing = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.postMessageQueue
            if JsHeap.kind existing = JsHeap.ValueKind.array then
                existing
            else
                let created = JsHeap.newArray 0L
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.postMessageQueue created |> ignore
                created

        and drainPostMessageQueue (_taskThis: JsHeap.Value) =
            let globalObj = ensureGlobalAliases()
            let existingQueue = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.postMessageQueue
            let queue =
                if JsHeap.kind existingQueue = JsHeap.ValueKind.array then existingQueue
                else JsHeap.newArray 0L
            let len = JsHeap.arrayLength queue
            JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.postMessageQueue (JsHeap.newArray 0L) |> ignore
            let mutable i = 0L
            while i < len do
                let record = JsHeap.arrayGetIndex queue i
                let recordKind = JsHeap.kind record
                if recordKind = JsHeap.ValueKind.object || recordKind = JsHeap.ValueKind.array || recordKind = JsHeap.ValueKind.function_ then
                    let source = JsHeap.get record (JsHeap.nameLiteral "source")
                    let init = JsHeap.newObject()
                    JsHeap.set init (JsHeap.nameLiteral "data") (JsHeap.get record (JsHeap.nameLiteral "data")) |> ignore
                    JsHeap.set init (JsHeap.nameLiteral "origin") (JsHeap.get record (JsHeap.nameLiteral "origin")) |> ignore
                    JsHeap.set init (JsHeap.nameLiteral "source") source |> ignore
                    let ctor = JsHeap.get globalObj (JsHeap.nameLiteral "MessageEvent")
                    let eventObj =
                        if JsHeap.kind ctor = JsHeap.ValueKind.function_ then
                            let proto = JsHeap.get ctor (JsHeap.nameLiteral "prototype")
                            let protoKind = JsHeap.kind proto
                            let obj =
                                if protoKind = JsHeap.ValueKind.object || protoKind = JsHeap.ValueKind.array || protoKind = JsHeap.ValueKind.function_ then
                                    JsHeap.newObjectWithPrototype proto
                                else
                                    JsHeap.newObject()
                            let result = JsHeap.call2 ctor obj (JsHeap.stringLiteral "message") init
                            let resultKind = JsHeap.kind result
                            if resultKind = JsHeap.ValueKind.object || resultKind = JsHeap.ValueKind.array || resultKind = JsHeap.ValueKind.function_ then
                                result
                            else
                                obj
                        else
                            JsHeap.set init (JsHeap.nameLiteral "type") (JsHeap.stringLiteral "message") |> ignore
                            init
                    let dispatchFn = JsHeap.get source (JsHeap.nameLiteral "dispatchEvent")
                    if JsHeap.kind dispatchFn = JsHeap.ValueKind.function_ then
                        JsHeap.call1 dispatchFn source eventObj |> ignore
                i <- i + 1L
            JsHeap.undefined()

        and eventPreventDefault (thisArg: JsHeap.Value) =
            if JsHeap.get thisArg (JsHeap.nameLiteral "cancelable") = JsHeap.bool true then
                JsHeap.set thisArg (JsHeap.nameLiteral "defaultPrevented") (JsHeap.bool true) |> ignore
            JsHeap.undefined()

        and eventStopPropagation (thisArg: JsHeap.Value) =
            JsHeap.set thisArg (JsHeap.nameLiteral "cancelBubble") (JsHeap.bool true) |> ignore
            JsHeap.undefined()

        and eventStopImmediatePropagation (thisArg: JsHeap.Value) =
            JsHeap.set thisArg (JsHeap.nameLiteral "cancelBubble") (JsHeap.bool true) |> ignore
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.eventStopImmediatePropagation (JsHeap.bool true) |> ignore
            JsHeap.undefined()

        and eventComposedPath (thisArg: JsHeap.Value) =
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

        and callEventListener (target: JsHeap.Value) (listener: JsHeap.Value) (eventObj: JsHeap.Value) =
            if JsHeap.kind listener = JsHeap.ValueKind.function_ then
                JsHeap.call1Protected listener target eventObj |> ignore
                if JsHeap.hasException() then
                    JsHeap.takeException() |> ignore
            elif isObjectLike listener then
                let handleEvent = JsHeap.get listener (JsHeap.nameLiteral "handleEvent")
                if JsHeap.kind handleEvent = JsHeap.ValueKind.function_ then
                    JsHeap.call1Protected handleEvent listener eventObj |> ignore
                    if JsHeap.hasException() then
                        JsHeap.takeException() |> ignore

        and documentEventTarget () =
            JsHeap.get (ensureGlobalAliases()) (JsHeap.nameLiteral "document")

        and documentObject () =
            JsHeap.get (ensureGlobalAliases()) (JsHeap.nameLiteral "document")

        and windowEventTarget () =
            ensureGlobalAliases()

        and parentEventTargetOf (target: JsHeap.Value) =
            if target = documentEventTarget() then
                windowEventTarget()
            elif target = windowEventTarget() then
                JsHeap.null_()
            else
                let hostHandle = handleOf target
                let raw = HostDom.id hostHandle
                if raw > 0L then
                    let parent = HostDom.parentNode hostHandle
                    if HostDom.id parent > 0L then objectForAnyHandle parent
                    else documentEventTarget()
                else
                    // Thin-DOM wrapper (carries domNodeId, no hostHandle): walk
                    // ancestors via the parent-resolver function the thin install
                    // plants on the document (JsHeap.get can't invoke the getter
                    // property from a quotation), terminating at the document.
                    // Non-node event targets (XHR, WebSocket, ...) get no path.
                    let thinId = JsHeap.hiddenGet target JsHeap.HiddenSlot.domNodeId
                    if JsHeap.kind thinId = JsHeap.ValueKind.number && JsHeap.intValue thinId > 0L then
                        let thinParentFn = JsHeap.hiddenGet (documentEventTarget()) JsHeap.HiddenSlot.domThinParentFn
                        if isFunction thinParentFn then
                            let parent = JsHeap.call1 thinParentFn (JsHeap.globalThis()) target
                            if usable parent then parent else documentEventTarget()
                        else
                            documentEventTarget()
                    else
                        JsHeap.null_()

        and eventDispatchPath (target: JsHeap.Value) =
            let path = JsHeap.newArray 0L
            let mutable current = parentEventTargetOf target
            let mutable guard = 0L
            while usable current && guard < 1024L do
                JsHeap.arrayPush path current |> ignore
                let next = parentEventTargetOf current
                current <- if next = current then JsHeap.null_() else next
                guard <- guard + 1L
            path

        and invokeEventListenerEntries (target: JsHeap.Value) (eventObj: JsHeap.Value) (typeText: JsHeap.Value) (capture: bool) (includeInline: bool) =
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
                JsHeap.call1Protected inlineHandler target eventObj |> ignore
                if JsHeap.hasException() then
                    JsHeap.takeException() |> ignore

        and dispatchAtTarget (target: JsHeap.Value) (eventObj: JsHeap.Value) (typeText: JsHeap.Value) (phase: int64) (capture: bool) (includeInline: bool) =
            JsHeap.set eventObj (JsHeap.nameLiteral "currentTarget") target |> ignore
            JsHeap.set eventObj (JsHeap.nameLiteral "eventPhase") (JsHeap.int phase) |> ignore
            invokeEventListenerEntries target eventObj typeText capture includeInline

        and eventTargetDispatchEvent (thisArg: JsHeap.Value) (eventObj: JsHeap.Value) =
            if not (isObjectLike eventObj) then
                JsHeap.bool true
            else
                let target = if usable thisArg then thisArg else windowEventTarget()
                let typeText = eventTypeOf eventObj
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

        and domRect (width: int64) (height: int64) =
            JsObjectDef.defineDefault<DomRectBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "x") (JsHeap.int 0L)
                JsObjectDef.data (JsHeap.nameLiteral "y") (JsHeap.int 0L)
                JsObjectDef.data (JsHeap.nameLiteral "top") (JsHeap.int 0L)
                JsObjectDef.data (JsHeap.nameLiteral "left") (JsHeap.int 0L)
                JsObjectDef.data (JsHeap.nameLiteral "right") (JsHeap.int width)
                JsObjectDef.data (JsHeap.nameLiteral "bottom") (JsHeap.int height)
                JsObjectDef.data (JsHeap.nameLiteral "width") (JsHeap.int width)
                JsObjectDef.data (JsHeap.nameLiteral "height") (JsHeap.int height)
            ]
            |> JsObjectDef.value

        and tagNameLowerFromHandle (handle: HostDom.NodeHandle) =
            if HostDom.id handle > 0L then
                lowerText (textFromChainAndRelease (HostDom.tagNameChain handle))
            else
                JsHeap.stringLiteral ""

        and tagNameIsScript (tagName: JsHeap.Value) =
            stringValueEquals tagName (JsHeap.stringLiteral "script")

        and tagNameIsMedia (tagName: JsHeap.Value) =
            stringValueEquals tagName (JsHeap.stringLiteral "audio")
            || stringValueEquals tagName (JsHeap.stringLiteral "video")

        and isTemplateElement (value: JsHeap.Value) =
            let handle = handleOf value
            HostDom.id handle > 0L
            && stringValueEquals (tagNameLowerFromHandle handle) (JsHeap.stringLiteral "template")

        and templateContentFragment (templateElement: JsHeap.Value) =
            let existing = JsHeap.hiddenGet templateElement JsHeap.HiddenSlot.templateContent
            if usable existing then
                existing
            else
                let handle = HostDom.createDocumentFragment()
                let fragment = objectForHandleWithNodeType (currentDocumentFragmentPrototype()) handle 11L
                JsHeap.hiddenSet templateElement JsHeap.HiddenSlot.templateContent fragment |> ignore
                fragment

        and templateContentGetter (thisArg: JsHeap.Value) =
            if isTemplateElement thisArg then
                templateContentFragment thisArg
            else
                JsHeap.undefined()

        and handleIsScriptElement (handle: HostDom.NodeHandle) =
            tagNameIsScript (tagNameLowerFromHandle handle)

        and scriptElementDidLoad (target: JsHeap.Value) =
            let handle = handleOf target
            if handleIsScriptElement handle then
                let isError =
                    stringValueEquals
                        (hostAttributeText handle (JsHeap.stringLiteral "data-error"))
                        (JsHeap.stringLiteral "true")
                if isError then
                    dispatchSimpleEvent target (JsHeap.stringLiteral "error") |> ignore
                else
                    HostDom.setAttribute handle (textChain (JsHeap.stringLiteral "data-loaded")) (textChain (JsHeap.stringLiteral "true")) |> ignore
                    dispatchSimpleEvent target (JsHeap.stringLiteral "load") |> ignore
            JsHeap.undefined()

        and elementGetBoundingClientRect (_thisArg: JsHeap.Value) =
            domRect 0L 0L

        and elementGetClientRects (thisArg: JsHeap.Value) =
            let rects = JsHeap.newArray 0L
            JsHeap.arrayPush rects (elementGetBoundingClientRect thisArg) |> ignore
            rects

        and elementClientWidthGetter (_thisArg: JsHeap.Value) =
            JsHeap.int 0L

        and elementClientHeightGetter (_thisArg: JsHeap.Value) =
            JsHeap.int 0L

        and elementOffsetWidthGetter (_thisArg: JsHeap.Value) =
            JsHeap.int 0L

        and elementOffsetHeightGetter (_thisArg: JsHeap.Value) =
            JsHeap.int 0L

        and elementTextGetter (thisArg: JsHeap.Value) =
            nodeTextContentGetter thisArg

        and elementTextSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            nodeTextContentSetter thisArg value

        and elementReadyStateGetter (thisArg: JsHeap.Value) =
            let handle = handleOf thisArg
            let tagName = tagNameLowerFromHandle handle
            if tagNameIsScript tagName then
                if stringValueEquals (hostAttributeText handle (JsHeap.stringLiteral "data-loaded")) (JsHeap.stringLiteral "true")
                   || stringValueEquals (hostAttributeText handle (JsHeap.stringLiteral "data-error")) (JsHeap.stringLiteral "true") then
                    JsHeap.stringLiteral "complete"
                else
                    JsHeap.stringLiteral "loading"
            elif tagNameIsMedia tagName then
                JsHeap.int 0L
            else
                JsHeap.undefined()

        and mutationObserverCtor (thisArg: JsHeap.Value) (callback: JsHeap.Value) =
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.mutationObserverCallback callback |> ignore
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.mutationObserverRecords (JsHeap.newArray 0L) |> ignore
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.mutationObserverTargets (JsHeap.newArray 0L) |> ignore
            JsHeap.undefined()

        and mutationObserverObserve (thisArg: JsHeap.Value) (target: JsHeap.Value) (_options: JsHeap.Value) =
            let targets = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.mutationObserverTargets
            if JsHeap.kind targets = JsHeap.ValueKind.array && usable target then
                JsHeap.arrayPush targets target |> ignore
            JsHeap.undefined()

        and mutationObserverDisconnect (thisArg: JsHeap.Value) =
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.mutationObserverCallback (JsHeap.null_()) |> ignore
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.mutationObserverRecords (JsHeap.newArray 0L) |> ignore
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.mutationObserverTargets (JsHeap.newArray 0L) |> ignore
            JsHeap.undefined()

        and mutationObserverTakeRecords (thisArg: JsHeap.Value) =
            let records = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.mutationObserverRecords
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.mutationObserverRecords (JsHeap.newArray 0L) |> ignore
            if JsHeap.kind records = JsHeap.ValueKind.array then records else JsHeap.newArray 0L

        and intersectionObserverThresholds (options: JsHeap.Value) =
            let thresholds = JsHeap.newArray 0L
            let threshold =
                if isObjectLike options then
                    JsHeap.get options (JsHeap.nameLiteral "threshold")
                else
                    JsHeap.undefined()
            let thresholdKind = JsHeap.kind threshold
            if thresholdKind = JsHeap.ValueKind.array then
                let len = JsHeap.arrayLength threshold
                let mutable i = 0L
                while i < len do
                    let item = JsHeap.arrayGetIndex threshold i
                    if JsHeap.kind item = JsHeap.ValueKind.number then
                        JsHeap.arrayPush thresholds item |> ignore
                    i <- i + 1L
            elif thresholdKind = JsHeap.ValueKind.number then
                JsHeap.arrayPush thresholds threshold |> ignore
            if JsHeap.arrayLength thresholds = 0L then
                JsHeap.arrayPush thresholds (JsHeap.int 0L) |> ignore
            thresholds

        and intersectionObserverRoot (options: JsHeap.Value) =
            if isObjectLike options then
                let root = JsHeap.get options (JsHeap.nameLiteral "root")
                if isObjectLike root then root else JsHeap.null_()
            else
                JsHeap.null_()

        and intersectionObserverRootMargin (options: JsHeap.Value) =
            if isObjectLike options then
                let rootMargin = JsHeap.get options (JsHeap.nameLiteral "rootMargin")
                if JsHeap.kind rootMargin = JsHeap.ValueKind.string then rootMargin else JsHeap.stringLiteral "0px"
            else
                JsHeap.stringLiteral "0px"

        and intersectionObserverEntryValue
            (target: JsHeap.Value)
            (rootBounds: JsHeap.Value)
            (boundingClientRect: JsHeap.Value)
            (intersectionRect: JsHeap.Value)
            (isIntersecting: JsHeap.Value)
            (intersectionRatio: JsHeap.Value)
            (time: JsHeap.Value)
            =
            let entry = JsHeap.newObjectWithPrototype (prototypeForGlobal (JsHeap.nameLiteral "IntersectionObserverEntry"))
            JsObjectDef.ofValue<IntersectionObserverEntryBrand> entry
            |> JsObjectDef.defineData (JsHeap.nameLiteral "time") time
            |> JsObjectDef.defineData (JsHeap.nameLiteral "target") target
            |> JsObjectDef.defineData (JsHeap.nameLiteral "rootBounds") rootBounds
            |> JsObjectDef.defineData (JsHeap.nameLiteral "boundingClientRect") boundingClientRect
            |> JsObjectDef.defineData (JsHeap.nameLiteral "intersectionRect") intersectionRect
            |> JsObjectDef.defineData (JsHeap.nameLiteral "isIntersecting") isIntersecting
            |> JsObjectDef.defineData (JsHeap.nameLiteral "intersectionRatio") intersectionRatio
            |> JsObjectDef.value

        and intersectionObserverEntryCtor (thisArg: JsHeap.Value) (init: JsHeap.Value) =
            let self = constructorTarget thisArg (JsHeap.nameLiteral "IntersectionObserverEntry")
            let getInit name fallback =
                if isObjectLike init then
                    let value = JsHeap.get init name
                    if usable value then value else fallback
                else
                    fallback
            let intersectionRect = getInit (JsHeap.nameLiteral "intersectionRect") (JsHeap.null_())
            let ratio =
                let value = getInit (JsHeap.nameLiteral "intersectionRatio") (JsHeap.undefined())
                if JsHeap.kind value = JsHeap.ValueKind.number then value
                elif usable intersectionRect then JsHeap.int 1L
                else JsHeap.int 0L
            JsObjectDef.ofValue<IntersectionObserverEntryBrand> self
            |> JsObjectDef.defineData (JsHeap.nameLiteral "time") (getInit (JsHeap.nameLiteral "time") (JsHeap.int 0L))
            |> JsObjectDef.defineData (JsHeap.nameLiteral "target") (getInit (JsHeap.nameLiteral "target") (JsHeap.undefined()))
            |> JsObjectDef.defineData (JsHeap.nameLiteral "rootBounds") (getInit (JsHeap.nameLiteral "rootBounds") (JsHeap.null_()))
            |> JsObjectDef.defineData (JsHeap.nameLiteral "boundingClientRect") (getInit (JsHeap.nameLiteral "boundingClientRect") (JsHeap.newObject()))
            |> JsObjectDef.defineData (JsHeap.nameLiteral "intersectionRect") intersectionRect
            |> JsObjectDef.defineData (JsHeap.nameLiteral "isIntersecting") (JsHeap.bool (usable intersectionRect))
            |> JsObjectDef.defineData (JsHeap.nameLiteral "intersectionRatio") ratio
            |> JsObjectDef.value

        and intersectionObserverCtor (thisArg: JsHeap.Value) (callback: JsHeap.Value) (options: JsHeap.Value) =
            let self = constructorTarget thisArg (JsHeap.nameLiteral "IntersectionObserver")
            JsHeap.hiddenSet self JsHeap.HiddenSlot.intersectionObserverCallback callback |> ignore
            JsHeap.hiddenSet self JsHeap.HiddenSlot.intersectionObserverTargets (JsHeap.newArray 0L) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "root") (intersectionObserverRoot options) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "rootMargin") (intersectionObserverRootMargin options) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "thresholds") (intersectionObserverThresholds options) |> ignore
            self

        and intersectionObserverObserve (thisArg: JsHeap.Value) (target: JsHeap.Value) =
            let targets = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.intersectionObserverTargets
            if JsHeap.kind targets = JsHeap.ValueKind.array then
                let mutable seen = false
                let mutable i = 0L
                while i < JsHeap.arrayLength targets do
                    if JsHeap.arrayGetIndex targets i = target then
                        seen <- true
                    i <- i + 1L
                if not seen then
                    JsHeap.arrayPush targets target |> ignore
            let callback = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.intersectionObserverCallback
            if JsHeap.kind callback = JsHeap.ValueKind.function_ then
                let rect = elementGetBoundingClientRect target
                let entry =
                    intersectionObserverEntryValue
                        target
                        (JsHeap.null_())
                        rect
                        rect
                        (JsHeap.bool true)
                        (JsHeap.int 1L)
                        (JsHeap.int 0L)
                let entries = JsHeap.newArray 0L
                JsHeap.arrayPush entries entry |> ignore
                JsHeap.call2 callback (JsHeap.undefined()) entries thisArg |> ignore
            JsHeap.undefined()

        and intersectionObserverUnobserve (thisArg: JsHeap.Value) (target: JsHeap.Value) =
            let targets = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.intersectionObserverTargets
            if JsHeap.kind targets = JsHeap.ValueKind.array then
                JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.intersectionObserverTargets (removeArrayItem targets target) |> ignore
            JsHeap.undefined()

        and intersectionObserverDisconnect (thisArg: JsHeap.Value) =
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.intersectionObserverTargets (JsHeap.newArray 0L) |> ignore
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.intersectionObserverCallback (JsHeap.null_()) |> ignore
            JsHeap.undefined()

        and intersectionObserverTakeRecords (_thisArg: JsHeap.Value) =
            JsHeap.newArray 0L

        and hiddenArraySlot (owner: JsHeap.Value) (slot: int64) =
            if isObjectLike owner then
                let existing = JsHeap.hiddenGet owner slot
                if JsHeap.kind existing = JsHeap.ValueKind.array then
                    existing
                else
                    let created = JsHeap.newArray 0L
                    JsHeap.hiddenSet owner slot created |> ignore
                    created
            else
                JsHeap.newArray 0L

        and copyArray (arrayValue: JsHeap.Value) =
            let next = JsHeap.newArray 0L
            if JsHeap.kind arrayValue = JsHeap.ValueKind.array then
                let len = JsHeap.arrayLength arrayValue
                let mutable i = 0L
                while i < len do
                    JsHeap.arrayPush next (JsHeap.arrayGetIndex arrayValue i) |> ignore
                    i <- i + 1L
            next

        and arrayContainsByIdentity (arrayValue: JsHeap.Value) (item: JsHeap.Value) =
            let mutable found = false
            if JsHeap.kind arrayValue = JsHeap.ValueKind.array then
                let len = JsHeap.arrayLength arrayValue
                let mutable i = 0L
                while i < len do
                    if JsHeap.arrayGetIndex arrayValue i = item then
                        found <- true
                    i <- i + 1L
            found

        and arrayPushUnique (arrayValue: JsHeap.Value) (item: JsHeap.Value) =
            if not (arrayContainsByIdentity arrayValue item) then
                JsHeap.arrayPush arrayValue item |> ignore
            arrayValue

        and animationTimelineAnimations (timeline: JsHeap.Value) =
            hiddenArraySlot timeline JsHeap.HiddenSlot.animationTimelineAnimations

        and animationTargetAnimations (target: JsHeap.Value) =
            hiddenArraySlot target JsHeap.HiddenSlot.animationTargetAnimations

        and animationFinishQueue () =
            let existing = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.animationFinishQueue
            if JsHeap.kind existing = JsHeap.ValueKind.array then
                existing
            else
                let created = JsHeap.newArray 0L
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.animationFinishQueue created |> ignore
                created

        and animationEffectTarget (animation: JsHeap.Value) =
            let effect = JsHeap.get animation (JsHeap.nameLiteral "effect")
            if isObjectLike effect then
                JsHeap.get effect (JsHeap.nameLiteral "target")
            else
                JsHeap.undefined()

        and animationRegister (animation: JsHeap.Value) =
            let timeline = JsHeap.get animation (JsHeap.nameLiteral "timeline")
            if isObjectLike timeline then
                arrayPushUnique (animationTimelineAnimations timeline) animation |> ignore
            let target = animationEffectTarget animation
            if isObjectLike target then
                arrayPushUnique (animationTargetAnimations target) animation |> ignore
            JsHeap.undefined()

        and animationUnregister (animation: JsHeap.Value) =
            let timeline = JsHeap.get animation (JsHeap.nameLiteral "timeline")
            if isObjectLike timeline then
                let animations = animationTimelineAnimations timeline
                JsHeap.hiddenSet timeline JsHeap.HiddenSlot.animationTimelineAnimations (removeArrayItem animations animation) |> ignore
            let target = animationEffectTarget animation
            if isObjectLike target then
                let animations = animationTargetAnimations target
                JsHeap.hiddenSet target JsHeap.HiddenSlot.animationTargetAnimations (removeArrayItem animations animation) |> ignore
            JsHeap.undefined()

        and animationTimelineGetAnimations (thisArg: JsHeap.Value) =
            copyArray (animationTimelineAnimations thisArg)

        and elementGetAnimations (thisArg: JsHeap.Value) =
            copyArray (animationTargetAnimations thisArg)

        and documentGetAnimations (_thisArg: JsHeap.Value) =
            copyArray (animationTimelineAnimations (animationTimelineObject()))

        and animationTimelinePlay (thisArg: JsHeap.Value) (effect: JsHeap.Value) =
            let timeline = if isObjectLike thisArg then thisArg else animationTimelineObject()
            let animation = createAnimationObject effect timeline
            animationPlay animation |> ignore
            animation

        and animationTimelineCurrentTimeGetter (_thisArg: JsHeap.Value) =
            JsHeap.int (HostTimer.nowMs())

        and scheduleAnimationFinishDrain (delayMs: int64) =
            let source = ensureGlobalAliases()
            let setTimeoutFn = JsHeap.get source (JsHeap.nameLiteral "setTimeout")
            let delay = if delayMs > 0L then delayMs else 0L
            if JsHeap.kind setTimeoutFn = JsHeap.ValueKind.function_ then
                JsHeap.call2
                    setTimeoutFn
                    source
                    (JsHeap.functionValue drainAnimationFinishQueue (JsHeap.nameLiteral "Animation.drainFinishQueue"))
                    (JsHeap.int delay)
                |> ignore
            else
                HostTimer.enqueueMicrotask
                    (JsHeap.functionValue drainAnimationFinishQueue (JsHeap.nameLiteral "Animation.drainFinishQueue"))
                |> ignore
            JsHeap.undefined()

        and animationFinishDueMs (animation: JsHeap.Value) =
            let effect = JsHeap.get animation (JsHeap.nameLiteral "effect")
            if isObjectLike effect then
                let timing = keyframeEffectGetTiming effect
                let duration = JsHeap.get timing (JsHeap.nameLiteral "duration")
                let delay = JsHeap.get timing (JsHeap.nameLiteral "delay")
                let endDelay = JsHeap.get timing (JsHeap.nameLiteral "endDelay")
                let ms = numericInt duration + numericInt delay + numericInt endDelay
                let playbackRate = numericInt (JsHeap.get animation (JsHeap.nameLiteral "playbackRate"))
                let divisor =
                    if playbackRate = 0L then
                        1L
                    else
                        if playbackRate < 0L then 0L - playbackRate else playbackRate
                let scaled = if divisor > 1L then ms / divisor else ms
                if scaled > 0L then scaled else 0L
            else
                0L

        and animationEffectActiveDurationMs (effect: JsHeap.Value) =
            if isObjectLike effect then
                let timing = keyframeEffectGetTiming effect
                let duration = numericInt (JsHeap.get timing (JsHeap.nameLiteral "duration"))
                if duration > 0L then duration else 0L
            else
                0L

        and animationFillMode (animation: JsHeap.Value) =
            let effect = JsHeap.get animation (JsHeap.nameLiteral "effect")
            if isObjectLike effect then
                let timing = keyframeEffectStoredTiming effect
                let fill = JsHeap.get timing (JsHeap.nameLiteral "fill")
                if usable fill then fill else JsHeap.stringLiteral "auto"
            else
                JsHeap.stringLiteral "auto"

        and animationHasForwardFill (animation: JsHeap.Value) =
            let fill = animationFillMode animation
            stringValueEquals fill (JsHeap.stringLiteral "forwards") || stringValueEquals fill (JsHeap.stringLiteral "both")

        and animationHasBackwardFill (animation: JsHeap.Value) =
            let fill = animationFillMode animation
            stringValueEquals fill (JsHeap.stringLiteral "backwards") || stringValueEquals fill (JsHeap.stringLiteral "both")

        and animationStoredCurrentTime (animation: JsHeap.Value) =
            let current = JsHeap.hiddenGet animation JsHeap.HiddenSlot.animationCurrentTime
            if JsHeap.kind current = JsHeap.ValueKind.undefined then
                JsHeap.int 0L
            else
                current

        and animationCurrentKeyframe (animation: JsHeap.Value) =
            let effect = JsHeap.get animation (JsHeap.nameLiteral "effect")
            if not (isObjectLike effect) then
                JsHeap.undefined()
            else
                let keyframes = JsHeap.hiddenGet effect JsHeap.HiddenSlot.keyframeEffectKeyframes
                if JsHeap.kind keyframes <> JsHeap.ValueKind.array then
                    JsHeap.undefined()
                else
                    let len = JsHeap.arrayLength keyframes
                    if len <= 0L then
                        JsHeap.undefined()
                    else
                        let duration = animationEffectActiveDurationMs effect
                        let currentTime = numericInt (animationStoredCurrentTime animation)
                        let state = JsHeap.get animation (JsHeap.nameLiteral "playState")
                        let playbackRate = numericInt (JsHeap.get animation (JsHeap.nameLiteral "playbackRate"))
                        if stringValueEquals state (JsHeap.stringLiteral "finished") then
                            if playbackRate < 0L then
                                JsHeap.arrayGetIndex keyframes 0L
                            else
                                JsHeap.arrayGetIndex keyframes (len - 1L)
                        elif duration > 0L && currentTime >= duration then
                            JsHeap.arrayGetIndex keyframes (len - 1L)
                        else
                            JsHeap.arrayGetIndex keyframes 0L

        and isNonStyleKeyframeProperty (key: JsHeap.Value) =
            truthyForReflectedAttribute (JsHeap.strictEquals key (JsHeap.stringLiteral "offset"))
            || truthyForReflectedAttribute (JsHeap.strictEquals key (JsHeap.stringLiteral "computedOffset"))
            || truthyForReflectedAttribute (JsHeap.strictEquals key (JsHeap.stringLiteral "easing"))
            || truthyForReflectedAttribute (JsHeap.strictEquals key (JsHeap.stringLiteral "composite"))

        and applyAnimationKeyframeStyles (animation: JsHeap.Value) =
            let effect = JsHeap.get animation (JsHeap.nameLiteral "effect")
            let target = if isObjectLike effect then JsHeap.get effect (JsHeap.nameLiteral "target") else JsHeap.undefined()
            let keyframe = animationCurrentKeyframe animation
            if isObjectLike target && isObjectLike keyframe then
                let handle = handleOf target
                let keys = JsHeap.ownEnumerableStringKeys keyframe
                let len = JsHeap.arrayLength keys
                let mutable i = 0L
                while i < len do
                    let key = JsHeap.arrayGetIndex keys i
                    if not (isNonStyleKeyframeProperty key) then
                        let value = JsHeap.getOwnValueByKey keyframe key
                        if usable value then
                            HostDom.setStyle handle (textChain key) (textChain value) |> ignore
                    i <- i + 1L
            JsHeap.undefined()

        and bumpAnimationFinishToken (animation: JsHeap.Value) =
            let current = numericInt (JsHeap.hiddenGet animation JsHeap.HiddenSlot.animationFinishToken)
            let next = current + 1L
            JsHeap.hiddenSet animation JsHeap.HiddenSlot.animationFinishToken (JsHeap.int next) |> ignore
            next

        and resetAnimationFinishedPromise (animation: JsHeap.Value) =
            JsHeap.hiddenSet animation JsHeap.HiddenSlot.animationFinishedResolve (JsHeap.undefined()) |> ignore
            let promiseCtor = JsHeap.get (ensureGlobalAliases()) (JsHeap.nameLiteral "Promise")
            let promise =
                if isFunction promiseCtor then
                    let withResolvers = JsHeap.get promiseCtor (JsHeap.nameLiteral "withResolvers")
                    if isFunction withResolvers then
                        let capability = JsHeap.call0 withResolvers promiseCtor
                        let created = JsHeap.get capability (JsHeap.nameLiteral "promise")
                        let resolve = JsHeap.get capability (JsHeap.nameLiteral "resolve")
                        if isFunction resolve then
                            JsHeap.hiddenSet animation JsHeap.HiddenSlot.animationFinishedResolve resolve |> ignore
                        if isObjectLike created then created else promiseResolveValue animation
                    else
                        promiseResolveValue animation
                else
                    promiseResolveValue animation
            JsHeap.hiddenSet animation JsHeap.HiddenSlot.animationFinishedPromise promise |> ignore
            JsHeap.defineOwnData animation (JsHeap.nameLiteral "finished") promise |> ignore
            promise

        and ensureAnimationFinishedPromiseForPlay (animation: JsHeap.Value) =
            let state = JsHeap.get animation (JsHeap.nameLiteral "playState")
            let existing = JsHeap.hiddenGet animation JsHeap.HiddenSlot.animationFinishedPromise
            if not (isObjectLike existing)
               || state = JsHeap.stringLiteral "idle"
               || state = JsHeap.stringLiteral "finished" then
                let promise = resetAnimationFinishedPromise animation
                JsHeap.set animation (JsHeap.nameLiteral "finished") promise |> ignore
            JsHeap.undefined()

        and resolveAnimationFinishedPromise (animation: JsHeap.Value) =
            let resolve = JsHeap.hiddenGet animation JsHeap.HiddenSlot.animationFinishedResolve
            if isFunction resolve then
                JsHeap.call1 resolve (JsHeap.undefined()) animation |> ignore
                JsHeap.hiddenSet animation JsHeap.HiddenSlot.animationFinishedResolve (JsHeap.undefined()) |> ignore
            JsHeap.undefined()

        and queueAnimationFinish (animation: JsHeap.Value) =
            let token = bumpAnimationFinishToken animation
            let delay = animationFinishDueMs animation
            let due = HostTimer.nowMs() + delay
            let job =
                JsObjectDef.defineDefault<AnimationBrand> [
                    JsObjectDef.data (JsHeap.nameLiteral "animation") animation
                    JsObjectDef.data (JsHeap.nameLiteral "token") (JsHeap.int token)
                    JsObjectDef.data (JsHeap.nameLiteral "due") (JsHeap.int due)
                ]
                |> JsObjectDef.value
            JsHeap.arrayPush (animationFinishQueue()) job |> ignore
            scheduleAnimationFinishDrain delay

        and drainAnimationFinishQueue (_thisArg: JsHeap.Value) =
            let now = HostTimer.nowMs()
            let queue = animationFinishQueue()
            let remaining = JsHeap.newArray 0L
            let mutable nextDue = 0L
            let len = JsHeap.arrayLength queue
            JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.animationFinishQueue remaining |> ignore
            let mutable i = 0L
            while i < len do
                let job = JsHeap.arrayGetIndex queue i
                let animation = JsHeap.get job (JsHeap.nameLiteral "animation")
                let token = JsHeap.get job (JsHeap.nameLiteral "token")
                let due = numericInt (JsHeap.get job (JsHeap.nameLiteral "due"))
                if due <= now then
                    if isObjectLike animation
                       && JsHeap.strictEquals token (JsHeap.hiddenGet animation JsHeap.HiddenSlot.animationFinishToken) = JsHeap.bool true
                       && JsHeap.strictEquals (JsHeap.get animation (JsHeap.nameLiteral "playState")) (JsHeap.stringLiteral "running") = JsHeap.bool true then
                        animationFinish animation |> ignore
                else
                    JsHeap.arrayPush remaining job |> ignore
                    if nextDue = 0L || due < nextDue then
                        nextDue <- due
                i <- i + 1L
            if nextDue > 0L then
                scheduleAnimationFinishDrain (nextDue - now) |> ignore
            JsHeap.undefined()

        and initAnimationTimelineObject (timeline: JsHeap.Value) =
            let initialized =
                JsObjectDef.ofValue<AnimationTimelineBrand> timeline
                |> JsObjectDef.defineGetter
                    (JsHeap.nameLiteral "currentTime")
                    (JsHeap.functionValue animationTimelineCurrentTimeGetter (JsHeap.nameLiteral "AnimationTimeline.currentTime.get"))
                    true
                    true
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "getAnimations")
                    (JsHeap.nameLiteral "AnimationTimeline.getAnimations")
                    animationTimelineGetAnimations
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "play")
                    (JsHeap.nameLiteral "AnimationTimeline.play")
                    animationTimelinePlay
                |> JsObjectDef.value
            JsHeap.hiddenSet initialized JsHeap.HiddenSlot.animationTimelineAnimations (JsHeap.newArray 0L) |> ignore
            initialized

        and animationTimelineObject () =
            let state = domState()
            let existing = JsHeap.hiddenGet state JsHeap.HiddenSlot.animationTimeline
            if isObjectLike existing then
                existing
            else
                let timeline = JsHeap.newObjectWithPrototype (prototypeForGlobal (JsHeap.nameLiteral "DocumentTimeline"))
                let initialized = initAnimationTimelineObject timeline
                JsHeap.hiddenSet state JsHeap.HiddenSlot.animationTimeline initialized |> ignore
                initialized

        and documentTimelineGetter (_thisArg: JsHeap.Value) =
            animationTimelineObject()

        and animationTimelineCtor (thisArg: JsHeap.Value) =
            let self = constructorTarget thisArg (JsHeap.nameLiteral "AnimationTimeline")
            initAnimationTimelineObject self

        and documentTimelineCtor (thisArg: JsHeap.Value) (_options: JsHeap.Value) =
            let self = constructorTarget thisArg (JsHeap.nameLiteral "DocumentTimeline")
            initAnimationTimelineObject self

        and timingDuration (options: JsHeap.Value) =
            if JsHeap.kind options = JsHeap.ValueKind.number then
                options
            elif isObjectLike options then
                let duration = JsHeap.get options (JsHeap.nameLiteral "duration")
                if usable duration then duration else JsHeap.int 0L
            else
                JsHeap.int 0L

        and timingField (source: JsHeap.Value) (fallback: JsHeap.Value) (name: JsHeap.Name) =
            if isObjectLike source then
                let value = JsHeap.get source name
                if usable value then value else fallback
            else
                fallback

        and createAnimationTimingObject (options: JsHeap.Value) =
            JsObjectDef.defineDefault<KeyframeEffectBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "delay") (timingField options (JsHeap.int 0L) (JsHeap.nameLiteral "delay"))
                JsObjectDef.data (JsHeap.nameLiteral "endDelay") (timingField options (JsHeap.int 0L) (JsHeap.nameLiteral "endDelay"))
                JsObjectDef.data (JsHeap.nameLiteral "fill") (timingField options (JsHeap.stringLiteral "auto") (JsHeap.nameLiteral "fill"))
                JsObjectDef.data (JsHeap.nameLiteral "iterationStart") (timingField options (JsHeap.int 0L) (JsHeap.nameLiteral "iterationStart"))
                JsObjectDef.data (JsHeap.nameLiteral "iterations") (timingField options (JsHeap.int 1L) (JsHeap.nameLiteral "iterations"))
                JsObjectDef.data (JsHeap.nameLiteral "duration") (timingDuration options)
                JsObjectDef.data (JsHeap.nameLiteral "direction") (timingField options (JsHeap.stringLiteral "normal") (JsHeap.nameLiteral "direction"))
                JsObjectDef.data (JsHeap.nameLiteral "easing") (timingField options (JsHeap.stringLiteral "linear") (JsHeap.nameLiteral "easing"))
            ]
            |> JsObjectDef.value

        and createAnimationTimingObjectFromBase (baseTiming: JsHeap.Value) (options: JsHeap.Value) =
            JsObjectDef.defineDefault<KeyframeEffectBrand> [
                JsObjectDef.data
                    (JsHeap.nameLiteral "delay")
                    (timingField options (JsHeap.get baseTiming (JsHeap.nameLiteral "delay")) (JsHeap.nameLiteral "delay"))
                JsObjectDef.data
                    (JsHeap.nameLiteral "endDelay")
                    (timingField options (JsHeap.get baseTiming (JsHeap.nameLiteral "endDelay")) (JsHeap.nameLiteral "endDelay"))
                JsObjectDef.data
                    (JsHeap.nameLiteral "fill")
                    (timingField options (JsHeap.get baseTiming (JsHeap.nameLiteral "fill")) (JsHeap.nameLiteral "fill"))
                JsObjectDef.data
                    (JsHeap.nameLiteral "iterationStart")
                    (timingField options (JsHeap.get baseTiming (JsHeap.nameLiteral "iterationStart")) (JsHeap.nameLiteral "iterationStart"))
                JsObjectDef.data
                    (JsHeap.nameLiteral "iterations")
                    (timingField options (JsHeap.get baseTiming (JsHeap.nameLiteral "iterations")) (JsHeap.nameLiteral "iterations"))
                JsObjectDef.data
                    (JsHeap.nameLiteral "duration")
                    (timingField options (JsHeap.get baseTiming (JsHeap.nameLiteral "duration")) (JsHeap.nameLiteral "duration"))
                JsObjectDef.data
                    (JsHeap.nameLiteral "direction")
                    (timingField options (JsHeap.get baseTiming (JsHeap.nameLiteral "direction")) (JsHeap.nameLiteral "direction"))
                JsObjectDef.data
                    (JsHeap.nameLiteral "easing")
                    (timingField options (JsHeap.get baseTiming (JsHeap.nameLiteral "easing")) (JsHeap.nameLiteral "easing"))
            ]
            |> JsObjectDef.value

        and copyAnimationTimingObject (timing: JsHeap.Value) =
            createAnimationTimingObjectFromBase timing (JsHeap.undefined())

        and keyframeEffectStoredTiming (thisArg: JsHeap.Value) =
            let timing = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.keyframeEffectTiming
            if isObjectLike timing then
                timing
            else
                let created = createAnimationTimingObject (JsHeap.undefined())
                JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.keyframeEffectTiming created |> ignore
                created

        and keyframeEffectGetTiming (thisArg: JsHeap.Value) =
            copyAnimationTimingObject (keyframeEffectStoredTiming thisArg)

        and keyframeEffectGetComputedTiming (thisArg: JsHeap.Value) =
            let timing = keyframeEffectStoredTiming thisArg
            JsObjectDef.defineDefault<KeyframeEffectBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "delay") (JsHeap.get timing (JsHeap.nameLiteral "delay"))
                JsObjectDef.data (JsHeap.nameLiteral "endDelay") (JsHeap.get timing (JsHeap.nameLiteral "endDelay"))
                JsObjectDef.data (JsHeap.nameLiteral "fill") (JsHeap.get timing (JsHeap.nameLiteral "fill"))
                JsObjectDef.data (JsHeap.nameLiteral "iterationStart") (JsHeap.get timing (JsHeap.nameLiteral "iterationStart"))
                JsObjectDef.data (JsHeap.nameLiteral "iterations") (JsHeap.get timing (JsHeap.nameLiteral "iterations"))
                JsObjectDef.data (JsHeap.nameLiteral "duration") (JsHeap.get timing (JsHeap.nameLiteral "duration"))
                JsObjectDef.data (JsHeap.nameLiteral "direction") (JsHeap.get timing (JsHeap.nameLiteral "direction"))
                JsObjectDef.data (JsHeap.nameLiteral "easing") (JsHeap.get timing (JsHeap.nameLiteral "easing"))
                JsObjectDef.data (JsHeap.nameLiteral "progress") (JsHeap.int 1L)
                JsObjectDef.data (JsHeap.nameLiteral "currentIteration") (JsHeap.int 0L)
                JsObjectDef.data (JsHeap.nameLiteral "localTime") (JsHeap.int 0L)
                JsObjectDef.data (JsHeap.nameLiteral "endTime") (JsHeap.get timing (JsHeap.nameLiteral "duration"))
            ]
            |> JsObjectDef.value

        and copyKeyframeEntry (entry: JsHeap.Value) =
            if isObjectLike entry then
                let copy = JsHeap.newObject()
                let keys = JsHeap.ownEnumerableStringKeys entry
                let len = JsHeap.arrayLength keys
                let mutable i = 0L
                while i < len do
                    let key = JsHeap.arrayGetIndex keys i
                    JsHeap.defineOwnDataByValue copy key (JsHeap.getOwnValueByKey entry key) |> ignore
                    i <- i + 1L
                copy
            else
                entry

        and copyKeyframes (keyframes: JsHeap.Value) =
            let result = JsHeap.newArray 0L
            if JsHeap.kind keyframes = JsHeap.ValueKind.array then
                let len = JsHeap.arrayLength keyframes
                let mutable i = 0L
                while i < len do
                    JsHeap.arrayPush result (copyKeyframeEntry (JsHeap.arrayGetIndex keyframes i)) |> ignore
                    i <- i + 1L
            elif isObjectLike keyframes then
                let keys = JsHeap.ownEnumerableStringKeys keyframes
                let keyLen = JsHeap.arrayLength keys
                let mutable frameCount = 0L
                let mutable ki = 0L
                while ki < keyLen do
                    let key = JsHeap.arrayGetIndex keys ki
                    let value = JsHeap.getOwnValueByKey keyframes key
                    let count =
                        if JsHeap.kind value = JsHeap.ValueKind.array then
                            JsHeap.arrayLength value
                        elif usable value then
                            1L
                        else
                            0L
                    if count > frameCount then
                        frameCount <- count
                    ki <- ki + 1L
                let mutable frameIndex = 0L
                while frameIndex < frameCount do
                    let frame = JsHeap.newObject()
                    let mutable kj = 0L
                    while kj < keyLen do
                        let key = JsHeap.arrayGetIndex keys kj
                        let value = JsHeap.getOwnValueByKey keyframes key
                        let frameValue =
                            if JsHeap.kind value = JsHeap.ValueKind.array then
                                if frameIndex < JsHeap.arrayLength value then
                                    JsHeap.arrayGetIndex value frameIndex
                                else
                                    JsHeap.undefined()
                            else
                                value
                        if usable frameValue then
                            JsHeap.defineOwnDataByValue frame key frameValue |> ignore
                        kj <- kj + 1L
                    JsHeap.arrayPush result frame |> ignore
                    frameIndex <- frameIndex + 1L
            result

        and keyframeEffectGetKeyframes (thisArg: JsHeap.Value) =
            let keyframes = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.keyframeEffectKeyframes
            if JsHeap.kind keyframes = JsHeap.ValueKind.array then
                copyKeyframes keyframes
            else
                JsHeap.newArray 0L

        and keyframeEffectSetKeyframes (thisArg: JsHeap.Value) (keyframes: JsHeap.Value) =
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.keyframeEffectKeyframes (copyKeyframes keyframes) |> ignore
            JsHeap.undefined()

        and keyframeEffectUpdateTiming (thisArg: JsHeap.Value) (timing: JsHeap.Value) =
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.keyframeEffectTiming (createAnimationTimingObjectFromBase (keyframeEffectStoredTiming thisArg) timing) |> ignore
            JsHeap.undefined()

        and animationEffectCtor (thisArg: JsHeap.Value) =
            let self = constructorTarget thisArg (JsHeap.nameLiteral "AnimationEffect")
            JsHeap.hiddenSet self JsHeap.HiddenSlot.keyframeEffectTiming (createAnimationTimingObject (JsHeap.undefined())) |> ignore
            self

        and initKeyframeEffectObject
            (effect: JsHeap.Value)
            (target: JsHeap.Value)
            (keyframes: JsHeap.Value)
            (options: JsHeap.Value)
            =
            let timing = createAnimationTimingObject options
            let initialized =
                JsObjectDef.ofValue<KeyframeEffectBrand> effect
                |> JsObjectDef.defineData (JsHeap.nameLiteral "target") target
                |> JsObjectDef.defineData (JsHeap.nameLiteral "composite") (JsHeap.stringLiteral "replace")
                |> JsObjectDef.defineData (JsHeap.nameLiteral "iterationComposite") (JsHeap.stringLiteral "replace")
                |> JsObjectDef.defineData (JsHeap.nameLiteral "pseudoElement") (JsHeap.null_())
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "getTiming")
                    (JsHeap.nameLiteral "KeyframeEffect.getTiming")
                    keyframeEffectGetTiming
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "getComputedTiming")
                    (JsHeap.nameLiteral "KeyframeEffect.getComputedTiming")
                    keyframeEffectGetComputedTiming
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "getKeyframes")
                    (JsHeap.nameLiteral "KeyframeEffect.getKeyframes")
                    keyframeEffectGetKeyframes
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "setKeyframes")
                    (JsHeap.nameLiteral "KeyframeEffect.setKeyframes")
                    keyframeEffectSetKeyframes
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "updateTiming")
                    (JsHeap.nameLiteral "KeyframeEffect.updateTiming")
                    keyframeEffectUpdateTiming
                |> JsObjectDef.value
            JsHeap.hiddenSet initialized JsHeap.HiddenSlot.keyframeEffectKeyframes (copyKeyframes keyframes) |> ignore
            JsHeap.hiddenSet initialized JsHeap.HiddenSlot.keyframeEffectTiming timing |> ignore
            initialized

        and createKeyframeEffectObject (target: JsHeap.Value) (keyframes: JsHeap.Value) (options: JsHeap.Value) =
            let effect = JsHeap.newObjectWithPrototype (prototypeForGlobal (JsHeap.nameLiteral "KeyframeEffect"))
            initKeyframeEffectObject effect target keyframes options

        and keyframeEffectCtor
            (thisArg: JsHeap.Value)
            (target: JsHeap.Value)
            (keyframes: JsHeap.Value)
            (options: JsHeap.Value)
            =
            let self = constructorTarget thisArg (JsHeap.nameLiteral "KeyframeEffect")
            initKeyframeEffectObject self target keyframes options

        and animationSetPlayState (animation: JsHeap.Value) (state: JsHeap.Value) =
            JsHeap.set animation (JsHeap.nameLiteral "playState") state |> ignore
            JsHeap.undefined()

        and animationSetCurrentTimeRaw (animation: JsHeap.Value) (value: JsHeap.Value) =
            JsHeap.hiddenSet animation JsHeap.HiddenSlot.animationCurrentTime value |> ignore
            JsHeap.undefined()

        and animationCurrentTimeGetter (thisArg: JsHeap.Value) =
            animationStoredCurrentTime thisArg

        and animationCurrentTimeSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            let next = if usable value then value else JsHeap.null_()
            animationSetCurrentTimeRaw thisArg next |> ignore
            if usable next then
                applyAnimationKeyframeStyles thisArg |> ignore
            JsHeap.undefined()

        and animationPlay (thisArg: JsHeap.Value) =
            ensureAnimationFinishedPromiseForPlay thisArg |> ignore
            animationRegister thisArg |> ignore
            JsHeap.set thisArg (JsHeap.nameLiteral "startTime") (JsHeap.int (HostTimer.nowMs())) |> ignore
            let effect = JsHeap.get thisArg (JsHeap.nameLiteral "effect")
            let playbackRate = numericInt (JsHeap.get thisArg (JsHeap.nameLiteral "playbackRate"))
            let initialTime =
                if playbackRate < 0L then
                    animationEffectActiveDurationMs effect
                else
                    0L
            animationSetCurrentTimeRaw thisArg (JsHeap.int initialTime) |> ignore
            JsHeap.set thisArg (JsHeap.nameLiteral "pending") (JsHeap.bool false) |> ignore
            animationSetPlayState thisArg (JsHeap.stringLiteral "running") |> ignore
            if animationHasBackwardFill thisArg then
                applyAnimationKeyframeStyles thisArg |> ignore
            queueAnimationFinish thisArg

        and animationPause (thisArg: JsHeap.Value) =
            bumpAnimationFinishToken thisArg |> ignore
            JsHeap.set thisArg (JsHeap.nameLiteral "pending") (JsHeap.bool false) |> ignore
            animationSetPlayState thisArg (JsHeap.stringLiteral "paused")

        and animationCancel (thisArg: JsHeap.Value) =
            bumpAnimationFinishToken thisArg |> ignore
            animationUnregister thisArg |> ignore
            resolveAnimationFinishedPromise thisArg |> ignore
            animationSetCurrentTimeRaw thisArg (JsHeap.null_()) |> ignore
            JsHeap.set thisArg (JsHeap.nameLiteral "startTime") (JsHeap.null_()) |> ignore
            JsHeap.set thisArg (JsHeap.nameLiteral "pending") (JsHeap.bool false) |> ignore
            animationSetPlayState thisArg (JsHeap.stringLiteral "idle") |> ignore
            dispatchSimpleEvent thisArg (JsHeap.stringLiteral "cancel") |> ignore
            JsHeap.undefined()

        and animationFinish (thisArg: JsHeap.Value) =
            bumpAnimationFinishToken thisArg |> ignore
            let effect = JsHeap.get thisArg (JsHeap.nameLiteral "effect")
            let playbackRate = numericInt (JsHeap.get thisArg (JsHeap.nameLiteral "playbackRate"))
            let finishTime =
                if playbackRate < 0L then
                    0L
                else
                    animationEffectActiveDurationMs effect
            animationSetCurrentTimeRaw thisArg (JsHeap.int finishTime) |> ignore
            JsHeap.set thisArg (JsHeap.nameLiteral "pending") (JsHeap.bool false) |> ignore
            animationSetPlayState thisArg (JsHeap.stringLiteral "finished") |> ignore
            if animationHasForwardFill thisArg then
                applyAnimationKeyframeStyles thisArg |> ignore
            animationUnregister thisArg |> ignore
            resolveAnimationFinishedPromise thisArg |> ignore
            dispatchSimpleEvent thisArg (JsHeap.stringLiteral "finish") |> ignore
            JsHeap.undefined()

        and animationReverse (thisArg: JsHeap.Value) =
            let rate = JsHeap.get thisArg (JsHeap.nameLiteral "playbackRate")
            if JsHeap.kind rate = JsHeap.ValueKind.number then
                JsHeap.set thisArg (JsHeap.nameLiteral "playbackRate") (JsHeap.int (0L - JsHeap.intValue rate)) |> ignore
            animationPlay thisArg

        and animationUpdatePlaybackRate (thisArg: JsHeap.Value) (rate: JsHeap.Value) =
            if usable rate then
                JsHeap.set thisArg (JsHeap.nameLiteral "playbackRate") rate |> ignore
                if JsHeap.strictEquals (JsHeap.get thisArg (JsHeap.nameLiteral "playState")) (JsHeap.stringLiteral "running") = JsHeap.bool true then
                    queueAnimationFinish thisArg |> ignore
            JsHeap.undefined()

        and animationNoop0 (_thisArg: JsHeap.Value) =
            JsHeap.undefined()

        and animationCommitStyles (thisArg: JsHeap.Value) =
            applyAnimationKeyframeStyles thisArg

        and initAnimationObject (animation: JsHeap.Value) (effect: JsHeap.Value) (timeline: JsHeap.Value) =
            let timelineValue = if isObjectLike timeline then timeline else animationTimelineObject()
            JsObjectDef.ofValue<AnimationBrand> animation
            |> JsObjectDef.defineData (JsHeap.nameLiteral "id") (JsHeap.stringLiteral "")
            |> JsObjectDef.defineData (JsHeap.nameLiteral "effect") effect
            |> JsObjectDef.defineData (JsHeap.nameLiteral "timeline") timelineValue
            |> JsObjectDef.defineAccessor
                (JsHeap.nameLiteral "currentTime")
                (JsHeap.functionValue animationCurrentTimeGetter (JsHeap.nameLiteral "Animation.currentTime.get"))
                (JsHeap.functionValue animationCurrentTimeSetter (JsHeap.nameLiteral "Animation.currentTime.set"))
                true
                true
            |> JsObjectDef.defineData (JsHeap.nameLiteral "startTime") (JsHeap.null_())
            |> JsObjectDef.defineData (JsHeap.nameLiteral "playbackRate") (JsHeap.int 1L)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "playState") (JsHeap.stringLiteral "idle")
            |> JsObjectDef.defineData (JsHeap.nameLiteral "pending") (JsHeap.bool false)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "replaceState") (JsHeap.stringLiteral "active")
            |> JsObjectDef.defineData (JsHeap.nameLiteral "onfinish") (JsHeap.null_())
            |> JsObjectDef.defineData (JsHeap.nameLiteral "oncancel") (JsHeap.null_())
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "addEventListener")
                (JsHeap.nameLiteral "EventTarget.addEventListener")
                eventTargetAddEventListener
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "removeEventListener")
                (JsHeap.nameLiteral "EventTarget.removeEventListener")
                eventTargetRemoveEventListener
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "dispatchEvent")
                (JsHeap.nameLiteral "EventTarget.dispatchEvent")
                eventTargetDispatchEvent
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "play") (JsHeap.nameLiteral "Animation.play") animationPlay
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "pause") (JsHeap.nameLiteral "Animation.pause") animationPause
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "reverse") (JsHeap.nameLiteral "Animation.reverse") animationReverse
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "cancel") (JsHeap.nameLiteral "Animation.cancel") animationCancel
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "finish") (JsHeap.nameLiteral "Animation.finish") animationFinish
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "updatePlaybackRate")
                (JsHeap.nameLiteral "Animation.updatePlaybackRate")
                animationUpdatePlaybackRate
            |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "persist") (JsHeap.nameLiteral "Animation.persist") animationNoop0
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "commitStyles")
                (JsHeap.nameLiteral "Animation.commitStyles")
                animationCommitStyles
            |> JsObjectDef.value
            |> ignore
            animationSetCurrentTimeRaw animation (JsHeap.int 0L) |> ignore
            JsHeap.defineOwnData animation (JsHeap.nameLiteral "ready") (promiseResolveValue animation) |> ignore
            let finishedPromise = resetAnimationFinishedPromise animation
            JsHeap.set animation (JsHeap.nameLiteral "finished") finishedPromise |> ignore
            animation

        and createAnimationObject (effect: JsHeap.Value) (timeline: JsHeap.Value) =
            let animation = JsHeap.newObjectWithPrototype (prototypeForGlobal (JsHeap.nameLiteral "Animation"))
            initAnimationObject animation effect timeline

        and animationCtor (thisArg: JsHeap.Value) (effect: JsHeap.Value) (timeline: JsHeap.Value) =
            let self = constructorTarget thisArg (JsHeap.nameLiteral "Animation")
            initAnimationObject self effect timeline

        and elementAnimate (thisArg: JsHeap.Value) (keyframes: JsHeap.Value) (options: JsHeap.Value) =
            let effect = createKeyframeEffectObject thisArg keyframes options
            let animation = createAnimationObject effect (animationTimelineObject())
            animationPlay animation |> ignore
            animation

        and removeArrayItem (arrayValue: JsHeap.Value) (item: JsHeap.Value) =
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

        and dispatchSimpleEvent (target: JsHeap.Value) (eventType: JsHeap.Value) =
            let eventObj = makeEvent (JsHeap.nameLiteral "Event") eventType (JsHeap.newObject())
            let dispatchFn = JsHeap.get target (JsHeap.nameLiteral "dispatchEvent")
            if JsHeap.kind dispatchFn = JsHeap.ValueKind.function_ then
                JsHeap.call1 dispatchFn target eventObj |> ignore
            JsHeap.undefined()

        and isMediaSource (value: JsHeap.Value) =
            isObjectLike value && JsHeap.hiddenGet value JsHeap.HiddenSlot.mediaSource = JsHeap.bool true

        and objectUrlRegistry () =
            let existing = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.objectUrlRegistry
            if isObjectLike existing then
                existing
            else
                let created = JsHeap.newObject()
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.objectUrlRegistry created |> ignore
                created

        and objectUrlTarget (urlValue: JsHeap.Value) =
            let registry = objectUrlRegistry()
            JsHeap.getByValue registry (JsHeap.toString urlValue)

        and mediaElementSourceText (thisArg: JsHeap.Value) =
            let currentSrc = JsHeap.get thisArg (JsHeap.nameLiteral "currentSrc")
            let currentText = if usable currentSrc then JsHeap.toString currentSrc else JsHeap.stringLiteral ""
            if JsHeap.stringLength currentText > 0L then
                currentText
            else
                elementSrcGetter thisArg

        and mediaElementMediaSourceTarget (thisArg: JsHeap.Value) =
            let raw = reflectedStringAttributeGetter thisArg (JsHeap.stringLiteral "src")
            let rawTarget = objectUrlTarget raw
            if isMediaSource rawTarget then
                rawTarget
            else
                objectUrlTarget (mediaElementSourceText thisArg)

        and mediaSourceOpenQueue () =
            let existing = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.mediaSourceOpenQueue
            if JsHeap.kind existing = JsHeap.ValueKind.array then
                existing
            else
                let created = JsHeap.newArray 0L
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.mediaSourceOpenQueue created |> ignore
                created

        and drainMediaSourceOpenQueue (_thisArg: JsHeap.Value) =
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

        and queueMediaSourceOpen (mediaSource: JsHeap.Value) =
            if isMediaSource mediaSource then
                JsHeap.set mediaSource (JsHeap.nameLiteral "readyState") (JsHeap.stringLiteral "open") |> ignore
                arrayPushUnique (mediaSourceOpenQueue()) mediaSource |> ignore
                let source = ensureGlobalAliases()
                let setTimeoutFn = JsHeap.get source (JsHeap.nameLiteral "setTimeout")
                if JsHeap.kind setTimeoutFn = JsHeap.ValueKind.function_ then
                    let timerId =
                        JsHeap.call2
                            setTimeoutFn
                            source
                            (JsHeap.functionValue drainMediaSourceOpenQueue (JsHeap.nameLiteral "MediaSource.drainOpenQueue"))
                            (JsHeap.int 0L)
                    if JsHeap.kind timerId = JsHeap.ValueKind.number then
                        HostTimer.armTimer (JsHeap.intValue timerId) (HostTimer.nowMs()) 3L |> ignore
                else
                    HostTimer.enqueueMicrotask
                        (JsHeap.functionValue drainMediaSourceOpenQueue (JsHeap.nameLiteral "MediaSource.drainOpenQueue"))
                    |> ignore
            JsHeap.undefined()

        and sourceBufferUpdateQueue () =
            let existing = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.sourceBufferUpdateQueue
            if JsHeap.kind existing = JsHeap.ValueKind.array then
                existing
            else
                let created = JsHeap.newArray 0L
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.sourceBufferUpdateQueue created |> ignore
                created

        and drainSourceBufferUpdateQueue (_thisArg: JsHeap.Value) =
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

        and queueSourceBufferUpdateEnd (sourceBuffer: JsHeap.Value) =
            if isObjectLike sourceBuffer then
                JsHeap.arrayPush (sourceBufferUpdateQueue()) sourceBuffer |> ignore
                let source = ensureGlobalAliases()
                let setTimeoutFn = JsHeap.get source (JsHeap.nameLiteral "setTimeout")
                if JsHeap.kind setTimeoutFn = JsHeap.ValueKind.function_ then
                    let timerId =
                        JsHeap.call2
                            setTimeoutFn
                            source
                            (JsHeap.functionValue drainSourceBufferUpdateQueue (JsHeap.nameLiteral "SourceBuffer.drainUpdateQueue"))
                            (JsHeap.int 0L)
                    if JsHeap.kind timerId = JsHeap.ValueKind.number then
                        HostTimer.armTimer (JsHeap.intValue timerId) (HostTimer.nowMs()) 3L |> ignore
                else
                    HostTimer.enqueueMicrotask
                        (JsHeap.functionValue drainSourceBufferUpdateQueue (JsHeap.nameLiteral "SourceBuffer.drainUpdateQueue"))
                    |> ignore
            JsHeap.undefined()

        and constructorTarget (thisArg: JsHeap.Value) (ctorName: JsHeap.Name) =
            if isObjectLike thisArg then
                thisArg
            else
                JsHeap.newObjectWithPrototype (prototypeForGlobal ctorName)

        and mediaSourceCtor (thisArg: JsHeap.Value) =
            let self = constructorTarget thisArg (JsHeap.nameLiteral "MediaSource")
            let buffers = JsHeap.newArray 0L
            let activeBuffers = JsHeap.newArray 0L
            let result =
                JsObjectDef.ofValue<MediaSourceBrand> self
                |> JsObjectDef.defineData (JsHeap.nameLiteral "readyState") (JsHeap.stringLiteral "closed")
                |> JsObjectDef.defineData (JsHeap.nameLiteral "duration") (JsHeap.int 0L)
                |> JsObjectDef.defineData (JsHeap.nameLiteral "sourceBuffers") buffers
                |> JsObjectDef.defineData (JsHeap.nameLiteral "activeSourceBuffers") activeBuffers
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "addEventListener")
                    (JsHeap.nameLiteral "EventTarget.addEventListener")
                    eventTargetAddEventListener
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "removeEventListener")
                    (JsHeap.nameLiteral "EventTarget.removeEventListener")
                    eventTargetRemoveEventListener
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "dispatchEvent")
                    (JsHeap.nameLiteral "EventTarget.dispatchEvent")
                    eventTargetDispatchEvent
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "addSourceBuffer")
                    (JsHeap.nameLiteral "MediaSource.addSourceBuffer")
                    mediaSourceAddSourceBuffer
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "removeSourceBuffer")
                    (JsHeap.nameLiteral "MediaSource.removeSourceBuffer")
                    mediaSourceRemoveSourceBuffer
                |> JsObjectDef.defineNamedMethod
                    (JsHeap.nameLiteral "endOfStream")
                    (JsHeap.nameLiteral "MediaSource.endOfStream")
                    mediaSourceEndOfStream
                |> JsObjectDef.value
            JsHeap.hiddenSet result JsHeap.HiddenSlot.mediaSource (JsHeap.bool true) |> ignore
            JsHeap.hiddenSet result JsHeap.HiddenSlot.mediaSourceId (JsHeap.int (HostDom.mediaMseCreate())) |> ignore
            result

        and mediaTypeSupportScore (allowPlaylist: bool) (mediaType: JsHeap.Value) =
            let lower = lowerText mediaType
            let len = JsHeap.stringLength lower
            let width = numberAfterMarkerOrNegative lower (JsHeap.stringLiteral "width=")
            let height = numberAfterMarkerOrNegative lower (JsHeap.stringLiteral "height=")
            let bitrate = numberAfterMarkerOrNegative lower (JsHeap.stringLiteral "bitrate=")
            let framerate = numberAfterMarkerOrNegative lower (JsHeap.stringLiteral "framerate=")
            let hasCodecs = stringValueContains lower (JsHeap.stringLiteral "codecs=")
            let invalidShape =
                len = 0L
                || stringValueContains lower (JsHeap.stringLiteral "bogus")
                || stringValueContains lower (JsHeap.stringLiteral "unknown")
                || stringValueContains lower (JsHeap.stringLiteral "invalid")
                || stringValueContains lower (JsHeap.stringLiteral "theora")
                || stringValueContains lower (JsHeap.stringLiteral "vp09.02")
                || stringValueContains lower (JsHeap.stringLiteral "99.99")
                || stringValueContains lower (JsHeap.stringLiteral ".99m.")
                || (width > 0L && width > 7680L)
                || (height > 0L && height > 4320L)
                || (bitrate > 0L && bitrate > 12000000L)
                || (framerate > 0L && framerate > 240L)
            if invalidShape then
                0L
            elif stringValueStartsWith lower (JsHeap.stringLiteral "audio/mp4") then
                if not hasCodecs
                   || stringValueContains lower (JsHeap.stringLiteral "mp4a")
                   || stringValueContains lower (JsHeap.stringLiteral "aac")
                   || stringValueContains lower (JsHeap.stringLiteral "ac-3")
                   || stringValueContains lower (JsHeap.stringLiteral "ec-3") then 1L else 0L
            elif stringValueStartsWith lower (JsHeap.stringLiteral "video/mp4") then
                if not hasCodecs then
                    1L
                elif stringValueContains lower (JsHeap.stringLiteral "avc1")
                     || stringValueContains lower (JsHeap.stringLiteral "avc3")
                     || stringValueContains lower (JsHeap.stringLiteral "av01")
                     || stringValueContains lower (JsHeap.stringLiteral "mp4a") then
                    1L
                else
                    0L
            elif stringValueStartsWith lower (JsHeap.stringLiteral "audio/webm") then
                if not hasCodecs
                   || stringValueContains lower (JsHeap.stringLiteral "opus")
                   || stringValueContains lower (JsHeap.stringLiteral "vorbis") then 1L else 0L
            elif stringValueStartsWith lower (JsHeap.stringLiteral "video/webm") then
                if not hasCodecs then
                    1L
                elif stringValueContains lower (JsHeap.stringLiteral "vp8")
                     || stringValueContains lower (JsHeap.stringLiteral "vp9")
                     || stringValueContains lower (JsHeap.stringLiteral "vp09.00")
                     || stringValueContains lower (JsHeap.stringLiteral "vp09.01")
                     || stringValueContains lower (JsHeap.stringLiteral "opus")
                     || stringValueContains lower (JsHeap.stringLiteral "vorbis") then
                    1L
                else
                    0L
            elif stringValueStartsWith lower (JsHeap.stringLiteral "video/gif") then
                1L
            elif allowPlaylist
                 && (stringValueStartsWith lower (JsHeap.stringLiteral "application/x-mpegurl")
                     || stringValueStartsWith lower (JsHeap.stringLiteral "application/vnd.apple.mpegurl")) then
                1L
            else
                0L

        and mediaSourceIsTypeSupported (_thisArg: JsHeap.Value) (mimeType: JsHeap.Value) =
            JsHeap.bool (mediaTypeSupportScore false mimeType > 0L)

        and makeDomException (message: JsHeap.Value) (name: JsHeap.Value) =
            let ctor = JsHeap.get (ensureGlobalAliases()) (JsHeap.nameLiteral "DOMException")
            if JsHeap.kind ctor = JsHeap.ValueKind.function_ then
                construct2 ctor message name
            else
                name

        and throwDomException (message: JsHeap.Value) (name: JsHeap.Value) =
            JsHeap.throwValue (makeDomException message name)

        and sourceBufferCtor (thisArg: JsHeap.Value) =
            let self = constructorTarget thisArg (JsHeap.nameLiteral "SourceBuffer")
            JsObjectDef.ofValue<SourceBufferBrand> self
            |> JsObjectDef.defineData (JsHeap.nameLiteral "updating") (JsHeap.bool false)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "buffered") (emptyTimeRanges())
            |> JsObjectDef.defineData (JsHeap.nameLiteral "timestampOffset") (JsHeap.int 0L)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "appendWindowStart") (JsHeap.int 0L)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "appendWindowEnd") (JsHeap.int 0L)
            |> JsObjectDef.defineData (JsHeap.nameLiteral "mode") (JsHeap.stringLiteral "segments")
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "addEventListener")
                (JsHeap.nameLiteral "EventTarget.addEventListener")
                eventTargetAddEventListener
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "removeEventListener")
                (JsHeap.nameLiteral "EventTarget.removeEventListener")
                eventTargetRemoveEventListener
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "dispatchEvent")
                (JsHeap.nameLiteral "EventTarget.dispatchEvent")
                eventTargetDispatchEvent
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "appendBuffer")
                (JsHeap.nameLiteral "SourceBuffer.appendBuffer")
                sourceBufferAppendBuffer
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "remove")
                (JsHeap.nameLiteral "SourceBuffer.remove")
                sourceBufferRemove
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "abort")
                (JsHeap.nameLiteral "SourceBuffer.abort")
                sourceBufferAbort
            |> JsObjectDef.value

        and emptyTimeRanges () =
            JsObjectDef.defineDefault<TimeRangesBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "length") (JsHeap.int 0L)
                JsObjectDef.namedMethod (JsHeap.nameLiteral "start") (JsHeap.nameLiteral "TimeRanges.start") timeRangesZero
                JsObjectDef.namedMethod (JsHeap.nameLiteral "end") (JsHeap.nameLiteral "TimeRanges.end") timeRangesZero
            ]
            |> JsObjectDef.value

        and timeRangesZero (_thisArg: JsHeap.Value) (_index: JsHeap.Value) =
            JsHeap.int 0L

        and mediaSourceAddSourceBuffer (thisArg: JsHeap.Value) (mimeType: JsHeap.Value) =
            if mediaTypeSupportScore false mimeType <= 0L then
                throwDomException
                    (JsHeap.stringLiteral "The type is not supported.")
                    (JsHeap.stringLiteral "NotSupportedError")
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

        and mediaSourceRemoveSourceBuffer (thisArg: JsHeap.Value) (sourceBuffer: JsHeap.Value) =
            JsHeap.set thisArg (JsHeap.nameLiteral "sourceBuffers") (removeArrayItem (JsHeap.get thisArg (JsHeap.nameLiteral "sourceBuffers")) sourceBuffer) |> ignore
            JsHeap.set thisArg (JsHeap.nameLiteral "activeSourceBuffers") (removeArrayItem (JsHeap.get thisArg (JsHeap.nameLiteral "activeSourceBuffers")) sourceBuffer) |> ignore
            JsHeap.hiddenSet sourceBuffer JsHeap.HiddenSlot.mediaSourceOwner (JsHeap.undefined()) |> ignore
            JsHeap.hiddenSet sourceBuffer JsHeap.HiddenSlot.sourceBufferAppendVideo (JsHeap.bool false) |> ignore
            JsHeap.undefined()

        and mediaSourceEndOfStream (thisArg: JsHeap.Value) =
            drainSourceBufferUpdateQueue (JsHeap.undefined()) |> ignore
            let mseId = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.mediaSourceId
            if JsHeap.kind mseId = JsHeap.ValueKind.number then
                HostDom.mediaMseEnd (JsHeap.intValue mseId) |> ignore
            JsHeap.set thisArg (JsHeap.nameLiteral "readyState") (JsHeap.stringLiteral "ended") |> ignore
            dispatchSimpleEvent thisArg (JsHeap.stringLiteral "sourceended")

        and sourceBufferAppendBuffer (thisArg: JsHeap.Value) (data: JsHeap.Value) =
            JsHeap.set thisArg (JsHeap.nameLiteral "updating") (JsHeap.bool true) |> ignore
            dispatchSimpleEvent thisArg (JsHeap.stringLiteral "updatestart") |> ignore
            if JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.sourceBufferAppendVideo = JsHeap.bool true then
                let owner = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.mediaSourceOwner
                if isMediaSource owner && JsHeap.hiddenGet owner JsHeap.HiddenSlot.mediaSourceDetached <> JsHeap.bool true then
                    let mseId = JsHeap.hiddenGet owner JsHeap.HiddenSlot.mediaSourceId
                    if JsHeap.kind mseId = JsHeap.ValueKind.number then
                        HostDom.mediaMseAppend (JsHeap.intValue mseId) (byteChain data) |> ignore
            queueSourceBufferUpdateEnd thisArg

        and sourceBufferRemove (_thisArg: JsHeap.Value) (_start: JsHeap.Value) (_end_: JsHeap.Value) =
            JsHeap.undefined()

        and sourceBufferAbort (thisArg: JsHeap.Value) =
            JsHeap.set thisArg (JsHeap.nameLiteral "updating") (JsHeap.bool false) |> ignore
            JsHeap.undefined()

        and resolvedPromise (value: JsHeap.Value) =
            let promiseCtor = JsHeap.get (ensureGlobalAliases()) (JsHeap.nameLiteral "Promise")
            let resolve = JsHeap.get promiseCtor (JsHeap.nameLiteral "resolve")
            if JsHeap.kind resolve = JsHeap.ValueKind.function_ then
                JsHeap.call1 resolve promiseCtor value
            else
                JsHeap.undefined()

        and mediaElementLoad (thisArg: JsHeap.Value) =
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
                JsHeap.set thisArg (JsHeap.nameLiteral "networkState") (JsHeap.int 2L) |> ignore
                JsHeap.defineOwnData thisArg (JsHeap.nameLiteral "readyState") (JsHeap.int 1L) |> ignore
                dispatchSimpleEvent thisArg (JsHeap.stringLiteral "loadstart") |> ignore
                dispatchSimpleEvent thisArg (JsHeap.stringLiteral "loadedmetadata") |> ignore
                dispatchSimpleEvent thisArg (JsHeap.stringLiteral "loadeddata") |> ignore
                JsHeap.defineOwnData thisArg (JsHeap.nameLiteral "readyState") (JsHeap.int 4L) |> ignore
                JsHeap.set thisArg (JsHeap.nameLiteral "networkState") (JsHeap.int 1L) |> ignore
                dispatchSimpleEvent thisArg (JsHeap.stringLiteral "canplay")

        and mediaElementPlay (thisArg: JsHeap.Value) =
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.mediaPendingPlay (JsHeap.bool true) |> ignore
            let sourceText = mediaElementSourceText thisArg
            let linkedMediaSource = mediaElementMediaSourceTarget thisArg
            if JsHeap.stringLength sourceText > 0L then
                HostDom.mediaPlay (handleOf thisArg) |> ignore
            JsHeap.set thisArg (JsHeap.nameLiteral "paused") (JsHeap.bool false) |> ignore
            JsHeap.set thisArg (JsHeap.nameLiteral "ended") (JsHeap.bool false) |> ignore
            if JsHeap.stringLength sourceText = 0L then
                JsHeap.set thisArg (JsHeap.nameLiteral "networkState") (JsHeap.int 0L) |> ignore
                JsHeap.defineOwnData thisArg (JsHeap.nameLiteral "readyState") (JsHeap.int 0L) |> ignore
                dispatchSimpleEvent thisArg (JsHeap.stringLiteral "play") |> ignore
            elif isMediaSource linkedMediaSource then
                JsHeap.set thisArg (JsHeap.nameLiteral "networkState") (JsHeap.int 2L) |> ignore
                JsHeap.defineOwnData thisArg (JsHeap.nameLiteral "readyState") (JsHeap.int 0L) |> ignore
                dispatchSimpleEvent thisArg (JsHeap.stringLiteral "play") |> ignore
            else
                JsHeap.defineOwnData thisArg (JsHeap.nameLiteral "readyState") (JsHeap.int 4L) |> ignore
                JsHeap.set thisArg (JsHeap.nameLiteral "networkState") (JsHeap.int 1L) |> ignore
                dispatchSimpleEvent thisArg (JsHeap.stringLiteral "play") |> ignore
                dispatchSimpleEvent thisArg (JsHeap.stringLiteral "playing") |> ignore
            resolvedPromise (JsHeap.undefined())

        and mediaElementPause (thisArg: JsHeap.Value) =
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.mediaPendingPlay (JsHeap.bool false) |> ignore
            HostDom.mediaPause (handleOf thisArg) |> ignore
            JsHeap.set thisArg (JsHeap.nameLiteral "networkState") (JsHeap.int 1L) |> ignore
            JsHeap.set thisArg (JsHeap.nameLiteral "paused") (JsHeap.bool true) |> ignore
            dispatchSimpleEvent thisArg (JsHeap.stringLiteral "pause")

        and mediaElementCanPlayType (_thisArg: JsHeap.Value) (mediaType: JsHeap.Value) =
            if mediaTypeSupportScore true mediaType > 0L then
                JsHeap.stringLiteral "maybe"
            else
                JsHeap.stringLiteral ""

        and mediaElementGetVideoPlaybackQuality (_thisArg: JsHeap.Value) =
            JsObjectDef.defineDefault<VideoPlaybackQualityBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "creationTime") (JsHeap.int (HostTimer.nowMs()))
                JsObjectDef.data (JsHeap.nameLiteral "totalVideoFrames") (JsHeap.int 0L)
                JsObjectDef.data (JsHeap.nameLiteral "droppedVideoFrames") (JsHeap.int 0L)
                JsObjectDef.data (JsHeap.nameLiteral "corruptedVideoFrames") (JsHeap.int 0L)
                JsObjectDef.data (JsHeap.nameLiteral "displayCompositedVideoFrames") (JsHeap.int 0L)
            ]
            |> JsObjectDef.value

        and mediaElementWebkitShowPlaybackTargetPicker (_thisArg: JsHeap.Value) =
            JsHeap.bool false

        and mediaElementWebkitSetPresentationMode (thisArg: JsHeap.Value) (mode: JsHeap.Value) =
            JsHeap.set thisArg (JsHeap.nameLiteral "webkitPresentationMode") (JsHeap.toString mode) |> ignore
            JsHeap.undefined()

        and defineMediaElementConstants (target: JsHeap.Value) =
            if usable target then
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

        and stringIndexOfCharFrom (text: JsHeap.Value) (code: int64) (start: int64) =
            let len = JsHeap.stringLength text
            let mutable i = if start < 0L then 0L else start
            let mutable found = -1L
            while i < len && found < 0L do
                if JsHeap.stringCharCodeAt text i = code then
                    found <- i
                i <- i + 1L
            found

        and stringLastIndexOfCharUntil (text: JsHeap.Value) (code: int64) (finish: int64) =
            let len = JsHeap.stringLength text
            let mutable i = (if finish > len then len else finish) - 1L
            let mutable found = -1L
            while i >= 0L && found < 0L do
                if JsHeap.stringCharCodeAt text i = code then
                    found <- i
                i <- i - 1L
            found

        and stringIndexOfCharUntil (text: JsHeap.Value) (code: int64) (start: int64) (finish: int64) =
            let len = JsHeap.stringLength text
            let stop = if finish > len then len else finish
            let mutable i = if start < 0L then 0L else start
            let mutable found = -1L
            while i < stop && found < 0L do
                if JsHeap.stringCharCodeAt text i = code then
                    found <- i
                i <- i + 1L
            found

        and urlHexValue (code: int64) =
            if code >= 48L && code <= 57L then code - 48L
            elif code >= 65L && code <= 70L then code - 55L
            elif code >= 97L && code <= 102L then code - 87L
            else -1L

        and urlHexDigit (value: int64) =
            let n = value % 16L
            if n < 10L then
                JsHeap.stringFromCodeUnit (48L + n)
            else
                JsHeap.stringFromCodeUnit (55L + n)

        and urlQueryDecode (value: JsHeap.Value) =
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

        and urlQueryEncode (value: JsHeap.Value) =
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
                    || code = 45L
                    || code = 46L
                    || code = 95L
                    || code = 42L
                if code = 32L then
                    out <- JsHeap.concat out (JsHeap.stringLiteral "+")
                elif safe then
                    out <- JsHeap.concat out (JsHeap.stringFromCodeUnit code)
                else
                    let byte = code &&& 255L
                    out <-
                        JsHeap.concat
                            out
                            (JsHeap.concat
                                (JsHeap.concat (JsHeap.stringLiteral "%") (urlHexDigit (byte / 16L)))
                                (urlHexDigit byte))
                i <- i + 1L
            out

        and urlSearchParamsPair (name: JsHeap.Value) (value: JsHeap.Value) =
            let pair = JsHeap.newArray 0L
            JsHeap.arrayPush pair (JsHeap.toString name) |> ignore
            JsHeap.arrayPush pair (JsHeap.toString value) |> ignore
            pair

        and urlSearchParamsEntries (thisArg: JsHeap.Value) =
            let entries = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.urlSearchParamsEntries
            if JsHeap.kind entries = JsHeap.ValueKind.array then
                entries
            else
                let created = JsHeap.newArray 0L
                JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.urlSearchParamsEntries created |> ignore
                created

        and urlSearchParamsSetEntries (thisArg: JsHeap.Value) (entries: JsHeap.Value) =
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.urlSearchParamsEntries entries |> ignore
            JsHeap.set thisArg (JsHeap.nameLiteral "size") (JsHeap.int (JsHeap.arrayLength entries)) |> ignore
            urlSearchParamsSyncOwner thisArg |> ignore
            entries

        and urlSearchParamsAppendText (thisArg: JsHeap.Value) (name: JsHeap.Value) (value: JsHeap.Value) =
            let entries = urlSearchParamsEntries thisArg
            JsHeap.arrayPush entries (urlSearchParamsPair name value) |> ignore
            JsHeap.set thisArg (JsHeap.nameLiteral "size") (JsHeap.int (JsHeap.arrayLength entries)) |> ignore
            urlSearchParamsSyncOwner thisArg |> ignore
            JsHeap.undefined()

        and urlSearchParamsParseString (thisArg: JsHeap.Value) (init: JsHeap.Value) =
            let raw = JsHeap.toString init
            let len = JsHeap.stringLength raw
            let mutable pos =
                if len > 0L && JsHeap.stringCharCodeAt raw 0L = 63L then 1L else 0L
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

        and urlSearchParamsInit (thisArg: JsHeap.Value) (init: JsHeap.Value) =
            urlSearchParamsSetEntries thisArg (JsHeap.newArray 0L) |> ignore
            if usable init then
                urlSearchParamsParseString thisArg init |> ignore
            JsHeap.set thisArg (JsHeap.nameLiteral "size") (JsHeap.int (JsHeap.arrayLength (urlSearchParamsEntries thisArg))) |> ignore
            thisArg

        and urlSearchParamsCtor (thisArg: JsHeap.Value) (init: JsHeap.Value) =
            let self = constructorTarget thisArg (JsHeap.nameLiteral "URLSearchParams")
            JsObjectDef.ofValue<URLSearchParamsBrand> self
            |> JsObjectDef.value
            |> ignore
            urlSearchParamsInit self init

        and urlSearchParamsGet (thisArg: JsHeap.Value) (nameValue: JsHeap.Value) =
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

        and urlSearchParamsGetAll (thisArg: JsHeap.Value) (nameValue: JsHeap.Value) =
            let name = JsHeap.toString nameValue
            let entries = urlSearchParamsEntries thisArg
            let len = JsHeap.arrayLength entries
            let result = JsHeap.newArray 0L
            let mutable i = 0L
            while i < len do
                let pair = JsHeap.arrayGetIndex entries i
                if urlStringEquals (JsHeap.arrayGetIndex pair 0L) name then
                    JsHeap.arrayPush result (JsHeap.arrayGetIndex pair 1L) |> ignore
                i <- i + 1L
            result

        and urlSearchParamsHas (thisArg: JsHeap.Value) (nameValue: JsHeap.Value) =
            JsHeap.bool (urlSearchParamsGet thisArg nameValue <> JsHeap.null_())

        and urlSearchParamsSet (thisArg: JsHeap.Value) (nameValue: JsHeap.Value) (value: JsHeap.Value) =
            let name = JsHeap.toString nameValue
            let valueText = JsHeap.toString value
            let entries = urlSearchParamsEntries thisArg
            let next = JsHeap.newArray 0L
            let len = JsHeap.arrayLength entries
            let mutable i = 0L
            let mutable replaced = false
            while i < len do
                let pair = JsHeap.arrayGetIndex entries i
                if urlStringEquals (JsHeap.arrayGetIndex pair 0L) name then
                    if not replaced then
                        JsHeap.arrayPush next (urlSearchParamsPair name valueText) |> ignore
                        replaced <- true
                else
                    JsHeap.arrayPush next pair |> ignore
                i <- i + 1L
            if not replaced then
                JsHeap.arrayPush next (urlSearchParamsPair name valueText) |> ignore
            urlSearchParamsSetEntries thisArg next |> ignore
            JsHeap.undefined()

        and urlSearchParamsAppend (thisArg: JsHeap.Value) (nameValue: JsHeap.Value) (value: JsHeap.Value) =
            urlSearchParamsAppendText thisArg (JsHeap.toString nameValue) (JsHeap.toString value)

        and urlSearchParamsDelete (thisArg: JsHeap.Value) (nameValue: JsHeap.Value) =
            let name = JsHeap.toString nameValue
            let entries = urlSearchParamsEntries thisArg
            let next = JsHeap.newArray 0L
            let len = JsHeap.arrayLength entries
            let mutable i = 0L
            while i < len do
                let pair = JsHeap.arrayGetIndex entries i
                if not (urlStringEquals (JsHeap.arrayGetIndex pair 0L) name) then
                    JsHeap.arrayPush next pair |> ignore
                i <- i + 1L
            urlSearchParamsSetEntries thisArg next |> ignore
            JsHeap.undefined()

        and urlSearchParamsForEach (thisArg: JsHeap.Value) (callback: JsHeap.Value) (thisValue: JsHeap.Value) =
            if JsHeap.kind callback = JsHeap.ValueKind.function_ then
                let entries = urlSearchParamsEntries thisArg
                let len = JsHeap.arrayLength entries
                let callbackThis = if usable thisValue then thisValue else JsHeap.undefined()
                let mutable i = 0L
                while i < len do
                    let pair = JsHeap.arrayGetIndex entries i
                    JsHeap.call3 callback callbackThis (JsHeap.arrayGetIndex pair 1L) (JsHeap.arrayGetIndex pair 0L) thisArg |> ignore
                    i <- i + 1L
            JsHeap.undefined()

        and urlSearchParamsEntriesMethod (thisArg: JsHeap.Value) =
            let entries = urlSearchParamsEntries thisArg
            let result = JsHeap.newArray 0L
            let len = JsHeap.arrayLength entries
            let mutable i = 0L
            while i < len do
                let pair = JsHeap.arrayGetIndex entries i
                JsHeap.arrayPush result (urlSearchParamsPair (JsHeap.arrayGetIndex pair 0L) (JsHeap.arrayGetIndex pair 1L)) |> ignore
                i <- i + 1L
            result

        and urlSearchParamsKeys (thisArg: JsHeap.Value) =
            let entries = urlSearchParamsEntries thisArg
            let result = JsHeap.newArray 0L
            let len = JsHeap.arrayLength entries
            let mutable i = 0L
            while i < len do
                JsHeap.arrayPush result (JsHeap.arrayGetIndex (JsHeap.arrayGetIndex entries i) 0L) |> ignore
                i <- i + 1L
            result

        and urlSearchParamsValues (thisArg: JsHeap.Value) =
            let entries = urlSearchParamsEntries thisArg
            let result = JsHeap.newArray 0L
            let len = JsHeap.arrayLength entries
            let mutable i = 0L
            while i < len do
                JsHeap.arrayPush result (JsHeap.arrayGetIndex (JsHeap.arrayGetIndex entries i) 1L) |> ignore
                i <- i + 1L
            result

        and urlSearchParamsToString (thisArg: JsHeap.Value) =
            let entries = urlSearchParamsEntries thisArg
            let len = JsHeap.arrayLength entries
            let mutable out = JsHeap.stringLiteral ""
            let mutable i = 0L
            while i < len do
                let pair = JsHeap.arrayGetIndex entries i
                if i > 0L then
                    out <- JsHeap.concat out (JsHeap.stringLiteral "&")
                out <-
                    JsHeap.concat
                        out
                        (JsHeap.concat
                            (JsHeap.concat (urlQueryEncode (JsHeap.arrayGetIndex pair 0L)) (JsHeap.stringLiteral "="))
                            (urlQueryEncode (JsHeap.arrayGetIndex pair 1L)))
                i <- i + 1L
            out

        and urlStringCompare (left: JsHeap.Value) (right: JsHeap.Value) =
            let a = JsHeap.toString left
            let b = JsHeap.toString right
            let alen = JsHeap.stringLength a
            let blen = JsHeap.stringLength b
            let minLen = if alen < blen then alen else blen
            let mutable i = 0L
            let mutable result = 0L
            while i < minLen && result = 0L do
                let ac = JsHeap.stringCharCodeAt a i
                let bc = JsHeap.stringCharCodeAt b i
                if ac < bc then result <- -1L
                elif ac > bc then result <- 1L
                i <- i + 1L
            if result <> 0L then result
            elif alen < blen then -1L
            elif alen > blen then 1L
            else 0L

        and urlStringEquals (left: JsHeap.Value) (right: JsHeap.Value) =
            urlStringCompare left right = 0L

        and urlSearchParamsSort (thisArg: JsHeap.Value) =
            let entries = urlSearchParamsEntries thisArg
            let len = JsHeap.arrayLength entries
            let mutable i = 0L
            while i < len do
                let mutable j = 0L
                while j + 1L < len - i do
                    let left = JsHeap.arrayGetIndex entries j
                    let right = JsHeap.arrayGetIndex entries (j + 1L)
                    if urlStringCompare (JsHeap.arrayGetIndex left 0L) (JsHeap.arrayGetIndex right 0L) > 0L then
                        JsHeap.arraySet entries j right |> ignore
                        JsHeap.arraySet entries (j + 1L) left |> ignore
                    j <- j + 1L
                i <- i + 1L
            urlSearchParamsSyncOwner thisArg |> ignore
            JsHeap.undefined()

        and formDataPair (name: JsHeap.Value) (value: JsHeap.Value) =
            let pair = JsHeap.newArray 0L
            JsHeap.arrayPush pair (JsHeap.toString name) |> ignore
            JsHeap.arrayPush pair (JsHeap.toString value) |> ignore
            pair

        and formDataEntries (thisArg: JsHeap.Value) =
            let entries = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.formDataEntries
            if JsHeap.kind entries = JsHeap.ValueKind.array then
                entries
            else
                let created = JsHeap.newArray 0L
                JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.formDataEntries created |> ignore
                created

        and formDataSetEntries (thisArg: JsHeap.Value) (entries: JsHeap.Value) =
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.formDataEntries entries |> ignore
            entries

        and formDataAppendText (thisArg: JsHeap.Value) (name: JsHeap.Value) (value: JsHeap.Value) =
            JsHeap.arrayPush (formDataEntries thisArg) (formDataPair name value) |> ignore
            JsHeap.undefined()

        and hostAttributeText (handle: HostDom.NodeHandle) (attrName: JsHeap.Value) =
            if HostDom.hasAttribute handle (textChain attrName) <> 0L then
                textFromChainAndRelease (HostDom.getAttributeChain handle (textChain attrName))
            else
                JsHeap.stringLiteral ""

        and hostHasAttribute (handle: HostDom.NodeHandle) (attrName: JsHeap.Value) =
            HostDom.hasAttribute handle (textChain attrName) <> 0L

        and formDataControlValue (handle: HostDom.NodeHandle) (isCheckedControl: bool) =
            if hostHasAttribute handle (JsHeap.stringLiteral "value") then
                hostAttributeText handle (JsHeap.stringLiteral "value")
            elif isCheckedControl then
                JsHeap.stringLiteral "on"
            else
                JsHeap.stringLiteral ""

        and formDataAppendControlHandle (entries: JsHeap.Value) (handle: HostDom.NodeHandle) =
            let tag = lowerText (textFromChainAndRelease (HostDom.tagNameChain handle))
            let isInput = stringValueEquals tag (JsHeap.stringLiteral "input")
            let isSelect = stringValueEquals tag (JsHeap.stringLiteral "select")
            let isTextarea = stringValueEquals tag (JsHeap.stringLiteral "textarea")
            let isButton = stringValueEquals tag (JsHeap.stringLiteral "button")
            let name = hostAttributeText handle (JsHeap.stringLiteral "name")
            if (isInput || isSelect || isTextarea || isButton)
               && JsHeap.stringLength name > 0L
               && not (hostHasAttribute handle (JsHeap.stringLiteral "disabled")) then
                let typ = lowerText (hostAttributeText handle (JsHeap.stringLiteral "type"))
                let isCheckbox = isInput && stringValueEquals typ (JsHeap.stringLiteral "checkbox")
                let isRadio = isInput && stringValueEquals typ (JsHeap.stringLiteral "radio")
                if isCheckbox || isRadio then
                    if hostHasAttribute handle (JsHeap.stringLiteral "checked") then
                        JsHeap.arrayPush entries (formDataPair name (formDataControlValue handle true)) |> ignore
                else
                    JsHeap.arrayPush entries (formDataPair name (formDataControlValue handle false)) |> ignore
            entries

        and formDataAppendControlsInSubtree (entries: JsHeap.Value) (rootHandle: HostDom.NodeHandle) =
            let mutable child = HostDom.firstChild rootHandle
            while HostDom.id child > 0L do
                if cachedNodeTypeOfHandle child = 1L then
                    formDataAppendControlHandle entries child |> ignore
                    formDataAppendControlsInSubtree entries child |> ignore
                child <- HostDom.nextSibling child
            entries

        and formDataInitFromForm (thisArg: JsHeap.Value) (form: JsHeap.Value) =
            let rootHandle = handleOf form
            if HostDom.id rootHandle > 0L then
                let entries = formDataEntries thisArg
                formDataAppendControlsInSubtree entries rootHandle |> ignore
            thisArg

        and formDataInit (thisArg: JsHeap.Value) (init: JsHeap.Value) =
            formDataSetEntries thisArg (JsHeap.newArray 0L) |> ignore
            if usable init then
                formDataInitFromForm thisArg init |> ignore
            thisArg

        and formDataCtor (thisArg: JsHeap.Value) (init: JsHeap.Value) =
            let self = constructorTarget thisArg (JsHeap.nameLiteral "FormData")
            JsObjectDef.ofValue<FormDataBrand> self
            |> JsObjectDef.value
            |> ignore
            formDataInit self init

        and formDataAppend (thisArg: JsHeap.Value) (nameValue: JsHeap.Value) (value: JsHeap.Value) =
            formDataAppendText thisArg (JsHeap.toString nameValue) (JsHeap.toString value)

        and formDataDelete (thisArg: JsHeap.Value) (nameValue: JsHeap.Value) =
            let name = JsHeap.toString nameValue
            let entries = formDataEntries thisArg
            let next = JsHeap.newArray 0L
            let len = JsHeap.arrayLength entries
            let mutable i = 0L
            while i < len do
                let pair = JsHeap.arrayGetIndex entries i
                if not (urlStringEquals (JsHeap.arrayGetIndex pair 0L) name) then
                    JsHeap.arrayPush next pair |> ignore
                i <- i + 1L
            formDataSetEntries thisArg next |> ignore
            JsHeap.undefined()

        and formDataGet (thisArg: JsHeap.Value) (nameValue: JsHeap.Value) =
            let name = JsHeap.toString nameValue
            let entries = formDataEntries thisArg
            let len = JsHeap.arrayLength entries
            let mutable i = 0L
            let mutable found = JsHeap.null_()
            while i < len && found = JsHeap.null_() do
                let pair = JsHeap.arrayGetIndex entries i
                if urlStringEquals (JsHeap.arrayGetIndex pair 0L) name then
                    found <- JsHeap.arrayGetIndex pair 1L
                i <- i + 1L
            found

        and formDataGetAll (thisArg: JsHeap.Value) (nameValue: JsHeap.Value) =
            let name = JsHeap.toString nameValue
            let entries = formDataEntries thisArg
            let result = JsHeap.newArray 0L
            let len = JsHeap.arrayLength entries
            let mutable i = 0L
            while i < len do
                let pair = JsHeap.arrayGetIndex entries i
                if urlStringEquals (JsHeap.arrayGetIndex pair 0L) name then
                    JsHeap.arrayPush result (JsHeap.arrayGetIndex pair 1L) |> ignore
                i <- i + 1L
            result

        and formDataHas (thisArg: JsHeap.Value) (nameValue: JsHeap.Value) =
            JsHeap.bool (formDataGet thisArg nameValue <> JsHeap.null_())

        and formDataSet (thisArg: JsHeap.Value) (nameValue: JsHeap.Value) (value: JsHeap.Value) =
            let name = JsHeap.toString nameValue
            let entries = formDataEntries thisArg
            let next = JsHeap.newArray 0L
            let len = JsHeap.arrayLength entries
            let mutable i = 0L
            while i < len do
                let pair = JsHeap.arrayGetIndex entries i
                if not (urlStringEquals (JsHeap.arrayGetIndex pair 0L) name) then
                    JsHeap.arrayPush next pair |> ignore
                i <- i + 1L
            JsHeap.arrayPush next (formDataPair name (JsHeap.toString value)) |> ignore
            formDataSetEntries thisArg next |> ignore
            JsHeap.undefined()

        and formDataEntriesMethod (thisArg: JsHeap.Value) =
            let entries = formDataEntries thisArg
            let result = JsHeap.newArray 0L
            let len = JsHeap.arrayLength entries
            let mutable i = 0L
            while i < len do
                let pair = JsHeap.arrayGetIndex entries i
                JsHeap.arrayPush result (formDataPair (JsHeap.arrayGetIndex pair 0L) (JsHeap.arrayGetIndex pair 1L)) |> ignore
                i <- i + 1L
            result

        and formDataKeys (thisArg: JsHeap.Value) =
            let entries = formDataEntries thisArg
            let result = JsHeap.newArray 0L
            let len = JsHeap.arrayLength entries
            let mutable i = 0L
            while i < len do
                JsHeap.arrayPush result (JsHeap.arrayGetIndex (JsHeap.arrayGetIndex entries i) 0L) |> ignore
                i <- i + 1L
            result

        and formDataValues (thisArg: JsHeap.Value) =
            let entries = formDataEntries thisArg
            let result = JsHeap.newArray 0L
            let len = JsHeap.arrayLength entries
            let mutable i = 0L
            while i < len do
                JsHeap.arrayPush result (JsHeap.arrayGetIndex (JsHeap.arrayGetIndex entries i) 1L) |> ignore
                i <- i + 1L
            result

        and formDataForEach (thisArg: JsHeap.Value) (callback: JsHeap.Value) (thisValue: JsHeap.Value) =
            if isFunction callback then
                let entries = formDataEntries thisArg
                let callbackThis = if usable thisValue then thisValue else JsHeap.undefined()
                let len = JsHeap.arrayLength entries
                let mutable i = 0L
                while i < len do
                    let pair = JsHeap.arrayGetIndex entries i
                    JsHeap.call3 callback callbackThis (JsHeap.arrayGetIndex pair 1L) (JsHeap.arrayGetIndex pair 0L) thisArg |> ignore
                    i <- i + 1L
            JsHeap.undefined()

        and formDataToString (thisArg: JsHeap.Value) =
            let entries = formDataEntries thisArg
            let len = JsHeap.arrayLength entries
            let mutable out = JsHeap.stringLiteral ""
            let mutable i = 0L
            while i < len do
                let pair = JsHeap.arrayGetIndex entries i
                if i > 0L then
                    out <- JsHeap.concat out (JsHeap.stringLiteral "&")
                out <-
                    JsHeap.concat
                        out
                        (JsHeap.concat
                            (JsHeap.concat (urlQueryEncode (JsHeap.arrayGetIndex pair 0L)) (JsHeap.stringLiteral "="))
                            (urlQueryEncode (JsHeap.arrayGetIndex pair 1L)))
                i <- i + 1L
            out

        and urlFirstPathQueryHashFrom (text: JsHeap.Value) (start: int64) =
            let len = JsHeap.stringLength text
            let mutable i = if start < 0L then 0L else start
            let mutable found = len
            while i < len && found = len do
                let code = JsHeap.stringCharCodeAt text i
                if code = 47L || code = 63L || code = 35L then
                    found <- i
                i <- i + 1L
            found

        and urlFirstQueryHashFrom (text: JsHeap.Value) (start: int64) =
            let len = JsHeap.stringLength text
            let mutable i = if start < 0L then 0L else start
            let mutable found = len
            while i < len && found = len do
                let code = JsHeap.stringCharCodeAt text i
                if code = 63L || code = 35L then
                    found <- i
                i <- i + 1L
            found

        and urlMinPositiveOrLen (a: int64) (b: int64) (len: int64) =
            let aa = if a >= 0L then a else len
            let bb = if b >= 0L then b else len
            if aa < bb then aa else bb

        and urlProtocolOfHref (href: JsHeap.Value) =
            let colon = stringIndexOfCharFrom href 58L 0L
            if colon > 0L then
                JsHeap.stringSlice href 0L (colon + 1L)
            else
                JsHeap.stringLiteral ""

        and urlOriginFromParts (protocol: JsHeap.Value) (host: JsHeap.Value) =
            if JsHeap.stringLength protocol > 0L && JsHeap.stringLength host > 0L then
                JsHeap.concat (JsHeap.concat protocol (JsHeap.stringLiteral "//")) host
            else
                JsHeap.stringLiteral ""

        and urlHrefFromParts (thisArg: JsHeap.Value) =
            let stored = JsHeap.toString (JsHeap.get thisArg (JsHeap.nameLiteral "href"))
            let protocol = JsHeap.toString (JsHeap.get thisArg (JsHeap.nameLiteral "protocol"))
            let host = JsHeap.toString (JsHeap.get thisArg (JsHeap.nameLiteral "host"))
            let pathname = JsHeap.toString (JsHeap.get thisArg (JsHeap.nameLiteral "pathname"))
            let hash = JsHeap.toString (JsHeap.get thisArg (JsHeap.nameLiteral "hash"))
            let searchParams = JsHeap.get thisArg (JsHeap.nameLiteral "searchParams")
            let paramsText =
                if isObjectLike searchParams then
                    urlSearchParamsToString searchParams
                else
                    JsHeap.stringLiteral ""
            let search =
                if JsHeap.stringLength paramsText > 0L then
                    JsHeap.concat (JsHeap.stringLiteral "?") paramsText
                else
                    JsHeap.toString (JsHeap.get thisArg (JsHeap.nameLiteral "search"))
            if JsHeap.stringLength protocol > 0L && JsHeap.stringLength host > 0L then
                JsHeap.concat
                    (JsHeap.concat (JsHeap.concat (JsHeap.concat protocol (JsHeap.stringLiteral "//")) host) pathname)
                    (JsHeap.concat search hash)
            elif stringValueStartsWith stored (JsHeap.stringLiteral "blob:")
                 || stringValueStartsWith stored (JsHeap.stringLiteral "data:")
                 || stringValueStartsWith stored (JsHeap.stringLiteral "about:") then
                stored
            else
                JsHeap.concat (JsHeap.concat protocol pathname) (JsHeap.concat search hash)

        and urlUpdateHrefFromParts (thisArg: JsHeap.Value) =
            let href = urlHrefFromParts thisArg
            JsHeap.defineOwnData thisArg (JsHeap.nameLiteral "href") href |> ignore
            href

        and urlSearchParamsSyncOwner (thisArg: JsHeap.Value) =
            let owner = JsHeap.get thisArg (JsHeap.nameLiteral "__urlOwner")
            if isObjectLike owner then
                let paramText = urlSearchParamsToString thisArg
                let search =
                    if JsHeap.stringLength paramText > 0L then
                        JsHeap.concat (JsHeap.stringLiteral "?") paramText
                    else
                        JsHeap.stringLiteral ""
                JsHeap.defineOwnData owner (JsHeap.nameLiteral "search") search |> ignore
                urlUpdateHrefFromParts owner |> ignore
            JsHeap.undefined()

        and urlResolveInput (rawValue: JsHeap.Value) (baseValue: JsHeap.Value) =
            let raw = domStringValue rawValue
            if JsHeap.stringLength raw = 0L
               || stringValueStartsWith raw (JsHeap.stringLiteral "http://")
               || stringValueStartsWith raw (JsHeap.stringLiteral "https://")
               || stringValueStartsWith raw (JsHeap.stringLiteral "file://")
               || stringValueStartsWith raw (JsHeap.stringLiteral "blob:")
               || stringValueStartsWith raw (JsHeap.stringLiteral "data:")
               || stringValueStartsWith raw (JsHeap.stringLiteral "about:") then
                raw
            else
                let baseHref =
                    if usable baseValue then
                        urlResolveInput baseValue (JsHeap.undefined())
                    else
                        locationComponent 1L
                let baseProtocol = urlProtocolOfHref baseHref
                let baseOrigin =
                    let parsedBase = JsHeap.newObject()
                    urlInitObject parsedBase baseHref |> ignore
                    JsHeap.get parsedBase (JsHeap.nameLiteral "origin")
                if stringValueStartsWith raw (JsHeap.stringLiteral "//") then
                    JsHeap.concat baseProtocol raw
                elif stringValueStartsWith raw (JsHeap.stringLiteral "/") then
                    JsHeap.concat baseOrigin raw
                else
                    let hrefLen = JsHeap.stringLength baseHref
                    let queryStart = stringIndexOfCharFrom baseHref 63L 0L
                    let hashStart = stringIndexOfCharFrom baseHref 35L 0L
                    let pathEnd = urlMinPositiveOrLen queryStart hashStart hrefLen
                    let slash = stringLastIndexOfCharUntil baseHref 47L pathEnd
                    let baseText =
                        if slash >= 0L then
                            JsHeap.stringSlice baseHref 0L (slash + 1L)
                        elif JsHeap.stringLength baseOrigin > 0L then
                            JsHeap.concat baseOrigin (JsHeap.stringLiteral "/")
                        else
                            JsHeap.stringLiteral ""
                    JsHeap.concat baseText raw

        and urlInitObject (self: JsHeap.Value) (href: JsHeap.Value) =
            let hrefLen = JsHeap.stringLength href
            let protocolEnd = stringIndexOfCharFrom href 58L 0L
            let hasSlashedAuthority =
                protocolEnd >= 0L
                && protocolEnd + 2L < hrefLen
                && JsHeap.stringCharCodeAt href (protocolEnd + 1L) = 47L
                && JsHeap.stringCharCodeAt href (protocolEnd + 2L) = 47L
            let protocol =
                if protocolEnd > 0L then
                    JsHeap.stringSlice href 0L (protocolEnd + 1L)
                else
                    JsHeap.stringLiteral ""
            let authorityStart =
                if hasSlashedAuthority then
                    protocolEnd + 3L
                elif stringValueStartsWith href (JsHeap.stringLiteral "//") then
                    2L
                else
                    -1L
            let pathStart =
                if authorityStart >= 0L then
                    urlFirstPathQueryHashFrom href authorityStart
                elif protocolEnd >= 0L then
                    protocolEnd + 1L
                else
                    0L
            let authority =
                if authorityStart >= 0L then
                    JsHeap.stringSlice href authorityStart (pathStart - authorityStart)
                else
                    JsHeap.stringLiteral ""
            let authorityLen = JsHeap.stringLength authority
            let userAt = stringLastIndexOfCharUntil authority 64L authorityLen
            let hostPortStart = if userAt >= 0L then userAt + 1L else 0L
            let host =
                if hostPortStart > 0L then
                    JsHeap.stringSlice authority hostPortStart (authorityLen - hostPortStart)
                else
                    authority
            let hostLen = JsHeap.stringLength host
            let colon = stringLastIndexOfCharUntil host 58L hostLen
            let bracket = stringLastIndexOfCharUntil host 93L hostLen
            let hasPort = colon > 0L && colon > bracket
            let hostname =
                if hasPort then
                    JsHeap.stringSlice host 0L colon
                else
                    host
            let port =
                if hasPort && colon + 1L < hostLen then
                    JsHeap.stringSlice host (colon + 1L) (hostLen - colon - 1L)
                else
                    JsHeap.stringLiteral ""
            let queryStart = stringIndexOfCharFrom href 63L pathStart
            let hashStart = stringIndexOfCharFrom href 35L pathStart
            let pathEnd = urlMinPositiveOrLen queryStart hashStart hrefLen
            let rawPath =
                if pathEnd > pathStart then
                    JsHeap.stringSlice href pathStart (pathEnd - pathStart)
                else
                    JsHeap.stringLiteral ""
            let pathname =
                if authorityStart >= 0L && JsHeap.stringLength rawPath = 0L then
                    JsHeap.stringLiteral "/"
                else
                    rawPath
            let hash =
                if hashStart >= 0L then
                    JsHeap.stringSlice href hashStart (hrefLen - hashStart)
                else
                    JsHeap.stringLiteral ""
            let searchEnd = if hashStart >= 0L then hashStart else hrefLen
            let search =
                if queryStart >= 0L && queryStart < searchEnd then
                    JsHeap.stringSlice href queryStart (searchEnd - queryStart)
                else
                    JsHeap.stringLiteral ""
            let searchParams = JsHeap.newObjectWithPrototype (prototypeForGlobal (JsHeap.nameLiteral "URLSearchParams"))
            urlSearchParamsInit searchParams search |> ignore
            JsHeap.defineOwnData searchParams (JsHeap.nameLiteral "__urlOwner") self |> ignore
            JsHeap.setOwnPropertyFlagsByValue searchParams (JsHeap.stringLiteral "__urlOwner") 5L |> ignore
            JsObjectDef.ofValue<URLBrand> self
            |> JsObjectDef.defineData (JsHeap.nameLiteral "href") href
            |> JsObjectDef.defineData (JsHeap.nameLiteral "protocol") protocol
            |> JsObjectDef.defineData (JsHeap.nameLiteral "host") host
            |> JsObjectDef.defineData (JsHeap.nameLiteral "hostname") hostname
            |> JsObjectDef.defineData (JsHeap.nameLiteral "port") port
            |> JsObjectDef.defineData (JsHeap.nameLiteral "pathname") pathname
            |> JsObjectDef.defineData (JsHeap.nameLiteral "search") search
            |> JsObjectDef.defineData (JsHeap.nameLiteral "searchParams") searchParams
            |> JsObjectDef.defineData (JsHeap.nameLiteral "hash") hash
            |> JsObjectDef.defineData (JsHeap.nameLiteral "origin") (urlOriginFromParts protocol host)
            |> JsObjectDef.value
            |> ignore
            urlUpdateHrefFromParts self |> ignore
            self

        and urlCtor (thisArg: JsHeap.Value) (urlValue: JsHeap.Value) (baseValue: JsHeap.Value) =
            let self = constructorTarget thisArg (JsHeap.nameLiteral "URL")
            urlInitObject self (urlResolveInput urlValue baseValue)

        and urlToString (thisArg: JsHeap.Value) =
            urlUpdateHrefFromParts thisArg

        and urlCreateObjectURL (_thisArg: JsHeap.Value) (objectValue: JsHeap.Value) =
            let current = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.objectUrlNext
            let nextId =
                if JsHeap.kind current = JsHeap.ValueKind.number then
                    let raw = JsHeap.intValue current
                    if raw > 0L then raw else 1L
                else
                    1L
            JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.objectUrlNext (JsHeap.int (nextId + 1L)) |> ignore
            let url = JsHeap.concat (JsHeap.stringLiteral "blob:null/") (JsHeap.toString (JsHeap.int nextId))
            JsHeap.setByValue (objectUrlRegistry()) url objectValue |> ignore
            url

        and urlRevokeObjectURL (_thisArg: JsHeap.Value) (urlValue: JsHeap.Value) =
            JsHeap.setByValue (objectUrlRegistry()) (JsHeap.toString urlValue) (JsHeap.undefined()) |> ignore
            JsHeap.undefined()

        and domParserCtor (thisArg: JsHeap.Value) =
            constructorTarget thisArg (JsHeap.nameLiteral "DOMParser")
            |> JsObjectDef.ofValue<DOMParserBrand>
            |> JsObjectDef.value

        and xmlSerializerCtor (thisArg: JsHeap.Value) =
            constructorTarget thisArg (JsHeap.nameLiteral "XMLSerializer")
            |> JsObjectDef.ofValue<XMLSerializerBrand>
            |> JsObjectDef.value

        and parsedDocumentRootHandle (thisArg: JsHeap.Value) =
            handleOf (JsHeap.get thisArg (JsHeap.nameLiteral "documentElement"))

        and parsedDocumentQuerySelector (thisArg: JsHeap.Value) (selector: JsHeap.Value) =
            objectForAnyHandle (HostDom.querySelector (parsedDocumentRootHandle thisArg) (textChain selector))

        and parsedDocumentQuerySelectorAll (thisArg: JsHeap.Value) (selector: JsHeap.Value) =
            querySelectorAllArray (parsedDocumentRootHandle thisArg) selector

        and parsedDocumentGetElementById (thisArg: JsHeap.Value) (id: JsHeap.Value) =
            objectForAnyHandle (HostDom.querySelector (parsedDocumentRootHandle thisArg) (textChain (JsHeap.concat (JsHeap.stringLiteral "#") (JsHeap.toString id))))

        and parsedDocumentGetElementsByTagName (thisArg: JsHeap.Value) (tagName: JsHeap.Value) =
            tagNameArray (parsedDocumentRootHandle thisArg) tagName

        and parsedDocumentGetElementsByClassName (thisArg: JsHeap.Value) (className: JsHeap.Value) =
            classNameArray (parsedDocumentRootHandle thisArg) className

        and parsedDocumentCreateElement (_thisArg: JsHeap.Value) (name: JsHeap.Value) =
            documentCreateElement (documentObject()) name

        and parsedDocumentCreateElementNS (_thisArg: JsHeap.Value) (namespaceUri: JsHeap.Value) (name: JsHeap.Value) =
            documentCreateElementNS (documentObject()) namespaceUri name

        and parsedDocumentCreateTextNode (_thisArg: JsHeap.Value) (text: JsHeap.Value) =
            documentCreateTextNode (documentObject()) text

        and parsedDocumentCreateDocumentFragment (_thisArg: JsHeap.Value) =
            documentCreateDocumentFragment (documentObject())

        and parsedDocumentCreateTreeWalker (_thisArg: JsHeap.Value) (root: JsHeap.Value) (whatToShow: JsHeap.Value) (filter: JsHeap.Value) (entityReferenceExpansion: JsHeap.Value) =
            documentCreateTreeWalker (documentObject()) root whatToShow filter entityReferenceExpansion

        and parsedDocumentAdoptNode (_thisArg: JsHeap.Value) (node: JsHeap.Value) =
            node

        and createParsedDocument (rootNode: JsHeap.Value) =
            let rootHandle = handleOf rootNode
            let headNode = objectForAnyHandle (HostDom.querySelector rootHandle (textChain (JsHeap.stringLiteral "head")))
            let bodyNode = objectForAnyHandle (HostDom.querySelector rootHandle (textChain (JsHeap.stringLiteral "body")))
            let children = JsHeap.newArray 0L
            if usable rootNode then
                JsHeap.arrayPush children rootNode |> ignore
            JsObjectDef.ofValue<ParsedDocumentBrand> (JsHeap.newObjectWithPrototype (prototypeForGlobal (JsHeap.nameLiteral "Document")))
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "nodeType") (JsHeap.int 9L) false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "nodeName") (JsHeap.stringLiteral "#document") false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "documentElement") rootNode false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "head") (if usable headNode then headNode else JsHeap.null_()) false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "body") (if usable bodyNode then bodyNode else JsHeap.null_()) false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "childNodes") children false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "children") children false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "firstChild") rootNode false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "defaultView") (JsHeap.null_()) false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "ownerDocument") (JsHeap.null_()) false true true
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "querySelector")
                (JsHeap.nameLiteral "ParsedDocument.querySelector")
                parsedDocumentQuerySelector
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "querySelectorAll")
                (JsHeap.nameLiteral "ParsedDocument.querySelectorAll")
                parsedDocumentQuerySelectorAll
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "getElementById")
                (JsHeap.nameLiteral "ParsedDocument.getElementById")
                parsedDocumentGetElementById
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "getElementsByTagName")
                (JsHeap.nameLiteral "ParsedDocument.getElementsByTagName")
                parsedDocumentGetElementsByTagName
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "getElementsByClassName")
                (JsHeap.nameLiteral "ParsedDocument.getElementsByClassName")
                parsedDocumentGetElementsByClassName
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "createElement")
                (JsHeap.nameLiteral "ParsedDocument.createElement")
                parsedDocumentCreateElement
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "createElementNS")
                (JsHeap.nameLiteral "ParsedDocument.createElementNS")
                parsedDocumentCreateElementNS
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "createTextNode")
                (JsHeap.nameLiteral "ParsedDocument.createTextNode")
                parsedDocumentCreateTextNode
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "createDocumentFragment")
                (JsHeap.nameLiteral "ParsedDocument.createDocumentFragment")
                parsedDocumentCreateDocumentFragment
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "createTreeWalker")
                (JsHeap.nameLiteral "ParsedDocument.createTreeWalker")
                parsedDocumentCreateTreeWalker
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "adoptNode")
                (JsHeap.nameLiteral "ParsedDocument.adoptNode")
                parsedDocumentAdoptNode
            |> JsObjectDef.value

        and domParserParseFromString (_thisArg: JsHeap.Value) (html: JsHeap.Value) (_mimeType: JsHeap.Value) =
            let rootHandle = HostDom.parseHtml (textChain html)
            if HostDom.id rootHandle <= 0L then
                documentObject()
            else
                createParsedDocument (objectForAnyHandle rootHandle)

        and documentImplementationCreateHTMLDocument (_thisArg: JsHeap.Value) (title: JsHeap.Value) =
            let html =
                JsHeap.concat
                    (JsHeap.stringLiteral "<html><head><title>")
                    (JsHeap.concat
                        (JsHeap.toString title)
                        (JsHeap.stringLiteral "</title></head><body></body></html>"))
            let rootHandle = HostDom.parseHtml (textChain html)
            if HostDom.id rootHandle <= 0L then documentObject() else createParsedDocument (objectForAnyHandle rootHandle)

        and createDocumentImplementationObject () =
            JsObjectDef.defineDefault<DOMImplementationBrand> [
                JsObjectDef.namedMethod
                    (JsHeap.nameLiteral "createHTMLDocument")
                    (JsHeap.nameLiteral "DOMImplementation.createHTMLDocument")
                    documentImplementationCreateHTMLDocument
            ]
            |> JsObjectDef.value

        and documentImplementationGetter (_thisArg: JsHeap.Value) =
            createDocumentImplementationObject()

        and xmlSerializerSerializeToString (_thisArg: JsHeap.Value) (node: JsHeap.Value) =
            let target =
                let directHandle = handleOf node
                if HostDom.id directHandle > 0L then
                    node
                else
                    JsHeap.get node (JsHeap.nameLiteral "documentElement")
            let handle = handleOf target
            if HostDom.id handle > 0L then
                textFromChainAndRelease (HostDom.outerHtmlChain handle)
            else
                JsHeap.stringLiteral ""

        and windowPostMessage (_thisArg: JsHeap.Value) (message: JsHeap.Value) (_targetOrigin: JsHeap.Value) =
            let source = ensureGlobalAliases()
            let location = JsHeap.get source (JsHeap.nameLiteral "location")
            let originValue =
                if usable location then
                    let origin = JsHeap.get location (JsHeap.nameLiteral "origin")
                    if usable origin then JsHeap.toString origin else JsHeap.stringLiteral ""
                else
                    JsHeap.stringLiteral ""
            let record = JsHeap.newObject()
            JsHeap.set record (JsHeap.nameLiteral "data") message |> ignore
            JsHeap.set record (JsHeap.nameLiteral "origin") originValue |> ignore
            JsHeap.set record (JsHeap.nameLiteral "source") source |> ignore
            JsHeap.arrayPush (postMessageQueue()) record |> ignore

            let setTimeoutFn = JsHeap.get source (JsHeap.nameLiteral "setTimeout")
            if JsHeap.kind setTimeoutFn = JsHeap.ValueKind.function_ then
                JsHeap.call2
                    setTimeoutFn
                    source
                    (JsHeap.functionValue drainPostMessageQueue (JsHeap.nameLiteral "Window.postMessage.drain"))
                    (JsHeap.int 0L)
                |> ignore
            else
                drainPostMessageQueue (JsHeap.undefined()) |> ignore
            JsHeap.undefined()

        and initializeEvent (thisArg: JsHeap.Value) (eventType: JsHeap.Value) (init: JsHeap.Value) =
            let typeText = JsHeap.toString eventType
            let bubbles =
                if isObjectLike init then truthyForReflectedAttribute (JsHeap.get init (JsHeap.nameLiteral "bubbles"))
                else false
            let cancelable =
                if isObjectLike init then truthyForReflectedAttribute (JsHeap.get init (JsHeap.nameLiteral "cancelable"))
                else false
            let composed =
                if isObjectLike init then truthyForReflectedAttribute (JsHeap.get init (JsHeap.nameLiteral "composed"))
                else false
            JsObjectDef.ofValue<EventBrand> thisArg
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "type") typeText false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "bubbles") (JsHeap.bool bubbles) false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "cancelable") (JsHeap.bool cancelable) false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "composed") (JsHeap.bool composed) false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "target") (JsHeap.null_()) true true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "currentTarget") (JsHeap.null_()) true true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "defaultPrevented") (JsHeap.bool false) true true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "cancelBubble") (JsHeap.bool false) true true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "eventPhase") (JsHeap.int 0L) true true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "timeStamp") (JsHeap.int 0L) false true true
            |> JsObjectDef.value

        and initValue (init: JsHeap.Value) (name: JsHeap.Name) (fallback: JsHeap.Value) =
            if isObjectLike init then
                let value = JsHeap.get init name
                if value = JsHeap.undefined() then fallback else value
            else
                fallback

        and initBool (init: JsHeap.Value) (name: JsHeap.Name) =
            truthyForReflectedAttribute (initValue init name (JsHeap.bool false))

        and initInt (init: JsHeap.Value) (name: JsHeap.Name) (fallback: int64) =
            let value = initValue init name (JsHeap.int fallback)
            if JsHeap.kind value = JsHeap.ValueKind.number then JsHeap.intValue value else fallback

        and initString (init: JsHeap.Value) (name: JsHeap.Name) (fallback: JsHeap.Value) =
            let value = initValue init name fallback
            if isUndefinedOrNull value then fallback else JsHeap.toString value

        and domExceptionCodeForName (nameText: JsHeap.Value) =
            if stringValueEquals nameText (JsHeap.stringLiteral "IndexSizeError") then 1L
            elif stringValueEquals nameText (JsHeap.stringLiteral "DOMStringSizeError") then 2L
            elif stringValueEquals nameText (JsHeap.stringLiteral "HierarchyRequestError") then 3L
            elif stringValueEquals nameText (JsHeap.stringLiteral "WrongDocumentError") then 4L
            elif stringValueEquals nameText (JsHeap.stringLiteral "InvalidCharacterError") then 5L
            elif stringValueEquals nameText (JsHeap.stringLiteral "NoDataAllowedError") then 6L
            elif stringValueEquals nameText (JsHeap.stringLiteral "NoModificationAllowedError") then 7L
            elif stringValueEquals nameText (JsHeap.stringLiteral "NotFoundError") then 8L
            elif stringValueEquals nameText (JsHeap.stringLiteral "NotSupportedError") then 9L
            elif stringValueEquals nameText (JsHeap.stringLiteral "InUseAttributeError") then 10L
            elif stringValueEquals nameText (JsHeap.stringLiteral "InvalidStateError") then 11L
            elif stringValueEquals nameText (JsHeap.stringLiteral "SyntaxError") then 12L
            elif stringValueEquals nameText (JsHeap.stringLiteral "InvalidModificationError") then 13L
            elif stringValueEquals nameText (JsHeap.stringLiteral "NamespaceError") then 14L
            elif stringValueEquals nameText (JsHeap.stringLiteral "InvalidAccessError") then 15L
            elif stringValueEquals nameText (JsHeap.stringLiteral "ValidationError") then 16L
            elif stringValueEquals nameText (JsHeap.stringLiteral "TypeMismatchError") then 17L
            elif stringValueEquals nameText (JsHeap.stringLiteral "SecurityError") then 18L
            elif stringValueEquals nameText (JsHeap.stringLiteral "NetworkError") then 19L
            elif stringValueEquals nameText (JsHeap.stringLiteral "AbortError") then 20L
            elif stringValueEquals nameText (JsHeap.stringLiteral "URLMismatchError") then 21L
            elif stringValueEquals nameText (JsHeap.stringLiteral "QuotaExceededError") then 22L
            elif stringValueEquals nameText (JsHeap.stringLiteral "TimeoutError") then 23L
            elif stringValueEquals nameText (JsHeap.stringLiteral "InvalidNodeTypeError") then 24L
            elif stringValueEquals nameText (JsHeap.stringLiteral "DataCloneError") then 25L
            else 0L

        and domExceptionCtor (thisArg: JsHeap.Value) (message: JsHeap.Value) (name: JsHeap.Value) =
            let self = constructorTarget thisArg (JsHeap.nameLiteral "DOMException")
            let messageText =
                if JsHeap.kind message = JsHeap.ValueKind.undefined then JsHeap.stringLiteral ""
                else JsHeap.toString message
            let nameText =
                if JsHeap.kind name = JsHeap.ValueKind.undefined then JsHeap.stringLiteral "Error"
                else JsHeap.toString name
            JsObjectDef.ofValue<DOMExceptionBrand> self
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "message") messageText false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "name") nameText false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "code") (JsHeap.int (domExceptionCodeForName nameText)) false true true
            |> JsObjectDef.value

        and domExceptionToString (thisArg: JsHeap.Value) =
            let nameValue = JsHeap.get thisArg (JsHeap.nameLiteral "name")
            let messageValue = JsHeap.get thisArg (JsHeap.nameLiteral "message")
            let nameText = if usable nameValue then JsHeap.toString nameValue else JsHeap.stringLiteral "Error"
            let messageText = if usable messageValue then JsHeap.toString messageValue else JsHeap.stringLiteral ""
            if stringValueEquals messageText (JsHeap.stringLiteral "") then
                nameText
            else
                JsHeap.concat (JsHeap.concat nameText (JsHeap.stringLiteral ": ")) messageText

        and eventCtor (thisArg: JsHeap.Value) (eventType: JsHeap.Value) (init: JsHeap.Value) =
            initializeEvent thisArg eventType init

        and customEventCtor (thisArg: JsHeap.Value) (eventType: JsHeap.Value) (init: JsHeap.Value) =
            initializeEvent thisArg eventType init
            |> JsObjectDef.ofValue<CustomEventBrand>
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "detail") (initValue init (JsHeap.nameLiteral "detail") (JsHeap.null_())) false true true
            |> JsObjectDef.value

        and mouseEventCtor (thisArg: JsHeap.Value) (eventType: JsHeap.Value) (init: JsHeap.Value) =
            initializeEvent thisArg eventType init
            |> JsObjectDef.ofValue<MouseEventBrand>
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "clientX") (JsHeap.int (initInt init (JsHeap.nameLiteral "clientX") 0L)) false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "clientY") (JsHeap.int (initInt init (JsHeap.nameLiteral "clientY") 0L)) false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "screenX") (JsHeap.int (initInt init (JsHeap.nameLiteral "screenX") 0L)) false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "screenY") (JsHeap.int (initInt init (JsHeap.nameLiteral "screenY") 0L)) false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "pageX") (JsHeap.int (initInt init (JsHeap.nameLiteral "pageX") (initInt init (JsHeap.nameLiteral "clientX") 0L))) false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "pageY") (JsHeap.int (initInt init (JsHeap.nameLiteral "pageY") (initInt init (JsHeap.nameLiteral "clientY") 0L))) false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "button") (JsHeap.int (initInt init (JsHeap.nameLiteral "button") 0L)) false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "buttons") (JsHeap.int (initInt init (JsHeap.nameLiteral "buttons") 0L)) false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "ctrlKey") (JsHeap.bool (initBool init (JsHeap.nameLiteral "ctrlKey"))) false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "shiftKey") (JsHeap.bool (initBool init (JsHeap.nameLiteral "shiftKey"))) false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "altKey") (JsHeap.bool (initBool init (JsHeap.nameLiteral "altKey"))) false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "metaKey") (JsHeap.bool (initBool init (JsHeap.nameLiteral "metaKey"))) false true true
            |> JsObjectDef.value

        and keyboardEventCtor (thisArg: JsHeap.Value) (eventType: JsHeap.Value) (init: JsHeap.Value) =
            initializeEvent thisArg eventType init
            |> JsObjectDef.ofValue<KeyboardEventBrand>
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "key") (initString init (JsHeap.nameLiteral "key") (JsHeap.stringLiteral "")) false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "code") (initString init (JsHeap.nameLiteral "code") (JsHeap.stringLiteral "")) false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "location") (JsHeap.int (initInt init (JsHeap.nameLiteral "location") 0L)) false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "repeat") (JsHeap.bool (initBool init (JsHeap.nameLiteral "repeat"))) false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "ctrlKey") (JsHeap.bool (initBool init (JsHeap.nameLiteral "ctrlKey"))) false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "shiftKey") (JsHeap.bool (initBool init (JsHeap.nameLiteral "shiftKey"))) false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "altKey") (JsHeap.bool (initBool init (JsHeap.nameLiteral "altKey"))) false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "metaKey") (JsHeap.bool (initBool init (JsHeap.nameLiteral "metaKey"))) false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "keyCode") (JsHeap.int (initInt init (JsHeap.nameLiteral "keyCode") 0L)) false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "which") (JsHeap.int (initInt init (JsHeap.nameLiteral "which") (initInt init (JsHeap.nameLiteral "keyCode") 0L))) false true true
            |> JsObjectDef.value

        and messageEventCtor (thisArg: JsHeap.Value) (eventType: JsHeap.Value) (init: JsHeap.Value) =
            initializeEvent thisArg eventType init
            |> JsObjectDef.ofValue<MessageEventBrand>
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "data") (initValue init (JsHeap.nameLiteral "data") (JsHeap.null_())) false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "origin") (initString init (JsHeap.nameLiteral "origin") (JsHeap.stringLiteral "")) false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "source") (initValue init (JsHeap.nameLiteral "source") (JsHeap.null_())) false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "lastEventId") (initString init (JsHeap.nameLiteral "lastEventId") (JsHeap.stringLiteral "")) false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "ports") (initValue init (JsHeap.nameLiteral "ports") (JsHeap.newArray 0L)) false true true
            |> JsObjectDef.value

        and inputEventCtor (thisArg: JsHeap.Value) (eventType: JsHeap.Value) (init: JsHeap.Value) =
            initializeEvent thisArg eventType init
            |> JsObjectDef.ofValue<InputEventBrand>
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "data") (initValue init (JsHeap.nameLiteral "data") (JsHeap.null_())) false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "inputType") (initString init (JsHeap.nameLiteral "inputType") (JsHeap.stringLiteral "")) false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "isComposing") (JsHeap.bool (initBool init (JsHeap.nameLiteral "isComposing"))) false true true
            |> JsObjectDef.value

        and wheelEventCtor (thisArg: JsHeap.Value) (eventType: JsHeap.Value) (init: JsHeap.Value) =
            mouseEventCtor thisArg eventType init
            |> JsObjectDef.ofValue<WheelEventBrand>
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "deltaX") (JsHeap.int (initInt init (JsHeap.nameLiteral "deltaX") 0L)) false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "deltaY") (JsHeap.int (initInt init (JsHeap.nameLiteral "deltaY") 0L)) false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "deltaZ") (JsHeap.int (initInt init (JsHeap.nameLiteral "deltaZ") 0L)) false true true
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "deltaMode") (JsHeap.int (initInt init (JsHeap.nameLiteral "deltaMode") 0L)) false true true
            |> JsObjectDef.value

        and eventTargetCtor (thisArg: JsHeap.Value) =
            thisArg

        and windowCtor (thisArg: JsHeap.Value) =
            thisArg

        and nodeCtor (thisArg: JsHeap.Value) =
            thisArg

        and elementCtor (thisArg: JsHeap.Value) =
            let constructingElement = customElementConstructingElement()
            if isObjectLike constructingElement then
                constructingElement
            elif isObjectLike thisArg then
                let handle = handleOf thisArg
                if HostDom.id handle > 0L then
                    thisArg
                else
                    let ctor = JsHeap.get thisArg (JsHeap.nameLiteral "constructor")
                    let name = customElementNameForCtor ctor
                    if isFunction ctor && JsHeap.stringLength name > 0L then
                        let prototype = customElementPrototypeForCtor ctor
                        let element = objectForHandleWithNodeType prototype (HostDom.createElement (textChain name)) 1L
                        setObjectPrototypeIfPossible element prototype |> ignore
                        customElementMarkUpgraded element
                        element
                    else
                        thisArg
            else
                thisArg

        and htmlElementConstructorImpl (thisArg: JsHeap.Value) =
            elementCtor thisArg

        and htmlMediaElementConstructorImpl (thisArg: JsHeap.Value) =
            elementCtor thisArg

        and htmlVideoElementConstructorImpl (thisArg: JsHeap.Value) =
            elementCtor thisArg

        and htmlAudioElementConstructorImpl (thisArg: JsHeap.Value) =
            elementCtor thisArg

        and audioConstructor (_thisArg: JsHeap.Value) (src: JsHeap.Value) =
            let element = documentCreateElement (documentObject()) (JsHeap.stringLiteral "audio")
            if not (isUndefinedOrNull src) then
                elementSrcSetter element src |> ignore
            element

        and textCtor (thisArg: JsHeap.Value) =
            thisArg

        and commentCtor (thisArg: JsHeap.Value) =
            thisArg

        and documentFragmentCtor (thisArg: JsHeap.Value) =
            thisArg

        and shadowRootCtor (thisArg: JsHeap.Value) =
            thisArg

        and documentCtor (thisArg: JsHeap.Value) =
            thisArg

        and nodeAppendChild (thisArg: JsHeap.Value) (child: JsHeap.Value) =
            let childHandle = handleOf child
            let wasConnected = customElementHandleIsConnected childHandle
            HostDom.appendChild (handleOf thisArg) childHandle |> ignore
            customElementApplyConnectionChange childHandle wasConnected (customElementHandleIsConnected childHandle) |> ignore
            child

        and nodeRemoveChild (thisArg: JsHeap.Value) (child: JsHeap.Value) =
            let childHandle = handleOf child
            let wasConnected = customElementHandleIsConnected childHandle
            HostDom.removeChild (handleOf thisArg) childHandle |> ignore
            customElementApplyConnectionChange childHandle wasConnected (customElementHandleIsConnected childHandle) |> ignore
            child

        and nodeInsertBefore (thisArg: JsHeap.Value) (newChild: JsHeap.Value) (refChild: JsHeap.Value) =
            let newChildHandle = handleOf newChild
            let wasConnected = customElementHandleIsConnected newChildHandle
            HostDom.insertBefore (handleOf thisArg) newChildHandle (handleOf refChild) |> ignore
            customElementApplyConnectionChange newChildHandle wasConnected (customElementHandleIsConnected newChildHandle) |> ignore
            newChild

        and nodeReplaceChild (thisArg: JsHeap.Value) (newChild: JsHeap.Value) (oldChild: JsHeap.Value) =
            let newChildHandle = handleOf newChild
            let oldChildHandle = handleOf oldChild
            let newWasConnected = customElementHandleIsConnected newChildHandle
            let oldWasConnected = customElementHandleIsConnected oldChildHandle
            HostDom.replaceChild (handleOf thisArg) newChildHandle oldChildHandle |> ignore
            customElementApplyConnectionChange oldChildHandle oldWasConnected (customElementHandleIsConnected oldChildHandle) |> ignore
            customElementApplyConnectionChange newChildHandle newWasConnected (customElementHandleIsConnected newChildHandle) |> ignore
            oldChild

        and nodeCloneNode (thisArg: JsHeap.Value) (deep: JsHeap.Value) =
            let deepFlag = if truthyForReflectedAttribute deep then 1L else 0L
            let handle = HostDom.cloneNode (handleOf thisArg) deepFlag
            let cloned = objectForAnyHandle handle
            if isTemplateElement thisArg && deepFlag <> 0L then
                let sourceContent = templateContentFragment thisArg
                let clonedContentHandle = HostDom.cloneNode (handleOf sourceContent) 1L
                let clonedContent = objectForHandleWithNodeType (currentDocumentFragmentPrototype()) clonedContentHandle 11L
                JsHeap.hiddenSet cloned JsHeap.HiddenSlot.templateContent clonedContent |> ignore
            cloned

        and nodeContains (thisArg: JsHeap.Value) (child: JsHeap.Value) =
            if thisArg = documentObject() then
                JsHeap.bool (customElementHandleIsConnected (handleOf child))
            else
                JsHeap.bool (HostDom.contains (handleOf thisArg) (handleOf child) <> 0L)

        and nodeGetRootNode (thisArg: JsHeap.Value) =
            let mutable current = thisArg
            let mutable keepGoing = HostDom.id (handleOf current) > 0L
            let mutable guard = 0L
            while keepGoing && guard < 1024L do
                let parent = nodeParentNodeGetter current
                if usable parent then
                    current <- parent
                    guard <- guard + 1L
                else
                    keepGoing <- false
            let shadowHost = JsHeap.hiddenGet current JsHeap.HiddenSlot.shadowHost
            if usable shadowHost then
                current
            elif customElementHandleIsConnected (handleOf current) then
                documentObject()
            else
                current

        and nodeChildNodesGetter (thisArg: JsHeap.Value) =
            childNodesArray (handleOf thisArg)

        and nodeParentNodeGetter (thisArg: JsHeap.Value) =
            if usable (JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.shadowHost) then
                JsHeap.null_()
            else
                let handle = HostDom.parentNode (handleOf thisArg)
                objectForAnyHandle handle

        and nodeParentElementGetter (thisArg: JsHeap.Value) =
            if usable (JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.shadowHost) then
                JsHeap.null_()
            else
                let selfHandle = handleOf thisArg
                let documentElementHandle = cachedDocumentElementHandle()
                if HostDom.id selfHandle > 0L && HostDom.id selfHandle = HostDom.id documentElementHandle then
                    JsHeap.null_()
                else
                    let handle = HostDom.parentNode selfHandle
                    if HostDom.id handle > 0L && cachedNodeTypeOfHandle handle = 1L then objectForAnyHandle handle
                    else JsHeap.null_()

        and nodeOwnerDocumentGetter (thisArg: JsHeap.Value) =
            let handle = handleOf thisArg
            if HostDom.id handle > 0L then documentObject()
            else JsHeap.null_()

        and nodeFirstChildGetter (thisArg: JsHeap.Value) =
            let handle = HostDom.firstChild (handleOf thisArg)
            objectForAnyHandle handle

        and nodeLastChildGetter (thisArg: JsHeap.Value) =
            let handle = HostDom.lastChild (handleOf thisArg)
            objectForAnyHandle handle

        and nodeNextSiblingGetter (thisArg: JsHeap.Value) =
            let handle = HostDom.nextSibling (handleOf thisArg)
            objectForAnyHandle handle

        and nodePreviousSiblingGetter (thisArg: JsHeap.Value) =
            let handle = HostDom.previousSibling (handleOf thisArg)
            objectForAnyHandle handle

        and cachedNodeTypeOf (thisArg: JsHeap.Value) =
            let cached = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.domNodeType
            if JsHeap.kind cached = JsHeap.ValueKind.number then
                JsHeap.intValue cached
            else
                let nodeKind = HostDom.nodeType (handleOf thisArg)
                if nodeKind > 0L then
                    JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.domNodeType (JsHeap.int nodeKind) |> ignore
                nodeKind

        and nodeTypeGetter (thisArg: JsHeap.Value) =
            JsHeap.int (cachedNodeTypeOf thisArg)

        and sameDomNode (left: JsHeap.Value) (right: JsHeap.Value) =
            if left = right then
                true
            else
                let leftHandle = handleOf left
                let rightHandle = handleOf right
                let leftId = HostDom.id leftHandle
                let rightId = HostDom.id rightHandle
                leftId > 0L && leftId = rightId

        and treeWalkerRoot (walker: JsHeap.Value) =
            let root = JsHeap.get walker (JsHeap.nameLiteral "root")
            if usable root then root else documentObject()

        and treeWalkerCurrent (walker: JsHeap.Value) =
            let current = JsHeap.get walker (JsHeap.nameLiteral "currentNode")
            if usable current then current else treeWalkerRoot walker

        and treeWalkerMask (walker: JsHeap.Value) =
            let raw = JsHeap.get walker (JsHeap.nameLiteral "whatToShow")
            if JsHeap.kind raw = JsHeap.ValueKind.number then JsHeap.intValue raw else -1L

        and treeWalkerNodeFlag (nodeType: int64) =
            if nodeType = 1L then 1L
            elif nodeType = 2L then 2L
            elif nodeType = 3L then 4L
            elif nodeType = 4L then 8L
            elif nodeType = 5L then 16L
            elif nodeType = 6L then 32L
            elif nodeType = 7L then 64L
            elif nodeType = 8L then 128L
            elif nodeType = 9L then 256L
            elif nodeType = 10L then 512L
            elif nodeType = 11L then 1024L
            elif nodeType = 12L then 2048L
            else 0L

        and treeWalkerAccepts (walker: JsHeap.Value) (node: JsHeap.Value) =
            if not (usable node) then
                false
            else
                let mask = treeWalkerMask walker
                if mask < 0L then
                    true
                else
                    let flag = treeWalkerNodeFlag (cachedNodeTypeOf node)
                    flag <> 0L && ((mask &&& flag) <> 0L)

        and treeWalkerSetCurrent (walker: JsHeap.Value) (node: JsHeap.Value) =
            if usable node then
                JsHeap.set walker (JsHeap.nameLiteral "currentNode") node |> ignore
                node
            else
                JsHeap.null_()

        and treeWalkerNodeFirstChild (node: JsHeap.Value) =
            if node = documentObject() then documentDocumentElementGetter node else nodeFirstChildGetter node

        and treeWalkerNodeLastChild (node: JsHeap.Value) =
            if node = documentObject() then documentDocumentElementGetter node else nodeLastChildGetter node

        and treeWalkerNodeNextSibling (node: JsHeap.Value) =
            nodeNextSiblingGetter node

        and treeWalkerNodePreviousSibling (node: JsHeap.Value) =
            nodePreviousSiblingGetter node

        and treeWalkerNodeParent (node: JsHeap.Value) =
            let parent = nodeParentNodeGetter node
            if usable parent then
                parent
            else
                let handle = handleOf node
                let documentElementHandle = cachedDocumentElementHandle()
                if HostDom.id handle > 0L && HostDom.id handle = HostDom.id documentElementHandle then
                    documentObject()
                else
                    JsHeap.null_()

        and treeWalkerFirstVisibleChild (walker: JsHeap.Value) (parent: JsHeap.Value) =
            let mutable candidate = treeWalkerNodeFirstChild parent
            let mutable result = JsHeap.null_()
            while not (usable result) && usable candidate do
                if treeWalkerAccepts walker candidate then
                    result <- candidate
                else
                    let child = treeWalkerFirstVisibleChild walker candidate
                    if usable child then
                        result <- child
                    else
                        candidate <- treeWalkerNodeNextSibling candidate
            result

        and treeWalkerLastVisibleChild (walker: JsHeap.Value) (parent: JsHeap.Value) =
            let mutable candidate = treeWalkerNodeLastChild parent
            let mutable result = JsHeap.null_()
            while not (usable result) && usable candidate do
                if treeWalkerAccepts walker candidate then
                    result <- candidate
                else
                    let child = treeWalkerLastVisibleChild walker candidate
                    if usable child then
                        result <- child
                    else
                        candidate <- treeWalkerNodePreviousSibling candidate
            result

        and treeWalkerNextVisibleSibling (walker: JsHeap.Value) (node: JsHeap.Value) =
            let mutable candidate = treeWalkerNodeNextSibling node
            let mutable result = JsHeap.null_()
            while not (usable result) && usable candidate do
                if treeWalkerAccepts walker candidate then
                    result <- candidate
                else
                    let child = treeWalkerFirstVisibleChild walker candidate
                    if usable child then
                        result <- child
                    else
                        candidate <- treeWalkerNodeNextSibling candidate
            result

        and treeWalkerPreviousVisibleSibling (walker: JsHeap.Value) (node: JsHeap.Value) =
            let mutable candidate = treeWalkerNodePreviousSibling node
            let mutable result = JsHeap.null_()
            while not (usable result) && usable candidate do
                if treeWalkerAccepts walker candidate then
                    result <- candidate
                else
                    let child = treeWalkerLastVisibleChild walker candidate
                    if usable child then
                        result <- child
                    else
                        candidate <- treeWalkerNodePreviousSibling candidate
            result

        and treeWalkerParentNode (thisArg: JsHeap.Value) =
            let root = treeWalkerRoot thisArg
            let current = treeWalkerCurrent thisArg
            if sameDomNode current root then
                JsHeap.null_()
            else
                let mutable parent = treeWalkerNodeParent current
                let mutable result = JsHeap.null_()
                let mutable done_ = false
                while not done_ && usable parent do
                    if treeWalkerAccepts thisArg parent then
                        result <- parent
                        done_ <- true
                    elif sameDomNode parent root then
                        done_ <- true
                    else
                        parent <- treeWalkerNodeParent parent
                treeWalkerSetCurrent thisArg result

        and treeWalkerFirstChild (thisArg: JsHeap.Value) =
            treeWalkerSetCurrent thisArg (treeWalkerFirstVisibleChild thisArg (treeWalkerCurrent thisArg))

        and treeWalkerLastChild (thisArg: JsHeap.Value) =
            treeWalkerSetCurrent thisArg (treeWalkerLastVisibleChild thisArg (treeWalkerCurrent thisArg))

        and treeWalkerNextSibling (thisArg: JsHeap.Value) =
            treeWalkerSetCurrent thisArg (treeWalkerNextVisibleSibling thisArg (treeWalkerCurrent thisArg))

        and treeWalkerPreviousSibling (thisArg: JsHeap.Value) =
            treeWalkerSetCurrent thisArg (treeWalkerPreviousVisibleSibling thisArg (treeWalkerCurrent thisArg))

        and treeWalkerNextNode (thisArg: JsHeap.Value) =
            let root = treeWalkerRoot thisArg
            let current = treeWalkerCurrent thisArg
            let firstChild = treeWalkerFirstVisibleChild thisArg current
            if usable firstChild then
                treeWalkerSetCurrent thisArg firstChild
            else
                let mutable candidate = current
                let mutable result = JsHeap.null_()
                while not (usable result) && usable candidate && not (sameDomNode candidate root) do
                    let sibling = treeWalkerNextVisibleSibling thisArg candidate
                    if usable sibling then
                        result <- sibling
                    else
                        candidate <- treeWalkerNodeParent candidate
                treeWalkerSetCurrent thisArg result

        and createTreeWalkerObject (root: JsHeap.Value) (whatToShow: JsHeap.Value) (filter: JsHeap.Value) =
            let mask = if JsHeap.kind whatToShow = JsHeap.ValueKind.number then JsHeap.intValue whatToShow else -1L
            JsObjectDef.defineDefault<TreeWalkerBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "root") root
                JsObjectDef.data (JsHeap.nameLiteral "currentNode") root
                JsObjectDef.data (JsHeap.nameLiteral "whatToShow") (JsHeap.int mask)
                JsObjectDef.data (JsHeap.nameLiteral "filter") filter
                JsObjectDef.namedMethod (JsHeap.nameLiteral "parentNode") (JsHeap.nameLiteral "TreeWalker.parentNode") treeWalkerParentNode
                JsObjectDef.namedMethod (JsHeap.nameLiteral "firstChild") (JsHeap.nameLiteral "TreeWalker.firstChild") treeWalkerFirstChild
                JsObjectDef.namedMethod (JsHeap.nameLiteral "lastChild") (JsHeap.nameLiteral "TreeWalker.lastChild") treeWalkerLastChild
                JsObjectDef.namedMethod (JsHeap.nameLiteral "previousSibling") (JsHeap.nameLiteral "TreeWalker.previousSibling") treeWalkerPreviousSibling
                JsObjectDef.namedMethod (JsHeap.nameLiteral "nextSibling") (JsHeap.nameLiteral "TreeWalker.nextSibling") treeWalkerNextSibling
                JsObjectDef.namedMethod (JsHeap.nameLiteral "nextNode") (JsHeap.nameLiteral "TreeWalker.nextNode") treeWalkerNextNode
            ]
            |> JsObjectDef.value

        and documentCreateTreeWalker (_thisArg: JsHeap.Value) (root: JsHeap.Value) (whatToShow: JsHeap.Value) (filter: JsHeap.Value) (_entityReferenceExpansion: JsHeap.Value) =
            createTreeWalkerObject (if usable root then root else documentObject()) whatToShow filter

        and nodeNameGetter (thisArg: JsHeap.Value) =
            textFromChainAndRelease (HostDom.nodeNameChain (handleOf thisArg))

        and nodeValueGetter (thisArg: JsHeap.Value) =
            let nodeType = cachedNodeTypeOf thisArg
            if nodeType = 3L || nodeType = 8L then nodeTextContentGetter thisArg else JsHeap.null_()

        and nodeValueSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            let nodeType = cachedNodeTypeOf thisArg
            if nodeType = 3L || nodeType = 8L then
                nodeTextContentSetter thisArg value |> ignore
            value

        and nodeIsConnectedGetter (thisArg: JsHeap.Value) =
            if thisArg = documentObject() then JsHeap.bool true
            else JsHeap.bool (customElementHandleIsConnected (handleOf thisArg))

        and nodeTextContentGetter (thisArg: JsHeap.Value) =
            textFromChainAndRelease (HostDom.textContentChain (handleOf thisArg))

        and nodeTextContentSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            HostDom.setTextContent (handleOf thisArg) (textChain value) |> ignore
            value

        and elementSetAttribute (thisArg: JsHeap.Value) (name: JsHeap.Value) (value: JsHeap.Value) =
            let attrName = lowerText name
            let attrValue = domStringValue value
            let oldValue = elementAttributeValueOrNull thisArg attrName
            HostDom.setAttribute (handleOf thisArg) (textChain attrName) (textChain attrValue) |> ignore
            customElementMaybeAttributeChanged thisArg attrName oldValue attrValue |> ignore
            JsHeap.undefined()

        and namespacedAttributeName (qualifiedName: JsHeap.Value) =
            let raw = domStringValue qualifiedName
            let colon = stringValueIndexOf raw (JsHeap.stringLiteral ":")
            let len = JsHeap.stringLength raw
            if colon >= 0L && colon + 1L < len then
                JsHeap.stringSlice raw (colon + 1L) (len - colon - 1L)
            else
                raw

        and elementSetAttributeNS (thisArg: JsHeap.Value) (_namespaceUri: JsHeap.Value) (qualifiedName: JsHeap.Value) (value: JsHeap.Value) =
            let attrName = namespacedAttributeName qualifiedName
            let attrValue = domStringValue value
            let oldValue = elementAttributeValueOrNull thisArg attrName
            HostDom.setAttribute (handleOf thisArg) (textChain attrName) (textChain attrValue) |> ignore
            customElementMaybeAttributeChanged thisArg attrName oldValue attrValue |> ignore
            JsHeap.undefined()

        and elementGetAttribute (thisArg: JsHeap.Value) (name: JsHeap.Value) =
            elementAttributeValueOrNull thisArg name

        and elementGetAttributeNS (thisArg: JsHeap.Value) (_namespaceUri: JsHeap.Value) (localName: JsHeap.Value) =
            elementAttributeValueOrNull thisArg (namespacedAttributeName localName)

        and elementGetAttributeNames (thisArg: JsHeap.Value) =
            attributeNamesArray (handleOf thisArg)

        and elementHasAttributes (thisArg: JsHeap.Value) =
            JsHeap.bool (HostDom.attributeCount (handleOf thisArg) > 0L)

        and elementHasAttribute (thisArg: JsHeap.Value) (name: JsHeap.Value) =
            JsHeap.bool (HostDom.hasAttribute (handleOf thisArg) (textChain name) <> 0L)

        and elementHasAttributeNS (thisArg: JsHeap.Value) (_namespaceUri: JsHeap.Value) (localName: JsHeap.Value) =
            JsHeap.bool (HostDom.hasAttribute (handleOf thisArg) (textChain (namespacedAttributeName localName)) <> 0L)

        and elementRemoveAttribute (thisArg: JsHeap.Value) (name: JsHeap.Value) =
            let attrName = lowerText name
            let oldValue = elementAttributeValueOrNull thisArg attrName
            HostDom.removeAttribute (handleOf thisArg) (textChain attrName) |> ignore
            customElementMaybeAttributeChanged thisArg attrName oldValue (JsHeap.null_()) |> ignore
            JsHeap.undefined()

        and elementRemoveAttributeNS (thisArg: JsHeap.Value) (_namespaceUri: JsHeap.Value) (localName: JsHeap.Value) =
            let attrName = namespacedAttributeName localName
            let oldValue = elementAttributeValueOrNull thisArg attrName
            HostDom.removeAttribute (handleOf thisArg) (textChain attrName) |> ignore
            customElementMaybeAttributeChanged thisArg attrName oldValue (JsHeap.null_()) |> ignore
            JsHeap.undefined()

        and elementSetStyle (thisArg: JsHeap.Value) (name: JsHeap.Value) (value: JsHeap.Value) =
            HostDom.setStyle (handleOf thisArg) (textChain name) (textChain value) |> ignore
            JsHeap.undefined()

        and elementAttachShadow (thisArg: JsHeap.Value) (init: JsHeap.Value) =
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
                let shadowHandle = HostDom.createShadowRoot (textChain normalizedMode)
                let shadowRoot = objectForHandleWithNodeType (currentShadowRootPrototype()) shadowHandle 11L
                JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.shadowRoot shadowRoot |> ignore
                JsHeap.hiddenSet shadowRoot JsHeap.HiddenSlot.shadowHost thisArg |> ignore
                JsHeap.hiddenSet shadowRoot JsHeap.HiddenSlot.shadowMode normalizedMode |> ignore
                JsObjectDef.ofValue<ShadowRootBrand> shadowRoot
                |> JsObjectDef.defineProperty (JsHeap.nameLiteral "host") thisArg false true true
                |> JsObjectDef.defineProperty (JsHeap.nameLiteral "mode") normalizedMode false true true
                |> JsObjectDef.value
                |> ignore
                HostDom.attachShadowRoot (handleOf thisArg) shadowHandle |> ignore
                shadowRoot

        and elementShadowRootGetter (thisArg: JsHeap.Value) =
            let root = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.shadowRoot
            if usable root then
                let mode = JsHeap.hiddenGet root JsHeap.HiddenSlot.shadowMode
                if stringValueEquals mode (JsHeap.stringLiteral "closed") then JsHeap.null_() else root
            else
                JsHeap.null_()

        and shadowRootHostGetter (thisArg: JsHeap.Value) =
            let host = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.shadowHost
            if usable host then host else JsHeap.null_()

        and shadowRootModeGetter (thisArg: JsHeap.Value) =
            let mode = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.shadowMode
            if usable mode then mode else JsHeap.stringLiteral "open"

        and elementIdGetter (thisArg: JsHeap.Value) =
            textFromChainAndRelease (HostDom.getAttributeChain (handleOf thisArg) (textChain (JsHeap.stringLiteral "id")))

        and elementIdSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            HostDom.setAttribute (handleOf thisArg) (textChain (JsHeap.stringLiteral "id")) (textChain value) |> ignore
            value

        and elementClassNameGetter (thisArg: JsHeap.Value) =
            textFromChainAndRelease (HostDom.getAttributeChain (handleOf thisArg) (textChain (JsHeap.stringLiteral "class")))

        and elementClassNameSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            HostDom.setAttribute (handleOf thisArg) (textChain (JsHeap.stringLiteral "class")) (textChain value) |> ignore
            value

        and reflectedStringAttributeGetter (thisArg: JsHeap.Value) (attrName: JsHeap.Value) =
            if HostDom.hasAttribute (handleOf thisArg) (textChain attrName) <> 0L then
                textFromChainAndRelease (HostDom.getAttributeChain (handleOf thisArg) (textChain attrName))
            else
                JsHeap.stringLiteral ""

        and reflectedStringAttributeSetter (thisArg: JsHeap.Value) (attrName: JsHeap.Value) (value: JsHeap.Value) =
            let text = domStringValue value
            HostDom.setAttribute (handleOf thisArg) (textChain attrName) (textChain text) |> ignore
            text

        and reflectedBoolAttributeGetter (thisArg: JsHeap.Value) (attrName: JsHeap.Value) =
            JsHeap.bool (HostDom.hasAttribute (handleOf thisArg) (textChain attrName) <> 0L)

        and truthyForReflectedAttribute (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            if kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_ || kind = JsHeap.ValueKind.false_ then
                false
            elif kind = JsHeap.ValueKind.number then
                JsHeap.intValue value <> 0L
            elif kind = JsHeap.ValueKind.string then
                JsHeap.stringLength value > 0L
            else
                true

        and reflectedBoolAttributeSetter (thisArg: JsHeap.Value) (attrName: JsHeap.Value) (value: JsHeap.Value) =
            if truthyForReflectedAttribute value then
                HostDom.setAttribute (handleOf thisArg) (textChain attrName) (textChain (JsHeap.stringLiteral "")) |> ignore
            else
                HostDom.removeAttribute (handleOf thisArg) (textChain attrName) |> ignore
            value

        and resolveUrlAttributeValue (rawValue: JsHeap.Value) =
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

        and elementSrcGetter (thisArg: JsHeap.Value) =
            resolveUrlAttributeValue (reflectedStringAttributeGetter thisArg (JsHeap.stringLiteral "src"))

        and elementSrcSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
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
                    HostDom.mediaMseAttach (handleOf thisArg) (JsHeap.intValue mseId) |> ignore
                    if JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.mediaPendingPlay = JsHeap.bool true then
                        HostDom.mediaPlay (handleOf thisArg) |> ignore
                queueMediaSourceOpen linked |> ignore
            else
                let tag = lowerText (textFromChainAndRelease (HostDom.tagNameChain (handleOf thisArg)))
                if stringValueEquals tag (JsHeap.stringLiteral "video") || stringValueEquals tag (JsHeap.stringLiteral "audio") then
                    HostDom.mediaLoadSrc (handleOf thisArg) (textChain text) |> ignore
            text

        and elementHrefGetter (thisArg: JsHeap.Value) =
            resolveUrlAttributeValue (reflectedStringAttributeGetter thisArg (JsHeap.stringLiteral "href"))

        and elementHrefSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            reflectedStringAttributeSetter thisArg (JsHeap.stringLiteral "href") value

        and elementValueGetter (thisArg: JsHeap.Value) =
            reflectedStringAttributeGetter thisArg (JsHeap.stringLiteral "value")

        and elementValueSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            reflectedStringAttributeSetter thisArg (JsHeap.stringLiteral "value") value

        and elementTypeGetter (thisArg: JsHeap.Value) =
            reflectedStringAttributeGetter thisArg (JsHeap.stringLiteral "type")

        and elementTypeSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            reflectedStringAttributeSetter thisArg (JsHeap.stringLiteral "type") value

        and elementRelGetter (thisArg: JsHeap.Value) =
            reflectedStringAttributeGetter thisArg (JsHeap.stringLiteral "rel")

        and elementRelSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            reflectedStringAttributeSetter thisArg (JsHeap.stringLiteral "rel") value

        and elementNameGetter (thisArg: JsHeap.Value) =
            reflectedStringAttributeGetter thisArg (JsHeap.stringLiteral "name")

        and elementNameSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            reflectedStringAttributeSetter thisArg (JsHeap.stringLiteral "name") value

        and elementTitleGetter (thisArg: JsHeap.Value) =
            reflectedStringAttributeGetter thisArg (JsHeap.stringLiteral "title")

        and elementTitleSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            reflectedStringAttributeSetter thisArg (JsHeap.stringLiteral "title") value

        and elementAltGetter (thisArg: JsHeap.Value) =
            reflectedStringAttributeGetter thisArg (JsHeap.stringLiteral "alt")

        and elementAltSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            reflectedStringAttributeSetter thisArg (JsHeap.stringLiteral "alt") value

        and elementPlaceholderGetter (thisArg: JsHeap.Value) =
            reflectedStringAttributeGetter thisArg (JsHeap.stringLiteral "placeholder")

        and elementPlaceholderSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            reflectedStringAttributeSetter thisArg (JsHeap.stringLiteral "placeholder") value

        and elementDisabledGetter (thisArg: JsHeap.Value) =
            reflectedBoolAttributeGetter thisArg (JsHeap.stringLiteral "disabled")

        and elementDisabledSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            reflectedBoolAttributeSetter thisArg (JsHeap.stringLiteral "disabled") value

        and elementCheckedGetter (thisArg: JsHeap.Value) =
            reflectedBoolAttributeGetter thisArg (JsHeap.stringLiteral "checked")

        and elementCheckedSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            reflectedBoolAttributeSetter thisArg (JsHeap.stringLiteral "checked") value

        and elementSelectedGetter (thisArg: JsHeap.Value) =
            reflectedBoolAttributeGetter thisArg (JsHeap.stringLiteral "selected")

        and elementSelectedSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            reflectedBoolAttributeSetter thisArg (JsHeap.stringLiteral "selected") value

        and elementMultipleGetter (thisArg: JsHeap.Value) =
            reflectedBoolAttributeGetter thisArg (JsHeap.stringLiteral "multiple")

        and elementMultipleSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            reflectedBoolAttributeSetter thisArg (JsHeap.stringLiteral "multiple") value

        and elementRequiredGetter (thisArg: JsHeap.Value) =
            reflectedBoolAttributeGetter thisArg (JsHeap.stringLiteral "required")

        and elementRequiredSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            reflectedBoolAttributeSetter thisArg (JsHeap.stringLiteral "required") value

        and elementAsyncGetter (thisArg: JsHeap.Value) =
            reflectedBoolAttributeGetter thisArg (JsHeap.stringLiteral "async")

        and elementAsyncSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            reflectedBoolAttributeSetter thisArg (JsHeap.stringLiteral "async") value

        and elementDeferGetter (thisArg: JsHeap.Value) =
            reflectedBoolAttributeGetter thisArg (JsHeap.stringLiteral "defer")

        and elementDeferSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            reflectedBoolAttributeSetter thisArg (JsHeap.stringLiteral "defer") value

        and elementHiddenGetter (thisArg: JsHeap.Value) =
            reflectedBoolAttributeGetter thisArg (JsHeap.stringLiteral "hidden")

        and elementHiddenSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            reflectedBoolAttributeSetter thisArg (JsHeap.stringLiteral "hidden") value

        and elementTagNameText (thisArg: JsHeap.Value) =
            let handle = handleOf thisArg
            if HostDom.id handle <= 0L then
                textFromChainAndRelease (HostDom.tagNameChain handle)
            else
                let cached = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.domTagName
                if JsHeap.kind cached = JsHeap.ValueKind.string then
                    cached
                else
                    let value = textFromChainAndRelease (HostDom.tagNameChain handle)
                    JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.domTagName value |> ignore
                    value

        and elementLocalNameText (thisArg: JsHeap.Value) =
            let handle = handleOf thisArg
            if HostDom.id handle > 0L && cachedNodeTypeOfHandle handle = 1L then
                let cached = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.domLocalName
                if JsHeap.kind cached = JsHeap.ValueKind.string then
                    cached
                else
                    let value = lowerText (elementTagNameText thisArg)
                    JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.domLocalName value |> ignore
                    value
            else
                JsHeap.undefined()

        and elementTagNameGetter (thisArg: JsHeap.Value) =
            elementTagNameText thisArg

        and elementLocalNameGetter (thisArg: JsHeap.Value) =
            elementLocalNameText thisArg

        and elementNamespaceUriGetter (thisArg: JsHeap.Value) =
            let stored = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.namespaceUri
            if JsHeap.kind stored <> JsHeap.ValueKind.undefined then stored else JsHeap.stringLiteral "http://www.w3.org/1999/xhtml"

        and elementPrefixGetter (_thisArg: JsHeap.Value) =
            JsHeap.null_()

        and elementChildrenGetter (thisArg: JsHeap.Value) =
            childrenArray (handleOf thisArg)

        and firstElementChildHandle (node: HostDom.NodeHandle) =
            let mutable current = HostDom.firstChild node
            let mutable result = HostDom.nodeHandle 0L
            let mutable keepGoing = HostDom.id current > 0L
            while keepGoing do
                if cachedNodeTypeOfHandle current = 1L then
                    result <- current
                    keepGoing <- false
                else
                    current <- HostDom.nextSibling current
                    keepGoing <- HostDom.id current > 0L
            result

        and lastElementChildHandle (node: HostDom.NodeHandle) =
            let mutable current = HostDom.lastChild node
            let mutable result = HostDom.nodeHandle 0L
            let mutable keepGoing = HostDom.id current > 0L
            while keepGoing do
                if cachedNodeTypeOfHandle current = 1L then
                    result <- current
                    keepGoing <- false
                else
                    current <- HostDom.previousSibling current
                    keepGoing <- HostDom.id current > 0L
            result

        and nextElementSiblingHandle (node: HostDom.NodeHandle) =
            let mutable current = HostDom.nextSibling node
            let mutable result = HostDom.nodeHandle 0L
            let mutable keepGoing = HostDom.id current > 0L
            while keepGoing do
                if cachedNodeTypeOfHandle current = 1L then
                    result <- current
                    keepGoing <- false
                else
                    current <- HostDom.nextSibling current
                    keepGoing <- HostDom.id current > 0L
            result

        and previousElementSiblingHandle (node: HostDom.NodeHandle) =
            let mutable current = HostDom.previousSibling node
            let mutable result = HostDom.nodeHandle 0L
            let mutable keepGoing = HostDom.id current > 0L
            while keepGoing do
                if cachedNodeTypeOfHandle current = 1L then
                    result <- current
                    keepGoing <- false
                else
                    current <- HostDom.previousSibling current
                    keepGoing <- HostDom.id current > 0L
            result

        and elementFirstElementChildGetter (thisArg: JsHeap.Value) =
            objectForAnyHandle (firstElementChildHandle (handleOf thisArg))

        and elementLastElementChildGetter (thisArg: JsHeap.Value) =
            objectForAnyHandle (lastElementChildHandle (handleOf thisArg))

        and elementNextElementSiblingGetter (thisArg: JsHeap.Value) =
            objectForAnyHandle (nextElementSiblingHandle (handleOf thisArg))

        and elementPreviousElementSiblingGetter (thisArg: JsHeap.Value) =
            objectForAnyHandle (previousElementSiblingHandle (handleOf thisArg))

        and classListOwner (thisArg: JsHeap.Value) =
            JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.classListOwner

        and ownerClassText (owner: JsHeap.Value) =
            textFromChainAndRelease (HostDom.getAttributeChain (handleOf owner) (textChain (JsHeap.stringLiteral "class")))

        and classListAdd (thisArg: JsHeap.Value) (token: JsHeap.Value) =
            let owner = classListOwner thisArg
            HostDom.addClass (handleOf owner) (textChain token) |> ignore
            JsHeap.undefined()

        and classListRemove (thisArg: JsHeap.Value) (token: JsHeap.Value) =
            let owner = classListOwner thisArg
            HostDom.removeClass (handleOf owner) (textChain token) |> ignore
            JsHeap.undefined()

        and classListContains (thisArg: JsHeap.Value) (token: JsHeap.Value) =
            let owner = classListOwner thisArg
            JsHeap.bool (HostDom.hasClass (handleOf owner) (textChain token) <> 0L)

        and classListToggle (thisArg: JsHeap.Value) (token: JsHeap.Value) =
            let owner = classListOwner thisArg
            JsHeap.bool (HostDom.toggleClass (handleOf owner) (textChain token) <> 0L)

        and classListToString (thisArg: JsHeap.Value) =
            ownerClassText (classListOwner thisArg)

        and classListObjectForOwner (owner: JsHeap.Value) =
            let classList =
                JsObjectDef.defineDefault<DOMTokenListBrand> [
                    JsObjectDef.namedMethod (JsHeap.nameLiteral "add") (JsHeap.nameLiteral "DOMTokenList.add") classListAdd
                    JsObjectDef.namedMethod (JsHeap.nameLiteral "remove") (JsHeap.nameLiteral "DOMTokenList.remove") classListRemove
                    JsObjectDef.namedMethod (JsHeap.nameLiteral "contains") (JsHeap.nameLiteral "DOMTokenList.contains") classListContains
                    JsObjectDef.namedMethod (JsHeap.nameLiteral "toggle") (JsHeap.nameLiteral "DOMTokenList.toggle") classListToggle
                    JsObjectDef.namedMethod (JsHeap.nameLiteral "toString") (JsHeap.nameLiteral "DOMTokenList.toString") classListToString
                ]
                |> JsObjectDef.value
            JsHeap.hiddenSet classList JsHeap.HiddenSlot.classListOwner owner |> ignore
            classList

        and elementClassListGetter (thisArg: JsHeap.Value) =
            classListObjectForOwner thisArg

        and datasetOwner (thisArg: JsHeap.Value) =
            JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.datasetOwner

        and datasetGetAttribute (owner: JsHeap.Value) (attrName: JsHeap.Value) =
            if HostDom.hasAttribute (handleOf owner) (textChain attrName) <> 0L then
                textFromChainAndRelease (HostDom.getAttributeChain (handleOf owner) (textChain attrName))
            else
                JsHeap.undefined()

        and datasetSetAttribute (owner: JsHeap.Value) (attrName: JsHeap.Value) (value: JsHeap.Value) =
            HostDom.setAttribute (handleOf owner) (textChain attrName) (textChain value) |> ignore
            value

        and datasetBootPhaseGetter (thisArg: JsHeap.Value) =
            datasetGetAttribute (datasetOwner thisArg) (JsHeap.stringLiteral "data-boot-phase")

        and datasetBootPhaseSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            datasetSetAttribute (datasetOwner thisArg) (JsHeap.stringLiteral "data-boot-phase") value

        and datasetLoadedGetter (thisArg: JsHeap.Value) =
            datasetGetAttribute (datasetOwner thisArg) (JsHeap.stringLiteral "data-loaded")

        and datasetLoadedSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            datasetSetAttribute (datasetOwner thisArg) (JsHeap.stringLiteral "data-loaded") value

        and datasetFailedGetter (thisArg: JsHeap.Value) =
            datasetGetAttribute (datasetOwner thisArg) (JsHeap.stringLiteral "data-failed")

        and datasetFailedSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            datasetSetAttribute (datasetOwner thisArg) (JsHeap.stringLiteral "data-failed") value

        and datasetVersionGetter (thisArg: JsHeap.Value) =
            datasetGetAttribute (datasetOwner thisArg) (JsHeap.stringLiteral "data-version")

        and datasetVersionSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            datasetSetAttribute (datasetOwner thisArg) (JsHeap.stringLiteral "data-version") value

        // Convert a camelCase dataset property name (e.g. "fooBarBaz") into the
        // corresponding HTML attribute name ("data-foo-bar-baz"). Uppercase
        // letters become "-" + lowercase; everything else passes through.
        and datasetCamelToAttrName (prop: JsHeap.Value) =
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

        // Reject prop names containing '-' or starting with a digit — they
        // never round-trip as dataset keys per WHATWG spec.
        and datasetIsValidPropName (prop: JsHeap.Value) =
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

        and datasetProxyGet (_thisArg: JsHeap.Value) (target: JsHeap.Value) (prop: JsHeap.Value) (_receiver: JsHeap.Value) =
            // Always let direct properties (methods, internal symbols) win.
            let direct = JsHeap.getByValue target prop
            if usable direct then direct
            elif JsHeap.kind prop = JsHeap.ValueKind.string && datasetIsValidPropName prop then
                let owner = JsHeap.hiddenGet target JsHeap.HiddenSlot.datasetOwner
                if not (usable owner) then JsHeap.undefined()
                else
                    datasetGetAttribute owner (datasetCamelToAttrName prop)
            else
                JsHeap.undefined()

        and datasetProxySet (_thisArg: JsHeap.Value) (target: JsHeap.Value) (prop: JsHeap.Value) (value: JsHeap.Value) (_receiver: JsHeap.Value) =
            if JsHeap.kind prop = JsHeap.ValueKind.string && datasetIsValidPropName prop then
                let owner = JsHeap.hiddenGet target JsHeap.HiddenSlot.datasetOwner
                if usable owner then
                    datasetSetAttribute owner (datasetCamelToAttrName prop) value |> ignore
                else
                    JsHeap.setByValue target prop value |> ignore
            else
                JsHeap.setByValue target prop value |> ignore
            JsHeap.bool true

        and datasetProxyHas (_thisArg: JsHeap.Value) (target: JsHeap.Value) (prop: JsHeap.Value) =
            let direct = JsHeap.getByValue target prop
            if usable direct then JsHeap.bool true
            elif JsHeap.kind prop = JsHeap.ValueKind.string && datasetIsValidPropName prop then
                let owner = JsHeap.hiddenGet target JsHeap.HiddenSlot.datasetOwner
                if not (usable owner) then JsHeap.bool false
                else
                    JsHeap.bool (HostDom.hasAttribute (handleOf owner) (textChain (datasetCamelToAttrName prop)) <> 0L)
            else
                JsHeap.bool false

        and datasetObjectForOwner (owner: JsHeap.Value) =
            let target =
                JsObjectDef.createDefault<DOMStringMapBrand>() |> JsObjectDef.value
            JsHeap.hiddenSet target JsHeap.HiddenSlot.datasetOwner owner |> ignore
            JsHeap.proxyCreate
                target
                target
                (JsHeap.functionValue datasetProxyGet (JsHeap.nameLiteral "DOMStringMap.[[Get]]"))
                (JsHeap.functionValue datasetProxySet (JsHeap.nameLiteral "DOMStringMap.[[Set]]"))
                (JsHeap.functionValue datasetProxyHas (JsHeap.nameLiteral "DOMStringMap.[[HasProperty]]"))

        and elementDatasetGetter (thisArg: JsHeap.Value) =
            datasetObjectForOwner thisArg

        and elementAttributesGetter (thisArg: JsHeap.Value) =
            attributeObjectsArray (handleOf thisArg)

        and styleStorage (thisArg: JsHeap.Value) =
            let target = JsHeap.proxyTarget thisArg
            if usable target then target else thisArg

        and styleOwner (thisArg: JsHeap.Value) =
            JsHeap.hiddenGet (styleStorage thisArg) JsHeap.HiddenSlot.styleOwner

        and styleIsComputed (thisArg: JsHeap.Value) =
            JsHeap.kind (JsHeap.hiddenGet (styleStorage thisArg) JsHeap.HiddenSlot.styleComputed) = JsHeap.ValueKind.true_

        and stylePropertyChain (thisArg: JsHeap.Value) (name: JsHeap.Value) =
            let owner = styleOwner thisArg
            let handle = if usable owner then handleOf owner else HostDom.nodeHandle 0L
            if styleIsComputed thisArg then
                HostDom.getComputedStylePropertyChain handle (textChain name)
            else
                HostDom.getStylePropertyChain handle (textChain name)

        and styleGetNamed (thisArg: JsHeap.Value) (name: JsHeap.Value) =
            textFromChainAndRelease (stylePropertyChain thisArg name)

        and styleSetNamed (thisArg: JsHeap.Value) (name: JsHeap.Value) (value: JsHeap.Value) =
            if not (styleIsComputed thisArg) then
                HostDom.setStyle (handleOf (styleOwner thisArg)) (textChain name) (textChain value) |> ignore
            value

        and styleSetProperty (thisArg: JsHeap.Value) (name: JsHeap.Value) (value: JsHeap.Value) =
            styleSetNamed thisArg name value |> ignore
            JsHeap.undefined()

        and styleGetPropertyValue (thisArg: JsHeap.Value) (name: JsHeap.Value) =
            styleGetNamed thisArg name

        and styleRemoveProperty (thisArg: JsHeap.Value) (name: JsHeap.Value) =
            let old = styleGetNamed thisArg name
            styleSetNamed thisArg name (JsHeap.stringLiteral "") |> ignore
            old

        and styleCssTextGetter (thisArg: JsHeap.Value) =
            if styleIsComputed thisArg then
                JsHeap.stringLiteral ""
            else
                textFromChainAndRelease (HostDom.getAttributeChain (handleOf (styleOwner thisArg)) (textChain (JsHeap.stringLiteral "style")))

        and styleCssTextSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            if not (styleIsComputed thisArg) then
                HostDom.setAttribute (handleOf (styleOwner thisArg)) (textChain (JsHeap.stringLiteral "style")) (textChain value) |> ignore
            value

        and styleShouldSkipCssFallback (key: JsHeap.Value) =
            truthyForReflectedAttribute (JsHeap.strictEquals key (JsHeap.stringLiteral "then"))

        and styleIsCssTextKey (key: JsHeap.Value) =
            truthyForReflectedAttribute (JsHeap.strictEquals key (JsHeap.stringLiteral "cssText"))

        and styleDirectMethodValue (target: JsHeap.Value) (key: JsHeap.Value) =
            if truthyForReflectedAttribute (JsHeap.strictEquals key (JsHeap.stringLiteral "setProperty")) then
                JsHeap.get target (JsHeap.nameLiteral "setProperty")
            elif truthyForReflectedAttribute (JsHeap.strictEquals key (JsHeap.stringLiteral "getPropertyValue")) then
                JsHeap.get target (JsHeap.nameLiteral "getPropertyValue")
            elif truthyForReflectedAttribute (JsHeap.strictEquals key (JsHeap.stringLiteral "removeProperty")) then
                JsHeap.get target (JsHeap.nameLiteral "removeProperty")
            else
                JsHeap.undefined()

        and styleProxyGet (_thisArg: JsHeap.Value) (target: JsHeap.Value) (prop: JsHeap.Value) (_receiver: JsHeap.Value) =
            if styleIsCssTextKey prop then
                styleCssTextGetter target
            else
                let methodValue = styleDirectMethodValue target prop
                let direct = if usable methodValue then methodValue else JsHeap.getByValue target prop
                if usable direct then
                    direct
                elif JsHeap.kind prop = JsHeap.ValueKind.string && not (styleShouldSkipCssFallback prop) then
                    styleGetNamed target prop
                else
                    JsHeap.undefined()

        and styleProxySet (_thisArg: JsHeap.Value) (target: JsHeap.Value) (prop: JsHeap.Value) (value: JsHeap.Value) (_receiver: JsHeap.Value) =
            if styleIsCssTextKey prop then
                styleCssTextSetter target value |> ignore
            else
                let direct = JsHeap.getByValue target prop
                if usable direct || styleShouldSkipCssFallback prop || JsHeap.kind prop <> JsHeap.ValueKind.string then
                    JsHeap.setByValue target prop value |> ignore
                else
                    styleSetNamed target prop value |> ignore
            JsHeap.bool true

        and styleProxyHas (_thisArg: JsHeap.Value) (target: JsHeap.Value) (prop: JsHeap.Value) =
            if styleIsCssTextKey prop then
                JsHeap.bool true
            else
                let direct = JsHeap.getByValue target prop
                JsHeap.bool (usable direct || (JsHeap.kind prop = JsHeap.ValueKind.string && not (styleShouldSkipCssFallback prop)))

        and styleObjectForOwnerInternal (owner: JsHeap.Value) (computed: bool) =
            let target =
                JsObjectDef.defineDefault<CSSStyleDeclarationBrand> [
                    JsObjectDef.namedMethod (JsHeap.nameLiteral "setProperty") (JsHeap.nameLiteral "CSSStyleDeclaration.setProperty") styleSetProperty
                    JsObjectDef.namedMethod (JsHeap.nameLiteral "getPropertyValue") (JsHeap.nameLiteral "CSSStyleDeclaration.getPropertyValue") styleGetPropertyValue
                    JsObjectDef.namedMethod (JsHeap.nameLiteral "removeProperty") (JsHeap.nameLiteral "CSSStyleDeclaration.removeProperty") styleRemoveProperty
                ]
                |> JsObjectDef.value
            let handler =
                JsObjectDef.createDefault<CSSStyleDeclarationBrand>() |> JsObjectDef.value
            JsHeap.hiddenSet target JsHeap.HiddenSlot.styleOwner owner |> ignore
            JsHeap.hiddenSet target JsHeap.HiddenSlot.styleComputed (JsHeap.bool computed) |> ignore
            JsHeap.hiddenSet handler JsHeap.HiddenSlot.styleOwner owner |> ignore
            JsHeap.hiddenSet handler JsHeap.HiddenSlot.styleComputed (JsHeap.bool computed) |> ignore
            JsHeap.proxyCreate
                target
                handler
                (JsHeap.functionValue styleProxyGet (JsHeap.nameLiteral "CSSStyleDeclaration.[[Get]]"))
                (JsHeap.functionValue styleProxySet (JsHeap.nameLiteral "CSSStyleDeclaration.[[Set]]"))
                (JsHeap.functionValue styleProxyHas (JsHeap.nameLiteral "CSSStyleDeclaration.[[HasProperty]]"))

        and styleObjectForOwner (owner: JsHeap.Value) =
            styleObjectForOwnerInternal owner false

        and computedStyleObjectForOwner (owner: JsHeap.Value) =
            styleObjectForOwnerInternal owner true

        and elementStyleGetter (thisArg: JsHeap.Value) =
            styleObjectForOwner thisArg

        and elementInnerHtmlGetter (thisArg: JsHeap.Value) =
            if isTemplateElement thisArg then
                textFromChainAndRelease (HostDom.innerHtmlChain (handleOf (templateContentFragment thisArg)))
            else
                textFromChainAndRelease (HostDom.innerHtmlChain (handleOf thisArg))

        and elementOuterHtmlGetter (thisArg: JsHeap.Value) =
            textFromChainAndRelease (HostDom.outerHtmlChain (handleOf thisArg))

        and elementInnerHtmlSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            let target =
                if isTemplateElement thisArg then
                    templateContentFragment thisArg
                else
                    thisArg
            HostDom.setInnerHtml (handleOf target) (textChain value) |> ignore
            value

        and elementInsertAdjacentHtml (thisArg: JsHeap.Value) (position: JsHeap.Value) (html: JsHeap.Value) =
            HostDom.insertAdjacentHtml (handleOf thisArg) (textChain position) (textChain html) |> ignore
            JsHeap.undefined()

        and elementQuerySelector (thisArg: JsHeap.Value) (selector: JsHeap.Value) =
            let handle = HostDom.querySelector (handleOf thisArg) (textChain selector)
            objectForAnyHandle handle

        and elementQuerySelectorAll (thisArg: JsHeap.Value) (selector: JsHeap.Value) =
            querySelectorAllArray (handleOf thisArg) selector

        and elementGetElementsByClassName (thisArg: JsHeap.Value) (className: JsHeap.Value) =
            classNameArray (handleOf thisArg) className

        and elementGetElementsByTagName (thisArg: JsHeap.Value) (tagName: JsHeap.Value) =
            tagNameArray (handleOf thisArg) tagName

        and elementMatches (thisArg: JsHeap.Value) (selector: JsHeap.Value) =
            JsHeap.bool (HostDom.matches (handleOf thisArg) (textChain selector) <> 0L)

        and elementClosest (thisArg: JsHeap.Value) (selector: JsHeap.Value) =
            let mutable current = handleOf thisArg
            let mutable result = JsHeap.null_()
            let mutable keepGoing = HostDom.id current > 0L
            while keepGoing do
                if HostDom.matches current (textChain selector) <> 0L then
                    result <- objectForAnyHandle current
                    keepGoing <- false
                else
                    current <- HostDom.parentNode current
                    keepGoing <- HostDom.id current > 0L
            result

        and canvasContextHandle (thisArg: JsHeap.Value) =
            let raw = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.canvasContextHandle
            if JsHeap.kind raw = JsHeap.ValueKind.number then
                HostCanvas.contextHandle (JsHeap.intValue raw)
            else
                HostCanvas.contextHandle 0L

        and canvasSetArg (ctx: HostCanvas.ContextHandle) (index: int64) (value: JsHeap.Value) =
            HostCanvas.setArgF64 ctx index (JsHeap.float64Bits value) |> ignore

        and canvasCommand (thisArg: JsHeap.Value) (op: int64) =
            HostCanvas.command (canvasContextHandle thisArg) op |> ignore
            JsHeap.undefined()

        and canvasCommand1 (thisArg: JsHeap.Value) (op: int64) (a: JsHeap.Value) =
            let ctx = canvasContextHandle thisArg
            canvasSetArg ctx 0L a
            HostCanvas.command ctx op |> ignore
            JsHeap.undefined()

        and canvasCommand2 (thisArg: JsHeap.Value) (op: int64) (a: JsHeap.Value) (b: JsHeap.Value) =
            let ctx = canvasContextHandle thisArg
            canvasSetArg ctx 0L a
            canvasSetArg ctx 1L b
            HostCanvas.command ctx op |> ignore
            JsHeap.undefined()

        and canvasCommand4 (thisArg: JsHeap.Value) (op: int64) (a: JsHeap.Value) (b: JsHeap.Value) (c: JsHeap.Value) (d: JsHeap.Value) =
            let ctx = canvasContextHandle thisArg
            canvasSetArg ctx 0L a
            canvasSetArg ctx 1L b
            canvasSetArg ctx 2L c
            canvasSetArg ctx 3L d
            HostCanvas.command ctx op |> ignore
            JsHeap.undefined()

        and canvasCommand6 (thisArg: JsHeap.Value) (op: int64) (a: JsHeap.Value) (b: JsHeap.Value) (c: JsHeap.Value) (d: JsHeap.Value) (e: JsHeap.Value) (f: JsHeap.Value) =
            let ctx = canvasContextHandle thisArg
            canvasSetArg ctx 0L a
            canvasSetArg ctx 1L b
            canvasSetArg ctx 2L c
            canvasSetArg ctx 3L d
            canvasSetArg ctx 4L e
            canvasSetArg ctx 5L f
            HostCanvas.command ctx op |> ignore
            JsHeap.undefined()

        and isCanvas2dContextType (value: JsHeap.Value) =
            let text = JsHeap.toString value
            JsHeap.stringLength text = 2L
            && JsHeap.stringCharCodeAt text 0L = 50L
            && JsHeap.stringCharCodeAt text 1L = 100L

        and createCanvasContextObject (canvas: JsHeap.Value) =
            let ctx = HostCanvas.getContext2D (handleOf canvas)
            let raw = HostCanvas.id ctx
            if raw <= 0L then
                JsHeap.null_()
            else
                let obj = JsHeap.newObjectWithPrototype (prototypeForGlobal (JsHeap.nameLiteral "CanvasRenderingContext2D"))
                let initialized =
                    JsObjectDef.ofValue<CanvasRenderingContext2DBrand> obj
                    |> JsObjectDef.defineData (JsHeap.nameLiteral "canvas") canvas
                    |> JsObjectDef.value
                JsHeap.hiddenSet initialized JsHeap.HiddenSlot.canvasContextHandle (JsHeap.int raw) |> ignore
                JsHeap.hiddenSet initialized JsHeap.HiddenSlot.canvasFillStyle (JsHeap.stringLiteral "#000000") |> ignore
                JsHeap.hiddenSet initialized JsHeap.HiddenSlot.canvasStrokeStyle (JsHeap.stringLiteral "#000000") |> ignore
                JsHeap.hiddenSet initialized JsHeap.HiddenSlot.canvasLineWidth (JsHeap.int 1L) |> ignore
                JsHeap.hiddenSet initialized JsHeap.HiddenSlot.canvasGlobalAlpha (JsHeap.int 1L) |> ignore
                JsHeap.hiddenSet initialized JsHeap.HiddenSlot.canvasFont (JsHeap.stringLiteral "10px sans-serif") |> ignore
                JsHeap.hiddenSet canvas JsHeap.HiddenSlot.canvasContext2d initialized |> ignore
                initialized

        and elementGetContext (thisArg: JsHeap.Value) (contextType: JsHeap.Value) =
            if isCanvas2dContextType contextType then
                let existing = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.canvasContext2d
                if usable existing then existing else createCanvasContextObject thisArg
            else
                JsHeap.null_()

        and canvasTextStyleSetter (thisArg: JsHeap.Value) (storage: int64) (style: int64) (value: JsHeap.Value) =
            let text = JsHeap.toString value
            JsHeap.hiddenSet thisArg storage text |> ignore
            HostCanvas.setStyleText (canvasContextHandle thisArg) style (textChain text) |> ignore
            text

        and canvasNumericStyleSetter (thisArg: JsHeap.Value) (storage: int64) (style: int64) (value: JsHeap.Value) =
            JsHeap.hiddenSet thisArg storage value |> ignore
            HostCanvas.setStyleF64 (canvasContextHandle thisArg) style (JsHeap.float64Bits value) |> ignore
            value

        and canvasFillStyleGetter (thisArg: JsHeap.Value) =
            JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.canvasFillStyle

        and canvasFillStyleSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            canvasTextStyleSetter thisArg JsHeap.HiddenSlot.canvasFillStyle 1L value

        and canvasStrokeStyleGetter (thisArg: JsHeap.Value) =
            JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.canvasStrokeStyle

        and canvasStrokeStyleSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            canvasTextStyleSetter thisArg JsHeap.HiddenSlot.canvasStrokeStyle 2L value

        and canvasLineWidthGetter (thisArg: JsHeap.Value) =
            JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.canvasLineWidth

        and canvasLineWidthSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            canvasNumericStyleSetter thisArg JsHeap.HiddenSlot.canvasLineWidth 3L value

        and canvasGlobalAlphaGetter (thisArg: JsHeap.Value) =
            JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.canvasGlobalAlpha

        and canvasGlobalAlphaSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            canvasNumericStyleSetter thisArg JsHeap.HiddenSlot.canvasGlobalAlpha 4L value

        and canvasFontGetter (thisArg: JsHeap.Value) =
            JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.canvasFont

        and canvasFontSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            canvasTextStyleSetter thisArg JsHeap.HiddenSlot.canvasFont 5L value

        and canvasFillRect (thisArg: JsHeap.Value) (x: JsHeap.Value) (y: JsHeap.Value) (w: JsHeap.Value) (h: JsHeap.Value) =
            canvasCommand4 thisArg 1L x y w h

        and canvasStrokeRect (thisArg: JsHeap.Value) (x: JsHeap.Value) (y: JsHeap.Value) (w: JsHeap.Value) (h: JsHeap.Value) =
            canvasCommand4 thisArg 2L x y w h

        and canvasClearRect (thisArg: JsHeap.Value) (x: JsHeap.Value) (y: JsHeap.Value) (w: JsHeap.Value) (h: JsHeap.Value) =
            canvasCommand4 thisArg 3L x y w h

        and canvasBeginPath (thisArg: JsHeap.Value) =
            canvasCommand thisArg 4L

        and canvasMoveTo (thisArg: JsHeap.Value) (x: JsHeap.Value) (y: JsHeap.Value) =
            canvasCommand2 thisArg 5L x y

        and canvasLineTo (thisArg: JsHeap.Value) (x: JsHeap.Value) (y: JsHeap.Value) =
            canvasCommand2 thisArg 6L x y

        and canvasClosePath (thisArg: JsHeap.Value) =
            canvasCommand thisArg 7L

        and canvasFill (thisArg: JsHeap.Value) =
            canvasCommand thisArg 8L

        and canvasStroke (thisArg: JsHeap.Value) =
            canvasCommand thisArg 9L

        and canvasArc (thisArg: JsHeap.Value) (x: JsHeap.Value) (y: JsHeap.Value) (r: JsHeap.Value) (startAngle: JsHeap.Value) (endAngle: JsHeap.Value) (anticlockwise: JsHeap.Value) =
            let flag = if truthyForReflectedAttribute anticlockwise then JsHeap.int 1L else JsHeap.int 0L
            canvasCommand6 thisArg 10L x y r startAngle endAngle flag

        and canvasRect (thisArg: JsHeap.Value) (x: JsHeap.Value) (y: JsHeap.Value) (w: JsHeap.Value) (h: JsHeap.Value) =
            canvasCommand4 thisArg 11L x y w h

        and canvasQuadraticCurveTo (thisArg: JsHeap.Value) (cpx: JsHeap.Value) (cpy: JsHeap.Value) (x: JsHeap.Value) (y: JsHeap.Value) =
            canvasCommand4 thisArg 12L cpx cpy x y

        and canvasBezierCurveTo (thisArg: JsHeap.Value) (cp1x: JsHeap.Value) (cp1y: JsHeap.Value) (cp2x: JsHeap.Value) (cp2y: JsHeap.Value) (x: JsHeap.Value) (y: JsHeap.Value) =
            canvasCommand6 thisArg 13L cp1x cp1y cp2x cp2y x y

        and canvasSave (thisArg: JsHeap.Value) =
            canvasCommand thisArg 14L

        and canvasRestore (thisArg: JsHeap.Value) =
            canvasCommand thisArg 15L

        and canvasTranslate (thisArg: JsHeap.Value) (x: JsHeap.Value) (y: JsHeap.Value) =
            canvasCommand2 thisArg 16L x y

        and canvasRotate (thisArg: JsHeap.Value) (angle: JsHeap.Value) =
            canvasCommand1 thisArg 17L angle

        and canvasScale (thisArg: JsHeap.Value) (x: JsHeap.Value) (y: JsHeap.Value) =
            canvasCommand2 thisArg 18L x y

        and canvasSetTransform (thisArg: JsHeap.Value) (a: JsHeap.Value) (b: JsHeap.Value) (c: JsHeap.Value) (d: JsHeap.Value) (e: JsHeap.Value) (f: JsHeap.Value) =
            canvasCommand6 thisArg 19L a b c d e f

        and canvasResetTransform (thisArg: JsHeap.Value) =
            canvasCommand thisArg 20L

        and canvasFillText (_thisArg: JsHeap.Value) (_text: JsHeap.Value) (_x: JsHeap.Value) (_y: JsHeap.Value) =
            JsHeap.undefined()

        and canvasMeasureText (_thisArg: JsHeap.Value) (text: JsHeap.Value) =
            let width = JsHeap.stringLength (JsHeap.toString text) * 6L
            JsObjectDef.defineDefault<CanvasTextMetricsBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "width") (JsHeap.int width)
            ]
            |> JsObjectDef.value

        and canvas2dCtor (thisArg: JsHeap.Value) =
            thisArg

        and documentCreateElement (_thisArg: JsHeap.Value) (name: JsHeap.Value) =
            let tagName = customElementName name
            let handle = HostDom.createElement (textChain tagName)
            let ctor = customElementCtorForName tagName
            let prototype =
                if isFunction ctor then customElementPrototypeForCtor ctor
                else prototypeForElementTag tagName
            let element = objectForHandleWithNodeType prototype handle 1L
            if isFunction ctor then
                customElementUpgradeElement element tagName ctor |> ignore
            element

        and documentCreateElementNS (_thisArg: JsHeap.Value) (_namespace: JsHeap.Value) (name: JsHeap.Value) =
            let tagName = customElementName name
            let handle = HostDom.createElement (textChain tagName)
            let ctor = customElementCtorForName tagName
            let prototype =
                if isFunction ctor then customElementPrototypeForCtor ctor
                else prototypeForElementTag tagName
            let element = objectForHandleWithNodeType prototype handle 1L
            JsHeap.hiddenSet
                element
                JsHeap.HiddenSlot.namespaceUri
                (if isUndefinedOrNull _namespace then JsHeap.null_() else JsHeap.toString _namespace)
            |> ignore
            if isFunction ctor then
                customElementUpgradeElement element tagName ctor |> ignore
            element

        and documentCreateTextNode (_thisArg: JsHeap.Value) (text: JsHeap.Value) =
            let handle = HostDom.createTextNode (textChain text)
            objectForHandleWithNodeType (currentTextPrototype()) handle 3L

        and documentCreateComment (_thisArg: JsHeap.Value) (text: JsHeap.Value) =
            let handle = HostDom.createComment (textChain text)
            objectForHandleWithNodeType (currentCommentPrototype()) handle 8L

        and documentCreateDocumentFragment (_thisArg: JsHeap.Value) =
            let handle = HostDom.createDocumentFragment()
            objectForHandleWithNodeType (currentDocumentFragmentPrototype()) handle 11L

        and rangeStartContainerValue (range: JsHeap.Value) =
            let value = JsHeap.hiddenGet range JsHeap.HiddenSlot.rangeStartContainer
            if usable value then value else documentObject()

        and rangeStartOffsetValue (range: JsHeap.Value) =
            numericInt (JsHeap.hiddenGet range JsHeap.HiddenSlot.rangeStartOffset)

        and rangeEndContainerValue (range: JsHeap.Value) =
            let value = JsHeap.hiddenGet range JsHeap.HiddenSlot.rangeEndContainer
            if usable value then value else documentObject()

        and rangeEndOffsetValue (range: JsHeap.Value) =
            numericInt (JsHeap.hiddenGet range JsHeap.HiddenSlot.rangeEndOffset)

        and rangeSetBounds (range: JsHeap.Value) (startNode: JsHeap.Value) (startOffset: int64) (endNode: JsHeap.Value) (endOffset: int64) =
            JsHeap.hiddenSet range JsHeap.HiddenSlot.rangeStartContainer startNode |> ignore
            JsHeap.hiddenSet range JsHeap.HiddenSlot.rangeStartOffset (JsHeap.int startOffset) |> ignore
            JsHeap.hiddenSet range JsHeap.HiddenSlot.rangeEndContainer endNode |> ignore
            JsHeap.hiddenSet range JsHeap.HiddenSlot.rangeEndOffset (JsHeap.int endOffset) |> ignore
            range

        and rangeInitialize (range: JsHeap.Value) =
            rangeSetBounds range (documentObject()) 0L (documentObject()) 0L

        and rangeCtor (thisArg: JsHeap.Value) =
            rangeInitialize (constructorTarget thisArg (JsHeap.nameLiteral "Range"))

        and documentCreateRange (_thisArg: JsHeap.Value) =
            rangeInitialize (JsHeap.newObjectWithPrototype (currentRangePrototype()))

        and nodeTextLength (node: JsHeap.Value) =
            let handle = handleOf node
            if HostDom.id handle > 0L then
                JsHeap.stringLength (textFromChainAndRelease (HostDom.textContentChain handle))
            else
                0L

        and nodeBoundaryLength (node: JsHeap.Value) =
            if cachedNodeTypeOf node = 3L then nodeTextLength node
            else
                let handle = handleOf node
                if HostDom.id handle > 0L then HostDom.childNodesCount handle else 0L

        and nodeChildIndex (node: JsHeap.Value) =
            let parent = nodeParentNodeGetter node
            if not (usable parent) then
                0L
            else
                let parentHandle = handleOf parent
                let nodeHandle = handleOf node
                let count = HostDom.childNodesCount parentHandle
                let mutable i = 0L
                let mutable result = -1L
                while result < 0L && i < count do
                    if HostDom.id (HostDom.childNodesNth parentHandle i) = HostDom.id nodeHandle then
                        result <- i
                    i <- i + 1L
                if result < 0L then 0L else result

        and childIndexUnderAncestor (ancestor: JsHeap.Value) (node: JsHeap.Value) =
            let mutable current = node
            let mutable parent = nodeParentNodeGetter current
            let mutable result = nodeChildIndex current
            let mutable guard = 0L
            let mutable done_ = false
            while not done_ && usable parent && guard < 1024L do
                if sameDomNode parent ancestor then
                    result <- nodeChildIndex current
                    done_ <- true
                else
                    current <- parent
                    parent <- nodeParentNodeGetter current
                guard <- guard + 1L
            result

        and nodeContainsOrSame (parent: JsHeap.Value) (child: JsHeap.Value) =
            sameDomNode parent child || (HostDom.contains (handleOf parent) (handleOf child) <> 0L)

        and pushNodePathReverse (node: JsHeap.Value) (target: JsHeap.Value) =
            let mutable current = node
            let mutable keepGoing = usable current && HostDom.id (handleOf current) > 0L
            let mutable guard = 0L
            while keepGoing && guard < 1024L do
                JsHeap.arrayPush target (JsHeap.int (nodeChildIndex current)) |> ignore
                let parent = nodeParentNodeGetter current
                if usable parent then current <- parent else keepGoing <- false
                guard <- guard + 1L
            target

        and compareNodeOrder (left: JsHeap.Value) (right: JsHeap.Value) =
            if sameDomNode left right then
                0L
            else
                let leftPath = pushNodePathReverse left (JsHeap.newArray 0L)
                let rightPath = pushNodePathReverse right (JsHeap.newArray 0L)
                let mutable li = numericInt (JsHeap.get leftPath (JsHeap.nameLiteral "length")) - 1L
                let mutable ri = numericInt (JsHeap.get rightPath (JsHeap.nameLiteral "length")) - 1L
                let mutable samePrefix = true
                while samePrefix && li >= 0L && ri >= 0L do
                    let l = numericInt (JsHeap.getByValue leftPath (JsHeap.int li))
                    let r = numericInt (JsHeap.getByValue rightPath (JsHeap.int ri))
                    if l = r then
                        li <- li - 1L
                        ri <- ri - 1L
                    else
                        samePrefix <- false
                if li < 0L && ri < 0L then 0L
                elif li < 0L then -1L
                elif ri < 0L then 1L
                else
                    let l = numericInt (JsHeap.getByValue leftPath (JsHeap.int li))
                    let r = numericInt (JsHeap.getByValue rightPath (JsHeap.int ri))
                    if l < r then -1L else 1L

        and compareBoundaryPointsRaw (leftNode: JsHeap.Value) (leftOffset: int64) (rightNode: JsHeap.Value) (rightOffset: int64) =
            if sameDomNode leftNode rightNode then
                if leftOffset < rightOffset then -1L elif leftOffset > rightOffset then 1L else 0L
            elif nodeContainsOrSame leftNode rightNode then
                let childIndex = childIndexUnderAncestor leftNode rightNode
                if leftOffset <= childIndex then -1L else 1L
            elif nodeContainsOrSame rightNode leftNode then
                let childIndex = childIndexUnderAncestor rightNode leftNode
                if childIndex < rightOffset then -1L else 1L
            else
                compareNodeOrder leftNode rightNode

        and rangeNormalizeEndAfterStart (range: JsHeap.Value) =
            let cmp =
                compareBoundaryPointsRaw
                    (rangeStartContainerValue range)
                    (rangeStartOffsetValue range)
                    (rangeEndContainerValue range)
                    (rangeEndOffsetValue range)
            if cmp > 0L then
                rangeSetBounds range (rangeStartContainerValue range) (rangeStartOffsetValue range) (rangeStartContainerValue range) (rangeStartOffsetValue range)
            else
                range

        and rangeStartContainerGetter (thisArg: JsHeap.Value) =
            rangeStartContainerValue thisArg

        and rangeStartOffsetGetter (thisArg: JsHeap.Value) =
            JsHeap.int (rangeStartOffsetValue thisArg)

        and rangeEndContainerGetter (thisArg: JsHeap.Value) =
            rangeEndContainerValue thisArg

        and rangeEndOffsetGetter (thisArg: JsHeap.Value) =
            JsHeap.int (rangeEndOffsetValue thisArg)

        and rangeCollapsedGetter (thisArg: JsHeap.Value) =
            JsHeap.bool (sameDomNode (rangeStartContainerValue thisArg) (rangeEndContainerValue thisArg) && rangeStartOffsetValue thisArg = rangeEndOffsetValue thisArg)

        and rangeCommonAncestorGetter (thisArg: JsHeap.Value) =
            let startNode = rangeStartContainerValue thisArg
            let endNode = rangeEndContainerValue thisArg
            if sameDomNode startNode endNode then
                startNode
            elif nodeContainsOrSame startNode endNode then
                startNode
            elif nodeContainsOrSame endNode startNode then
                endNode
            else
                let mutable current = nodeParentNodeGetter startNode
                let mutable result = documentObject()
                let mutable done_ = false
                let mutable guard = 0L
                while not done_ && usable current && guard < 1024L do
                    if nodeContainsOrSame current endNode then
                        result <- current
                        done_ <- true
                    else
                        current <- nodeParentNodeGetter current
                    guard <- guard + 1L
                result

        and rangeSetStart (thisArg: JsHeap.Value) (node: JsHeap.Value) (offset: JsHeap.Value) =
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.rangeStartContainer node |> ignore
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.rangeStartOffset (JsHeap.int (numericInt offset)) |> ignore
            rangeNormalizeEndAfterStart thisArg

        and rangeSetEnd (thisArg: JsHeap.Value) (node: JsHeap.Value) (offset: JsHeap.Value) =
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.rangeEndContainer node |> ignore
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.rangeEndOffset (JsHeap.int (numericInt offset)) |> ignore
            rangeNormalizeEndAfterStart thisArg

        and rangeSetStartBefore (thisArg: JsHeap.Value) (node: JsHeap.Value) =
            let parent = nodeParentNodeGetter node
            if usable parent then rangeSetStart thisArg parent (JsHeap.int (nodeChildIndex node)) else thisArg

        and rangeSetStartAfter (thisArg: JsHeap.Value) (node: JsHeap.Value) =
            let parent = nodeParentNodeGetter node
            if usable parent then rangeSetStart thisArg parent (JsHeap.int (nodeChildIndex node + 1L)) else thisArg

        and rangeSetEndBefore (thisArg: JsHeap.Value) (node: JsHeap.Value) =
            let parent = nodeParentNodeGetter node
            if usable parent then rangeSetEnd thisArg parent (JsHeap.int (nodeChildIndex node)) else thisArg

        and rangeSetEndAfter (thisArg: JsHeap.Value) (node: JsHeap.Value) =
            let parent = nodeParentNodeGetter node
            if usable parent then rangeSetEnd thisArg parent (JsHeap.int (nodeChildIndex node + 1L)) else thisArg

        and rangeSelectNode (thisArg: JsHeap.Value) (node: JsHeap.Value) =
            let parent = nodeParentNodeGetter node
            if usable parent then
                let index = nodeChildIndex node
                rangeSetBounds thisArg parent index parent (index + 1L)
            else
                thisArg

        and rangeSelectNodeContents (thisArg: JsHeap.Value) (node: JsHeap.Value) =
            rangeSetBounds thisArg node 0L node (nodeBoundaryLength node)

        and rangeCollapse (thisArg: JsHeap.Value) (toStart: JsHeap.Value) =
            if truthyForReflectedAttribute toStart then
                rangeSetBounds thisArg (rangeStartContainerValue thisArg) (rangeStartOffsetValue thisArg) (rangeStartContainerValue thisArg) (rangeStartOffsetValue thisArg)
            else
                rangeSetBounds thisArg (rangeEndContainerValue thisArg) (rangeEndOffsetValue thisArg) (rangeEndContainerValue thisArg) (rangeEndOffsetValue thisArg)

        and rangeCloneRange (thisArg: JsHeap.Value) =
            rangeSetBounds
                (JsHeap.newObjectWithPrototype (currentRangePrototype()))
                (rangeStartContainerValue thisArg)
                (rangeStartOffsetValue thisArg)
                (rangeEndContainerValue thisArg)
                (rangeEndOffsetValue thisArg)

        and rangeCompareBoundaryPoints (thisArg: JsHeap.Value) (how: JsHeap.Value) (sourceRange: JsHeap.Value) =
            let mode = numericInt how
            let leftNode =
                if mode = 2L || mode = 3L then rangeEndContainerValue thisArg else rangeStartContainerValue thisArg
            let leftOffset =
                if mode = 2L || mode = 3L then rangeEndOffsetValue thisArg else rangeStartOffsetValue thisArg
            let rightNode =
                if mode = 1L || mode = 2L then rangeEndContainerValue sourceRange else rangeStartContainerValue sourceRange
            let rightOffset =
                if mode = 1L || mode = 2L then rangeEndOffsetValue sourceRange else rangeStartOffsetValue sourceRange
            JsHeap.int (compareBoundaryPointsRaw leftNode leftOffset rightNode rightOffset)

        and rangeIsPointInRange (thisArg: JsHeap.Value) (node: JsHeap.Value) (offset: JsHeap.Value) =
            let pointOffset = numericInt offset
            let afterStart =
                compareBoundaryPointsRaw (rangeStartContainerValue thisArg) (rangeStartOffsetValue thisArg) node pointOffset <= 0L
            let beforeEnd =
                compareBoundaryPointsRaw node pointOffset (rangeEndContainerValue thisArg) (rangeEndOffsetValue thisArg) <= 0L
            JsHeap.bool (afterStart && beforeEnd)

        and rangeCreateContextualFragment (_thisArg: JsHeap.Value) (html: JsHeap.Value) =
            let fragment = documentCreateDocumentFragment (documentObject())
            let tempHandle = HostDom.createElement (textChain (JsHeap.stringLiteral "div"))
            HostDom.setInnerHtml tempHandle (textChain html) |> ignore
            let fragmentHandle = handleOf fragment
            let mutable count = HostDom.childNodesCount tempHandle
            while count > 0L do
                let child = HostDom.childNodesNth tempHandle 0L
                HostDom.removeChild tempHandle child |> ignore
                HostDom.appendChild fragmentHandle child |> ignore
                count <- HostDom.childNodesCount tempHandle
            fragment

        and rangeExtractContents (thisArg: JsHeap.Value) =
            let fragment = documentCreateDocumentFragment (documentObject())
            let fragmentHandle = handleOf fragment
            let startNode = rangeStartContainerValue thisArg
            let endNode = rangeEndContainerValue thisArg
            let startOffset = rangeStartOffsetValue thisArg
            let endOffset = rangeEndOffsetValue thisArg
            if sameDomNode startNode endNode && cachedNodeTypeOf startNode <> 3L then
                let containerHandle = handleOf startNode
                let mutable remaining = endOffset - startOffset
                while remaining > 0L && startOffset < HostDom.childNodesCount containerHandle do
                    let child = HostDom.childNodesNth containerHandle startOffset
                    HostDom.removeChild containerHandle child |> ignore
                    HostDom.appendChild fragmentHandle child |> ignore
                    remaining <- remaining - 1L
            elif sameDomNode startNode endNode && cachedNodeTypeOf startNode = 3L then
                let text = textFromChainAndRelease (HostDom.textContentChain (handleOf startNode))
                if JsHeap.stringLength text > 0L then
                    HostDom.appendChild fragmentHandle (HostDom.createTextNode (textChain text)) |> ignore
                    HostDom.setTextContent (handleOf startNode) (textChain (JsHeap.stringLiteral "")) |> ignore
            rangeCollapse thisArg (JsHeap.bool true) |> ignore
            fragment

        and rangeDeleteContents (thisArg: JsHeap.Value) =
            rangeExtractContents thisArg |> ignore
            JsHeap.undefined()

        and rangeInsertNode (thisArg: JsHeap.Value) (node: JsHeap.Value) =
            let container = rangeStartContainerValue thisArg
            let offset = rangeStartOffsetValue thisArg
            let containerHandle = handleOf container
            let insertHandle = handleOf node
            if cachedNodeTypeOf container = 3L then
                let parent = nodeParentNodeGetter container
                if usable parent then
                    HostDom.insertBefore (handleOf parent) insertHandle (HostDom.nextSibling (handleOf container)) |> ignore
            else
                let count = HostDom.childNodesCount containerHandle
                if offset >= 0L && offset < count then
                    HostDom.insertBefore containerHandle insertHandle (HostDom.childNodesNth containerHandle offset) |> ignore
                else
                    HostDom.appendChild containerHandle insertHandle |> ignore
            JsHeap.undefined()

        and rangeGetBoundingClientRect (_thisArg: JsHeap.Value) =
            domRect 0L 0L

        and rangeGetClientRects (_thisArg: JsHeap.Value) =
            JsHeap.newArray 0L

        and rangeToString (thisArg: JsHeap.Value) =
            let node = rangeCommonAncestorGetter thisArg
            if usable node && HostDom.id (handleOf node) > 0L then
                textFromChainAndRelease (HostDom.textContentChain (handleOf node))
            else
                JsHeap.stringLiteral ""

        and selectionInitialize (selection: JsHeap.Value) =
            JsHeap.hiddenSet selection JsHeap.HiddenSlot.selectionRanges (JsHeap.newArray 0L) |> ignore
            selection

        and selectionCtor (thisArg: JsHeap.Value) =
            selectionInitialize (constructorTarget thisArg (JsHeap.nameLiteral "Selection"))

        and selectionRanges (selection: JsHeap.Value) =
            let ranges = JsHeap.hiddenGet selection JsHeap.HiddenSlot.selectionRanges
            if usable ranges then
                ranges
            else
                let created = JsHeap.newArray 0L
                JsHeap.hiddenSet selection JsHeap.HiddenSlot.selectionRanges created |> ignore
                created

        and selectionFirstRange (selection: JsHeap.Value) =
            let ranges = selectionRanges selection
            if numericInt (JsHeap.get ranges (JsHeap.nameLiteral "length")) > 0L then
                JsHeap.getByValue ranges (JsHeap.int 0L)
            else
                JsHeap.null_()

        and selectionRangeCountGetter (thisArg: JsHeap.Value) =
            JsHeap.int (numericInt (JsHeap.get (selectionRanges thisArg) (JsHeap.nameLiteral "length")))

        and selectionAnchorNodeGetter (thisArg: JsHeap.Value) =
            let range = selectionFirstRange thisArg
            if usable range then rangeStartContainerValue range else JsHeap.null_()

        and selectionAnchorOffsetGetter (thisArg: JsHeap.Value) =
            let range = selectionFirstRange thisArg
            JsHeap.int (if usable range then rangeStartOffsetValue range else 0L)

        and selectionFocusNodeGetter (thisArg: JsHeap.Value) =
            let range = selectionFirstRange thisArg
            if usable range then rangeEndContainerValue range else JsHeap.null_()

        and selectionFocusOffsetGetter (thisArg: JsHeap.Value) =
            let range = selectionFirstRange thisArg
            JsHeap.int (if usable range then rangeEndOffsetValue range else 0L)

        and selectionIsCollapsedGetter (thisArg: JsHeap.Value) =
            let range = selectionFirstRange thisArg
            if usable range then rangeCollapsedGetter range else JsHeap.bool true

        and selectionGetRangeAt (thisArg: JsHeap.Value) (index: JsHeap.Value) =
            let ranges = selectionRanges thisArg
            let i = numericInt index
            if i >= 0L && i < numericInt (JsHeap.get ranges (JsHeap.nameLiteral "length")) then
                JsHeap.getByValue ranges (JsHeap.int i)
            else
                JsHeap.null_()

        and selectionRemoveAllRanges (thisArg: JsHeap.Value) =
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.selectionRanges (JsHeap.newArray 0L) |> ignore
            JsHeap.undefined()

        and selectionAddRange (thisArg: JsHeap.Value) (range: JsHeap.Value) =
            JsHeap.arrayPush (selectionRanges thisArg) range |> ignore
            JsHeap.undefined()

        and selectionCollapse (thisArg: JsHeap.Value) (node: JsHeap.Value) (offset: JsHeap.Value) =
            selectionRemoveAllRanges thisArg |> ignore
            let range = documentCreateRange (documentObject())
            rangeSetBounds range node (numericInt offset) node (numericInt offset) |> ignore
            selectionAddRange thisArg range

        and selectionSetBaseAndExtent (thisArg: JsHeap.Value) (anchorNode: JsHeap.Value) (anchorOffset: JsHeap.Value) (focusNode: JsHeap.Value) (focusOffset: JsHeap.Value) =
            selectionRemoveAllRanges thisArg |> ignore
            let range = documentCreateRange (documentObject())
            rangeSetBounds range anchorNode (numericInt anchorOffset) focusNode (numericInt focusOffset) |> ignore
            selectionAddRange thisArg range

        and selectionToString (thisArg: JsHeap.Value) =
            let range = selectionFirstRange thisArg
            if usable range then rangeToString range else JsHeap.stringLiteral ""

        and windowGetSelection (_thisArg: JsHeap.Value) =
            selectionInitialize (JsHeap.newObjectWithPrototype (currentSelectionPrototype()))

        and documentImportNode (_thisArg: JsHeap.Value) (node: JsHeap.Value) (deep: JsHeap.Value) =
            nodeCloneNode node deep

        and documentGetElementById (_thisArg: JsHeap.Value) (id: JsHeap.Value) =
            let handle = HostDom.getElementById (textChain id)
            objectForAnyHandle handle

        and documentQuerySelector (_thisArg: JsHeap.Value) (selector: JsHeap.Value) =
            let handle = HostDom.querySelector (HostDom.nodeHandle 0L) (textChain selector)
            objectForAnyHandle handle

        and documentQuerySelectorAll (_thisArg: JsHeap.Value) (selector: JsHeap.Value) =
            querySelectorAllArray (HostDom.nodeHandle 0L) selector

        and documentGetElementsByClassName (_thisArg: JsHeap.Value) (className: JsHeap.Value) =
            classNameArray (HostDom.nodeHandle 0L) className

        and documentGetElementsByTagName (_thisArg: JsHeap.Value) (tagName: JsHeap.Value) =
            tagNameArray (HostDom.nodeHandle 0L) tagName

        and documentUrlGetter (_thisArg: JsHeap.Value) =
            locationComponent 1L

        and documentLocationGetter (_thisArg: JsHeap.Value) =
            JsHeap.get (ensureGlobalAliases()) (JsHeap.nameLiteral "location")

        and documentTitleHandle () =
            HostDom.querySelector (HostDom.nodeHandle 0L) (textChain (JsHeap.stringLiteral "title"))

        and ensureDocumentTitleHandle () =
            let existing = documentTitleHandle()
            if HostDom.id existing > 0L then
                existing
            else
                let created = HostDom.createElement (textChain (JsHeap.stringLiteral "title"))
                let parent = cachedDocumentHeadHandle()
                if HostDom.id parent > 0L then HostDom.appendChild parent created |> ignore
                else HostDom.appendChild (cachedDocumentElementHandle()) created |> ignore
                created

        and documentTitleGetter (_thisArg: JsHeap.Value) =
            let handle = documentTitleHandle()
            if HostDom.id handle > 0L then textFromChainAndRelease (HostDom.textContentChain handle)
            else JsHeap.stringLiteral ""

        and documentTitleSetter (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            let handle = ensureDocumentTitleHandle()
            HostDom.setTextContent handle (textChain value) |> ignore
            value

        and cachedDocumentRoot (slot: int64) (which: int64) =
            let owner = documentObject()
            let existing = JsHeap.hiddenGet owner slot
            if usable existing then
                existing
            else
                let handle =
                    if which = 0L then HostDom.headHandle()
                    elif which = 1L then HostDom.bodyHandle()
                    else HostDom.documentElementHandle()
                if HostDom.id handle > 0L then
                    let wrapper = objectForAnyHandle handle
                    if usable wrapper then
                        JsHeap.hiddenSet owner slot wrapper |> ignore
                    wrapper
                else
                    JsHeap.null_()

        and cachedDocumentRootHandle (slot: int64) (which: int64) =
            let root = cachedDocumentRoot slot which
            if usable root then handleOf root else HostDom.nodeHandle 0L

        and cachedDocumentHeadHandle () =
            cachedDocumentRootHandle JsHeap.HiddenSlot.domHead 0L

        and cachedDocumentBodyHandle () =
            cachedDocumentRootHandle JsHeap.HiddenSlot.domBody 1L

        and cachedDocumentElementHandle () =
            cachedDocumentRootHandle JsHeap.HiddenSlot.domDocumentElement 2L

        and documentHeadGetter (_thisArg: JsHeap.Value) =
            cachedDocumentRoot JsHeap.HiddenSlot.domHead 0L

        and documentBodyGetter (_thisArg: JsHeap.Value) =
            cachedDocumentRoot JsHeap.HiddenSlot.domBody 1L

        and documentDocumentElementGetter (_thisArg: JsHeap.Value) =
            cachedDocumentRoot JsHeap.HiddenSlot.domDocumentElement 2L

        and documentCurrentScriptGetter (_thisArg: JsHeap.Value) =
            objectForAnyHandle (HostDom.currentScriptHandle())

        and documentReadyStateGetter (_thisArg: JsHeap.Value) =
            let state = HostDom.readyState()
            if state <= 0L then
                JsHeap.stringLiteral "loading"
            elif state = 1L then
                JsHeap.stringLiteral "interactive"
            else
                JsHeap.stringLiteral "complete"

        and documentHiddenGetter (_thisArg: JsHeap.Value) =
            JsHeap.bool false

        and documentVisibilityStateGetter (_thisArg: JsHeap.Value) =
            JsHeap.stringLiteral "visible"

        and documentScriptsGetter (_thisArg: JsHeap.Value) =
            tagNameArray (HostDom.nodeHandle 0L) (JsHeap.stringLiteral "script")

        and documentFormsGetter (_thisArg: JsHeap.Value) =
            tagNameArray (HostDom.nodeHandle 0L) (JsHeap.stringLiteral "form")

        and documentImagesGetter (_thisArg: JsHeap.Value) =
            tagNameArray (HostDom.nodeHandle 0L) (JsHeap.stringLiteral "img")

        and documentLinksGetter (_thisArg: JsHeap.Value) =
            tagNameArray (HostDom.nodeHandle 0L) (JsHeap.stringLiteral "a")

        and documentAnchorsGetter (_thisArg: JsHeap.Value) =
            tagNameArray (HostDom.nodeHandle 0L) (JsHeap.stringLiteral "a")

        and documentScrollingElementGetter (_thisArg: JsHeap.Value) =
            let docEl = cachedDocumentElementHandle()
            if HostDom.id docEl > 0L then objectForAnyHandle docEl
            else objectForAnyHandle (cachedDocumentBodyHandle())

        and documentHasFocus (_thisArg: JsHeap.Value) =
            JsHeap.bool (usable (JsHeap.get (documentObject()) (JsHeap.nameLiteral "activeElement")))

        and locationToString (thisArg: JsHeap.Value) =
            JsHeap.toString (locationHrefGetter thisArg)

        and locationHrefGetter (thisArg: JsHeap.Value) =
            let overrideHref = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.locationHref
            if usable overrideHref then JsHeap.toString overrideHref
            else locationComponent 1L

        and locationHrefSetter (thisArg: JsHeap.Value) (href: JsHeap.Value) =
            let text = JsHeap.toString href
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.locationHref text |> ignore
            HostDom.navigate 1L (textChain text) |> ignore
            text

        and locationProtocolGetter (_thisArg: JsHeap.Value) =
            locationComponent 2L

        and locationHostGetter (_thisArg: JsHeap.Value) =
            locationComponent 3L

        and locationHostnameGetter (_thisArg: JsHeap.Value) =
            locationComponent 4L

        and locationPortGetter (_thisArg: JsHeap.Value) =
            locationComponent 5L

        and locationPathnameGetter (_thisArg: JsHeap.Value) =
            locationComponent 6L

        and locationSearchGetter (_thisArg: JsHeap.Value) =
            locationComponent 7L

        and locationHashGetter (_thisArg: JsHeap.Value) =
            locationComponent 8L

        and locationOriginGetter (_thisArg: JsHeap.Value) =
            locationComponent 9L

        and locationAssign (thisArg: JsHeap.Value) (href: JsHeap.Value) =
            locationHrefSetter thisArg href |> ignore
            JsHeap.undefined()

        and locationReplace (thisArg: JsHeap.Value) (href: JsHeap.Value) =
            let text = JsHeap.toString href
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.locationHref text |> ignore
            HostDom.navigate 2L (textChain text) |> ignore
            JsHeap.undefined()

        and locationReload (_thisArg: JsHeap.Value) =
            HostDom.navigate 3L (HostBuffer.none()) |> ignore
            JsHeap.undefined()

        and historyBack (_thisArg: JsHeap.Value) =
            HostDom.history 3L -1L (HostBuffer.none()) |> ignore
            JsHeap.undefined()

        and historyForward (_thisArg: JsHeap.Value) =
            HostDom.history 3L 1L (HostBuffer.none()) |> ignore
            JsHeap.undefined()

        and historyGo (_thisArg: JsHeap.Value) (delta: JsHeap.Value) =
            HostDom.history 3L (numericInt delta) (HostBuffer.none()) |> ignore
            JsHeap.undefined()

        and historyPushState (thisArg: JsHeap.Value) (state: JsHeap.Value) (_title: JsHeap.Value) (url: JsHeap.Value) =
            JsHeap.set thisArg (JsHeap.nameLiteral "state") state |> ignore
            if usable url then
                HostDom.history 1L 0L (textChain (JsHeap.toString url)) |> ignore
            JsHeap.undefined()

        and historyReplaceState (thisArg: JsHeap.Value) (state: JsHeap.Value) (_title: JsHeap.Value) (url: JsHeap.Value) =
            JsHeap.set thisArg (JsHeap.nameLiteral "state") state |> ignore
            if usable url then
                HostDom.history 2L 0L (textChain (JsHeap.toString url)) |> ignore
            JsHeap.undefined()

        and domNodeForHostHandle (_thisArg: JsHeap.Value) (handleValue: JsHeap.Value) =
            if JsHeap.kind handleValue = JsHeap.ValueKind.number then
                objectForAnyHandle (HostDom.nodeHandle (JsHeap.intValue handleValue))
            else
                JsHeap.null_()

        and domHostHandleOf (_thisArg: JsHeap.Value) (value: JsHeap.Value) =
            JsHeap.int (HostDom.id (handleOf value))

        and domScriptDidLoad (_thisArg: JsHeap.Value) (handleValue: JsHeap.Value) =
            if JsHeap.kind handleValue = JsHeap.ValueKind.number then
                objectForAnyHandle (HostDom.nodeHandle (JsHeap.intValue handleValue))
                |> scriptElementDidLoad
                |> ignore
            JsHeap.undefined()

        let globalObj = ensureGlobalAliases()
        resetDomState() |> ignore
        let objectCtor = JsHeap.get globalObj (JsHeap.nameLiteral "Object")
        let objectProtoCandidate = JsHeap.get objectCtor (JsHeap.nameLiteral "prototype")
        let objectPrototype = if usable objectProtoCandidate then objectProtoCandidate else JsHeap.null_()

        HostDom.setNodeForHandleCallback
            (JsHeap.functionValue domNodeForHostHandle (JsHeap.nameLiteral "DOM.nodeForHostHandle"))
        |> ignore
        HostDom.setHostHandleOfCallback
            (JsHeap.functionValue domHostHandleOf (JsHeap.nameLiteral "DOM.hostHandleOf"))
        |> ignore
        HostDom.setScriptDidLoadCallback
            (JsHeap.functionValue domScriptDidLoad (JsHeap.nameLiteral "DOM.scriptDidLoad"))
        |> ignore

        let eventTargetClass =
            JsClass.defineClass<EventTargetBrand, _> (JsHeap.nameLiteral "EventTarget") eventTargetCtor objectPrototype

        let eventTargetPrototypeValue =
            eventTargetClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        let windowClass =
            JsClass.defineClass<WindowBrand, _> (JsHeap.nameLiteral "Window") windowCtor eventTargetPrototypeValue

        let windowPrototypeValue =
            windowClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        JsObjectDef.ofValue<EventTargetBrand> eventTargetPrototypeValue
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "addEventListener")
            (JsHeap.nameLiteral "EventTarget.addEventListener")
            eventTargetAddEventListener
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "removeEventListener")
            (JsHeap.nameLiteral "EventTarget.removeEventListener")
            eventTargetRemoveEventListener
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "dispatchEvent")
            (JsHeap.nameLiteral "EventTarget.dispatchEvent")
            eventTargetDispatchEvent
        |> JsObjectDef.value
        |> ignore

        let domExceptionClass =
            JsClass.defineClass<DOMExceptionBrand, _> (JsHeap.nameLiteral "DOMException") domExceptionCtor objectPrototype
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "INDEX_SIZE_ERR") (JsHeap.int 1L)
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "DOMSTRING_SIZE_ERR") (JsHeap.int 2L)
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "HIERARCHY_REQUEST_ERR") (JsHeap.int 3L)
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "WRONG_DOCUMENT_ERR") (JsHeap.int 4L)
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "INVALID_CHARACTER_ERR") (JsHeap.int 5L)
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "NO_DATA_ALLOWED_ERR") (JsHeap.int 6L)
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "NO_MODIFICATION_ALLOWED_ERR") (JsHeap.int 7L)
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "NOT_FOUND_ERR") (JsHeap.int 8L)
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "NOT_SUPPORTED_ERR") (JsHeap.int 9L)
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "INUSE_ATTRIBUTE_ERR") (JsHeap.int 10L)
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "INVALID_STATE_ERR") (JsHeap.int 11L)
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "SYNTAX_ERR") (JsHeap.int 12L)
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "INVALID_MODIFICATION_ERR") (JsHeap.int 13L)
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "NAMESPACE_ERR") (JsHeap.int 14L)
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "INVALID_ACCESS_ERR") (JsHeap.int 15L)
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "VALIDATION_ERR") (JsHeap.int 16L)
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "TYPE_MISMATCH_ERR") (JsHeap.int 17L)
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "SECURITY_ERR") (JsHeap.int 18L)
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "NETWORK_ERR") (JsHeap.int 19L)
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "ABORT_ERR") (JsHeap.int 20L)
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "URL_MISMATCH_ERR") (JsHeap.int 21L)
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "QUOTA_EXCEEDED_ERR") (JsHeap.int 22L)
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "TIMEOUT_ERR") (JsHeap.int 23L)
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "INVALID_NODE_TYPE_ERR") (JsHeap.int 24L)
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "DATA_CLONE_ERR") (JsHeap.int 25L)

        let domExceptionPrototypeValue =
            domExceptionClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        JsObjectDef.ofValue<DOMExceptionBrand> domExceptionPrototypeValue
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "toString")
            (JsHeap.nameLiteral "DOMException.toString")
            domExceptionToString
        |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "INDEX_SIZE_ERR") (JsHeap.int 1L)
        |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "DOMSTRING_SIZE_ERR") (JsHeap.int 2L)
        |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "HIERARCHY_REQUEST_ERR") (JsHeap.int 3L)
        |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "WRONG_DOCUMENT_ERR") (JsHeap.int 4L)
        |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "INVALID_CHARACTER_ERR") (JsHeap.int 5L)
        |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "NO_DATA_ALLOWED_ERR") (JsHeap.int 6L)
        |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "NO_MODIFICATION_ALLOWED_ERR") (JsHeap.int 7L)
        |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "NOT_FOUND_ERR") (JsHeap.int 8L)
        |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "NOT_SUPPORTED_ERR") (JsHeap.int 9L)
        |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "INUSE_ATTRIBUTE_ERR") (JsHeap.int 10L)
        |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "INVALID_STATE_ERR") (JsHeap.int 11L)
        |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "SYNTAX_ERR") (JsHeap.int 12L)
        |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "INVALID_MODIFICATION_ERR") (JsHeap.int 13L)
        |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "NAMESPACE_ERR") (JsHeap.int 14L)
        |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "INVALID_ACCESS_ERR") (JsHeap.int 15L)
        |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "VALIDATION_ERR") (JsHeap.int 16L)
        |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "TYPE_MISMATCH_ERR") (JsHeap.int 17L)
        |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "SECURITY_ERR") (JsHeap.int 18L)
        |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "NETWORK_ERR") (JsHeap.int 19L)
        |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "ABORT_ERR") (JsHeap.int 20L)
        |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "URL_MISMATCH_ERR") (JsHeap.int 21L)
        |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "QUOTA_EXCEEDED_ERR") (JsHeap.int 22L)
        |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "TIMEOUT_ERR") (JsHeap.int 23L)
        |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "INVALID_NODE_TYPE_ERR") (JsHeap.int 24L)
        |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "DATA_CLONE_ERR") (JsHeap.int 25L)
        |> JsObjectDef.value
        |> ignore

        let eventClass =
            JsClass.defineClass<EventBrand, _> (JsHeap.nameLiteral "Event") eventCtor objectPrototype

        let eventPrototypeValue =
            eventClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        let customEventClass =
            JsClass.defineClass<CustomEventBrand, _> (JsHeap.nameLiteral "CustomEvent") customEventCtor eventPrototypeValue

        let mouseEventClass =
            JsClass.defineClass<MouseEventBrand, _> (JsHeap.nameLiteral "MouseEvent") mouseEventCtor eventPrototypeValue

        let keyboardEventClass =
            JsClass.defineClass<KeyboardEventBrand, _> (JsHeap.nameLiteral "KeyboardEvent") keyboardEventCtor eventPrototypeValue

        let messageEventClass =
            JsClass.defineClass<MessageEventBrand, _> (JsHeap.nameLiteral "MessageEvent") messageEventCtor eventPrototypeValue

        let inputEventClass =
            JsClass.defineClass<InputEventBrand, _> (JsHeap.nameLiteral "InputEvent") inputEventCtor eventPrototypeValue

        let wheelEventClass =
            JsClass.defineClass<WheelEventBrand, _> (JsHeap.nameLiteral "WheelEvent") wheelEventCtor eventPrototypeValue

        let mutationObserverClass =
            JsClass.defineClass<MutationObserverBrand, _> (JsHeap.nameLiteral "MutationObserver") mutationObserverCtor objectPrototype

        let mutationObserverPrototypeValue =
            mutationObserverClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        JsObjectDef.ofValue<MutationObserverBrand> mutationObserverPrototypeValue
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "observe")
            (JsHeap.nameLiteral "MutationObserver.observe")
            mutationObserverObserve
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "disconnect")
            (JsHeap.nameLiteral "MutationObserver.disconnect")
            mutationObserverDisconnect
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "takeRecords")
            (JsHeap.nameLiteral "MutationObserver.takeRecords")
            mutationObserverTakeRecords
        |> JsObjectDef.value
        |> ignore

        let customElementRegistryClass =
            JsClass.defineClass<CustomElementRegistryBrand, _>
                (JsHeap.nameLiteral "CustomElementRegistry")
                customElementRegistryCtor
                objectPrototype

        let customElementRegistryPrototypeValue =
            customElementRegistryClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        JsObjectDef.ofValue<CustomElementRegistryBrand> customElementRegistryPrototypeValue
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "define")
            (JsHeap.nameLiteral "CustomElementRegistry.define")
            customElementRegistryDefine
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "get")
            (JsHeap.nameLiteral "CustomElementRegistry.get")
            customElementRegistryGet
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "whenDefined")
            (JsHeap.nameLiteral "CustomElementRegistry.whenDefined")
            customElementRegistryWhenDefined
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "upgrade")
            (JsHeap.nameLiteral "CustomElementRegistry.upgrade")
            customElementRegistryUpgrade
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "__connectSubtree")
            (JsHeap.nameLiteral "CustomElementRegistry.__connectSubtree")
            customElementRegistryConnectSubtree
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "__hasDefinitions")
            (JsHeap.nameLiteral "CustomElementRegistry.__hasDefinitions")
            customElementRegistryHasDefinitions
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "flush")
            (JsHeap.nameLiteral "CustomElementRegistry.flush")
            customElementRegistryFlush
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "polyfillWrapFlushCallback")
            (JsHeap.nameLiteral "CustomElementRegistry.polyfillWrapFlushCallback")
            customElementRegistryPolyfillWrapFlushCallback
        |> JsObjectDef.value
        |> ignore

        let customElementsObject =
            customElementRegistryCtor (JsHeap.newObjectWithPrototype customElementRegistryPrototypeValue)

        JsHeap.defineOwnData customElementsObject (JsHeap.nameLiteral "ready") (promiseResolveValue (JsHeap.undefined())) |> ignore

        let intersectionObserverClass =
            JsClass.defineClass<IntersectionObserverBrand, _> (JsHeap.nameLiteral "IntersectionObserver") intersectionObserverCtor objectPrototype

        let intersectionObserverPrototypeValue =
            intersectionObserverClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        JsObjectDef.ofValue<IntersectionObserverBrand> intersectionObserverPrototypeValue
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "observe")
            (JsHeap.nameLiteral "IntersectionObserver.observe")
            intersectionObserverObserve
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "unobserve")
            (JsHeap.nameLiteral "IntersectionObserver.unobserve")
            intersectionObserverUnobserve
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "disconnect")
            (JsHeap.nameLiteral "IntersectionObserver.disconnect")
            intersectionObserverDisconnect
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "takeRecords")
            (JsHeap.nameLiteral "IntersectionObserver.takeRecords")
            intersectionObserverTakeRecords
        |> JsObjectDef.value
        |> ignore

        let intersectionObserverEntryClass =
            JsClass.defineClass<IntersectionObserverEntryBrand, _>
                (JsHeap.nameLiteral "IntersectionObserverEntry")
                intersectionObserverEntryCtor
                objectPrototype

        let intersectionObserverEntryPrototypeValue =
            intersectionObserverEntryClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        JsObjectDef.ofValue<IntersectionObserverEntryBrand> intersectionObserverEntryPrototypeValue
        |> JsObjectDef.defineData (JsHeap.nameLiteral "time") (JsHeap.int 0L)
        |> JsObjectDef.defineData (JsHeap.nameLiteral "target") (JsHeap.undefined())
        |> JsObjectDef.defineData (JsHeap.nameLiteral "rootBounds") (JsHeap.null_())
        |> JsObjectDef.defineData (JsHeap.nameLiteral "boundingClientRect") (JsHeap.undefined())
        |> JsObjectDef.defineData (JsHeap.nameLiteral "intersectionRect") (JsHeap.undefined())
        |> JsObjectDef.defineData (JsHeap.nameLiteral "isIntersecting") (JsHeap.bool false)
        |> JsObjectDef.defineData (JsHeap.nameLiteral "intersectionRatio") (JsHeap.int 0L)
        |> JsObjectDef.value
        |> ignore

        let animationTimelineClass =
            JsClass.defineClass<AnimationTimelineBrand, _> (JsHeap.nameLiteral "AnimationTimeline") animationTimelineCtor objectPrototype

        let animationTimelinePrototypeValue =
            animationTimelineClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        JsObjectDef.ofValue<AnimationTimelineBrand> animationTimelinePrototypeValue
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "currentTime")
            (JsHeap.functionValue animationTimelineCurrentTimeGetter (JsHeap.nameLiteral "AnimationTimeline.currentTime.get"))
            true
            true
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "getAnimations")
            (JsHeap.nameLiteral "AnimationTimeline.getAnimations")
            animationTimelineGetAnimations
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "play")
            (JsHeap.nameLiteral "AnimationTimeline.play")
            animationTimelinePlay
        |> JsObjectDef.value
        |> ignore

        let documentTimelineClass =
            JsClass.defineClass<DocumentTimelineBrand, _>
                (JsHeap.nameLiteral "DocumentTimeline")
                documentTimelineCtor
                animationTimelinePrototypeValue

        let animationEffectClass =
            JsClass.defineClass<AnimationEffectBrand, _> (JsHeap.nameLiteral "AnimationEffect") animationEffectCtor objectPrototype

        let animationEffectPrototypeValue =
            animationEffectClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        JsObjectDef.ofValue<AnimationEffectBrand> animationEffectPrototypeValue
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "getTiming")
            (JsHeap.nameLiteral "AnimationEffect.getTiming")
            keyframeEffectGetTiming
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "getComputedTiming")
            (JsHeap.nameLiteral "AnimationEffect.getComputedTiming")
            keyframeEffectGetComputedTiming
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "updateTiming")
            (JsHeap.nameLiteral "AnimationEffect.updateTiming")
            keyframeEffectUpdateTiming
        |> JsObjectDef.value
        |> ignore

        let keyframeEffectClass =
            JsClass.defineClass<KeyframeEffectBrand, _> (JsHeap.nameLiteral "KeyframeEffect") keyframeEffectCtor animationEffectPrototypeValue

        let keyframeEffectPrototypeValue =
            keyframeEffectClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        JsObjectDef.ofValue<KeyframeEffectBrand> keyframeEffectPrototypeValue
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "getTiming")
            (JsHeap.nameLiteral "KeyframeEffect.getTiming")
            keyframeEffectGetTiming
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "getComputedTiming")
            (JsHeap.nameLiteral "KeyframeEffect.getComputedTiming")
            keyframeEffectGetComputedTiming
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "getKeyframes")
            (JsHeap.nameLiteral "KeyframeEffect.getKeyframes")
            keyframeEffectGetKeyframes
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "setKeyframes")
            (JsHeap.nameLiteral "KeyframeEffect.setKeyframes")
            keyframeEffectSetKeyframes
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "updateTiming")
            (JsHeap.nameLiteral "KeyframeEffect.updateTiming")
            keyframeEffectUpdateTiming
        |> JsObjectDef.value
        |> ignore

        let animationClass =
            JsClass.defineClass<AnimationBrand, _> (JsHeap.nameLiteral "Animation") animationCtor eventTargetPrototypeValue

        let animationPrototypeValue =
            animationClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        JsObjectDef.ofValue<AnimationBrand> animationPrototypeValue
        |> JsObjectDef.defineAccessor
            (JsHeap.nameLiteral "currentTime")
            (JsHeap.functionValue animationCurrentTimeGetter (JsHeap.nameLiteral "Animation.currentTime.get"))
            (JsHeap.functionValue animationCurrentTimeSetter (JsHeap.nameLiteral "Animation.currentTime.set"))
            true
            true
        |> JsObjectDef.defineData (JsHeap.nameLiteral "startTime") (JsHeap.null_())
        |> JsObjectDef.defineData (JsHeap.nameLiteral "playbackRate") (JsHeap.int 1L)
        |> JsObjectDef.defineData (JsHeap.nameLiteral "playState") (JsHeap.stringLiteral "idle")
        |> JsObjectDef.defineData (JsHeap.nameLiteral "pending") (JsHeap.bool false)
        |> JsObjectDef.defineData (JsHeap.nameLiteral "replaceState") (JsHeap.stringLiteral "active")
        |> JsObjectDef.defineData (JsHeap.nameLiteral "onfinish") (JsHeap.null_())
        |> JsObjectDef.defineData (JsHeap.nameLiteral "oncancel") (JsHeap.null_())
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "play") (JsHeap.nameLiteral "Animation.play") animationPlay
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "pause") (JsHeap.nameLiteral "Animation.pause") animationPause
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "reverse") (JsHeap.nameLiteral "Animation.reverse") animationReverse
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "cancel") (JsHeap.nameLiteral "Animation.cancel") animationCancel
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "finish") (JsHeap.nameLiteral "Animation.finish") animationFinish
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "updatePlaybackRate")
            (JsHeap.nameLiteral "Animation.updatePlaybackRate")
            animationUpdatePlaybackRate
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "persist") (JsHeap.nameLiteral "Animation.persist") animationNoop0
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "commitStyles")
            (JsHeap.nameLiteral "Animation.commitStyles")
            animationCommitStyles
        |> JsObjectDef.value
        |> ignore

        let mediaSourceClass =
            JsClass.defineClass<MediaSourceBrand, _> (JsHeap.nameLiteral "MediaSource") mediaSourceCtor eventTargetPrototypeValue
            |> JsClass.defineNamedStaticMethod
                (JsHeap.nameLiteral "isTypeSupported")
                (JsHeap.nameLiteral "MediaSource.isTypeSupported")
                mediaSourceIsTypeSupported

        let mediaSourcePrototypeValue =
            mediaSourceClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        JsObjectDef.ofValue<MediaSourceBrand> mediaSourcePrototypeValue
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "addSourceBuffer")
            (JsHeap.nameLiteral "MediaSource.addSourceBuffer")
            mediaSourceAddSourceBuffer
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "removeSourceBuffer")
            (JsHeap.nameLiteral "MediaSource.removeSourceBuffer")
            mediaSourceRemoveSourceBuffer
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "endOfStream")
            (JsHeap.nameLiteral "MediaSource.endOfStream")
            mediaSourceEndOfStream
        |> JsObjectDef.value
        |> ignore

        let sourceBufferClass =
            JsClass.defineClass<SourceBufferBrand, _> (JsHeap.nameLiteral "SourceBuffer") sourceBufferCtor eventTargetPrototypeValue

        let sourceBufferPrototypeValue =
            sourceBufferClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        JsObjectDef.ofValue<SourceBufferBrand> sourceBufferPrototypeValue
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "appendBuffer")
            (JsHeap.nameLiteral "SourceBuffer.appendBuffer")
            sourceBufferAppendBuffer
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "remove")
            (JsHeap.nameLiteral "SourceBuffer.remove")
            sourceBufferRemove
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "abort")
            (JsHeap.nameLiteral "SourceBuffer.abort")
            sourceBufferAbort
        |> JsObjectDef.value
        |> ignore

        let urlSearchParamsClass =
            JsClass.defineClass<URLSearchParamsBrand, _> (JsHeap.nameLiteral "URLSearchParams") urlSearchParamsCtor objectPrototype

        let urlSearchParamsPrototypeValue =
            urlSearchParamsClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        JsObjectDef.ofValue<URLSearchParamsBrand> urlSearchParamsPrototypeValue
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "get")
            (JsHeap.nameLiteral "URLSearchParams.get")
            urlSearchParamsGet
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "getAll")
            (JsHeap.nameLiteral "URLSearchParams.getAll")
            urlSearchParamsGetAll
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "has")
            (JsHeap.nameLiteral "URLSearchParams.has")
            urlSearchParamsHas
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "set")
            (JsHeap.nameLiteral "URLSearchParams.set")
            urlSearchParamsSet
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "append")
            (JsHeap.nameLiteral "URLSearchParams.append")
            urlSearchParamsAppend
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "delete")
            (JsHeap.nameLiteral "URLSearchParams.delete")
            urlSearchParamsDelete
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "forEach")
            (JsHeap.nameLiteral "URLSearchParams.forEach")
            urlSearchParamsForEach
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "entries")
            (JsHeap.nameLiteral "URLSearchParams.entries")
            urlSearchParamsEntriesMethod
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "keys")
            (JsHeap.nameLiteral "URLSearchParams.keys")
            urlSearchParamsKeys
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "values")
            (JsHeap.nameLiteral "URLSearchParams.values")
            urlSearchParamsValues
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "toString")
            (JsHeap.nameLiteral "URLSearchParams.toString")
            urlSearchParamsToString
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "sort")
            (JsHeap.nameLiteral "URLSearchParams.sort")
            urlSearchParamsSort
        |> JsObjectDef.value
        |> ignore

        let formDataClass =
            JsClass.defineClass<FormDataBrand, _> (JsHeap.nameLiteral "FormData") formDataCtor objectPrototype

        let formDataPrototypeValue =
            formDataClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        JsObjectDef.ofValue<FormDataBrand> formDataPrototypeValue
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "append")
            (JsHeap.nameLiteral "FormData.append")
            formDataAppend
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "delete")
            (JsHeap.nameLiteral "FormData.delete")
            formDataDelete
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "get")
            (JsHeap.nameLiteral "FormData.get")
            formDataGet
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "getAll")
            (JsHeap.nameLiteral "FormData.getAll")
            formDataGetAll
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "has")
            (JsHeap.nameLiteral "FormData.has")
            formDataHas
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "set")
            (JsHeap.nameLiteral "FormData.set")
            formDataSet
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "entries")
            (JsHeap.nameLiteral "FormData.entries")
            formDataEntriesMethod
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "keys")
            (JsHeap.nameLiteral "FormData.keys")
            formDataKeys
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "values")
            (JsHeap.nameLiteral "FormData.values")
            formDataValues
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "forEach")
            (JsHeap.nameLiteral "FormData.forEach")
            formDataForEach
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "toString")
            (JsHeap.nameLiteral "FormData.toString")
            formDataToString
        |> JsObjectDef.value
        |> ignore

        let urlClass =
            JsClass.defineClass<URLBrand, _> (JsHeap.nameLiteral "URL") urlCtor objectPrototype
            |> JsClass.defineNamedStaticMethod
                (JsHeap.nameLiteral "createObjectURL")
                (JsHeap.nameLiteral "URL.createObjectURL")
                urlCreateObjectURL
            |> JsClass.defineNamedStaticMethod
                (JsHeap.nameLiteral "revokeObjectURL")
                (JsHeap.nameLiteral "URL.revokeObjectURL")
                urlRevokeObjectURL

        let urlPrototypeValue =
            urlClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        JsObjectDef.ofValue<URLBrand> urlPrototypeValue
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "toString")
            (JsHeap.nameLiteral "URL.toString")
            urlToString
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "toJSON")
            (JsHeap.nameLiteral "URL.toJSON")
            urlToString
        |> JsObjectDef.value
        |> ignore

        let blobClass =
            JsClass.defineClass<BlobBrand, _> (JsHeap.nameLiteral "Blob") blobCtor objectPrototype

        let blobPrototypeValue =
            blobClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        JsObjectDef.ofValue<BlobBrand> blobPrototypeValue
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "text")
            (JsHeap.nameLiteral "Blob.text")
            blobText
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "arrayBuffer")
            (JsHeap.nameLiteral "Blob.arrayBuffer")
            blobArrayBuffer
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "slice")
            (JsHeap.nameLiteral "Blob.slice")
            blobSlice
        |> JsObjectDef.value
        |> ignore

        let fileClass =
            JsClass.defineClass<FileBrand, _> (JsHeap.nameLiteral "File") fileCtor blobPrototypeValue

        let fileReaderClass =
            JsClass.defineClass<FileReaderBrand, _> (JsHeap.nameLiteral "FileReader") fileReaderCtor eventTargetPrototypeValue
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "EMPTY") (JsHeap.int 0L)
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "LOADING") (JsHeap.int 1L)
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "DONE") (JsHeap.int 2L)

        let fileReaderPrototypeValue =
            fileReaderClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        JsObjectDef.ofValue<FileReaderBrand> fileReaderPrototypeValue
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "readAsText")
            (JsHeap.nameLiteral "FileReader.readAsText")
            fileReaderReadAsText
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "readAsDataURL")
            (JsHeap.nameLiteral "FileReader.readAsDataURL")
            fileReaderReadAsDataUrl
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "readAsArrayBuffer")
            (JsHeap.nameLiteral "FileReader.readAsArrayBuffer")
            fileReaderReadAsArrayBuffer
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "abort")
            (JsHeap.nameLiteral "FileReader.abort")
            fileReaderAbort
        |> JsObjectDef.value
        |> ignore

        let domParserClass =
            JsClass.defineClass<DOMParserBrand, _> (JsHeap.nameLiteral "DOMParser") domParserCtor objectPrototype

        let domParserPrototypeValue =
            domParserClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        JsObjectDef.ofValue<DOMParserBrand> domParserPrototypeValue
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "parseFromString")
            (JsHeap.nameLiteral "DOMParser.parseFromString")
            domParserParseFromString
        |> JsObjectDef.value
        |> ignore

        let xmlSerializerClass =
            JsClass.defineClass<XMLSerializerBrand, _> (JsHeap.nameLiteral "XMLSerializer") xmlSerializerCtor objectPrototype

        let xmlSerializerPrototypeValue =
            xmlSerializerClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        JsObjectDef.ofValue<XMLSerializerBrand> xmlSerializerPrototypeValue
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "serializeToString")
            (JsHeap.nameLiteral "XMLSerializer.serializeToString")
            xmlSerializerSerializeToString
        |> JsObjectDef.value
        |> ignore

        let textEncoderClass =
            JsClass.defineClass<TextEncoderBrand, _> (JsHeap.nameLiteral "TextEncoder") textEncoderCtor objectPrototype

        let textEncoderPrototypeValue =
            textEncoderClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        JsObjectDef.ofValue<TextEncoderBrand> textEncoderPrototypeValue
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "encode")
            (JsHeap.nameLiteral "TextEncoder.encode")
            textEncoderEncode
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "encodeInto")
            (JsHeap.nameLiteral "TextEncoder.encodeInto")
            textEncoderEncodeInto
        |> JsObjectDef.value
        |> ignore

        let textDecoderClass =
            JsClass.defineClass<TextDecoderBrand, _> (JsHeap.nameLiteral "TextDecoder") textDecoderCtor objectPrototype

        let textDecoderPrototypeValue =
            textDecoderClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        JsObjectDef.ofValue<TextDecoderBrand> textDecoderPrototypeValue
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "decode")
            (JsHeap.nameLiteral "TextDecoder.decode")
            textDecoderDecode
        |> JsObjectDef.value
        |> ignore

        let abortControllerClass =
            JsClass.defineClass<AbortControllerBrand, _> (JsHeap.nameLiteral "AbortController") abortControllerCtor objectPrototype

        let abortControllerPrototypeValue =
            abortControllerClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        JsObjectDef.ofValue<AbortControllerBrand> abortControllerPrototypeValue
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "abort")
            (JsHeap.nameLiteral "AbortController.abort")
            abortControllerAbort
        |> JsObjectDef.value
        |> ignore

        let abortSignalClass =
            JsClass.defineClass<AbortSignalBrand, _> (JsHeap.nameLiteral "AbortSignal") abortSignalCtor eventTargetPrototypeValue
            |> JsClass.defineNamedStaticMethod (JsHeap.nameLiteral "abort") (JsHeap.nameLiteral "AbortSignal.abort") abortSignalAbort
            |> JsClass.defineNamedStaticMethod (JsHeap.nameLiteral "timeout") (JsHeap.nameLiteral "AbortSignal.timeout") abortSignalTimeout
            |> JsClass.defineNamedStaticMethod (JsHeap.nameLiteral "any") (JsHeap.nameLiteral "AbortSignal.any") abortSignalAny

        let abortSignalPrototypeValue =
            abortSignalClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        JsObjectDef.ofValue<AbortSignalBrand> abortSignalPrototypeValue
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "throwIfAborted")
            (JsHeap.nameLiteral "AbortSignal.throwIfAborted")
            abortSignalThrowIfAborted
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "addEventListener")
            (JsHeap.nameLiteral "AbortSignal.addEventListener")
            noop2
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "removeEventListener")
            (JsHeap.nameLiteral "AbortSignal.removeEventListener")
            noop2
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "dispatchEvent")
            (JsHeap.nameLiteral "AbortSignal.dispatchEvent")
            returnFalse0
        |> JsObjectDef.value
        |> ignore

        let canvas2dClass =
            JsClass.defineClass<CanvasRenderingContext2DBrand, _> (JsHeap.nameLiteral "CanvasRenderingContext2D") canvas2dCtor objectPrototype

        let canvas2dPrototypeValue =
            canvas2dClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        JsObjectDef.ofValue<CanvasRenderingContext2DBrand> canvas2dPrototypeValue
        |> JsObjectDef.defineAccessor
            (JsHeap.nameLiteral "fillStyle")
            (JsHeap.functionValue canvasFillStyleGetter (JsHeap.nameLiteral "CanvasRenderingContext2D.fillStyle.get"))
            (JsHeap.functionValue canvasFillStyleSetter (JsHeap.nameLiteral "CanvasRenderingContext2D.fillStyle.set"))
            true
            true
        |> JsObjectDef.defineAccessor
            (JsHeap.nameLiteral "strokeStyle")
            (JsHeap.functionValue canvasStrokeStyleGetter (JsHeap.nameLiteral "CanvasRenderingContext2D.strokeStyle.get"))
            (JsHeap.functionValue canvasStrokeStyleSetter (JsHeap.nameLiteral "CanvasRenderingContext2D.strokeStyle.set"))
            true
            true
        |> JsObjectDef.defineAccessor
            (JsHeap.nameLiteral "lineWidth")
            (JsHeap.functionValue canvasLineWidthGetter (JsHeap.nameLiteral "CanvasRenderingContext2D.lineWidth.get"))
            (JsHeap.functionValue canvasLineWidthSetter (JsHeap.nameLiteral "CanvasRenderingContext2D.lineWidth.set"))
            true
            true
        |> JsObjectDef.defineAccessor
            (JsHeap.nameLiteral "globalAlpha")
            (JsHeap.functionValue canvasGlobalAlphaGetter (JsHeap.nameLiteral "CanvasRenderingContext2D.globalAlpha.get"))
            (JsHeap.functionValue canvasGlobalAlphaSetter (JsHeap.nameLiteral "CanvasRenderingContext2D.globalAlpha.set"))
            true
            true
        |> JsObjectDef.defineAccessor
            (JsHeap.nameLiteral "font")
            (JsHeap.functionValue canvasFontGetter (JsHeap.nameLiteral "CanvasRenderingContext2D.font.get"))
            (JsHeap.functionValue canvasFontSetter (JsHeap.nameLiteral "CanvasRenderingContext2D.font.set"))
            true
            true
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "fillRect")
            (JsHeap.nameLiteral "CanvasRenderingContext2D.fillRect")
            canvasFillRect
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "strokeRect")
            (JsHeap.nameLiteral "CanvasRenderingContext2D.strokeRect")
            canvasStrokeRect
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "clearRect")
            (JsHeap.nameLiteral "CanvasRenderingContext2D.clearRect")
            canvasClearRect
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "beginPath")
            (JsHeap.nameLiteral "CanvasRenderingContext2D.beginPath")
            canvasBeginPath
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "moveTo")
            (JsHeap.nameLiteral "CanvasRenderingContext2D.moveTo")
            canvasMoveTo
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "lineTo")
            (JsHeap.nameLiteral "CanvasRenderingContext2D.lineTo")
            canvasLineTo
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "closePath")
            (JsHeap.nameLiteral "CanvasRenderingContext2D.closePath")
            canvasClosePath
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "fill")
            (JsHeap.nameLiteral "CanvasRenderingContext2D.fill")
            canvasFill
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "stroke")
            (JsHeap.nameLiteral "CanvasRenderingContext2D.stroke")
            canvasStroke
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "arc")
            (JsHeap.nameLiteral "CanvasRenderingContext2D.arc")
            canvasArc
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "rect")
            (JsHeap.nameLiteral "CanvasRenderingContext2D.rect")
            canvasRect
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "quadraticCurveTo")
            (JsHeap.nameLiteral "CanvasRenderingContext2D.quadraticCurveTo")
            canvasQuadraticCurveTo
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "bezierCurveTo")
            (JsHeap.nameLiteral "CanvasRenderingContext2D.bezierCurveTo")
            canvasBezierCurveTo
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "save")
            (JsHeap.nameLiteral "CanvasRenderingContext2D.save")
            canvasSave
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "restore")
            (JsHeap.nameLiteral "CanvasRenderingContext2D.restore")
            canvasRestore
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "translate")
            (JsHeap.nameLiteral "CanvasRenderingContext2D.translate")
            canvasTranslate
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "rotate")
            (JsHeap.nameLiteral "CanvasRenderingContext2D.rotate")
            canvasRotate
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "scale")
            (JsHeap.nameLiteral "CanvasRenderingContext2D.scale")
            canvasScale
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "setTransform")
            (JsHeap.nameLiteral "CanvasRenderingContext2D.setTransform")
            canvasSetTransform
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "resetTransform")
            (JsHeap.nameLiteral "CanvasRenderingContext2D.resetTransform")
            canvasResetTransform
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "fillText")
            (JsHeap.nameLiteral "CanvasRenderingContext2D.fillText")
            canvasFillText
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "measureText")
            (JsHeap.nameLiteral "CanvasRenderingContext2D.measureText")
            canvasMeasureText
        |> JsObjectDef.value
        |> ignore

        JsObjectDef.ofValue<EventBrand> eventPrototypeValue
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "preventDefault")
            (JsHeap.nameLiteral "Event.preventDefault")
            eventPreventDefault
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "stopPropagation")
            (JsHeap.nameLiteral "Event.stopPropagation")
            eventStopPropagation
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "stopImmediatePropagation")
            (JsHeap.nameLiteral "Event.stopImmediatePropagation")
            eventStopImmediatePropagation
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "composedPath")
            (JsHeap.nameLiteral "Event.composedPath")
            eventComposedPath
        |> JsObjectDef.value
        |> ignore

        let nodeClass =
            JsClass.defineClass<NodeBrand, _> (JsHeap.nameLiteral "Node") nodeCtor eventTargetPrototypeValue
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "ELEMENT_NODE") (JsHeap.int 1L)
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "TEXT_NODE") (JsHeap.int 3L)
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "COMMENT_NODE") (JsHeap.int 8L)
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "DOCUMENT_NODE") (JsHeap.int 9L)
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "DOCUMENT_FRAGMENT_NODE") (JsHeap.int 11L)

        let nodePrototypeValue =
            nodeClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        JsObjectDef.ofValue<NodeBrand> nodePrototypeValue
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "appendChild")
            (JsHeap.nameLiteral "Node.appendChild")
            nodeAppendChild
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "removeChild")
            (JsHeap.nameLiteral "Node.removeChild")
            nodeRemoveChild
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "insertBefore")
            (JsHeap.nameLiteral "Node.insertBefore")
            nodeInsertBefore
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "replaceChild")
            (JsHeap.nameLiteral "Node.replaceChild")
            nodeReplaceChild
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "cloneNode")
            (JsHeap.nameLiteral "Node.cloneNode")
            nodeCloneNode
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "contains")
            (JsHeap.nameLiteral "Node.contains")
            nodeContains
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "getRootNode")
            (JsHeap.nameLiteral "Node.getRootNode")
            nodeGetRootNode
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "childNodes")
            (JsHeap.functionValue nodeChildNodesGetter (JsHeap.nameLiteral "Node.childNodes.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "parentNode")
            (JsHeap.functionValue nodeParentNodeGetter (JsHeap.nameLiteral "Node.parentNode.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "parentElement")
            (JsHeap.functionValue nodeParentElementGetter (JsHeap.nameLiteral "Node.parentElement.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "ownerDocument")
            (JsHeap.functionValue nodeOwnerDocumentGetter (JsHeap.nameLiteral "Node.ownerDocument.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "firstChild")
            (JsHeap.functionValue nodeFirstChildGetter (JsHeap.nameLiteral "Node.firstChild.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "lastChild")
            (JsHeap.functionValue nodeLastChildGetter (JsHeap.nameLiteral "Node.lastChild.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "nextSibling")
            (JsHeap.functionValue nodeNextSiblingGetter (JsHeap.nameLiteral "Node.nextSibling.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "previousSibling")
            (JsHeap.functionValue nodePreviousSiblingGetter (JsHeap.nameLiteral "Node.previousSibling.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "nodeType")
            (JsHeap.functionValue nodeTypeGetter (JsHeap.nameLiteral "Node.nodeType.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "nodeName")
            (JsHeap.functionValue nodeNameGetter (JsHeap.nameLiteral "Node.nodeName.get"))
            true
            true
        |> JsObjectDef.defineAccessor
            (JsHeap.nameLiteral "nodeValue")
            (JsHeap.functionValue nodeValueGetter (JsHeap.nameLiteral "Node.nodeValue.get"))
            (JsHeap.functionValue nodeValueSetter (JsHeap.nameLiteral "Node.nodeValue.set"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "isConnected")
            (JsHeap.functionValue nodeIsConnectedGetter (JsHeap.nameLiteral "Node.isConnected.get"))
            true
            true
        |> JsObjectDef.defineAccessor
            (JsHeap.nameLiteral "textContent")
            (JsHeap.functionValue nodeTextContentGetter (JsHeap.nameLiteral "Node.textContent.get"))
            (JsHeap.functionValue nodeTextContentSetter (JsHeap.nameLiteral "Node.textContent.set"))
            true
            true
        |> JsObjectDef.value
        |> ignore

        let elementClass =
            JsClass.defineClass<ElementBrand, _> (JsHeap.nameLiteral "Element") elementCtor nodePrototypeValue

        let elementPrototypeValue =
            elementClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        let htmlElementClass =
            JsClass.defineClass<HTMLElementBrand, _> (JsHeap.nameLiteral "HTMLElement") htmlElementConstructorImpl elementPrototypeValue

        let htmlElementPrototypeValue =
            htmlElementClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        let htmlElementConstructor =
            JsClass.classConstructor htmlElementClass

        let htmlMediaElementClass =
            JsClass.defineClass<HTMLMediaElementBrand, _> (JsHeap.nameLiteral "HTMLMediaElement") htmlMediaElementConstructorImpl htmlElementPrototypeValue

        let htmlMediaElementPrototypeValue =
            htmlMediaElementClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        let htmlMediaElementConstructor =
            JsClass.classConstructor htmlMediaElementClass

        let htmlVideoElementClass =
            JsClass.defineClass<HTMLVideoElementBrand, _> (JsHeap.nameLiteral "HTMLVideoElement") htmlVideoElementConstructorImpl htmlMediaElementPrototypeValue

        let htmlVideoElementPrototypeValue =
            htmlVideoElementClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        let htmlVideoElementConstructor =
            JsClass.classConstructor htmlVideoElementClass

        let htmlAudioElementClass =
            JsClass.defineClass<HTMLAudioElementBrand, _> (JsHeap.nameLiteral "HTMLAudioElement") htmlAudioElementConstructorImpl htmlMediaElementPrototypeValue

        let htmlAudioElementPrototypeValue =
            htmlAudioElementClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        let htmlAudioElementConstructor =
            JsClass.classConstructor htmlAudioElementClass

        let audioConstructorValue =
            JsHeap.functionValue audioConstructor (JsHeap.nameLiteral "Audio")

        JsHeap.defineOwnData audioConstructorValue (JsHeap.nameLiteral "prototype") htmlAudioElementPrototypeValue |> ignore

        JsObjectDef.ofValue<ElementBrand> elementPrototypeValue
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "setAttribute")
            (JsHeap.nameLiteral "Element.setAttribute")
            elementSetAttribute
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "setAttributeNS")
            (JsHeap.nameLiteral "Element.setAttributeNS")
            elementSetAttributeNS
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "getAttribute")
            (JsHeap.nameLiteral "Element.getAttribute")
            elementGetAttribute
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "getAttributeNS")
            (JsHeap.nameLiteral "Element.getAttributeNS")
            elementGetAttributeNS
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "getAttributeNames")
            (JsHeap.nameLiteral "Element.getAttributeNames")
            elementGetAttributeNames
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "hasAttributes")
            (JsHeap.nameLiteral "Element.hasAttributes")
            elementHasAttributes
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "hasAttribute")
            (JsHeap.nameLiteral "Element.hasAttribute")
            elementHasAttribute
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "hasAttributeNS")
            (JsHeap.nameLiteral "Element.hasAttributeNS")
            elementHasAttributeNS
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "removeAttribute")
            (JsHeap.nameLiteral "Element.removeAttribute")
            elementRemoveAttribute
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "removeAttributeNS")
            (JsHeap.nameLiteral "Element.removeAttributeNS")
            elementRemoveAttributeNS
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "setStyle")
            (JsHeap.nameLiteral "Element.setStyle")
            elementSetStyle
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "querySelector")
            (JsHeap.nameLiteral "Element.querySelector")
            elementQuerySelector
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "querySelectorAll")
            (JsHeap.nameLiteral "Element.querySelectorAll")
            elementQuerySelectorAll
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "getElementsByClassName")
            (JsHeap.nameLiteral "Element.getElementsByClassName")
            elementGetElementsByClassName
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "getElementsByTagName")
            (JsHeap.nameLiteral "Element.getElementsByTagName")
            elementGetElementsByTagName
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "matches")
            (JsHeap.nameLiteral "Element.matches")
            elementMatches
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "closest")
            (JsHeap.nameLiteral "Element.closest")
            elementClosest
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "insertAdjacentHTML")
            (JsHeap.nameLiteral "Element.insertAdjacentHTML")
            elementInsertAdjacentHtml
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "getContext")
            (JsHeap.nameLiteral "HTMLCanvasElement.getContext")
            elementGetContext
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "animate")
            (JsHeap.nameLiteral "Element.animate")
            elementAnimate
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "getAnimations")
            (JsHeap.nameLiteral "Element.getAnimations")
            elementGetAnimations
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "attachShadow")
            (JsHeap.nameLiteral "Element.attachShadow")
            elementAttachShadow
        |> JsObjectDef.defineAccessor
            (JsHeap.nameLiteral "id")
            (JsHeap.functionValue elementIdGetter (JsHeap.nameLiteral "Element.id.get"))
            (JsHeap.functionValue elementIdSetter (JsHeap.nameLiteral "Element.id.set"))
            true
            true
        |> JsObjectDef.defineAccessor
            (JsHeap.nameLiteral "className")
            (JsHeap.functionValue elementClassNameGetter (JsHeap.nameLiteral "Element.className.get"))
            (JsHeap.functionValue elementClassNameSetter (JsHeap.nameLiteral "Element.className.set"))
            true
            true
        |> JsObjectDef.defineAccessor
            (JsHeap.nameLiteral "src")
            (JsHeap.functionValue elementSrcGetter (JsHeap.nameLiteral "Element.src.get"))
            (JsHeap.functionValue elementSrcSetter (JsHeap.nameLiteral "Element.src.set"))
            true
            true
        |> JsObjectDef.defineAccessor
            (JsHeap.nameLiteral "href")
            (JsHeap.functionValue elementHrefGetter (JsHeap.nameLiteral "Element.href.get"))
            (JsHeap.functionValue elementHrefSetter (JsHeap.nameLiteral "Element.href.set"))
            true
            true
        |> JsObjectDef.defineAccessor
            (JsHeap.nameLiteral "value")
            (JsHeap.functionValue elementValueGetter (JsHeap.nameLiteral "Element.value.get"))
            (JsHeap.functionValue elementValueSetter (JsHeap.nameLiteral "Element.value.set"))
            true
            true
        |> JsObjectDef.defineAccessor
            (JsHeap.nameLiteral "type")
            (JsHeap.functionValue elementTypeGetter (JsHeap.nameLiteral "Element.type.get"))
            (JsHeap.functionValue elementTypeSetter (JsHeap.nameLiteral "Element.type.set"))
            true
            true
        |> JsObjectDef.defineAccessor
            (JsHeap.nameLiteral "rel")
            (JsHeap.functionValue elementRelGetter (JsHeap.nameLiteral "Element.rel.get"))
            (JsHeap.functionValue elementRelSetter (JsHeap.nameLiteral "Element.rel.set"))
            true
            true
        |> JsObjectDef.defineAccessor
            (JsHeap.nameLiteral "name")
            (JsHeap.functionValue elementNameGetter (JsHeap.nameLiteral "Element.name.get"))
            (JsHeap.functionValue elementNameSetter (JsHeap.nameLiteral "Element.name.set"))
            true
            true
        |> JsObjectDef.defineAccessor
            (JsHeap.nameLiteral "title")
            (JsHeap.functionValue elementTitleGetter (JsHeap.nameLiteral "Element.title.get"))
            (JsHeap.functionValue elementTitleSetter (JsHeap.nameLiteral "Element.title.set"))
            true
            true
        |> JsObjectDef.defineAccessor
            (JsHeap.nameLiteral "alt")
            (JsHeap.functionValue elementAltGetter (JsHeap.nameLiteral "Element.alt.get"))
            (JsHeap.functionValue elementAltSetter (JsHeap.nameLiteral "Element.alt.set"))
            true
            true
        |> JsObjectDef.defineAccessor
            (JsHeap.nameLiteral "placeholder")
            (JsHeap.functionValue elementPlaceholderGetter (JsHeap.nameLiteral "Element.placeholder.get"))
            (JsHeap.functionValue elementPlaceholderSetter (JsHeap.nameLiteral "Element.placeholder.set"))
            true
            true
        |> JsObjectDef.defineAccessor
            (JsHeap.nameLiteral "disabled")
            (JsHeap.functionValue elementDisabledGetter (JsHeap.nameLiteral "Element.disabled.get"))
            (JsHeap.functionValue elementDisabledSetter (JsHeap.nameLiteral "Element.disabled.set"))
            true
            true
        |> JsObjectDef.defineAccessor
            (JsHeap.nameLiteral "checked")
            (JsHeap.functionValue elementCheckedGetter (JsHeap.nameLiteral "Element.checked.get"))
            (JsHeap.functionValue elementCheckedSetter (JsHeap.nameLiteral "Element.checked.set"))
            true
            true
        |> JsObjectDef.defineAccessor
            (JsHeap.nameLiteral "selected")
            (JsHeap.functionValue elementSelectedGetter (JsHeap.nameLiteral "Element.selected.get"))
            (JsHeap.functionValue elementSelectedSetter (JsHeap.nameLiteral "Element.selected.set"))
            true
            true
        |> JsObjectDef.defineAccessor
            (JsHeap.nameLiteral "multiple")
            (JsHeap.functionValue elementMultipleGetter (JsHeap.nameLiteral "Element.multiple.get"))
            (JsHeap.functionValue elementMultipleSetter (JsHeap.nameLiteral "Element.multiple.set"))
            true
            true
        |> JsObjectDef.defineAccessor
            (JsHeap.nameLiteral "required")
            (JsHeap.functionValue elementRequiredGetter (JsHeap.nameLiteral "Element.required.get"))
            (JsHeap.functionValue elementRequiredSetter (JsHeap.nameLiteral "Element.required.set"))
            true
            true
        |> JsObjectDef.defineAccessor
            (JsHeap.nameLiteral "async")
            (JsHeap.functionValue elementAsyncGetter (JsHeap.nameLiteral "Element.async.get"))
            (JsHeap.functionValue elementAsyncSetter (JsHeap.nameLiteral "Element.async.set"))
            true
            true
        |> JsObjectDef.defineAccessor
            (JsHeap.nameLiteral "defer")
            (JsHeap.functionValue elementDeferGetter (JsHeap.nameLiteral "Element.defer.get"))
            (JsHeap.functionValue elementDeferSetter (JsHeap.nameLiteral "Element.defer.set"))
            true
            true
        |> JsObjectDef.defineAccessor
            (JsHeap.nameLiteral "hidden")
            (JsHeap.functionValue elementHiddenGetter (JsHeap.nameLiteral "Element.hidden.get"))
            (JsHeap.functionValue elementHiddenSetter (JsHeap.nameLiteral "Element.hidden.set"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "tagName")
            (JsHeap.functionValue elementTagNameGetter (JsHeap.nameLiteral "Element.tagName.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "localName")
            (JsHeap.functionValue elementLocalNameGetter (JsHeap.nameLiteral "Element.localName.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "namespaceURI")
            (JsHeap.functionValue elementNamespaceUriGetter (JsHeap.nameLiteral "Element.namespaceURI.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "prefix")
            (JsHeap.functionValue elementPrefixGetter (JsHeap.nameLiteral "Element.prefix.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "children")
            (JsHeap.functionValue elementChildrenGetter (JsHeap.nameLiteral "Element.children.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "firstElementChild")
            (JsHeap.functionValue elementFirstElementChildGetter (JsHeap.nameLiteral "Element.firstElementChild.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "lastElementChild")
            (JsHeap.functionValue elementLastElementChildGetter (JsHeap.nameLiteral "Element.lastElementChild.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "nextElementSibling")
            (JsHeap.functionValue elementNextElementSiblingGetter (JsHeap.nameLiteral "Element.nextElementSibling.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "previousElementSibling")
            (JsHeap.functionValue elementPreviousElementSiblingGetter (JsHeap.nameLiteral "Element.previousElementSibling.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "classList")
            (JsHeap.functionValue elementClassListGetter (JsHeap.nameLiteral "Element.classList.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "dataset")
            (JsHeap.functionValue elementDatasetGetter (JsHeap.nameLiteral "Element.dataset.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "attributes")
            (JsHeap.functionValue elementAttributesGetter (JsHeap.nameLiteral "Element.attributes.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "style")
            (JsHeap.functionValue elementStyleGetter (JsHeap.nameLiteral "Element.style.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "shadowRoot")
            (JsHeap.functionValue elementShadowRootGetter (JsHeap.nameLiteral "Element.shadowRoot.get"))
            true
            true
        |> JsObjectDef.defineAccessor
            (JsHeap.nameLiteral "text")
            (JsHeap.functionValue elementTextGetter (JsHeap.nameLiteral "Element.text.get"))
            (JsHeap.functionValue elementTextSetter (JsHeap.nameLiteral "Element.text.set"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "clientWidth")
            (JsHeap.functionValue elementClientWidthGetter (JsHeap.nameLiteral "Element.clientWidth.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "clientHeight")
            (JsHeap.functionValue elementClientHeightGetter (JsHeap.nameLiteral "Element.clientHeight.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "offsetWidth")
            (JsHeap.functionValue elementOffsetWidthGetter (JsHeap.nameLiteral "Element.offsetWidth.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "offsetHeight")
            (JsHeap.functionValue elementOffsetHeightGetter (JsHeap.nameLiteral "Element.offsetHeight.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "readyState")
            (JsHeap.functionValue elementReadyStateGetter (JsHeap.nameLiteral "Element.readyState.get"))
            true
            true
        |> JsObjectDef.defineAccessor
            (JsHeap.nameLiteral "innerHTML")
            (JsHeap.functionValue elementInnerHtmlGetter (JsHeap.nameLiteral "Element.innerHTML.get"))
            (JsHeap.functionValue elementInnerHtmlSetter (JsHeap.nameLiteral "Element.innerHTML.set"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "content")
            (JsHeap.functionValue templateContentGetter (JsHeap.nameLiteral "HTMLTemplateElement.content.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "outerHTML")
            (JsHeap.functionValue elementOuterHtmlGetter (JsHeap.nameLiteral "Element.outerHTML.get"))
            true
            true
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "getBoundingClientRect")
            (JsHeap.nameLiteral "Element.getBoundingClientRect")
            elementGetBoundingClientRect
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "getClientRects")
            (JsHeap.nameLiteral "Element.getClientRects")
            elementGetClientRects
        |> JsObjectDef.value
        |> ignore

        JsObjectDef.ofValue<HTMLMediaElementBrand> htmlMediaElementPrototypeValue
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "load")
            (JsHeap.nameLiteral "HTMLMediaElement.load")
            mediaElementLoad
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "play")
            (JsHeap.nameLiteral "HTMLMediaElement.play")
            mediaElementPlay
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "pause")
            (JsHeap.nameLiteral "HTMLMediaElement.pause")
            mediaElementPause
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "canPlayType")
            (JsHeap.nameLiteral "HTMLMediaElement.canPlayType")
            mediaElementCanPlayType
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "webkitShowPlaybackTargetPicker")
            (JsHeap.nameLiteral "HTMLMediaElement.webkitShowPlaybackTargetPicker")
            mediaElementWebkitShowPlaybackTargetPicker
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "webkitSetPresentationMode")
            (JsHeap.nameLiteral "HTMLMediaElement.webkitSetPresentationMode")
            mediaElementWebkitSetPresentationMode
        |> JsObjectDef.value
        |> ignore

        JsObjectDef.ofValue<HTMLVideoElementBrand> htmlVideoElementPrototypeValue
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "getVideoPlaybackQuality")
            (JsHeap.nameLiteral "HTMLVideoElement.getVideoPlaybackQuality")
            mediaElementGetVideoPlaybackQuality
        |> JsObjectDef.value
        |> ignore

        JsObjectDef.ofValue<HTMLAudioElementBrand> htmlAudioElementPrototypeValue
        |> JsObjectDef.value
        |> ignore

        let textClass =
            JsClass.defineClass<TextBrand, _> (JsHeap.nameLiteral "Text") textCtor nodePrototypeValue

        let textPrototypeValue =
            textClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        let commentClass =
            JsClass.defineClass<CommentBrand, _> (JsHeap.nameLiteral "Comment") commentCtor nodePrototypeValue

        let commentPrototypeValue =
            commentClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        let documentFragmentClass =
            JsClass.defineClass<DocumentFragmentBrand, _> (JsHeap.nameLiteral "DocumentFragment") documentFragmentCtor nodePrototypeValue

        let documentFragmentPrototypeValue =
            documentFragmentClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        JsObjectDef.ofValue<DocumentFragmentBrand> documentFragmentPrototypeValue
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "querySelector")
            (JsHeap.nameLiteral "DocumentFragment.querySelector")
            elementQuerySelector
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "querySelectorAll")
            (JsHeap.nameLiteral "DocumentFragment.querySelectorAll")
            elementQuerySelectorAll
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "children")
            (JsHeap.functionValue elementChildrenGetter (JsHeap.nameLiteral "DocumentFragment.children.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "firstElementChild")
            (JsHeap.functionValue elementFirstElementChildGetter (JsHeap.nameLiteral "DocumentFragment.firstElementChild.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "lastElementChild")
            (JsHeap.functionValue elementLastElementChildGetter (JsHeap.nameLiteral "DocumentFragment.lastElementChild.get"))
            true
            true
        |> JsObjectDef.value
        |> ignore

        let shadowRootClass =
            JsClass.defineClass<ShadowRootBrand, _> (JsHeap.nameLiteral "ShadowRoot") shadowRootCtor documentFragmentPrototypeValue

        let shadowRootPrototypeValue =
            shadowRootClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        JsObjectDef.ofValue<ShadowRootBrand> shadowRootPrototypeValue
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "host")
            (JsHeap.functionValue shadowRootHostGetter (JsHeap.nameLiteral "ShadowRoot.host.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "mode")
            (JsHeap.functionValue shadowRootModeGetter (JsHeap.nameLiteral "ShadowRoot.mode.get"))
            true
            true
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "getSelection")
            (JsHeap.nameLiteral "ShadowRoot.getSelection")
            windowGetSelection
        |> JsObjectDef.value
        |> ignore

        let rangeClass =
            JsClass.defineClass<RangeBrand, _> (JsHeap.nameLiteral "Range") rangeCtor objectPrototype
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "START_TO_START") (JsHeap.int 0L)
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "START_TO_END") (JsHeap.int 1L)
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "END_TO_END") (JsHeap.int 2L)
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "END_TO_START") (JsHeap.int 3L)

        let rangePrototypeValue =
            rangeClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        JsObjectDef.ofValue<RangeBrand> rangePrototypeValue
        |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "START_TO_START") (JsHeap.int 0L)
        |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "START_TO_END") (JsHeap.int 1L)
        |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "END_TO_END") (JsHeap.int 2L)
        |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "END_TO_START") (JsHeap.int 3L)
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "startContainer")
            (JsHeap.functionValue rangeStartContainerGetter (JsHeap.nameLiteral "Range.startContainer.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "startOffset")
            (JsHeap.functionValue rangeStartOffsetGetter (JsHeap.nameLiteral "Range.startOffset.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "endContainer")
            (JsHeap.functionValue rangeEndContainerGetter (JsHeap.nameLiteral "Range.endContainer.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "endOffset")
            (JsHeap.functionValue rangeEndOffsetGetter (JsHeap.nameLiteral "Range.endOffset.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "collapsed")
            (JsHeap.functionValue rangeCollapsedGetter (JsHeap.nameLiteral "Range.collapsed.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "commonAncestorContainer")
            (JsHeap.functionValue rangeCommonAncestorGetter (JsHeap.nameLiteral "Range.commonAncestorContainer.get"))
            true
            true
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "setStart") (JsHeap.nameLiteral "Range.setStart") rangeSetStart
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "setEnd") (JsHeap.nameLiteral "Range.setEnd") rangeSetEnd
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "setStartBefore") (JsHeap.nameLiteral "Range.setStartBefore") rangeSetStartBefore
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "setStartAfter") (JsHeap.nameLiteral "Range.setStartAfter") rangeSetStartAfter
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "setEndBefore") (JsHeap.nameLiteral "Range.setEndBefore") rangeSetEndBefore
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "setEndAfter") (JsHeap.nameLiteral "Range.setEndAfter") rangeSetEndAfter
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "selectNode") (JsHeap.nameLiteral "Range.selectNode") rangeSelectNode
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "selectNodeContents") (JsHeap.nameLiteral "Range.selectNodeContents") rangeSelectNodeContents
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "collapse") (JsHeap.nameLiteral "Range.collapse") rangeCollapse
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "cloneRange") (JsHeap.nameLiteral "Range.cloneRange") rangeCloneRange
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "compareBoundaryPoints") (JsHeap.nameLiteral "Range.compareBoundaryPoints") rangeCompareBoundaryPoints
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "isPointInRange") (JsHeap.nameLiteral "Range.isPointInRange") rangeIsPointInRange
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "createContextualFragment") (JsHeap.nameLiteral "Range.createContextualFragment") rangeCreateContextualFragment
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "extractContents") (JsHeap.nameLiteral "Range.extractContents") rangeExtractContents
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "deleteContents") (JsHeap.nameLiteral "Range.deleteContents") rangeDeleteContents
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "insertNode") (JsHeap.nameLiteral "Range.insertNode") rangeInsertNode
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getBoundingClientRect") (JsHeap.nameLiteral "Range.getBoundingClientRect") rangeGetBoundingClientRect
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getClientRects") (JsHeap.nameLiteral "Range.getClientRects") rangeGetClientRects
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "toString") (JsHeap.nameLiteral "Range.toString") rangeToString
        |> JsObjectDef.value
        |> ignore

        let selectionClass =
            JsClass.defineClass<SelectionBrand, _> (JsHeap.nameLiteral "Selection") selectionCtor objectPrototype

        let selectionPrototypeValue =
            selectionClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        JsObjectDef.ofValue<SelectionBrand> selectionPrototypeValue
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "rangeCount")
            (JsHeap.functionValue selectionRangeCountGetter (JsHeap.nameLiteral "Selection.rangeCount.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "anchorNode")
            (JsHeap.functionValue selectionAnchorNodeGetter (JsHeap.nameLiteral "Selection.anchorNode.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "anchorOffset")
            (JsHeap.functionValue selectionAnchorOffsetGetter (JsHeap.nameLiteral "Selection.anchorOffset.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "focusNode")
            (JsHeap.functionValue selectionFocusNodeGetter (JsHeap.nameLiteral "Selection.focusNode.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "focusOffset")
            (JsHeap.functionValue selectionFocusOffsetGetter (JsHeap.nameLiteral "Selection.focusOffset.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "isCollapsed")
            (JsHeap.functionValue selectionIsCollapsedGetter (JsHeap.nameLiteral "Selection.isCollapsed.get"))
            true
            true
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getRangeAt") (JsHeap.nameLiteral "Selection.getRangeAt") selectionGetRangeAt
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "addRange") (JsHeap.nameLiteral "Selection.addRange") selectionAddRange
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "removeAllRanges") (JsHeap.nameLiteral "Selection.removeAllRanges") selectionRemoveAllRanges
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "collapse") (JsHeap.nameLiteral "Selection.collapse") selectionCollapse
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "setBaseAndExtent") (JsHeap.nameLiteral "Selection.setBaseAndExtent") selectionSetBaseAndExtent
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "toString") (JsHeap.nameLiteral "Selection.toString") selectionToString
        |> JsObjectDef.value
        |> ignore

        let documentClass =
            JsClass.defineClass<DocumentBrand, _> (JsHeap.nameLiteral "Document") documentCtor nodePrototypeValue

        let documentPrototypeValue =
            documentClass
            |> JsClass.classPrototype
            |> JsClass.prototypeValue

        JsObjectDef.ofValue<DocumentBrand> documentPrototypeValue
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "createElement")
            (JsHeap.nameLiteral "Document.createElement")
            documentCreateElement
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "createElementNS")
            (JsHeap.nameLiteral "Document.createElementNS")
            documentCreateElementNS
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "createTextNode")
            (JsHeap.nameLiteral "Document.createTextNode")
            documentCreateTextNode
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "createComment")
            (JsHeap.nameLiteral "Document.createComment")
            documentCreateComment
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "createDocumentFragment")
            (JsHeap.nameLiteral "Document.createDocumentFragment")
            documentCreateDocumentFragment
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "createTreeWalker")
            (JsHeap.nameLiteral "Document.createTreeWalker")
            documentCreateTreeWalker
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "createRange")
            (JsHeap.nameLiteral "Document.createRange")
            documentCreateRange
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "importNode")
            (JsHeap.nameLiteral "Document.importNode")
            documentImportNode
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "getElementById")
            (JsHeap.nameLiteral "Document.getElementById")
            documentGetElementById
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "querySelector")
            (JsHeap.nameLiteral "Document.querySelector")
            documentQuerySelector
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "querySelectorAll")
            (JsHeap.nameLiteral "Document.querySelectorAll")
            documentQuerySelectorAll
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "getElementsByClassName")
            (JsHeap.nameLiteral "Document.getElementsByClassName")
            documentGetElementsByClassName
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "getElementsByTagName")
            (JsHeap.nameLiteral "Document.getElementsByTagName")
            documentGetElementsByTagName
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "hasFocus")
            (JsHeap.nameLiteral "Document.hasFocus")
            documentHasFocus
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "getSelection")
            (JsHeap.nameLiteral "Document.getSelection")
            windowGetSelection
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "URL")
            (JsHeap.functionValue documentUrlGetter (JsHeap.nameLiteral "Document.URL.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "documentURI")
            (JsHeap.functionValue documentUrlGetter (JsHeap.nameLiteral "Document.documentURI.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "location")
            (JsHeap.functionValue documentLocationGetter (JsHeap.nameLiteral "Document.location.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "implementation")
            (JsHeap.functionValue documentImplementationGetter (JsHeap.nameLiteral "Document.implementation.get"))
            true
            true
        |> JsObjectDef.defineAccessor
            (JsHeap.nameLiteral "title")
            (JsHeap.functionValue documentTitleGetter (JsHeap.nameLiteral "Document.title.get"))
            (JsHeap.functionValue documentTitleSetter (JsHeap.nameLiteral "Document.title.set"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "head")
            (JsHeap.functionValue documentHeadGetter (JsHeap.nameLiteral "Document.head.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "body")
            (JsHeap.functionValue documentBodyGetter (JsHeap.nameLiteral "Document.body.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "documentElement")
            (JsHeap.functionValue documentDocumentElementGetter (JsHeap.nameLiteral "Document.documentElement.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "currentScript")
            (JsHeap.functionValue documentCurrentScriptGetter (JsHeap.nameLiteral "Document.currentScript.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "readyState")
            (JsHeap.functionValue documentReadyStateGetter (JsHeap.nameLiteral "Document.readyState.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "hidden")
            (JsHeap.functionValue documentHiddenGetter (JsHeap.nameLiteral "Document.hidden.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "visibilityState")
            (JsHeap.functionValue documentVisibilityStateGetter (JsHeap.nameLiteral "Document.visibilityState.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "scripts")
            (JsHeap.functionValue documentScriptsGetter (JsHeap.nameLiteral "Document.scripts.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "forms")
            (JsHeap.functionValue documentFormsGetter (JsHeap.nameLiteral "Document.forms.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "images")
            (JsHeap.functionValue documentImagesGetter (JsHeap.nameLiteral "Document.images.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "links")
            (JsHeap.functionValue documentLinksGetter (JsHeap.nameLiteral "Document.links.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "anchors")
            (JsHeap.functionValue documentAnchorsGetter (JsHeap.nameLiteral "Document.anchors.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "scrollingElement")
            (JsHeap.functionValue documentScrollingElementGetter (JsHeap.nameLiteral "Document.scrollingElement.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "timeline")
            (JsHeap.functionValue documentTimelineGetter (JsHeap.nameLiteral "Document.timeline.get"))
            true
            true
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "getAnimations")
            (JsHeap.nameLiteral "Document.getAnimations")
            documentGetAnimations
        |> JsObjectDef.value
        |> ignore

        let documentObj =
            JsHeap.newObjectWithPrototype documentPrototypeValue

        JsObjectDef.ofValue<DocumentBrand> documentObj
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "addEventListener")
            (JsHeap.nameLiteral "EventTarget.addEventListener")
            eventTargetAddEventListener
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "removeEventListener")
            (JsHeap.nameLiteral "EventTarget.removeEventListener")
            eventTargetRemoveEventListener
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "dispatchEvent")
            (JsHeap.nameLiteral "EventTarget.dispatchEvent")
            eventTargetDispatchEvent
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "createElement")
            (JsHeap.nameLiteral "Document.createElement")
            documentCreateElement
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "createElementNS")
            (JsHeap.nameLiteral "Document.createElementNS")
            documentCreateElementNS
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "createTextNode")
            (JsHeap.nameLiteral "Document.createTextNode")
            documentCreateTextNode
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "createComment")
            (JsHeap.nameLiteral "Document.createComment")
            documentCreateComment
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "createDocumentFragment")
            (JsHeap.nameLiteral "Document.createDocumentFragment")
            documentCreateDocumentFragment
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "createTreeWalker")
            (JsHeap.nameLiteral "Document.createTreeWalker")
            documentCreateTreeWalker
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "createRange")
            (JsHeap.nameLiteral "Document.createRange")
            documentCreateRange
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "importNode")
            (JsHeap.nameLiteral "Document.importNode")
            documentImportNode
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "getElementById")
            (JsHeap.nameLiteral "Document.getElementById")
            documentGetElementById
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "querySelector")
            (JsHeap.nameLiteral "Document.querySelector")
            documentQuerySelector
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "querySelectorAll")
            (JsHeap.nameLiteral "Document.querySelectorAll")
            documentQuerySelectorAll
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "getElementsByClassName")
            (JsHeap.nameLiteral "Document.getElementsByClassName")
            documentGetElementsByClassName
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "getElementsByTagName")
            (JsHeap.nameLiteral "Document.getElementsByTagName")
            documentGetElementsByTagName
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "hasFocus")
            (JsHeap.nameLiteral "Document.hasFocus")
            documentHasFocus
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "getSelection")
            (JsHeap.nameLiteral "Document.getSelection")
            windowGetSelection
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "URL")
            (JsHeap.functionValue documentUrlGetter (JsHeap.nameLiteral "Document.URL.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "documentURI")
            (JsHeap.functionValue documentUrlGetter (JsHeap.nameLiteral "Document.documentURI.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "location")
            (JsHeap.functionValue documentLocationGetter (JsHeap.nameLiteral "Document.location.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "implementation")
            (JsHeap.functionValue documentImplementationGetter (JsHeap.nameLiteral "Document.implementation.get"))
            true
            true
        |> JsObjectDef.defineAccessor
            (JsHeap.nameLiteral "title")
            (JsHeap.functionValue documentTitleGetter (JsHeap.nameLiteral "Document.title.get"))
            (JsHeap.functionValue documentTitleSetter (JsHeap.nameLiteral "Document.title.set"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "head")
            (JsHeap.functionValue documentHeadGetter (JsHeap.nameLiteral "Document.head.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "currentScript")
            (JsHeap.functionValue documentCurrentScriptGetter (JsHeap.nameLiteral "Document.currentScript.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "readyState")
            (JsHeap.functionValue documentReadyStateGetter (JsHeap.nameLiteral "Document.readyState.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "hidden")
            (JsHeap.functionValue documentHiddenGetter (JsHeap.nameLiteral "Document.hidden.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "visibilityState")
            (JsHeap.functionValue documentVisibilityStateGetter (JsHeap.nameLiteral "Document.visibilityState.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "scripts")
            (JsHeap.functionValue documentScriptsGetter (JsHeap.nameLiteral "Document.scripts.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "forms")
            (JsHeap.functionValue documentFormsGetter (JsHeap.nameLiteral "Document.forms.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "images")
            (JsHeap.functionValue documentImagesGetter (JsHeap.nameLiteral "Document.images.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "links")
            (JsHeap.functionValue documentLinksGetter (JsHeap.nameLiteral "Document.links.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "anchors")
            (JsHeap.functionValue documentAnchorsGetter (JsHeap.nameLiteral "Document.anchors.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "scrollingElement")
            (JsHeap.functionValue documentScrollingElementGetter (JsHeap.nameLiteral "Document.scrollingElement.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "timeline")
            (JsHeap.functionValue documentTimelineGetter (JsHeap.nameLiteral "Document.timeline.get"))
            true
            true
        |> JsObjectDef.defineNamedMethod
            (JsHeap.nameLiteral "getAnimations")
            (JsHeap.nameLiteral "Document.getAnimations")
            documentGetAnimations
        |> JsObjectDef.defineData (JsHeap.nameLiteral "defaultView") globalObj
        |> JsObjectDef.defineData (JsHeap.nameLiteral "activeElement") (JsHeap.null_())
        |> JsObjectDef.value
        |> ignore

        JsHeap.hiddenSet documentObj JsHeap.HiddenSlot.domNodeType (JsHeap.int 9L) |> ignore

        JsHeap.set
            globalObj
            (JsHeap.nameLiteral "addEventListener")
            (JsHeap.functionValue eventTargetAddEventListener (JsHeap.nameLiteral "Window.addEventListener"))
        |> ignore
        JsHeap.set
            globalObj
            (JsHeap.nameLiteral "removeEventListener")
            (JsHeap.functionValue eventTargetRemoveEventListener (JsHeap.nameLiteral "Window.removeEventListener"))
        |> ignore
        JsHeap.set
            globalObj
            (JsHeap.nameLiteral "dispatchEvent")
            (JsHeap.functionValue eventTargetDispatchEvent (JsHeap.nameLiteral "Window.dispatchEvent"))
        |> ignore

        JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "devicePixelRatio") (JsHeap.int 1L) |> ignore
        JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "scrollX") (JsHeap.int 0L) |> ignore
        JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "scrollY") (JsHeap.int 0L) |> ignore
        JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "pageXOffset") (JsHeap.int 0L) |> ignore
        JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "pageYOffset") (JsHeap.int 0L) |> ignore
        JsHeap.setPrototype globalObj windowPrototypeValue |> ignore
        JsObjectDef.ofValue<WindowBrand> globalObj
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "innerWidth")
            (JsHeap.functionValue viewportWidthValue (JsHeap.nameLiteral "Window.innerWidth.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "innerHeight")
            (JsHeap.functionValue viewportHeightValue (JsHeap.nameLiteral "Window.innerHeight.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "outerWidth")
            (JsHeap.functionValue viewportWidthValue (JsHeap.nameLiteral "Window.outerWidth.get"))
            true
            true
        |> JsObjectDef.defineGetter
            (JsHeap.nameLiteral "outerHeight")
            (JsHeap.functionValue viewportHeightValue (JsHeap.nameLiteral "Window.outerHeight.get"))
            true
            true
        |> JsObjectDef.value
        |> ignore
        let scrollToValue = JsHeap.functionValue windowScrollTo (JsHeap.nameLiteral "Window.scrollTo")
        publish (JsHeap.nameLiteral "scrollTo") scrollToValue |> ignore
        publish (JsHeap.nameLiteral "scroll") scrollToValue |> ignore
        publish (JsHeap.nameLiteral "scrollBy") (JsHeap.functionValue windowScrollBy (JsHeap.nameLiteral "Window.scrollBy")) |> ignore
        publish (JsHeap.nameLiteral "getSelection") (JsHeap.functionValue windowGetSelection (JsHeap.nameLiteral "Window.getSelection")) |> ignore

        publish (JsHeap.nameLiteral "Window") (JsClass.classConstructor windowClass) |> ignore
        publish (JsHeap.nameLiteral "EventTarget") (JsClass.classConstructor eventTargetClass) |> ignore
        publish (JsHeap.nameLiteral "DOMException") (JsClass.classConstructor domExceptionClass) |> ignore
        publish (JsHeap.nameLiteral "Event") (JsClass.classConstructor eventClass) |> ignore
        publish (JsHeap.nameLiteral "CustomEvent") (JsClass.classConstructor customEventClass) |> ignore
        publish (JsHeap.nameLiteral "MouseEvent") (JsClass.classConstructor mouseEventClass) |> ignore
        publish (JsHeap.nameLiteral "KeyboardEvent") (JsClass.classConstructor keyboardEventClass) |> ignore
        publish (JsHeap.nameLiteral "MessageEvent") (JsClass.classConstructor messageEventClass) |> ignore
        publish (JsHeap.nameLiteral "InputEvent") (JsClass.classConstructor inputEventClass) |> ignore
        publish (JsHeap.nameLiteral "WheelEvent") (JsClass.classConstructor wheelEventClass) |> ignore
        publish (JsHeap.nameLiteral "Range") (JsClass.classConstructor rangeClass) |> ignore
        publish (JsHeap.nameLiteral "Selection") (JsClass.classConstructor selectionClass) |> ignore
        publish (JsHeap.nameLiteral "MutationObserver") (JsClass.classConstructor mutationObserverClass) |> ignore
        publish (JsHeap.nameLiteral "CustomElementRegistry") (JsClass.classConstructor customElementRegistryClass) |> ignore
        publish (JsHeap.nameLiteral "customElements") customElementsObject |> ignore
        publish (JsHeap.nameLiteral "IntersectionObserver") (JsClass.classConstructor intersectionObserverClass) |> ignore
        publish (JsHeap.nameLiteral "IntersectionObserverEntry") (JsClass.classConstructor intersectionObserverEntryClass) |> ignore
        publish (JsHeap.nameLiteral "Animation") (JsClass.classConstructor animationClass) |> ignore
        publish (JsHeap.nameLiteral "AnimationEffect") (JsClass.classConstructor animationEffectClass) |> ignore
        publish (JsHeap.nameLiteral "AnimationTimeline") (JsClass.classConstructor animationTimelineClass) |> ignore
        publish (JsHeap.nameLiteral "DocumentTimeline") (JsClass.classConstructor documentTimelineClass) |> ignore
        publish (JsHeap.nameLiteral "KeyframeEffect") (JsClass.classConstructor keyframeEffectClass) |> ignore
        publish (JsHeap.nameLiteral "MediaSource") (JsClass.classConstructor mediaSourceClass) |> ignore
        publish (JsHeap.nameLiteral "SourceBuffer") (JsClass.classConstructor sourceBufferClass) |> ignore
        publish (JsHeap.nameLiteral "URLSearchParams") (JsClass.classConstructor urlSearchParamsClass) |> ignore
        publish (JsHeap.nameLiteral "FormData") (JsClass.classConstructor formDataClass) |> ignore
        publish (JsHeap.nameLiteral "URL") (JsClass.classConstructor urlClass) |> ignore
        publish (JsHeap.nameLiteral "Blob") (JsClass.classConstructor blobClass) |> ignore
        publish (JsHeap.nameLiteral "File") (JsClass.classConstructor fileClass) |> ignore
        publish (JsHeap.nameLiteral "FileReader") (JsClass.classConstructor fileReaderClass) |> ignore
        publish (JsHeap.nameLiteral "DOMParser") (JsClass.classConstructor domParserClass) |> ignore
        publish (JsHeap.nameLiteral "XMLSerializer") (JsClass.classConstructor xmlSerializerClass) |> ignore
        publish (JsHeap.nameLiteral "TextEncoder") (JsClass.classConstructor textEncoderClass) |> ignore
        publish (JsHeap.nameLiteral "TextDecoder") (JsClass.classConstructor textDecoderClass) |> ignore
        publish (JsHeap.nameLiteral "AbortController") (JsClass.classConstructor abortControllerClass) |> ignore
        publish (JsHeap.nameLiteral "AbortSignal") (JsClass.classConstructor abortSignalClass) |> ignore
        publish (JsHeap.nameLiteral "postMessage") (JsHeap.functionValue windowPostMessage (JsHeap.nameLiteral "Window.postMessage")) |> ignore
        publish (JsHeap.nameLiteral "Node") (JsClass.classConstructor nodeClass) |> ignore
        publish (JsHeap.nameLiteral "Element") (JsClass.classConstructor elementClass) |> ignore
        publish (JsHeap.nameLiteral "HTMLElement") htmlElementConstructor |> ignore
        publish (JsHeap.nameLiteral "HTMLUnknownElement") htmlElementConstructor |> ignore
        publish (JsHeap.nameLiteral "HTMLDivElement") htmlElementConstructor |> ignore
        publish (JsHeap.nameLiteral "HTMLSpanElement") htmlElementConstructor |> ignore
        publish (JsHeap.nameLiteral "HTMLAnchorElement") htmlElementConstructor |> ignore
        publish (JsHeap.nameLiteral "HTMLBodyElement") htmlElementConstructor |> ignore
        publish (JsHeap.nameLiteral "HTMLInputElement") htmlElementConstructor |> ignore
        publish (JsHeap.nameLiteral "HTMLCanvasElement") htmlElementConstructor |> ignore
        publish (JsHeap.nameLiteral "CanvasRenderingContext2D") (JsClass.classConstructor canvas2dClass) |> ignore
        publish (JsHeap.nameLiteral "HTMLImageElement") htmlElementConstructor |> ignore
        publish (JsHeap.nameLiteral "Image") htmlElementConstructor |> ignore
        publish (JsHeap.nameLiteral "HTMLButtonElement") htmlElementConstructor |> ignore
        publish (JsHeap.nameLiteral "HTMLFormElement") htmlElementConstructor |> ignore
        publish (JsHeap.nameLiteral "HTMLSelectElement") htmlElementConstructor |> ignore
        publish (JsHeap.nameLiteral "HTMLOptionElement") htmlElementConstructor |> ignore
        publish (JsHeap.nameLiteral "HTMLTextAreaElement") htmlElementConstructor |> ignore
        publish (JsHeap.nameLiteral "HTMLTableElement") htmlElementConstructor |> ignore
        publish (JsHeap.nameLiteral "HTMLTableRowElement") htmlElementConstructor |> ignore
        publish (JsHeap.nameLiteral "HTMLTableCellElement") htmlElementConstructor |> ignore
        publish (JsHeap.nameLiteral "HTMLLabelElement") htmlElementConstructor |> ignore
        publish (JsHeap.nameLiteral "HTMLParagraphElement") htmlElementConstructor |> ignore
        publish (JsHeap.nameLiteral "HTMLHeadingElement") htmlElementConstructor |> ignore
        publish (JsHeap.nameLiteral "HTMLUListElement") htmlElementConstructor |> ignore
        publish (JsHeap.nameLiteral "HTMLOListElement") htmlElementConstructor |> ignore
        publish (JsHeap.nameLiteral "HTMLLIElement") htmlElementConstructor |> ignore
        publish (JsHeap.nameLiteral "HTMLPreElement") htmlElementConstructor |> ignore
        publish (JsHeap.nameLiteral "HTMLHRElement") htmlElementConstructor |> ignore
        publish (JsHeap.nameLiteral "HTMLBRElement") htmlElementConstructor |> ignore
        publish (JsHeap.nameLiteral "HTMLQuoteElement") htmlElementConstructor |> ignore
        publish (JsHeap.nameLiteral "HTMLMediaElement") htmlMediaElementConstructor |> ignore
        defineMediaElementConstants htmlMediaElementConstructor |> ignore
        defineMediaElementConstants (JsHeap.get htmlMediaElementConstructor (JsHeap.nameLiteral "prototype")) |> ignore
        publish (JsHeap.nameLiteral "HTMLVideoElement") htmlVideoElementConstructor |> ignore
        publish (JsHeap.nameLiteral "HTMLAudioElement") htmlAudioElementConstructor |> ignore
        publish (JsHeap.nameLiteral "Audio") audioConstructorValue |> ignore
        publish (JsHeap.nameLiteral "HTMLSourceElement") htmlElementConstructor |> ignore
        publish (JsHeap.nameLiteral "HTMLIFrameElement") htmlElementConstructor |> ignore
        publish (JsHeap.nameLiteral "HTMLStyleElement") htmlElementConstructor |> ignore
        publish (JsHeap.nameLiteral "HTMLScriptElement") htmlElementConstructor |> ignore
        publish (JsHeap.nameLiteral "HTMLLinkElement") htmlElementConstructor |> ignore
        publish (JsHeap.nameLiteral "HTMLMetaElement") htmlElementConstructor |> ignore
        publish (JsHeap.nameLiteral "HTMLTemplateElement") htmlElementConstructor |> ignore
        publish (JsHeap.nameLiteral "SVGElement") (JsClass.classConstructor elementClass) |> ignore
        publish (JsHeap.nameLiteral "Text") (JsClass.classConstructor textClass) |> ignore
        publish (JsHeap.nameLiteral "Comment") (JsClass.classConstructor commentClass) |> ignore
        publish (JsHeap.nameLiteral "CharacterData") (JsClass.classConstructor textClass) |> ignore
        publish (JsHeap.nameLiteral "CDATASection") (JsClass.classConstructor textClass) |> ignore
        publish (JsHeap.nameLiteral "ProcessingInstruction") (JsClass.classConstructor textClass) |> ignore
        publish (JsHeap.nameLiteral "DocumentFragment") (JsClass.classConstructor documentFragmentClass) |> ignore
        publish (JsHeap.nameLiteral "ShadowRoot") (JsClass.classConstructor shadowRootClass) |> ignore
        publish (JsHeap.nameLiteral "Document") (JsClass.classConstructor documentClass) |> ignore
        let locationPrototype =
            JsObjectDef.defineDefault<LocationBrand> []
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "toString")
                (JsHeap.nameLiteral "Location.toString")
                locationToString
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "assign")
                (JsHeap.nameLiteral "Location.assign")
                locationAssign
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "replace")
                (JsHeap.nameLiteral "Location.replace")
                locationReplace
            |> JsObjectDef.defineNamedMethod
                (JsHeap.nameLiteral "reload")
                (JsHeap.nameLiteral "Location.reload")
                locationReload
            |> JsObjectDef.value
        let locationObj =
            JsObjectDef.define<LocationBrand> locationPrototype []
            |> JsObjectDef.defineAccessor
                (JsHeap.nameLiteral "href")
                (JsHeap.functionValue locationHrefGetter (JsHeap.nameLiteral "Location.href.get"))
                (JsHeap.functionValue locationHrefSetter (JsHeap.nameLiteral "Location.href.set"))
                true
                true
            |> JsObjectDef.defineGetter
                (JsHeap.nameLiteral "protocol")
                (JsHeap.functionValue locationProtocolGetter (JsHeap.nameLiteral "Location.protocol.get"))
                true
                true
            |> JsObjectDef.defineGetter
                (JsHeap.nameLiteral "host")
                (JsHeap.functionValue locationHostGetter (JsHeap.nameLiteral "Location.host.get"))
                true
                true
            |> JsObjectDef.defineGetter
                (JsHeap.nameLiteral "hostname")
                (JsHeap.functionValue locationHostnameGetter (JsHeap.nameLiteral "Location.hostname.get"))
                true
                true
            |> JsObjectDef.defineGetter
                (JsHeap.nameLiteral "port")
                (JsHeap.functionValue locationPortGetter (JsHeap.nameLiteral "Location.port.get"))
                true
                true
            |> JsObjectDef.defineGetter
                (JsHeap.nameLiteral "pathname")
                (JsHeap.functionValue locationPathnameGetter (JsHeap.nameLiteral "Location.pathname.get"))
                true
                true
            |> JsObjectDef.defineGetter
                (JsHeap.nameLiteral "search")
                (JsHeap.functionValue locationSearchGetter (JsHeap.nameLiteral "Location.search.get"))
                true
                true
            |> JsObjectDef.defineGetter
                (JsHeap.nameLiteral "hash")
                (JsHeap.functionValue locationHashGetter (JsHeap.nameLiteral "Location.hash.get"))
                true
                true
            |> JsObjectDef.defineGetter
                (JsHeap.nameLiteral "origin")
                (JsHeap.functionValue locationOriginGetter (JsHeap.nameLiteral "Location.origin.get"))
                true
                true
            |> JsObjectDef.value
        publish (JsHeap.nameLiteral "location") locationObj |> ignore

        let historyObj =
            JsObjectDef.defineDefault<HistoryBrand> [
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
            JsObjectDef.defineDefault<ScreenBrand> [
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
            JsObjectDef.defineDefault<MediaCapabilitiesBrand> [
                JsObjectDef.namedMethod
                    (JsHeap.nameLiteral "decodingInfo")
                    (JsHeap.nameLiteral "MediaCapabilities.decodingInfo")
                    mediaCapabilitiesDecodingInfo
            ]
            |> JsObjectDef.value
        let navigatorObj =
            JsObjectDef.defineDefault<NavigatorBrand> [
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
        publish (JsHeap.nameLiteral "console") (createConsoleObject()) |> ignore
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
        publish (JsHeap.nameLiteral "getComputedStyle") (JsHeap.functionValue windowGetComputedStyle (JsHeap.nameLiteral "window.getComputedStyle")) |> ignore
        publish (JsHeap.nameLiteral "crypto") (createCryptoObject()) |> ignore
        publish (JsHeap.nameLiteral "trustedTypes") (createTrustedTypesObject()) |> ignore
        publish (JsHeap.nameLiteral "matchMedia") (JsHeap.functionValue windowMatchMedia (JsHeap.nameLiteral "window.matchMedia")) |> ignore
        publish (JsHeap.nameLiteral "ytcsi") (createYtcsiObject()) |> ignore
        publish (JsHeap.nameLiteral "Intl") (createIntlObject()) |> ignore
        publish (JsHeap.nameLiteral "dynamicImportImpl") (JsHeap.functionValue dynamicImportStub (JsHeap.nameLiteral "dynamicImportImpl")) |> ignore
        publish (JsHeap.nameLiteral "jsInstanceOfOp") (JsHeap.functionValue quoteLangInstanceOf (JsHeap.nameLiteral "jsInstanceOfOp")) |> ignore
        JsHeap.defineOwnData documentObj (JsHeap.nameLiteral "fonts") (createFontsObject()) |> ignore

        let nodeFilterObj =
            JsObjectDef.defineDefault<NodeFilterBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "FILTER_ACCEPT") (JsHeap.int 1L)
                JsObjectDef.data (JsHeap.nameLiteral "FILTER_REJECT") (JsHeap.int 2L)
                JsObjectDef.data (JsHeap.nameLiteral "FILTER_SKIP") (JsHeap.int 3L)
                JsObjectDef.data (JsHeap.nameLiteral "SHOW_ALL") (JsHeap.int -1L)
                JsObjectDef.data (JsHeap.nameLiteral "SHOW_ELEMENT") (JsHeap.int 1L)
                JsObjectDef.data (JsHeap.nameLiteral "SHOW_ATTRIBUTE") (JsHeap.int 2L)
                JsObjectDef.data (JsHeap.nameLiteral "SHOW_TEXT") (JsHeap.int 4L)
                JsObjectDef.data (JsHeap.nameLiteral "SHOW_CDATA_SECTION") (JsHeap.int 8L)
                JsObjectDef.data (JsHeap.nameLiteral "SHOW_ENTITY_REFERENCE") (JsHeap.int 16L)
                JsObjectDef.data (JsHeap.nameLiteral "SHOW_ENTITY") (JsHeap.int 32L)
                JsObjectDef.data (JsHeap.nameLiteral "SHOW_PROCESSING_INSTRUCTION") (JsHeap.int 64L)
                JsObjectDef.data (JsHeap.nameLiteral "SHOW_COMMENT") (JsHeap.int 128L)
                JsObjectDef.data (JsHeap.nameLiteral "SHOW_DOCUMENT") (JsHeap.int 256L)
                JsObjectDef.data (JsHeap.nameLiteral "SHOW_DOCUMENT_TYPE") (JsHeap.int 512L)
                JsObjectDef.data (JsHeap.nameLiteral "SHOW_DOCUMENT_FRAGMENT") (JsHeap.int 1024L)
                JsObjectDef.data (JsHeap.nameLiteral "SHOW_NOTATION") (JsHeap.int 2048L)
            ]
            |> JsObjectDef.value
        publish (JsHeap.nameLiteral "NodeFilter") nodeFilterObj |> ignore
        publish (JsHeap.nameLiteral "document") documentObj |> ignore
        repairGlobalAliases() |> ignore
        repairWindowEventTargetMethods() |> ignore

        documentObj
    @>
