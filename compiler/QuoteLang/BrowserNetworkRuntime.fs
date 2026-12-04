/// GC-mode QuoteLang browser network surfaces.
///
/// This module owns the JS-visible fetch/XHR/WebSocket object graph. The host
/// side only receives primitive IPC messages and returns primitive ids plus
/// immutable buffer-chain handles.
module Js.QuoteLang.BrowserNetworkRuntime

open Microsoft.FSharp.Quotations
module HostBuffer = Js.QuoteLang.HostBuffer
module HostDom = Js.QuoteLang.HostDom
module HostEvent = Js.QuoteLang.HostEvent
module HostFetch = Js.QuoteLang.HostFetch
module HostWebSocket = Js.QuoteLang.HostWebSocket
module JsHeap = Js.QuoteLang.JsHeap
module JsObjectDef = Js.QuoteLang.JsObjectDef

type HeadersBrand = HeadersBrand
type RequestBrand = RequestBrand
type ResponseBrand = ResponseBrand
type ReadableStreamBrand = ReadableStreamBrand
type ReadableStreamDefaultReaderBrand = ReadableStreamDefaultReaderBrand
type ReadableStreamDefaultControllerBrand = ReadableStreamDefaultControllerBrand
type AbortSignalBrand = AbortSignalBrand
type AbortControllerBrand = AbortControllerBrand
type BufferBrand = BufferBrand
type TextDecoderBrand = TextDecoderBrand
type BlobBrand = BlobBrand
type XhrUploadBrand = XhrUploadBrand
type XhrBrand = XhrBrand
type EventBrand = EventBrand
type WebSocketBrand = WebSocketBrand

let fetchXhrGlobalsQuotation : Expr<JsHeap.Value> =
    <@
        let rec isUndefinedOrNull (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_

        and usable (value: JsHeap.Value) =
            not (isUndefinedOrNull value)

        and isFunction (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.function_

        and isObjectLike (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.object || kind = JsHeap.ValueKind.array || kind = JsHeap.ValueKind.function_

        and requireOptionsDictionary (options: JsHeap.Value) =
            if not (isUndefinedOrNull options || isObjectLike options) then
                JsHeap.throwValue (makeTypeError (JsHeap.stringLiteral "TextDecoder options must be an object")) |> ignore
            options

        and truthy (value: JsHeap.Value) =
            if isUndefinedOrNull value || value = JsHeap.bool false then false
            else
                let kind = JsHeap.kind value
                if kind = JsHeap.ValueKind.string then JsHeap.stringLength value <> 0L
                elif kind = JsHeap.ValueKind.number then
                    let bits = JsHeap.float64Bits value
                    let negativeZeroBits = -9223372036854775807L - 1L
                    let expMask = 9218868437227405312L
                    let mantissaMask = 4503599627370495L
                    bits <> 0L && bits <> negativeZeroBits
                    && not ((bits &&& expMask) = expMask && (bits &&& mantissaMask) <> 0L)
                else true

        and textOrEmpty (value: JsHeap.Value) =
            if usable value then JsHeap.toString value else JsHeap.stringLiteral ""

        and contentTypeOrDefault (value: JsHeap.Value) =
            let text = textOrEmpty value
            if JsHeap.stringLength text > 0L then text else JsHeap.stringLiteral "text/html"

        and fromCodeUnit (codeUnit: int64) =
            JsHeap.stringFromCodeUnit codeUnit

        and lowerName (value: JsHeap.Value) =
            let text = textOrEmpty value
            let len = JsHeap.stringLength text
            let mutable out = JsHeap.stringLiteral ""
            let mutable i = 0L
            while i < len do
                let mutable code = JsHeap.stringCharCodeAt text i
                if code >= 65L && code <= 90L then
                    code <- code + 32L
                out <- JsHeap.concat out (fromCodeUnit code)
                i <- i + 1L
            out

        and propLength (value: JsHeap.Value) =
            let lenValue = JsHeap.get value (JsHeap.nameLiteral "length")
            if JsHeap.kind lenValue = JsHeap.ValueKind.number then JsHeap.intValue lenValue else -1L

        and intProperty (obj: JsHeap.Value) (name: JsHeap.Name) =
            let value = JsHeap.get obj name
            if JsHeap.kind value = JsHeap.ValueKind.number then JsHeap.intValue value else 0L

        and intHidden (obj: JsHeap.Value) (slot: int64) =
            let value = JsHeap.hiddenGet obj slot
            if JsHeap.kind value = JsHeap.ValueKind.number then JsHeap.intValue value else 0L

        and arrayBufferData (value: JsHeap.Value) =
            JsHeap.hiddenGet value JsHeap.HiddenSlot.arrayBufferData

        and prototypeForGlobal (name: JsHeap.Name) =
            let ctor = JsHeap.get (ensureGlobalAliases()) name
            let prototype = JsHeap.get ctor (JsHeap.nameLiteral "prototype")
            if isObjectLike prototype then prototype else JsHeap.null_()

        and finishArrayBufferSurface (buffer: JsHeap.Value) =
            let prototype = prototypeForGlobal (JsHeap.nameLiteral "ArrayBuffer")
            if isObjectLike prototype then JsHeap.setPrototype buffer prototype |> ignore
            buffer

        and makeTypeError (message: JsHeap.Value) =
            let ctor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "TypeError")
            if isFunction ctor then
                construct1 ctor message
            else
                message

        and typeErrorText (message: JsHeap.Value) =
            JsHeap.concat (JsHeap.stringLiteral "TypeError: ") (textOrEmpty message)

        and promiseResolve (value: JsHeap.Value) =
            let promiseCtor = JsHeap.get (ensureGlobalAliases()) (JsHeap.nameLiteral "Promise")
            let resolve = JsHeap.get promiseCtor (JsHeap.nameLiteral "resolve")
            if isFunction resolve then
                JsHeap.call1 resolve promiseCtor value
            else
                value

        and promiseReject (value: JsHeap.Value) =
            let promiseCtor = JsHeap.get (ensureGlobalAliases()) (JsHeap.nameLiteral "Promise")
            let reject = JsHeap.get promiseCtor (JsHeap.nameLiteral "reject")
            if isFunction reject then
                JsHeap.call1 reject promiseCtor value
            else
                value

        and construct0 (ctor: JsHeap.Value) =
            let proto = JsHeap.get ctor (JsHeap.nameLiteral "prototype")
            let obj = if isObjectLike proto then JsHeap.newObjectWithPrototype proto else JsHeap.newObject()
            let result = JsHeap.call0 ctor obj
            if isObjectLike result then result else obj

        and construct1 (ctor: JsHeap.Value) (arg0: JsHeap.Value) =
            let proto = JsHeap.get ctor (JsHeap.nameLiteral "prototype")
            let obj = if isObjectLike proto then JsHeap.newObjectWithPrototype proto else JsHeap.newObject()
            let result = JsHeap.call1 ctor obj arg0
            if isObjectLike result then result else obj

        and construct2 (ctor: JsHeap.Value) (arg0: JsHeap.Value) (arg1: JsHeap.Value) =
            let proto = JsHeap.get ctor (JsHeap.nameLiteral "prototype")
            let obj = if isObjectLike proto then JsHeap.newObjectWithPrototype proto else JsHeap.newObject()
            let result = JsHeap.call2 ctor obj arg0 arg1
            if isObjectLike result then result else obj

        and ensureGlobalAliases () =
            let globalObj = JsHeap.globalThis()
            JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "window") globalObj |> ignore
            JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "self") globalObj |> ignore
            JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "globalThis") globalObj |> ignore
            JsHeap.setGlobal (JsHeap.nameLiteral "window") globalObj |> ignore
            JsHeap.setGlobal (JsHeap.nameLiteral "self") globalObj |> ignore
            JsHeap.setGlobal (JsHeap.nameLiteral "globalThis") globalObj |> ignore
            globalObj

        and publish (name: JsHeap.Name) (value: JsHeap.Value) =
            let globalObj = ensureGlobalAliases()
            JsHeap.defineOwnData globalObj name value |> ignore
            JsHeap.setGlobal name value |> ignore
            let win = JsHeap.get globalObj (JsHeap.nameLiteral "window")
            if usable win then JsHeap.defineOwnData win name value |> ignore
            value

        and initHeaders (target: JsHeap.Value) (init: JsHeap.Value) =
            let map = JsHeap.newObject()
            JsHeap.hiddenSet target JsHeap.HiddenSlot.headersMap map |> ignore
            if usable init then
                let existingMap = JsHeap.hiddenGet init JsHeap.HiddenSlot.headersMap
                if usable existingMap then
                    let keys = JsHeap.ownEnumerableStringKeys existingMap
                    let len = JsHeap.arrayLength keys
                    let mutable i = 0L
                    while i < len do
                        let key = JsHeap.arrayGetIndex keys i
                        let value = JsHeap.getOwnValueByKey existingMap key
                        if usable value then
                            JsHeap.setByValue map key (JsHeap.toString value) |> ignore
                        i <- i + 1L
                else
                    let len = propLength init
                    if len >= 0L && JsHeap.kind init <> JsHeap.ValueKind.string then
                        let mutable i = 0L
                        while i < len do
                            let pair = JsHeap.getByValue init (JsHeap.int i)
                            if usable pair && propLength pair >= 2L then
                                let name = JsHeap.getByValue pair (JsHeap.int 0L)
                                let value = JsHeap.getByValue pair (JsHeap.int 1L)
                                headersSet target name value |> ignore
                            i <- i + 1L
                    else
                        let keys = JsHeap.ownEnumerableStringKeys init
                        let len = JsHeap.arrayLength keys
                        let mutable i = 0L
                        while i < len do
                            let key = JsHeap.arrayGetIndex keys i
                            let value = JsHeap.getOwnValueByKey init key
                            if usable value then
                                headersSet target key value |> ignore
                            i <- i + 1L
            target

        and headersCtor (arrowThis: JsHeap.Value) (init: JsHeap.Value) =
            initHeaders arrowThis init

        and headersGet (arrowThis: JsHeap.Value) (name: JsHeap.Value) =
            let map = JsHeap.hiddenGet arrowThis JsHeap.HiddenSlot.headersMap
            let value = JsHeap.getByValue map (lowerName name)
            if usable value then value else JsHeap.null_()

        and headersHas (arrowThis: JsHeap.Value) (name: JsHeap.Value) =
            let map = JsHeap.hiddenGet arrowThis JsHeap.HiddenSlot.headersMap
            JsHeap.bool (usable (JsHeap.getByValue map (lowerName name)))

        and headersSet (arrowThis: JsHeap.Value) (name: JsHeap.Value) (value: JsHeap.Value) =
            if usable name then
                let map = JsHeap.hiddenGet arrowThis JsHeap.HiddenSlot.headersMap
                JsHeap.setByValue map (lowerName name) (textOrEmpty value) |> ignore
            JsHeap.undefined()

        and headersAppend (arrowThis: JsHeap.Value) (name: JsHeap.Value) (value: JsHeap.Value) =
            headersSet arrowThis name value

        and headersDelete (arrowThis: JsHeap.Value) (name: JsHeap.Value) =
            if usable name then
                let map = JsHeap.hiddenGet arrowThis JsHeap.HiddenSlot.headersMap
                JsHeap.setByValue map (lowerName name) (JsHeap.undefined()) |> ignore
            JsHeap.undefined()

        and headersForEach (arrowThis: JsHeap.Value) (callback: JsHeap.Value) (thisArg: JsHeap.Value) =
            if isFunction callback then
                let map = JsHeap.hiddenGet arrowThis JsHeap.HiddenSlot.headersMap
                let keys = JsHeap.ownEnumerableStringKeys map
                let len = JsHeap.arrayLength keys
                let mutable i = 0L
                while i < len do
                    let key = JsHeap.arrayGetIndex keys i
                    let value = JsHeap.getOwnValueByKey map key
                    if usable value then
                        JsHeap.call3 callback thisArg value key arrowThis |> ignore
                    i <- i + 1L
            JsHeap.undefined()

        /// Headers is iterable: [name, value] pairs through an Array Iterator.
        and headersEntries (arrowThis: JsHeap.Value) =
            let map = JsHeap.hiddenGet arrowThis JsHeap.HiddenSlot.headersMap
            let keys = JsHeap.ownEnumerableStringKeys map
            let result = JsHeap.newArray 0L
            let len = JsHeap.arrayLength keys
            let mutable i = 0L
            while i < len do
                let key = JsHeap.arrayGetIndex keys i
                let value = JsHeap.getOwnValueByKey map key
                if usable value then
                    let pair = JsHeap.newArray 0L
                    JsHeap.arrayPush pair key |> ignore
                    JsHeap.arrayPush pair value |> ignore
                    JsHeap.arrayPush result pair |> ignore
                i <- i + 1L
            JsHeap.call0
                (JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.arrayIteratorFunction)
                result

        and makeHeaders (init: JsHeap.Value) =
            let self =
                JsObjectDef.defineDefault<HeadersBrand> [
                    JsObjectDef.method_ (JsHeap.nameLiteral "get") headersGet
                    JsObjectDef.method_ (JsHeap.nameLiteral "has") headersHas
                    JsObjectDef.method_ (JsHeap.nameLiteral "set") headersSet
                    JsObjectDef.method_ (JsHeap.nameLiteral "append") headersAppend
                    JsObjectDef.method_ (JsHeap.nameLiteral "delete") headersDelete
                    JsObjectDef.method_ (JsHeap.nameLiteral "forEach") headersForEach
                    JsObjectDef.method_ (JsHeap.nameLiteral "entries") headersEntries
                    JsObjectDef.namedMethod (JsHeap.nameLiteral "@@1") (JsHeap.nameLiteral "[Symbol.iterator]") headersEntries
                ]
                |> JsObjectDef.value
            initHeaders self init

        and requestCtor (arrowThis: JsHeap.Value) (input: JsHeap.Value) (init: JsHeap.Value) =
            let self = arrowThis
            let initObj = if usable init then init else JsHeap.newObject()
            let internalUrl =
                if isObjectLike input then JsHeap.hiddenGet input JsHeap.HiddenSlot.requestUrl else JsHeap.undefined()
            let hasInternalRequest = usable internalUrl
            let inputUrl =
                if hasInternalRequest then JsHeap.undefined()
                elif isObjectLike input then JsHeap.get input (JsHeap.nameLiteral "url")
                else JsHeap.undefined()
            let source = isObjectLike input && (hasInternalRequest || usable inputUrl)
            let url =
                if hasInternalRequest then internalUrl
                elif source then JsHeap.toString inputUrl
                else JsHeap.toString input
            let initMethod = JsHeap.get initObj (JsHeap.nameLiteral "method")
            let sourceMethod =
                if hasInternalRequest then JsHeap.hiddenGet input JsHeap.HiddenSlot.requestMethod
                elif source then JsHeap.get input (JsHeap.nameLiteral "method")
                else JsHeap.undefined()
            let methodText =
                if usable initMethod then JsHeap.toString initMethod
                elif usable sourceMethod then JsHeap.toString sourceMethod
                else JsHeap.stringLiteral "GET"
            let initHeaders = JsHeap.get initObj (JsHeap.nameLiteral "headers")
            let sourceHeaders =
                if hasInternalRequest then JsHeap.hiddenGet input JsHeap.HiddenSlot.requestHeaders
                elif source then JsHeap.get input (JsHeap.nameLiteral "headers")
                else JsHeap.undefined()
            let headerInit = if usable initHeaders then initHeaders else sourceHeaders
            let headers =
                if usable headerInit && isFunction (JsHeap.get headerInit (JsHeap.nameLiteral "get")) then headerInit
                else makeHeaders headerInit
            let initBody = JsHeap.get initObj (JsHeap.nameLiteral "body")
            let sourceBody =
                if hasInternalRequest then JsHeap.hiddenGet input JsHeap.HiddenSlot.requestBody
                elif source then JsHeap.get input (JsHeap.nameLiteral "body")
                else JsHeap.null_()
            let body = if usable initBody then initBody else sourceBody
            let initCredentials = JsHeap.get initObj (JsHeap.nameLiteral "credentials")
            let sourceCredentials =
                if hasInternalRequest then JsHeap.hiddenGet input JsHeap.HiddenSlot.requestCredentials
                elif source then JsHeap.get input (JsHeap.nameLiteral "credentials")
                else JsHeap.undefined()
            let credentials =
                if usable initCredentials then initCredentials
                elif usable sourceCredentials then sourceCredentials
                else JsHeap.stringLiteral "same-origin"
            JsHeap.hiddenSet self JsHeap.HiddenSlot.requestUrl url |> ignore
            JsHeap.hiddenSet self JsHeap.HiddenSlot.requestMethod methodText |> ignore
            JsHeap.hiddenSet self JsHeap.HiddenSlot.requestHeaders headers |> ignore
            JsHeap.hiddenSet self JsHeap.HiddenSlot.requestBody body |> ignore
            JsHeap.hiddenSet self JsHeap.HiddenSlot.requestCredentials credentials |> ignore
            JsHeap.set self (JsHeap.nameLiteral "url") url |> ignore
            JsHeap.set self (JsHeap.nameLiteral "method") methodText |> ignore
            JsHeap.set self (JsHeap.nameLiteral "headers") headers |> ignore
            JsHeap.set self (JsHeap.nameLiteral "body") body |> ignore
            JsHeap.set self (JsHeap.nameLiteral "credentials") credentials |> ignore
            self

        and requestClone (arrowThis: JsHeap.Value) =
            let ctor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Request")
            construct2 ctor arrowThis (JsHeap.undefined())

        and readableStreamQueue (stream: JsHeap.Value) =
            let queueName = JsHeap.nameLiteral "__browserReadableStreamQueue"
            let existing = JsHeap.get stream queueName
            if usable existing then
                existing
            else
                let created = JsHeap.newArray 0L
                JsHeap.set stream queueName created |> ignore
                created

        and initReadableStreamState (stream: JsHeap.Value) =
            JsHeap.set stream (JsHeap.nameLiteral "__browserReadableStreamQueue") (JsHeap.newArray 0L) |> ignore
            JsHeap.set stream (JsHeap.nameLiteral "__browserReadableStreamIndex") (JsHeap.int 0L) |> ignore
            JsHeap.set stream (JsHeap.nameLiteral "__browserReadableStreamClosed") (JsHeap.bool false) |> ignore
            JsHeap.set stream (JsHeap.nameLiteral "__browserReadableStreamError") (JsHeap.undefined()) |> ignore
            JsHeap.set stream (JsHeap.nameLiteral "__browserReadableStreamReader") (JsHeap.undefined()) |> ignore
            JsHeap.set stream (JsHeap.nameLiteral "__browserReadableStreamOwner") (JsHeap.undefined()) |> ignore
            JsHeap.set stream (JsHeap.nameLiteral "__browserReadableStreamLazyBody") (JsHeap.bool false) |> ignore
            JsHeap.set stream (JsHeap.nameLiteral "locked") (JsHeap.bool false) |> ignore
            stream

        and readableStreamMarkDisturbed (stream: JsHeap.Value) =
            let owner = JsHeap.get stream (JsHeap.nameLiteral "__browserReadableStreamOwner")
            if usable owner then
                JsHeap.set owner (JsHeap.nameLiteral "bodyUsed") (JsHeap.bool true) |> ignore
            JsHeap.undefined()

        and readableStreamReadResult (value: JsHeap.Value) (doneValue: bool) =
            let result = JsHeap.newObject()
            JsHeap.set result (JsHeap.nameLiteral "value") value |> ignore
            JsHeap.set result (JsHeap.nameLiteral "done") (JsHeap.bool doneValue) |> ignore
            result

        and readableStreamControllerEnqueue (arrowThis: JsHeap.Value) (chunk: JsHeap.Value) =
            let stream = JsHeap.get arrowThis (JsHeap.nameLiteral "__browserReadableStream")
            if usable stream && JsHeap.get stream (JsHeap.nameLiteral "__browserReadableStreamClosed") <> JsHeap.bool true then
                JsHeap.arrayPush (readableStreamQueue stream) chunk |> ignore
            JsHeap.undefined()

        and readableStreamControllerClose (arrowThis: JsHeap.Value) =
            let stream = JsHeap.get arrowThis (JsHeap.nameLiteral "__browserReadableStream")
            if usable stream then
                JsHeap.set stream (JsHeap.nameLiteral "__browserReadableStreamClosed") (JsHeap.bool true) |> ignore
            JsHeap.undefined()

        and readableStreamControllerError (arrowThis: JsHeap.Value) (error: JsHeap.Value) =
            let stream = JsHeap.get arrowThis (JsHeap.nameLiteral "__browserReadableStream")
            if usable stream then
                JsHeap.set stream (JsHeap.nameLiteral "__browserReadableStreamError") error |> ignore
                JsHeap.set stream (JsHeap.nameLiteral "__browserReadableStreamClosed") (JsHeap.bool true) |> ignore
            JsHeap.undefined()

        and makeReadableStreamController (stream: JsHeap.Value) =
            let controller =
                JsObjectDef.defineDefault<ReadableStreamDefaultControllerBrand> [
                    JsObjectDef.method_ (JsHeap.nameLiteral "enqueue") readableStreamControllerEnqueue
                    JsObjectDef.method_ (JsHeap.nameLiteral "close") readableStreamControllerClose
                    JsObjectDef.method_ (JsHeap.nameLiteral "error") readableStreamControllerError
                ]
                |> JsObjectDef.value
            JsHeap.set controller (JsHeap.nameLiteral "__browserReadableStream") stream |> ignore
            controller

        and readableStreamDefaultControllerCtor (arrowThis: JsHeap.Value) =
            arrowThis

        and readableStreamDefaultReaderCtor (arrowThis: JsHeap.Value) (stream: JsHeap.Value) =
            JsHeap.set arrowThis (JsHeap.nameLiteral "__browserReadableStream") stream |> ignore
            if usable stream then
                JsHeap.set stream (JsHeap.nameLiteral "__browserReadableStreamReader") arrowThis |> ignore
                JsHeap.set stream (JsHeap.nameLiteral "locked") (JsHeap.bool true) |> ignore
            arrowThis

        and readableStreamReaderRead (arrowThis: JsHeap.Value) =
            let stream = JsHeap.get arrowThis (JsHeap.nameLiteral "__browserReadableStream")
            if not (usable stream) then
                promiseResolve (readableStreamReadResult (JsHeap.undefined()) true)
            else
                readableStreamMarkDisturbed stream |> ignore
                if JsHeap.get stream (JsHeap.nameLiteral "__browserReadableStreamLazyBody") = JsHeap.bool true then
                    let owner = JsHeap.get stream (JsHeap.nameLiteral "__browserReadableStreamOwner")
                    if usable owner then
                        let chainId = responseBodyChainId owner
                        let queue = readableStreamQueue stream
                        if chainId > 0L then
                            traceResponseChainSummary (JsHeap.stringLiteral "response-stream-read") owner chainId (HostBuffer.length (HostBuffer.ofInt chainId))
                            JsHeap.hiddenSet owner JsHeap.HiddenSlot.responseBody (JsHeap.stringLiteral "") |> ignore
                            JsHeap.hiddenSet owner JsHeap.HiddenSlot.responseBodyChain (JsHeap.int 0L) |> ignore
                            JsHeap.arrayPush queue (chainBackedUint8Array chainId) |> ignore
                        else
                            let text = responseBodyText owner
                            if JsHeap.arrayLength queue = 0L && JsHeap.stringLength text > 0L then
                                JsHeap.arrayPush queue (byteChunkFromText text) |> ignore
                        JsHeap.set stream (JsHeap.nameLiteral "__browserReadableStreamLazyBody") (JsHeap.bool false) |> ignore
                        JsHeap.set stream (JsHeap.nameLiteral "__browserReadableStreamClosed") (JsHeap.bool true) |> ignore
                let error = JsHeap.get stream (JsHeap.nameLiteral "__browserReadableStreamError")
                if usable error then
                    promiseReject error
                else
                    let queue = readableStreamQueue stream
                    let indexValue = JsHeap.get stream (JsHeap.nameLiteral "__browserReadableStreamIndex")
                    let index = if JsHeap.kind indexValue = JsHeap.ValueKind.number then JsHeap.intValue indexValue else 0L
                    let len = JsHeap.arrayLength queue
                    if index < len then
                        let value = JsHeap.arrayGetIndex queue index
                        JsHeap.set stream (JsHeap.nameLiteral "__browserReadableStreamIndex") (JsHeap.int (index + 1L)) |> ignore
                        promiseResolve (readableStreamReadResult value false)
                    else
                        promiseResolve (readableStreamReadResult (JsHeap.undefined()) true)

        and readableStreamCancelStream (stream: JsHeap.Value) =
            if usable stream then
                readableStreamMarkDisturbed stream |> ignore
                JsHeap.set stream (JsHeap.nameLiteral "__browserReadableStreamQueue") (JsHeap.newArray 0L) |> ignore
                JsHeap.set stream (JsHeap.nameLiteral "__browserReadableStreamIndex") (JsHeap.int 0L) |> ignore
                JsHeap.set stream (JsHeap.nameLiteral "__browserReadableStreamClosed") (JsHeap.bool true) |> ignore
            promiseResolve (JsHeap.undefined())

        and readableStreamReaderCancel (arrowThis: JsHeap.Value) (reason: JsHeap.Value) =
            readableStreamCancelStream (JsHeap.get arrowThis (JsHeap.nameLiteral "__browserReadableStream"))

        and readableStreamReaderReleaseLock (arrowThis: JsHeap.Value) =
            let stream = JsHeap.get arrowThis (JsHeap.nameLiteral "__browserReadableStream")
            if usable stream then
                JsHeap.set stream (JsHeap.nameLiteral "__browserReadableStreamReader") (JsHeap.undefined()) |> ignore
                JsHeap.set stream (JsHeap.nameLiteral "locked") (JsHeap.bool false) |> ignore
            JsHeap.set arrowThis (JsHeap.nameLiteral "__browserReadableStream") (JsHeap.undefined()) |> ignore
            JsHeap.undefined()

        and makeReadableStreamReader (stream: JsHeap.Value) =
            let readerCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "ReadableStreamDefaultReader")
            if isFunction readerCtor then
                construct1 readerCtor stream
            else
                let reader =
                    JsObjectDef.defineDefault<ReadableStreamDefaultReaderBrand> [
                        JsObjectDef.method_ (JsHeap.nameLiteral "read") readableStreamReaderRead
                        JsObjectDef.method_ (JsHeap.nameLiteral "cancel") readableStreamReaderCancel
                        JsObjectDef.method_ (JsHeap.nameLiteral "releaseLock") readableStreamReaderReleaseLock
                    ]
                    |> JsObjectDef.value
                readableStreamDefaultReaderCtor reader stream

        and readableStreamGetReader (arrowThis: JsHeap.Value) =
            if JsHeap.get arrowThis (JsHeap.nameLiteral "locked") = JsHeap.bool true then
                typeErrorText (JsHeap.stringLiteral "ReadableStream is already locked")
            else
                makeReadableStreamReader arrowThis

        and readableStreamCancel (arrowThis: JsHeap.Value) (reason: JsHeap.Value) =
            readableStreamCancelStream arrowThis

        and readableStreamCtor (arrowThis: JsHeap.Value) (underlyingSource: JsHeap.Value) =
            let self = initReadableStreamState arrowThis
            if usable underlyingSource then
                let start = JsHeap.get underlyingSource (JsHeap.nameLiteral "start")
                if isFunction start then
                    JsHeap.call1 start underlyingSource (makeReadableStreamController self) |> ignore
            self

        and makeReadableStreamFromText (owner: JsHeap.Value) (bodyText: JsHeap.Value) =
            let streamCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "ReadableStream")
            let stream =
                if isFunction streamCtor then
                    construct1 streamCtor (JsHeap.undefined())
                else
                    initReadableStreamState (JsHeap.newObject())
            JsHeap.arrayPush (readableStreamQueue stream) (byteChunkFromText (textOrEmpty bodyText)) |> ignore
            JsHeap.set stream (JsHeap.nameLiteral "__browserReadableStreamClosed") (JsHeap.bool true) |> ignore
            if usable owner then
                JsHeap.set stream (JsHeap.nameLiteral "__browserReadableStreamOwner") owner |> ignore
            stream

        and makeReadableStreamFromLazyBody (owner: JsHeap.Value) =
            let streamCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "ReadableStream")
            let stream =
                if isFunction streamCtor then
                    construct1 streamCtor (JsHeap.undefined())
                else
                    initReadableStreamState (JsHeap.newObject())
            JsHeap.set stream (JsHeap.nameLiteral "__browserReadableStreamClosed") (JsHeap.bool true) |> ignore
            JsHeap.set stream (JsHeap.nameLiteral "__browserReadableStreamOwner") owner |> ignore
            JsHeap.set stream (JsHeap.nameLiteral "__browserReadableStreamLazyBody") (JsHeap.bool true) |> ignore
            stream

        and responseCtor (arrowThis: JsHeap.Value) (body: JsHeap.Value) (init: JsHeap.Value) =
            let self = arrowThis
            let initObj = if usable init then init else JsHeap.newObject()
            let statusValue = JsHeap.get initObj (JsHeap.nameLiteral "status")
            let status = if usable statusValue then JsHeap.intValue statusValue else 200L
            let statusTextValue = JsHeap.get initObj (JsHeap.nameLiteral "statusText")
            let statusText =
                if usable statusTextValue then JsHeap.toString statusTextValue
                elif status >= 200L && status < 300L then JsHeap.stringLiteral "OK"
                else JsHeap.stringLiteral "Error"
            let urlValue = JsHeap.get initObj (JsHeap.nameLiteral "url")
            let headerInit = JsHeap.get initObj (JsHeap.nameLiteral "headers")
            let streamOwner =
                if usable body then JsHeap.get body (JsHeap.nameLiteral "__browserReadableStreamOwner")
                else JsHeap.undefined()
            let streamOwnerChainId =
                if usable streamOwner && JsHeap.get body (JsHeap.nameLiteral "__browserReadableStreamLazyBody") = JsHeap.bool true then
                    responseBodyChainId streamOwner
                else
                    0L
            let retainedStreamChainId =
                if streamOwnerChainId > 0L then
                    let retained = HostFetch.retainBodyChain (HostBuffer.ofInt streamOwnerChainId)
                    HostBuffer.id retained
                else
                    0L
            let bodyText = if retainedStreamChainId > 0L then JsHeap.stringLiteral "" else textOrEmpty body
            JsHeap.hiddenSet self JsHeap.HiddenSlot.responseBody bodyText |> ignore
            JsHeap.hiddenSet self JsHeap.HiddenSlot.responseBodyChain (JsHeap.int retainedStreamChainId) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "status") (JsHeap.int status) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "statusText") statusText |> ignore
            JsHeap.set self (JsHeap.nameLiteral "url") (textOrEmpty urlValue) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "ok") (JsHeap.bool (status >= 200L && status < 300L)) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "headers") (makeHeaders headerInit) |> ignore
            if retainedStreamChainId > 0L then
                JsHeap.set self (JsHeap.nameLiteral "body") (makeReadableStreamFromLazyBody self) |> ignore
            else
                JsHeap.set self (JsHeap.nameLiteral "body") (makeReadableStreamFromText self bodyText) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "bodyUsed") (JsHeap.bool false) |> ignore
            self

        and chainToTextAndRelease (chainId: int64) =
            let chain = HostBuffer.ofInt chainId
            let len = HostBuffer.length chain
            let mutable out = JsHeap.stringLiteral ""
            let mutable chunk = JsHeap.stringLiteral ""
            // The local functions below are closures that assign the count, so it lives in a box,
            // which holds a JS value: the count is kept tagged.
            let mutable chunkUnits = JsHeap.int 0L
            let flushChunk () =
                if JsHeap.intValue chunkUnits > 0L then
                    out <- JsHeap.concat out chunk
                    chunk <- JsHeap.stringLiteral ""
                    chunkUnits <- JsHeap.int 0L
            let appendCodeUnit code =
                chunk <- JsHeap.concat chunk (fromCodeUnit code)
                chunkUnits <- JsHeap.int (JsHeap.intValue chunkUnits + 1L)
                if JsHeap.intValue chunkUnits >= 1024L then flushChunk()
            let mutable i = 0L
            while i < len do
                let b0 = HostBuffer.byteAt chain i
                let mutable cp = 65533L
                if b0 < 128L then
                    cp <- b0
                    i <- i + 1L
                elif b0 < 224L && i + 1L < len then
                    let b1 = HostBuffer.byteAt chain (i + 1L)
                    cp <- ((b0 &&& 31L) <<< 6) ||| (b1 &&& 63L)
                    i <- i + 2L
                elif b0 < 240L && i + 2L < len then
                    let b1 = HostBuffer.byteAt chain (i + 1L)
                    let b2 = HostBuffer.byteAt chain (i + 2L)
                    cp <- ((b0 &&& 15L) <<< 12) ||| ((b1 &&& 63L) <<< 6) ||| (b2 &&& 63L)
                    i <- i + 3L
                elif i + 3L < len then
                    let b1 = HostBuffer.byteAt chain (i + 1L)
                    let b2 = HostBuffer.byteAt chain (i + 2L)
                    let b3 = HostBuffer.byteAt chain (i + 3L)
                    cp <- ((b0 &&& 7L) <<< 18) ||| ((b1 &&& 63L) <<< 12) ||| ((b2 &&& 63L) <<< 6) ||| (b3 &&& 63L)
                    i <- i + 4L
                else
                    i <- i + 1L
                if cp > 65535L then
                    let scalar = cp - 65536L
                    appendCodeUnit (55296L + (scalar >>> 10))
                    appendCodeUnit (56320L + (scalar &&& 1023L))
                else
                    appendCodeUnit cp
            flushChunk()
            HostFetch.releaseBodyChain chain |> ignore
            out

        and textDecoderState (self: JsHeap.Value) =
            let state =
                if isObjectLike self then JsHeap.hiddenGet self JsHeap.HiddenSlot.textDecoderState
                else JsHeap.undefined()
            if JsHeap.kind state = JsHeap.ValueKind.array
               && JsHeap.arrayGetIndex state 0L = self then
                state
            else
                JsHeap.throwValue (makeTypeError (JsHeap.stringLiteral "TextDecoder method called on incompatible receiver"))

        and textDecoderCtor (arrowThis: JsHeap.Value) (label: JsHeap.Value) (options: JsHeap.Value) =
            let rawLabel =
                if JsHeap.kind label = JsHeap.ValueKind.undefined then JsHeap.stringLiteral "utf-8"
                else JsHeap.toString label
            let mutable start = 0L
            let mutable finish = JsHeap.stringLength rawLabel
            let asciiSpace code = code = 32L || code = 9L || code = 10L || code = 12L || code = 13L
            while start < finish && asciiSpace (JsHeap.stringCharCodeAt rawLabel start) do
                start <- start + 1L
            while finish > start && asciiSpace (JsHeap.stringCharCodeAt rawLabel (finish - 1L)) do
                finish <- finish - 1L
            let normalized = JsHeap.stringAsciiLower (JsHeap.stringSlice rawLabel start (finish - start))
            if not (truthy (JsHeap.strictEquals normalized (JsHeap.stringLiteral "utf-8")))
               && not (truthy (JsHeap.strictEquals normalized (JsHeap.stringLiteral "utf8")))
               && not (truthy (JsHeap.strictEquals normalized (JsHeap.stringLiteral "unicode-1-1-utf-8")))
               && not (truthy (JsHeap.strictEquals normalized (JsHeap.stringLiteral "unicode11utf8")))
               && not (truthy (JsHeap.strictEquals normalized (JsHeap.stringLiteral "unicode20utf8")))
               && not (truthy (JsHeap.strictEquals normalized (JsHeap.stringLiteral "x-unicode20utf8"))) then
                let rangeError = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "RangeError")
                JsHeap.throwValue (construct1 rangeError (JsHeap.stringLiteral "Unsupported TextDecoder encoding")) |> ignore
            let options = requireOptionsDictionary options
            let fatal =
                usable options && truthy (JsHeap.getInvokingAccessors options (JsHeap.nameLiteral "fatal"))
            let ignoreBOM =
                usable options && truthy (JsHeap.getInvokingAccessors options (JsHeap.nameLiteral "ignoreBOM"))
            // [brand, fatal, ignoreBOM, BOM seen, continuation count, scalar, lower, upper]
            let state = JsHeap.newArray 8L
            JsHeap.arraySet state 0L arrowThis |> ignore
            JsHeap.arraySet state 1L (JsHeap.bool fatal) |> ignore
            JsHeap.arraySet state 2L (JsHeap.bool ignoreBOM) |> ignore
            JsHeap.arraySet state 3L (JsHeap.bool false) |> ignore
            JsHeap.arraySet state 4L (JsHeap.int 0L) |> ignore
            JsHeap.arraySet state 5L (JsHeap.int 0L) |> ignore
            JsHeap.arraySet state 6L (JsHeap.int 128L) |> ignore
            JsHeap.arraySet state 7L (JsHeap.int 191L) |> ignore
            JsHeap.hiddenSet arrowThis JsHeap.HiddenSlot.textDecoderState state |> ignore
            arrowThis

        and textDecoderCall (_thisArg: JsHeap.Value) (_label: JsHeap.Value) (_options: JsHeap.Value) =
            JsHeap.throwValue (makeTypeError (JsHeap.stringLiteral "TextDecoder must be called with new"))

        and textDecoderEncoding (arrowThis: JsHeap.Value) =
            textDecoderState arrowThis |> ignore
            JsHeap.stringLiteral "utf-8"

        and textDecoderFatal (arrowThis: JsHeap.Value) =
            JsHeap.arrayGetIndex (textDecoderState arrowThis) 1L

        and textDecoderIgnoreBOM (arrowThis: JsHeap.Value) =
            JsHeap.arrayGetIndex (textDecoderState arrowThis) 2L

        and resetTextDecoderState (state: JsHeap.Value) =
            JsHeap.arraySet state 3L (JsHeap.bool false) |> ignore
            JsHeap.arraySet state 4L (JsHeap.int 0L) |> ignore
            JsHeap.arraySet state 5L (JsHeap.int 0L) |> ignore
            JsHeap.arraySet state 6L (JsHeap.int 128L) |> ignore
            JsHeap.arraySet state 7L (JsHeap.int 191L) |> ignore

        and textDecoderDecode (arrowThis: JsHeap.Value) (input: JsHeap.Value) (options: JsHeap.Value) =
            let state = textDecoderState arrowThis
            let options = requireOptionsDictionary options
            let stream = usable options && truthy (JsHeap.getInvokingAccessors options (JsHeap.nameLiteral "stream"))
            let chain =
                if JsHeap.kind input = JsHeap.ValueKind.undefined then HostBuffer.none()
                else
                    let isDataView =
                        isObjectLike input
                        && JsHeap.hiddenGet input JsHeap.HiddenSlot.dataViewBrand = JsHeap.int 1L
                    let isTypedView =
                        isObjectLike input && usable (JsHeap.hiddenGet input JsHeap.HiddenSlot.typedArrayCtorName)
                    let buffer =
                        if isDataView then JsHeap.hiddenGet input JsHeap.HiddenSlot.dataViewBuffer
                        elif isTypedView then JsHeap.hiddenGet input JsHeap.HiddenSlot.typedArrayBuffer
                        else input
                    let data = if isObjectLike buffer then arrayBufferData buffer else JsHeap.undefined()
                    let hostValue =
                        if isObjectLike buffer then JsHeap.hiddenGet buffer JsHeap.HiddenSlot.arrayBufferHostChain
                        else JsHeap.undefined()
                    let chainId =
                        if JsHeap.kind hostValue = JsHeap.ValueKind.number then JsHeap.intValue hostValue else 0L
                    if not (usable data || chainId > 0L) then
                        JsHeap.throwValue (makeTypeError (JsHeap.stringLiteral "TextDecoder input must be an ArrayBuffer or view")) |> ignore
                    let bufferLength =
                        if usable data then JsHeap.arrayLength data
                        else intHidden buffer JsHeap.HiddenSlot.arrayBufferHostLength
                    let byteOffset =
                        if isDataView then intHidden input JsHeap.HiddenSlot.dataViewByteOffset
                        elif isTypedView then intHidden input JsHeap.HiddenSlot.typedArrayByteOffset
                        else 0L
                    let byteLength =
                        if isDataView then intHidden input JsHeap.HiddenSlot.dataViewByteLength
                        elif isTypedView then intHidden input JsHeap.HiddenSlot.typedArrayByteLength
                        else bufferLength
                    if byteOffset < 0L || byteLength < 0L
                       || byteOffset > bufferLength || byteLength > bufferLength - byteOffset then
                        JsHeap.throwValue (makeTypeError (JsHeap.stringLiteral "TextDecoder view is out of bounds")) |> ignore
                    if usable data then
                        byteChainRange data 0L byteOffset byteLength
                    else
                        let hostOffset = intHidden buffer JsHeap.HiddenSlot.arrayBufferHostOffset
                        byteChainRange (JsHeap.undefined()) chainId (hostOffset + byteOffset) byteLength
            let fatal = JsHeap.arrayGetIndex state 1L = JsHeap.bool true
            let ignoreBOM = JsHeap.arrayGetIndex state 2L = JsHeap.bool true
            let mutable bomSeen = JsHeap.arrayGetIndex state 3L = JsHeap.bool true
            let mutable needed = JsHeap.intValue (JsHeap.arrayGetIndex state 4L)
            let mutable scalar = JsHeap.intValue (JsHeap.arrayGetIndex state 5L)
            let mutable lower = JsHeap.intValue (JsHeap.arrayGetIndex state 6L)
            let mutable upper = JsHeap.intValue (JsHeap.arrayGetIndex state 7L)
            let mutable out = JsHeap.stringLiteral ""
            let mutable chunk = JsHeap.stringLiteral ""
            let mutable chunkUnits = JsHeap.int 0L
            let flushChunk () =
                if JsHeap.intValue chunkUnits > 0L then
                    out <- JsHeap.concat out chunk
                    chunk <- JsHeap.stringLiteral ""
                    chunkUnits <- JsHeap.int 0L
            let appendCodeUnit code =
                chunk <- JsHeap.concat chunk (fromCodeUnit code)
                chunkUnits <- JsHeap.int (JsHeap.intValue chunkUnits + 1L)
                if JsHeap.intValue chunkUnits >= 1024L then flushChunk()
            let len = HostBuffer.length chain
            let mutable i = 0L
            while i < len do
                let b = HostBuffer.byteAt chain i
                let mutable cp = -1L
                let mutable invalid = false
                if needed = 0L then
                    i <- i + 1L
                    if b < 128L then cp <- b
                    elif b >= 194L && b <= 223L then
                        scalar <- b &&& 31L
                        needed <- 1L
                    elif b >= 224L && b <= 239L then
                        scalar <- b &&& 15L
                        needed <- 2L
                        if b = 224L then lower <- 160L
                        if b = 237L then upper <- 159L
                    elif b >= 240L && b <= 244L then
                        scalar <- b &&& 7L
                        needed <- 3L
                        if b = 240L then lower <- 144L
                        if b = 244L then upper <- 143L
                    else invalid <- true
                elif b < lower || b > upper then
                    // Reconsume the offending byte as a new lead byte.
                    invalid <- true
                    needed <- 0L
                else
                    i <- i + 1L
                    scalar <- (scalar <<< 6) ||| (b &&& 63L)
                    needed <- needed - 1L
                    lower <- 128L
                    upper <- 191L
                    if needed = 0L then cp <- scalar
                if invalid then
                    if fatal then
                        HostBuffer.release chain |> ignore
                        resetTextDecoderState state
                        JsHeap.throwValue (makeTypeError (JsHeap.stringLiteral "Invalid UTF-8 sequence")) |> ignore
                    cp <- 65533L
                    lower <- 128L
                    upper <- 191L
                if cp >= 0L then
                    if not bomSeen then
                        bomSeen <- true
                        if cp = 65279L && not ignoreBOM then cp <- -1L
                    if cp > 65535L then
                        let supplementary = cp - 65536L
                        appendCodeUnit (55296L + (supplementary >>> 10))
                        appendCodeUnit (56320L + (supplementary &&& 1023L))
                    elif cp >= 0L then appendCodeUnit cp
            HostBuffer.release chain |> ignore
            if not stream then
                if needed <> 0L then
                    if fatal then
                        resetTextDecoderState state
                        JsHeap.throwValue (makeTypeError (JsHeap.stringLiteral "Incomplete UTF-8 sequence")) |> ignore
                    appendCodeUnit 65533L
                bomSeen <- false
                needed <- 0L
                scalar <- 0L
                lower <- 128L
                upper <- 191L
            JsHeap.arraySet state 3L (JsHeap.bool bomSeen) |> ignore
            JsHeap.arraySet state 4L (JsHeap.int needed) |> ignore
            JsHeap.arraySet state 5L (JsHeap.int scalar) |> ignore
            JsHeap.arraySet state 6L (JsHeap.int lower) |> ignore
            JsHeap.arraySet state 7L (JsHeap.int upper) |> ignore
            flushChunk()
            out

        and responseBodyChainId (response: JsHeap.Value) =
            let chainValue = JsHeap.hiddenGet response JsHeap.HiddenSlot.responseBodyChain
            if JsHeap.kind chainValue = JsHeap.ValueKind.number then JsHeap.intValue chainValue else 0L

        and hostChainByteArray (chainId: int64) =
            let chain = HostBuffer.ofInt chainId
            let len = HostBuffer.length chain
            let data = JsHeap.newArray len
            let mutable i = 0L
            while i < len do
                JsHeap.arraySet data i (JsHeap.int (HostBuffer.byteAt chain i)) |> ignore
                i <- i + 1L
            data

        and chainBackedArrayBuffer (chainId: int64) =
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
            JsHeap.hiddenSet buffer JsHeap.HiddenSlot.arrayBufferByteLength (JsHeap.int len) |> ignore
            buffer

        and uint8ArrayFromBuffer (buffer: JsHeap.Value) =
            let ctor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Uint8Array")
            if isFunction ctor then construct1 ctor buffer else buffer

        and textByteArray (text: JsHeap.Value) =
            let data = JsHeap.newArray 0L
            let pushByte value =
                JsHeap.arrayPush data (JsHeap.int value) |> ignore
            let len = JsHeap.stringLength text
            let mutable i = 0L
            while i < len do
                let cu = JsHeap.stringCharCodeAt text i
                let mutable cp = cu
                if cu >= 55296L && cu <= 56319L && i + 1L < len then
                    let lo = JsHeap.stringCharCodeAt text (i + 1L)
                    if lo >= 56320L && lo <= 57343L then
                        cp <- 65536L + (((cu - 55296L) <<< 10) ||| (lo - 56320L))
                        i <- i + 1L
                if cp < 128L then
                    pushByte cp
                elif cp < 2048L then
                    pushByte (192L ||| (cp >>> 6))
                    pushByte (128L ||| (cp &&& 63L))
                elif cp < 65536L then
                    pushByte (224L ||| (cp >>> 12))
                    pushByte (128L ||| ((cp >>> 6) &&& 63L))
                    pushByte (128L ||| (cp &&& 63L))
                else
                    pushByte (240L ||| (cp >>> 18))
                    pushByte (128L ||| ((cp >>> 12) &&& 63L))
                    pushByte (128L ||| ((cp >>> 6) &&& 63L))
                    pushByte (128L ||| (cp &&& 63L))
                i <- i + 1L
            data

        and arrayBufferFromText (text: JsHeap.Value) =
            let data = textByteArray text
            let len = JsHeap.arrayLength data
            let buffer =
                JsObjectDef.defineDefault<BufferBrand> [
                    JsObjectDef.data (JsHeap.nameLiteral "byteLength") (JsHeap.int len)
                ]
                |> JsObjectDef.value
                |> finishArrayBufferSurface
            JsHeap.hiddenSet buffer JsHeap.HiddenSlot.arrayBufferData data |> ignore
            buffer

        and byteChunkFromText (text: JsHeap.Value) =
            let ctor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Uint8Array")
            if isFunction ctor then construct1 ctor (arrayBufferFromText text) else text

        and chainBackedUint8Array (chainId: int64) =
            uint8ArrayFromBuffer (chainBackedArrayBuffer chainId)

        and responseBodyText (response: JsHeap.Value) =
            let chainId = responseBodyChainId response
            if chainId > 0L then
                let text = if chainId > 0L then chainToTextAndRelease chainId else JsHeap.stringLiteral ""
                JsHeap.hiddenSet response JsHeap.HiddenSlot.responseBody text |> ignore
                JsHeap.hiddenSet response JsHeap.HiddenSlot.responseBodyChain (JsHeap.int 0L) |> ignore
                let bodyStream = JsHeap.get response (JsHeap.nameLiteral "body")
                if usable bodyStream && JsHeap.get bodyStream (JsHeap.nameLiteral "__browserReadableStreamLazyBody") = JsHeap.bool true then
                    let queue = readableStreamQueue bodyStream
                    if JsHeap.arrayLength queue = 0L && JsHeap.stringLength text > 0L then
                        JsHeap.arrayPush queue (byteChunkFromText text) |> ignore
                    JsHeap.set bodyStream (JsHeap.nameLiteral "__browserReadableStreamLazyBody") (JsHeap.bool false) |> ignore
                    JsHeap.set bodyStream (JsHeap.nameLiteral "__browserReadableStreamClosed") (JsHeap.bool true) |> ignore
                text
            else
                let cached = JsHeap.hiddenGet response JsHeap.HiddenSlot.responseBody
                if JsHeap.kind cached = JsHeap.ValueKind.string then cached else JsHeap.stringLiteral ""

        and responseText (arrowThis: JsHeap.Value) =
            JsHeap.set arrowThis (JsHeap.nameLiteral "bodyUsed") (JsHeap.bool true) |> ignore
            let text = responseBodyText arrowThis
            traceResponseTextSummary arrowThis text
            promiseResolve text

        and jsStringContains (text: JsHeap.Value) (needle: JsHeap.Value) =
            let text = JsHeap.toString text
            let needle = JsHeap.toString needle
            let textLen = JsHeap.stringLength text
            let needleLen = JsHeap.stringLength needle
            let mutable found = false
            let mutable i = 0L
            if needleLen = 0L then
                found <- true
            else
                while not found && i + needleLen <= textLen do
                    let mutable j = 0L
                    let mutable same = true
                    while same && j < needleLen do
                        if JsHeap.stringCharCodeAt text (i + j) <> JsHeap.stringCharCodeAt needle j then
                            same <- false
                        j <- j + 1L
                    if same then found <- true
                    i <- i + 1L
            found

        and traceResponseTextLikeSummary (label: JsHeap.Value) (response: JsHeap.Value) (text: JsHeap.Value) =
            let url = JsHeap.toString (JsHeap.get response (JsHeap.nameLiteral "url"))
            if jsStringContains url (JsHeap.stringLiteral "youtubei/v1/player") || jsStringContains url (JsHeap.stringLiteral "/player") then
                let mutable message = JsHeap.stringLiteral "["
                message <- JsHeap.concat message label
                message <- JsHeap.concat message (JsHeap.stringLiteral "] url=")
                message <- JsHeap.concat message url
                message <- JsHeap.concat message (JsHeap.stringLiteral " length=")
                message <- JsHeap.concat message (JsHeap.toString (JsHeap.int (JsHeap.stringLength text)))
                message <- JsHeap.concat message (JsHeap.stringLiteral " streamingData=")
                message <- JsHeap.concat message (if jsStringContains text (JsHeap.stringLiteral "streamingData") then JsHeap.stringLiteral "1" else JsHeap.stringLiteral "0")
                message <- JsHeap.concat message (JsHeap.stringLiteral " adaptiveFormats=")
                message <- JsHeap.concat message (if jsStringContains text (JsHeap.stringLiteral "adaptiveFormats") then JsHeap.stringLiteral "1" else JsHeap.stringLiteral "0")
                JsHeap.consoleLogValue message |> ignore
                JsHeap.consoleLogNewline() |> ignore

        and traceResponseTextSummary (response: JsHeap.Value) (text: JsHeap.Value) =
            traceResponseTextLikeSummary (JsHeap.stringLiteral "response-text") response text

        and traceResponseBlobSummary (response: JsHeap.Value) (text: JsHeap.Value) =
            traceResponseTextLikeSummary (JsHeap.stringLiteral "response-blob") response text

        and traceResponseChainSummary (label: JsHeap.Value) (response: JsHeap.Value) (chainId: int64) (byteLength: int64) =
            let url = JsHeap.toString (JsHeap.get response (JsHeap.nameLiteral "url"))
            if jsStringContains url (JsHeap.stringLiteral "youtubei/v1/player") || jsStringContains url (JsHeap.stringLiteral "/player") then
                let mutable message = JsHeap.stringLiteral "["
                message <- JsHeap.concat message label
                message <- JsHeap.concat message (JsHeap.stringLiteral "] url=")
                message <- JsHeap.concat message url
                message <- JsHeap.concat message (JsHeap.stringLiteral " chain=")
                message <- JsHeap.concat message (JsHeap.toString (JsHeap.int chainId))
                message <- JsHeap.concat message (JsHeap.stringLiteral " bytes=")
                message <- JsHeap.concat message (JsHeap.toString (JsHeap.int byteLength))
                JsHeap.consoleLogValue message |> ignore
                JsHeap.consoleLogNewline() |> ignore

        and traceResponseJsonSummary (response: JsHeap.Value) (parsed: JsHeap.Value) =
            let url = JsHeap.toString (JsHeap.get response (JsHeap.nameLiteral "url"))
            if jsStringContains url (JsHeap.stringLiteral "youtubei/v1/player") || jsStringContains url (JsHeap.stringLiteral "/player") then
                let streamingData = JsHeap.get parsed (JsHeap.nameLiteral "streamingData")
                let formats = JsHeap.get streamingData (JsHeap.nameLiteral "formats")
                let adaptiveFormats = JsHeap.get streamingData (JsHeap.nameLiteral "adaptiveFormats")
                let videoDetails = JsHeap.get parsed (JsHeap.nameLiteral "videoDetails")
                let title = JsHeap.toString (JsHeap.get videoDetails (JsHeap.nameLiteral "title"))
                let arrLen value = if usable value then JsHeap.arrayLength value else 0L
                let mutable message = JsHeap.stringLiteral "[response-json] url="
                message <- JsHeap.concat message url
                message <- JsHeap.concat message (JsHeap.stringLiteral " streamingData=")
                message <- JsHeap.concat message (if usable streamingData then JsHeap.stringLiteral "1" else JsHeap.stringLiteral "0")
                message <- JsHeap.concat message (JsHeap.stringLiteral " formats=")
                message <- JsHeap.concat message (JsHeap.toString (JsHeap.int (arrLen formats)))
                message <- JsHeap.concat message (JsHeap.stringLiteral " adaptiveFormats=")
                message <- JsHeap.concat message (JsHeap.toString (JsHeap.int (arrLen adaptiveFormats)))
                message <- JsHeap.concat message (JsHeap.stringLiteral " title=")
                message <- JsHeap.concat message title
                JsHeap.consoleLogValue message |> ignore
                JsHeap.consoleLogNewline() |> ignore

        and responseJson (arrowThis: JsHeap.Value) =
            JsHeap.set arrowThis (JsHeap.nameLiteral "bodyUsed") (JsHeap.bool true) |> ignore
            let jsonObject = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "JSON")
            let parse = JsHeap.get jsonObject (JsHeap.nameLiteral "parse")
            let parsed = JsHeap.call1 parse jsonObject (responseBodyText arrowThis)
            traceResponseJsonSummary arrowThis parsed
            promiseResolve parsed

        and responseArrayBuffer (arrowThis: JsHeap.Value) =
            JsHeap.set arrowThis (JsHeap.nameLiteral "bodyUsed") (JsHeap.bool true) |> ignore
            let chainId = responseBodyChainId arrowThis
            if chainId > 0L then
                traceResponseChainSummary (JsHeap.stringLiteral "response-arraybuffer") arrowThis chainId (HostBuffer.length (HostBuffer.ofInt chainId))
                JsHeap.hiddenSet arrowThis JsHeap.HiddenSlot.responseBody (JsHeap.stringLiteral "") |> ignore
                JsHeap.hiddenSet arrowThis JsHeap.HiddenSlot.responseBodyChain (JsHeap.int 0L) |> ignore
                promiseResolve (chainBackedArrayBuffer chainId)
            else
                let text = responseBodyText arrowThis
                let buffer = arrayBufferFromText text
                traceResponseChainSummary (JsHeap.stringLiteral "response-arraybuffer") arrowThis 0L (JsHeap.arrayLength (arrayBufferData buffer))
                promiseResolve buffer

        and blobByteChainId (value: JsHeap.Value) =
            let chainValue = JsHeap.hiddenGet value JsHeap.HiddenSlot.blobByteChain
            if JsHeap.kind chainValue = JsHeap.ValueKind.number then JsHeap.intValue chainValue else 0L

        and retainChainById (chainId: int64) =
            if chainId <= 0L then
                HostBuffer.none()
            else
                let chain = HostBuffer.ofInt chainId
                if HostBuffer.retain chain <> 0L then chain else HostBuffer.none()

        and blobText (arrowThis: JsHeap.Value) =
            let cachedText = JsHeap.hiddenGet arrowThis JsHeap.HiddenSlot.responseText
            if usable cachedText then
                promiseResolve cachedText
            else
                let chainId = blobByteChainId arrowThis
                if chainId > 0L then
                    let retained = retainChainById chainId
                    let text = chainToTextAndRelease (HostBuffer.id retained)
                    JsHeap.hiddenSet arrowThis JsHeap.HiddenSlot.responseText text |> ignore
                    JsHeap.hiddenSet arrowThis JsHeap.HiddenSlot.blobText text |> ignore
                    promiseResolve text
                else
                    promiseResolve (JsHeap.stringLiteral "")

        and blobArrayBuffer (arrowThis: JsHeap.Value) =
            let chainId = blobByteChainId arrowThis
            if chainId > 0L then
                let retained = retainChainById chainId
                promiseResolve (chainBackedArrayBuffer (HostBuffer.id retained))
            else
                let text = JsHeap.hiddenGet arrowThis JsHeap.HiddenSlot.responseText
                promiseResolve (arrayBufferFromText text)

        and responseBlob (arrowThis: JsHeap.Value) =
            JsHeap.set arrowThis (JsHeap.nameLiteral "bodyUsed") (JsHeap.bool true) |> ignore
            let headers = JsHeap.get arrowThis (JsHeap.nameLiteral "headers")
            let typ0 =
                if usable headers && isFunction (JsHeap.get headers (JsHeap.nameLiteral "get")) then
                    JsHeap.call1 (JsHeap.get headers (JsHeap.nameLiteral "get")) headers (JsHeap.stringLiteral "content-type")
                else
                    JsHeap.null_()
            let typ = if usable typ0 then typ0 else JsHeap.stringLiteral "text/plain"
            let chainId = responseBodyChainId arrowThis
            if chainId > 0L then
                traceResponseChainSummary (JsHeap.stringLiteral "response-blob") arrowThis chainId (HostBuffer.length (HostBuffer.ofInt chainId))
                JsHeap.hiddenSet arrowThis JsHeap.HiddenSlot.responseBody (JsHeap.stringLiteral "") |> ignore
                JsHeap.hiddenSet arrowThis JsHeap.HiddenSlot.responseBodyChain (JsHeap.int 0L) |> ignore
                let blob =
                    JsObjectDef.defineDefault<BlobBrand> [
                        JsObjectDef.data (JsHeap.nameLiteral "size") (JsHeap.int (HostBuffer.length (HostBuffer.ofInt chainId)))
                        JsObjectDef.data (JsHeap.nameLiteral "type") typ
                        JsObjectDef.method_ (JsHeap.nameLiteral "text") blobText
                        JsObjectDef.method_ (JsHeap.nameLiteral "arrayBuffer") blobArrayBuffer
                    ]
                    |> JsObjectDef.value
                JsHeap.hiddenSet blob JsHeap.HiddenSlot.blobByteChain (JsHeap.int chainId) |> ignore
                promiseResolve blob
            else
                let text = responseBodyText arrowThis
                traceResponseBlobSummary arrowThis text
                let blob =
                    JsObjectDef.defineDefault<BlobBrand> [
                        JsObjectDef.data (JsHeap.nameLiteral "size") (JsHeap.int (JsHeap.stringLength text))
                        JsObjectDef.data (JsHeap.nameLiteral "type") typ
                        JsObjectDef.method_ (JsHeap.nameLiteral "text") blobText
                        JsObjectDef.method_ (JsHeap.nameLiteral "arrayBuffer") blobArrayBuffer
                    ]
                    |> JsObjectDef.value
                JsHeap.hiddenSet blob JsHeap.HiddenSlot.responseText text |> ignore
                JsHeap.hiddenSet blob JsHeap.HiddenSlot.blobText text |> ignore
                promiseResolve blob

        and responseClone (arrowThis: JsHeap.Value) =
            let init = JsHeap.newObject()
            JsHeap.set init (JsHeap.nameLiteral "status") (JsHeap.get arrowThis (JsHeap.nameLiteral "status")) |> ignore
            JsHeap.set init (JsHeap.nameLiteral "statusText") (JsHeap.get arrowThis (JsHeap.nameLiteral "statusText")) |> ignore
            JsHeap.set init (JsHeap.nameLiteral "url") (JsHeap.get arrowThis (JsHeap.nameLiteral "url")) |> ignore
            JsHeap.set init (JsHeap.nameLiteral "headers") (JsHeap.get arrowThis (JsHeap.nameLiteral "headers")) |> ignore
            let ctor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Response")
            let chainId = responseBodyChainId arrowThis
            if chainId > 0L then
                traceResponseChainSummary (JsHeap.stringLiteral "response-clone") arrowThis chainId (HostBuffer.length (HostBuffer.ofInt chainId))
                let retained = HostFetch.retainBodyChain (HostBuffer.ofInt chainId)
                let retainedId = HostBuffer.id retained
                if retainedId > 0L then
                    let cloned = construct2 ctor (JsHeap.stringLiteral "") init
                    JsHeap.hiddenSet cloned JsHeap.HiddenSlot.responseBodyChain (JsHeap.int retainedId) |> ignore
                    JsHeap.set cloned (JsHeap.nameLiteral "body") (makeReadableStreamFromLazyBody cloned) |> ignore
                    cloned
                else
                    construct2 ctor (responseBodyText arrowThis) init
            else
                construct2 ctor (responseBodyText arrowThis) init

        and writeMessageText (builder: HostBuffer.Builder) (textValue: JsHeap.Value) =
            let text = textOrEmpty textValue
            let len = JsHeap.stringLength text
            let mutable i = 0L
            let mutable ok = 1L
            while i < len && ok <> 0L do
                ok <- HostBuffer.writeBuilderCodeUnit builder (JsHeap.stringCharCodeAt text i)
                i <- i + 1L
            ok

        and writeMessageLine (builder: HostBuffer.Builder) (textValue: JsHeap.Value) =
            let ok = writeMessageText builder textValue
            if ok = 0L then 0L else HostBuffer.writeBuilderCodeUnit builder 10L

        and writeMessageField (builder: HostBuffer.Builder) (textValue: JsHeap.Value) =
            let text = textOrEmpty textValue
            let ok = writeMessageLine builder (JsHeap.toString (JsHeap.int (JsHeap.stringLength text)))
            if ok = 0L then 0L else writeMessageText builder text

        and byteBackedBody (bodyValue: JsHeap.Value) =
            if not (isObjectLike bodyValue) then
                false
            else
                let byteLengthValue = (%JsHeap.sourceByteLengthQuotation) bodyValue
                let buffer = (%JsHeap.sourceBufferQuotation) bodyValue
                let bufferData =
                    if usable buffer then arrayBufferData buffer
                    else JsHeap.undefined()
                let directData = arrayBufferData bodyValue
                let directHostChainValue = JsHeap.hiddenGet bodyValue JsHeap.HiddenSlot.arrayBufferHostChain
                let bufferHostChainValue =
                    if usable buffer then JsHeap.hiddenGet buffer JsHeap.HiddenSlot.arrayBufferHostChain
                    else JsHeap.undefined()
                let directHostChainId =
                    if JsHeap.kind directHostChainValue = JsHeap.ValueKind.number then JsHeap.intValue directHostChainValue else 0L
                let bufferHostChainId =
                    if JsHeap.kind bufferHostChainValue = JsHeap.ValueKind.number then JsHeap.intValue bufferHostChainValue else 0L
                JsHeap.kind byteLengthValue = JsHeap.ValueKind.number
                || usable bufferData
                || usable directData
                || directHostChainId > 0L
                || bufferHostChainId > 0L

        and byteChainRange (source: JsHeap.Value) (chainId: int64) (start: int64) (len: int64) =
            if chainId > 0L && not (usable source) then
                let chain = HostBuffer.ofInt chainId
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
                let builder = HostBuffer.beginBuilder()
                let mutable ok = 1L
                let mutable i = 0L
                while i < len && ok <> 0L do
                    let raw = JsHeap.getByValue source (JsHeap.int (start + i))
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

        and byteBodyChain (bodyValue: JsHeap.Value) =
            let byteLengthValue = (%JsHeap.sourceByteLengthQuotation) bodyValue
            let lengthValue = JsHeap.get bodyValue (JsHeap.nameLiteral "length")
            let mutable len =
                if JsHeap.kind byteLengthValue = JsHeap.ValueKind.number then
                    JsHeap.intValue byteLengthValue
                elif JsHeap.kind lengthValue = JsHeap.ValueKind.number then
                    JsHeap.intValue lengthValue
                else
                    0L
            if len < 0L then
                len <- 0L
            let byteOffsetValue = (%JsHeap.sourceByteOffsetQuotation) bodyValue
            let byteOffset =
                if JsHeap.kind byteOffsetValue = JsHeap.ValueKind.number then
                    JsHeap.intValue byteOffsetValue
                else
                    0L
            let buffer = (%JsHeap.sourceBufferQuotation) bodyValue
            let bufferData =
                if usable buffer then
                    arrayBufferData buffer
                else
                    JsHeap.undefined()
            let directData = arrayBufferData bodyValue
            let directHostChainValue = JsHeap.hiddenGet bodyValue JsHeap.HiddenSlot.arrayBufferHostChain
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
                        JsHeap.hiddenGet bodyValue JsHeap.HiddenSlot.arrayBufferHostOffset
                let hostOffset =
                    if JsHeap.kind hostOffsetValue = JsHeap.ValueKind.number then JsHeap.intValue hostOffsetValue else 0L
                byteChainRange (JsHeap.undefined()) hostChainId
                    (hostOffset + (if bufferHostChainId > 0L then byteOffset else 0L)) len
            else
                let source =
                    if usable bufferData then
                        bufferData
                    elif usable directData then
                        directData
                    else
                        bodyValue
                byteChainRange source 0L (if usable bufferData then byteOffset else 0L) len

        and writeBodyChain (bodyValue: JsHeap.Value) =
            if byteBackedBody bodyValue then
                byteBodyChain bodyValue
            else
                let builder = HostBuffer.beginBuilder()
                let body = JsHeap.toString bodyValue
                let len = JsHeap.stringLength body
                let mutable i = 0L
                let mutable ok = 1L
                while i < len && ok <> 0L do
                    ok <- HostBuffer.writeBuilderCodeUnit builder (JsHeap.stringCharCodeAt body i)
                    i <- i + 1L
                if ok = 0L then
                    HostBuffer.abortBuilder builder |> ignore
                    HostBuffer.none()
                else
                    HostBuffer.commitBuilder builder

        and collectHeaderPairs (headerInit: JsHeap.Value) =
            let pairs = JsHeap.newArray 0L
            if usable headerInit then
                let existingMap = JsHeap.hiddenGet headerInit JsHeap.HiddenSlot.headersMap
                if usable existingMap then
                    let keys = JsHeap.ownEnumerableStringKeys existingMap
                    let len = JsHeap.arrayLength keys
                    let mutable i = 0L
                    while i < len do
                        let key = JsHeap.arrayGetIndex keys i
                        let value = JsHeap.getOwnValueByKey existingMap key
                        if usable value then
                            JsHeap.arrayPush pairs key |> ignore
                            JsHeap.arrayPush pairs value |> ignore
                        i <- i + 1L
                else
                    let len = propLength headerInit
                    if len >= 0L && JsHeap.kind headerInit <> JsHeap.ValueKind.string then
                        let mutable i = 0L
                        while i < len do
                            let pair = JsHeap.getByValue headerInit (JsHeap.int i)
                            if usable pair && propLength pair >= 2L then
                                JsHeap.arrayPush pairs (lowerName (JsHeap.getByValue pair (JsHeap.int 0L))) |> ignore
                                JsHeap.arrayPush pairs (textOrEmpty (JsHeap.getByValue pair (JsHeap.int 1L))) |> ignore
                            i <- i + 1L
                    else
                        let keys = JsHeap.ownEnumerableStringKeys headerInit
                        let len = JsHeap.arrayLength keys
                        let mutable i = 0L
                        while i < len do
                            let key = JsHeap.arrayGetIndex keys i
                            let value = JsHeap.getOwnValueByKey headerInit key
                            if usable value then
                                JsHeap.arrayPush pairs (lowerName key) |> ignore
                                JsHeap.arrayPush pairs (textOrEmpty value) |> ignore
                            i <- i + 1L
            pairs

        and writeFetchMessage (requestId: int64) (url: JsHeap.Value) (methodText: JsHeap.Value) (headerInit: JsHeap.Value) (bodyText: JsHeap.Value) =
            let request = HostFetch.requestId requestId
            let builder = HostBuffer.beginBuilder()
            let mutable bodyChainId = 0L
            let mutable ok = writeMessageLine builder (JsHeap.stringLiteral "BRHTTP2")
            if ok <> 0L then ok <- writeMessageField builder methodText
            if ok <> 0L then
                let operations = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.domState
                let target =
                    if JsHeap.kind operations = JsHeap.ValueKind.object then
                        let resolve = JsHeap.get operations (JsHeap.nameLiteral "resolveUrl")
                        JsHeap.call1 resolve operations url
                    else url
                ok <- writeMessageField builder target
            let headers = collectHeaderPairs headerInit
            let count = JsHeap.arrayLength headers / 2L
            if ok <> 0L then ok <- writeMessageLine builder (JsHeap.toString (JsHeap.int count))
            let mutable i = 0L
            while i < JsHeap.arrayLength headers && ok <> 0L do
                ok <- writeMessageField builder (JsHeap.arrayGetIndex headers i)
                if ok <> 0L then ok <- writeMessageField builder (JsHeap.arrayGetIndex headers (i + 1L))
                i <- i + 2L
            if ok <> 0L then
                if isUndefinedOrNull bodyText then
                    ok <- writeMessageLine builder (JsHeap.stringLiteral "-1")
                else
                    bodyChainId <- HostBuffer.id (writeBodyChain bodyText)
                    ok <- writeMessageLine builder (JsHeap.concat (JsHeap.stringLiteral "chain:") (JsHeap.toString (JsHeap.int bodyChainId)))
            if ok = 0L then
                HostBuffer.abortBuilder builder |> ignore
                if bodyChainId > 0L then HostBuffer.release (HostBuffer.ofInt bodyChainId) |> ignore
                false
            else
                let messageChain = HostBuffer.commitBuilder builder
                if HostBuffer.id messageChain <= 0L then
                    if bodyChainId > 0L then HostBuffer.release (HostBuffer.ofInt bodyChainId) |> ignore
                    false
                else
                    let sent = HostFetch.sendMessageChain request messageChain <> 0L
                    if not sent then
                        HostBuffer.release messageChain |> ignore
                        if bodyChainId > 0L then HostBuffer.release (HostBuffer.ofInt bodyChainId) |> ignore
                    sent

        and fetchRoot () =
            let root = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.browserFetchState
            if usable root then
                root
            else
                let created = JsHeap.newObject()
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.browserFetchState created |> ignore
                created

        and fetchPending () =
            JsHeap.get (fetchRoot()) (JsHeap.nameLiteral "pending")

        and nextFetchId () =
            let root = fetchRoot()
            let current = JsHeap.hiddenGet root JsHeap.HiddenSlot.browserFetchNextId
            let id = if JsHeap.kind current = JsHeap.ValueKind.number then JsHeap.intValue current else 1L
            let mutable next = id + 1L
            if next <= 0L then next <- 1L
            JsHeap.hiddenSet root JsHeap.HiddenSlot.browserFetchNextId (JsHeap.int next) |> ignore
            id

        and startFetchEntry (input: JsHeap.Value) (init: JsHeap.Value) (entry: JsHeap.Value) =
            let initObj = if usable init then init else JsHeap.newObject()
            let internalUrl =
                if isObjectLike input then JsHeap.hiddenGet input JsHeap.HiddenSlot.requestUrl else JsHeap.undefined()
            let hasInternalRequest = usable internalUrl
            let inputUrl =
                if hasInternalRequest then JsHeap.undefined()
                elif isObjectLike input then JsHeap.get input (JsHeap.nameLiteral "url")
                else JsHeap.undefined()
            let source = isObjectLike input && (hasInternalRequest || usable inputUrl)
            let url =
                if hasInternalRequest then internalUrl
                elif source then JsHeap.toString inputUrl
                else JsHeap.toString input
            let initMethod = JsHeap.get initObj (JsHeap.nameLiteral "method")
            let sourceMethod =
                if hasInternalRequest then JsHeap.hiddenGet input JsHeap.HiddenSlot.requestMethod
                elif source then JsHeap.get input (JsHeap.nameLiteral "method")
                else JsHeap.undefined()
            let methodText =
                if usable initMethod then JsHeap.toString initMethod
                elif usable sourceMethod then JsHeap.toString sourceMethod
                else JsHeap.stringLiteral "GET"
            let headerInit0 = JsHeap.get initObj (JsHeap.nameLiteral "headers")
            let headerInit =
                if usable headerInit0 then headerInit0
                elif hasInternalRequest then JsHeap.hiddenGet input JsHeap.HiddenSlot.requestHeaders
                elif source then JsHeap.get input (JsHeap.nameLiteral "headers")
                else JsHeap.undefined()
            let body0 = JsHeap.get initObj (JsHeap.nameLiteral "body")
            let sourceBody =
                if hasInternalRequest then JsHeap.hiddenGet input JsHeap.HiddenSlot.requestBody
                elif source then JsHeap.get input (JsHeap.nameLiteral "body")
                else JsHeap.null_()
            let bodyText = if usable body0 then body0 else sourceBody
            let id = nextFetchId()
            JsHeap.set entry (JsHeap.nameLiteral "url") url |> ignore
            JsHeap.setByValue (fetchPending()) (JsHeap.int id) entry |> ignore
            if writeFetchMessage id url methodText headerInit bodyText then
                JsHeap.null_()
            else
                JsHeap.setByValue (fetchPending()) (JsHeap.int id) (JsHeap.undefined()) |> ignore
                typeErrorText (JsHeap.stringLiteral "fetch commit failed")

        and eventObject (eventType: JsHeap.Value) (target: JsHeap.Value) =
            JsObjectDef.defineDefault<EventBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "type") eventType
                JsObjectDef.data (JsHeap.nameLiteral "target") target
                JsObjectDef.data (JsHeap.nameLiteral "currentTarget") target
            ]
            |> JsObjectDef.value

        and fire (self: JsHeap.Value) (eventType: JsHeap.Value) =
            let ev = eventObject eventType self
            let listeners = JsHeap.hiddenGet self JsHeap.HiddenSlot.xhrListeners
            let list = JsHeap.getByValue listeners eventType
            if usable list then
                let len = JsHeap.arrayLength list
                let mutable i = 0L
                while i < len do
                    let fn = JsHeap.arrayGetIndex list i
                    if isFunction fn then
                        JsHeap.call1 fn self ev |> ignore
                    i <- i + 1L
            let prop = JsHeap.getByValue self (JsHeap.concat (JsHeap.stringLiteral "on") eventType)
            if isFunction prop then
                JsHeap.call1 prop self ev |> ignore
            JsHeap.undefined()

        and abortSignalCtor (arrowThis: JsHeap.Value) =
            let self = arrowThis
            JsHeap.set self (JsHeap.nameLiteral "aborted") (JsHeap.bool false) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "reason") (JsHeap.undefined()) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "onabort") (JsHeap.null_()) |> ignore
            JsHeap.hiddenSet self JsHeap.HiddenSlot.xhrListeners (JsHeap.newObject()) |> ignore
            self

        and makeAbortSignal () =
            let ctor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "AbortSignal")
            let proto = JsHeap.get ctor (JsHeap.nameLiteral "prototype")
            let signal = if isObjectLike proto then JsHeap.newObjectWithPrototype proto else JsHeap.newObject()
            abortSignalCtor signal |> ignore
            signal

        and abortSignalAbortStatic (_thisArg: JsHeap.Value) (reason: JsHeap.Value) =
            let signal = makeAbortSignal()
            JsHeap.set signal (JsHeap.nameLiteral "aborted") (JsHeap.bool true) |> ignore
            JsHeap.set signal (JsHeap.nameLiteral "reason") (if usable reason then reason else JsHeap.stringLiteral "AbortError") |> ignore
            signal

        and abortSignalTimeoutStatic (_thisArg: JsHeap.Value) (_delayMs: JsHeap.Value) =
            makeAbortSignal()

        and abortControllerCtor (arrowThis: JsHeap.Value) =
            let self = arrowThis
            JsHeap.set self (JsHeap.nameLiteral "signal") (makeAbortSignal()) |> ignore
            self

        and abortControllerAbort (arrowThis: JsHeap.Value) (reason: JsHeap.Value) =
            let signal = JsHeap.get arrowThis (JsHeap.nameLiteral "signal")
            if isObjectLike signal && JsHeap.get signal (JsHeap.nameLiteral "aborted") <> JsHeap.bool true then
                JsHeap.set signal (JsHeap.nameLiteral "aborted") (JsHeap.bool true) |> ignore
                JsHeap.set signal (JsHeap.nameLiteral "reason") (if usable reason then reason else JsHeap.stringLiteral "AbortError") |> ignore
                fire signal (JsHeap.stringLiteral "abort") |> ignore
            JsHeap.undefined()

        and failXhrObject (self: JsHeap.Value) =
            JsHeap.set self (JsHeap.nameLiteral "status") (JsHeap.int 0L) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "readyState") (JsHeap.int 4L) |> ignore
            fire self (JsHeap.stringLiteral "readystatechange") |> ignore
            fire self (JsHeap.stringLiteral "error") |> ignore
            fire self (JsHeap.stringLiteral "loadend") |> ignore
            JsHeap.undefined()

        and xhrCtor (arrowThis: JsHeap.Value) =
            let self = arrowThis
            JsHeap.set self (JsHeap.nameLiteral "readyState") (JsHeap.int 0L) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "status") (JsHeap.int 0L) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "statusText") (JsHeap.stringLiteral "") |> ignore
            JsHeap.set self (JsHeap.nameLiteral "responseText") (JsHeap.stringLiteral "") |> ignore
            JsHeap.set self (JsHeap.nameLiteral "response") (JsHeap.stringLiteral "") |> ignore
            JsHeap.set self (JsHeap.nameLiteral "responseType") (JsHeap.stringLiteral "") |> ignore
            JsHeap.set self (JsHeap.nameLiteral "responseURL") (JsHeap.stringLiteral "") |> ignore
            JsHeap.set self (JsHeap.nameLiteral "timeout") (JsHeap.int 0L) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "withCredentials") (JsHeap.bool false) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "onreadystatechange") (JsHeap.null_()) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "onload") (JsHeap.null_()) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "onerror") (JsHeap.null_()) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "onloadend") (JsHeap.null_()) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "onprogress") (JsHeap.null_()) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "ontimeout") (JsHeap.null_()) |> ignore
            let upload =
                JsObjectDef.defineDefault<XhrUploadBrand> [
                    JsObjectDef.method_ (JsHeap.nameLiteral "addEventListener") noop3
                    JsObjectDef.method_ (JsHeap.nameLiteral "removeEventListener") noop3
                ]
                |> JsObjectDef.value
            JsHeap.set self (JsHeap.nameLiteral "upload") upload |> ignore
            JsHeap.hiddenSet self JsHeap.HiddenSlot.xhrListeners (JsHeap.newObject()) |> ignore
            JsHeap.hiddenSet self JsHeap.HiddenSlot.xhrHeaders (JsHeap.newObject()) |> ignore
            JsHeap.hiddenSet self JsHeap.HiddenSlot.xhrResponseHeaders (JsHeap.newObject()) |> ignore
            JsHeap.hiddenSet self JsHeap.HiddenSlot.xhrMethod (JsHeap.stringLiteral "GET") |> ignore
            JsHeap.hiddenSet self JsHeap.HiddenSlot.xhrUrl (JsHeap.stringLiteral "") |> ignore
            JsHeap.hiddenSet self JsHeap.HiddenSlot.xhrAsync (JsHeap.bool true) |> ignore
            JsHeap.hiddenSet self JsHeap.HiddenSlot.xhrSeq (JsHeap.int 0L) |> ignore
            JsHeap.hiddenSet self JsHeap.HiddenSlot.xhrAborted (JsHeap.bool false) |> ignore
            self

        and noop3 (arrowThis: JsHeap.Value) (a: JsHeap.Value) (b: JsHeap.Value) =
            JsHeap.undefined()

        and xhrOpen (arrowThis: JsHeap.Value) (methodValue: JsHeap.Value) (urlValue: JsHeap.Value) (asyncFlag: JsHeap.Value) =
            JsHeap.hiddenSet arrowThis JsHeap.HiddenSlot.xhrMethod (if usable methodValue then JsHeap.toString methodValue else JsHeap.stringLiteral "GET") |> ignore
            JsHeap.hiddenSet arrowThis JsHeap.HiddenSlot.xhrUrl (textOrEmpty urlValue) |> ignore
            JsHeap.hiddenSet arrowThis JsHeap.HiddenSlot.xhrAsync (JsHeap.bool (asyncFlag <> JsHeap.bool false)) |> ignore
            JsHeap.hiddenSet arrowThis JsHeap.HiddenSlot.xhrAborted (JsHeap.bool false) |> ignore
            JsHeap.set arrowThis (JsHeap.nameLiteral "readyState") (JsHeap.int 1L) |> ignore
            fire arrowThis (JsHeap.stringLiteral "readystatechange") |> ignore
            JsHeap.undefined()

        and xhrSetRequestHeader (arrowThis: JsHeap.Value) (name: JsHeap.Value) (value: JsHeap.Value) =
            if usable name then
                JsHeap.setByValue (JsHeap.hiddenGet arrowThis JsHeap.HiddenSlot.xhrHeaders) (lowerName name) (textOrEmpty value) |> ignore
            JsHeap.undefined()

        and xhrGetResponseHeader (arrowThis: JsHeap.Value) (name: JsHeap.Value) =
            if usable name then
                let value = JsHeap.getByValue (JsHeap.hiddenGet arrowThis JsHeap.HiddenSlot.xhrResponseHeaders) (lowerName name)
                if usable value then value else JsHeap.null_()
            else
                JsHeap.null_()

        and xhrGetAllResponseHeaders (arrowThis: JsHeap.Value) =
            let headers = JsHeap.hiddenGet arrowThis JsHeap.HiddenSlot.xhrResponseHeaders
            let keys = JsHeap.ownEnumerableStringKeys headers
            let len = JsHeap.arrayLength keys
            let mutable out = JsHeap.stringLiteral ""
            let mutable i = 0L
            while i < len do
                let key = JsHeap.arrayGetIndex keys i
                let value = JsHeap.getOwnValueByKey headers key
                if usable value then
                    out <- JsHeap.concat out key
                    out <- JsHeap.concat out (JsHeap.stringLiteral ": ")
                    out <- JsHeap.concat out value
                    out <- JsHeap.concat out (JsHeap.stringLiteral "\r\n")
                i <- i + 1L
            out

        and xhrAbort (arrowThis: JsHeap.Value) =
            let seqValue = JsHeap.hiddenGet arrowThis JsHeap.HiddenSlot.xhrSeq
            let seq = if JsHeap.kind seqValue = JsHeap.ValueKind.number then JsHeap.intValue seqValue else 0L
            JsHeap.hiddenSet arrowThis JsHeap.HiddenSlot.xhrSeq (JsHeap.int (seq + 1L)) |> ignore
            JsHeap.hiddenSet arrowThis JsHeap.HiddenSlot.xhrAborted (JsHeap.bool true) |> ignore
            JsHeap.set arrowThis (JsHeap.nameLiteral "readyState") (JsHeap.int 0L) |> ignore
            JsHeap.undefined()

        and xhrAddEventListener (arrowThis: JsHeap.Value) (eventType: JsHeap.Value) (listener: JsHeap.Value) =
            if usable eventType && isFunction listener then
                let key = JsHeap.toString eventType
                let listeners = JsHeap.hiddenGet arrowThis JsHeap.HiddenSlot.xhrListeners
                let current = JsHeap.getByValue listeners key
                let list = if usable current then current else JsHeap.newArray 0L
                if not (usable current) then JsHeap.setByValue listeners key list |> ignore
                JsHeap.arrayPush list listener |> ignore
            JsHeap.undefined()

        and xhrRemoveEventListener (arrowThis: JsHeap.Value) (eventType: JsHeap.Value) (listener: JsHeap.Value) =
            if usable eventType then
                let list = JsHeap.getByValue (JsHeap.hiddenGet arrowThis JsHeap.HiddenSlot.xhrListeners) (JsHeap.toString eventType)
                if usable list then
                    let len = JsHeap.arrayLength list
                    let mutable i = 0L
                    while i < len do
                        if JsHeap.arrayGetIndex list i = listener then
                            JsHeap.arraySet list i (JsHeap.undefined()) |> ignore
                        i <- i + 1L
            JsHeap.undefined()

        and xhrSend (arrowThis: JsHeap.Value) (body: JsHeap.Value) =
            let seqValue = JsHeap.hiddenGet arrowThis JsHeap.HiddenSlot.xhrSeq
            let seq = if JsHeap.kind seqValue = JsHeap.ValueKind.number then JsHeap.intValue seqValue + 1L else 1L
            JsHeap.hiddenSet arrowThis JsHeap.HiddenSlot.xhrSeq (JsHeap.int seq) |> ignore
            JsHeap.hiddenSet arrowThis JsHeap.HiddenSlot.xhrAborted (JsHeap.bool false) |> ignore
            let options = JsHeap.newObject()
            JsHeap.set options (JsHeap.nameLiteral "method") (JsHeap.hiddenGet arrowThis JsHeap.HiddenSlot.xhrMethod) |> ignore
            JsHeap.set options (JsHeap.nameLiteral "headers") (JsHeap.hiddenGet arrowThis JsHeap.HiddenSlot.xhrHeaders) |> ignore
            if usable body then JsHeap.set options (JsHeap.nameLiteral "body") body |> ignore
            let entry = JsHeap.newObject()
            JsHeap.set entry (JsHeap.nameLiteral "xhr") arrowThis |> ignore
            JsHeap.set entry (JsHeap.nameLiteral "xhrSeq") (JsHeap.int seq) |> ignore
            let err = startFetchEntry (JsHeap.hiddenGet arrowThis JsHeap.HiddenSlot.xhrUrl) options entry
            if usable err then failXhrObject arrowThis |> ignore
            JsHeap.undefined()

        let objectProto = JsHeap.get (JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Object")) (JsHeap.nameLiteral "prototype")

        let fetchState = JsHeap.newObject()
        JsHeap.set fetchState (JsHeap.nameLiteral "pending") (JsHeap.newObject()) |> ignore
        JsHeap.hiddenSet fetchState JsHeap.HiddenSlot.browserFetchNextId (JsHeap.int 1L) |> ignore
        JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.browserFetchState fetchState |> ignore
        let headersProto =
            JsObjectDef.defineDefault<HeadersBrand> [
                JsObjectDef.method_ (JsHeap.nameLiteral "get") headersGet
                JsObjectDef.method_ (JsHeap.nameLiteral "has") headersHas
                JsObjectDef.method_ (JsHeap.nameLiteral "set") headersSet
                JsObjectDef.method_ (JsHeap.nameLiteral "append") headersAppend
                JsObjectDef.method_ (JsHeap.nameLiteral "delete") headersDelete
                JsObjectDef.method_ (JsHeap.nameLiteral "forEach") headersForEach
                JsObjectDef.method_ (JsHeap.nameLiteral "entries") headersEntries
                JsObjectDef.namedMethod (JsHeap.nameLiteral "@@1") (JsHeap.nameLiteral "[Symbol.iterator]") headersEntries
            ]
            |> JsObjectDef.value
        let headersCtorValue = JsHeap.functionValue headersCtor (JsHeap.nameLiteral "Headers")
        JsHeap.defineOwnData headersCtorValue (JsHeap.nameLiteral "prototype") headersProto |> ignore
        JsHeap.defineOwnData headersProto (JsHeap.nameLiteral "constructor") headersCtorValue |> ignore
        publish (JsHeap.nameLiteral "Headers") headersCtorValue |> ignore

        let requestProto =
            JsObjectDef.defineDefault<RequestBrand> [
                JsObjectDef.method_ (JsHeap.nameLiteral "clone") requestClone
            ]
            |> JsObjectDef.value
        let requestCtorValue = JsHeap.functionValue requestCtor (JsHeap.nameLiteral "Request")
        JsHeap.defineOwnData requestCtorValue (JsHeap.nameLiteral "prototype") requestProto |> ignore
        JsHeap.defineOwnData requestProto (JsHeap.nameLiteral "constructor") requestCtorValue |> ignore
        publish (JsHeap.nameLiteral "Request") requestCtorValue |> ignore

        let readableStreamReaderProto =
            JsObjectDef.defineDefault<ReadableStreamDefaultReaderBrand> [
                JsObjectDef.method_ (JsHeap.nameLiteral "read") readableStreamReaderRead
                JsObjectDef.method_ (JsHeap.nameLiteral "cancel") readableStreamReaderCancel
                JsObjectDef.method_ (JsHeap.nameLiteral "releaseLock") readableStreamReaderReleaseLock
            ]
            |> JsObjectDef.value
        let readableStreamReaderCtorValue = JsHeap.functionValue readableStreamDefaultReaderCtor (JsHeap.nameLiteral "ReadableStreamDefaultReader")
        JsHeap.defineOwnData readableStreamReaderCtorValue (JsHeap.nameLiteral "prototype") readableStreamReaderProto |> ignore
        JsHeap.defineOwnData readableStreamReaderProto (JsHeap.nameLiteral "constructor") readableStreamReaderCtorValue |> ignore
        publish (JsHeap.nameLiteral "ReadableStreamDefaultReader") readableStreamReaderCtorValue |> ignore

        let readableStreamControllerProto =
            JsObjectDef.defineDefault<ReadableStreamDefaultControllerBrand> [
                JsObjectDef.method_ (JsHeap.nameLiteral "enqueue") readableStreamControllerEnqueue
                JsObjectDef.method_ (JsHeap.nameLiteral "close") readableStreamControllerClose
                JsObjectDef.method_ (JsHeap.nameLiteral "error") readableStreamControllerError
            ]
            |> JsObjectDef.value
        let readableStreamControllerCtorValue = JsHeap.functionValue readableStreamDefaultControllerCtor (JsHeap.nameLiteral "ReadableStreamDefaultController")
        JsHeap.defineOwnData readableStreamControllerCtorValue (JsHeap.nameLiteral "prototype") readableStreamControllerProto |> ignore
        JsHeap.defineOwnData readableStreamControllerProto (JsHeap.nameLiteral "constructor") readableStreamControllerCtorValue |> ignore
        publish (JsHeap.nameLiteral "ReadableStreamDefaultController") readableStreamControllerCtorValue |> ignore

        let readableStreamProto =
            JsObjectDef.defineDefault<ReadableStreamBrand> [
                JsObjectDef.method_ (JsHeap.nameLiteral "getReader") readableStreamGetReader
                JsObjectDef.method_ (JsHeap.nameLiteral "cancel") readableStreamCancel
            ]
            |> JsObjectDef.value
        let readableStreamCtorValue = JsHeap.functionValue readableStreamCtor (JsHeap.nameLiteral "ReadableStream")
        JsHeap.defineOwnData readableStreamCtorValue (JsHeap.nameLiteral "prototype") readableStreamProto |> ignore
        JsHeap.defineOwnData readableStreamProto (JsHeap.nameLiteral "constructor") readableStreamCtorValue |> ignore
        publish (JsHeap.nameLiteral "ReadableStream") readableStreamCtorValue |> ignore

        let abortSignalProto =
            JsObjectDef.defineDefault<AbortSignalBrand> [
                JsObjectDef.method_ (JsHeap.nameLiteral "addEventListener") xhrAddEventListener
                JsObjectDef.method_ (JsHeap.nameLiteral "removeEventListener") xhrRemoveEventListener
            ]
            |> JsObjectDef.value
        let abortSignalCtorValue = JsHeap.functionValue abortSignalCtor (JsHeap.nameLiteral "AbortSignal")
        JsHeap.defineOwnData abortSignalCtorValue (JsHeap.nameLiteral "prototype") abortSignalProto |> ignore
        JsHeap.defineOwnData abortSignalProto (JsHeap.nameLiteral "constructor") abortSignalCtorValue |> ignore
        JsHeap.defineOwnData abortSignalCtorValue (JsHeap.nameLiteral "abort") (JsHeap.functionValue abortSignalAbortStatic (JsHeap.nameLiteral "AbortSignal.abort")) |> ignore
        JsHeap.defineOwnData abortSignalCtorValue (JsHeap.nameLiteral "timeout") (JsHeap.functionValue abortSignalTimeoutStatic (JsHeap.nameLiteral "AbortSignal.timeout")) |> ignore
        publish (JsHeap.nameLiteral "AbortSignal") abortSignalCtorValue |> ignore

        let abortControllerProto =
            JsObjectDef.defineDefault<AbortControllerBrand> [
                JsObjectDef.method_ (JsHeap.nameLiteral "abort") abortControllerAbort
            ]
            |> JsObjectDef.value
        let abortControllerCtorValue = JsHeap.functionValue abortControllerCtor (JsHeap.nameLiteral "AbortController")
        JsHeap.defineOwnData abortControllerCtorValue (JsHeap.nameLiteral "prototype") abortControllerProto |> ignore
        JsHeap.defineOwnData abortControllerProto (JsHeap.nameLiteral "constructor") abortControllerCtorValue |> ignore
        publish (JsHeap.nameLiteral "AbortController") abortControllerCtorValue |> ignore

        let textDecoderProto =
            JsObjectDef.defineDefault<TextDecoderBrand> [
                JsObjectDef.method_ (JsHeap.nameLiteral "decode") textDecoderDecode
            ]
            |> JsObjectDef.defineGetter (JsHeap.nameLiteral "encoding")
                (JsHeap.functionValue textDecoderEncoding (JsHeap.nameLiteral "get encoding")) false true
            |> JsObjectDef.defineGetter (JsHeap.nameLiteral "fatal")
                (JsHeap.functionValue textDecoderFatal (JsHeap.nameLiteral "get fatal")) false true
            |> JsObjectDef.defineGetter (JsHeap.nameLiteral "ignoreBOM")
                (JsHeap.functionValue textDecoderIgnoreBOM (JsHeap.nameLiteral "get ignoreBOM")) false true
            |> JsObjectDef.value
        let textDecoderCtorValue = JsHeap.functionValue textDecoderCall (JsHeap.nameLiteral "TextDecoder")
        JsHeap.hiddenSet textDecoderCtorValue JsHeap.HiddenSlot.constructImplementation
            (JsHeap.functionValue textDecoderCtor (JsHeap.nameLiteral "TextDecoder.construct")) |> ignore
        JsHeap.defineOwnData textDecoderCtorValue (JsHeap.nameLiteral "prototype") textDecoderProto |> ignore
        JsHeap.defineOwnData textDecoderProto (JsHeap.nameLiteral "constructor") textDecoderCtorValue |> ignore
        publish (JsHeap.nameLiteral "TextDecoder") textDecoderCtorValue |> ignore

        let responseProto =
            JsObjectDef.defineDefault<ResponseBrand> [
                JsObjectDef.method_ (JsHeap.nameLiteral "text") responseText
                JsObjectDef.method_ (JsHeap.nameLiteral "json") responseJson
                JsObjectDef.method_ (JsHeap.nameLiteral "arrayBuffer") responseArrayBuffer
                JsObjectDef.method_ (JsHeap.nameLiteral "blob") responseBlob
                JsObjectDef.method_ (JsHeap.nameLiteral "clone") responseClone
            ]
            |> JsObjectDef.value
        let responseCtorValue = JsHeap.functionValue responseCtor (JsHeap.nameLiteral "Response")
        JsHeap.defineOwnData responseCtorValue (JsHeap.nameLiteral "prototype") responseProto |> ignore
        JsHeap.defineOwnData responseProto (JsHeap.nameLiteral "constructor") responseCtorValue |> ignore
        publish (JsHeap.nameLiteral "Response") responseCtorValue |> ignore

        let xhrProto =
            JsObjectDef.defineDefault<XhrBrand> [
                JsObjectDef.method_ (JsHeap.nameLiteral "open") xhrOpen
                JsObjectDef.method_ (JsHeap.nameLiteral "setRequestHeader") xhrSetRequestHeader
                JsObjectDef.method_ (JsHeap.nameLiteral "getResponseHeader") xhrGetResponseHeader
                JsObjectDef.method_ (JsHeap.nameLiteral "getAllResponseHeaders") xhrGetAllResponseHeaders
                JsObjectDef.method_ (JsHeap.nameLiteral "overrideMimeType") noop3
                JsObjectDef.method_ (JsHeap.nameLiteral "abort") xhrAbort
                JsObjectDef.method_ (JsHeap.nameLiteral "addEventListener") xhrAddEventListener
                JsObjectDef.method_ (JsHeap.nameLiteral "removeEventListener") xhrRemoveEventListener
                JsObjectDef.method_ (JsHeap.nameLiteral "send") xhrSend
            ]
            |> JsObjectDef.value
        let xhrCtorValue = JsHeap.functionValue xhrCtor (JsHeap.nameLiteral "XMLHttpRequest")
        JsHeap.defineOwnData xhrCtorValue (JsHeap.nameLiteral "prototype") xhrProto |> ignore
        JsHeap.defineOwnData xhrProto (JsHeap.nameLiteral "constructor") xhrCtorValue |> ignore
        JsHeap.defineOwnData xhrCtorValue (JsHeap.nameLiteral "UNSENT") (JsHeap.int 0L) |> ignore
        JsHeap.defineOwnData xhrCtorValue (JsHeap.nameLiteral "OPENED") (JsHeap.int 1L) |> ignore
        JsHeap.defineOwnData xhrCtorValue (JsHeap.nameLiteral "HEADERS_RECEIVED") (JsHeap.int 2L) |> ignore
        JsHeap.defineOwnData xhrCtorValue (JsHeap.nameLiteral "LOADING") (JsHeap.int 3L) |> ignore
        JsHeap.defineOwnData xhrCtorValue (JsHeap.nameLiteral "DONE") (JsHeap.int 4L) |> ignore
        JsHeap.defineOwnData xhrProto (JsHeap.nameLiteral "UNSENT") (JsHeap.int 0L) |> ignore
        JsHeap.defineOwnData xhrProto (JsHeap.nameLiteral "OPENED") (JsHeap.int 1L) |> ignore
        JsHeap.defineOwnData xhrProto (JsHeap.nameLiteral "HEADERS_RECEIVED") (JsHeap.int 2L) |> ignore
        JsHeap.defineOwnData xhrProto (JsHeap.nameLiteral "LOADING") (JsHeap.int 3L) |> ignore
        JsHeap.defineOwnData xhrProto (JsHeap.nameLiteral "DONE") (JsHeap.int 4L) |> ignore
        publish (JsHeap.nameLiteral "XMLHttpRequest") xhrCtorValue |> ignore

        JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Response")
    @>

let fetchTransportGlobalsQuotation : Expr<JsHeap.Value> =
    <@
        let rec isUndefinedOrNull (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_

        and usable (value: JsHeap.Value) =
            not (isUndefinedOrNull value)

        and isFunction (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.function_

        and isObjectLike (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.object || kind = JsHeap.ValueKind.array || kind = JsHeap.ValueKind.function_

        and textOrEmpty (value: JsHeap.Value) =
            if usable value then JsHeap.toString value else JsHeap.stringLiteral ""

        and contentTypeOrDefault (value: JsHeap.Value) =
            let text = textOrEmpty value
            if JsHeap.stringLength text > 0L then text else JsHeap.stringLiteral "text/html"

        and fromCodeUnit (codeUnit: int64) =
            JsHeap.stringFromCodeUnit codeUnit

        and lowerName (value: JsHeap.Value) =
            let text = textOrEmpty value
            let len = JsHeap.stringLength text
            let mutable out = JsHeap.stringLiteral ""
            let mutable i = 0L
            while i < len do
                let mutable code = JsHeap.stringCharCodeAt text i
                if code >= 65L && code <= 90L then
                    code <- code + 32L
                out <- JsHeap.concat out (fromCodeUnit code)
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

        and stringContains (textValue: JsHeap.Value) (needleValue: JsHeap.Value) =
            let text = JsHeap.toString textValue
            let needle = JsHeap.toString needleValue
            let textLen = JsHeap.stringLength text
            let needleLen = JsHeap.stringLength needle
            let mutable found = false
            let mutable i = 0L
            if needleLen = 0L then
                found <- true
            else
                while not found && i + needleLen <= textLen do
                    let mutable j = 0L
                    let mutable same = true
                    while same && j < needleLen do
                        if JsHeap.stringCharCodeAt text (i + j) <> JsHeap.stringCharCodeAt needle j then
                            same <- false
                        j <- j + 1L
                    if same then found <- true
                    i <- i + 1L
            found

        and traceXhrMediaCompletion (url: JsHeap.Value) (status: int64) (bodyChainId: int64) (responseType: JsHeap.Value) (mode: JsHeap.Value) =
            if stringContains url (JsHeap.stringLiteral "googlevideo.com/videoplayback") then
                let bytes =
                    if bodyChainId > 0L then
                        HostBuffer.length (HostBuffer.ofInt bodyChainId)
                    else
                        0L
                let mutable message = JsHeap.stringLiteral "[xhr-media] complete url="
                message <- JsHeap.concat message url
                message <- JsHeap.concat message (JsHeap.stringLiteral " status=")
                message <- JsHeap.concat message (JsHeap.toString (JsHeap.int status))
                message <- JsHeap.concat message (JsHeap.stringLiteral " responseType=")
                message <- JsHeap.concat message (JsHeap.toString responseType)
                message <- JsHeap.concat message (JsHeap.stringLiteral " mode=")
                message <- JsHeap.concat message mode
                message <- JsHeap.concat message (JsHeap.stringLiteral " chain=")
                message <- JsHeap.concat message (JsHeap.toString (JsHeap.int bodyChainId))
                message <- JsHeap.concat message (JsHeap.stringLiteral " bytes=")
                message <- JsHeap.concat message (JsHeap.toString (JsHeap.int bytes))
                JsHeap.consoleLogValue message |> ignore
                JsHeap.consoleLogNewline() |> ignore

        and propLength (value: JsHeap.Value) =
            let lenValue = JsHeap.get value (JsHeap.nameLiteral "length")
            if JsHeap.kind lenValue = JsHeap.ValueKind.number then JsHeap.intValue lenValue else -1L

        and intProperty (obj: JsHeap.Value) (name: JsHeap.Name) =
            let value = JsHeap.get obj name
            if JsHeap.kind value = JsHeap.ValueKind.number then JsHeap.intValue value else 0L

        and intHidden (obj: JsHeap.Value) (slot: int64) =
            let value = JsHeap.hiddenGet obj slot
            if JsHeap.kind value = JsHeap.ValueKind.number then JsHeap.intValue value else 0L

        and arrayBufferData (value: JsHeap.Value) =
            JsHeap.hiddenGet value JsHeap.HiddenSlot.arrayBufferData

        and prototypeForGlobal (name: JsHeap.Name) =
            let ctor = JsHeap.get (ensureGlobalAliases()) name
            let prototype = JsHeap.get ctor (JsHeap.nameLiteral "prototype")
            if isObjectLike prototype then prototype else JsHeap.null_()

        and finishArrayBufferSurface (buffer: JsHeap.Value) =
            let prototype = prototypeForGlobal (JsHeap.nameLiteral "ArrayBuffer")
            if isObjectLike prototype then JsHeap.setPrototype buffer prototype |> ignore
            buffer

        and ensureGlobalAliases () =
            let globalObj = JsHeap.globalThis()
            JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "window") globalObj |> ignore
            JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "self") globalObj |> ignore
            JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "globalThis") globalObj |> ignore
            JsHeap.setGlobal (JsHeap.nameLiteral "window") globalObj |> ignore
            JsHeap.setGlobal (JsHeap.nameLiteral "self") globalObj |> ignore
            JsHeap.setGlobal (JsHeap.nameLiteral "globalThis") globalObj |> ignore
            globalObj

        and publishReplace (name: JsHeap.Name) (value: JsHeap.Value) =
            let globalObj = ensureGlobalAliases()
            JsHeap.set globalObj name value |> ignore
            JsHeap.defineOwnData globalObj name value |> ignore
            JsHeap.setGlobal name value |> ignore
            let win = JsHeap.get globalObj (JsHeap.nameLiteral "window")
            if usable win then
                JsHeap.set win name value |> ignore
                JsHeap.defineOwnData win name value |> ignore
            value

        and construct1 (ctor: JsHeap.Value) (arg0: JsHeap.Value) =
            let proto = JsHeap.get ctor (JsHeap.nameLiteral "prototype")
            let obj = if isObjectLike proto then JsHeap.newObjectWithPrototype proto else JsHeap.newObject()
            let result = JsHeap.call1 ctor obj arg0
            if isObjectLike result then result else obj

        and construct2 (ctor: JsHeap.Value) (arg0: JsHeap.Value) (arg1: JsHeap.Value) =
            let proto = JsHeap.get ctor (JsHeap.nameLiteral "prototype")
            let obj = if isObjectLike proto then JsHeap.newObjectWithPrototype proto else JsHeap.newObject()
            let result = JsHeap.call2 ctor obj arg0 arg1
            if isObjectLike result then result else obj

        and makeReadableStreamFromLazyBody (owner: JsHeap.Value) =
            let streamCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "ReadableStream")
            let stream =
                if isFunction streamCtor then
                    construct1 streamCtor (JsHeap.undefined())
                else
                    JsHeap.newObject()
            JsHeap.set stream (JsHeap.nameLiteral "__browserReadableStreamQueue") (JsHeap.newArray 0L) |> ignore
            JsHeap.set stream (JsHeap.nameLiteral "__browserReadableStreamIndex") (JsHeap.int 0L) |> ignore
            JsHeap.set stream (JsHeap.nameLiteral "__browserReadableStreamClosed") (JsHeap.bool true) |> ignore
            JsHeap.set stream (JsHeap.nameLiteral "__browserReadableStreamError") (JsHeap.undefined()) |> ignore
            JsHeap.set stream (JsHeap.nameLiteral "__browserReadableStreamReader") (JsHeap.undefined()) |> ignore
            JsHeap.set stream (JsHeap.nameLiteral "__browserReadableStreamOwner") owner |> ignore
            JsHeap.set stream (JsHeap.nameLiteral "__browserReadableStreamLazyBody") (JsHeap.bool true) |> ignore
            JsHeap.set stream (JsHeap.nameLiteral "locked") (JsHeap.bool false) |> ignore
            stream

        and makeTypeError (message: JsHeap.Value) =
            let ctor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "TypeError")
            if isFunction ctor then construct1 ctor message else message

        and typeErrorText (message: JsHeap.Value) =
            JsHeap.concat (JsHeap.stringLiteral "TypeError: ") (textOrEmpty message)

        and writeMessageText (builder: HostBuffer.Builder) (textValue: JsHeap.Value) =
            let text = textOrEmpty textValue
            let len = JsHeap.stringLength text
            let mutable i = 0L
            let mutable ok = 1L
            while i < len && ok <> 0L do
                ok <- HostBuffer.writeBuilderCodeUnit builder (JsHeap.stringCharCodeAt text i)
                i <- i + 1L
            ok

        and writeMessageLine (builder: HostBuffer.Builder) (textValue: JsHeap.Value) =
            let ok = writeMessageText builder textValue
            if ok = 0L then 0L else HostBuffer.writeBuilderCodeUnit builder 10L

        and writeMessageField (builder: HostBuffer.Builder) (textValue: JsHeap.Value) =
            let text = textOrEmpty textValue
            let ok = writeMessageLine builder (JsHeap.toString (JsHeap.int (JsHeap.stringLength text)))
            if ok = 0L then 0L else writeMessageText builder text

        and byteBackedBody (bodyValue: JsHeap.Value) =
            if not (isObjectLike bodyValue) then
                false
            else
                let byteLengthValue = (%JsHeap.sourceByteLengthQuotation) bodyValue
                let buffer = (%JsHeap.sourceBufferQuotation) bodyValue
                let bufferData =
                    if usable buffer then arrayBufferData buffer
                    else JsHeap.undefined()
                let directData = arrayBufferData bodyValue
                let directHostChainValue = JsHeap.hiddenGet bodyValue JsHeap.HiddenSlot.arrayBufferHostChain
                let bufferHostChainValue =
                    if usable buffer then JsHeap.hiddenGet buffer JsHeap.HiddenSlot.arrayBufferHostChain
                    else JsHeap.undefined()
                let directHostChainId =
                    if JsHeap.kind directHostChainValue = JsHeap.ValueKind.number then JsHeap.intValue directHostChainValue else 0L
                let bufferHostChainId =
                    if JsHeap.kind bufferHostChainValue = JsHeap.ValueKind.number then JsHeap.intValue bufferHostChainValue else 0L
                JsHeap.kind byteLengthValue = JsHeap.ValueKind.number
                || usable bufferData
                || usable directData
                || directHostChainId > 0L
                || bufferHostChainId > 0L

        and byteBodyChain (bodyValue: JsHeap.Value) =
            let byteLengthValue = (%JsHeap.sourceByteLengthQuotation) bodyValue
            let lengthValue = JsHeap.get bodyValue (JsHeap.nameLiteral "length")
            let mutable len =
                if JsHeap.kind byteLengthValue = JsHeap.ValueKind.number then
                    JsHeap.intValue byteLengthValue
                elif JsHeap.kind lengthValue = JsHeap.ValueKind.number then
                    JsHeap.intValue lengthValue
                else
                    0L
            if len < 0L then
                len <- 0L
            let byteOffsetValue = (%JsHeap.sourceByteOffsetQuotation) bodyValue
            let byteOffset =
                if JsHeap.kind byteOffsetValue = JsHeap.ValueKind.number then
                    JsHeap.intValue byteOffsetValue
                else
                    0L
            let buffer = (%JsHeap.sourceBufferQuotation) bodyValue
            let bufferData =
                if usable buffer then
                    arrayBufferData buffer
                else
                    JsHeap.undefined()
            let directData = arrayBufferData bodyValue
            let directHostChainValue = JsHeap.hiddenGet bodyValue JsHeap.HiddenSlot.arrayBufferHostChain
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
                        JsHeap.hiddenGet bodyValue JsHeap.HiddenSlot.arrayBufferHostOffset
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
                        bodyValue
                let sourceOffset =
                    if usable bufferData then byteOffset else 0L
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

        and writeBodyChain (bodyValue: JsHeap.Value) =
            if byteBackedBody bodyValue then
                byteBodyChain bodyValue
            else
                let builder = HostBuffer.beginBuilder()
                let body = JsHeap.toString bodyValue
                let len = JsHeap.stringLength body
                let mutable i = 0L
                let mutable ok = 1L
                while i < len && ok <> 0L do
                    ok <- HostBuffer.writeBuilderCodeUnit builder (JsHeap.stringCharCodeAt body i)
                    i <- i + 1L
                if ok = 0L then
                    HostBuffer.abortBuilder builder |> ignore
                    HostBuffer.none()
                else
                    HostBuffer.commitBuilder builder

        and collectHeaderPairs (headerInit: JsHeap.Value) =
            let pairs = JsHeap.newArray 0L
            if usable headerInit then
                let existingMap = JsHeap.hiddenGet headerInit JsHeap.HiddenSlot.headersMap
                if usable existingMap then
                    let keys = JsHeap.ownEnumerableStringKeys existingMap
                    let len = JsHeap.arrayLength keys
                    let mutable i = 0L
                    while i < len do
                        let key = JsHeap.arrayGetIndex keys i
                        let value = JsHeap.getOwnValueByKey existingMap key
                        if usable value then
                            JsHeap.arrayPush pairs key |> ignore
                            JsHeap.arrayPush pairs value |> ignore
                        i <- i + 1L
                else
                    let len = propLength headerInit
                    if len >= 0L && JsHeap.kind headerInit <> JsHeap.ValueKind.string then
                        let mutable i = 0L
                        while i < len do
                            let pair = JsHeap.getByValue headerInit (JsHeap.int i)
                            if usable pair && propLength pair >= 2L then
                                JsHeap.arrayPush pairs (lowerName (JsHeap.getByValue pair (JsHeap.int 0L))) |> ignore
                                JsHeap.arrayPush pairs (textOrEmpty (JsHeap.getByValue pair (JsHeap.int 1L))) |> ignore
                            i <- i + 1L
                    else
                        let keys = JsHeap.ownEnumerableStringKeys headerInit
                        let len = JsHeap.arrayLength keys
                        let mutable i = 0L
                        while i < len do
                            let key = JsHeap.arrayGetIndex keys i
                            let value = JsHeap.getOwnValueByKey headerInit key
                            if usable value then
                                JsHeap.arrayPush pairs (lowerName key) |> ignore
                                JsHeap.arrayPush pairs (textOrEmpty value) |> ignore
                            i <- i + 1L
            pairs

        and writeFetchMessage (requestId: int64) (url: JsHeap.Value) (methodText: JsHeap.Value) (headerInit: JsHeap.Value) (bodyText: JsHeap.Value) =
            let request = HostFetch.requestId requestId
            let builder = HostBuffer.beginBuilder()
            let mutable bodyChainId = 0L
            let mutable ok = writeMessageLine builder (JsHeap.stringLiteral "BRHTTP2")
            if ok <> 0L then ok <- writeMessageField builder methodText
            if ok <> 0L then
                let operations = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.domState
                let target =
                    if JsHeap.kind operations = JsHeap.ValueKind.object then
                        let resolve = JsHeap.get operations (JsHeap.nameLiteral "resolveUrl")
                        JsHeap.call1 resolve operations url
                    else url
                ok <- writeMessageField builder target
            let headers = collectHeaderPairs headerInit
            let count = JsHeap.arrayLength headers / 2L
            if ok <> 0L then ok <- writeMessageLine builder (JsHeap.toString (JsHeap.int count))
            let mutable i = 0L
            while i < JsHeap.arrayLength headers && ok <> 0L do
                ok <- writeMessageField builder (JsHeap.arrayGetIndex headers i)
                if ok <> 0L then ok <- writeMessageField builder (JsHeap.arrayGetIndex headers (i + 1L))
                i <- i + 2L
            if ok <> 0L then
                if isUndefinedOrNull bodyText then
                    ok <- writeMessageLine builder (JsHeap.stringLiteral "-1")
                else
                    bodyChainId <- HostBuffer.id (writeBodyChain bodyText)
                    ok <- writeMessageLine builder (JsHeap.concat (JsHeap.stringLiteral "chain:") (JsHeap.toString (JsHeap.int bodyChainId)))
            if ok = 0L then
                HostBuffer.abortBuilder builder |> ignore
                if bodyChainId > 0L then HostBuffer.release (HostBuffer.ofInt bodyChainId) |> ignore
                false
            else
                let messageChain = HostBuffer.commitBuilder builder
                if HostBuffer.id messageChain <= 0L then
                    if bodyChainId > 0L then HostBuffer.release (HostBuffer.ofInt bodyChainId) |> ignore
                    false
                else
                    let sent = HostFetch.sendMessageChain request messageChain <> 0L
                    if not sent then
                        HostBuffer.release messageChain |> ignore
                        if bodyChainId > 0L then HostBuffer.release (HostBuffer.ofInt bodyChainId) |> ignore
                    sent

        and fetchRoot () =
            let root = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.browserFetchState
            if usable root then
                root
            else
                let created = JsHeap.newObject()
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.browserFetchState created |> ignore
                created

        and ensureFetchState () =
            let root = fetchRoot()
            let pending = JsHeap.get root (JsHeap.nameLiteral "pending")
            if not (usable pending) then
                JsHeap.set root (JsHeap.nameLiteral "pending") (JsHeap.newObject()) |> ignore
            let nextId = JsHeap.hiddenGet root JsHeap.HiddenSlot.browserFetchNextId
            if JsHeap.kind nextId <> JsHeap.ValueKind.number then
                JsHeap.hiddenSet root JsHeap.HiddenSlot.browserFetchNextId (JsHeap.int 1L) |> ignore
            root

        and fetchPending () =
            JsHeap.get (ensureFetchState()) (JsHeap.nameLiteral "pending")

        and nextFetchId () =
            let root = ensureFetchState()
            let current = JsHeap.hiddenGet root JsHeap.HiddenSlot.browserFetchNextId
            let id = if JsHeap.kind current = JsHeap.ValueKind.number then JsHeap.intValue current else 1L
            let mutable next = id + 1L
            if next <= 0L then next <- 1L
            JsHeap.hiddenSet root JsHeap.HiddenSlot.browserFetchNextId (JsHeap.int next) |> ignore
            id

        and startFetchEntry (input: JsHeap.Value) (init: JsHeap.Value) (entry: JsHeap.Value) =
            let initObj = if usable init then init else JsHeap.newObject()
            let internalUrl =
                if isObjectLike input then JsHeap.hiddenGet input JsHeap.HiddenSlot.requestUrl else JsHeap.undefined()
            let hasInternalRequest = usable internalUrl
            let inputUrl =
                if hasInternalRequest then JsHeap.undefined()
                elif isObjectLike input then JsHeap.get input (JsHeap.nameLiteral "url")
                else JsHeap.undefined()
            let source = isObjectLike input && (hasInternalRequest || usable inputUrl)
            let url =
                if hasInternalRequest then internalUrl
                elif source then JsHeap.toString inputUrl
                else JsHeap.toString input
            let initMethod = JsHeap.get initObj (JsHeap.nameLiteral "method")
            let sourceMethod =
                if hasInternalRequest then JsHeap.hiddenGet input JsHeap.HiddenSlot.requestMethod
                elif source then JsHeap.get input (JsHeap.nameLiteral "method")
                else JsHeap.undefined()
            let methodText =
                if usable initMethod then JsHeap.toString initMethod
                elif usable sourceMethod then JsHeap.toString sourceMethod
                else JsHeap.stringLiteral "GET"
            let headerInit0 = JsHeap.get initObj (JsHeap.nameLiteral "headers")
            let headerInit =
                if usable headerInit0 then headerInit0
                elif hasInternalRequest then JsHeap.hiddenGet input JsHeap.HiddenSlot.requestHeaders
                elif source then JsHeap.get input (JsHeap.nameLiteral "headers")
                else JsHeap.undefined()
            let body0 = JsHeap.get initObj (JsHeap.nameLiteral "body")
            let sourceBody =
                if hasInternalRequest then JsHeap.hiddenGet input JsHeap.HiddenSlot.requestBody
                elif source then JsHeap.get input (JsHeap.nameLiteral "body")
                else JsHeap.null_()
            let bodyText = if usable body0 then body0 else sourceBody
            let id = nextFetchId()
            JsHeap.set entry (JsHeap.nameLiteral "url") url |> ignore
            JsHeap.setByValue (fetchPending()) (JsHeap.int id) entry |> ignore
            if writeFetchMessage id url methodText headerInit bodyText then
                JsHeap.null_()
            else
                JsHeap.setByValue (fetchPending()) (JsHeap.int id) (JsHeap.undefined()) |> ignore
                typeErrorText (JsHeap.stringLiteral "fetch commit failed")

        and hostChainByteArray (chainId: int64) =
            let chain = HostBuffer.ofInt chainId
            let len = HostBuffer.length chain
            let data = JsHeap.newArray len
            let mutable i = 0L
            while i < len do
                JsHeap.arraySet data i (JsHeap.int (HostBuffer.byteAt chain i)) |> ignore
                i <- i + 1L
            data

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
            JsHeap.hiddenSet buffer JsHeap.HiddenSlot.arrayBufferByteLength (JsHeap.int len) |> ignore
            buffer

        and chainToTextAndRelease (chainId: int64) =
            let chain = HostBuffer.ofInt chainId
            let len = HostBuffer.length chain
            let mutable out = JsHeap.stringLiteral ""
            let mutable chunk = JsHeap.stringLiteral ""
            // The local functions below are closures that assign the count, so it lives in a box,
            // which holds a JS value: the count is kept tagged.
            let mutable chunkUnits = JsHeap.int 0L
            let flushChunk () =
                if JsHeap.intValue chunkUnits > 0L then
                    out <- JsHeap.concat out chunk
                    chunk <- JsHeap.stringLiteral ""
                    chunkUnits <- JsHeap.int 0L
            let appendCodeUnit code =
                chunk <- JsHeap.concat chunk (fromCodeUnit code)
                chunkUnits <- JsHeap.int (JsHeap.intValue chunkUnits + 1L)
                if JsHeap.intValue chunkUnits >= 1024L then flushChunk()
            let mutable i = 0L
            while i < len do
                let b0 = HostBuffer.byteAt chain i
                let mutable cp = 65533L
                if b0 < 128L then
                    cp <- b0
                    i <- i + 1L
                elif b0 < 224L && i + 1L < len then
                    let b1 = HostBuffer.byteAt chain (i + 1L)
                    cp <- ((b0 &&& 31L) <<< 6) ||| (b1 &&& 63L)
                    i <- i + 2L
                elif b0 < 240L && i + 2L < len then
                    let b1 = HostBuffer.byteAt chain (i + 1L)
                    let b2 = HostBuffer.byteAt chain (i + 2L)
                    cp <- ((b0 &&& 15L) <<< 12) ||| ((b1 &&& 63L) <<< 6) ||| (b2 &&& 63L)
                    i <- i + 3L
                elif i + 3L < len then
                    let b1 = HostBuffer.byteAt chain (i + 1L)
                    let b2 = HostBuffer.byteAt chain (i + 2L)
                    let b3 = HostBuffer.byteAt chain (i + 3L)
                    cp <- ((b0 &&& 7L) <<< 18) ||| ((b1 &&& 63L) <<< 12) ||| ((b2 &&& 63L) <<< 6) ||| (b3 &&& 63L)
                    i <- i + 4L
                else
                    i <- i + 1L
                if cp > 65535L then
                    let scalar = cp - 65536L
                    appendCodeUnit (55296L + (scalar >>> 10))
                    appendCodeUnit (56320L + (scalar &&& 1023L))
                else
                    appendCodeUnit cp
            flushChunk()
            HostFetch.releaseBodyChain chain |> ignore
            out

        and completionFetchId (completion: JsHeap.Value) =
            intHidden completion JsHeap.HiddenSlot.fetchCompletionId

        and completionStatus (completion: JsHeap.Value) =
            intHidden completion JsHeap.HiddenSlot.fetchCompletionStatus

        and completionBodyChainId (completion: JsHeap.Value) =
            intHidden completion JsHeap.HiddenSlot.fetchCompletionBodyChain

        and completionPayloadText (completion: JsHeap.Value) =
            JsHeap.hiddenGet completion JsHeap.HiddenSlot.fetchCompletionPayloadText

        and makeResponseFromCompletion (entry: JsHeap.Value) (completion: JsHeap.Value) =
            let url = JsHeap.get entry (JsHeap.nameLiteral "url")
            let status = completionStatus completion
            let contentType = completionPayloadText completion
            let chainId = completionBodyChainId completion
            let headers = JsHeap.newObject()
            JsHeap.setByValue headers (JsHeap.stringLiteral "content-type") (contentTypeOrDefault contentType) |> ignore
            let init = JsHeap.newObject()
            JsHeap.set init (JsHeap.nameLiteral "status") (JsHeap.int status) |> ignore
            JsHeap.set init (JsHeap.nameLiteral "statusText") (if status >= 200L && status < 300L then JsHeap.stringLiteral "OK" else JsHeap.stringLiteral "Error") |> ignore
            JsHeap.set init (JsHeap.nameLiteral "url") url |> ignore
            JsHeap.set init (JsHeap.nameLiteral "headers") headers |> ignore
            let responseCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Response")
            let response =
                if isFunction responseCtor then
                    construct2 responseCtor (JsHeap.stringLiteral "") init
                else
                    let fallback = JsHeap.newObject()
                    JsHeap.hiddenSet fallback JsHeap.HiddenSlot.responseBody (JsHeap.stringLiteral "") |> ignore
                    JsHeap.hiddenSet fallback JsHeap.HiddenSlot.responseBodyChain (JsHeap.int 0L) |> ignore
                    JsHeap.set fallback (JsHeap.nameLiteral "status") (JsHeap.int status) |> ignore
                    JsHeap.set fallback (JsHeap.nameLiteral "statusText") (JsHeap.get init (JsHeap.nameLiteral "statusText")) |> ignore
                    JsHeap.set fallback (JsHeap.nameLiteral "url") url |> ignore
                    JsHeap.set fallback (JsHeap.nameLiteral "headers") headers |> ignore
                    JsHeap.set fallback (JsHeap.nameLiteral "bodyUsed") (JsHeap.bool false) |> ignore
                    fallback
            if chainId > 0L then
                JsHeap.hiddenSet response JsHeap.HiddenSlot.responseBodyChain (JsHeap.int chainId) |> ignore
                JsHeap.set response (JsHeap.nameLiteral "body") (makeReadableStreamFromLazyBody response) |> ignore
            else
                JsHeap.hiddenSet response JsHeap.HiddenSlot.responseBodyChain (JsHeap.int 0L) |> ignore
                JsHeap.hiddenSet response JsHeap.HiddenSlot.responseBody (JsHeap.stringLiteral "") |> ignore
            response

        and eventObject (eventType: JsHeap.Value) (target: JsHeap.Value) =
            let ev = JsHeap.newObject()
            JsHeap.set ev (JsHeap.nameLiteral "type") eventType |> ignore
            JsHeap.set ev (JsHeap.nameLiteral "target") target |> ignore
            JsHeap.set ev (JsHeap.nameLiteral "currentTarget") target |> ignore
            ev

        and fire (self: JsHeap.Value) (eventType: JsHeap.Value) =
            let ev = eventObject eventType self
            let listeners = JsHeap.hiddenGet self JsHeap.HiddenSlot.xhrListeners
            let list = JsHeap.getByValue listeners eventType
            if usable list then
                let len = JsHeap.arrayLength list
                let mutable i = 0L
                while i < len do
                    let fn = JsHeap.arrayGetIndex list i
                    if isFunction fn then
                        JsHeap.call1 fn self ev |> ignore
                    i <- i + 1L
            let prop = JsHeap.getByValue self (JsHeap.concat (JsHeap.stringLiteral "on") eventType)
            if isFunction prop then
                JsHeap.call1 prop self ev |> ignore
            JsHeap.undefined()

        and failXhrObject (self: JsHeap.Value) =
            JsHeap.set self (JsHeap.nameLiteral "status") (JsHeap.int 0L) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "readyState") (JsHeap.int 4L) |> ignore
            fire self (JsHeap.stringLiteral "readystatechange") |> ignore
            fire self (JsHeap.stringLiteral "error") |> ignore
            fire self (JsHeap.stringLiteral "loadend") |> ignore
            JsHeap.undefined()

        and completeXhrFetch (entry: JsHeap.Value) (completion: JsHeap.Value) =
            let status = completionStatus completion
            let bodyChainId = completionBodyChainId completion
            let contentType = completionPayloadText completion
            let self = JsHeap.get entry (JsHeap.nameLiteral "xhr")
            let seqValue = JsHeap.get entry (JsHeap.nameLiteral "xhrSeq")
            let currentSeq = JsHeap.hiddenGet self JsHeap.HiddenSlot.xhrSeq
            if JsHeap.hiddenGet self JsHeap.HiddenSlot.xhrAborted = JsHeap.bool true || seqValue <> currentSeq then
                if bodyChainId > 0L then HostFetch.releaseBodyChain (HostBuffer.ofInt bodyChainId) |> ignore
            elif status <= 0L then
                if bodyChainId > 0L then HostFetch.releaseBodyChain (HostBuffer.ofInt bodyChainId) |> ignore
                failXhrObject self |> ignore
            else
                JsHeap.set self (JsHeap.nameLiteral "status") (JsHeap.int status) |> ignore
                JsHeap.set self (JsHeap.nameLiteral "statusText") (if status >= 200L && status < 300L then JsHeap.stringLiteral "OK" else JsHeap.stringLiteral "Error") |> ignore
                JsHeap.set self (JsHeap.nameLiteral "responseURL") (JsHeap.get entry (JsHeap.nameLiteral "url")) |> ignore
                JsHeap.set self (JsHeap.nameLiteral "readyState") (JsHeap.int 2L) |> ignore
                let responseHeaders = JsHeap.newObject()
                JsHeap.setByValue responseHeaders (JsHeap.stringLiteral "content-type") (contentTypeOrDefault contentType) |> ignore
                JsHeap.hiddenSet self JsHeap.HiddenSlot.xhrResponseHeaders responseHeaders |> ignore
                fire self (JsHeap.stringLiteral "readystatechange") |> ignore
                let responseType = JsHeap.toString (JsHeap.get self (JsHeap.nameLiteral "responseType"))
                if stringValueEquals responseType (JsHeap.stringLiteral "arraybuffer") then
                    traceXhrMediaCompletion (JsHeap.get entry (JsHeap.nameLiteral "url")) status bodyChainId responseType (JsHeap.stringLiteral "arraybuffer")
                    let buffer = if bodyChainId > 0L then chainBackedArrayBuffer bodyChainId else emptyArrayBuffer()
                    JsHeap.set self (JsHeap.nameLiteral "responseText") (JsHeap.stringLiteral "") |> ignore
                    JsHeap.set self (JsHeap.nameLiteral "response") buffer |> ignore
                else
                    traceXhrMediaCompletion (JsHeap.get entry (JsHeap.nameLiteral "url")) status bodyChainId responseType (JsHeap.stringLiteral "text")
                    let text = if bodyChainId > 0L then chainToTextAndRelease bodyChainId else JsHeap.stringLiteral ""
                    JsHeap.set self (JsHeap.nameLiteral "responseText") text |> ignore
                    JsHeap.set self (JsHeap.nameLiteral "response") text |> ignore
                JsHeap.set self (JsHeap.nameLiteral "readyState") (JsHeap.int 4L) |> ignore
                fire self (JsHeap.stringLiteral "readystatechange") |> ignore
                fire self (JsHeap.stringLiteral "load") |> ignore
                fire self (JsHeap.stringLiteral "loadend") |> ignore
            JsHeap.undefined()

        and browserFetchComplete (arrowThis: JsHeap.Value) (completion: JsHeap.Value) =
            let fetchId = completionFetchId completion
            let status = completionStatus completion
            let bodyChainId = completionBodyChainId completion
            let payloadText = completionPayloadText completion
            let entry = JsHeap.getByValue (fetchPending()) (JsHeap.int fetchId)
            if not (usable entry) then
                if bodyChainId > 0L then HostFetch.releaseBodyChain (HostBuffer.ofInt bodyChainId) |> ignore
            else
                JsHeap.setByValue (fetchPending()) (JsHeap.int fetchId) (JsHeap.undefined()) |> ignore
                let xhr = JsHeap.get entry (JsHeap.nameLiteral "xhr")
                if usable xhr then
                    completeXhrFetch entry completion |> ignore
                elif status > 0L then
                    let resolve = JsHeap.get entry (JsHeap.nameLiteral "resolve")
                    if isFunction resolve then
                        JsHeap.call1 resolve (JsHeap.undefined()) (makeResponseFromCompletion entry completion) |> ignore
                    elif bodyChainId > 0L then
                        HostFetch.releaseBodyChain (HostBuffer.ofInt bodyChainId) |> ignore
                else
                    if bodyChainId > 0L then HostFetch.releaseBodyChain (HostBuffer.ofInt bodyChainId) |> ignore
                    let reject = JsHeap.get entry (JsHeap.nameLiteral "reject")
                    if isFunction reject then
                        JsHeap.call1 reject (JsHeap.undefined()) (typeErrorText (if usable payloadText then payloadText else JsHeap.stringLiteral "fetch failed")) |> ignore
            JsHeap.undefined()

        and fetchEntrypoint (arrowThis: JsHeap.Value) (input: JsHeap.Value) (init: JsHeap.Value) =
            let promiseCtor = JsHeap.get (ensureGlobalAliases()) (JsHeap.nameLiteral "Promise")
            if isFunction promiseCtor then
                let executor (_thisArg: JsHeap.Value) (resolve: JsHeap.Value) (reject: JsHeap.Value) =
                    let entry = JsHeap.newObject()
                    JsHeap.set entry (JsHeap.nameLiteral "resolve") resolve |> ignore
                    JsHeap.set entry (JsHeap.nameLiteral "reject") reject |> ignore
                    let err = startFetchEntry input init entry
                    if usable err && isFunction reject then
                        JsHeap.call1 reject (JsHeap.undefined()) err |> ignore
                    JsHeap.undefined()
                construct1 promiseCtor (JsHeap.functionValue executor (JsHeap.nameLiteral "fetch.executor"))
            else
                typeErrorText (JsHeap.stringLiteral "Promise is unavailable")

        let state = ensureFetchState()
        let fetchValue = JsHeap.functionValue fetchEntrypoint (JsHeap.nameLiteral "fetch")
        publishReplace (JsHeap.nameLiteral "fetch") fetchValue |> ignore
        HostFetch.setCompleteHandler (JsHeap.functionValue browserFetchComplete (JsHeap.nameLiteral "__browserFetchComplete")) |> ignore
        JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "fetch")
    @>

let webSocketGlobalsQuotation : Expr<JsHeap.Value> =
    <@
        let rec isUndefinedOrNull (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_

        and usable (value: JsHeap.Value) =
            not (isUndefinedOrNull value)

        and isFunction (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.function_

        and isObjectLike (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.object || kind = JsHeap.ValueKind.array || kind = JsHeap.ValueKind.function_

        and textOrEmpty (value: JsHeap.Value) =
            if usable value then JsHeap.toString value else JsHeap.stringLiteral ""

        and propLength (value: JsHeap.Value) =
            let lenValue = JsHeap.get value (JsHeap.nameLiteral "length")
            if JsHeap.kind lenValue = JsHeap.ValueKind.number then JsHeap.intValue lenValue else -1L

        and fromCodeUnit (codeUnit: int64) =
            JsHeap.stringFromCodeUnit codeUnit

        and ensureGlobalAliases () =
            let globalObj = JsHeap.globalThis()
            JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "window") globalObj |> ignore
            JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "self") globalObj |> ignore
            JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "globalThis") globalObj |> ignore
            JsHeap.setGlobal (JsHeap.nameLiteral "window") globalObj |> ignore
            JsHeap.setGlobal (JsHeap.nameLiteral "self") globalObj |> ignore
            JsHeap.setGlobal (JsHeap.nameLiteral "globalThis") globalObj |> ignore
            globalObj

        and publish (name: JsHeap.Name) (value: JsHeap.Value) =
            let globalObj = ensureGlobalAliases()
            JsHeap.defineOwnData globalObj name value |> ignore
            JsHeap.setGlobal name value |> ignore
            let win = JsHeap.get globalObj (JsHeap.nameLiteral "window")
            if usable win then JsHeap.defineOwnData win name value |> ignore
            value

        and writeTextBuilder (builder: HostBuffer.Builder) (textValue: JsHeap.Value) =
            let text = textOrEmpty textValue
            let len = JsHeap.stringLength text
            let mutable i = 0L
            let mutable ok = 1L
            while i < len && ok <> 0L do
                ok <- HostBuffer.writeBuilderCodeUnit builder (JsHeap.stringCharCodeAt text i)
                i <- i + 1L
            ok

        and buildTextChain (textValue: JsHeap.Value) =
            let builder = HostBuffer.beginBuilder()
            let ok = writeTextBuilder builder textValue
            if ok = 0L then
                HostBuffer.abortBuilder builder |> ignore
                HostBuffer.none()
            else
                HostBuffer.commitBuilder builder

        and buildProtocolsChain (protocolsValue: JsHeap.Value) =
            if not (usable protocolsValue) then
                HostBuffer.none()
            else
                let builder = HostBuffer.beginBuilder()
                let mutable ok = 1L
                let len = propLength protocolsValue
                if len >= 0L && JsHeap.kind protocolsValue <> JsHeap.ValueKind.string then
                    let mutable i = 0L
                    while i < len && ok <> 0L do
                        if i > 0L then ok <- HostBuffer.writeBuilderCodeUnit builder 44L
                        if ok <> 0L then ok <- writeTextBuilder builder (JsHeap.getByValue protocolsValue (JsHeap.int i))
                        i <- i + 1L
                else
                    ok <- writeTextBuilder builder protocolsValue
                if ok = 0L then
                    HostBuffer.abortBuilder builder |> ignore
                    HostBuffer.none()
                else
                    HostBuffer.commitBuilder builder

        and buildByteChain (data: JsHeap.Value) (len: int64) =
            let builder = HostBuffer.beginBuilder()
            let mutable i = 0L
            let mutable ok = 1L
            while i < len && ok <> 0L do
                ok <- HostBuffer.writeBuilderByte builder (JsHeap.intValue (JsHeap.getByValue data (JsHeap.int i)))
                i <- i + 1L
            if ok = 0L then
                HostBuffer.abortBuilder builder |> ignore
                HostBuffer.none()
            else
                HostBuffer.commitBuilder builder

        and sendWsChain (socket: HostWebSocket.SocketId) (opcode: int64) (chain: HostBuffer.Chain) =
            if HostBuffer.id chain > 0L then
                if HostWebSocket.sendChain socket opcode chain = 0L then
                    HostBuffer.release chain |> ignore
            JsHeap.undefined()

        and nextWsId () =
            let root = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "WebSocket")
            let current = JsHeap.hiddenGet root JsHeap.HiddenSlot.webSocketNextId
            let id = if JsHeap.kind current = JsHeap.ValueKind.number then JsHeap.intValue current else 1L
            let mutable next = id + 1L
            if next <= 0L then next <- 1L
            JsHeap.hiddenSet root JsHeap.HiddenSlot.webSocketNextId (JsHeap.int next) |> ignore
            id

        and wsRegistry () =
            let root = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "WebSocket")
            let existing = JsHeap.hiddenGet root JsHeap.HiddenSlot.webSocketRegistry
            if usable existing then
                existing
            else
                let created = JsHeap.newObject()
                JsHeap.hiddenSet root JsHeap.HiddenSlot.webSocketRegistry created |> ignore
                created

        and readChainUtf8 (chainId: int64) =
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
                    out <- JsHeap.concat out (fromCodeUnit (55296L + (scalar >>> 10)))
                    out <- JsHeap.concat out (fromCodeUnit (56320L + (scalar &&& 1023L)))
                else
                    out <- JsHeap.concat out (fromCodeUnit cp)
            out

        and bytesObject (chainId: int64) =
            let chain = HostBuffer.ofInt chainId
            let len = HostBuffer.length chain
            let out =
                JsObjectDef.defineDefault<BufferBrand> [
                    JsObjectDef.data (JsHeap.nameLiteral "byteLength") (JsHeap.int len)
                    JsObjectDef.data (JsHeap.nameLiteral "length") (JsHeap.int len)
                ]
                |> JsObjectDef.value
            let mutable i = 0L
            while i < len do
                JsHeap.setByValue out (JsHeap.int i) (JsHeap.int (HostBuffer.byteAt chain i)) |> ignore
                i <- i + 1L
            out

        and wsAddEventListener (arrowThis: JsHeap.Value) (eventType: JsHeap.Value) (listener: JsHeap.Value) =
            if usable eventType && isFunction listener then
                let key = JsHeap.toString eventType
                let listeners = JsHeap.hiddenGet arrowThis JsHeap.HiddenSlot.webSocketListeners
                let current = JsHeap.getByValue listeners key
                let list = if usable current then current else JsHeap.newArray 0L
                if not (usable current) then JsHeap.setByValue listeners key list |> ignore
                JsHeap.arrayPush list listener |> ignore
            JsHeap.undefined()

        and wsRemoveEventListener (arrowThis: JsHeap.Value) (eventType: JsHeap.Value) (listener: JsHeap.Value) =
            if usable eventType then
                let list = JsHeap.getByValue (JsHeap.hiddenGet arrowThis JsHeap.HiddenSlot.webSocketListeners) (JsHeap.toString eventType)
                if usable list then
                    let len = JsHeap.arrayLength list
                    let mutable i = 0L
                    while i < len do
                        if JsHeap.arrayGetIndex list i = listener then
                            JsHeap.arraySet list i (JsHeap.undefined()) |> ignore
                        i <- i + 1L
            JsHeap.undefined()

        and wsDispatchEvent (arrowThis: JsHeap.Value) (ev: JsHeap.Value) =
            let eventType = JsHeap.get ev (JsHeap.nameLiteral "type")
            if usable eventType then
                JsHeap.set ev (JsHeap.nameLiteral "target") arrowThis |> ignore
                JsHeap.set ev (JsHeap.nameLiteral "currentTarget") arrowThis |> ignore
                let prop = JsHeap.getByValue arrowThis (JsHeap.concat (JsHeap.stringLiteral "on") eventType)
                if isFunction prop then JsHeap.call1 prop arrowThis ev |> ignore
                let list = JsHeap.getByValue (JsHeap.hiddenGet arrowThis JsHeap.HiddenSlot.webSocketListeners) eventType
                if usable list then
                    let len = JsHeap.arrayLength list
                    let mutable i = 0L
                    while i < len do
                        let fn = JsHeap.arrayGetIndex list i
                        if isFunction fn then JsHeap.call1 fn arrowThis ev |> ignore
                        i <- i + 1L
            JsHeap.bool true

        and wsEvent (eventType: JsHeap.Value) =
            JsObjectDef.defineDefault<EventBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "type") eventType
            ]
            |> JsObjectDef.value

        and wsSend (arrowThis: JsHeap.Value) (data: JsHeap.Value) =
            let readyState = JsHeap.get arrowThis (JsHeap.nameLiteral "readyState")
            if readyState = JsHeap.int 1L then
                let id = JsHeap.intValue (JsHeap.hiddenGet arrowThis JsHeap.HiddenSlot.webSocketId)
                let socket = HostWebSocket.socketId id
                let byteLength = JsHeap.get data (JsHeap.nameLiteral "byteLength")
                let binary = usable data && JsHeap.kind data <> JsHeap.ValueKind.string && JsHeap.kind byteLength = JsHeap.ValueKind.number
                let opcode = if binary then 2L else 1L
                let chain =
                    if binary then buildByteChain data (JsHeap.intValue byteLength)
                    else buildTextChain data
                sendWsChain socket opcode chain |> ignore
            JsHeap.undefined()

        and wsClose (arrowThis: JsHeap.Value) (codeValue: JsHeap.Value) =
            let readyState = JsHeap.get arrowThis (JsHeap.nameLiteral "readyState")
            if readyState <> JsHeap.int 2L && readyState <> JsHeap.int 3L then
                JsHeap.set arrowThis (JsHeap.nameLiteral "readyState") (JsHeap.int 2L) |> ignore
                let code = if usable codeValue && JsHeap.kind codeValue = JsHeap.ValueKind.number then JsHeap.intValue codeValue else 1000L
                HostWebSocket.close (HostWebSocket.socketId (JsHeap.intValue (JsHeap.hiddenGet arrowThis JsHeap.HiddenSlot.webSocketId))) code |> ignore
            JsHeap.undefined()

        and webSocketCtor (arrowThis: JsHeap.Value) (inputUrl: JsHeap.Value) (inputProtocols: JsHeap.Value) =
            let self =
                JsObjectDef.defineDefault<WebSocketBrand> [
                    JsObjectDef.data (JsHeap.nameLiteral "CONNECTING") (JsHeap.int 0L)
                    JsObjectDef.data (JsHeap.nameLiteral "OPEN") (JsHeap.int 1L)
                    JsObjectDef.data (JsHeap.nameLiteral "CLOSING") (JsHeap.int 2L)
                    JsObjectDef.data (JsHeap.nameLiteral "CLOSED") (JsHeap.int 3L)
                    JsObjectDef.method_ (JsHeap.nameLiteral "addEventListener") wsAddEventListener
                    JsObjectDef.method_ (JsHeap.nameLiteral "removeEventListener") wsRemoveEventListener
                    JsObjectDef.method_ (JsHeap.nameLiteral "dispatchEvent") wsDispatchEvent
                    JsObjectDef.method_ (JsHeap.nameLiteral "send") wsSend
                    JsObjectDef.method_ (JsHeap.nameLiteral "close") wsClose
                ]
                |> JsObjectDef.value
            let urlText = textOrEmpty inputUrl
            let id = nextWsId()
            let socket = HostWebSocket.socketId id
            JsHeap.hiddenSet self JsHeap.HiddenSlot.webSocketId (JsHeap.int id) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "url") urlText |> ignore
            JsHeap.set self (JsHeap.nameLiteral "readyState") (JsHeap.int 0L) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "protocol") (JsHeap.stringLiteral "") |> ignore
            JsHeap.set self (JsHeap.nameLiteral "extensions") (JsHeap.stringLiteral "") |> ignore
            JsHeap.set self (JsHeap.nameLiteral "bufferedAmount") (JsHeap.int 0L) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "binaryType") (JsHeap.stringLiteral "blob") |> ignore
            JsHeap.set self (JsHeap.nameLiteral "onopen") (JsHeap.null_()) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "onmessage") (JsHeap.null_()) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "onclose") (JsHeap.null_()) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "onerror") (JsHeap.null_()) |> ignore
            JsHeap.hiddenSet self JsHeap.HiddenSlot.webSocketListeners (JsHeap.newObject()) |> ignore
            JsHeap.setByValue (wsRegistry()) (JsHeap.int id) self |> ignore
            let urlChain = buildTextChain urlText
            let protocolsChain = buildProtocolsChain inputProtocols
            let protocolsProvided = if usable inputProtocols then 1L else 0L
            let connected =
                HostBuffer.id urlChain > 0L
                && (protocolsProvided = 0L || HostBuffer.id protocolsChain > 0L)
                && HostWebSocket.connectChains socket urlChain protocolsChain <> 0L
            if not connected then
                if HostBuffer.id urlChain > 0L then HostBuffer.release urlChain |> ignore
                if HostBuffer.id protocolsChain > 0L then HostBuffer.release protocolsChain |> ignore
            self

        and browserWsDispatch (arrowThis: JsHeap.Value) (idValue: JsHeap.Value) (subtypeValue: JsHeap.Value) (opcodeValue: JsHeap.Value) (codeValue: JsHeap.Value) (chainIdValue: JsHeap.Value) =
            let id = JsHeap.intValue idValue
            let subtype = JsHeap.intValue subtypeValue
            let opcode = JsHeap.intValue opcodeValue
            let code = JsHeap.intValue codeValue
            let chainId = JsHeap.intValue chainIdValue
            let ws = JsHeap.getByValue (wsRegistry()) (JsHeap.int id)
            if usable ws then
                if subtype = 1L then
                    JsHeap.set ws (JsHeap.nameLiteral "readyState") (JsHeap.int 1L) |> ignore
                    JsHeap.set ws (JsHeap.nameLiteral "protocol") (if chainId > 0L then readChainUtf8 chainId else JsHeap.stringLiteral "") |> ignore
                    wsDispatchEvent ws (wsEvent (JsHeap.stringLiteral "open")) |> ignore
                elif subtype = 2L then
                    let ev = wsEvent (JsHeap.stringLiteral "message")
                    JsHeap.set ev (JsHeap.nameLiteral "data") (if opcode = 2L then bytesObject chainId else readChainUtf8 chainId) |> ignore
                    JsHeap.set ev (JsHeap.nameLiteral "origin") (JsHeap.get ws (JsHeap.nameLiteral "url")) |> ignore
                    wsDispatchEvent ws ev |> ignore
                elif subtype = 3L then
                    JsHeap.set ws (JsHeap.nameLiteral "readyState") (JsHeap.int 3L) |> ignore
                    JsHeap.setByValue (wsRegistry()) (JsHeap.int id) (JsHeap.undefined()) |> ignore
                    let ev = wsEvent (JsHeap.stringLiteral "close")
                    JsHeap.set ev (JsHeap.nameLiteral "code") (JsHeap.int code) |> ignore
                    JsHeap.set ev (JsHeap.nameLiteral "reason") (if chainId > 0L then readChainUtf8 chainId else JsHeap.stringLiteral "") |> ignore
                    JsHeap.set ev (JsHeap.nameLiteral "wasClean") (JsHeap.bool (code = 1000L)) |> ignore
                    wsDispatchEvent ws ev |> ignore
                elif subtype = 4L then
                    let ev = wsEvent (JsHeap.stringLiteral "error")
                    JsHeap.set ev (JsHeap.nameLiteral "message") (if chainId > 0L then readChainUtf8 chainId else JsHeap.stringLiteral "") |> ignore
                    wsDispatchEvent ws ev |> ignore
            JsHeap.undefined()

        let wsProto =
            JsObjectDef.defineDefault<WebSocketBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "CONNECTING") (JsHeap.int 0L)
                JsObjectDef.data (JsHeap.nameLiteral "OPEN") (JsHeap.int 1L)
                JsObjectDef.data (JsHeap.nameLiteral "CLOSING") (JsHeap.int 2L)
                JsObjectDef.data (JsHeap.nameLiteral "CLOSED") (JsHeap.int 3L)
                JsObjectDef.method_ (JsHeap.nameLiteral "addEventListener") wsAddEventListener
                JsObjectDef.method_ (JsHeap.nameLiteral "removeEventListener") wsRemoveEventListener
                JsObjectDef.method_ (JsHeap.nameLiteral "dispatchEvent") wsDispatchEvent
                JsObjectDef.method_ (JsHeap.nameLiteral "send") wsSend
                JsObjectDef.method_ (JsHeap.nameLiteral "close") wsClose
            ]
            |> JsObjectDef.value
        let wsCtorValue = JsHeap.functionValue webSocketCtor (JsHeap.nameLiteral "WebSocket")
        JsHeap.defineOwnData wsCtorValue (JsHeap.nameLiteral "prototype") wsProto |> ignore
        JsHeap.defineOwnData wsProto (JsHeap.nameLiteral "constructor") wsCtorValue |> ignore
        JsHeap.defineOwnData wsCtorValue (JsHeap.nameLiteral "CONNECTING") (JsHeap.int 0L) |> ignore
        JsHeap.defineOwnData wsCtorValue (JsHeap.nameLiteral "OPEN") (JsHeap.int 1L) |> ignore
        JsHeap.defineOwnData wsCtorValue (JsHeap.nameLiteral "CLOSING") (JsHeap.int 2L) |> ignore
        JsHeap.defineOwnData wsCtorValue (JsHeap.nameLiteral "CLOSED") (JsHeap.int 3L) |> ignore
        JsHeap.hiddenSet wsCtorValue JsHeap.HiddenSlot.webSocketRegistry (JsHeap.newObject()) |> ignore
        JsHeap.hiddenSet wsCtorValue JsHeap.HiddenSlot.webSocketNextId (JsHeap.int 1L) |> ignore
        publish (JsHeap.nameLiteral "WebSocket") wsCtorValue |> ignore
        HostWebSocket.setDispatchHandler (JsHeap.functionValue browserWsDispatch (JsHeap.nameLiteral "__browserWsDispatch")) |> ignore
        JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "WebSocket")
    @>

let ringEventDispatchQuotation : Expr<JsHeap.Value> =
    <@
        let rec isUndefinedOrNull (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_

        and usable (value: JsHeap.Value) =
            not (isUndefinedOrNull value)

        and isFunction (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.function_

        and isObjectLike (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.object || kind = JsHeap.ValueKind.array || kind = JsHeap.ValueKind.function_

        and fromCodeUnit (codeUnit: int64) =
            JsHeap.stringFromCodeUnit codeUnit

        and globalGet (name: JsHeap.Name) =
            JsHeap.get (JsHeap.globalThis()) name

        and payloadUtf8 (offset: int64) =
            let len = HostEvent.u16 offset
            let mutable out = JsHeap.stringLiteral ""
            let mutable i = 0L
            while i < len do
                let b0 = HostEvent.u8 (offset + 2L + i)
                let mutable cp = 65533L
                if b0 < 128L then
                    cp <- b0
                    i <- i + 1L
                elif b0 < 224L && i + 1L < len then
                    let b1 = HostEvent.u8 (offset + 2L + i + 1L)
                    cp <- ((b0 &&& 31L) <<< 6) ||| (b1 &&& 63L)
                    i <- i + 2L
                elif b0 < 240L && i + 2L < len then
                    let b1 = HostEvent.u8 (offset + 2L + i + 1L)
                    let b2 = HostEvent.u8 (offset + 2L + i + 2L)
                    cp <- ((b0 &&& 15L) <<< 12) ||| ((b1 &&& 63L) <<< 6) ||| (b2 &&& 63L)
                    i <- i + 3L
                elif i + 3L < len then
                    let b1 = HostEvent.u8 (offset + 2L + i + 1L)
                    let b2 = HostEvent.u8 (offset + 2L + i + 2L)
                    let b3 = HostEvent.u8 (offset + 2L + i + 3L)
                    cp <- ((b0 &&& 7L) <<< 18) ||| ((b1 &&& 63L) <<< 12) ||| ((b2 &&& 63L) <<< 6) ||| (b3 &&& 63L)
                    i <- i + 4L
                else
                    i <- i + 1L
                if cp > 65535L then
                    let scalar = cp - 65536L
                    let hi = 55296L + (scalar >>> 10)
                    let lo = 56320L + (scalar &&& 1023L)
                    out <- JsHeap.concat out (JsHeap.concat (fromCodeUnit hi) (fromCodeUnit lo))
                else
                    out <- JsHeap.concat out (fromCodeUnit cp)
            out

        and construct2 (ctor: JsHeap.Value) (arg0: JsHeap.Value) (arg1: JsHeap.Value) =
            let proto = JsHeap.get ctor (JsHeap.nameLiteral "prototype")
            let obj = if isObjectLike proto then JsHeap.newObjectWithPrototype proto else JsHeap.newObject()
            let result = JsHeap.call2 ctor obj arg0 arg1
            if isObjectLike result then result else obj

        and eventInit (bubbles: bool) (cancelable: bool) =
            let init = JsHeap.newObject()
            JsHeap.set init (JsHeap.nameLiteral "bubbles") (JsHeap.bool bubbles) |> ignore
            JsHeap.set init (JsHeap.nameLiteral "cancelable") (JsHeap.bool cancelable) |> ignore
            init

        and wrapHandle (handle: int64) =
            let modernWrap = HostDom.nodeForHandleCallback()
            if isFunction modernWrap then
                JsHeap.call1 modernWrap (JsHeap.globalThis()) (JsHeap.int handle)
            else
                JsHeap.null_()

        and makeEvent (ctorName: JsHeap.Name) (eventType: JsHeap.Value) (init: JsHeap.Value) =
            let ctor = globalGet ctorName
            if isFunction ctor then
                construct2 ctor eventType init
            else
                JsHeap.set init (JsHeap.nameLiteral "type") eventType |> ignore
                init

        and dispatch (target: JsHeap.Value) (ev: JsHeap.Value) =
            let dispatchFn = JsHeap.get target (JsHeap.nameLiteral "dispatchEvent")
            let mutable cancelled = false
            if isFunction dispatchFn && usable target && usable ev then
                cancelled <- JsHeap.call1 dispatchFn target ev = JsHeap.bool false
            HostEvent.defaultPrevented (if cancelled then 1L else 0L) |> ignore
            JsHeap.bool cancelled

        and modsAt (offset: int64) =
            let m = HostEvent.u16 offset
            let init = JsHeap.newObject()
            JsHeap.set init (JsHeap.nameLiteral "ctrlKey") (JsHeap.bool ((m &&& 1L) <> 0L)) |> ignore
            JsHeap.set init (JsHeap.nameLiteral "shiftKey") (JsHeap.bool ((m &&& 2L) <> 0L)) |> ignore
            JsHeap.set init (JsHeap.nameLiteral "altKey") (JsHeap.bool ((m &&& 4L) <> 0L)) |> ignore
            JsHeap.set init (JsHeap.nameLiteral "metaKey") (JsHeap.bool ((m &&& 8L) <> 0L)) |> ignore
            init

        let typ = HostEvent.currentType()
        if typ = 16L then
            let st = HostEvent.u16 0L
            let eventType =
                if st = 1L then JsHeap.stringLiteral "mousedown"
                elif st = 2L then JsHeap.stringLiteral "mouseup"
                elif st = 3L then JsHeap.stringLiteral "mousemove"
                elif st = 5L then JsHeap.stringLiteral "dblclick"
                else JsHeap.stringLiteral "click"
            let target = wrapHandle (HostEvent.i32 6L)
            let init = modsAt 24L
            JsHeap.set init (JsHeap.nameLiteral "bubbles") (JsHeap.bool true) |> ignore
            JsHeap.set init (JsHeap.nameLiteral "cancelable") (JsHeap.bool true) |> ignore
            JsHeap.set init (JsHeap.nameLiteral "clientX") (JsHeap.int (HostEvent.f32i 14L)) |> ignore
            JsHeap.set init (JsHeap.nameLiteral "clientY") (JsHeap.int (HostEvent.f32i 18L)) |> ignore
            JsHeap.set init (JsHeap.nameLiteral "button") (JsHeap.int (HostEvent.u16 22L)) |> ignore
            JsHeap.set init (JsHeap.nameLiteral "buttons") (JsHeap.int (if st = 2L then 0L else 1L)) |> ignore
            dispatch target (makeEvent (JsHeap.nameLiteral "MouseEvent") eventType init) |> ignore
        elif typ = 17L then
            let kt = HostEvent.u16 0L
            let eventType =
                if kt = 2L then JsHeap.stringLiteral "keyup"
                elif kt = 3L then JsHeap.stringLiteral "keypress"
                else JsHeap.stringLiteral "keydown"
            let key = payloadUtf8 18L
            let init = modsAt 16L
            JsHeap.set init (JsHeap.nameLiteral "bubbles") (JsHeap.bool true) |> ignore
            JsHeap.set init (JsHeap.nameLiteral "cancelable") (JsHeap.bool true) |> ignore
            JsHeap.set init (JsHeap.nameLiteral "key") key |> ignore
            JsHeap.set init (JsHeap.nameLiteral "code") key |> ignore
            // The focused element is the target (handle at 6); 0 or a released handle means the document.
            let h = HostEvent.i32 6L
            let focused = if h = 0L then JsHeap.null_() else wrapHandle h
            let target = if usable focused then focused else globalGet (JsHeap.nameLiteral "document")
            dispatch target (makeEvent (JsHeap.nameLiteral "KeyboardEvent") eventType init) |> ignore
        elif typ = 18L then
            let fs = HostEvent.u16 0L
            let h = HostEvent.i32 6L
            let target = wrapHandle h
            if usable target then
                if fs = 1L then
                    let document = globalGet (JsHeap.nameLiteral "document")
                    if usable document then
                        JsHeap.set document (JsHeap.nameLiteral "activeElement") target |> ignore
                    dispatch target (makeEvent (JsHeap.nameLiteral "Event") (JsHeap.stringLiteral "focusin") (eventInit true false)) |> ignore
                    dispatch target (makeEvent (JsHeap.nameLiteral "Event") (JsHeap.stringLiteral "focus") (eventInit false false)) |> ignore
                else
                    let document = globalGet (JsHeap.nameLiteral "document")
                    let hostHandleOf = HostDom.hostHandleOfCallback()
                    if usable document && isFunction hostHandleOf then
                        let active = JsHeap.get document (JsHeap.nameLiteral "activeElement")
                        let activeHandle = JsHeap.call1 hostHandleOf (JsHeap.globalThis()) active
                        if JsHeap.kind activeHandle = JsHeap.ValueKind.number && JsHeap.intValue activeHandle = h then
                            JsHeap.set document (JsHeap.nameLiteral "activeElement") (JsHeap.null_()) |> ignore
                    dispatch target (makeEvent (JsHeap.nameLiteral "Event") (JsHeap.stringLiteral "focusout") (eventInit true false)) |> ignore
                    dispatch target (makeEvent (JsHeap.nameLiteral "Event") (JsHeap.stringLiteral "blur") (eventInit false false)) |> ignore
        elif typ = 19L then
            let target = wrapHandle (HostEvent.i32 4L)
            let init = eventInit true false
            JsHeap.set init (JsHeap.nameLiteral "data") (payloadUtf8 12L) |> ignore
            dispatch target (makeEvent (JsHeap.nameLiteral "InputEvent") (JsHeap.stringLiteral "input") init) |> ignore
        elif typ = 20L then
            let target = wrapHandle (HostEvent.i32 4L)
            let init = eventInit true true
            JsHeap.set init (JsHeap.nameLiteral "deltaX") (JsHeap.int (HostEvent.f32i 12L)) |> ignore
            JsHeap.set init (JsHeap.nameLiteral "deltaY") (JsHeap.int (HostEvent.f32i 16L)) |> ignore
            JsHeap.set init (JsHeap.nameLiteral "deltaZ") (JsHeap.int (HostEvent.f32i 20L)) |> ignore
            dispatch target (makeEvent (JsHeap.nameLiteral "WheelEvent") (JsHeap.stringLiteral "wheel") init) |> ignore
        elif typ = 21L then
            let init = eventInit false false
            let ev = makeEvent (JsHeap.nameLiteral "Event") (JsHeap.stringLiteral "resize") init
            JsHeap.set ev (JsHeap.nameLiteral "width") (JsHeap.int (HostEvent.i32 4L)) |> ignore
            JsHeap.set ev (JsHeap.nameLiteral "height") (JsHeap.int (HostEvent.i32 8L)) |> ignore
            dispatch (JsHeap.globalThis()) ev |> ignore
        elif typ = 22L then
            let target = wrapHandle (HostEvent.i32 4L)
            let init = eventInit false false
            let ev = makeEvent (JsHeap.nameLiteral "Event") (JsHeap.stringLiteral "scroll") init
            JsHeap.set ev (JsHeap.nameLiteral "scrollX") (JsHeap.int (HostEvent.f32i 12L)) |> ignore
            JsHeap.set ev (JsHeap.nameLiteral "scrollY") (JsHeap.int (HostEvent.f32i 16L)) |> ignore
            dispatch target ev |> ignore
        elif typ = 24L then
            // Handle 0 is the window (popstate / hashchange of a fragment navigation).
            let h = HostEvent.i32 4L
            let target = if h = 0L then JsHeap.globalThis() else wrapHandle h
            let flags = HostEvent.u16 12L
            let eventType = payloadUtf8 14L
            let nameLen = HostEvent.u16 14L
            let init = eventInit ((flags &&& 1L) <> 0L) ((flags &&& 2L) <> 0L)
            JsHeap.set init (JsHeap.nameLiteral "detail") (payloadUtf8 (16L + nameLen)) |> ignore
            dispatch target (makeEvent (JsHeap.nameLiteral "CustomEvent") eventType init) |> ignore
        elif typ = 25L then
            let targetKind = HostEvent.u16 0L
            let eventCode = HostEvent.u16 2L
            let flags = HostEvent.u16 4L
            let target =
                if targetKind = 1L then globalGet (JsHeap.nameLiteral "document")
                else JsHeap.globalThis()
            let eventType =
                if eventCode = 1L then JsHeap.stringLiteral "script-load-dpj"
                elif eventCode = 2L then JsHeap.stringLiteral "readystatechange"
                elif eventCode = 3L then JsHeap.stringLiteral "DOMContentLoaded"
                else JsHeap.stringLiteral "load"
            dispatch target (makeEvent (JsHeap.nameLiteral "Event") eventType (eventInit ((flags &&& 1L) <> 0L) ((flags &&& 2L) <> 0L))) |> ignore
        elif typ = 96L then
            let fetchId = HostEvent.i32 0L
            let status = HostEvent.i32 4L
            let bodyChainId = HostEvent.i32 8L
            let contentTypeLen = HostEvent.u16 12L
            let contentType = payloadUtf8 12L
            let errorText = payloadUtf8 (14L + contentTypeLen)
            let payloadText = if status > 0L then contentType else errorText
            let fetchComplete = HostFetch.completeHandler()
            if isFunction fetchComplete then
                let completion = JsHeap.newObject()
                JsHeap.hiddenSet completion JsHeap.HiddenSlot.fetchCompletionId (JsHeap.int fetchId) |> ignore
                JsHeap.hiddenSet completion JsHeap.HiddenSlot.fetchCompletionStatus (JsHeap.int status) |> ignore
                JsHeap.hiddenSet completion JsHeap.HiddenSlot.fetchCompletionBodyChain (JsHeap.int bodyChainId) |> ignore
                JsHeap.hiddenSet completion JsHeap.HiddenSlot.fetchCompletionPayloadText payloadText |> ignore
                JsHeap.call1 fetchComplete (JsHeap.undefined()) completion |> ignore
            else
                HostBuffer.release (HostBuffer.ofInt bodyChainId) |> ignore
        elif typ = 98L then
            let wsId = HostEvent.i32 0L
            let wsSubtype = HostEvent.i32 4L
            let wsOpcode = HostEvent.i32 8L
            let wsCode = HostEvent.i32 12L
            let wsChain = HostEvent.i32 16L
            let wsDispatch = HostWebSocket.dispatchHandler()
            if isFunction wsDispatch then
                JsHeap.call5 wsDispatch (JsHeap.undefined()) (JsHeap.int wsId) (JsHeap.int wsSubtype) (JsHeap.int wsOpcode) (JsHeap.int wsCode) (JsHeap.int wsChain) |> ignore
        elif typ = 100L && HostEvent.u16 4L >= 8L then
            // An <img> load ended: 8 = load, 9 = error (non-bubbling, not cancelable).
            // complete / naturalWidth / naturalHeight read the host state directly.
            let target = wrapHandle (HostEvent.i32 0L)
            if usable target then
                let eventType =
                    if HostEvent.u16 4L = 8L then JsHeap.stringLiteral "load"
                    else JsHeap.stringLiteral "error"
                dispatch target (makeEvent (JsHeap.nameLiteral "Event") eventType (eventInit false false)) |> ignore
        elif typ = 100L then
            let target = wrapHandle (HostEvent.i32 0L)
            if usable target then
                let eventCode = HostEvent.u16 4L
                let readyState = HostEvent.i32 6L
                let networkState = HostEvent.i32 10L
                let errorCode = HostEvent.i32 14L
                let message = payloadUtf8 18L
                if readyState >= 0L then
                    JsHeap.defineOwnData target (JsHeap.nameLiteral "readyState") (JsHeap.int readyState) |> ignore
                if networkState >= 0L then
                    JsHeap.set target (JsHeap.nameLiteral "networkState") (JsHeap.int networkState) |> ignore
                if errorCode > 0L then
                    // A MediaError (code, message; the MEDIA_ERR_* constants come from its prototype).
                    let mediaErrorCtor = globalGet (JsHeap.nameLiteral "MediaError")
                    let mediaErrorProto =
                        if isFunction mediaErrorCtor then JsHeap.get mediaErrorCtor (JsHeap.nameLiteral "prototype")
                        else JsHeap.null_()
                    let errorObj =
                        if isObjectLike mediaErrorProto then JsHeap.newObjectWithPrototype mediaErrorProto
                        else JsHeap.newObject()
                    JsHeap.defineOwnData errorObj (JsHeap.nameLiteral "code") (JsHeap.int errorCode) |> ignore
                    JsHeap.defineOwnData errorObj (JsHeap.nameLiteral "message") message |> ignore
                    if not (isObjectLike mediaErrorProto) then
                        JsHeap.set errorObj (JsHeap.nameLiteral "MEDIA_ERR_ABORTED") (JsHeap.int 1L) |> ignore
                        JsHeap.set errorObj (JsHeap.nameLiteral "MEDIA_ERR_NETWORK") (JsHeap.int 2L) |> ignore
                        JsHeap.set errorObj (JsHeap.nameLiteral "MEDIA_ERR_DECODE") (JsHeap.int 3L) |> ignore
                        JsHeap.set errorObj (JsHeap.nameLiteral "MEDIA_ERR_SRC_NOT_SUPPORTED") (JsHeap.int 4L) |> ignore
                    JsHeap.defineOwnData target (JsHeap.nameLiteral "error") errorObj |> ignore
                elif eventCode = 2L then
                    JsHeap.defineOwnData target (JsHeap.nameLiteral "error") (JsHeap.null_()) |> ignore
                let eventType =
                    if eventCode = 2L then JsHeap.stringLiteral "loadstart"
                    elif eventCode = 3L then JsHeap.stringLiteral "loadedmetadata"
                    elif eventCode = 4L then JsHeap.stringLiteral "loadeddata"
                    elif eventCode = 5L then JsHeap.stringLiteral "canplay"
                    elif eventCode = 6L then JsHeap.stringLiteral "playing"
                    elif eventCode = 7L then JsHeap.stringLiteral "stalled"
                    else JsHeap.stringLiteral "error"
                dispatch target (makeEvent (JsHeap.nameLiteral "Event") eventType (eventInit false false)) |> ignore
        JsHeap.undefined()
    @>
