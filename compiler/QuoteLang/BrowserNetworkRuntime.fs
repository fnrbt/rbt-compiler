/// GC-mode QuoteLang browser network surfaces.
///
/// This module owns the JS-visible fetch/XHR/WebSocket object graph. The host
/// side only receives primitive IPC messages and returns primitive ids plus
/// immutable buffer-chain handles.
module Js.QuoteLang.BrowserNetworkRuntime

open Microsoft.FSharp.Quotations
module HostBuffer = Js.QuoteLang.HostBuffer
module HostEvent = Js.QuoteLang.HostEvent
module HostFetch = Js.QuoteLang.HostFetch
module HostWebSocket = Js.QuoteLang.HostWebSocket
module JsHeap = Js.QuoteLang.JsHeap
module JsObjectDef = Js.QuoteLang.JsObjectDef

type HeadersBrand = HeadersBrand
type RequestBrand = RequestBrand
type ResponseBrand = ResponseBrand
type BufferBrand = BufferBrand
type BlobBrand = BlobBrand
type ThenableBrand = ThenableBrand
type FetchThenableBrand = FetchThenableBrand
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

        and makeTypeError (message: JsHeap.Value) =
            let ctor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "TypeError")
            if isFunction ctor then
                construct1 ctor message
            else
                message

        and typeErrorText (message: JsHeap.Value) =
            JsHeap.concat (JsHeap.stringLiteral "TypeError: ") (textOrEmpty message)

        and resolvedThen (arrowThis: JsHeap.Value) (onFulfilled: JsHeap.Value) (_onRejected: JsHeap.Value) =
            let value = JsHeap.get arrowThis (JsHeap.nameLiteral "__value")
            if isFunction onFulfilled then
                JsHeap.call1 onFulfilled (JsHeap.undefined()) value
            else
                value

        and promiseResolve (value: JsHeap.Value) =
            JsObjectDef.defineDefault<ThenableBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "__value") value
                JsObjectDef.method_ (JsHeap.nameLiteral "then") resolvedThen
            ]
            |> JsObjectDef.value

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
            JsHeap.set target (JsHeap.nameLiteral "__headersMap") map |> ignore
            if usable init then
                let existingMap = JsHeap.get init (JsHeap.nameLiteral "__headersMap")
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
            let map = JsHeap.get arrowThis (JsHeap.nameLiteral "__headersMap")
            let value = JsHeap.getByValue map (lowerName name)
            if usable value then value else JsHeap.null_()

        and headersHas (arrowThis: JsHeap.Value) (name: JsHeap.Value) =
            let map = JsHeap.get arrowThis (JsHeap.nameLiteral "__headersMap")
            JsHeap.bool (usable (JsHeap.getByValue map (lowerName name)))

        and headersSet (arrowThis: JsHeap.Value) (name: JsHeap.Value) (value: JsHeap.Value) =
            if usable name then
                let map = JsHeap.get arrowThis (JsHeap.nameLiteral "__headersMap")
                JsHeap.setByValue map (lowerName name) (textOrEmpty value) |> ignore
            JsHeap.undefined()

        and headersAppend (arrowThis: JsHeap.Value) (name: JsHeap.Value) (value: JsHeap.Value) =
            headersSet arrowThis name value

        and headersDelete (arrowThis: JsHeap.Value) (name: JsHeap.Value) =
            if usable name then
                let map = JsHeap.get arrowThis (JsHeap.nameLiteral "__headersMap")
                JsHeap.setByValue map (lowerName name) (JsHeap.undefined()) |> ignore
            JsHeap.undefined()

        and headersForEach (arrowThis: JsHeap.Value) (callback: JsHeap.Value) (thisArg: JsHeap.Value) =
            if isFunction callback then
                let map = JsHeap.get arrowThis (JsHeap.nameLiteral "__headersMap")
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

        and makeHeaders (init: JsHeap.Value) =
            let self =
                JsObjectDef.defineDefault<HeadersBrand> [
                    JsObjectDef.method_ (JsHeap.nameLiteral "get") headersGet
                    JsObjectDef.method_ (JsHeap.nameLiteral "has") headersHas
                    JsObjectDef.method_ (JsHeap.nameLiteral "set") headersSet
                    JsObjectDef.method_ (JsHeap.nameLiteral "append") headersAppend
                    JsObjectDef.method_ (JsHeap.nameLiteral "delete") headersDelete
                    JsObjectDef.method_ (JsHeap.nameLiteral "forEach") headersForEach
                ]
                |> JsObjectDef.value
            initHeaders self init

        and requestCtor (arrowThis: JsHeap.Value) (input: JsHeap.Value) (init: JsHeap.Value) =
            let self = arrowThis
            let initObj = if usable init then init else JsHeap.newObject()
            let inputUrl = JsHeap.get input (JsHeap.nameLiteral "url")
            let source = isObjectLike input && usable inputUrl
            let url = if source then JsHeap.toString inputUrl else JsHeap.toString input
            let initMethod = JsHeap.get initObj (JsHeap.nameLiteral "method")
            let sourceMethod = if source then JsHeap.get input (JsHeap.nameLiteral "method") else JsHeap.undefined()
            let methodText =
                if usable initMethod then JsHeap.toString initMethod
                elif usable sourceMethod then JsHeap.toString sourceMethod
                else JsHeap.stringLiteral "GET"
            let initHeaders = JsHeap.get initObj (JsHeap.nameLiteral "headers")
            let sourceHeaders = if source then JsHeap.get input (JsHeap.nameLiteral "headers") else JsHeap.undefined()
            let headerInit = if usable initHeaders then initHeaders else sourceHeaders
            let headers =
                if usable headerInit && isFunction (JsHeap.get headerInit (JsHeap.nameLiteral "get")) then headerInit
                else makeHeaders headerInit
            let initBody = JsHeap.get initObj (JsHeap.nameLiteral "body")
            let sourceBody = if source then JsHeap.get input (JsHeap.nameLiteral "body") else JsHeap.null_()
            let body = if usable initBody then initBody else sourceBody
            let initCredentials = JsHeap.get initObj (JsHeap.nameLiteral "credentials")
            let sourceCredentials = if source then JsHeap.get input (JsHeap.nameLiteral "credentials") else JsHeap.undefined()
            let credentials =
                if usable initCredentials then initCredentials
                elif usable sourceCredentials then sourceCredentials
                else JsHeap.stringLiteral "same-origin"
            JsHeap.set self (JsHeap.nameLiteral "url") url |> ignore
            JsHeap.set self (JsHeap.nameLiteral "method") methodText |> ignore
            JsHeap.set self (JsHeap.nameLiteral "headers") headers |> ignore
            JsHeap.set self (JsHeap.nameLiteral "body") body |> ignore
            JsHeap.set self (JsHeap.nameLiteral "credentials") credentials |> ignore
            self

        and requestClone (arrowThis: JsHeap.Value) =
            let ctor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Request")
            construct2 ctor arrowThis (JsHeap.undefined())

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
            JsHeap.set self (JsHeap.nameLiteral "__responseBody") (textOrEmpty body) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "status") (JsHeap.int status) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "statusText") statusText |> ignore
            JsHeap.set self (JsHeap.nameLiteral "url") (textOrEmpty urlValue) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "ok") (JsHeap.bool (status >= 200L && status < 300L)) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "headers") (makeHeaders headerInit) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "bodyUsed") (JsHeap.bool false) |> ignore
            self

        and responseText (arrowThis: JsHeap.Value) =
            JsHeap.set arrowThis (JsHeap.nameLiteral "bodyUsed") (JsHeap.bool true) |> ignore
            promiseResolve (JsHeap.get arrowThis (JsHeap.nameLiteral "__responseBody"))

        and responseJson (arrowThis: JsHeap.Value) =
            JsHeap.set arrowThis (JsHeap.nameLiteral "bodyUsed") (JsHeap.bool true) |> ignore
            let jsonObject = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "JSON")
            let parse = JsHeap.get jsonObject (JsHeap.nameLiteral "parse")
            promiseResolve (JsHeap.call1 parse jsonObject (JsHeap.get arrowThis (JsHeap.nameLiteral "__responseBody")))

        and responseArrayBuffer (arrowThis: JsHeap.Value) =
            JsHeap.set arrowThis (JsHeap.nameLiteral "bodyUsed") (JsHeap.bool true) |> ignore
            let text = JsHeap.get arrowThis (JsHeap.nameLiteral "__responseBody")
            let buffer =
                JsObjectDef.defineDefault<BufferBrand> [
                    JsObjectDef.data (JsHeap.nameLiteral "byteLength") (JsHeap.int (JsHeap.stringLength text))
                ]
                |> JsObjectDef.value
            promiseResolve buffer

        and blobText (arrowThis: JsHeap.Value) =
            promiseResolve (JsHeap.get arrowThis (JsHeap.nameLiteral "__text"))

        and blobArrayBuffer (arrowThis: JsHeap.Value) =
            let text = JsHeap.get arrowThis (JsHeap.nameLiteral "__text")
            let buffer =
                JsObjectDef.defineDefault<BufferBrand> [
                    JsObjectDef.data (JsHeap.nameLiteral "byteLength") (JsHeap.int (JsHeap.stringLength text))
                ]
                |> JsObjectDef.value
            promiseResolve buffer

        and responseBlob (arrowThis: JsHeap.Value) =
            JsHeap.set arrowThis (JsHeap.nameLiteral "bodyUsed") (JsHeap.bool true) |> ignore
            let text = JsHeap.get arrowThis (JsHeap.nameLiteral "__responseBody")
            let headers = JsHeap.get arrowThis (JsHeap.nameLiteral "headers")
            let typ0 =
                if usable headers && isFunction (JsHeap.get headers (JsHeap.nameLiteral "get")) then
                    JsHeap.call1 (JsHeap.get headers (JsHeap.nameLiteral "get")) headers (JsHeap.stringLiteral "content-type")
                else
                    JsHeap.null_()
            let typ = if usable typ0 then typ0 else JsHeap.stringLiteral "text/plain"
            let blob =
                JsObjectDef.defineDefault<BlobBrand> [
                    JsObjectDef.data (JsHeap.nameLiteral "size") (JsHeap.int (JsHeap.stringLength text))
                    JsObjectDef.data (JsHeap.nameLiteral "type") typ
                    JsObjectDef.data (JsHeap.nameLiteral "__text") text
                    JsObjectDef.method_ (JsHeap.nameLiteral "text") blobText
                    JsObjectDef.method_ (JsHeap.nameLiteral "arrayBuffer") blobArrayBuffer
                ]
                |> JsObjectDef.value
            promiseResolve blob

        and responseClone (arrowThis: JsHeap.Value) =
            let init = JsHeap.newObject()
            JsHeap.set init (JsHeap.nameLiteral "status") (JsHeap.get arrowThis (JsHeap.nameLiteral "status")) |> ignore
            JsHeap.set init (JsHeap.nameLiteral "statusText") (JsHeap.get arrowThis (JsHeap.nameLiteral "statusText")) |> ignore
            JsHeap.set init (JsHeap.nameLiteral "url") (JsHeap.get arrowThis (JsHeap.nameLiteral "url")) |> ignore
            JsHeap.set init (JsHeap.nameLiteral "headers") (JsHeap.get arrowThis (JsHeap.nameLiteral "headers")) |> ignore
            let ctor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Response")
            construct2 ctor (JsHeap.get arrowThis (JsHeap.nameLiteral "__responseBody")) init

        and writeMessageText (request: HostFetch.RequestId) (textValue: JsHeap.Value) =
            let text = textOrEmpty textValue
            let len = JsHeap.stringLength text
            let mutable i = 0L
            while i < len do
                HostFetch.writeMessageCodeUnit request (JsHeap.stringCharCodeAt text i) |> ignore
                i <- i + 1L
            JsHeap.undefined()

        and writeMessageLine (request: HostFetch.RequestId) (textValue: JsHeap.Value) =
            writeMessageText request textValue |> ignore
            HostFetch.writeMessageCodeUnit request 10L |> ignore
            JsHeap.undefined()

        and writeMessageField (request: HostFetch.RequestId) (textValue: JsHeap.Value) =
            let text = textOrEmpty textValue
            writeMessageLine request (JsHeap.toString (JsHeap.int (JsHeap.stringLength text))) |> ignore
            writeMessageText request text

        and collectHeaderPairs (headerInit: JsHeap.Value) =
            let pairs = JsHeap.newArray 0L
            if usable headerInit then
                let existingMap = JsHeap.get headerInit (JsHeap.nameLiteral "__headersMap")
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
            if HostFetch.beginMessage request = 0L then
                false
            else
                writeMessageLine request (JsHeap.stringLiteral "BRHTTP1") |> ignore
                writeMessageField request methodText |> ignore
                writeMessageField request url |> ignore
                let headers = collectHeaderPairs headerInit
                let count = JsHeap.arrayLength headers / 2L
                writeMessageLine request (JsHeap.toString (JsHeap.int count)) |> ignore
                let mutable i = 0L
                while i < JsHeap.arrayLength headers do
                    writeMessageField request (JsHeap.arrayGetIndex headers i) |> ignore
                    writeMessageField request (JsHeap.arrayGetIndex headers (i + 1L)) |> ignore
                    i <- i + 2L
                if isUndefinedOrNull bodyText then
                    writeMessageLine request (JsHeap.stringLiteral "-1") |> ignore
                else
                    let body = JsHeap.toString bodyText
                    writeMessageLine request (JsHeap.toString (JsHeap.int (JsHeap.stringLength body))) |> ignore
                    writeMessageText request body |> ignore
                HostFetch.commitMessage request <> 0L

        and fetchRoot () =
            let root = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "__browserFetchState")
            if usable root then
                root
            else
                let created = JsHeap.newObject()
                JsHeap.defineOwnData (JsHeap.globalThis()) (JsHeap.nameLiteral "__browserFetchState") created |> ignore
                created

        and fetchPending () =
            JsHeap.get (fetchRoot()) (JsHeap.nameLiteral "pending")

        and nextFetchId () =
            let root = fetchRoot()
            let current = JsHeap.get root (JsHeap.nameLiteral "__browserFetchNextId")
            let id = if JsHeap.kind current = JsHeap.ValueKind.number then JsHeap.intValue current else 1L
            let mutable next = id + 1L
            if next <= 0L then next <- 1L
            JsHeap.set root (JsHeap.nameLiteral "__browserFetchNextId") (JsHeap.int next) |> ignore
            id

        and startFetchEntry (input: JsHeap.Value) (init: JsHeap.Value) (entry: JsHeap.Value) =
            let initObj = if usable init then init else JsHeap.newObject()
            let inputUrl = JsHeap.get input (JsHeap.nameLiteral "url")
            let source = isObjectLike input && usable inputUrl
            let url = if source then JsHeap.toString inputUrl else JsHeap.toString input
            let initMethod = JsHeap.get initObj (JsHeap.nameLiteral "method")
            let sourceMethod = if source then JsHeap.get input (JsHeap.nameLiteral "method") else JsHeap.undefined()
            let methodText =
                if usable initMethod then JsHeap.toString initMethod
                elif usable sourceMethod then JsHeap.toString sourceMethod
                else JsHeap.stringLiteral "GET"
            let headerInit0 = JsHeap.get initObj (JsHeap.nameLiteral "headers")
            let headerInit = if usable headerInit0 then headerInit0 elif source then JsHeap.get input (JsHeap.nameLiteral "headers") else JsHeap.undefined()
            let body0 = JsHeap.get initObj (JsHeap.nameLiteral "body")
            let sourceBody = if source then JsHeap.get input (JsHeap.nameLiteral "body") else JsHeap.null_()
            let bodyText = if usable body0 then body0 else sourceBody
            let id = nextFetchId()
            JsHeap.set entry (JsHeap.nameLiteral "url") url |> ignore
            JsHeap.setByValue (fetchPending()) (JsHeap.int id) entry |> ignore
            if writeFetchMessage id url methodText headerInit bodyText then
                JsHeap.null_()
            else
                JsHeap.setByValue (fetchPending()) (JsHeap.int id) (JsHeap.undefined()) |> ignore
                typeErrorText (JsHeap.stringLiteral "fetch commit failed")

        and chainToTextAndRelease (chainId: int64) =
            let chain = HostBuffer.ofInt chainId
            let len = HostBuffer.length chain
            let mutable out = JsHeap.stringLiteral ""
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
                    out <- JsHeap.concat out (fromCodeUnit (55296L + (scalar >>> 10)))
                    out <- JsHeap.concat out (fromCodeUnit (56320L + (scalar &&& 1023L)))
                else
                    out <- JsHeap.concat out (fromCodeUnit cp)
            HostBuffer.release chain |> ignore
            out

        and makeResponseFromChain (url: JsHeap.Value) (status: int64) (contentType: JsHeap.Value) (chainId: int64) =
            let headers = JsHeap.newObject()
            JsHeap.setByValue headers (JsHeap.stringLiteral "content-type") (contentTypeOrDefault contentType) |> ignore
            let init = JsHeap.newObject()
            JsHeap.set init (JsHeap.nameLiteral "status") (JsHeap.int status) |> ignore
            JsHeap.set init (JsHeap.nameLiteral "statusText") (if status >= 200L && status < 300L then JsHeap.stringLiteral "OK" else JsHeap.stringLiteral "Error") |> ignore
            JsHeap.set init (JsHeap.nameLiteral "url") url |> ignore
            JsHeap.set init (JsHeap.nameLiteral "headers") headers |> ignore
            let body =
                if chainId > 0L then chainToTextAndRelease chainId
                else JsHeap.stringLiteral ""
            responseCtor (JsHeap.undefined()) body init

        and completeXhrFetch (entry: JsHeap.Value) (status: int64) (bodyChainId: int64) (contentType: JsHeap.Value) (errorText: JsHeap.Value) =
            let self = JsHeap.get entry (JsHeap.nameLiteral "xhr")
            let seqValue = JsHeap.get entry (JsHeap.nameLiteral "xhrSeq")
            let currentSeq = JsHeap.get self (JsHeap.nameLiteral "__xhrSeq")
            if JsHeap.get self (JsHeap.nameLiteral "__xhrAborted") = JsHeap.bool true || seqValue <> currentSeq then
                HostBuffer.release (HostBuffer.ofInt bodyChainId) |> ignore
            elif status <= 0L then
                HostBuffer.release (HostBuffer.ofInt bodyChainId) |> ignore
                failXhrObject self |> ignore
            else
                JsHeap.set self (JsHeap.nameLiteral "status") (JsHeap.int status) |> ignore
                JsHeap.set self (JsHeap.nameLiteral "statusText") (if status >= 200L && status < 300L then JsHeap.stringLiteral "OK" else JsHeap.stringLiteral "Error") |> ignore
                JsHeap.set self (JsHeap.nameLiteral "responseURL") (JsHeap.get entry (JsHeap.nameLiteral "url")) |> ignore
                JsHeap.set self (JsHeap.nameLiteral "readyState") (JsHeap.int 2L) |> ignore
                let responseHeaders = JsHeap.newObject()
                JsHeap.setByValue responseHeaders (JsHeap.stringLiteral "content-type") (contentTypeOrDefault contentType) |> ignore
                JsHeap.set self (JsHeap.nameLiteral "__xhrResponseHeaders") responseHeaders |> ignore
                fire self (JsHeap.stringLiteral "readystatechange") |> ignore
                let response = makeResponseFromChain (JsHeap.get entry (JsHeap.nameLiteral "url")) status contentType bodyChainId
                let text = JsHeap.get response (JsHeap.nameLiteral "__responseBody")
                JsHeap.set self (JsHeap.nameLiteral "responseText") text |> ignore
                JsHeap.set self (JsHeap.nameLiteral "response") text |> ignore
                JsHeap.set self (JsHeap.nameLiteral "readyState") (JsHeap.int 4L) |> ignore
                fire self (JsHeap.stringLiteral "readystatechange") |> ignore
                fire self (JsHeap.stringLiteral "load") |> ignore
                fire self (JsHeap.stringLiteral "loadend") |> ignore
            JsHeap.undefined()

        and browserFetchComplete (arrowThis: JsHeap.Value) (fetchIdValue: JsHeap.Value) (statusValue: JsHeap.Value) (bodyChainIdValue: JsHeap.Value) (contentType: JsHeap.Value) (errorText: JsHeap.Value) =
            let fetchId = JsHeap.intValue fetchIdValue
            let status = JsHeap.intValue statusValue
            let bodyChainId = JsHeap.intValue bodyChainIdValue
            let entry = JsHeap.getByValue (fetchPending()) (JsHeap.int fetchId)
            if not (usable entry) then
                HostBuffer.release (HostBuffer.ofInt bodyChainId) |> ignore
            else
                JsHeap.setByValue (fetchPending()) (JsHeap.int fetchId) (JsHeap.undefined()) |> ignore
                let xhr = JsHeap.get entry (JsHeap.nameLiteral "xhr")
                if usable xhr then
                    completeXhrFetch entry status bodyChainId contentType errorText |> ignore
                elif status > 0L then
                    let resolve = JsHeap.get entry (JsHeap.nameLiteral "resolve")
                    if isFunction resolve then
                        JsHeap.call1 resolve (JsHeap.undefined()) (makeResponseFromChain (JsHeap.get entry (JsHeap.nameLiteral "url")) status contentType bodyChainId) |> ignore
                    else
                        HostBuffer.release (HostBuffer.ofInt bodyChainId) |> ignore
                else
                    HostBuffer.release (HostBuffer.ofInt bodyChainId) |> ignore
                    let reject = JsHeap.get entry (JsHeap.nameLiteral "reject")
                    if isFunction reject then
                        JsHeap.call1 reject (JsHeap.undefined()) (typeErrorText (if usable errorText then errorText else JsHeap.stringLiteral "fetch failed")) |> ignore
            JsHeap.undefined()

        and fetchThen (arrowThis: JsHeap.Value) (onFulfilled: JsHeap.Value) (onRejected: JsHeap.Value) =
            if JsHeap.get arrowThis (JsHeap.nameLiteral "__started") <> JsHeap.bool true then
                JsHeap.set arrowThis (JsHeap.nameLiteral "__started") (JsHeap.bool true) |> ignore
                let entry = JsHeap.newObject()
                JsHeap.set entry (JsHeap.nameLiteral "resolve") onFulfilled |> ignore
                JsHeap.set entry (JsHeap.nameLiteral "reject") onRejected |> ignore
                let err = startFetchEntry (JsHeap.get arrowThis (JsHeap.nameLiteral "__input")) (JsHeap.get arrowThis (JsHeap.nameLiteral "__init")) entry
                if usable err && isFunction onRejected then
                    JsHeap.call1 onRejected (JsHeap.undefined()) err |> ignore
            arrowThis

        and fetchEntrypoint (arrowThis: JsHeap.Value) (input: JsHeap.Value) (init: JsHeap.Value) =
            let thenable = JsHeap.newObject()
            JsHeap.set thenable (JsHeap.nameLiteral "__input") input |> ignore
            JsHeap.set thenable (JsHeap.nameLiteral "__init") init |> ignore
            JsHeap.set thenable (JsHeap.nameLiteral "__started") (JsHeap.bool false) |> ignore
            let state = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "__browserFetchState")
            JsHeap.set thenable (JsHeap.nameLiteral "then") (JsHeap.get state (JsHeap.nameLiteral "__browserFetchThen")) |> ignore
            thenable

        and eventObject (eventType: JsHeap.Value) (target: JsHeap.Value) =
            JsObjectDef.defineDefault<EventBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "type") eventType
                JsObjectDef.data (JsHeap.nameLiteral "target") target
                JsObjectDef.data (JsHeap.nameLiteral "currentTarget") target
            ]
            |> JsObjectDef.value

        and fire (self: JsHeap.Value) (eventType: JsHeap.Value) =
            let ev = eventObject eventType self
            let listeners = JsHeap.get self (JsHeap.nameLiteral "__xhrListeners")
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
            JsHeap.set self (JsHeap.nameLiteral "__xhrListeners") (JsHeap.newObject()) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "__xhrHeaders") (JsHeap.newObject()) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "__xhrResponseHeaders") (JsHeap.newObject()) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "__xhrMethod") (JsHeap.stringLiteral "GET") |> ignore
            JsHeap.set self (JsHeap.nameLiteral "__xhrUrl") (JsHeap.stringLiteral "") |> ignore
            JsHeap.set self (JsHeap.nameLiteral "__xhrAsync") (JsHeap.bool true) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "__xhrSeq") (JsHeap.int 0L) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "__xhrAborted") (JsHeap.bool false) |> ignore
            self

        and noop3 (arrowThis: JsHeap.Value) (a: JsHeap.Value) (b: JsHeap.Value) =
            JsHeap.undefined()

        and xhrOpen (arrowThis: JsHeap.Value) (methodValue: JsHeap.Value) (urlValue: JsHeap.Value) (asyncFlag: JsHeap.Value) =
            JsHeap.set arrowThis (JsHeap.nameLiteral "__xhrMethod") (if usable methodValue then JsHeap.toString methodValue else JsHeap.stringLiteral "GET") |> ignore
            JsHeap.set arrowThis (JsHeap.nameLiteral "__xhrUrl") (textOrEmpty urlValue) |> ignore
            JsHeap.set arrowThis (JsHeap.nameLiteral "__xhrAsync") (JsHeap.bool (asyncFlag <> JsHeap.bool false)) |> ignore
            JsHeap.set arrowThis (JsHeap.nameLiteral "__xhrAborted") (JsHeap.bool false) |> ignore
            JsHeap.set arrowThis (JsHeap.nameLiteral "readyState") (JsHeap.int 1L) |> ignore
            fire arrowThis (JsHeap.stringLiteral "readystatechange") |> ignore
            JsHeap.undefined()

        and xhrSetRequestHeader (arrowThis: JsHeap.Value) (name: JsHeap.Value) (value: JsHeap.Value) =
            if usable name then
                JsHeap.setByValue (JsHeap.get arrowThis (JsHeap.nameLiteral "__xhrHeaders")) (lowerName name) (textOrEmpty value) |> ignore
            JsHeap.undefined()

        and xhrGetResponseHeader (arrowThis: JsHeap.Value) (name: JsHeap.Value) =
            if usable name then
                let value = JsHeap.getByValue (JsHeap.get arrowThis (JsHeap.nameLiteral "__xhrResponseHeaders")) (lowerName name)
                if usable value then value else JsHeap.null_()
            else
                JsHeap.null_()

        and xhrGetAllResponseHeaders (arrowThis: JsHeap.Value) =
            let headers = JsHeap.get arrowThis (JsHeap.nameLiteral "__xhrResponseHeaders")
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
            let seqValue = JsHeap.get arrowThis (JsHeap.nameLiteral "__xhrSeq")
            let seq = if JsHeap.kind seqValue = JsHeap.ValueKind.number then JsHeap.intValue seqValue else 0L
            JsHeap.set arrowThis (JsHeap.nameLiteral "__xhrSeq") (JsHeap.int (seq + 1L)) |> ignore
            JsHeap.set arrowThis (JsHeap.nameLiteral "__xhrAborted") (JsHeap.bool true) |> ignore
            JsHeap.set arrowThis (JsHeap.nameLiteral "readyState") (JsHeap.int 0L) |> ignore
            JsHeap.undefined()

        and xhrAddEventListener (arrowThis: JsHeap.Value) (eventType: JsHeap.Value) (listener: JsHeap.Value) =
            if usable eventType && isFunction listener then
                let key = JsHeap.toString eventType
                let listeners = JsHeap.get arrowThis (JsHeap.nameLiteral "__xhrListeners")
                let current = JsHeap.getByValue listeners key
                let list = if usable current then current else JsHeap.newArray 0L
                if not (usable current) then JsHeap.setByValue listeners key list |> ignore
                JsHeap.arrayPush list listener |> ignore
            JsHeap.undefined()

        and xhrRemoveEventListener (arrowThis: JsHeap.Value) (eventType: JsHeap.Value) (listener: JsHeap.Value) =
            if usable eventType then
                let list = JsHeap.getByValue (JsHeap.get arrowThis (JsHeap.nameLiteral "__xhrListeners")) (JsHeap.toString eventType)
                if usable list then
                    let len = JsHeap.arrayLength list
                    let mutable i = 0L
                    while i < len do
                        if JsHeap.arrayGetIndex list i = listener then
                            JsHeap.arraySet list i (JsHeap.undefined()) |> ignore
                        i <- i + 1L
            JsHeap.undefined()

        and xhrSend (arrowThis: JsHeap.Value) (body: JsHeap.Value) =
            let seqValue = JsHeap.get arrowThis (JsHeap.nameLiteral "__xhrSeq")
            let seq = if JsHeap.kind seqValue = JsHeap.ValueKind.number then JsHeap.intValue seqValue + 1L else 1L
            JsHeap.set arrowThis (JsHeap.nameLiteral "__xhrSeq") (JsHeap.int seq) |> ignore
            JsHeap.set arrowThis (JsHeap.nameLiteral "__xhrAborted") (JsHeap.bool false) |> ignore
            let options = JsHeap.newObject()
            JsHeap.set options (JsHeap.nameLiteral "method") (JsHeap.get arrowThis (JsHeap.nameLiteral "__xhrMethod")) |> ignore
            JsHeap.set options (JsHeap.nameLiteral "headers") (JsHeap.get arrowThis (JsHeap.nameLiteral "__xhrHeaders")) |> ignore
            if usable body then JsHeap.set options (JsHeap.nameLiteral "body") body |> ignore
            let entry = JsHeap.newObject()
            JsHeap.set entry (JsHeap.nameLiteral "xhr") arrowThis |> ignore
            JsHeap.set entry (JsHeap.nameLiteral "xhrSeq") (JsHeap.int seq) |> ignore
            let err = startFetchEntry (JsHeap.get arrowThis (JsHeap.nameLiteral "__xhrUrl")) options entry
            if usable err then failXhrObject arrowThis |> ignore
            JsHeap.undefined()

        let objectProto = JsHeap.get (JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Object")) (JsHeap.nameLiteral "prototype")

        let fetchState = JsHeap.newObject()
        JsHeap.set fetchState (JsHeap.nameLiteral "pending") (JsHeap.newObject()) |> ignore
        JsHeap.set fetchState (JsHeap.nameLiteral "__browserFetchNextId") (JsHeap.int 1L) |> ignore
        JsHeap.defineOwnData (JsHeap.globalThis()) (JsHeap.nameLiteral "__browserFetchState") fetchState |> ignore
        let headersProto =
            JsObjectDef.defineDefault<HeadersBrand> [
                JsObjectDef.method_ (JsHeap.nameLiteral "get") headersGet
                JsObjectDef.method_ (JsHeap.nameLiteral "has") headersHas
                JsObjectDef.method_ (JsHeap.nameLiteral "set") headersSet
                JsObjectDef.method_ (JsHeap.nameLiteral "append") headersAppend
                JsObjectDef.method_ (JsHeap.nameLiteral "delete") headersDelete
                JsObjectDef.method_ (JsHeap.nameLiteral "forEach") headersForEach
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

        and propLength (value: JsHeap.Value) =
            let lenValue = JsHeap.get value (JsHeap.nameLiteral "length")
            if JsHeap.kind lenValue = JsHeap.ValueKind.number then JsHeap.intValue lenValue else -1L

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

        and makeTypeError (message: JsHeap.Value) =
            let ctor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "TypeError")
            if isFunction ctor then construct1 ctor message else message

        and typeErrorText (message: JsHeap.Value) =
            JsHeap.concat (JsHeap.stringLiteral "TypeError: ") (textOrEmpty message)

        and writeMessageText (request: HostFetch.RequestId) (textValue: JsHeap.Value) =
            let text = textOrEmpty textValue
            let len = JsHeap.stringLength text
            let mutable i = 0L
            while i < len do
                HostFetch.writeMessageCodeUnit request (JsHeap.stringCharCodeAt text i) |> ignore
                i <- i + 1L
            JsHeap.undefined()

        and writeMessageLine (request: HostFetch.RequestId) (textValue: JsHeap.Value) =
            writeMessageText request textValue |> ignore
            HostFetch.writeMessageCodeUnit request 10L |> ignore
            JsHeap.undefined()

        and writeMessageField (request: HostFetch.RequestId) (textValue: JsHeap.Value) =
            let text = textOrEmpty textValue
            writeMessageLine request (JsHeap.toString (JsHeap.int (JsHeap.stringLength text))) |> ignore
            writeMessageText request text

        and collectHeaderPairs (headerInit: JsHeap.Value) =
            let pairs = JsHeap.newArray 0L
            if usable headerInit then
                let existingMap = JsHeap.get headerInit (JsHeap.nameLiteral "__headersMap")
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
            if HostFetch.beginMessage request = 0L then
                false
            else
                writeMessageLine request (JsHeap.stringLiteral "BRHTTP1") |> ignore
                writeMessageField request methodText |> ignore
                writeMessageField request url |> ignore
                let headers = collectHeaderPairs headerInit
                let count = JsHeap.arrayLength headers / 2L
                writeMessageLine request (JsHeap.toString (JsHeap.int count)) |> ignore
                let mutable i = 0L
                while i < JsHeap.arrayLength headers do
                    writeMessageField request (JsHeap.arrayGetIndex headers i) |> ignore
                    writeMessageField request (JsHeap.arrayGetIndex headers (i + 1L)) |> ignore
                    i <- i + 2L
                if isUndefinedOrNull bodyText then
                    writeMessageLine request (JsHeap.stringLiteral "-1") |> ignore
                else
                    let body = JsHeap.toString bodyText
                    writeMessageLine request (JsHeap.toString (JsHeap.int (JsHeap.stringLength body))) |> ignore
                    writeMessageText request body |> ignore
                HostFetch.commitMessage request <> 0L

        and fetchRoot () =
            let root = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "__browserFetchState")
            if usable root then
                root
            else
                let created = JsHeap.newObject()
                JsHeap.defineOwnData (JsHeap.globalThis()) (JsHeap.nameLiteral "__browserFetchState") created |> ignore
                created

        and ensureFetchState () =
            let root = fetchRoot()
            let pending = JsHeap.get root (JsHeap.nameLiteral "pending")
            if not (usable pending) then
                JsHeap.set root (JsHeap.nameLiteral "pending") (JsHeap.newObject()) |> ignore
            let nextId = JsHeap.get root (JsHeap.nameLiteral "__browserFetchNextId")
            if JsHeap.kind nextId <> JsHeap.ValueKind.number then
                JsHeap.set root (JsHeap.nameLiteral "__browserFetchNextId") (JsHeap.int 1L) |> ignore
            root

        and fetchPending () =
            JsHeap.get (ensureFetchState()) (JsHeap.nameLiteral "pending")

        and nextFetchId () =
            let root = ensureFetchState()
            let current = JsHeap.get root (JsHeap.nameLiteral "__browserFetchNextId")
            let id = if JsHeap.kind current = JsHeap.ValueKind.number then JsHeap.intValue current else 1L
            let mutable next = id + 1L
            if next <= 0L then next <- 1L
            JsHeap.set root (JsHeap.nameLiteral "__browserFetchNextId") (JsHeap.int next) |> ignore
            id

        and startFetchEntry (input: JsHeap.Value) (init: JsHeap.Value) (entry: JsHeap.Value) =
            let initObj = if usable init then init else JsHeap.newObject()
            let inputUrl = JsHeap.get input (JsHeap.nameLiteral "url")
            let source = isObjectLike input && usable inputUrl
            let url = if source then JsHeap.toString inputUrl else JsHeap.toString input
            let initMethod = JsHeap.get initObj (JsHeap.nameLiteral "method")
            let sourceMethod = if source then JsHeap.get input (JsHeap.nameLiteral "method") else JsHeap.undefined()
            let methodText =
                if usable initMethod then JsHeap.toString initMethod
                elif usable sourceMethod then JsHeap.toString sourceMethod
                else JsHeap.stringLiteral "GET"
            let headerInit0 = JsHeap.get initObj (JsHeap.nameLiteral "headers")
            let headerInit = if usable headerInit0 then headerInit0 elif source then JsHeap.get input (JsHeap.nameLiteral "headers") else JsHeap.undefined()
            let body0 = JsHeap.get initObj (JsHeap.nameLiteral "body")
            let sourceBody = if source then JsHeap.get input (JsHeap.nameLiteral "body") else JsHeap.null_()
            let bodyText = if usable body0 then body0 else sourceBody
            let id = nextFetchId()
            JsHeap.set entry (JsHeap.nameLiteral "url") url |> ignore
            JsHeap.setByValue (fetchPending()) (JsHeap.int id) entry |> ignore
            if writeFetchMessage id url methodText headerInit bodyText then
                JsHeap.null_()
            else
                JsHeap.setByValue (fetchPending()) (JsHeap.int id) (JsHeap.undefined()) |> ignore
                typeErrorText (JsHeap.stringLiteral "fetch commit failed")

        and chainToTextAndRelease (chainId: int64) =
            let chain = HostBuffer.ofInt chainId
            let len = HostBuffer.length chain
            let mutable out = JsHeap.stringLiteral ""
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
                    out <- JsHeap.concat out (fromCodeUnit (55296L + (scalar >>> 10)))
                    out <- JsHeap.concat out (fromCodeUnit (56320L + (scalar &&& 1023L)))
                else
                    out <- JsHeap.concat out (fromCodeUnit cp)
            HostBuffer.release chain |> ignore
            out

        and makeResponseFromChain (url: JsHeap.Value) (status: int64) (contentType: JsHeap.Value) (chainId: int64) =
            let headers = JsHeap.newObject()
            JsHeap.setByValue headers (JsHeap.stringLiteral "content-type") (contentTypeOrDefault contentType) |> ignore
            let init = JsHeap.newObject()
            JsHeap.set init (JsHeap.nameLiteral "status") (JsHeap.int status) |> ignore
            JsHeap.set init (JsHeap.nameLiteral "statusText") (if status >= 200L && status < 300L then JsHeap.stringLiteral "OK" else JsHeap.stringLiteral "Error") |> ignore
            JsHeap.set init (JsHeap.nameLiteral "url") url |> ignore
            JsHeap.set init (JsHeap.nameLiteral "headers") headers |> ignore
            let body = if chainId > 0L then chainToTextAndRelease chainId else JsHeap.stringLiteral ""
            let responseCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Response")
            if isFunction responseCtor then
                construct2 responseCtor body init
            else
                let fallback = JsHeap.newObject()
                JsHeap.set fallback (JsHeap.nameLiteral "__responseBody") body |> ignore
                JsHeap.set fallback (JsHeap.nameLiteral "status") (JsHeap.int status) |> ignore
                JsHeap.set fallback (JsHeap.nameLiteral "statusText") (JsHeap.get init (JsHeap.nameLiteral "statusText")) |> ignore
                JsHeap.set fallback (JsHeap.nameLiteral "url") url |> ignore
                JsHeap.set fallback (JsHeap.nameLiteral "headers") headers |> ignore
                fallback

        and eventObject (eventType: JsHeap.Value) (target: JsHeap.Value) =
            let ev = JsHeap.newObject()
            JsHeap.set ev (JsHeap.nameLiteral "type") eventType |> ignore
            JsHeap.set ev (JsHeap.nameLiteral "target") target |> ignore
            JsHeap.set ev (JsHeap.nameLiteral "currentTarget") target |> ignore
            ev

        and fire (self: JsHeap.Value) (eventType: JsHeap.Value) =
            let ev = eventObject eventType self
            let listeners = JsHeap.get self (JsHeap.nameLiteral "__xhrListeners")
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

        and completeXhrFetch (entry: JsHeap.Value) (status: int64) (bodyChainId: int64) (contentType: JsHeap.Value) =
            let self = JsHeap.get entry (JsHeap.nameLiteral "xhr")
            let seqValue = JsHeap.get entry (JsHeap.nameLiteral "xhrSeq")
            let currentSeq = JsHeap.get self (JsHeap.nameLiteral "__xhrSeq")
            if JsHeap.get self (JsHeap.nameLiteral "__xhrAborted") = JsHeap.bool true || seqValue <> currentSeq then
                if bodyChainId > 0L then HostBuffer.release (HostBuffer.ofInt bodyChainId) |> ignore
            elif status <= 0L then
                if bodyChainId > 0L then HostBuffer.release (HostBuffer.ofInt bodyChainId) |> ignore
                failXhrObject self |> ignore
            else
                JsHeap.set self (JsHeap.nameLiteral "status") (JsHeap.int status) |> ignore
                JsHeap.set self (JsHeap.nameLiteral "statusText") (if status >= 200L && status < 300L then JsHeap.stringLiteral "OK" else JsHeap.stringLiteral "Error") |> ignore
                JsHeap.set self (JsHeap.nameLiteral "responseURL") (JsHeap.get entry (JsHeap.nameLiteral "url")) |> ignore
                JsHeap.set self (JsHeap.nameLiteral "readyState") (JsHeap.int 2L) |> ignore
                let responseHeaders = JsHeap.newObject()
                JsHeap.setByValue responseHeaders (JsHeap.stringLiteral "content-type") (contentTypeOrDefault contentType) |> ignore
                JsHeap.set self (JsHeap.nameLiteral "__xhrResponseHeaders") responseHeaders |> ignore
                fire self (JsHeap.stringLiteral "readystatechange") |> ignore
                let response = makeResponseFromChain (JsHeap.get entry (JsHeap.nameLiteral "url")) status contentType bodyChainId
                let text = JsHeap.get response (JsHeap.nameLiteral "__responseBody")
                JsHeap.set self (JsHeap.nameLiteral "responseText") text |> ignore
                JsHeap.set self (JsHeap.nameLiteral "response") text |> ignore
                JsHeap.set self (JsHeap.nameLiteral "readyState") (JsHeap.int 4L) |> ignore
                fire self (JsHeap.stringLiteral "readystatechange") |> ignore
                fire self (JsHeap.stringLiteral "load") |> ignore
                fire self (JsHeap.stringLiteral "loadend") |> ignore
            JsHeap.undefined()

        and browserFetchComplete (arrowThis: JsHeap.Value) (fetchIdValue: JsHeap.Value) (statusValue: JsHeap.Value) (bodyChainIdValue: JsHeap.Value) (contentType: JsHeap.Value) (errorText: JsHeap.Value) =
            let fetchId = JsHeap.intValue fetchIdValue
            let status = JsHeap.intValue statusValue
            let bodyChainId = JsHeap.intValue bodyChainIdValue
            let entry = JsHeap.getByValue (fetchPending()) (JsHeap.int fetchId)
            if not (usable entry) then
                if bodyChainId > 0L then HostBuffer.release (HostBuffer.ofInt bodyChainId) |> ignore
            else
                JsHeap.setByValue (fetchPending()) (JsHeap.int fetchId) (JsHeap.undefined()) |> ignore
                let xhr = JsHeap.get entry (JsHeap.nameLiteral "xhr")
                if usable xhr then
                    completeXhrFetch entry status bodyChainId contentType |> ignore
                elif status > 0L then
                    let resolve = JsHeap.get entry (JsHeap.nameLiteral "resolve")
                    if isFunction resolve then
                        JsHeap.call1 resolve (JsHeap.undefined()) (makeResponseFromChain (JsHeap.get entry (JsHeap.nameLiteral "url")) status contentType bodyChainId) |> ignore
                    elif bodyChainId > 0L then
                        HostBuffer.release (HostBuffer.ofInt bodyChainId) |> ignore
                else
                    if bodyChainId > 0L then HostBuffer.release (HostBuffer.ofInt bodyChainId) |> ignore
                    let reject = JsHeap.get entry (JsHeap.nameLiteral "reject")
                    if isFunction reject then
                        JsHeap.call1 reject (JsHeap.undefined()) (typeErrorText (if usable errorText then errorText else JsHeap.stringLiteral "fetch failed")) |> ignore
            JsHeap.undefined()

        and fetchThen (arrowThis: JsHeap.Value) (onFulfilled: JsHeap.Value) (onRejected: JsHeap.Value) =
            if JsHeap.get arrowThis (JsHeap.nameLiteral "__started") <> JsHeap.bool true then
                JsHeap.set arrowThis (JsHeap.nameLiteral "__started") (JsHeap.bool true) |> ignore
                let entry = JsHeap.newObject()
                JsHeap.set entry (JsHeap.nameLiteral "resolve") onFulfilled |> ignore
                JsHeap.set entry (JsHeap.nameLiteral "reject") onRejected |> ignore
                let err = startFetchEntry (JsHeap.get arrowThis (JsHeap.nameLiteral "__input")) (JsHeap.get arrowThis (JsHeap.nameLiteral "__init")) entry
                if usable err && isFunction onRejected then
                    JsHeap.call1 onRejected (JsHeap.undefined()) err |> ignore
            arrowThis

        and fetchEntrypoint (arrowThis: JsHeap.Value) (input: JsHeap.Value) (init: JsHeap.Value) =
            let thenable = JsHeap.newObject()
            JsHeap.set thenable (JsHeap.nameLiteral "__input") input |> ignore
            JsHeap.set thenable (JsHeap.nameLiteral "__init") init |> ignore
            JsHeap.set thenable (JsHeap.nameLiteral "__started") (JsHeap.bool false) |> ignore
            let state = ensureFetchState()
            let existingThen = JsHeap.get state (JsHeap.nameLiteral "__browserFetchThen")
            let thenFn =
                if isFunction existingThen then
                    existingThen
                else
                    let created = JsHeap.functionValue fetchThen (JsHeap.nameLiteral "then")
                    JsHeap.set state (JsHeap.nameLiteral "__browserFetchThen") created |> ignore
                    created
            JsHeap.set thenable (JsHeap.nameLiteral "then") thenFn |> ignore
            thenable

        let state = ensureFetchState()
        JsHeap.set state (JsHeap.nameLiteral "__browserFetchThen") (JsHeap.functionValue fetchThen (JsHeap.nameLiteral "then")) |> ignore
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

        and writeWsText (writerKind: int64) (socket: HostWebSocket.SocketId) (textValue: JsHeap.Value) =
            let text = textOrEmpty textValue
            let len = JsHeap.stringLength text
            let mutable i = 0L
            while i < len do
                let code = JsHeap.stringCharCodeAt text i
                if writerKind = 0L then HostWebSocket.writeUrlCodeUnit socket code |> ignore
                elif writerKind = 1L then HostWebSocket.writeProtocolCodeUnit socket code |> ignore
                else HostWebSocket.writeSendCodeUnit socket code |> ignore
                i <- i + 1L
            JsHeap.undefined()

        and nextWsId () =
            let root = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "WebSocket")
            let current = JsHeap.get root (JsHeap.nameLiteral "__browserWsNextId")
            let id = if JsHeap.kind current = JsHeap.ValueKind.number then JsHeap.intValue current else 1L
            let mutable next = id + 1L
            if next <= 0L then next <- 1L
            JsHeap.set root (JsHeap.nameLiteral "__browserWsNextId") (JsHeap.int next) |> ignore
            id

        and wsRegistry () =
            let wsCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "WebSocket")
            JsHeap.get wsCtor (JsHeap.nameLiteral "__browserWsRegistry")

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
                let listeners = JsHeap.get arrowThis (JsHeap.nameLiteral "__listeners")
                let current = JsHeap.getByValue listeners key
                let list = if usable current then current else JsHeap.newArray 0L
                if not (usable current) then JsHeap.setByValue listeners key list |> ignore
                JsHeap.arrayPush list listener |> ignore
            JsHeap.undefined()

        and wsRemoveEventListener (arrowThis: JsHeap.Value) (eventType: JsHeap.Value) (listener: JsHeap.Value) =
            if usable eventType then
                let list = JsHeap.getByValue (JsHeap.get arrowThis (JsHeap.nameLiteral "__listeners")) (JsHeap.toString eventType)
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
                let list = JsHeap.getByValue (JsHeap.get arrowThis (JsHeap.nameLiteral "__listeners")) eventType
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
                let id = JsHeap.intValue (JsHeap.get arrowThis (JsHeap.nameLiteral "__wsId"))
                let socket = HostWebSocket.socketId id
                let byteLength = JsHeap.get data (JsHeap.nameLiteral "byteLength")
                let binary = usable data && JsHeap.kind data <> JsHeap.ValueKind.string && JsHeap.kind byteLength = JsHeap.ValueKind.number
                let opcode = if binary then 2L else 1L
                if HostWebSocket.beginSend socket opcode <> 0L then
                    if binary then
                        let len = JsHeap.intValue byteLength
                        let mutable i = 0L
                        while i < len do
                            HostWebSocket.writeSendByte socket (JsHeap.intValue (JsHeap.getByValue data (JsHeap.int i))) |> ignore
                            i <- i + 1L
                    else
                        writeWsText 2L socket (textOrEmpty data) |> ignore
                    HostWebSocket.commitSend socket |> ignore
            JsHeap.undefined()

        and wsClose (arrowThis: JsHeap.Value) (codeValue: JsHeap.Value) =
            let readyState = JsHeap.get arrowThis (JsHeap.nameLiteral "readyState")
            if readyState <> JsHeap.int 2L && readyState <> JsHeap.int 3L then
                JsHeap.set arrowThis (JsHeap.nameLiteral "readyState") (JsHeap.int 2L) |> ignore
                let code = if usable codeValue && JsHeap.kind codeValue = JsHeap.ValueKind.number then JsHeap.intValue codeValue else 1000L
                HostWebSocket.close (HostWebSocket.socketId (JsHeap.intValue (JsHeap.get arrowThis (JsHeap.nameLiteral "__wsId")))) code |> ignore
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
            JsHeap.set self (JsHeap.nameLiteral "__wsId") (JsHeap.int id) |> ignore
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
            JsHeap.set self (JsHeap.nameLiteral "__listeners") (JsHeap.newObject()) |> ignore
            JsHeap.setByValue (wsRegistry()) (JsHeap.int id) self |> ignore
            HostWebSocket.beginConnect socket |> ignore
            writeWsText 0L socket urlText |> ignore
            if usable inputProtocols then
                let len = propLength inputProtocols
                if len >= 0L && JsHeap.kind inputProtocols <> JsHeap.ValueKind.string then
                    let mutable i = 0L
                    while i < len do
                        if i > 0L then HostWebSocket.writeProtocolCodeUnit socket 44L |> ignore
                        writeWsText 1L socket (JsHeap.getByValue inputProtocols (JsHeap.int i)) |> ignore
                        i <- i + 1L
                else
                    writeWsText 1L socket inputProtocols |> ignore
            HostWebSocket.connect socket |> ignore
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
        JsHeap.set wsCtorValue (JsHeap.nameLiteral "__browserWsRegistry") (JsHeap.newObject()) |> ignore
        JsHeap.set wsCtorValue (JsHeap.nameLiteral "__browserWsNextId") (JsHeap.int 1L) |> ignore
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
            let modernWrap = globalGet (JsHeap.nameLiteral "__qlDomNodeForHandle")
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
            dispatch (globalGet (JsHeap.nameLiteral "document")) (makeEvent (JsHeap.nameLiteral "KeyboardEvent") eventType init) |> ignore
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
                    let hostHandleOf = globalGet (JsHeap.nameLiteral "__qlDomHostHandleOf")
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
            let target = wrapHandle (HostEvent.i32 4L)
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
            let fetchComplete = HostFetch.completeHandler()
            if isFunction fetchComplete then
                JsHeap.call5 fetchComplete (JsHeap.undefined()) (JsHeap.int fetchId) (JsHeap.int status) (JsHeap.int bodyChainId) contentType errorText |> ignore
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
        JsHeap.undefined()
    @>

let networkEventDispatchQuotation : Expr<JsHeap.Value> =
    <@
        let rec isFunction (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.function_

        and fromCodeUnit (codeUnit: int64) =
            JsHeap.stringFromCodeUnit codeUnit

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

        let typ = HostEvent.currentType()
        if typ = 96L then
            let fetchId = HostEvent.i32 0L
            let status = HostEvent.i32 4L
            let bodyChainId = HostEvent.i32 8L
            let contentTypeLen = HostEvent.u16 12L
            let contentType = payloadUtf8 12L
            let errorText = payloadUtf8 (14L + contentTypeLen)
            let fetchComplete = HostFetch.completeHandler()
            if isFunction fetchComplete then
                JsHeap.call5 fetchComplete (JsHeap.undefined()) (JsHeap.int fetchId) (JsHeap.int status) (JsHeap.int bodyChainId) contentType errorText |> ignore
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
        JsHeap.undefined()
    @>
