/// GC-mode QuoteLang browser message/error surface.
///
/// Channel ports, queued message records, message events, reportError dispatch,
/// and handler calls live in compiled QuoteLang. Managed code only provides the
/// primitive microtask enqueue edge.
module Js.QuoteLang.BrowserMessageRuntime

open Microsoft.FSharp.Quotations
module HostTimer = Js.QuoteLang.HostTimer
module JsClass = Js.QuoteLang.JsClass
module JsHeap = Js.QuoteLang.JsHeap
module JsObjectDef = Js.QuoteLang.JsObjectDef

type MessageChannelBrand = MessageChannelBrand
type MessagePortBrand = MessagePortBrand
type MessageRecordBrand = MessageRecordBrand
type MessageEventBrand = MessageEventBrand

let messageGlobalsQuotation : Expr<JsHeap.Value> =
    <@
        let rec isUndefinedOrNull (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_

        and usable (value: JsHeap.Value) =
            not (isUndefinedOrNull value)

        and isFunction (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.function_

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

        and bumpDebugCounterKey (key: JsHeap.Name) =
            let globalObj = ensureGlobalAliases()
            let current = JsHeap.get globalObj key
            let value = if JsHeap.kind current = JsHeap.ValueKind.number then JsHeap.intValue current else 0L
            JsHeap.set globalObj key (JsHeap.int (value + 1L)) |> ignore
            JsHeap.undefined()

        and setDebugCounterKey (key: JsHeap.Name) (value: int64) =
            JsHeap.set (ensureGlobalAliases()) key (JsHeap.int value) |> ignore
            JsHeap.undefined()

        and objectPrototypeValue () =
            let objectCtor = JsHeap.get (ensureGlobalAliases()) (JsHeap.nameLiteral "Object")
            let prototype = JsHeap.get objectCtor (JsHeap.nameLiteral "prototype")
            if usable prototype then prototype else JsHeap.null_()

        and messageQueue () =
            let existing = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.messageChannelQueue
            if usable existing then
                existing
            else
                let queue = JsHeap.newArray 0L
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.messageChannelQueue queue |> ignore
                queue

        and makeMessageEvent (data: JsHeap.Value) (target: JsHeap.Value) =
            JsObjectDef.defineDefault<MessageEventBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "type") (JsHeap.stringLiteral "message")
                JsObjectDef.data (JsHeap.nameLiteral "data") data
                JsObjectDef.data (JsHeap.nameLiteral "target") target
                JsObjectDef.data (JsHeap.nameLiteral "currentTarget") target
            ]
            |> JsObjectDef.value

        and makeRecord (peer: JsHeap.Value) (data: JsHeap.Value) =
            JsObjectDef.defineDefault<MessageRecordBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "peer") peer
                JsObjectDef.data (JsHeap.nameLiteral "data") data
            ]
            |> JsObjectDef.value

        and drainMessageQueue (_thisArg: JsHeap.Value) =
            let globalObj = ensureGlobalAliases()
            bumpDebugCounterKey (JsHeap.nameLiteral "__messageDebugDrain") |> ignore
            let queue = messageQueue()
            let len = JsHeap.arrayLength queue
            setDebugCounterKey (JsHeap.nameLiteral "__messageDebugDrainLastLen") len |> ignore
            JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.messageChannelQueue (JsHeap.newArray 0L) |> ignore
            let mutable i = 0L
            while i < len do
                let record = JsHeap.arrayGetIndex queue i
                let peer = JsHeap.get record (JsHeap.nameLiteral "peer")
                let handler = JsHeap.get peer (JsHeap.nameLiteral "onmessage")
                if isFunction handler then
                    JsHeap.call1 handler peer (makeMessageEvent (JsHeap.get record (JsHeap.nameLiteral "data")) peer) |> ignore
                i <- i + 1L
            JsHeap.undefined()

        and queueDelivery (peer: JsHeap.Value) (data: JsHeap.Value) =
            if usable peer then
                bumpDebugCounterKey (JsHeap.nameLiteral "__messageDebugQueueDelivery") |> ignore
                let queue = messageQueue()
                JsHeap.arrayPush queue (makeRecord peer data) |> ignore
                setDebugCounterKey (JsHeap.nameLiteral "__messageDebugQueueLenAfterPush") (JsHeap.arrayLength queue) |> ignore
                HostTimer.enqueueMicrotask (JsHeap.functionValue drainMessageQueue (JsHeap.nameLiteral "MessageChannel.drain")) |> ignore
            JsHeap.undefined()

        and portClose (thisArg: JsHeap.Value) =
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.messagePortClosed (JsHeap.bool true) |> ignore
            JsHeap.undefined()

        and portPostMessage (thisArg: JsHeap.Value) (data: JsHeap.Value) =
            if JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.messagePortClosed = JsHeap.bool true then
                JsHeap.undefined()
            else
                queueDelivery (JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.messagePortPeer) data

        and reportError (arrowThis: JsHeap.Value) (error: JsHeap.Value) =
            let globalObj = ensureGlobalAliases()
            let consoleObj = JsHeap.get globalObj (JsHeap.nameLiteral "console")
            let errorFn = JsHeap.get consoleObj (JsHeap.nameLiteral "error")
            if isFunction errorFn then
                JsHeap.call1Protected errorFn consoleObj error |> ignore
                if JsHeap.hasException() then
                    JsHeap.takeException() |> ignore
            JsHeap.undefined()

        and createPort () =
            let port =
                JsObjectDef.defineDefault<MessagePortBrand> [
                    JsObjectDef.data (JsHeap.nameLiteral "onmessage") (JsHeap.null_())
                    JsObjectDef.namedMethod (JsHeap.nameLiteral "close") (JsHeap.nameLiteral "MessagePort.close") portClose
                    JsObjectDef.namedMethod (JsHeap.nameLiteral "postMessage") (JsHeap.nameLiteral "MessagePort.postMessage") portPostMessage
                ]
                |> JsObjectDef.value
            JsHeap.hiddenSet port JsHeap.HiddenSlot.messagePortClosed (JsHeap.bool false) |> ignore
            port

        and messageChannelCtor (thisArg: JsHeap.Value) =
            let port1 = createPort()
            let port2 = createPort()
            JsHeap.hiddenSet port1 JsHeap.HiddenSlot.messagePortPeer port2 |> ignore
            JsHeap.hiddenSet port2 JsHeap.HiddenSlot.messagePortPeer port1 |> ignore
            JsHeap.defineOwnData thisArg (JsHeap.nameLiteral "port1") port1 |> ignore
            JsHeap.defineOwnData thisArg (JsHeap.nameLiteral "port2") port2 |> ignore
            thisArg

        // window.postMessage: the messages wait in a queue (context slot postMessageQueue) for a
        // task that dispatches a MessageEvent on the window for each (origin: this document's,
        // source: the window). The target origin is not checked (one document per realm).
        and windowMessageQueue () =
            let existing = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.postMessageQueue
            if JsHeap.kind existing = JsHeap.ValueKind.array then existing
            else
                let queue = JsHeap.newArray 0L
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.postMessageQueue queue |> ignore
                queue

        and drainWindowMessages (_thisArg: JsHeap.Value) =
            let globalObj = ensureGlobalAliases()
            let queue = windowMessageQueue()
            let len = JsHeap.arrayLength queue
            JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.postMessageQueue (JsHeap.newArray 0L) |> ignore
            let ctor = JsHeap.get globalObj (JsHeap.nameLiteral "MessageEvent")
            let dispatch = JsHeap.get globalObj (JsHeap.nameLiteral "dispatchEvent")
            let location = JsHeap.get globalObj (JsHeap.nameLiteral "location")
            let origin = if usable location then JsHeap.get location (JsHeap.nameLiteral "origin") else JsHeap.stringLiteral ""
            let mutable i = 0L
            while i < len do
                if isFunction ctor && isFunction dispatch then
                    let init = JsHeap.newObject()
                    JsHeap.set init (JsHeap.nameLiteral "data") (JsHeap.arrayGetIndex queue i) |> ignore
                    JsHeap.set init (JsHeap.nameLiteral "origin") (if usable origin then origin else JsHeap.stringLiteral "") |> ignore
                    JsHeap.set init (JsHeap.nameLiteral "source") globalObj |> ignore
                    let proto = JsHeap.get ctor (JsHeap.nameLiteral "prototype")
                    let event = JsHeap.call2Protected ctor (JsHeap.newObjectWithPrototype proto) (JsHeap.stringLiteral "message") init
                    if JsHeap.hasException() then reportError globalObj (JsHeap.takeException()) |> ignore
                    else
                        JsHeap.call1Protected dispatch globalObj event |> ignore
                        if JsHeap.hasException() then reportError globalObj (JsHeap.takeException()) |> ignore
                i <- i + 1L
            JsHeap.undefined()

        and windowPostMessage (_thisArg: JsHeap.Value) (data: JsHeap.Value) (_targetOrigin: JsHeap.Value) =
            let queue = windowMessageQueue()
            let first = JsHeap.arrayLength queue = 0L
            JsHeap.arrayPush queue data |> ignore
            if first then
                let drain = JsHeap.functionValue drainWindowMessages (JsHeap.nameLiteral "window.postMessage.deliver")
                let setTimeoutFn = JsHeap.get (ensureGlobalAliases()) (JsHeap.nameLiteral "setTimeout")
                if isFunction setTimeoutFn then
                    JsHeap.call2 setTimeoutFn (ensureGlobalAliases()) drain (JsHeap.int 0L) |> ignore
                else
                    HostTimer.enqueueMicrotask drain |> ignore
            JsHeap.undefined()

        ensureGlobalAliases() |> ignore
        messageQueue() |> ignore

        let channelClass =
            JsClass.defineNamedClass<MessageChannelBrand, _>
                (JsHeap.nameLiteral "MessageChannel")
                (JsHeap.nameLiteral "MessageChannel")
                messageChannelCtor
                (objectPrototypeValue())

        publish (JsHeap.nameLiteral "reportError") (JsHeap.functionValue reportError (JsHeap.nameLiteral "reportError")) |> ignore
        publish (JsHeap.nameLiteral "postMessage") (JsHeap.functionValue windowPostMessage (JsHeap.nameLiteral "postMessage")) |> ignore
        publish (JsHeap.nameLiteral "MessageChannel") (JsClass.classConstructor channelClass)
    @>
