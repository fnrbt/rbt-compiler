/// QuoteLang quotation that defines the JS-visible WebRTC object graph
/// (RTCPeerConnection, RTCDataChannel) on top of the HostWebRtc host IPC
/// primitives. Mirrors the shape of BrowserNetworkRuntime.webSocketGlobals-
/// Quotation. The minimum set of methods needed for LiveKit's join handshake
/// is exposed: createOffer / setLocalDescription / setRemoteDescription /
/// addIceCandidate / createDataChannel / close. Events (icecandidate,
/// connection-state-change, datachannel) flow back through __browserRtcDispatch.
module Js.QuoteLang.BrowserWebRtcRuntime

open FSharp.Quotations
open Js.QuoteLang

module HostBuffer = Js.QuoteLang.HostBuffer
module HostWebRtc = Js.QuoteLang.HostWebRtc

type RtcPeerConnectionBrand = RtcPeerConnectionBrand
type RtcDataChannelBrand = RtcDataChannelBrand
type RtcEventBrand = RtcEventBrand

let webRtcGlobalsQuotation : Expr<JsHeap.Value> =
    <@
        let rec isUndefinedOrNull (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_

        and usable (value: JsHeap.Value) =
            not (isUndefinedOrNull value)

        and isFunction (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.function_

        and textOrEmpty (value: JsHeap.Value) =
            if usable value then JsHeap.toString value else JsHeap.stringLiteral ""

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

        // --- buffer chain helpers (UTF-8 in/out between JS strings and host) ---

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

        // --- per-PC registry, event listener plumbing ---

        and rtcRegistry () =
            let existing = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.webRtcRegistry
            if usable existing then
                existing
            else
                let created = JsHeap.newObject()
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.webRtcRegistry created |> ignore
                created

        and rtcAddEventListener (arrowThis: JsHeap.Value) (eventType: JsHeap.Value) (listener: JsHeap.Value) =
            if usable eventType && isFunction listener then
                let key = JsHeap.toString eventType
                let listeners = JsHeap.hiddenGet arrowThis JsHeap.HiddenSlot.webRtcListeners
                let current = JsHeap.getByValue listeners key
                let list = if usable current then current else JsHeap.newArray 0L
                if not (usable current) then JsHeap.setByValue listeners key list |> ignore
                JsHeap.arrayPush list listener |> ignore
            JsHeap.undefined()

        and rtcRemoveEventListener (arrowThis: JsHeap.Value) (eventType: JsHeap.Value) (listener: JsHeap.Value) =
            if usable eventType then
                let list = JsHeap.getByValue (JsHeap.hiddenGet arrowThis JsHeap.HiddenSlot.webRtcListeners) (JsHeap.toString eventType)
                if usable list then
                    let len = JsHeap.arrayLength list
                    let mutable i = 0L
                    while i < len do
                        if JsHeap.arrayGetIndex list i = listener then
                            JsHeap.arraySet list i (JsHeap.undefined()) |> ignore
                        i <- i + 1L
            JsHeap.undefined()

        and rtcDispatchEvent (arrowThis: JsHeap.Value) (ev: JsHeap.Value) =
            let eventType = JsHeap.get ev (JsHeap.nameLiteral "type")
            if usable eventType then
                JsHeap.set ev (JsHeap.nameLiteral "target") arrowThis |> ignore
                JsHeap.set ev (JsHeap.nameLiteral "currentTarget") arrowThis |> ignore
                let prop = JsHeap.getByValue arrowThis (JsHeap.concat (JsHeap.stringLiteral "on") eventType)
                if isFunction prop then JsHeap.call1 prop arrowThis ev |> ignore
                let list = JsHeap.getByValue (JsHeap.hiddenGet arrowThis JsHeap.HiddenSlot.webRtcListeners) eventType
                if usable list then
                    let len = JsHeap.arrayLength list
                    let mutable i = 0L
                    while i < len do
                        let fn = JsHeap.arrayGetIndex list i
                        if isFunction fn then JsHeap.call1 fn arrowThis ev |> ignore
                        i <- i + 1L
            JsHeap.bool true

        and rtcEvent (eventType: JsHeap.Value) =
            JsObjectDef.defineDefault<RtcEventBrand> [
                JsObjectDef.data (JsHeap.nameLiteral "type") eventType
            ]
            |> JsObjectDef.value

        // --- RTCDataChannel ---

        and dcSend (arrowThis: JsHeap.Value) (data: JsHeap.Value) =
            let owner = JsHeap.hiddenGet arrowThis JsHeap.HiddenSlot.webRtcDcOwner
            if usable owner then
                let pcId = JsHeap.intValue (JsHeap.hiddenGet owner JsHeap.HiddenSlot.webRtcPcId)
                let dcId = JsHeap.intValue (JsHeap.hiddenGet arrowThis JsHeap.HiddenSlot.webRtcDcId)
                let chain = buildTextChain data
                if HostBuffer.id chain > 0L then
                    HostWebRtc.sendDataChannel (HostWebRtc.pcId pcId) (HostWebRtc.dcId dcId) chain |> ignore
            JsHeap.undefined()

        and dcClose (arrowThis: JsHeap.Value) =
            JsHeap.set arrowThis (JsHeap.nameLiteral "readyState") (JsHeap.stringLiteral "closed") |> ignore
            JsHeap.undefined()

        and makeDataChannel (owner: JsHeap.Value) (id: int64) (label: JsHeap.Value) =
            let self =
                JsObjectDef.defineDefault<RtcDataChannelBrand> [
                    JsObjectDef.method_ (JsHeap.nameLiteral "addEventListener") rtcAddEventListener
                    JsObjectDef.method_ (JsHeap.nameLiteral "removeEventListener") rtcRemoveEventListener
                    JsObjectDef.method_ (JsHeap.nameLiteral "dispatchEvent") rtcDispatchEvent
                    JsObjectDef.method_ (JsHeap.nameLiteral "send") dcSend
                    JsObjectDef.method_ (JsHeap.nameLiteral "close") dcClose
                ]
                |> JsObjectDef.value
            JsHeap.hiddenSet self JsHeap.HiddenSlot.webRtcDcOwner owner |> ignore
            JsHeap.hiddenSet self JsHeap.HiddenSlot.webRtcDcId (JsHeap.int id) |> ignore
            JsHeap.hiddenSet self JsHeap.HiddenSlot.webRtcDcLabel label |> ignore
            JsHeap.hiddenSet self JsHeap.HiddenSlot.webRtcListeners (JsHeap.newObject()) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "label") label |> ignore
            JsHeap.set self (JsHeap.nameLiteral "id") (JsHeap.int id) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "readyState") (JsHeap.stringLiteral "connecting") |> ignore
            JsHeap.set self (JsHeap.nameLiteral "onopen") (JsHeap.null_()) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "onmessage") (JsHeap.null_()) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "onclose") (JsHeap.null_()) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "onerror") (JsHeap.null_()) |> ignore
            self

        // --- RTCPeerConnection methods ---

        and pcCreateDataChannel (arrowThis: JsHeap.Value) (labelValue: JsHeap.Value) (_options: JsHeap.Value) =
            let pcId = JsHeap.intValue (JsHeap.hiddenGet arrowThis JsHeap.HiddenSlot.webRtcPcId)
            let labelText = textOrEmpty labelValue
            let labelChain = buildTextChain labelText
            let dcIdValue =
                if HostBuffer.id labelChain > 0L then
                    HostWebRtc.createDataChannel (HostWebRtc.pcId pcId) labelChain
                else 0L
            let dc = makeDataChannel arrowThis dcIdValue labelText
            let channels = JsHeap.hiddenGet arrowThis JsHeap.HiddenSlot.webRtcDataChannels
            JsHeap.setByValue channels (JsHeap.int dcIdValue) dc |> ignore
            dc

        and pcCreateOffer (arrowThis: JsHeap.Value) =
            let pcId = JsHeap.intValue (JsHeap.hiddenGet arrowThis JsHeap.HiddenSlot.webRtcPcId)
            let chain = HostWebRtc.createOffer (HostWebRtc.pcId pcId)
            let sdp =
                if HostBuffer.id chain > 0L then
                    let s = readChainUtf8 (HostBuffer.id chain)
                    HostBuffer.release chain |> ignore
                    s
                else
                    JsHeap.stringLiteral ""
            let desc = JsHeap.newObject()
            JsHeap.set desc (JsHeap.nameLiteral "type") (JsHeap.stringLiteral "offer") |> ignore
            JsHeap.set desc (JsHeap.nameLiteral "sdp") sdp |> ignore
            desc

        and pcCreateAnswer (arrowThis: JsHeap.Value) =
            let pcId = JsHeap.intValue (JsHeap.hiddenGet arrowThis JsHeap.HiddenSlot.webRtcPcId)
            let chain = HostWebRtc.createAnswer (HostWebRtc.pcId pcId)
            let sdp =
                if HostBuffer.id chain > 0L then
                    let s = readChainUtf8 (HostBuffer.id chain)
                    HostBuffer.release chain |> ignore
                    s
                else
                    JsHeap.stringLiteral ""
            let desc = JsHeap.newObject()
            JsHeap.set desc (JsHeap.nameLiteral "type") (JsHeap.stringLiteral "answer") |> ignore
            JsHeap.set desc (JsHeap.nameLiteral "sdp") sdp |> ignore
            desc

        and pcSetLocalDescription (arrowThis: JsHeap.Value) (desc: JsHeap.Value) =
            let pcId = JsHeap.intValue (JsHeap.hiddenGet arrowThis JsHeap.HiddenSlot.webRtcPcId)
            let typeChain = buildTextChain (JsHeap.get desc (JsHeap.nameLiteral "type"))
            let sdpChain = buildTextChain (JsHeap.get desc (JsHeap.nameLiteral "sdp"))
            HostWebRtc.setLocalDescription (HostWebRtc.pcId pcId) typeChain sdpChain |> ignore
            JsHeap.undefined()

        and pcSetRemoteDescription (arrowThis: JsHeap.Value) (desc: JsHeap.Value) =
            let pcId = JsHeap.intValue (JsHeap.hiddenGet arrowThis JsHeap.HiddenSlot.webRtcPcId)
            let typeChain = buildTextChain (JsHeap.get desc (JsHeap.nameLiteral "type"))
            let sdpChain = buildTextChain (JsHeap.get desc (JsHeap.nameLiteral "sdp"))
            HostWebRtc.setRemoteDescription (HostWebRtc.pcId pcId) typeChain sdpChain |> ignore
            JsHeap.undefined()

        and pcAddIceCandidate (arrowThis: JsHeap.Value) (candidate: JsHeap.Value) =
            let pcId = JsHeap.intValue (JsHeap.hiddenGet arrowThis JsHeap.HiddenSlot.webRtcPcId)
            let candText = JsHeap.get candidate (JsHeap.nameLiteral "candidate")
            let midText = JsHeap.get candidate (JsHeap.nameLiteral "sdpMid")
            let candChain = buildTextChain (if usable candText then candText else candidate)
            let midChain = buildTextChain (if usable midText then midText else JsHeap.stringLiteral "0")
            HostWebRtc.addIceCandidate (HostWebRtc.pcId pcId) candChain midChain |> ignore
            JsHeap.undefined()

        and pcClose (arrowThis: JsHeap.Value) =
            let pcId = JsHeap.intValue (JsHeap.hiddenGet arrowThis JsHeap.HiddenSlot.webRtcPcId)
            HostWebRtc.closePeerConnection (HostWebRtc.pcId pcId) |> ignore
            JsHeap.set arrowThis (JsHeap.nameLiteral "connectionState") (JsHeap.stringLiteral "closed") |> ignore
            JsHeap.set arrowThis (JsHeap.nameLiteral "iceConnectionState") (JsHeap.stringLiteral "closed") |> ignore
            JsHeap.undefined()

        and rtcPeerConnectionCtor (arrowThis: JsHeap.Value) (config: JsHeap.Value) =
            let self =
                JsObjectDef.defineDefault<RtcPeerConnectionBrand> [
                    JsObjectDef.method_ (JsHeap.nameLiteral "addEventListener") rtcAddEventListener
                    JsObjectDef.method_ (JsHeap.nameLiteral "removeEventListener") rtcRemoveEventListener
                    JsObjectDef.method_ (JsHeap.nameLiteral "dispatchEvent") rtcDispatchEvent
                    JsObjectDef.method_ (JsHeap.nameLiteral "createOffer") pcCreateOffer
                    JsObjectDef.method_ (JsHeap.nameLiteral "createAnswer") pcCreateAnswer
                    JsObjectDef.method_ (JsHeap.nameLiteral "setLocalDescription") pcSetLocalDescription
                    JsObjectDef.method_ (JsHeap.nameLiteral "setRemoteDescription") pcSetRemoteDescription
                    JsObjectDef.method_ (JsHeap.nameLiteral "addIceCandidate") pcAddIceCandidate
                    JsObjectDef.method_ (JsHeap.nameLiteral "createDataChannel") pcCreateDataChannel
                    JsObjectDef.method_ (JsHeap.nameLiteral "close") pcClose
                ]
                |> JsObjectDef.value
            // Encode the config.iceServers array (if any) as JSON for the host
            let iceServersChain =
                if usable config then
                    let arr = JsHeap.get config (JsHeap.nameLiteral "iceServers")
                    if usable arr then
                        buildTextChain (JsHeap.toString arr)
                    else
                        HostBuffer.none()
                else
                    HostBuffer.none()
            let pcId = HostWebRtc.createPeerConnection iceServersChain
            JsHeap.hiddenSet self JsHeap.HiddenSlot.webRtcPcId (JsHeap.int pcId) |> ignore
            JsHeap.hiddenSet self JsHeap.HiddenSlot.webRtcListeners (JsHeap.newObject()) |> ignore
            JsHeap.hiddenSet self JsHeap.HiddenSlot.webRtcDataChannels (JsHeap.newObject()) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "connectionState") (JsHeap.stringLiteral "new") |> ignore
            JsHeap.set self (JsHeap.nameLiteral "iceConnectionState") (JsHeap.stringLiteral "new") |> ignore
            JsHeap.set self (JsHeap.nameLiteral "iceGatheringState") (JsHeap.stringLiteral "new") |> ignore
            JsHeap.set self (JsHeap.nameLiteral "signalingState") (JsHeap.stringLiteral "stable") |> ignore
            JsHeap.set self (JsHeap.nameLiteral "onicecandidate") (JsHeap.null_()) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "onconnectionstatechange") (JsHeap.null_()) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "oniceconnectionstatechange") (JsHeap.null_()) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "ondatachannel") (JsHeap.null_()) |> ignore
            JsHeap.set self (JsHeap.nameLiteral "ontrack") (JsHeap.null_()) |> ignore
            JsHeap.setByValue (rtcRegistry()) (JsHeap.int pcId) self |> ignore
            self

        // --- ring → JS dispatch trampoline ---

        and browserRtcRpc (arrowThis: JsHeap.Value) (pcIdValue: JsHeap.Value) (opValue: JsHeap.Value) (argJsonValue: JsHeap.Value) =
            let pcId = JsHeap.intValue pcIdValue
            let opChain = buildTextChain (textOrEmpty opValue)
            let argChain = buildTextChain (textOrEmpty argJsonValue)
            let resChainId = HostWebRtc.rpc (HostWebRtc.pcId pcId) opChain argChain
            if resChainId > 0L then
                let s = readChainUtf8 resChainId
                HostBuffer.release (HostBuffer.ofInt resChainId) |> ignore
                s
            else
                JsHeap.stringLiteral ""

        and browserRtcTakeEvent (arrowThis: JsHeap.Value) =
            let chainId = HostWebRtc.takeEvent ()
            if chainId > 0L then
                let s = readChainUtf8 chainId
                HostBuffer.release (HostBuffer.ofInt chainId) |> ignore
                s
            else
                JsHeap.stringLiteral ""

        and browserRtcDispatch (arrowThis: JsHeap.Value) (pcIdValue: JsHeap.Value) (subTypeValue: JsHeap.Value) =
            let custom = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "__browserRtcDispatch")
            if isFunction custom then
                JsHeap.call2 custom (JsHeap.undefined()) pcIdValue subTypeValue |> ignore
            else
                let pcId = JsHeap.intValue pcIdValue
                let subType = JsHeap.intValue subTypeValue
                let pc = JsHeap.getByValue (rtcRegistry()) (JsHeap.int pcId)
                if usable pc then
                    if subType = 2L then
                        JsHeap.set pc (JsHeap.nameLiteral "connectionState") (JsHeap.stringLiteral "connected") |> ignore
                        rtcDispatchEvent pc (rtcEvent (JsHeap.stringLiteral "connectionstatechange")) |> ignore
                    elif subType = 3L then
                        JsHeap.set pc (JsHeap.nameLiteral "iceConnectionState") (JsHeap.stringLiteral "connected") |> ignore
                        rtcDispatchEvent pc (rtcEvent (JsHeap.stringLiteral "iceconnectionstatechange")) |> ignore
                    elif subType = 1L then
                        rtcDispatchEvent pc (rtcEvent (JsHeap.stringLiteral "icecandidate")) |> ignore
                    elif subType = 7L then
                        rtcDispatchEvent pc (rtcEvent (JsHeap.stringLiteral "error")) |> ignore
            JsHeap.undefined()

        let pcProto =
            JsObjectDef.defineDefault<RtcPeerConnectionBrand> [
                JsObjectDef.method_ (JsHeap.nameLiteral "addEventListener") rtcAddEventListener
                JsObjectDef.method_ (JsHeap.nameLiteral "removeEventListener") rtcRemoveEventListener
                JsObjectDef.method_ (JsHeap.nameLiteral "dispatchEvent") rtcDispatchEvent
                JsObjectDef.method_ (JsHeap.nameLiteral "createOffer") pcCreateOffer
                JsObjectDef.method_ (JsHeap.nameLiteral "createAnswer") pcCreateAnswer
                JsObjectDef.method_ (JsHeap.nameLiteral "setLocalDescription") pcSetLocalDescription
                JsObjectDef.method_ (JsHeap.nameLiteral "setRemoteDescription") pcSetRemoteDescription
                JsObjectDef.method_ (JsHeap.nameLiteral "addIceCandidate") pcAddIceCandidate
                JsObjectDef.method_ (JsHeap.nameLiteral "createDataChannel") pcCreateDataChannel
                JsObjectDef.method_ (JsHeap.nameLiteral "close") pcClose
            ]
            |> JsObjectDef.value
        let pcCtorValue = JsHeap.functionValue rtcPeerConnectionCtor (JsHeap.nameLiteral "RTCPeerConnection")
        JsHeap.defineOwnData pcCtorValue (JsHeap.nameLiteral "prototype") pcProto |> ignore
        JsHeap.defineOwnData pcProto (JsHeap.nameLiteral "constructor") pcCtorValue |> ignore
        JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.webRtcRegistry (JsHeap.newObject()) |> ignore
        publish (JsHeap.nameLiteral "RTCPeerConnection") pcCtorValue |> ignore
        publish (JsHeap.nameLiteral "__browserRtcRpc") (JsHeap.functionValue browserRtcRpc (JsHeap.nameLiteral "__browserRtcRpc")) |> ignore
        publish (JsHeap.nameLiteral "__browserRtcTakeEvent") (JsHeap.functionValue browserRtcTakeEvent (JsHeap.nameLiteral "__browserRtcTakeEvent")) |> ignore
        HostWebRtc.setDispatchHandler (JsHeap.functionValue browserRtcDispatch (JsHeap.nameLiteral "__browserRtcDispatch")) |> ignore
        JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "RTCPeerConnection")
    @>
