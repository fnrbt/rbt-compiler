/// Opaque QuoteLang API for WebRTC host IPC.
///
/// QuoteLang owns the JS-visible WebRTC object graph (RTCPeerConnection,
/// RTCDataChannel, etc.). Managed code (Platform.WebRtcManager) only sees
/// primitive peer-connection / data-channel ids and UTF-8 buffer-chain handles
/// for SDP, ICE candidates, JSON config, and DataChannel payloads.
///
/// Method shapes mirror HostWebSocket. Each `failwith "QuoteLang marker"` stub
/// is rewritten by compiler/QuoteLang/Compile.fs into the corresponding
/// explicit runtime semantic builtin, which the JIT routes to the F# trampolines
/// in app/src/BrowserDomBridge.fs.
module Js.QuoteLang.HostWebRtc

[<Struct>]
type PcId = private PcId of int64

let pcId (_id: int64) : PcId = failwith "QuoteLang marker"
let id (_pc: PcId) : int64 = failwith "QuoteLang marker"

/// Create a peer connection. `iceServers` is a UTF-8 JSON chain holding the
/// RTCConfiguration `iceServers` array; pass HostBuffer.none() for defaults.
/// Returns the peer-connection handle (>0 on success, 0 on failure).
let createPeerConnection (_iceServers: Js.QuoteLang.HostBuffer.Chain) : int64 = failwith "QuoteLang marker"

/// Generate an SDP offer. Returns a UTF-8 chain holding the SDP text.
let createOffer (_pc: PcId) : Js.QuoteLang.HostBuffer.Chain = failwith "QuoteLang marker"

/// Generate an SDP answer. Returns a UTF-8 chain holding the SDP text.
let createAnswer (_pc: PcId) : Js.QuoteLang.HostBuffer.Chain = failwith "QuoteLang marker"

/// Set the local description. `sdpType` is a UTF-8 chain ("offer" or "answer");
/// `sdp` is the SDP payload chain. Returns 1 on success, 0 on failure.
let setLocalDescription (_pc: PcId) (_sdpType: Js.QuoteLang.HostBuffer.Chain) (_sdp: Js.QuoteLang.HostBuffer.Chain) : int64 = failwith "QuoteLang marker"

/// Set the remote description. Same shape as setLocalDescription.
let setRemoteDescription (_pc: PcId) (_sdpType: Js.QuoteLang.HostBuffer.Chain) (_sdp: Js.QuoteLang.HostBuffer.Chain) : int64 = failwith "QuoteLang marker"

/// Add an ICE candidate. `candidate` is the candidate string chain; `sdpMid`
/// is the media stream identification chain. Returns 1 on success.
let addIceCandidate (_pc: PcId) (_candidate: Js.QuoteLang.HostBuffer.Chain) (_sdpMid: Js.QuoteLang.HostBuffer.Chain) : int64 = failwith "QuoteLang marker"

/// Close a peer connection and release host resources. Returns 1.
let closePeerConnection (_pc: PcId) : int64 = failwith "QuoteLang marker"

/// Mark the peer connection to include media (audio/video) sections in the
/// next offer/answer. Must be called before createOffer. Returns 1.
let enableMedia (_pc: PcId) : int64 = failwith "QuoteLang marker"

[<Struct>]
type DcId = private DcId of int64

let dcId (_id: int64) : DcId = failwith "QuoteLang marker"
let dcIdValue (_dc: DcId) : int64 = failwith "QuoteLang marker"

/// Create a data channel on the peer connection. `label` is a UTF-8 chain.
/// Returns the data-channel id (>0 on success).
let createDataChannel (_pc: PcId) (_label: Js.QuoteLang.HostBuffer.Chain) : int64 = failwith "QuoteLang marker"

/// Send a message on a data channel. `data` is a UTF-8 text chain (binary
/// data should be sent as a chain of raw bytes via HostBuffer). Returns 1.
let sendDataChannel (_pc: PcId) (_dc: DcId) (_data: Js.QuoteLang.HostBuffer.Chain) : int64 = failwith "QuoteLang marker"

/// Currently-installed RTC event dispatch handler. The JS handler is invoked
/// for each ICE candidate / connection-state-change / DataChannel event swept
/// from the host event ring.
let dispatchHandler () : Js.QuoteLang.JsHeap.Value = failwith "QuoteLang marker"
let setDispatchHandler (_handler: Js.QuoteLang.JsHeap.Value) : Js.QuoteLang.JsHeap.Value = failwith "QuoteLang marker"

/// Generic WebRTC/media JSON RPC call. Returns an owned UTF-8 buffer chain id (>0) or 0.
let rpc (_pc: PcId) (_op: Js.QuoteLang.HostBuffer.Chain) (_argJson: Js.QuoteLang.HostBuffer.Chain) : int64 = failwith "QuoteLang marker"

/// Pop the next serialized JSON RTC event as an owned UTF-8 buffer chain id (>0), or 0 when empty.
let takeEvent () : int64 = failwith "QuoteLang marker"
