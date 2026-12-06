/// Opaque QuoteLang API for DOM host interaction.
///
/// QuoteLang owns the JS-visible DOM objects. Managed code only sees primitive
/// node handles and immutable buffer-chain handles, and DOM mutations are
/// emitted through the native bridge ring.
module Js.QuoteLang.HostDom

[<Struct>]
type NodeHandle = private NodeHandle of int64

let nodeHandle (_id: int64) : NodeHandle = failwith "QuoteLang marker"
let id (_handle: NodeHandle) : int64 = failwith "QuoteLang marker"

let nodeForHandleCallback () : JsHeap.Value = failwith "QuoteLang marker"
let setNodeForHandleCallback (_callback: JsHeap.Value) : JsHeap.Value = failwith "QuoteLang marker"
let hostHandleOfCallback () : JsHeap.Value = failwith "QuoteLang marker"
let setHostHandleOfCallback (_callback: JsHeap.Value) : JsHeap.Value = failwith "QuoteLang marker"
let scriptDidLoadCallback () : JsHeap.Value = failwith "QuoteLang marker"
let setScriptDidLoadCallback (_callback: JsHeap.Value) : JsHeap.Value = failwith "QuoteLang marker"

let bodyHandle () : NodeHandle = failwith "QuoteLang marker"
let headHandle () : NodeHandle = failwith "QuoteLang marker"
let documentElementHandle () : NodeHandle = failwith "QuoteLang marker"
let currentScriptHandle () : NodeHandle = failwith "QuoteLang marker"
let readyState () : int64 = failwith "QuoteLang marker"
/// Returns an immutable UTF-8 buffer-chain handle for a page URL component.
/// Components: 1=href, 2=protocol, 3=host, 4=hostname, 5=port,
/// 6=pathname, 7=search, 8=hash, 9=origin.
let locationComponentChain (_part: int64) : int64 = failwith "QuoteLang marker"

let viewportWidth () : int64 = failwith "QuoteLang marker"
let viewportHeight () : int64 = failwith "QuoteLang marker"
let scrollTo (_xBits: int64) (_yBits: int64) : int64 = failwith "QuoteLang marker"
let scrollBy (_xBits: int64) (_yBits: int64) : int64 = failwith "QuoteLang marker"
/// The URL Standard parser (engine/WhatwgUrl.fs) on the managed side; consumes both chains.
/// Mode 0: `input` alone; 1: `input` against the URL `baseUrl`; 2: against the document's base
/// URL (`baseUrl` ignored). Returns a UTF-8 chain of the components href, protocol, username,
/// password, host, hostname, port, pathname, search, hash and origin, each followed by "\n",
/// or an empty chain when it does not parse.
let urlParse (_mode: int64) (_input: HostBuffer.Chain) (_baseUrl: HostBuffer.Chain) : int64 = failwith "QuoteLang marker"
/// The resolved-module-set entries of the module scripts the host resolved since the last call
/// (engine/ImportMap.fs serializeRecords): a UTF-8 chain of a JSON array.
let takeResolvedModules () : int64 = failwith "QuoteLang marker"
/// Consumes the supplied UTF-8 buffer chain for the media query string.
let matchMedia (_query: HostBuffer.Chain) : int64 = failwith "QuoteLang marker"
/// Consumes the supplied UTF-8 buffer chain for URL-bearing actions.
/// Modes: 1=assign, 2=replace, 3=reload.
let navigate (_mode: int64) (_url: HostBuffer.Chain) : int64 = failwith "QuoteLang marker"
/// Consumes the supplied UTF-8 buffer chain for push/replace URL-bearing actions.
/// Modes: 1=pushState, 2=replaceState, 3=go.
let history (_mode: int64) (_delta: int64) (_url: HostBuffer.Chain) : int64 = failwith "QuoteLang marker"

let createElement (_tag: HostBuffer.Chain) : NodeHandle = failwith "QuoteLang marker"
let createTextNode (_text: HostBuffer.Chain) : NodeHandle = failwith "QuoteLang marker"
let createComment (_text: HostBuffer.Chain) : NodeHandle = failwith "QuoteLang marker"
let createDocumentFragment () : NodeHandle = failwith "QuoteLang marker"
let createShadowRoot (_mode: HostBuffer.Chain) : NodeHandle = failwith "QuoteLang marker"
let getElementById (_id: HostBuffer.Chain) : NodeHandle = failwith "QuoteLang marker"
let querySelector (_root: NodeHandle) (_selector: HostBuffer.Chain) : NodeHandle = failwith "QuoteLang marker"
let querySelectorAllCount (_root: NodeHandle) (_selector: HostBuffer.Chain) : int64 = failwith "QuoteLang marker"
let querySelectorAllNth (_root: NodeHandle) (_selector: HostBuffer.Chain) (_index: int64) : NodeHandle = failwith "QuoteLang marker"
let getElementsByClassNameCount (_root: NodeHandle) (_className: HostBuffer.Chain) : int64 = failwith "QuoteLang marker"
let getElementsByClassNameNth (_root: NodeHandle) (_className: HostBuffer.Chain) (_index: int64) : NodeHandle = failwith "QuoteLang marker"
let getElementsByTagNameCount (_root: NodeHandle) (_tagName: HostBuffer.Chain) : int64 = failwith "QuoteLang marker"
let getElementsByTagNameNth (_root: NodeHandle) (_tagName: HostBuffer.Chain) (_index: int64) : NodeHandle = failwith "QuoteLang marker"
let childNodesCount (_node: NodeHandle) : int64 = failwith "QuoteLang marker"
let childNodesNth (_node: NodeHandle) (_index: int64) : NodeHandle = failwith "QuoteLang marker"
let childrenCount (_node: NodeHandle) : int64 = failwith "QuoteLang marker"
let childrenNth (_node: NodeHandle) (_index: int64) : NodeHandle = failwith "QuoteLang marker"
let tagNameChain (_node: NodeHandle) : int64 = failwith "QuoteLang marker"
let nodeNameChain (_node: NodeHandle) : int64 = failwith "QuoteLang marker"
let textContentChain (_node: NodeHandle) : int64 = failwith "QuoteLang marker"
let getAttributeChain (_node: NodeHandle) (_name: HostBuffer.Chain) : int64 = failwith "QuoteLang marker"
let hasAttribute (_node: NodeHandle) (_name: HostBuffer.Chain) : int64 = failwith "QuoteLang marker"
let attributeCount (_node: NodeHandle) : int64 = failwith "QuoteLang marker"
let attributeNameChain (_node: NodeHandle) (_index: int64) : int64 = failwith "QuoteLang marker"
let innerHtmlChain (_node: NodeHandle) : int64 = failwith "QuoteLang marker"
let outerHtmlChain (_node: NodeHandle) : int64 = failwith "QuoteLang marker"
let getStylePropertyChain (_node: NodeHandle) (_name: HostBuffer.Chain) : int64 = failwith "QuoteLang marker"
let getComputedStylePropertyChain (_node: NodeHandle) (_name: HostBuffer.Chain) : int64 = failwith "QuoteLang marker"
let hasClass (_node: NodeHandle) (_className: HostBuffer.Chain) : int64 = failwith "QuoteLang marker"
let addClass (_node: NodeHandle) (_className: HostBuffer.Chain) : int64 = failwith "QuoteLang marker"
let removeClass (_node: NodeHandle) (_className: HostBuffer.Chain) : int64 = failwith "QuoteLang marker"
let toggleClass (_node: NodeHandle) (_className: HostBuffer.Chain) : int64 = failwith "QuoteLang marker"

let appendChild (_parent: NodeHandle) (_child: NodeHandle) : int64 = failwith "QuoteLang marker"
let removeChild (_parent: NodeHandle) (_child: NodeHandle) : int64 = failwith "QuoteLang marker"
let insertBefore (_parent: NodeHandle) (_newChild: NodeHandle) (_refChild: NodeHandle) : int64 = failwith "QuoteLang marker"
let replaceChild (_parent: NodeHandle) (_newChild: NodeHandle) (_oldChild: NodeHandle) : int64 = failwith "QuoteLang marker"
let attachShadowRoot (_host: NodeHandle) (_shadowRoot: NodeHandle) : int64 = failwith "QuoteLang marker"
let cloneNode (_node: NodeHandle) (_deep: int64) : NodeHandle = failwith "QuoteLang marker"
let contains (_parent: NodeHandle) (_child: NodeHandle) : int64 = failwith "QuoteLang marker"
let parentNode (_node: NodeHandle) : NodeHandle = failwith "QuoteLang marker"
let firstChild (_node: NodeHandle) : NodeHandle = failwith "QuoteLang marker"
let lastChild (_node: NodeHandle) : NodeHandle = failwith "QuoteLang marker"
let nextSibling (_node: NodeHandle) : NodeHandle = failwith "QuoteLang marker"
let previousSibling (_node: NodeHandle) : NodeHandle = failwith "QuoteLang marker"
let nodeType (_node: NodeHandle) : int64 = failwith "QuoteLang marker"
let matches (_node: NodeHandle) (_selector: HostBuffer.Chain) : int64 = failwith "QuoteLang marker"

let setAttribute (_node: NodeHandle) (_name: HostBuffer.Chain) (_value: HostBuffer.Chain) : int64 = failwith "QuoteLang marker"
let removeAttribute (_node: NodeHandle) (_name: HostBuffer.Chain) : int64 = failwith "QuoteLang marker"

let setTextContent (_node: NodeHandle) (_text: HostBuffer.Chain) : int64 = failwith "QuoteLang marker"
let setInnerHtml (_node: NodeHandle) (_html: HostBuffer.Chain) : int64 = failwith "QuoteLang marker"
let insertAdjacentHtml (_node: NodeHandle) (_position: HostBuffer.Chain) (_html: HostBuffer.Chain) : int64 = failwith "QuoteLang marker"
let parseHtml (_html: HostBuffer.Chain) : NodeHandle = failwith "QuoteLang marker"
let setStyle (_node: NodeHandle) (_name: HostBuffer.Chain) (_value: HostBuffer.Chain) : int64 = failwith "QuoteLang marker"

let mediaMseCreate () : int64 = failwith "QuoteLang marker"
let mediaMseAttach (_node: NodeHandle) (_mseId: int64) : int64 = failwith "QuoteLang marker"
let mediaMseAppend (_mseId: int64) (_bytes: HostBuffer.Chain) : int64 = failwith "QuoteLang marker"
let mediaMseEnd (_mseId: int64) : int64 = failwith "QuoteLang marker"
let mediaLoadSrc (_node: NodeHandle) (_url: HostBuffer.Chain) : int64 = failwith "QuoteLang marker"
let mediaPlay (_node: NodeHandle) : int64 = failwith "QuoteLang marker"
let mediaPause (_node: NodeHandle) : int64 = failwith "QuoteLang marker"
