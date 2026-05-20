/// Opaque QuoteLang API for DOM host interaction.
///
/// QuoteLang owns the JS-visible DOM objects. Managed code only sees primitive
/// node handles and text-slot code units, and DOM mutations are emitted through
/// the native bridge ring.
module Js.QuoteLang.HostDom

[<Struct>]
type NodeHandle = private NodeHandle of int64

let nodeHandle (_id: int64) : NodeHandle = failwith "QuoteLang marker"
let id (_handle: NodeHandle) : int64 = failwith "QuoteLang marker"

let beginText (_slot: int64) : int64 = failwith "QuoteLang marker"
let writeTextCodeUnit (_slot: int64) (_codeUnit: int64) : int64 = failwith "QuoteLang marker"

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
/// Uses the supplied text slot for the media query string.
let matchMedia (_slot: int64) : int64 = failwith "QuoteLang marker"
/// Uses the supplied text slot for URL-bearing actions.
/// Modes: 1=assign, 2=replace, 3=reload.
let navigate (_mode: int64) (_slot: int64) : int64 = failwith "QuoteLang marker"
/// Uses the supplied text slot for push/replace URL-bearing actions.
/// Modes: 1=pushState, 2=replaceState, 3=go.
let history (_mode: int64) (_delta: int64) (_slot: int64) : int64 = failwith "QuoteLang marker"

let createElement (_slot: int64) : NodeHandle = failwith "QuoteLang marker"
let createTextNode (_slot: int64) : NodeHandle = failwith "QuoteLang marker"
let createComment (_slot: int64) : NodeHandle = failwith "QuoteLang marker"
let createDocumentFragment () : NodeHandle = failwith "QuoteLang marker"
let getElementById (_slot: int64) : NodeHandle = failwith "QuoteLang marker"
let querySelector (_root: NodeHandle) (_slot: int64) : NodeHandle = failwith "QuoteLang marker"
let querySelectorAllCount (_root: NodeHandle) (_slot: int64) : int64 = failwith "QuoteLang marker"
let querySelectorAllNth (_root: NodeHandle) (_slot: int64) (_index: int64) : NodeHandle = failwith "QuoteLang marker"
let getElementsByClassNameCount (_root: NodeHandle) (_slot: int64) : int64 = failwith "QuoteLang marker"
let getElementsByClassNameNth (_root: NodeHandle) (_slot: int64) (_index: int64) : NodeHandle = failwith "QuoteLang marker"
let getElementsByTagNameCount (_root: NodeHandle) (_slot: int64) : int64 = failwith "QuoteLang marker"
let getElementsByTagNameNth (_root: NodeHandle) (_slot: int64) (_index: int64) : NodeHandle = failwith "QuoteLang marker"
let childNodesCount (_node: NodeHandle) : int64 = failwith "QuoteLang marker"
let childNodesNth (_node: NodeHandle) (_index: int64) : NodeHandle = failwith "QuoteLang marker"
let childrenCount (_node: NodeHandle) : int64 = failwith "QuoteLang marker"
let childrenNth (_node: NodeHandle) (_index: int64) : NodeHandle = failwith "QuoteLang marker"
let tagNameChain (_node: NodeHandle) : int64 = failwith "QuoteLang marker"
let nodeNameChain (_node: NodeHandle) : int64 = failwith "QuoteLang marker"
let textContentChain (_node: NodeHandle) : int64 = failwith "QuoteLang marker"
let getAttributeChain (_node: NodeHandle) (_slot: int64) : int64 = failwith "QuoteLang marker"
let hasAttribute (_node: NodeHandle) (_slot: int64) : int64 = failwith "QuoteLang marker"
let attributeCount (_node: NodeHandle) : int64 = failwith "QuoteLang marker"
let attributeNameChain (_node: NodeHandle) (_index: int64) : int64 = failwith "QuoteLang marker"
let innerHtmlChain (_node: NodeHandle) : int64 = failwith "QuoteLang marker"
let outerHtmlChain (_node: NodeHandle) : int64 = failwith "QuoteLang marker"
let getStylePropertyChain (_node: NodeHandle) (_slot: int64) : int64 = failwith "QuoteLang marker"
let hasClass (_node: NodeHandle) (_slot: int64) : int64 = failwith "QuoteLang marker"
let addClass (_node: NodeHandle) (_slot: int64) : int64 = failwith "QuoteLang marker"
let removeClass (_node: NodeHandle) (_slot: int64) : int64 = failwith "QuoteLang marker"
let toggleClass (_node: NodeHandle) (_slot: int64) : int64 = failwith "QuoteLang marker"

let appendChild (_parent: NodeHandle) (_child: NodeHandle) : int64 = failwith "QuoteLang marker"
let removeChild (_parent: NodeHandle) (_child: NodeHandle) : int64 = failwith "QuoteLang marker"
let insertBefore (_parent: NodeHandle) (_newChild: NodeHandle) (_refChild: NodeHandle) : int64 = failwith "QuoteLang marker"
let replaceChild (_parent: NodeHandle) (_newChild: NodeHandle) (_oldChild: NodeHandle) : int64 = failwith "QuoteLang marker"
let cloneNode (_node: NodeHandle) (_deep: int64) : NodeHandle = failwith "QuoteLang marker"
let contains (_parent: NodeHandle) (_child: NodeHandle) : int64 = failwith "QuoteLang marker"
let parentNode (_node: NodeHandle) : NodeHandle = failwith "QuoteLang marker"
let firstChild (_node: NodeHandle) : NodeHandle = failwith "QuoteLang marker"
let lastChild (_node: NodeHandle) : NodeHandle = failwith "QuoteLang marker"
let nextSibling (_node: NodeHandle) : NodeHandle = failwith "QuoteLang marker"
let previousSibling (_node: NodeHandle) : NodeHandle = failwith "QuoteLang marker"
let nodeType (_node: NodeHandle) : int64 = failwith "QuoteLang marker"
let matches (_node: NodeHandle) (_slot: int64) : int64 = failwith "QuoteLang marker"

/// Uses text slot 1 for the attribute name and text slot 2 for the value.
let setAttribute (_node: NodeHandle) : int64 = failwith "QuoteLang marker"
let removeAttribute (_node: NodeHandle) (_slot: int64) : int64 = failwith "QuoteLang marker"

let setTextContent (_node: NodeHandle) (_slot: int64) : int64 = failwith "QuoteLang marker"
let setInnerHtml (_node: NodeHandle) (_slot: int64) : int64 = failwith "QuoteLang marker"
let insertAdjacentHtml (_node: NodeHandle) (_positionSlot: int64) (_htmlSlot: int64) : int64 = failwith "QuoteLang marker"
let parseHtml (_slot: int64) : NodeHandle = failwith "QuoteLang marker"
/// Uses text slot 1 for the CSS property name and text slot 2 for the value.
let setStyle (_node: NodeHandle) : int64 = failwith "QuoteLang marker"
