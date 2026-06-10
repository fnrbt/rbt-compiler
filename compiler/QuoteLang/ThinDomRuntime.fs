/// Thin DOM shell (P1 probe surface).
///
/// GC-mode QuoteLang that installs a handful of global functions which enqueue
/// mutation commands into the shared command ring via DomRing.* markers (native,
/// no managed crossing) and reference nodes by raw JS-minted ids. This proves the
/// JS -> ring -> managed-applier pipe end to end. The full document/Element
/// wrapper surface (identity, prototypes) lands on top of these in a later step.
///
/// Installed only under the thin-DOM flag; the managed applier is
/// Browser.DomCommandRing and the shared layout is Js.QuoteLang.DomRingLayout.
/// See docs/DOM-BATCHED-BOUNDARY-DESIGN.md.
module Js.QuoteLang.ThinDomRuntime

open Microsoft.FSharp.Quotations
module JsHeap = Js.QuoteLang.JsHeap
module JsObjectDef = Js.QuoteLang.JsObjectDef
module JsClass = Js.QuoteLang.JsClass
module HostBuffer = Js.QuoteLang.HostBuffer
module HostDom = Js.QuoteLang.HostDom
module DomRing = Js.QuoteLang.DomRing
module Layout = Js.QuoteLang.DomRingLayout

type ThinDocumentBrand = ThinDocumentBrand
type ThinElementBrand = ThinElementBrand
type ThinEventTargetBrand = ThinEventTargetBrand
type ThinNodeBrand = ThinNodeBrand
type ThinHTMLElementBrand = ThinHTMLElementBrand
type ThinTextBrand = ThinTextBrand

/// Thin DOM surface: `document` + element wrappers whose methods enqueue into
/// the command ring (native, zero-crossing) or delegate sync reads to managed
/// handlers that flush first. Wrappers carry their registry id in
/// HiddenSlot.domNodeId; an id-indexed cache keeps `el === el` stable.
let thinDomGlobalsQuotation : Expr<JsHeap.Value> = <@
    let isObjectLike (value: JsHeap.Value) =
        let kind = JsHeap.kind value
        kind = JsHeap.ValueKind.object || kind = JsHeap.ValueKind.array || kind = JsHeap.ValueKind.function_

    let isFunction (value: JsHeap.Value) =
        JsHeap.kind value = JsHeap.ValueKind.function_

    // Coerce to string and copy into a fresh shared-buffer chain (consumed managed-side).
    let textChainId (value: JsHeap.Value) =
        let s = JsHeap.toString value
        let builder = HostBuffer.beginBuilder()
        let len = JsHeap.stringLength s
        let mutable i = 0L
        while i < len do
            HostBuffer.writeBuilderCodeUnit builder (JsHeap.stringCharCodeAt s i) |> ignore
            i <- i + 1L
        HostBuffer.id (HostBuffer.commitBuilder builder)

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

    // --- prototype chain: EventTarget <- Node <- Element <- HTMLElement, and
    //     Text under Node. Real JsClass ctors so polyfills can patch the protos
    //     (ShadyDOM/web-animations do prototype surgery) and instanceof works.
    let thinEventTargetCtor (thisArg: JsHeap.Value) = thisArg
    let thinNodeCtor (thisArg: JsHeap.Value) = thisArg
    let thinElementCtor (thisArg: JsHeap.Value) = thisArg
    let thinHtmlElementCtor (thisArg: JsHeap.Value) = thisArg
    let thinTextCtor (thisArg: JsHeap.Value) = thisArg

    let objectCtorGlobal = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "Object")
    let objectPrototype = JsHeap.get objectCtorGlobal (JsHeap.nameLiteral "prototype")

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
    let elementClass =
        JsClass.defineClass<ThinElementBrand, _> (JsHeap.nameLiteral "Element") thinElementCtor nodeProtoValue
    let elementProtoChainValue = elementClass |> JsClass.classPrototype |> JsClass.prototypeValue
    let htmlElementClass =
        JsClass.defineClass<ThinHTMLElementBrand, _> (JsHeap.nameLiteral "HTMLElement") thinHtmlElementCtor elementProtoChainValue
    let htmlElementProtoValue = htmlElementClass |> JsClass.classPrototype |> JsClass.prototypeValue
    let textClass =
        JsClass.defineClass<ThinTextBrand, _> (JsHeap.nameLiteral "Text") thinTextCtor nodeProtoValue
    let textProtoValue = textClass |> JsClass.classPrototype |> JsClass.prototypeValue

    // Wrapping protos: element wrappers sit at the chain head; text under Node.
    // (Binding names kept from the flat-proto era to keep wrap sites unchanged.)
    let elementProto = htmlElementProtoValue
    let textProto = textProtoValue

    // --- node mutation methods (enqueue-only; no crossing) ---
    let elementAppendChild (thisArg: JsHeap.Value) (child: JsHeap.Value) =
        DomRing.push3 Layout.OP_APPEND_CHILD (idOf thisArg) (idOf child) |> ignore
        child

    let elementInsertBefore (thisArg: JsHeap.Value) (newChild: JsHeap.Value) (refChild: JsHeap.Value) =
        DomRing.push4 Layout.OP_INSERT_BEFORE (idOf thisArg) (idOf newChild) (idOf refChild) |> ignore
        newChild

    let elementRemove (thisArg: JsHeap.Value) =
        DomRing.push2 Layout.OP_REMOVE (idOf thisArg) |> ignore
        JsHeap.undefined ()

    let elementSetAttribute (thisArg: JsHeap.Value) (name: JsHeap.Value) (value: JsHeap.Value) =
        DomRing.push4 Layout.OP_SET_ATTR (idOf thisArg) (textChainId name) (textChainId value) |> ignore
        JsHeap.undefined ()

    let elementRemoveAttribute (thisArg: JsHeap.Value) (name: JsHeap.Value) =
        DomRing.push3 Layout.OP_REMOVE_ATTR (idOf thisArg) (textChainId name) |> ignore
        JsHeap.undefined ()

    // --- events: reuse the legacy EventTarget machinery on thin wrappers ---
    // The legacy addEventListener/removeEventListener/dispatchEvent closures are
    // target-agnostic (pure hidden-slot ops on `this`), so we delegate to the
    // function VALUES the legacy install published on window. Listener-holding
    // wrappers are PINNED (strong map id->wrapper) so the registration survives
    // even when page code drops its references — matching DOM semantics.
    let globalObjEarly = JsHeap.globalThis ()
    let legacyAddEventListener = JsHeap.get globalObjEarly (JsHeap.nameLiteral "addEventListener")
    let legacyRemoveEventListener = JsHeap.get globalObjEarly (JsHeap.nameLiteral "removeEventListener")
    let legacyDispatchEvent = JsHeap.get globalObjEarly (JsHeap.nameLiteral "dispatchEvent")
    let listenerPins = JsHeap.newObject ()
    // Legacy document.createElement, captured for MEDIA elements: the media
    // pipeline (src/MSE/play) lives on legacy wrappers via hostHandle.
    let legacyDocumentEarly = JsHeap.get globalObjEarly (JsHeap.nameLiteral "document")
    let legacyCreateElement = JsHeap.get legacyDocumentEarly (JsHeap.nameLiteral "createElement")

    let thinAddEventListener (thisArg: JsHeap.Value) (eventType: JsHeap.Value) (listener: JsHeap.Value) (options: JsHeap.Value) =
        JsHeap.setByValue listenerPins (JsHeap.int (idOf thisArg)) thisArg |> ignore
        JsHeap.call3 legacyAddEventListener thisArg eventType listener options

    let thinRemoveEventListener (thisArg: JsHeap.Value) (eventType: JsHeap.Value) (listener: JsHeap.Value) (options: JsHeap.Value) =
        JsHeap.call3 legacyRemoveEventListener thisArg eventType listener options

    let thinDispatchEvent (thisArg: JsHeap.Value) (eventObj: JsHeap.Value) =
        JsHeap.call1 legacyDispatchEvent thisArg eventObj

    // Ring-event target resolution: replace the legacy nodeForHandle callback so
    // event targets materialize as THIN wrappers (weak-cache identity included).
    let thinNodeForHandle (_thisArg: JsHeap.Value) (handleNum: JsHeap.Value) =
        wrapId elementProto (DomRing.handleToId (JsHeap.intValue handleNum))

    // --- read delegates + text accessors (second pass so the closures can
    //     reference the now-bound prototypes) ---
    let getAttributeMethod (thisArg: JsHeap.Value) (name: JsHeap.Value) =
        let chain = DomRing.getAttribute (idOf thisArg) (textChainId name)
        if chain <= 0L then JsHeap.null_() else textFromChain chain

    let textContentGetter (thisArg: JsHeap.Value) =
        textFromChain (DomRing.textContent (idOf thisArg))

    let textContentSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        DomRing.push3 Layout.OP_SET_TEXT (idOf thisArg) (textChainId value) |> ignore
        JsHeap.undefined ()

    let parentNodeGetter (thisArg: JsHeap.Value) =
        wrapId elementProto (DomRing.parent (idOf thisArg))

    // childAt packs (kind <<< 32) ||| id; text/comment children get textProto.
    let wrapPacked (packed: int64) =
        if packed <= 0L then JsHeap.null_()
        else
            let kind = packed >>> 32
            let id = packed &&& 0xFFFFFFFFL
            if kind = 1L then wrapId elementProto id else wrapId textProto id

    let childNodesGetter (thisArg: JsHeap.Value) =
        let nodeId = idOf thisArg
        let n = DomRing.childCount nodeId
        let arr = JsHeap.newArray n
        let mutable i = 0L
        while i < n do
            JsHeap.arraySet arr i (wrapPacked (DomRing.childAt nodeId i)) |> ignore
            i <- i + 1L
        arr

    // Scoped queries (this = root). Multi-result queries park the list managed-
    // side (count) and read ids back (nth); results are elements.
    let elementQuerySelector (thisArg: JsHeap.Value) (selector: JsHeap.Value) =
        wrapId elementProto (DomRing.queryScoped (idOf thisArg) (textChainId selector))

    let queryAllToArray (nodeId: int64) (mode: int64) (arg: JsHeap.Value) =
        let n = DomRing.queryAllCount nodeId mode (textChainId arg)
        let arr = JsHeap.newArray n
        let mutable i = 0L
        while i < n do
            JsHeap.arraySet arr i (wrapId elementProto (DomRing.queryAllNth i)) |> ignore
            i <- i + 1L
        arr

    let elementQuerySelectorAll (thisArg: JsHeap.Value) (selector: JsHeap.Value) =
        queryAllToArray (idOf thisArg) 0L selector

    let elementGetElementsByTagName (thisArg: JsHeap.Value) (tag: JsHeap.Value) =
        queryAllToArray (idOf thisArg) 1L tag

    let elementGetElementsByClassName (thisArg: JsHeap.Value) (cls: JsHeap.Value) =
        queryAllToArray (idOf thisArg) 2L cls

    // innerHTML: get serializes managed-side; set parses + rebuilds the subtree
    // managed-side (a sync crossing, so ring ordering is preserved by the flush).
    let innerHtmlGetter (thisArg: JsHeap.Value) =
        textFromChain (DomRing.innerHtmlGet (idOf thisArg))

    let innerHtmlSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        DomRing.innerHtmlSet (idOf thisArg) (textChainId value) |> ignore
        JsHeap.undefined ()

    // id / className string accessors ("" when absent, per spec).
    let idGetter (thisArg: JsHeap.Value) =
        textFromChain (DomRing.getAttribute (idOf thisArg) (textChainId (JsHeap.stringLiteral "id")))
    let idSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        DomRing.push4 Layout.OP_SET_ATTR (idOf thisArg) (textChainId (JsHeap.stringLiteral "id")) (textChainId value) |> ignore
        JsHeap.undefined ()
    let classNameGetter (thisArg: JsHeap.Value) =
        textFromChain (DomRing.getAttribute (idOf thisArg) (textChainId (JsHeap.stringLiteral "class")))
    let classNameSetter (thisArg: JsHeap.Value) (value: JsHeap.Value) =
        DomRing.push4 Layout.OP_SET_ATTR (idOf thisArg) (textChainId (JsHeap.stringLiteral "class")) (textChainId value) |> ignore
        JsHeap.undefined ()

    // classList: a small object carrying the owner id in its own domNodeId slot;
    // add/remove enqueue (no crossing), contains/toggle are sync crossings.
    let classListAdd (thisArg: JsHeap.Value) (cls: JsHeap.Value) =
        DomRing.push3 Layout.OP_ADD_CLASS (idOf thisArg) (textChainId cls) |> ignore
        JsHeap.undefined ()
    let classListRemove (thisArg: JsHeap.Value) (cls: JsHeap.Value) =
        DomRing.push3 Layout.OP_REMOVE_CLASS (idOf thisArg) (textChainId cls) |> ignore
        JsHeap.undefined ()
    let classListContains (thisArg: JsHeap.Value) (cls: JsHeap.Value) =
        JsHeap.bool (DomRing.hasClass (idOf thisArg) (textChainId cls) <> 0L)
    let classListToggle (thisArg: JsHeap.Value) (cls: JsHeap.Value) =
        JsHeap.bool (DomRing.toggleClass (idOf thisArg) (textChainId cls) <> 0L)

    let classListProto =
        JsObjectDef.ofValue<ThinElementBrand> (JsHeap.newObject())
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
            JsHeap.hiddenSet cl JsHeap.HiddenSlot.domNodeId (JsHeap.int (idOf thisArg)) |> ignore
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.classListOwner cl |> ignore
            cl

    // style: a proxy whose target carries the owner id; set enqueues
    // OP_SET_STYLE (the applier kebab-normalizes), get is a sync crossing.
    let thinStyleGet (_thisArg: JsHeap.Value) (target: JsHeap.Value) (prop: JsHeap.Value) (_receiver: JsHeap.Value) =
        if JsHeap.kind prop = JsHeap.ValueKind.string then
            textFromChain (DomRing.styleGet (idOf target) (textChainId prop))
        else
            JsHeap.getByValue target prop

    let thinStyleSet (_thisArg: JsHeap.Value) (target: JsHeap.Value) (prop: JsHeap.Value) (value: JsHeap.Value) (_receiver: JsHeap.Value) =
        if JsHeap.kind prop = JsHeap.ValueKind.string then
            DomRing.push4 Layout.OP_SET_STYLE (idOf target) (textChainId prop) (textChainId value) |> ignore
        else
            JsHeap.setByValue target prop value |> ignore
        JsHeap.bool true

    let thinStyleHas (_thisArg: JsHeap.Value) (_target: JsHeap.Value) (_prop: JsHeap.Value) =
        JsHeap.bool true

    // Cached per-wrapper in the styleOwner slot (legacy-numbered, surface-disjoint).
    let styleGetter (thisArg: JsHeap.Value) =
        let existing = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.styleOwner
        if isObjectLike existing then existing
        else
            let target = JsHeap.newObject ()
            JsHeap.hiddenSet target JsHeap.HiddenSlot.domNodeId (JsHeap.int (idOf thisArg)) |> ignore
            let proxy =
                JsHeap.proxyCreate
                    target
                    (JsHeap.newObject ())
                    (JsHeap.functionValue thinStyleGet (JsHeap.nameLiteral "ThinStyle.[[Get]]"))
                    (JsHeap.functionValue thinStyleSet (JsHeap.nameLiteral "ThinStyle.[[Set]]"))
                    (JsHeap.functionValue thinStyleHas (JsHeap.nameLiteral "ThinStyle.[[Has]]"))
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.styleOwner proxy |> ignore
            proxy

    // Node basics.
    let nodeTypeGetter (thisArg: JsHeap.Value) =
        JsHeap.int (DomRing.nodeKind (idOf thisArg))

    let tagNameGetter (thisArg: JsHeap.Value) =
        textFromChain (DomRing.tagName (idOf thisArg))

    let firstChildGetter (thisArg: JsHeap.Value) =
        wrapPacked (DomRing.childAt (idOf thisArg) 0L)

    let lastChildGetter (thisArg: JsHeap.Value) =
        let nodeId = idOf thisArg
        let n = DomRing.childCount nodeId
        if n > 0L then wrapPacked (DomRing.childAt nodeId (n - 1L)) else JsHeap.null_()

    let nextSiblingGetter (thisArg: JsHeap.Value) =
        wrapPacked (DomRing.nextSibling (idOf thisArg))

    let previousSiblingGetter (thisArg: JsHeap.Value) =
        wrapPacked (DomRing.prevSibling (idOf thisArg))

    let elementRemoveChild (_thisArg: JsHeap.Value) (child: JsHeap.Value) =
        DomRing.push2 Layout.OP_REMOVE (idOf child) |> ignore
        child

    let elementReplaceChild (thisArg: JsHeap.Value) (newChild: JsHeap.Value) (oldChild: JsHeap.Value) =
        DomRing.push4 Layout.OP_INSERT_BEFORE (idOf thisArg) (idOf newChild) (idOf oldChild) |> ignore
        DomRing.push2 Layout.OP_REMOVE (idOf oldChild) |> ignore
        oldChild

    let elementHasAttribute (thisArg: JsHeap.Value) (name: JsHeap.Value) =
        JsHeap.bool (DomRing.hasAttribute (idOf thisArg) (textChainId name) <> 0L)

    let nodeContains (thisArg: JsHeap.Value) (other: JsHeap.Value) =
        JsHeap.bool (DomRing.containsNode (idOf thisArg) (idOf other) <> 0L)

    let isConnectedGetter (thisArg: JsHeap.Value) =
        JsHeap.bool (DomRing.isConnected (idOf thisArg) <> 0L)

    let nodeCloneNode (thisArg: JsHeap.Value) (deep: JsHeap.Value) =
        let deepI =
            let k = JsHeap.kind deep
            if k = JsHeap.ValueKind.true_ then 1L
            elif k = JsHeap.ValueKind.number && JsHeap.intValue deep <> 0L then 1L
            else 0L
        wrapPacked (DomRing.cloneNode (idOf thisArg) deepI)

    // template.content: fragment owned managed-side (children move on access).
    let templateContentGetter (thisArg: JsHeap.Value) =
        let fragId = DomRing.templateContent (idOf thisArg)
        if fragId > 0L then wrapId elementProto fragId else JsHeap.undefined ()

    let documentImportNode (_thisArg: JsHeap.Value) (node: JsHeap.Value) (deep: JsHeap.Value) =
        let deepI =
            let k = JsHeap.kind deep
            if k = JsHeap.ValueKind.true_ then 1L
            elif k = JsHeap.ValueKind.number && JsHeap.intValue deep <> 0L then 1L
            else 0L
        wrapPacked (DomRing.cloneNode (idOf node) deepI)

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
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "isConnected") (JsHeap.functionValue isConnectedGetter (JsHeap.nameLiteral "Node.isConnected.get")) true true
    |> JsObjectDef.value
    |> ignore

    JsObjectDef.ofValue<ThinElementBrand> elementProtoChainValue
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "setAttribute") (JsHeap.nameLiteral "Element.setAttribute") elementSetAttribute
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "removeAttribute") (JsHeap.nameLiteral "Element.removeAttribute") elementRemoveAttribute
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getAttribute") (JsHeap.nameLiteral "Element.getAttribute") getAttributeMethod
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "hasAttribute") (JsHeap.nameLiteral "Element.hasAttribute") elementHasAttribute
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "remove") (JsHeap.nameLiteral "Element.remove") elementRemove
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "querySelector") (JsHeap.nameLiteral "Element.querySelector") elementQuerySelector
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "querySelectorAll") (JsHeap.nameLiteral "Element.querySelectorAll") elementQuerySelectorAll
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getElementsByTagName") (JsHeap.nameLiteral "Element.getElementsByTagName") elementGetElementsByTagName
    |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "getElementsByClassName") (JsHeap.nameLiteral "Element.getElementsByClassName") elementGetElementsByClassName
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "innerHTML")
        (JsHeap.functionValue innerHtmlGetter (JsHeap.nameLiteral "Element.innerHTML.get"))
        (JsHeap.functionValue innerHtmlSetter (JsHeap.nameLiteral "Element.innerHTML.set"))
        true true
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "id")
        (JsHeap.functionValue idGetter (JsHeap.nameLiteral "Element.id.get"))
        (JsHeap.functionValue idSetter (JsHeap.nameLiteral "Element.id.set"))
        true true
    |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "className")
        (JsHeap.functionValue classNameGetter (JsHeap.nameLiteral "Element.className.get"))
        (JsHeap.functionValue classNameSetter (JsHeap.nameLiteral "Element.className.set"))
        true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "classList") (JsHeap.functionValue classListGetter (JsHeap.nameLiteral "Element.classList.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "tagName") (JsHeap.functionValue tagNameGetter (JsHeap.nameLiteral "Element.tagName.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "content") (JsHeap.functionValue templateContentGetter (JsHeap.nameLiteral "HTMLTemplateElement.content.get")) true true
    |> JsObjectDef.value
    |> ignore

    // Minimal canvas 2d-context STUB: enough for feature/parsing probes (the
    // web-animations color parser does fillStyle round-trips + getImageData at
    // LOAD). Drawing is a no-op and getImageData returns transparent black, so
    // canvas-driven color parsing degrades instead of throwing. Real canvas
    // wiring (browser_canvas_* primitives) is a later chunk.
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

    let documentCreateElement (_thisArg: JsHeap.Value) (tag: JsHeap.Value) =
        // video=118 105 100 101 111, audio=97 117 100 105 111 (lowercase codes)
        let isMedia =
            strEqualsLower5 tag 118L 105L 100L 101L 111L
            || strEqualsLower5 tag 97L 117L 100L 105L 111L
        if isMedia && isFunction legacyCreateElement then
            // Media elements need the legacy wrapper surface (src/MSE/play via
            // hostHandle); idOf interop lets thin methods accept them.
            JsHeap.call1 legacyCreateElement legacyDocumentEarly tag
        else
            wrapId elementProto (DomRing.create Layout.OP_CREATE_ELEMENT (textChainId tag))

    let documentCreateTextNode (_thisArg: JsHeap.Value) (text: JsHeap.Value) =
        wrapId textProto (DomRing.create Layout.OP_CREATE_TEXT (textChainId text))

    let documentGetElementById (_thisArg: JsHeap.Value) (idStr: JsHeap.Value) =
        wrapId elementProto (DomRing.getElementById (textChainId idStr))

    let documentQuerySelector (_thisArg: JsHeap.Value) (selector: JsHeap.Value) =
        wrapId elementProto (DomRing.querySelector (textChainId selector))

    // Header slots 4/5/6 = body/documentElement/head ids; seeded by the managed install.
    let documentBodyGetter (_thisArg: JsHeap.Value) =
        wrapId elementProto (DomRing.read 4L)

    let documentElementGetter (_thisArg: JsHeap.Value) =
        wrapId elementProto (DomRing.read 5L)

    let documentHeadGetter (_thisArg: JsHeap.Value) =
        wrapId elementProto (DomRing.read 6L)

    let documentCreateDocumentFragment (_thisArg: JsHeap.Value) =
        wrapId elementProto (DomRing.create Layout.OP_CREATE_FRAGMENT 0L)

    let documentQuerySelectorAll (_thisArg: JsHeap.Value) (selector: JsHeap.Value) =
        queryAllToArray (DomRing.read 5L) 0L selector

    let documentGetElementsByTagName (_thisArg: JsHeap.Value) (tag: JsHeap.Value) =
        queryAllToArray (DomRing.read 5L) 1L tag

    let documentGetElementsByClassName (_thisArg: JsHeap.Value) (cls: JsHeap.Value) =
        queryAllToArray (DomRing.read 5L) 2L cls

    let documentCreateComment (_thisArg: JsHeap.Value) (text: JsHeap.Value) =
        wrapId textProto (DomRing.create Layout.OP_CREATE_COMMENT (textChainId text))

    // Namespace ignored: the managed model is HTML-only.
    let documentCreateElementNS (_thisArg: JsHeap.Value) (_ns: JsHeap.Value) (tag: JsHeap.Value) =
        wrapId elementProto (DomRing.create Layout.OP_CREATE_ELEMENT (textChainId tag))

    let documentReadyStateGetter (_thisArg: JsHeap.Value) =
        let state = HostDom.readyState ()
        if state <= 0L then JsHeap.stringLiteral "loading"
        elif state = 1L then JsHeap.stringLiteral "interactive"
        else JsHeap.stringLiteral "complete"

    let documentCurrentScriptGetter (_thisArg: JsHeap.Value) =
        wrapId elementProto (DomRing.handleToId (HostDom.id (HostDom.currentScriptHandle ())))

    // Cookie: enough surface for feature checks (string ops never throw).
    let documentCookieGetter (_thisArg: JsHeap.Value) = JsHeap.stringLiteral ""
    let documentCookieSetter (_thisArg: JsHeap.Value) (_value: JsHeap.Value) = JsHeap.undefined ()

    // document.implementation: createHTMLDocument returns an "inert document" —
    // its creates enqueue normally but the nodes stay detached, which is exactly
    // inert semantics (ShadyDOM parses template content through one of these).
    let implementationCreateHTMLDocument (_thisArg: JsHeap.Value) (_title: JsHeap.Value) =
        JsObjectDef.ofValue<ThinDocumentBrand> (JsHeap.newObject ())
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "createElement") (JsHeap.nameLiteral "InertDocument.createElement") documentCreateElement
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "createElementNS") (JsHeap.nameLiteral "InertDocument.createElementNS") documentCreateElementNS
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "createTextNode") (JsHeap.nameLiteral "InertDocument.createTextNode") documentCreateTextNode
        |> JsObjectDef.defineData (JsHeap.nameLiteral "namespaceURI") (JsHeap.stringLiteral "http://www.w3.org/1999/xhtml")
        |> JsObjectDef.value

    let implementationObj =
        JsObjectDef.ofValue<ThinDocumentBrand> (JsHeap.newObject ())
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "createHTMLDocument") (JsHeap.nameLiteral "DOMImplementation.createHTMLDocument") implementationCreateHTMLDocument
        |> JsObjectDef.value

    // document.contains(node) = is the node attached to this document's tree.
    let documentContains (_thisArg: JsHeap.Value) (node: JsHeap.Value) =
        JsHeap.bool (DomRing.isConnected (idOf node) <> 0L)

    // Listeners live on the THIN document itself: both the bubble path
    // (documentEventTarget() resolves through the global, which the thin
    // install replaces) and lifecycle dispatch reach this object.
    let documentAddEventListener (thisArg: JsHeap.Value) (eventType: JsHeap.Value) (listener: JsHeap.Value) (options: JsHeap.Value) =
        JsHeap.call3 legacyAddEventListener thisArg eventType listener options

    let documentRemoveEventListener (thisArg: JsHeap.Value) (eventType: JsHeap.Value) (listener: JsHeap.Value) (options: JsHeap.Value) =
        JsHeap.call3 legacyRemoveEventListener thisArg eventType listener options

    let documentDispatchEvent (thisArg: JsHeap.Value) (eventObj: JsHeap.Value) =
        JsHeap.call1 legacyDispatchEvent thisArg eventObj

    let documentObj =
        JsObjectDef.ofValue<ThinDocumentBrand> (JsHeap.newObject())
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
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "readyState") (JsHeap.functionValue documentReadyStateGetter (JsHeap.nameLiteral "Document.readyState.get")) true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "currentScript") (JsHeap.functionValue documentCurrentScriptGetter (JsHeap.nameLiteral "Document.currentScript.get")) true true
        |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "cookie")
            (JsHeap.functionValue documentCookieGetter (JsHeap.nameLiteral "Document.cookie.get"))
            (JsHeap.functionValue documentCookieSetter (JsHeap.nameLiteral "Document.cookie.set"))
            true true
        |> JsObjectDef.defineData (JsHeap.nameLiteral "implementation") implementationObj
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "documentElement") (JsHeap.functionValue documentElementGetter (JsHeap.nameLiteral "Document.documentElement.get")) true true
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "head") (JsHeap.functionValue documentHeadGetter (JsHeap.nameLiteral "Document.head.get")) true true
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "addEventListener") (JsHeap.nameLiteral "Document.addEventListener") documentAddEventListener
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "removeEventListener") (JsHeap.nameLiteral "Document.removeEventListener") documentRemoveEventListener
        |> JsObjectDef.defineNamedMethod (JsHeap.nameLiteral "dispatchEvent") (JsHeap.nameLiteral "Document.dispatchEvent") documentDispatchEvent
        |> JsObjectDef.defineGetter (JsHeap.nameLiteral "body") (JsHeap.functionValue documentBodyGetter (JsHeap.nameLiteral "Document.body.get")) true true
        |> JsObjectDef.value

    // Parent-resolver hook for the event dispatch path (see parentEventTargetOf
    // in the legacy runtime): called as fn(target) -> parent wrapper or null.
    let thinParentOf (_thisArg: JsHeap.Value) (node: JsHeap.Value) =
        wrapId elementProto (DomRing.parent (idOf node))
    JsHeap.hiddenSet documentObj JsHeap.HiddenSlot.domThinParentFn
        (JsHeap.functionValue thinParentOf (JsHeap.nameLiteral "ThinDom.parentOf"))
    |> ignore

    // Registry id -> HandleTable handle, callable from any legacy context (the
    // thin-aware handleOf uses this; managed primitives can't lower there).
    let thinIdToHandle (_thisArg: JsHeap.Value) (idVal: JsHeap.Value) =
        JsHeap.int (DomRing.idToHandle (JsHeap.intValue idVal))
    JsHeap.hiddenSet documentObj JsHeap.HiddenSlot.domThinIdToHandleFn
        (JsHeap.functionValue thinIdToHandle (JsHeap.nameLiteral "ThinDom.idToHandle"))
    |> ignore

    // --- TreeWalker (the navigator subset ShadyDOM uses: assignable
    //     currentNode + parentNode/firstChild/lastChild/next/previousSibling,
    //     with SHOW_ELEMENT filtering). The document (id 0) sits above
    //     documentElement in the traversal. ---
    let walkerShowAll (thisArg: JsHeap.Value) =
        JsHeap.intValue (JsHeap.get thisArg (JsHeap.nameLiteral "whatToShow")) <> 1L

    let walkerCurrent (thisArg: JsHeap.Value) =
        JsHeap.get thisArg (JsHeap.nameLiteral "currentNode")

    let walkerMove (thisArg: JsHeap.Value) (result: JsHeap.Value) =
        if isObjectLike result then
            JsHeap.set thisArg (JsHeap.nameLiteral "currentNode") result |> ignore
            result
        else
            JsHeap.null_()

    let treeWalkerParentNode (thisArg: JsHeap.Value) =
        let curId = idOf (walkerCurrent thisArg)
        if curId <= 0L then JsHeap.null_()
        else
            let pid = DomRing.parent curId
            if pid > 0L then walkerMove thisArg (wrapId elementProto pid)
            elif curId = DomRing.read 5L then walkerMove thisArg documentObj
            else JsHeap.null_()

    let treeWalkerFirstChild (thisArg: JsHeap.Value) =
        let curId = idOf (walkerCurrent thisArg)
        if curId <= 0L then
            walkerMove thisArg (wrapId elementProto (DomRing.read 5L))
        else
            let showAll = walkerShowAll thisArg
            let n = DomRing.childCount curId
            let mutable i = 0L
            let mutable res = JsHeap.null_()
            while i < n && not (isObjectLike res) do
                let packed = DomRing.childAt curId i
                if packed > 0L && (showAll || (packed >>> 32) = 1L) then
                    res <- wrapPacked packed
                i <- i + 1L
            walkerMove thisArg res

    let treeWalkerLastChild (thisArg: JsHeap.Value) =
        let curId = idOf (walkerCurrent thisArg)
        if curId <= 0L then
            walkerMove thisArg (wrapId elementProto (DomRing.read 5L))
        else
            let showAll = walkerShowAll thisArg
            let mutable i = DomRing.childCount curId - 1L
            let mutable res = JsHeap.null_()
            while i >= 0L && not (isObjectLike res) do
                let packed = DomRing.childAt curId i
                if packed > 0L && (showAll || (packed >>> 32) = 1L) then
                    res <- wrapPacked packed
                i <- i - 1L
            walkerMove thisArg res

    let treeWalkerNextSibling (thisArg: JsHeap.Value) =
        let showAll = walkerShowAll thisArg
        let mutable nodeId = idOf (walkerCurrent thisArg)
        let mutable res = JsHeap.null_()
        let mutable searching = nodeId > 0L
        while searching do
            let packed = DomRing.nextSibling nodeId
            if packed <= 0L then searching <- false
            elif showAll || (packed >>> 32) = 1L then
                res <- wrapPacked packed
                searching <- false
            else nodeId <- packed &&& 0xFFFFFFFFL
        walkerMove thisArg res

    let treeWalkerPreviousSibling (thisArg: JsHeap.Value) =
        let showAll = walkerShowAll thisArg
        let mutable nodeId = idOf (walkerCurrent thisArg)
        let mutable res = JsHeap.null_()
        let mutable searching = nodeId > 0L
        while searching do
            let packed = DomRing.prevSibling nodeId
            if packed <= 0L then searching <- false
            elif showAll || (packed >>> 32) = 1L then
                res <- wrapPacked packed
                searching <- false
            else nodeId <- packed &&& 0xFFFFFFFFL
        walkerMove thisArg res

    // Document-order successor with filtering: firstChild, else nextSibling,
    // else climb to an ancestor's nextSibling (never past the walker root).
    let treeWalkerNextNode (thisArg: JsHeap.Value) =
        let showAll = walkerShowAll thisArg
        let rootId = idOf (JsHeap.get thisArg (JsHeap.nameLiteral "root"))
        let curId0 = idOf (walkerCurrent thisArg)
        if curId0 <= 0L then
            // at the document: first candidate is documentElement
            walkerMove thisArg (wrapId elementProto (DomRing.read 5L))
        else
            let mutable nodeId = curId0
            let mutable lastPacked = 0L
            let mutable state = 0L   // 0 = searching, 1 = found, 2 = exhausted
            let mutable guard = 0L
            while state = 0L && guard < 1000000L do
                guard <- guard + 1L
                let firstP = DomRing.childAt nodeId 0L
                let mutable nextP = firstP
                if nextP <= 0L then
                    let mutable climb = nodeId
                    let mutable resolved = 0L
                    while resolved = 0L do
                        let sib = DomRing.nextSibling climb
                        if sib > 0L then
                            nextP <- sib
                            resolved <- 1L
                        else
                            let p = DomRing.parent climb
                            if p > 0L && p <> rootId then climb <- p
                            else
                                nextP <- 0L
                                resolved <- 1L
                if nextP <= 0L then state <- 2L
                else
                    nodeId <- nextP &&& 0xFFFFFFFFL
                    lastPacked <- nextP
                    if showAll || (nextP >>> 32) = 1L then state <- 1L
            if state = 1L then walkerMove thisArg (wrapPacked lastPacked)
            else JsHeap.null_()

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

    // ownerDocument / parentElement (late: they close over documentObj).
    let ownerDocumentGetter (_thisArg: JsHeap.Value) = documentObj
    let parentElementGetter (thisArg: JsHeap.Value) =
        wrapId elementProto (DomRing.parent (idOf thisArg))
    JsObjectDef.ofValue<ThinNodeBrand> nodeProtoValue
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "ownerDocument") (JsHeap.functionValue ownerDocumentGetter (JsHeap.nameLiteral "Node.ownerDocument.get")) true true
    |> JsObjectDef.defineGetter (JsHeap.nameLiteral "parentElement") (JsHeap.functionValue parentElementGetter (JsHeap.nameLiteral "Node.parentElement.get")) true true
    |> JsObjectDef.value
    |> ignore

    let globalObj = JsHeap.globalThis()
    JsHeap.setGlobal (JsHeap.nameLiteral "document") documentObj |> ignore
    JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "document") documentObj |> ignore

    // ShadyDOM saves "native" window listener methods via the window's
    // prototype chain (window -> Window.prototype), which this engine's global
    // object doesn't have. ShadyDOM's own guard (`window.__shady_native_X ===
    // void 0 && ...`) makes pre-seeding them the sanctioned escape hatch.
    JsHeap.setGlobal (JsHeap.nameLiteral "__shady_native_addEventListener") legacyAddEventListener |> ignore
    JsHeap.setGlobal (JsHeap.nameLiteral "__shady_native_removeEventListener") legacyRemoveEventListener |> ignore
    JsHeap.setGlobal (JsHeap.nameLiteral "__shady_native_dispatchEvent") legacyDispatchEvent |> ignore
    JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "__shady_native_addEventListener") legacyAddEventListener |> ignore
    JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "__shady_native_removeEventListener") legacyRemoveEventListener |> ignore
    JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "__shady_native_dispatchEvent") legacyDispatchEvent |> ignore

    // Publish the thin ctor globals (overwriting the legacy ones) so polyfill
    // prototype surgery and instanceof land on the protos thin wrappers use.
    let publishCtor (name: JsHeap.Name) (ctor: JsHeap.Value) =
        JsHeap.setGlobal name ctor |> ignore
        JsHeap.defineOwnData globalObj name ctor |> ignore
    publishCtor (JsHeap.nameLiteral "EventTarget") (JsClass.classConstructor eventTargetClass)
    publishCtor (JsHeap.nameLiteral "Node") (JsClass.classConstructor nodeClass)
    publishCtor (JsHeap.nameLiteral "Element") (JsClass.classConstructor elementClass)
    publishCtor (JsHeap.nameLiteral "HTMLElement") (JsClass.classConstructor htmlElementClass)
    publishCtor (JsHeap.nameLiteral "Text") (JsClass.classConstructor textClass)
    JsHeap.undefined ()
@>

let thinDomProbeQuotation : Expr<JsHeap.Value> = <@
    // Coerce a JS value to a string and copy it into a fresh shared-buffer chain;
    // returns the chain id the applier reads at flush.
    let textChainId (value: JsHeap.Value) =
        let s = JsHeap.toString value
        let builder = HostBuffer.beginBuilder()
        let len = JsHeap.stringLength s
        let mutable i = 0L
        while i < len do
            HostBuffer.writeBuilderCodeUnit builder (JsHeap.stringCharCodeAt s i) |> ignore
            i <- i + 1L
        HostBuffer.id (HostBuffer.commitBuilder builder)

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
