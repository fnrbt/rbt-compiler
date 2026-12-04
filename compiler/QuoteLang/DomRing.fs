/// QuoteLang markers for the DOM command-ring native enqueue builtins.
///
/// The GC-mode DOM shell calls these like it calls HostDom.*, but the compiler
/// resolves them to native host-boundary builtin calls (see
/// compiler/QuoteLang/Compile.fs) rather than managed delegates — so the enqueue
/// stays in JIT code with no crossing. The builtins live in Js.Runtime.Builtins
/// (createDomRing*Builtin) and operate on Js.QuoteLang.DomRingLayout.
///
/// All values are raw int64 (the builtin calling convention), never Smi-tagged.
module Js.QuoteLang.DomRing

/// Mint a JS id, enqueue [op, id, chain], and return the minted id.
let create (_op: int64) (_chain: int64) : int64 = failwith "QuoteLang marker"

/// Enqueue a 2-word record [op, a]. Returns 0.
let push2 (_op: int64) (_a: int64) : int64 = failwith "QuoteLang marker"

/// Enqueue a 3-word record [op, a, b]. Returns 0.
let push3 (_op: int64) (_a: int64) (_b: int64) : int64 = failwith "QuoteLang marker"

/// Enqueue a 4-word record [op, a, b, c]. Returns 0.
let push4 (_op: int64) (_a: int64) (_b: int64) (_c: int64) : int64 = failwith "QuoteLang marker"

/// Read a header int64 slot by index (e.g. the seeded body/documentElement id).
let read (_slot: int64) : int64 = failwith "QuoteLang marker"

// Sync reads — MANAGED crossings (unlike the enqueue markers above). The managed
// handler flushes the pending mutation ring first (dirty-gated), so the read is
// coherent; takes/consumes a string chain id, returns a registry node id (0 = none).
let getElementById (_idChain: int64) : int64 = failwith "QuoteLang marker"
let querySelector (_selectorChain: int64) : int64 = failwith "QuoteLang marker"
/// Consumes the name chain; returns a value chain id (0 = attribute absent).
let getAttribute (_nodeId: int64) (_nameChain: int64) : int64 = failwith "QuoteLang marker"
/// Returns a text chain id (0 = empty).
let textContent (_nodeId: int64) : int64 = failwith "QuoteLang marker"
/// Returns the parent's node id (0 = none).
let parent (_nodeId: int64) : int64 = failwith "QuoteLang marker"
let childCount (_nodeId: int64) : int64 = failwith "QuoteLang marker"
/// Returns (nodeKind <<< 32) ||| childId; kinds: 1=element, 3=text, 8=comment.
let childAt (_nodeId: int64) (_index: int64) : int64 = failwith "QuoteLang marker"
/// Ring-event target resolution: HandleTable handle -> registry node id (0 = none).
let handleToId (_handle: int64) : int64 = failwith "QuoteLang marker"
/// Scoped querySelector with the given node as root; consumes the selector chain.
let queryScoped (_nodeId: int64) (_selectorChain: int64) : int64 = failwith "QuoteLang marker"
/// Element.matches; consumes the selector chain. Returns 1/0.
let matches (_nodeId: int64) (_selectorChain: int64) : int64 = failwith "QuoteLang marker"
/// Run a multi-result query and park the result managed-side; returns count.
/// Modes: 0=querySelectorAll, 1=getElementsByTagName, 2=getElementsByClassName.
let queryAllCount (_nodeId: int64) (_mode: int64) (_argChain: int64) : int64 = failwith "QuoteLang marker"
/// Read the nth id from the parked multi-result query.
let queryAllNth (_index: int64) : int64 = failwith "QuoteLang marker"
/// innerHTML get: returns a serialized-HTML chain id (0 = empty).
let innerHtmlGet (_nodeId: int64) : int64 = failwith "QuoteLang marker"
/// Form control value: a chain, or -1 when the control has none (use the attribute).
let formValueGet (_nodeId: int64) : int64 = failwith "QuoteLang marker"
let formValueSet (_nodeId: int64) (_valueChain: int64) : int64 = failwith "QuoteLang marker"
/// innerHTML set: consumes the html chain; replaces the node's children.
let innerHtmlSet (_nodeId: int64) (_htmlChain: int64) : int64 = failwith "QuoteLang marker"
/// classList.contains; consumes the class chain. Returns 1/0.
let hasClass (_nodeId: int64) (_classChain: int64) : int64 = failwith "QuoteLang marker"
/// classList.toggle (sync crossing); consumes the chain. Returns the new state 1/0.
let toggleClass (_nodeId: int64) (_classChain: int64) : int64 = failwith "QuoteLang marker"
/// Inline style read; consumes the name chain; returns a value chain (0 = unset).
let styleGet (_nodeId: int64) (_nameChain: int64) : int64 = failwith "QuoteLang marker"
/// nodeType: 1=element, 3=text, 8=comment, 11=fragment.
let nodeKind (_nodeId: int64) : int64 = failwith "QuoteLang marker"
/// tagName/nodeName text chain (elements UPPERCASE; #text/#comment).
let tagName (_nodeId: int64) : int64 = failwith "QuoteLang marker"
/// nextSibling: packed (kind <<< 32) ||| id, or 0.
let nextSibling (_nodeId: int64) : int64 = failwith "QuoteLang marker"
/// previousSibling: packed (kind <<< 32) ||| id, or 0.
let prevSibling (_nodeId: int64) : int64 = failwith "QuoteLang marker"
/// cloneNode (deep=0/1): packed (kind <<< 32) ||| cloneId, or 0.
let cloneNode (_nodeId: int64) (_deep: int64) : int64 = failwith "QuoteLang marker"
/// template.content fragment id (0 = not a template).
let templateContent (_nodeId: int64) : int64 = failwith "QuoteLang marker"
/// Node.contains (1/0).
let containsNode (_nodeId: int64) (_otherId: int64) : int64 = failwith "QuoteLang marker"
/// isConnected (1/0).
let isConnected (_nodeId: int64) : int64 = failwith "QuoteLang marker"
/// <img> load state: (status <<< 40) ||| (naturalWidth <<< 20) ||| naturalHeight;
/// status 0 = no src, 1 = loading, 2 = loaded, 3 = broken.
let imageState (_nodeId: int64) : int64 = failwith "QuoteLang marker"
/// hasAttribute (1/0); consumes the name chain.
let hasAttribute (_nodeId: int64) (_nameChain: int64) : int64 = failwith "QuoteLang marker"
/// Registry id -> HandleTable handle (0 = unknown id). Reverse of handleToId.
let idToHandle (_nodeId: int64) : int64 = failwith "QuoteLang marker"

// Weak id -> wrapper cache (native, no crossing). Entries are weak: the minor
// collector updates refs on forward, and clears dead entries while batching
// their ids into the drop ring (the GC cleaner — no finalizer, no revive).
/// Returns the cached wrapper for id, or undefined when absent/collected.
let weakGet (_id: int64) : Js.QuoteLang.JsHeap.Value = failwith "QuoteLang marker"
/// Insert/update the cache entry for id. Returns 0.
let weakSet (_id: int64) (_wrapper: Js.QuoteLang.JsHeap.Value) : int64 = failwith "QuoteLang marker"
