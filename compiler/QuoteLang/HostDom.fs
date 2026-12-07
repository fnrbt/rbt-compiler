/// QuoteLang markers for browser operations that cross into the host.
/// DOM nodes themselves stay in the VM.
module Js.QuoteLang.HostDom

let scriptDidLoadCallback () : JsHeap.Value = failwith "QuoteLang marker"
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
/// Consumes the supplied UTF-8 buffer chain for URL-bearing actions.
/// Modes: 1=assign, 2=replace, 3=reload.
let navigate (_mode: int64) (_url: HostBuffer.Chain) : int64 = failwith "QuoteLang marker"
/// Consumes the supplied UTF-8 buffer chain for push/replace URL-bearing actions.
/// Modes: 1=pushState, 2=replaceState, 3=go.
let history (_mode: int64) (_delta: int64) (_url: HostBuffer.Chain) : int64 = failwith "QuoteLang marker"
let mediaMseCreate () : int64 = failwith "QuoteLang marker"
let mediaMseAppend (_mseId: int64) (_bytes: HostBuffer.Chain) : int64 = failwith "QuoteLang marker"
let mediaMseEnd (_mseId: int64) : int64 = failwith "QuoteLang marker"
