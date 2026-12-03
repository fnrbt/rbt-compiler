/// Opaque QuoteLang API for host-owned immutable buffer chains.
///
/// The chain value is a primitive handle. QuoteLang code can retain/release the
/// handle and read bytes through explicit host primitives, but cannot inspect
/// managed memory or JS heap representation.
module Js.QuoteLang.HostBuffer

[<Struct>]
type Chain = private Chain of int64

[<Struct>]
type Builder = private Builder of int64

let none () : Chain = failwith "QuoteLang marker"
let ofInt (_id: int64) : Chain = failwith "QuoteLang marker"
let id (_chain: Chain) : int64 = failwith "QuoteLang marker"
/// Encode a VM string in one synchronous transfer. Returns an owned UTF-8 chain,
/// zero for an empty string, negative on failure. Replaces unpaired surrogates with U+FFFD.
let fromString (_text: JsHeap.Value) : Chain = failwith "QuoteLang marker"
let length (_chain: Chain) : int64 = failwith "QuoteLang marker"
let byteAt (_chain: Chain) (_offset: int64) : int64 = failwith "QuoteLang marker"
let retain (_chain: Chain) : int64 = failwith "QuoteLang marker"
let slice (_chain: Chain) (_offset: int64) (_length: int64) : Chain = failwith "QuoteLang marker"
let append (_left: Chain) (_right: Chain) : Chain = failwith "QuoteLang marker"
let release (_chain: Chain) : int64 = failwith "QuoteLang marker"

let beginBuilder () : Builder = failwith "QuoteLang marker"
let writeBuilderCodeUnit (_builder: Builder) (_codeUnit: int64) : int64 = failwith "QuoteLang marker"
let writeBuilderByte (_builder: Builder) (_value: int64) : int64 = failwith "QuoteLang marker"
let commitBuilder (_builder: Builder) : Chain = failwith "QuoteLang marker"
let abortBuilder (_builder: Builder) : int64 = failwith "QuoteLang marker"
