/// GC-mode QuoteLang JSON experiment.
///
/// This module is intentionally not a production JSON implementation yet. It is
/// the first pressure test for writing runtime code as ordinary, allocating
/// QuoteLang: recursive DUs, records, and opaque host-buffer handles instead of
/// managed JS-value wrappers or JIT heap reads.
module Js.QuoteLang.JsonExperiment

open Microsoft.FSharp.Quotations
open Microsoft.FSharp.Quotations.ExprShape
open Microsoft.FSharp.Quotations.Patterns
open Js.QuoteLang.QuoteLang
open Js.QuoteLang.Compile
module JsHeap = Js.QuoteLang.JsHeap
module JsClass = Js.QuoteLang.JsClass
module JsObjectDef = Js.QuoteLang.JsObjectDef

/// Immutable host/shared buffer handle plus a byte range.
type JsonSlice = {
    BufferHandle: int64
    Start: int64
    Length: int64
}

/// JSON numbers stay text-backed until materialization needs numeric conversion.
type JsonNumberToken = {
    Source: JsonSlice
}

type JsonValue =
    | JsonNull
    | JsonBool of bool
    | JsonNumber of JsonNumberToken
    | JsonString of JsonSlice
    | JsonArray of JsonValueList
    | JsonObject of JsonMemberList

and JsonValueList =
    | JsonValueNil
    | JsonValueCons of JsonValue * JsonValueList

and JsonMember = {
    Name: JsonSlice
    Value: JsonValue
}

and JsonMemberList =
    | JsonMemberNil
    | JsonMemberCons of JsonMember * JsonMemberList

type JsonErrorCode =
    | JsonUnexpectedEnd
    | JsonExpectedValue
    | JsonExpectedString
    | JsonExpectedColon
    | JsonExpectedCommaOrEnd

type JsonParseResult =
    | JsonOk of JsonValue * next: int64
    | JsonErr of JsonErrorCode * at: int64

/// Primitive boundary marker: read one byte from an immutable shared buffer.
/// The eventual implementation belongs to the JIT/runtime buffer API.
[<QuoteBuiltin>]
let json_buffer_byte (_bufferHandle: int64) (_index: int64) : int64 = 0L

/// Primitive boundary marker: retain a buffer slice while the JSON AST points to
/// it. This is a handle/lifetime operation, not a JS-value operation.
[<QuoteBuiltin>]
let json_buffer_retain_slice (_bufferHandle: int64) (_start: int64) (_length: int64) : int64 = 0L

let literalAstQuotation : Expr<int64 -> JsonParseResult> =
    <@
        fun kind ->
            if kind = 0L then
                JsonOk(JsonNull, 0L)
            elif kind = 1L then
                JsonOk(JsonBool true, 0L)
            elif kind = 2L then
                JsonOk(JsonBool false, 0L)
            else
                JsonErr(JsonExpectedValue, 0L)
    @>

let objectAstQuotation : Expr<int64 -> int64 -> int64 -> int64 -> JsonParseResult> =
    <@
        fun bufferHandle keyStart keyLength valueKind ->
            let key = {
                BufferHandle = bufferHandle
                Start = keyStart
                Length = keyLength
            }
            let value =
                if valueKind = 0L then JsonNull
                elif valueKind = 1L then JsonBool true
                else JsonBool false
            let member_ = {
                Name = key
                Value = value
            }
            JsonOk(JsonObject(JsonMemberCons(member_, JsonMemberNil)), keyStart + keyLength)
    @>

/// Tiny scanner probe for the first value byte. It intentionally only recognizes
/// enough JSON to exercise GC-mode allocation and primitive buffer access.
let firstValueProbeQuotation : Expr<int64 -> int64 -> int64 -> JsonParseResult> =
    <@
        fun bufferHandle position length ->
            if position >= length then
                JsonErr(JsonUnexpectedEnd, position)
            else
                let b = json_buffer_byte bufferHandle position
                if b = 110L then        // null
                    if position + 3L < length then
                        let u = json_buffer_byte bufferHandle (position + 1L)
                        let l0 = json_buffer_byte bufferHandle (position + 2L)
                        let l1 = json_buffer_byte bufferHandle (position + 3L)
                        if u = 117L then
                            if l0 = 108L then
                                if l1 = 108L then
                                    JsonOk(JsonNull, position + 4L)
                                else
                                    JsonErr(JsonExpectedValue, position)
                            else
                                JsonErr(JsonExpectedValue, position)
                        else
                            JsonErr(JsonExpectedValue, position)
                    else
                        JsonErr(JsonUnexpectedEnd, position)
                elif b = 116L then      // true
                    if position + 3L < length then
                        let r = json_buffer_byte bufferHandle (position + 1L)
                        let u = json_buffer_byte bufferHandle (position + 2L)
                        let e = json_buffer_byte bufferHandle (position + 3L)
                        if r = 114L then
                            if u = 117L then
                                if e = 101L then
                                    JsonOk(JsonBool true, position + 4L)
                                else
                                    JsonErr(JsonExpectedValue, position)
                            else
                                JsonErr(JsonExpectedValue, position)
                        else
                            JsonErr(JsonExpectedValue, position)
                    else
                        JsonErr(JsonUnexpectedEnd, position)
                elif b = 102L then      // false
                    if position + 4L < length then
                        let a = json_buffer_byte bufferHandle (position + 1L)
                        let l = json_buffer_byte bufferHandle (position + 2L)
                        let s = json_buffer_byte bufferHandle (position + 3L)
                        let e = json_buffer_byte bufferHandle (position + 4L)
                        if a = 97L then
                            if l = 108L then
                                if s = 115L then
                                    if e = 101L then
                                        JsonOk(JsonBool false, position + 5L)
                                    else
                                        JsonErr(JsonExpectedValue, position)
                                else
                                    JsonErr(JsonExpectedValue, position)
                            else
                                JsonErr(JsonExpectedValue, position)
                        else
                            JsonErr(JsonExpectedValue, position)
                    else
                        JsonErr(JsonUnexpectedEnd, position)
                elif b = 34L then       // "
                    let start = position + 1L
                    let retained = json_buffer_retain_slice bufferHandle start 0L
                    let slice = {
                        BufferHandle = retained
                        Start = start
                        Length = 0L
                    }
                    JsonOk(JsonString slice, position + 2L)
                else
                    JsonErr(JsonExpectedValue, position)
    @>

type JsonRuntimeBrand = JsonRuntimeBrand

let jsHeapObjectSmokeQuotation : Expr<JsHeap.Value> =
    <@
        let obj = JsHeap.newObject()
        let ok = JsHeap.nameLiteral "ok"
        let value = JsHeap.bool true
        JsHeap.set obj ok value |> ignore
        JsHeap.get obj ok
    @>

let globalInstallSmokeQuotation : Expr<JsHeap.Value> =
    <@
        JsObjectDef.createDefault<JsonRuntimeBrand>()
        |> JsObjectDef.set (JsHeap.nameLiteral "kind") (JsHeap.stringLiteral "json")
        |> JsObjectDef.publishGlobal (JsHeap.nameLiteral "JSON")
        |> ignore
        JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "JSON")
    @>

let classProtoDslSmokeQuotation : Expr<JsHeap.Value -> JsHeap.Value> =
    <@
        fun objectPrototype ->
            let constructor (_thisValue: JsHeap.Value) = JsHeap.undefined()
            JsClass.defineClass (JsHeap.nameLiteral "JsonRuntime") constructor objectPrototype
            |> JsClass.classPrototype
            |> JsClass.defineValue (JsHeap.nameLiteral "kind") (JsHeap.stringLiteral "json")
            |> JsClass.newInstance
            |> JsClass.instanceValue
    @>

let classHandleDslSmokeQuotation : Expr<JsHeap.Value -> JsHeap.Value> =
    <@
        fun objectPrototype ->
            let constructor (_thisValue: JsHeap.Value) = JsHeap.undefined()
            JsClass.defineClass (JsHeap.nameLiteral "JsonRuntime") constructor objectPrototype
            |> JsClass.defineClassValue (JsHeap.nameLiteral "kind") (JsHeap.stringLiteral "json")
            |> JsClass.defineStaticValue (JsHeap.nameLiteral "version") (JsHeap.int 1L)
            |> JsClass.newClassInstance
            |> JsClass.instanceValue
    @>

let objectDefSmokeQuotation : Expr<JsHeap.Value -> JsHeap.Value> =
    <@
        fun objectPrototype ->
            JsObjectDef.create<JsonRuntimeBrand> objectPrototype
            |> JsObjectDef.defineData (JsHeap.nameLiteral "kind") (JsHeap.stringLiteral "json")
            |> JsObjectDef.defineFrozen (JsHeap.nameLiteral "stable") (JsHeap.bool true)
            |> JsObjectDef.defineProperty (JsHeap.nameLiteral "version") (JsHeap.int 1L) true false true
            |> JsObjectDef.value
    @>

let protoDefSmokeQuotation : Expr<JsHeap.Value -> JsHeap.Value -> JsHeap.Value -> JsHeap.Value> =
    <@
        fun objectPrototype getterValue setterValue ->
            JsObjectDef.create<JsonRuntimeBrand> objectPrototype
            |> JsObjectDef.defineAccessor (JsHeap.nameLiteral "state") getterValue setterValue false true
            |> JsObjectDef.asPrototype
            |> JsClass.defineMethod (JsHeap.nameLiteral "touch") getterValue
            |> JsClass.prototypeValue
    @>

let private methodInfoOfCall (expr: Expr) =
    let rec loop = function
        | Lambda(_, body) -> loop body
        | Call(None, mi, _) -> mi
        | ShapeCombination(_, args) ->
            args
            |> List.tryPick (fun arg ->
                try Some(loop arg)
                with _ -> None)
            |> Option.defaultWith (fun () -> failwithf "No direct call found in %A" expr)
        | other ->
            failwithf "No direct call found in %A" other
    loop expr

let registerExperimentBuiltins () =
    registerBuiltinMethod (methodInfoOfCall <@ fun h i -> json_buffer_byte h i @>)
    registerBuiltinMethod (methodInfoOfCall <@ fun h s l -> json_buffer_retain_slice h s l @>)

/// Compile the current JSON probes in GC-safe mode. This should keep working as
/// the experiment grows; failures here usually mean a new parser construct fell
/// back to raw memory or an unsupported F# shape.
let compileGcSmoke () =
    registerExperimentBuiltins ()
    [
        compileGcQuotation literalAstQuotation.Raw
        compileGcQuotation objectAstQuotation.Raw
        compileGcQuotation firstValueProbeQuotation.Raw
        compileGcQuotation jsHeapObjectSmokeQuotation.Raw
        compileGcQuotation globalInstallSmokeQuotation.Raw
        compileGcQuotation classProtoDslSmokeQuotation.Raw
        compileGcQuotation classHandleDslSmokeQuotation.Raw
        compileGcQuotation objectDefSmokeQuotation.Raw
        compileGcQuotation protoDefSmokeQuotation.Raw
    ]
