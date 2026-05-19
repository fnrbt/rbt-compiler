/// QuoteLang global registration for the JSON runtime surface.
module Js.QuoteLang.JsonRuntimeRegistration

open Microsoft.FSharp.Quotations
module JsHeap = Js.QuoteLang.JsHeap

let installGlobalsQuotation : Expr<JsHeap.Value> =
    let jsonObjectExpr = Js.QuoteLang.JsonRuntime.objectQuotation

    <@
        let jsonObject = (%jsonObjectExpr)
        JsHeap.setGlobal (JsHeap.nameLiteral "JSON") jsonObject
    @>
