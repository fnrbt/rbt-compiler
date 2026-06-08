module Js.Runtime.ExecutionDiagnostics

open System
open System.Collections.Generic

let mutable private activeBaselineScopeId = -1
let mutable private activeBaselineStmtIdx = -1
let mutable private activeBaselineStmtKind = ""
let private baselineExecSites = Dictionary<string, string>(StringComparer.Ordinal)

let setActiveBaselineExecPosition (scopeId: int) (stmtIdx: int) (stmtKind: string) =
    activeBaselineScopeId <- scopeId
    activeBaselineStmtIdx <- stmtIdx
    activeBaselineStmtKind <- stmtKind

let getActiveBaselineExecPosition () =
    activeBaselineScopeId, activeBaselineStmtIdx, activeBaselineStmtKind

let private siteKey ftIdx site =
    sprintf "%d:%d" ftIdx site

let registerBaselineExecSite (ftIdx: int) (site: int) (kind: string) (detail: string) =
    let text =
        if String.IsNullOrWhiteSpace detail then kind
        else sprintf "%s %s" kind detail
    lock baselineExecSites (fun () ->
        baselineExecSites.[siteKey ftIdx site] <- text)

let describeBaselineExecSite (ftIdx: int) (site: int) =
    lock baselineExecSites (fun () ->
        match baselineExecSites.TryGetValue(siteKey ftIdx site) with
        | true, text -> text
        | _ -> "")
