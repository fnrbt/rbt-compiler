module Js.Runtime.ExecutionDiagnostics

let mutable private activeBaselineScopeId = -1
let mutable private activeBaselineStmtIdx = -1
let mutable private activeBaselineStmtKind = ""

let setActiveBaselineExecPosition (scopeId: int) (stmtIdx: int) (stmtKind: string) =
    activeBaselineScopeId <- scopeId
    activeBaselineStmtIdx <- stmtIdx
    activeBaselineStmtKind <- stmtKind

let getActiveBaselineExecPosition () =
    activeBaselineScopeId, activeBaselineStmtIdx, activeBaselineStmtKind
