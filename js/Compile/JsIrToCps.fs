/// Direct JsIR -> [CFG -> Dom -> SSA -> CpsEmit] -> CpsProgram lowering (Wave 31C).
///
/// Lowers hot ordinary JS functions directly to nested-label syntactic CPS preserving
/// JS-semantic nodes (`CpsJsOp`, `CpsLetICGet`/`CpsLetJsPropGet`, `CpsLetJsPropGetDyn`,
/// `CpsAppJsClosure`, `CpsIfTaggedBool`) so `JsCpsSpeculate` can rewrite them into
/// guarded generic CPS ops exploited by `CpsPasses` (GVN/SCCP/BCE/LICM/LSR/sink).
/// CFG/SSA is strictly an ephemeral internal pass detail inside `Pipeline.compileCfg`.
module Js.Compile.JsIrToCps

open System
open System.Collections.Generic
open Js.IR
open Js.IR.Types
open Js.IR.Ident
open Js.IR.CfgIR
open Js.IR.CpsConvert
open Js.IR.SemanticDomains
open Js.Compile.JsIR

module Ast = Js.Lang.Ast

/// Result of direct `JsIR -> CpsProgram` lowering for one hot function (or lifted OSR loop).
type LoweredJsCps = {
    /// Unspecialized CPS program (before `JsCpsSpeculate` / `CpsOptimize`).
    Program: CpsProgram
    /// Name of the entry `CpsFunDef` inside `Program.Functions`.
    EntryName: Ident
    /// `SLoop.siteId -> CPS header continuation Ident` (`K_B<id>`).
    LoopHeaders: Map<int, Ident>
    /// Call-site result `Ident -> (funcTableIdx, targetFuncDef)` from BaselineV4 `Feedback.sites` or in-process call-target slab.
    CallFeedback: Map<Ident, int * FuncDef>
    /// Binary-op result `Ident -> byte-cell addr` holding observed `TypeBit*` mask.
    TypeFeedback: Map<Ident, int64>
    /// Computed element-read result `Ident -> byte-cell addr` holding observed `ArrBit*` mask.
    ArrayFeedback: Map<Ident, int64>
    /// Own-property write site `(objBaseName, propName) -> named write IC slot addr`.
    WriteFeedback: Map<string * string, int64>
    /// JS local binding name -> initial `Ident` used in CFG/SSA.
    LocalVars: Map<string, Ident>
    /// True when the lowered function contains a `baseline_env_slot_get`/`set` reference.
    UsesBaselineEnv: bool
    /// True when `env` parameter is the BaselineV4 closure/env parameter (always true for call entries).
    HasEnvParam: bool
}

exception private UnsupportedJsIrCps of string

let private unsupported fmt =
    Printf.ksprintf (UnsupportedJsIrCps >> raise) fmt

let private jsBuiltinRef (name: string) =
    HighLang.semanticBuiltinRef JavaScriptSemantics name

let private rtBuiltinRef (name: string) =
    HighLang.semanticBuiltinRef RuntimeSemantics name

let private smiBits (n: int64) : int64 =
    (n <<< 3) ||| Tag.Smi

type private LoopTargets = {
    BreakBlock: BlockId
    ContinueBlock: BlockId
    Labels: string list
}

type private CfgBuilder(funcName: string, allowedGlobals: Set<string>, localEnvs: Map<string, int * bool>, parentEnvs: Map<string, int * int * bool>) =
    let mutable nextBlock = 0
    let mutable nextVar = 0
    let blocks = ResizeArray<CoreBlock>()
    let mutable curBlock = 0
    let mutable curStmts = ResizeArray<CfgIR.Stmt>()
    let mutable curClosed = false
    let loopHeaderBlocks = Dictionary<int, BlockId>()
    let callFeedback = Dictionary<string, int * FuncDef>(StringComparer.Ordinal)
    let typeFeedback = Dictionary<string, int64>(StringComparer.Ordinal)
    let arrayFeedback = Dictionary<string, int64>(StringComparer.Ordinal)
    let writeFeedback = Dictionary<string * string, int64>()
    let stripSsaLocal (nm: string) : string =
        let idx = nm.LastIndexOf('_')
        if idx > 0 && idx + 1 < nm.Length then
            let mutable allDigits = true
            for i = idx + 1 to nm.Length - 1 do
                if not (Char.IsDigit nm.[i]) then allDigits <- false
            if allDigits then nm.Substring(0, idx) else nm
        else nm
    let localVars = Dictionary<string, Ident>(StringComparer.Ordinal)
    let mutable usesEnv = false
    let mutable catchDepth = 0
    let mutable loopStack : LoopTargets list = []
    let mutable pendingLabels : string list = []

    let allocBlock () =
        let id = nextBlock
        nextBlock <- nextBlock + 1
        id

    do
        curBlock <- allocBlock ()

    let freshIdent (prefix: string) (kind: ValueKind) : Ident =
        nextVar <- nextVar + 1
        Ident.genStated (sprintf "%s_%d" prefix nextVar) kind

    let freshVal (prefix: string) = freshIdent prefix ValueKind.Value
    let freshInt (prefix: string) = freshIdent prefix ValueKind.Int

    let emit (s: CfgIR.Stmt) =
        if not curClosed then curStmts.Add s

    let terminate (t: Term) =
        if not curClosed then
            blocks.Add { Id = curBlock; Stmts = List.ofSeq curStmts; Term = t }
            curStmts <- ResizeArray<CfgIR.Stmt>()
            curClosed <- true

    let startBlock (id: BlockId) =
        if not curClosed then
            terminate (TGoto id)
        curBlock <- id
        curStmts <- ResizeArray<CfgIR.Stmt>()
        curClosed <- false

    let ensureLocal (name: string) : Ident =
        match localVars.TryGetValue name with
        | true, id -> id
        | false, _ ->
            let id = freshVal ("js_" + name)
            localVars.[name] <- id
            id

    let isLocal (name: string) = localVars.ContainsKey name
    let isLocalEnv (name: string) = Map.containsKey name localEnvs
    let isParentEnv (name: string) = Map.containsKey name parentEnvs

    let emitBoolBranch (condAtom: Atom) (isKnownTaggedBool: bool) (thenBid: BlockId) (elseBid: BlockId) =
        if isKnownTaggedBool then
            terminate (TIfTaggedBool(condAtom, thenBid, elseBid))
        else
            let neg = freshVal "notc"
            emit (SLet([neg], EJsOp(JsNot, [condAtom])))
            terminate (TIfTaggedBool(AVar neg, elseBid, thenBid))

    let isTaggedBoolExpr = function
        | EUnary(Ast.UnaryOp.Not, _) -> true
        | EBinary((Ast.BinOp.Lt | Ast.BinOp.Le | Ast.BinOp.Gt | Ast.BinOp.Ge
                  | Ast.BinOp.Eq | Ast.BinOp.Ne | Ast.BinOp.StrictEq | Ast.BinOp.StrictNe), _, _) -> true
        | _ -> false

    let emitLoadGlobal (name: string) : Atom =
        let g = freshVal "global"
        emit (SSemanticBuiltin(g, jsBuiltinRef "load_global_this", []))
        let r = freshVal ("g_" + name)
        emit (SLet([r], EJsPropGet(AVar g, name)))
        AVar r

    let emitStoreGlobal (name: string) (value: Atom) =
        let g = freshVal "global"
        emit (SSemanticBuiltin(g, jsBuiltinRef "load_global_this", []))
        emit (SJsPropSet(AVar g, name, value))

    let mutable envVarRef : Ident option = None

    let getEnvVar () =
        match envVarRef with
        | Some id -> id
        | None -> failwith "JsIrToCps: envVar not initialized"

    let emitReadName (name: string) : Atom =
        if isLocal name then
            AVar (ensureLocal name)
        elif isLocalEnv name then
            let slot, _ = Map.find name localEnvs
            usesEnv <- true
            let r = freshVal ("env_" + name)
            emit (SSemanticBuiltin(r, rtBuiltinRef "baseline_env_slot_get", [AVar (getEnvVar ()); AInt 0L; AInt (int64 slot)]))
            AVar r
        elif isParentEnv name then
            let depth, slot, _ = Map.find name parentEnvs
            usesEnv <- true
            let r = freshVal ("penv_" + name)
            emit (SSemanticBuiltin(r, rtBuiltinRef "baseline_env_slot_get", [AVar (getEnvVar ()); AInt (int64 depth); AInt (int64 slot)]))
            AVar r
        elif allowedGlobals.Contains name then
            emitLoadGlobal name
        else
            unsupported "%s: unsupported free variable '%s'" funcName name

    let emitWriteName (name: string) (value: Atom) =
        if isLocal name then
            emit (SSet(ensureLocal name, value))
        elif isLocalEnv name then
            let slot, isConst = Map.find name localEnvs
            if isConst then unsupported "%s: write to const captured local '%s'" funcName name
            usesEnv <- true
            let d = freshVal "env_set_d"
            emit (SSemanticBuiltin(d, rtBuiltinRef "baseline_env_slot_set", [AVar (getEnvVar ()); AInt 0L; AInt (int64 slot); value]))
        elif isParentEnv name then
            let depth, slot, isConst = Map.find name parentEnvs
            if isConst then unsupported "%s: write to const parent local '%s'" funcName name
            usesEnv <- true
            let d = freshVal "penv_set_d"
            emit (SSemanticBuiltin(d, rtBuiltinRef "baseline_env_slot_set", [AVar (getEnvVar ()); AInt (int64 depth); AInt (int64 slot); value]))
        elif allowedGlobals.Contains name then
            emitStoreGlobal name value
        else
            unsupported "%s: unsupported write to free variable '%s'" funcName name

    let collectBodyLocals (stmts: Stmt list) =
        let rec scanStmt (s: Stmt) =
            match s with
            | SVarDecl inits ->
                for init in inits do
                    if not (isLocalEnv init.Name) && not (isParentEnv init.Name) then
                        ignore (ensureLocal init.Name)
            | SBlock ss -> List.iter scanStmt ss
            | SIf(_, t, eOpt) ->
                List.iter scanStmt t
                eOpt |> Option.iter (List.iter scanStmt)
            | SLoop(_, _, initOpt, _, _, body) ->
                initOpt |> Option.iter scanStmt
                List.iter scanStmt body
            | STry(b, cOpt, fOpt) ->
                List.iter scanStmt b
                cOpt |> Option.iter (fun c ->
                    c.Binding |> Option.iter (fun name -> ignore (ensureLocal name))
                    List.iter scanStmt c.Body)
                fOpt |> Option.iter (List.iter scanStmt)
            | SLabel(_, ss) -> List.iter scanStmt ss
            | SSwitch(_, cases) ->
                for c in cases do List.iter scanStmt c.Body
            | SWith _ -> unsupported "%s: 'with' statement unsupported in CPS tier" funcName
            | SFunctionDecl _ -> unsupported "%s: nested function declaration unsupported in CPS tier" funcName
            | SDeferredBody _ -> unsupported "%s: deferred body unsupported in CPS tier" funcName
            | SExportDefault _ | SExportNamed _ -> unsupported "%s: export unsupported in CPS tier" funcName
            | SExpr _ | SReturn _ | SThrow _ | SBreak _ | SContinue _ -> ()
        List.iter scanStmt stmts

    let emitBinOp (op: Ast.BinOp) (l: Atom) (r: Atom) : Atom =
        let dst = freshVal "bin"
        match op with
        | Ast.BinOp.Add -> emit (SLet([dst], EJsOp(JsAdd, [l; r])))
        | Ast.BinOp.Sub -> emit (SLet([dst], EJsOp(JsSub, [l; r])))
        | Ast.BinOp.Mul -> emit (SLet([dst], EJsOp(JsMul, [l; r])))
        | Ast.BinOp.Div -> emit (SLet([dst], EJsOp(JsDiv, [l; r])))
        | Ast.BinOp.Mod -> emit (SLet([dst], EJsOp(JsMod, [l; r])))
        | Ast.BinOp.Lt -> emit (SLet([dst], EJsOp(JsLt, [l; r])))
        | Ast.BinOp.Le -> emit (SLet([dst], EJsOp(JsLe, [l; r])))
        | Ast.BinOp.Gt -> emit (SLet([dst], EJsOp(JsGt, [l; r])))
        | Ast.BinOp.Ge -> emit (SLet([dst], EJsOp(JsGe, [l; r])))
        | Ast.BinOp.Eq -> emit (SLet([dst], EJsOp(JsEq, [l; r])))
        | Ast.BinOp.Ne -> emit (SLet([dst], EJsOp(JsNe, [l; r])))
        | Ast.BinOp.StrictEq -> emit (SLet([dst], EJsOp(JsStrictEq, [l; r])))
        | Ast.BinOp.StrictNe -> emit (SLet([dst], EJsOp(JsStrictNe, [l; r])))
        | Ast.BinOp.BitAnd -> emit (SSemanticBuiltin(dst, jsBuiltinRef "js_bitand", [l; r]))
        | Ast.BinOp.BitOr -> emit (SSemanticBuiltin(dst, jsBuiltinRef "js_bitor", [l; r]))
        | Ast.BinOp.BitXor -> emit (SSemanticBuiltin(dst, jsBuiltinRef "js_bitxor", [l; r]))
        | Ast.BinOp.Shl -> emit (SSemanticBuiltin(dst, jsBuiltinRef "js_shl", [l; r]))
        | Ast.BinOp.Shr -> emit (SSemanticBuiltin(dst, jsBuiltinRef "js_shr", [l; r]))
        | Ast.BinOp.UShr -> emit (SSemanticBuiltin(dst, jsBuiltinRef "js_ushr", [l; r]))
        | Ast.BinOp.Exp -> emit (SSemanticBuiltin(dst, jsBuiltinRef "math_pow", [l; r]))
        | other -> unsupported "%s: unsupported binary op %A" funcName other
        AVar dst

    let thisVar = freshVal "this"
    let envVar = freshVal "env"
    do envVarRef <- Some envVar

    let rec lowerExpr (expr: Expr) : Atom =
        match expr with
        | ELiteral LUndefined -> AUndefined
        | ELiteral LNull -> ANull
        | ELiteral (LBool b) -> ABool b
        | ELiteral (LNumber f) -> AFloat f
        | ELiteral (LString s) -> AString s
        | ELiteral LHole -> AInt 7L
        | EThis -> AVar thisVar
        | EGlobalThis ->
            let g = freshVal "gthis"
            emit (SSemanticBuiltin(g, jsBuiltinRef "load_global_this", []))
            AVar g
        | EVar name -> emitReadName name
        | EArray elems ->
            let vs = elems |> List.map lowerExpr
            let r = freshVal "arr"
            emit (SLet([r], EJsNewArray vs))
            AVar r
        | ERead(baseExpr, Named prop, false) ->
            let obj = lowerExpr baseExpr
            let r = freshVal ("prop_" + prop)
            match Js.Compile.JsIRToHL.Feedback.tryGetReadSlot expr with
            | ValueSome struct (icAddr, propHash) ->
                emit (SLet([r], EICGet(obj, propHash, icAddr)))
            | ValueNone ->
                emit (SLet([r], EJsPropGet(obj, prop)))
            AVar r
        | ERead(baseExpr, Computed keyExpr, false) ->
            let obj = lowerExpr baseExpr
            let key = lowerExpr keyExpr
            let r = freshVal "elem"
            emit (SLet([r], EJsPropGetDyn(obj, key)))
            match Js.Compile.JsIRToHL.Feedback.tryGetArraySlot expr with
            | ValueSome addr -> arrayFeedback.[Ident.name r] <- addr
            | ValueNone -> ()
            AVar r
        | EWrite(baseExpr, Named prop, valExpr, _) ->
            let obj = lowerExpr baseExpr
            let v = lowerExpr valExpr
            emit (SJsPropSet(obj, prop, v))
            match obj, Js.Compile.JsIRToHL.Feedback.tryGetWriteSlot expr with
            | AVar objId, ValueSome struct (icAddr, _) ->
                writeFeedback.[(stripSsaLocal (Ident.name objId), prop)] <- icAddr
            | _ -> ()
            v
        | EWrite(baseExpr, Computed keyExpr, valExpr, _) ->
            let obj = lowerExpr baseExpr
            let k = lowerExpr keyExpr
            let v = lowerExpr valExpr
            emit (SJsPropSetDyn(obj, k, v))
            v
        | EAssign(EVar name, valExpr) ->
            let v = lowerExpr valExpr
            emitWriteName name v
            v
        | EAssign(ERead(baseExpr, Named prop, false), valExpr) ->
            let obj = lowerExpr baseExpr
            let v = lowerExpr valExpr
            emit (SJsPropSet(obj, prop, v))
            v
        | EAssign(ERead(baseExpr, Computed keyExpr, false), valExpr) ->
            let obj = lowerExpr baseExpr
            let k = lowerExpr keyExpr
            let v = lowerExpr valExpr
            emit (SJsPropSetDyn(obj, k, v))
            v
        | ESequence exprs ->
            let mutable last = AUndefined
            for e in exprs do last <- lowerExpr e
            last
        | EUnary(op, inner) ->
            let v = lowerExpr inner
            let dst = freshVal "un"
            match op with
            | Ast.UnaryOp.Neg -> emit (SLet([dst], EJsOp(JsNeg, [v]))); AVar dst
            | Ast.UnaryOp.Not -> emit (SLet([dst], EJsOp(JsNot, [v]))); AVar dst
            | Ast.UnaryOp.TypeOf -> emit (SLet([dst], EJsOp(JsTypeOf, [v]))); AVar dst
            | Ast.UnaryOp.Pos -> emit (SSemanticBuiltin(dst, jsBuiltinRef "to_number_runtime", [v])); AVar dst
            | Ast.UnaryOp.BitNot -> emit (SSemanticBuiltin(dst, jsBuiltinRef "js_bitnot", [v])); AVar dst
            | Ast.UnaryOp.Void -> AUndefined
            | Ast.UnaryOp.PreInc -> emit (SLet([dst], EJsOp(JsAdd, [v; AInt (smiBits 1L)]))); AVar dst
            | Ast.UnaryOp.PreDec -> emit (SLet([dst], EJsOp(JsSub, [v; AInt (smiBits 1L)]))); AVar dst
            | Ast.UnaryOp.ToNumeric -> emit (SSemanticBuiltin(dst, jsBuiltinRef "to_numeric", [v])); AVar dst
            | other -> unsupported "%s: unsupported unary op %A" funcName other
        | EBinary(Ast.BinOp.And, lhs, rhs) ->
            let lv = lowerExpr lhs
            let res = freshVal "and"
            let rhsBid = allocBlock ()
            let mergeBid = allocBlock ()
            emit (SSet(res, lv))
            emitBoolBranch lv (isTaggedBoolExpr lhs) rhsBid mergeBid
            startBlock rhsBid
            let rv = lowerExpr rhs
            emit (SSet(res, rv))
            terminate (TGoto mergeBid)
            startBlock mergeBid
            AVar res
        | EBinary(Ast.BinOp.Or, lhs, rhs) ->
            let lv = lowerExpr lhs
            let res = freshVal "or"
            let rhsBid = allocBlock ()
            let mergeBid = allocBlock ()
            emit (SSet(res, lv))
            emitBoolBranch lv (isTaggedBoolExpr lhs) mergeBid rhsBid
            startBlock rhsBid
            let rv = lowerExpr rhs
            emit (SSet(res, rv))
            terminate (TGoto mergeBid)
            startBlock mergeBid
            AVar res
        | EBinary(Ast.BinOp.NullCoalesce, lhs, rhs) ->
            let lv = lowerExpr lhs
            let res = freshVal "nc"
            let isNull = freshVal "isN"
            let isUndef = freshVal "isU"
            let checkUndefBid = allocBlock ()
            let rhsBid = allocBlock ()
            let mergeBid = allocBlock ()
            emit (SSet(res, lv))
            emit (SLet([isNull], EJsOp(JsStrictEq, [lv; ANull])))
            terminate (TIfTaggedBool(AVar isNull, rhsBid, checkUndefBid))
            startBlock checkUndefBid
            emit (SLet([isUndef], EJsOp(JsStrictEq, [lv; AUndefined])))
            terminate (TIfTaggedBool(AVar isUndef, rhsBid, mergeBid))
            startBlock rhsBid
            let rv = lowerExpr rhs
            emit (SSet(res, rv))
            terminate (TGoto mergeBid)
            startBlock mergeBid
            AVar res
        | EBinary(op, lhs, rhs) ->
            let lv = lowerExpr lhs
            let rv = lowerExpr rhs
            let res = emitBinOp op lv rv
            match res, Js.Compile.JsIRToHL.Feedback.tryGetTypeSlot expr with
            | AVar dst, ValueSome addr -> typeFeedback.[Ident.name dst] <- addr
            | _ -> ()
            res
        | EConditional(cond, thn, els) ->
            let cv = lowerExpr cond
            let res = freshVal "cond"
            let thnBid = allocBlock ()
            let elsBid = allocBlock ()
            let mergeBid = allocBlock ()
            emitBoolBranch cv (isTaggedBoolExpr cond) thnBid elsBid
            startBlock thnBid
            let tv = lowerExpr thn
            emit (SSet(res, tv))
            terminate (TGoto mergeBid)
            startBlock elsBid
            let ev = lowerExpr els
            emit (SSet(res, ev))
            terminate (TGoto mergeBid)
            startBlock mergeBid
            AVar res
        | ECall(target, thisArgOpt, args, (Plain | Method), false) ->
            let calleeAtom = lowerExpr target
            let thisAtom =
                match thisArgOpt with
                | Some t -> lowerExpr t
                | None -> AUndefined
            let argAtoms = args |> List.map lowerExpr
            let r = freshVal "call"
            emit (SJsClosureCall(r, calleeAtom, thisAtom :: argAtoms))
            match Js.Compile.JsIRToHL.Feedback.lookup target
                  |> Option.orElseWith (fun () -> Js.Compile.JsIRToHL.Feedback.tryGetCallTarget target) with
            | Some (ftIdx, calleeDef) -> callFeedback.[Ident.name r] <- (ftIdx, calleeDef)
            | None -> ()
            AVar r
        | EBuiltinCall(name, args) ->
            let argAtoms = args |> List.map lowerExpr
            let r = freshVal ("bi_" + name)
            emit (SSemanticBuiltin(r, jsBuiltinRef name, argAtoms))
            AVar r
        | EAwait _ | EYield _ | EYieldStar _ ->
            unsupported "%s: async/generator suspend unsupported in CPS tier" funcName
        | EObject _ -> unsupported "%s: object literal unsupported in CPS tier" funcName
        | EFunction _ -> unsupported "%s: nested closure literal unsupported in CPS tier" funcName
        | EDelete _ -> unsupported "%s: delete unsupported in CPS tier" funcName
        | EIntrinsic _ -> unsupported "%s: intrinsic unsupported in CPS tier" funcName
        | ECall(_, _, _, Construct, _) -> unsupported "%s: construct call unsupported in CPS tier" funcName
        | ECall(_, _, _, _, true) -> unsupported "%s: optional call unsupported in CPS tier" funcName
        | ERead(_, _, true) -> unsupported "%s: optional property read unsupported in CPS tier" funcName
        | ERead(_, Private _, _) -> unsupported "%s: private field read unsupported in CPS tier" funcName
        | EWrite(_, Private _, _, _) -> unsupported "%s: private field write unsupported in CPS tier" funcName
        | EAssign _ -> unsupported "%s: unsupported assignment target" funcName

    let findLoop (isBreak: bool) (labelOpt: string option) : BlockId =
        let pred (lt: LoopTargets) =
            match labelOpt with
            | None -> true
            | Some lbl -> List.contains lbl lt.Labels
        match List.tryFind pred loopStack with
        | Some lt -> if isBreak then lt.BreakBlock else lt.ContinueBlock
        | None -> unsupported "%s: unresolved %s target" funcName (if isBreak then "break" else "continue")

    let rec lowerStmt (stmt: Stmt) : unit =
        if curClosed then ()
        else
            match stmt with
            | SExpr e -> ignore (lowerExpr e)
            | SBlock ss -> List.iter lowerStmt ss
            | SVarDecl inits ->
                for init in inits do
                    match init.Value with
                    | Some v -> emitWriteName init.Name (lowerExpr v)
                    | None ->
                        if not (isLocalEnv init.Name) && not (isParentEnv init.Name) then
                            emit (SSet(ensureLocal init.Name, AUndefined))
            | SReturn opt ->
                let rv =
                    match opt with
                    | Some e -> lowerExpr e
                    | None -> AUndefined
                for _ = 1 to catchDepth do emit SPopCatch
                terminate (TReturn rv)
            | SThrow e ->
                let v = lowerExpr e
                terminate (TThrow(0, [v]))
            | SIf(cond, thn, elsOpt) ->
                let cv = lowerExpr cond
                let thnBid = allocBlock ()
                let elsBid = allocBlock ()
                let mergeBid = allocBlock ()
                emitBoolBranch cv (isTaggedBoolExpr cond) thnBid elsBid
                startBlock thnBid
                List.iter lowerStmt thn
                let thnOpen = not curClosed
                if thnOpen then terminate (TGoto mergeBid)
                startBlock elsBid
                elsOpt |> Option.iter (List.iter lowerStmt)
                let elsOpen = not curClosed
                if elsOpen then terminate (TGoto mergeBid)
                if thnOpen || elsOpen then startBlock mergeBid
            | SBreak lbl ->
                terminate (TGoto (findLoop true lbl))
            | SContinue lbl ->
                terminate (TGoto (findLoop false lbl))
            | SLabel(lbl, ss) ->
                let saved = pendingLabels
                pendingLabels <- lbl :: pendingLabels
                List.iter lowerStmt ss
                pendingLabels <- saved
            | SLoop(siteId, kind, initOpt, condOpt, stepOpt, body) ->
                let labels = pendingLabels
                pendingLabels <- []
                initOpt |> Option.iter lowerStmt
                let headerBid = allocBlock ()
                let bodyBid = allocBlock ()
                let stepBid = allocBlock ()
                let exitBid = allocBlock ()
                loopHeaderBlocks.[siteId] <- headerBid
                let savedLoops = loopStack
                loopStack <- { BreakBlock = exitBid; ContinueBlock = stepBid; Labels = labels } :: loopStack
                match kind with
                | DoWhile ->
                    terminate (TGoto bodyBid)
                    startBlock bodyBid
                    List.iter lowerStmt body
                    if not curClosed then terminate (TGoto stepBid)
                    startBlock stepBid
                    stepOpt |> Option.iter (fun s -> ignore (lowerExpr s))
                    if not curClosed then terminate (TGoto headerBid)
                    startBlock headerBid
                    match condOpt with
                    | Some c ->
                        let cv = lowerExpr c
                        emitBoolBranch cv (isTaggedBoolExpr c) bodyBid exitBid
                    | None -> terminate (TGoto bodyBid)
                | While | For ->
                    terminate (TGoto headerBid)
                    startBlock headerBid
                    match condOpt with
                    | Some c ->
                        let cv = lowerExpr c
                        emitBoolBranch cv (isTaggedBoolExpr c) bodyBid exitBid
                    | None -> terminate (TGoto bodyBid)
                    startBlock bodyBid
                    List.iter lowerStmt body
                    if not curClosed then terminate (TGoto stepBid)
                    startBlock stepBid
                    stepOpt |> Option.iter (fun s -> ignore (lowerExpr s))
                    if not curClosed then terminate (TGoto headerBid)
                | ForIn | ForOf ->
                    unsupported "%s: for-in/for-of unsupported in CPS tier" funcName
                loopStack <- savedLoops
                startBlock exitBid
            | STry(body, Some catchClause, None) ->
                let handlerBid = allocBlock ()
                let afterBid = allocBlock ()
                emit (SPushCatch handlerBid)
                catchDepth <- catchDepth + 1
                List.iter lowerStmt body
                catchDepth <- catchDepth - 1
                let bodyOpen = not curClosed
                if bodyOpen then
                    emit SPopCatch
                    terminate (TGoto afterBid)
                startBlock handlerBid
                let exnVal = freshVal "exn"
                emit (SSemanticBuiltin(exnVal, rtBuiltinRef "load_exn_value", []))
                catchClause.Binding |> Option.iter (fun name -> emitWriteName name (AVar exnVal))
                List.iter lowerStmt catchClause.Body
                let catchOpen = not curClosed
                if catchOpen then terminate (TGoto afterBid)
                if bodyOpen || catchOpen then startBlock afterBid
            | STry _ ->
                unsupported "%s: try-finally unsupported in CPS tier" funcName
            | SSwitch _ -> unsupported "%s: switch unsupported in CPS tier" funcName
            | SWith _ -> unsupported "%s: with unsupported in CPS tier" funcName
            | SFunctionDecl _ -> unsupported "%s: nested function declaration unsupported in CPS tier" funcName
            | SDeferredBody _ -> unsupported "%s: deferred body unsupported in CPS tier" funcName
            | SExportDefault _ | SExportNamed _ -> unsupported "%s: export unsupported in CPS tier" funcName

    member _.Build(fn: FuncDef) : LoweredJsCps =
        if fn.Kind <> Ordinary then unsupported "%s: non-ordinary function kind %A" funcName fn.Kind
        if fn.RestParameter.IsSome then unsupported "%s: rest parameter unsupported" funcName
        if fn.SelfBinding.IsSome then unsupported "%s: self binding unsupported" funcName
        if fn.CalleeBinding.IsSome then unsupported "%s: arguments callee binding unsupported" funcName

        let paramIdents = fn.Parameters |> List.map (fun p ->
            let id = freshVal ("p_" + p)
            localVars.[p] <- id
            id)

        // Pre-scan and pre-initialize all var/let/const locals to undefined so SSA sees concrete defs on every path.
        collectBodyLocals fn.Body
        for KeyValue(name, id) in localVars do
            if not (List.contains name fn.Parameters) then
                emit (SSet(id, AUndefined))

        List.iter lowerStmt fn.Body
        if not curClosed then
            for _ = 1 to catchDepth do emit SPopCatch
            terminate (TReturn AUndefined)

        let entryIdent = Ident.genStated funcName ValueKind.Value
        let coreFn : CoreFunDef =
            { Name = entryIdent
              Params = thisVar :: envVar :: paramIdents
              Conv = { HasThis = true; HasEnv = true }
              Blocks = List.ofSeq blocks
              Entry = 0
              CaptureCount = 0 }
        let coreMod : CoreModule =
            { Functions = [ coreFn ]
              MainBlocks = [ { Id = 0; Stmts = []; Term = THalt AUndefined } ]
              MainEntry = 0 }

        // Compile via internal [CFG -> Dom -> SSA -> CpsEmit] WITHOUT running CpsOptimize yet
        // (keeps fresh unspecialized JS-semantic CPS intact for Stage 1/2 inspection and speculation).
        let savedOpt = Environment.GetEnvironmentVariable("JS_CPS_OPTIMIZE")
        // Use compileFunctionBlocks directly so we never touch process env vars!
        let cpsFun = Pipeline.compileFunctionBlocks coreFn.Name coreFn.Params coreFn.Conv coreFn.Entry coreFn.Blocks
        ignore savedOpt
        let cpsProg : CpsProgram =
            { Functions = [ cpsFun ]
              Main = CpsHalt(CpsConst Tag.Undefined) }

        let loopHeaders =
            loopHeaderBlocks
            |> Seq.map (fun kv -> kv.Key, Ident.gen ("K_B" + string kv.Value))
            |> Map.ofSeq
        // Remap pre-SSA feedback keys to exact post-SSA CpsExpr binder Idents.
        // SSA.freshSSA appends a single "_<counter>" suffix to Ident.name.
        let stripSsaSuffix (name: string) : string option =
            match name.LastIndexOf('_') with
            | idx when idx > 0 ->
                let tail = name.Substring(idx + 1)
                if tail.Length > 0 && (tail |> Seq.forall Char.IsDigit) then
                    Some (name.Substring(0, idx))
                else None
            | _ -> None
        let tryFindByName (dict: Dictionary<string, 'T>) (id: Ident) : 'T option =
            let nm = Ident.name id
            match dict.TryGetValue nm with
            | true, v -> Some v
            | false, _ ->
                match stripSsaSuffix nm with
                | Some baseNm ->
                    match dict.TryGetValue baseNm with
                    | true, v -> Some v
                    | false, _ -> None
                | None -> None
        let mutable callFb = Map.empty<Ident, int * FuncDef>
        let mutable typeFb = Map.empty<Ident, int64>
        let mutable arrayFb = Map.empty<Ident, int64>
        if callFeedback.Count > 0 || typeFeedback.Count > 0 || arrayFeedback.Count > 0 then
            let st = Stack<CpsExpr>()
            st.Push cpsFun.Body
            while st.Count > 0 do
                match st.Pop() with
                | CpsLetPrim (v, _, _, b) ->
                    match tryFindByName typeFeedback v with
                    | Some addr -> typeFb <- Map.add v addr typeFb
                    | None -> ()
                    st.Push b
                | CpsLetJsPropGetDyn (v, _, _, b) ->
                    match tryFindByName arrayFeedback v with
                    | Some addr -> arrayFb <- Map.add v addr arrayFb
                    | None -> ()
                    st.Push b
                | CpsLetCont (_, [resVar], _, cb, b) ->
                    match tryFindByName callFeedback resVar with
                    | Some entry -> callFb <- Map.add resVar entry callFb
                    | None -> ()
                    st.Push b
                    st.Push cb
                | CpsLetCont (_, _, _, cb, b) ->
                    st.Push b; st.Push cb
                | CpsLetVal (_, _, b) | CpsLetLoad (_, _, _, _, b) | CpsStore (_, _, _, b)
                | CpsLetAllocBox (_, _, b) | CpsLetLoadBox (_, _, b) | CpsStoreBox (_, _, b)
                | CpsLetMakeClosure (_, _, _, b) | CpsLetEnvGet (_, _, b)
                | CpsLetJsPropGet (_, _, _, b) | CpsJsPropSet (_, _, _, b) | CpsJsPropSetDyn (_, _, _, b)
                | CpsLetJsNewArray (_, _, b) | CpsLetFuncAddr (_, _, b) | CpsLetICGet (_, _, _, _, b)
                | CpsPushCatch (_, b) | CpsPopCatch b | CpsGuard (_, _, _, b) ->
                    st.Push b
                | CpsIfRawBool (_, t, f) | CpsIfTaggedBool (_, t, f) ->
                    st.Push f; st.Push t
                | CpsTry (b, cs, ca) ->
                    st.Push b
                    for _, _, cb in cs do st.Push cb
                    ca |> Option.iter st.Push
                | CpsLetRec (fs, b) ->
                    st.Push b
                    for f in fs do st.Push f.Body
                | CpsAppCont _ | CpsAppFun _ | CpsAppFunIndirect _
                | CpsAppJsFun _ | CpsAppJsFunIndirect _
                | CpsAppJsClosure _ | CpsAppInternalClosure _
                | CpsThrow _ | CpsTransfer _ | CpsHalt _ -> ()
        let writeFb =
            writeFeedback
            |> Seq.map (fun kv -> kv.Key, kv.Value)
            |> Map.ofSeq
        let localsMap =
            localVars
            |> Seq.map (fun kv -> kv.Key, kv.Value)
            |> Map.ofSeq

        { Program = cpsProg
          EntryName = entryIdent
          LoopHeaders = loopHeaders
          CallFeedback = callFb
          TypeFeedback = typeFb
          ArrayFeedback = arrayFb
          WriteFeedback = writeFb
          LocalVars = localsMap
          UsesBaselineEnv = usesEnv
          HasEnvParam = true }

/// Lower a hot ordinary `JsIR.FuncDef` directly to unspecialized nested-label `CpsProgram`.
let tryLowerFunctionToCps
    (allowedGlobals: Set<string>)
    (localEnvs: Map<string, int * bool>)
    (parentEnvs: Map<string, int * int * bool>)
    (fn: FuncDef)
    : Result<LoweredJsCps, string> =
    let name =
        match fn.Name, fn.InferredName with
        | Some n, _ -> sprintf "tier_call_%d_%s" fn.FuncId n
        | None, Some n -> sprintf "tier_call_%d_%s" fn.FuncId n
        | None, None -> sprintf "tier_call_%d" fn.FuncId
    try
        let builder = CfgBuilder(name, allowedGlobals, localEnvs, parentEnvs)
        Ok (builder.Build fn)
    with
    | UnsupportedJsIrCps reason -> Error reason

/// Lower a hot `SLoop(loopSiteId, ...)` inside `fn` directly into an OSR entry `CpsProgram`
/// whose parameters match BaselineV4's `BackedgeTransfer` frame `[this, env, locals...]`.
let private collectReferencedConts (expr: CpsExpr) : HashSet<Ident> =
    let refs = HashSet<Ident>()
    let st = Stack<CpsExpr>()
    st.Push expr
    while st.Count > 0 do
        match st.Pop() with
        | CpsAppCont(k, _) -> refs.Add k |> ignore
        | CpsAppFun(_, _, k) | CpsAppFunIndirect(_, _, k)
        | CpsAppJsFun(_, _, k) | CpsAppJsFunIndirect(_, _, k)
        | CpsAppJsClosure(_, _, k) | CpsAppInternalClosure(_, _, k) -> refs.Add k |> ignore
        | CpsPushCatch(h, b) -> refs.Add h |> ignore; st.Push b
        | CpsLetVal(_, _, b) | CpsLetPrim(_, _, _, b) | CpsLetLoad(_, _, _, _, b)
        | CpsStore(_, _, _, b) | CpsLetAllocBox(_, _, b) | CpsLetLoadBox(_, _, b)
        | CpsStoreBox(_, _, b) | CpsLetMakeClosure(_, _, _, b) | CpsLetEnvGet(_, _, b)
        | CpsLetJsPropGet(_, _, _, b) | CpsJsPropSet(_, _, _, b)
        | CpsLetJsPropGetDyn(_, _, _, b) | CpsJsPropSetDyn(_, _, _, b)
        | CpsLetJsNewArray(_, _, b) | CpsLetFuncAddr(_, _, b) | CpsLetICGet(_, _, _, _, b)
        | CpsPopCatch b | CpsGuard(_, _, _, b) -> st.Push b
        | CpsLetCont(_, _, _, cb, b) -> st.Push b; st.Push cb
        | CpsIfRawBool(_, t, f) | CpsIfTaggedBool(_, t, f) -> st.Push f; st.Push t
        | CpsTry(b, cs, ca) ->
            ca |> Option.iter st.Push
            for _, _, h in cs do st.Push h
            st.Push b
        | CpsLetRec(fs, b) ->
            st.Push b
            for f in fs do st.Push f.Body
        | CpsThrow _ | CpsTransfer _ | CpsHalt _ -> ()
    refs

let tryLowerOsrLoopToCps
    (allowedGlobals: Set<string>)
    (localEnvs: Map<string, int * bool>)
    (parentEnvs: Map<string, int * int * bool>)
    (fn: FuncDef)
    (loopSiteId: int)
    (b4Locals: string list)
    : Result<LoweredJsCps, string> =
    if not (Map.isEmpty localEnvs) then
        Error "JsIrToCps: OSR loop with localEnvs deferred"
    else
        match tryLowerFunctionToCps allowedGlobals localEnvs parentEnvs fn with
        | Error reason -> Error reason
        | Ok lowered ->
            match Map.tryFind loopSiteId lowered.LoopHeaders with
            | None -> Error (sprintf "JsIrToCps: loop site #%d not found in lowered CPS" loopSiteId)
            | Some loopK ->
                let entryFn = lowered.Program.Functions.Head
                let rec findLoopWithContext (enc: (Ident * Ident list * LambdaKind * CpsExpr) list) (catches: Ident list) (e: CpsExpr) =
                    match e with
                    | CpsLetCont(n, pars, kind, cb, b) ->
                        if n = loopK then Some (pars, cb, enc, catches)
                        else
                            let enc' = (n, pars, kind, cb) :: enc
                            match findLoopWithContext enc' catches cb with
                            | Some r -> Some r
                            | None -> findLoopWithContext enc' catches b
                    | CpsPushCatch(h, b) -> findLoopWithContext enc (h :: catches) b
                    | CpsPopCatch b ->
                        let c' = match catches with _ :: t -> t | [] -> []
                        findLoopWithContext enc c' b
                    | CpsLetVal(_, _, b) | CpsLetPrim(_, _, _, b) | CpsLetLoad(_, _, _, _, b)
                    | CpsStore(_, _, _, b) | CpsLetAllocBox(_, _, b) | CpsLetLoadBox(_, _, b)
                    | CpsStoreBox(_, _, b) | CpsLetMakeClosure(_, _, _, b) | CpsLetEnvGet(_, _, b)
                    | CpsLetJsPropGet(_, _, _, b) | CpsJsPropSet(_, _, _, b)
                    | CpsLetJsPropGetDyn(_, _, _, b) | CpsJsPropSetDyn(_, _, _, b)
                    | CpsLetJsNewArray(_, _, b) | CpsLetFuncAddr(_, _, b) | CpsLetICGet(_, _, _, _, b)
                    | CpsGuard(_, _, _, b) -> findLoopWithContext enc catches b
                    | CpsIfRawBool(_, t, f) | CpsIfTaggedBool(_, t, f) ->
                        match findLoopWithContext enc catches t with
                        | Some r -> Some r
                        | None -> findLoopWithContext enc catches f
                    | _ -> None
                match findLoopWithContext [] [] entryFn.Body with
                | None -> Error (sprintf "JsIrToCps: loop continuation %s missing from entry body" (Ident.toLabel loopK))
                | Some (loopPars, loopBody, enclosing, activeCatches) ->
                    let thisParam = Ident.genStated "osr_this" ValueKind.Value
                    let envParam = Ident.genStated "osr_env" ValueKind.Value
                    let localParams = b4Locals |> List.map (fun name -> Ident.genStated ("osr_" + name) ValueKind.Value)
                    let osrName = Ident.genStated (sprintf "tier_osr_%d_%d" fn.FuncId loopSiteId) ValueKind.Value
                    let paramByLocal = List.zip b4Locals localParams |> Map.ofList
                    let argForLoopParam (lp: Ident) : CpsValue =
                        let nm = Ident.name lp
                        let mutable s =
                            if nm.StartsWith("js_", StringComparison.Ordinal) then nm.Substring(3)
                            elif nm.StartsWith("p_", StringComparison.Ordinal) then nm.Substring(2)
                            else nm
                        let mutable stripping = true
                        while stripping do
                            stripping <- false
                            match s.LastIndexOf('_') with
                            | idx when idx > 0 ->
                                let tail = s.Substring(idx + 1)
                                if tail.Length > 0 && tail |> Seq.forall Char.IsDigit then
                                    s <- s.Substring(0, idx)
                                    stripping <- true
                                elif tail.StartsWith("phi", StringComparison.Ordinal) && tail.Length > 3 && (tail.Substring(3) |> Seq.forall Char.IsDigit) then
                                    s <- s.Substring(0, idx)
                                    stripping <- true
                            | _ -> ()
                        match Map.tryFind s paramByLocal with
                        | Some p -> CpsVar p
                        | None ->
                            if s = "this" then CpsVar thisParam
                            elif s = "env" then CpsVar envParam
                            else CpsConst Tag.Undefined
                    // Start with the loop continuation + jump, then wrap active catches + referenced enclosing conts.
                    let mutable entryExpr =
                        CpsLetCont(loopK, loopPars, OneShot, loopBody,
                            CpsAppCont(loopK, loopPars |> List.map argForLoopParam))
                    for h in activeCatches do
                        entryExpr <- CpsPushCatch(h, entryExpr)
                    let needed = collectReferencedConts entryExpr
                    for (cn, cp, ck, cb) in enclosing do
                        if needed.Contains cn then
                            entryExpr <- CpsLetCont(cn, cp, ck, cb, entryExpr)
                            for r in collectReferencedConts cb do needed.Add r |> ignore
                    // Also handle any free vars captured from outer scope (if not already bound in loopPars/params).
                    let osrFun : CpsFunDef =
                        { Name = osrName
                          Params = thisParam :: envParam :: localParams
                          Conv = { HasThis = true; HasEnv = true }
                          Body = entryExpr }
                    let osrProg : CpsProgram = { Functions = [ osrFun ]; Main = CpsHalt(CpsConst Tag.Undefined) }
                    match CpsOptimize.verifyCpsProgram true osrProg with
                    | Ok () ->
                        Ok { lowered with
                                Program = osrProg
                                EntryName = osrName }
                    | Error errs ->
                        Error (sprintf "JsIrToCps: OSR CPS verification failed: %s" (String.concat "; " errs))
