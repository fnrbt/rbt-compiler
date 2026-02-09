/// HighLang → Core IR conversion
/// Performs: ANF-lite flattening, finally elimination, multi-catch lowering,
/// Block/Loop/Break/Continue → labeled blocks with gotos
module Js.IR.HighLangToCore

open Js.IR.Types
open Js.IR.Core

module HL = Js.IR.HighLang

// ============================================================================
// Fresh name / block ID generator
// ============================================================================

type FreshGen() =
    let mutable varCounter = 0
    let mutable blockCounter = 0
    member _.FreshVar(prefix: string) =
        varCounter <- varCounter + 1
        sprintf "%s_%d" prefix varCounter
    member _.FreshBlock() =
        let id = blockCounter
        blockCounter <- blockCounter + 1
        id

// ============================================================================
// Block builder — accumulates stmts then emits a terminated block
// ============================================================================

type BlockBuilder(gen: FreshGen) =
    let blocks = ResizeArray<CoreBlock>()
    let mutable currentId = gen.FreshBlock()
    let mutable currentStmts = ResizeArray<Stmt>()

    member _.NewBlock() = gen.FreshBlock()
    member _.Emit(s: Stmt) = currentStmts.Add(s)

    member _.Finish(term: Term) : BlockId =
        let id = currentId
        blocks.Add({ Id = id; Stmts = Seq.toList currentStmts; Term = term })
        currentStmts <- ResizeArray()
        currentId <- gen.FreshBlock()
        id

    member this.FinishAndStartBlock(term: Term, targetId: BlockId) =
        let _ = this.Finish(term)
        currentId <- targetId
        currentStmts <- ResizeArray()

    member _.StartBlock(id: BlockId) =
        currentId <- id
        currentStmts <- ResizeArray()

    member _.CurrentBlockId = currentId
    member _.GetBlocks() = Seq.toList blocks
    member _.FreshVar(prefix) = gen.FreshVar(prefix)

// ============================================================================
// Control frame stack for Block/Loop
// Each frame carries a result variable that Break writes to.
// ============================================================================

type CtrlFrame =
    | BlockFrame of breakTarget: BlockId * resultVar: string
    | LoopFrame of loopHead: BlockId * breakTarget: BlockId * resultVar: string

// ============================================================================
// Try region tracking
// ============================================================================

type TryInfo = {
    HandlerBlock: BlockId
    Tag: int option
    PayloadVar: string
}

// ============================================================================
// Conversion context
// ============================================================================

type LetRecBinding = {
    EntryBlock: BlockId
    DispatchBlock: BlockId
    RetAddrVar: string
    RetValVar: string
    Params: string list
    CallSites: ResizeArray<int64 * BlockId>  // (id, continuation block)
}

type ConvertCtx = {
    Gen: FreshGen
    Builder: BlockBuilder
    CtrlStack: CtrlFrame list
    TryStack: TryInfo list
    ExtraFunctions: ResizeArray<CoreFunDef>
    LetRecBindings: Map<string, LetRecBinding>
}

// ============================================================================
// Literal → Atom
// ============================================================================

let litToAtom (lit: HL.Literal) : Atom =
    match lit with
    | HL.LInt n -> AInt n
    | HL.LFloat f -> AFloat f
    | HL.LBool b -> ABool b
    | HL.LString s -> AString s
    | HL.LNull -> ANull
    | HL.LUndefined -> AUndefined

// ============================================================================
// Main conversion: HL.Expr → Atom (result)
// ============================================================================

let rec convertExpr (ctx: ConvertCtx) (e: HL.Expr) : Atom =
    let bb = ctx.Builder
    match e with
    | HL.Lit lit -> litToAtom lit
    | HL.Var x -> AVar x

    | HL.Let(names, rhs, body) ->
        convertLetBinding ctx names rhs
        convertExpr ctx body

    | HL.Set(name, value) ->
        let v = convertExprToAtom ctx value
        bb.Emit(SSet(name, v))
        AVar name

    | HL.LetRec(bindings, body) ->
        // Compile letrec bindings as blocks within the same CFG.
        // Calls become gotos; a return-address variable + dispatch block
        // routes control back to the correct call site.
        let bindingInfos =
            bindings |> List.map (fun (name, parms, _) ->
                let info = {
                    EntryBlock = bb.NewBlock()
                    DispatchBlock = bb.NewBlock()
                    RetAddrVar = bb.FreshVar(name + "_ra")
                    RetValVar = bb.FreshVar(name + "_rv")
                    Params = parms
                    CallSites = ResizeArray()
                }
                (name, info))
        let bindingMap = bindingInfos |> Map.ofList
        let innerCtx = { ctx with LetRecBindings = Map.foldBack Map.add bindingMap ctx.LetRecBindings }

        // Jump past binding bodies to the main body
        let mainBlock = bb.NewBlock()
        bb.FinishAndStartBlock(TGoto mainBlock, bb.NewBlock())

        // Emit each binding body starting at its entry block
        for (name, _, fbody) in bindings do
            let info = Map.find name bindingMap
            bb.FinishAndStartBlock(TGoto info.EntryBlock, info.EntryBlock)
            let result = convertExpr innerCtx fbody
            bb.Emit(SSet(info.RetValVar, result))
            bb.FinishAndStartBlock(TGoto info.DispatchBlock, bb.NewBlock())

        // Emit the main body
        bb.FinishAndStartBlock(TGoto mainBlock, mainBlock)
        let mainResult = convertExpr innerCtx body

        // Build dispatch blocks: branch back to the right continuation
        let afterBlock = bb.NewBlock()
        bb.FinishAndStartBlock(TGoto afterBlock, bb.NewBlock())
        for (_, info) in bindingInfos do
            let sites = Seq.toList info.CallSites
            bb.FinishAndStartBlock(TGoto info.DispatchBlock, info.DispatchBlock)
            match sites with
            | [] ->
                bb.FinishAndStartBlock(TGoto afterBlock, bb.NewBlock())
            | [(_, cont)] ->
                bb.FinishAndStartBlock(TGoto cont, bb.NewBlock())
            | _ ->
                let rec emitChain = function
                    | [(_, cont)] ->
                        bb.FinishAndStartBlock(TGoto cont, bb.NewBlock())
                    | (id, cont) :: rest ->
                        let cmpVar = bb.FreshVar("_racmp")
                        bb.Emit(SLet([cmpVar], EOp(ICmp(W64, Eq), [AVar info.RetAddrVar; AInt id])))
                        let nextBlock = bb.NewBlock()
                        bb.FinishAndStartBlock(TIf(AVar cmpVar, cont, nextBlock), nextBlock)
                        emitChain rest
                    | [] -> ()
                emitChain sites

        // Resume after dispatch
        bb.FinishAndStartBlock(TGoto afterBlock, afterBlock)
        mainResult
    | HL.Lambda _ -> failwith "Lambda should be closure-converted before HighLangToCore"

    | HL.Seq(e1, e2) ->
        let _ = convertExpr ctx e1
        convertExpr ctx e2

    // === If ===
    | HL.If(cond, thn, els) ->
        let cv = convertExprToAtom ctx cond
        let joinBlock = bb.NewBlock()
        let thenBlock = bb.NewBlock()
        let elseBlock = bb.NewBlock()
        let resultVar = bb.FreshVar("if_r")

        bb.FinishAndStartBlock(TIf(cv, thenBlock, elseBlock), thenBlock)

        // Then branch
        let thenVal = convertExpr ctx thn
        bb.Emit(SSet(resultVar, thenVal))
        bb.FinishAndStartBlock(TGoto joinBlock, elseBlock)

        // Else branch
        let elseVal = convertExpr ctx els
        bb.Emit(SSet(resultVar, elseVal))
        bb.FinishAndStartBlock(TGoto joinBlock, joinBlock)

        AVar resultVar

    // === Block (break target) ===
    | HL.Block(body) ->
        let breakTarget = bb.NewBlock()
        let resultVar = bb.FreshVar("block_r")
        let frame = BlockFrame(breakTarget, resultVar)
        let ctx' = { ctx with CtrlStack = frame :: ctx.CtrlStack }
        let bodyVal = convertExpr ctx' body
        // Normal completion — write result and goto break target
        bb.Emit(SSet(resultVar, bodyVal))
        bb.FinishAndStartBlock(TGoto breakTarget, breakTarget)
        AVar resultVar

    // === Loop ===
    | HL.Loop(body) ->
        let loopHead = bb.NewBlock()
        let breakTarget = bb.NewBlock()
        let resultVar = bb.FreshVar("loop_r")
        // Initialize loop result to undefined before entering loop
        // (ensures SSA has a definition even if loop never breaks)
        bb.Emit(SSet(resultVar, AUndefined))
        let frame = LoopFrame(loopHead, breakTarget, resultVar)
        let ctx' = { ctx with CtrlStack = frame :: ctx.CtrlStack }

        bb.FinishAndStartBlock(TGoto loopHead, loopHead)

        let _ = convertExpr ctx' body
        // If body falls through, loop back
        bb.FinishAndStartBlock(TGoto loopHead, breakTarget)
        AVar resultVar

    // === Break ===
    | HL.Break(depth, values) ->
        let frame = ctx.CtrlStack.[depth]
        let (target, resultVar) =
            match frame with
            | BlockFrame(bt, rv) -> (bt, rv)
            | LoopFrame(_, bt, rv) -> (bt, rv)
        // Write break value to the result variable
        if not values.IsEmpty then
            let v = convertExprToAtom ctx (List.head values)
            bb.Emit(SSet(resultVar, v))
        bb.FinishAndStartBlock(TGoto target, bb.NewBlock())
        AUndefined  // unreachable after jump

    // === Continue ===
    | HL.Continue(depth) ->
        let frame = ctx.CtrlStack.[depth]
        let loopHead = match frame with
                       | LoopFrame(lh, _, _) -> lh
                       | BlockFrame _ -> failwith "Continue targets Block, not Loop"
        bb.FinishAndStartBlock(TGoto loopHead, bb.NewBlock())
        AUndefined

    // === Return ===
    | HL.Return(values) ->
        let v = if values.IsEmpty then AUndefined
                else convertExprToAtom ctx (List.head values)
        bb.FinishAndStartBlock(TReturn v, bb.NewBlock())
        AUndefined

    // === Operations ===
    | HL.Op(op, args) ->
        let argAtoms = args |> List.map (convertExprToAtom ctx)
        let r = bb.FreshVar("r")
        bb.Emit(SLet([r], EOp(op, argAtoms)))
        AVar r

    | HL.JsOp(op, args) ->
        let argAtoms = args |> List.map (convertExprToAtom ctx)
        let r = bb.FreshVar("r")
        bb.Emit(SLet([r], EJsOp(op, argAtoms)))
        AVar r

    | HL.Load(w, ptr) ->
        let p = convertExprToAtom ctx ptr
        let r = bb.FreshVar("r")
        bb.Emit(SLet([r], ELoad(w, p)))
        AVar r

    | HL.Store(w, ptr, value) ->
        let p = convertExprToAtom ctx ptr
        let v = convertExprToAtom ctx value
        bb.Emit(SStore(w, p, v))
        AInt 0L

    | HL.JsPropGet(obj, prop) ->
        let o = convertExprToAtom ctx obj
        let r = bb.FreshVar("r")
        bb.Emit(SLet([r], EJsPropGet(o, prop)))
        AVar r

    | HL.JsPropSet(obj, prop, value) ->
        let o = convertExprToAtom ctx obj
        let v = convertExprToAtom ctx value
        bb.Emit(SJsPropSet(o, prop, v))
        v

    | HL.JsPropGetDyn(obj, key) ->
        let o = convertExprToAtom ctx obj
        let k = convertExprToAtom ctx key
        let r = bb.FreshVar("r")
        bb.Emit(SLet([r], EJsPropGetDyn(o, k)))
        AVar r

    | HL.JsPropSetDyn(obj, key, value) ->
        let o = convertExprToAtom ctx obj
        let k = convertExprToAtom ctx key
        let v = convertExprToAtom ctx value
        bb.Emit(SJsPropSetDyn(o, k, v))
        v

    | HL.JsArrayGet(arr, idx) ->
        let a = convertExprToAtom ctx arr
        let i = convertExprToAtom ctx idx
        let r = bb.FreshVar("r")
        bb.Emit(SLet([r], EJsArrayGet(a, i)))
        AVar r

    | HL.JsArraySet(arr, idx, value) ->
        let a = convertExprToAtom ctx arr
        let i = convertExprToAtom ctx idx
        let v = convertExprToAtom ctx value
        bb.Emit(SJsArraySet(a, i, v))
        v

    | HL.JsNewArray(elems) ->
        let es = elems |> List.map (convertExprToAtom ctx)
        let r = bb.FreshVar("r")
        bb.Emit(SLet([r], EJsNewArray es))
        AVar r

    | HL.JsNewObject(props) ->
        let ps = props |> List.map (fun (k, v) -> (k, convertExprToAtom ctx v))
        let r = bb.FreshVar("r")
        bb.Emit(SLet([r], EJsNewObject ps))
        AVar r

    | HL.Call(func, args) ->
        match Map.tryFind func ctx.LetRecBindings with
        | Some info ->
            // Local letrec call: set params, set return addr, goto entry block
            let argAtoms = args |> List.map (convertExprToAtom ctx)
            for param, arg in List.zip info.Params argAtoms do
                bb.Emit(SSet(param, arg))
            let callSiteId = int64 info.CallSites.Count
            bb.Emit(SSet(info.RetAddrVar, AInt callSiteId))
            let contBlock = bb.NewBlock()
            info.CallSites.Add(callSiteId, contBlock)
            bb.FinishAndStartBlock(TGoto info.EntryBlock, contBlock)
            AVar info.RetValVar
        | None ->
            let argAtoms = args |> List.map (convertExprToAtom ctx)
            let r = bb.FreshVar("r")
            bb.Emit(SCall(r, func, argAtoms))
            AVar r

    | HL.CallIndirect(addr, args) ->
        let a = convertExprToAtom ctx addr
        let argAtoms = args |> List.map (convertExprToAtom ctx)
        let r = bb.FreshVar("r")
        bb.Emit(SCallIndirect(r, a, argAtoms))
        AVar r

    | HL.Builtin(name, args) ->
        let argAtoms = args |> List.map (convertExprToAtom ctx)
        let r = bb.FreshVar("r")
        bb.Emit(SBuiltin(r, name, argAtoms))
        AVar r

    | HL.Intrinsic(intr, args) ->
        let argAtoms = args |> List.map (convertExprToAtom ctx)
        let r = bb.FreshVar("r")
        bb.Emit(SIntrinsic(r, intr, argAtoms))
        AVar r

    | HL.Throw(tag, payload) ->
        match ctx.TryStack with
        | tryInfo :: _ ->
            let payloadVal =
                if payload.IsEmpty then AInt 0L
                else convertExprToAtom ctx (List.head payload)
            bb.Emit(SSet(tryInfo.PayloadVar, payloadVal))
            bb.FinishAndStartBlock(TGoto tryInfo.HandlerBlock, bb.NewBlock())
            AUndefined
        | [] ->
            let payloadAtoms = payload |> List.map (convertExprToAtom ctx)
            bb.FinishAndStartBlock(TThrow(tag, payloadAtoms), bb.NewBlock())
            AUndefined

    | HL.Try(body, catches, catchAll) ->
        convertTryCatch ctx body catches catchAll

    | HL.Rethrow(depth) ->
        bb.FinishAndStartBlock(TThrow(-1, [AInt(int64 depth)]), bb.NewBlock())
        AUndefined

    | HL.JsCall(func, thisArg, args) ->
        let t = convertExprToAtom ctx thisArg
        let argAtoms = args |> List.map (convertExprToAtom ctx)
        let r = bb.FreshVar("r")
        bb.Emit(SJsCall(r, func, t, argAtoms))
        AVar r

    | HL.JsCallIndirect(addr, thisArg, args) ->
        let a = convertExprToAtom ctx addr
        let t = convertExprToAtom ctx thisArg
        let argAtoms = args |> List.map (convertExprToAtom ctx)
        let r = bb.FreshVar("r")
        bb.Emit(SJsCallIndirect(r, a, t, argAtoms))
        AVar r

    | HL.This ->
        let r = bb.FreshVar("this")
        bb.Emit(SLet([r], EThis))
        AVar r

    | HL.FuncAddr(name) ->
        let r = bb.FreshVar("addr")
        bb.Emit(SLet([r], EFuncAddr name))
        AVar r

    | HL.ICGet(obj, propHash, icDataAddr) ->
        let o = convertExprToAtom ctx obj
        let r = bb.FreshVar("r")
        bb.Emit(SLet([r], EICGet(o, propHash, icDataAddr)))
        AVar r

    | HL.Await(promise, asyncPromise) ->
        let p = convertExprToAtom ctx promise
        let r = bb.FreshVar("awaited")
        bb.Emit(SAwait(r, p, asyncPromise))
        AVar r

    | HL.Yield(value, genState) ->
        let v = convertExprToAtom ctx value
        let r = bb.FreshVar("yielded")
        bb.Emit(SYield(r, v, genState))
        AVar r

and convertExprToAtom (ctx: ConvertCtx) (e: HL.Expr) : Atom =
    match e with
    | HL.Lit lit -> litToAtom lit
    | HL.Var x -> AVar x
    | _ -> convertExpr ctx e

and convertLetBinding (ctx: ConvertCtx) (names: string list) (rhs: HL.Expr) =
    let bb = ctx.Builder
    match rhs with
    | HL.Lit lit ->
        bb.Emit(SLet(names, EAtom(litToAtom lit)))
    | HL.Var x ->
        bb.Emit(SLet(names, EAtom(AVar x)))
    | HL.Op(op, args) ->
        let argAtoms = args |> List.map (convertExprToAtom ctx)
        bb.Emit(SLet(names, EOp(op, argAtoms)))
    | HL.JsOp(op, args) ->
        let argAtoms = args |> List.map (convertExprToAtom ctx)
        bb.Emit(SLet(names, EJsOp(op, argAtoms)))
    | HL.Load(w, ptr) ->
        let p = convertExprToAtom ctx ptr
        bb.Emit(SLet(names, ELoad(w, p)))
    | HL.JsPropGet(obj, prop) ->
        let o = convertExprToAtom ctx obj
        bb.Emit(SLet(names, EJsPropGet(o, prop)))
    | HL.JsPropGetDyn(obj, key) ->
        let o = convertExprToAtom ctx obj
        let k = convertExprToAtom ctx key
        bb.Emit(SLet(names, EJsPropGetDyn(o, k)))
    | HL.JsArrayGet(arr, idx) ->
        let a = convertExprToAtom ctx arr
        let i = convertExprToAtom ctx idx
        bb.Emit(SLet(names, EJsArrayGet(a, i)))
    | HL.JsNewArray(elems) ->
        let es = elems |> List.map (convertExprToAtom ctx)
        bb.Emit(SLet(names, EJsNewArray es))
    | HL.JsNewObject(props) ->
        let ps = props |> List.map (fun (k, v) -> (k, convertExprToAtom ctx v))
        bb.Emit(SLet(names, EJsNewObject ps))
    | HL.FuncAddr(name) ->
        bb.Emit(SLet(names, EFuncAddr name))
    | HL.This ->
        bb.Emit(SLet(names, EThis))
    | HL.ICGet(obj, h, ic) ->
        let o = convertExprToAtom ctx obj
        bb.Emit(SLet(names, EICGet(o, h, ic)))
    | HL.Call(func, args) ->
        match Map.tryFind func ctx.LetRecBindings with
        | Some info ->
            let argAtoms = args |> List.map (convertExprToAtom ctx)
            for param, arg in List.zip info.Params argAtoms do
                bb.Emit(SSet(param, arg))
            let callSiteId = int64 info.CallSites.Count
            bb.Emit(SSet(info.RetAddrVar, AInt callSiteId))
            let contBlock = bb.NewBlock()
            info.CallSites.Add(callSiteId, contBlock)
            bb.FinishAndStartBlock(TGoto info.EntryBlock, contBlock)
            bb.Emit(SLet(names, EAtom(AVar info.RetValVar)))
        | None ->
            let argAtoms = args |> List.map (convertExprToAtom ctx)
            let r = if names.IsEmpty then ctx.Gen.FreshVar("r") else List.head names
            bb.Emit(SCall(r, func, argAtoms))
            if r <> List.head names then
                bb.Emit(SLet(names, EAtom(AVar r)))
    | HL.CallIndirect(addr, args) ->
        let a = convertExprToAtom ctx addr
        let argAtoms = args |> List.map (convertExprToAtom ctx)
        let r = if names.IsEmpty then ctx.Gen.FreshVar("r") else List.head names
        bb.Emit(SCallIndirect(r, a, argAtoms))
    | HL.Builtin(name, args) ->
        let argAtoms = args |> List.map (convertExprToAtom ctx)
        let r = if names.IsEmpty then ctx.Gen.FreshVar("r") else List.head names
        bb.Emit(SBuiltin(r, name, argAtoms))
    | HL.Intrinsic(intr, args) ->
        let argAtoms = args |> List.map (convertExprToAtom ctx)
        let r = if names.IsEmpty then ctx.Gen.FreshVar("r") else List.head names
        bb.Emit(SIntrinsic(r, intr, argAtoms))
    | HL.JsCall(func, thisArg, args) ->
        let t = convertExprToAtom ctx thisArg
        let argAtoms = args |> List.map (convertExprToAtom ctx)
        let r = if names.IsEmpty then ctx.Gen.FreshVar("r") else List.head names
        bb.Emit(SJsCall(r, func, t, argAtoms))
    | HL.JsCallIndirect(addr, thisArg, args) ->
        let a = convertExprToAtom ctx addr
        let t = convertExprToAtom ctx thisArg
        let argAtoms = args |> List.map (convertExprToAtom ctx)
        let r = if names.IsEmpty then ctx.Gen.FreshVar("r") else List.head names
        bb.Emit(SJsCallIndirect(r, a, t, argAtoms))
    | HL.Await(promise, asyncPromise) ->
        let p = convertExprToAtom ctx promise
        let r = if names.IsEmpty then ctx.Gen.FreshVar("r") else List.head names
        bb.Emit(SAwait(r, p, asyncPromise))
    | HL.Yield(value, genState) ->
        let v = convertExprToAtom ctx value
        let r = if names.IsEmpty then ctx.Gen.FreshVar("r") else List.head names
        bb.Emit(SYield(r, v, genState))
    | _ ->
        let v = convertExpr ctx rhs
        bb.Emit(SLet(names, EAtom v))

// ============================================================================
// Try/Catch conversion
// ============================================================================

and convertTryCatch (ctx: ConvertCtx) (body: HL.Expr)
                    (catches: (int * string list * HL.Expr) list)
                    (catchAll: HL.Expr option) : Atom =
    let bb = ctx.Builder
    let joinBlock = bb.NewBlock()
    let resultVar = bb.FreshVar("try_r")
    let handlerBlock = bb.NewBlock()

    let exnPayloadVar = bb.FreshVar("_exnPayload")

    // Pre-initialize catch binding variables so they're defined on all paths
    // (needed when handler body contains letrec calls whose dispatch merges paths)
    for (_, binds, _) in catches do
        for name in binds do
            bb.Emit(SSet(name, AUndefined))

    let tryInfo = { HandlerBlock = handlerBlock; Tag = None; PayloadVar = exnPayloadVar }
    let bodyCtx = { ctx with TryStack = tryInfo :: ctx.TryStack }
    let bodyVal = convertExpr bodyCtx body
    bb.Emit(SSet(resultVar, bodyVal))
    bb.FinishAndStartBlock(TGoto joinBlock, handlerBlock)

    match catches, catchAll with
    | [(tag, binds, handler)], None ->
        for name in binds do
            bb.Emit(SSet(name, AVar exnPayloadVar))
        let hVal = convertExpr ctx handler
        bb.Emit(SSet(resultVar, hVal))
        bb.FinishAndStartBlock(TGoto joinBlock, joinBlock)

    | [], Some handler ->
        let hVal = convertExpr ctx handler
        bb.Emit(SSet(resultVar, hVal))
        bb.FinishAndStartBlock(TGoto joinBlock, joinBlock)

    | _ ->
        let tagVar = bb.FreshVar("exn_tag")
        bb.Emit(SBuiltin(tagVar, "__get_exn_tag", []))
        convertCatchChain ctx resultVar joinBlock tagVar catches catchAll

    AVar resultVar

and convertCatchChain (ctx: ConvertCtx) (resultVar: string) (joinBlock: BlockId)
                      (tagVar: string) (catches: (int * string list * HL.Expr) list)
                      (catchAll: HL.Expr option) =
    let bb = ctx.Builder
    match catches with
    | [] ->
        match catchAll with
        | Some handler ->
            let hVal = convertExpr ctx handler
            bb.Emit(SSet(resultVar, hVal))
            bb.FinishAndStartBlock(TGoto joinBlock, joinBlock)
        | None ->
            bb.FinishAndStartBlock(TThrow(-1, [AVar tagVar]), joinBlock)
    | (tag, binds, handler) :: rest ->
        let matchBlock = bb.NewBlock()
        let nextBlock = bb.NewBlock()
        let cmpVar = bb.FreshVar("tag_cmp")
        bb.Emit(SLet([cmpVar], EOp(ICmp(W64, Eq), [AVar tagVar; AInt(int64 tag)])))
        bb.FinishAndStartBlock(TIf(AVar cmpVar, matchBlock, nextBlock), matchBlock)

        for i, name in List.indexed binds do
            let exnVar = bb.FreshVar("exn")
            bb.Emit(SBuiltin(exnVar, "__get_exn_payload", [AInt(int64 i)]))
            bb.Emit(SLet([name], EAtom(AVar exnVar)))
        let hVal = convertExpr ctx handler
        bb.Emit(SSet(resultVar, hVal))
        bb.FinishAndStartBlock(TGoto joinBlock, nextBlock)

        convertCatchChain ctx resultVar joinBlock tagVar rest catchAll

// ============================================================================
// Entry points
// ============================================================================

let convertFunction (gen: FreshGen) (extras: ResizeArray<CoreFunDef>) (f: HL.FunDef) : CoreFunDef =
    let bb = BlockBuilder(gen)
    let entryId = bb.CurrentBlockId
    let ctx = {
        Gen = gen
        Builder = bb
        CtrlStack = []
        TryStack = []
        ExtraFunctions = extras
        LetRecBindings = Map.empty
    }
    let result = convertExpr ctx f.Body
    let _ = bb.Finish(THalt result)
    { Name = f.Name
      Params = f.Params
      Blocks = bb.GetBlocks()
      Entry = entryId }

let convert (m: HL.Module) : CoreModule =
    let gen = FreshGen()
    let extras = ResizeArray<CoreFunDef>()
    let functions = m.Functions |> List.map (convertFunction gen extras)

    let mainGen = FreshGen()
    let mainBb = BlockBuilder(mainGen)
    let mainExtras = ResizeArray<CoreFunDef>()
    let mainCtx = {
        Gen = mainGen
        Builder = mainBb
        CtrlStack = []
        TryStack = []
        ExtraFunctions = mainExtras
        LetRecBindings = Map.empty
    }
    let mainResult = convertExpr mainCtx m.Main
    let _ = mainBb.Finish(THalt mainResult)

    { Functions = (functions @ Seq.toList extras @ Seq.toList mainExtras)
      MainBlocks = mainBb.GetBlocks()
      MainEntry = 0 }
