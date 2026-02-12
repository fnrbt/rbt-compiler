/// Core → CfgIR lowering
/// Takes tree-structured Core IR and lowers to flat CFG blocks.
/// Handles: Block/Loop/Break/Continue → labeled blocks with gotos,
/// LetRec → inline blocks with dispatch, Try → handler blocks with flow-based throws.
module Js.IR.CoreToCFG

open Js.IR.Types
open Js.IR.CfgIR

module C = Js.IR.Core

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
// Block builder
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
// ============================================================================

type CtrlFrame =
    | BlockFrame of breakTarget: BlockId * resultVar: string
    | LoopFrame of loopHead: BlockId * breakTarget: BlockId * resultVar: string

// ============================================================================
// Try region tracking
// ============================================================================

type TryInfo = {
    HandlerBlock: BlockId
    PayloadVar: string
}

// ============================================================================
// LetRec binding info
// ============================================================================

type LetRecBinding = {
    EntryBlock: BlockId
    DispatchBlock: BlockId
    RetAddrVar: string
    RetValVar: string
    Params: string list
    CallSites: ResizeArray<int64 * BlockId>
}

// ============================================================================
// Conversion context
// ============================================================================

/// When inside a LetRec function body, Return should set the return value
/// variable and jump to the dispatch block instead of emitting TReturn.
type LetRecReturnInfo = {
    RetValVar: string
    DispatchBlock: BlockId
}

type ConvertCtx = {
    Gen: FreshGen
    Builder: BlockBuilder
    CtrlStack: CtrlFrame list
    TryStack: TryInfo list
    ExtraFunctions: ResizeArray<CoreFunDef>
    LetRecBindings: Map<string, LetRecBinding>
    /// When set, we're inside a LetRec function body — Return redirects here
    LetRecReturn: LetRecReturnInfo option
}

// ============================================================================
// Core.Expr → CfgIR.Atom
// ============================================================================

let rec exprToAtom (ctx: ConvertCtx) (e: C.Expr) : Atom =
    let bb = ctx.Builder
    match e with
    | C.ELit n -> AInt n
    | C.EFloat f -> AFloat f
    | C.EString s -> AString s
    | C.EBool b -> ABool b
    | C.ENull -> ANull
    | C.EUndefined -> AUndefined
    | C.EVar v -> AVar v
    | _ ->
        // Complex expression: evaluate to a temp
        let r = bb.FreshVar("r")
        emitExprAsStmt ctx r e
        AVar r

and exprToAtomSimple (e: C.Expr) : Atom option =
    match e with
    | C.ELit n -> Some(AInt n)
    | C.EFloat f -> Some(AFloat f)
    | C.EString s -> Some(AString s)
    | C.EBool b -> Some(ABool b)
    | C.ENull -> Some ANull
    | C.EUndefined -> Some AUndefined
    | C.EVar v -> Some(AVar v)
    | _ -> None

/// Emit a Core.Expr as a CfgIR statement that binds the result to `r`.
and emitExprAsStmt (ctx: ConvertCtx) (r: string) (e: C.Expr) : unit =
    let bb = ctx.Builder
    match e with
    | C.ELit _ | C.EFloat _ | C.EString _ | C.EBool _ | C.ENull | C.EUndefined | C.EVar _ ->
        bb.Emit(SLet([r], EAtom(exprToAtom ctx e)))
    | C.EPrim(op, args) ->
        let argAtoms = args |> List.map (exprToAtom ctx)
        bb.Emit(SLet([r], EOp(op, argAtoms)))
    | C.EJsPrim(op, args) ->
        let argAtoms = args |> List.map (exprToAtom ctx)
        bb.Emit(SLet([r], EJsOp(op, argAtoms)))
    | C.ELoad(w, ptr) ->
        let p = exprToAtom ctx ptr
        bb.Emit(SLet([r], ELoad(w, p)))
    | C.EJsPropGet(obj, prop) ->
        let o = exprToAtom ctx obj
        bb.Emit(SLet([r], EJsPropGet(o, prop)))
    | C.EJsPropGetDyn(obj, key) ->
        let o = exprToAtom ctx obj
        let k = exprToAtom ctx key
        bb.Emit(SLet([r], EJsPropGetDyn(o, k)))
    | C.EJsArrayGet(arr, idx) ->
        let a = exprToAtom ctx arr
        let i = exprToAtom ctx idx
        bb.Emit(SLet([r], EJsArrayGet(a, i)))
    | C.EJsNewArray elems ->
        let es = elems |> List.map (exprToAtom ctx)
        bb.Emit(SLet([r], EJsNewArray es))
    | C.EJsNewObject props ->
        let ps = props |> List.map (fun (k, v) -> (k, exprToAtom ctx v))
        bb.Emit(SLet([r], EJsNewObject ps))
    | C.EFuncAddr name ->
        bb.Emit(SLet([r], EFuncAddr name))
    | C.EThis ->
        bb.Emit(SLet([r], EThis))
    | C.EJsArgCount ->
        bb.Emit(SLet([r], EJsArgCount))
    | C.EJsArgsBase ->
        bb.Emit(SLet([r], EJsArgsBase))
    | C.EICGet(obj, h, ic) ->
        let o = exprToAtom ctx obj
        bb.Emit(SLet([r], EICGet(o, h, ic)))
    | C.ECall(func, args) ->
        match Map.tryFind func ctx.LetRecBindings with
        | Some info ->
            let argAtoms = args |> List.map (exprToAtom ctx)
            for param, arg in List.zip info.Params argAtoms do
                bb.Emit(SSet(param, arg))
            let callSiteId = int64 info.CallSites.Count
            bb.Emit(SSet(info.RetAddrVar, AInt callSiteId))
            let contBlock = bb.NewBlock()
            info.CallSites.Add(callSiteId, contBlock)
            bb.FinishAndStartBlock(TGoto info.EntryBlock, contBlock)
            bb.Emit(SLet([r], EAtom(AVar info.RetValVar)))
        | None ->
            let argAtoms = args |> List.map (exprToAtom ctx)
            bb.Emit(SCall(r, func, argAtoms))
    | C.ECallIndirect(addr, args) ->
        let a = exprToAtom ctx addr
        let argAtoms = args |> List.map (exprToAtom ctx)
        bb.Emit(SCallIndirect(r, a, argAtoms))
    | C.EJsCall(func, thisArg, args) ->
        let t = exprToAtom ctx thisArg
        let argAtoms = args |> List.map (exprToAtom ctx)
        bb.Emit(SJsCall(r, func, t, argAtoms))
    | C.EJsCallIndirect(addr, thisArg, args) ->
        let a = exprToAtom ctx addr
        let t = exprToAtom ctx thisArg
        let argAtoms = args |> List.map (exprToAtom ctx)
        bb.Emit(SJsCallIndirect(r, a, t, argAtoms))
    | C.EClosureCall(clo, args) ->
        let c = exprToAtom ctx clo
        let argAtoms = args |> List.map (exprToAtom ctx)
        bb.Emit(SClosureCall(r, c, argAtoms))
    | C.EBuiltin(name, args) ->
        let argAtoms = args |> List.map (exprToAtom ctx)
        bb.Emit(SBuiltin(r, name, argAtoms))
    | C.EIntrinsic(intr, args) ->
        let argAtoms = args |> List.map (exprToAtom ctx)
        bb.Emit(SIntrinsic(r, intr, argAtoms))
    | C.EMakeClosure(f, caps) ->
        let capAtoms = caps |> List.map (exprToAtom ctx)
        bb.Emit(SLet([r], EMakeClosure(f, capAtoms)))
    | C.EEnvGet slot ->
        bb.Emit(SLet([r], EEnvGet slot))
    | C.EAllocBox e ->
        let a = exprToAtom ctx e
        bb.Emit(SLet([r], EAllocBox a))
    | C.ELoadBox e ->
        let a = exprToAtom ctx e
        bb.Emit(SLet([r], ELoadBox a))

// ============================================================================
// Core.Stmt → CfgIR.Stmt(s)
// ============================================================================

let emitStmt (ctx: ConvertCtx) (s: C.Stmt) : unit =
    let bb = ctx.Builder
    match s with
    | C.SLet(name, expr) ->
        emitExprAsStmt ctx name expr
    | C.SSet(name, expr) ->
        let v = exprToAtom ctx expr
        bb.Emit(SSet(name, v))
    | C.SDo expr ->
        let r = bb.FreshVar("_do")
        emitExprAsStmt ctx r expr
    | C.SStore(w, ptr, value) ->
        let p = exprToAtom ctx ptr
        let v = exprToAtom ctx value
        bb.Emit(SStore(w, p, v))
    | C.SJsPropSet(obj, prop, value) ->
        let o = exprToAtom ctx obj
        let v = exprToAtom ctx value
        bb.Emit(SJsPropSet(o, prop, v))
    | C.SJsPropSetDyn(obj, key, value) ->
        let o = exprToAtom ctx obj
        let k = exprToAtom ctx key
        let v = exprToAtom ctx value
        bb.Emit(SJsPropSetDyn(o, k, v))
    | C.SJsArraySet(arr, idx, value) ->
        let a = exprToAtom ctx arr
        let i = exprToAtom ctx idx
        let v = exprToAtom ctx value
        bb.Emit(SJsArraySet(a, i, v))
    | C.SStoreBox(b, v) ->
        let bAtom = exprToAtom ctx b
        let vAtom = exprToAtom ctx v
        bb.Emit(SStoreBox(bAtom, vAtom))

// ============================================================================
// Core.Term → CfgIR blocks
// ============================================================================

let rec convertTerm (ctx: ConvertCtx) (t: C.Term) : Atom =
    let bb = ctx.Builder
    match t with
    | C.TSeq(stmts, term) ->
        for s in stmts do
            emitStmt ctx s
        convertTerm ctx term

    | C.TSeqTerm(t1, t2) ->
        // Run t1 for its effects (discard result), then t2 for its result
        convertTerm ctx t1 |> ignore
        convertTerm ctx t2

    | C.THalt(C.ECall(func, args)) when ctx.LetRecReturn.IsSome && Map.containsKey func ctx.LetRecBindings ->
        // Tail call to LetRec binding from inside a LetRec body:
        // Set params and jump directly to entry (no return-address dispatch)
        let info = Map.find func ctx.LetRecBindings
        let argAtoms = args |> List.map (exprToAtom ctx)
        for param, arg in List.zip info.Params argAtoms do
            bb.Emit(SSet(param, arg))
        bb.FinishAndStartBlock(TGoto info.EntryBlock, bb.NewBlock())
        AUndefined

    | C.THalt e ->
        exprToAtom ctx e

    | C.TIf(cond, thn, els) ->
        let cv = exprToAtom ctx cond
        let joinBlock = bb.NewBlock()
        let thenBlock = bb.NewBlock()
        let elseBlock = bb.NewBlock()
        let resultVar = bb.FreshVar("if_r")

        bb.FinishAndStartBlock(TIf(cv, thenBlock, elseBlock), thenBlock)

        let thenVal = convertTerm ctx thn
        bb.Emit(SSet(resultVar, thenVal))
        bb.FinishAndStartBlock(TGoto joinBlock, elseBlock)

        let elseVal = convertTerm ctx els
        bb.Emit(SSet(resultVar, elseVal))
        bb.FinishAndStartBlock(TGoto joinBlock, joinBlock)

        AVar resultVar

    | C.TBlock(body) ->
        let breakTarget = bb.NewBlock()
        let resultVar = bb.FreshVar("block_r")
        let frame = BlockFrame(breakTarget, resultVar)
        let ctx' = { ctx with CtrlStack = frame :: ctx.CtrlStack }
        let bodyVal = convertTerm ctx' body
        bb.Emit(SSet(resultVar, bodyVal))
        bb.FinishAndStartBlock(TGoto breakTarget, breakTarget)
        AVar resultVar

    | C.TLoop(body) ->
        let loopHead = bb.NewBlock()
        let breakTarget = bb.NewBlock()
        let resultVar = bb.FreshVar("loop_r")
        let frame = LoopFrame(loopHead, breakTarget, resultVar)
        // Initialize result var before loop (for SSA: ensures definition dominates use)
        bb.Emit(SLet([resultVar], EAtom AUndefined))
        // Jump to loop header
        bb.FinishAndStartBlock(TGoto loopHead, loopHead)
        let ctx' = { ctx with CtrlStack = frame :: ctx.CtrlStack }
        let bodyVal = convertTerm ctx' body
        // Fall-through at end of body: go back to loop head (implicit continue)
        bb.Emit(SSet(resultVar, bodyVal))
        bb.FinishAndStartBlock(TGoto loopHead, breakTarget)
        AVar resultVar

    | C.TBreak(depth, values) ->
        if depth >= ctx.CtrlStack.Length then
            failwithf "TBreak depth %d exceeds CtrlStack length %d" depth ctx.CtrlStack.Length
        let frame = ctx.CtrlStack.[depth]
        let (target, resultVar) =
            match frame with
            | BlockFrame(bt, rv) -> (bt, rv)
            | LoopFrame(_, bt, rv) -> (bt, rv)
        if not values.IsEmpty then
            let v = exprToAtom ctx (List.head values)
            bb.Emit(SSet(resultVar, v))
        bb.FinishAndStartBlock(TGoto target, bb.NewBlock())
        AUndefined

    | C.TContinue(depth, _) ->
        if depth >= ctx.CtrlStack.Length then
            failwithf "TContinue depth %d exceeds CtrlStack length %d" depth ctx.CtrlStack.Length
        let frame = ctx.CtrlStack.[depth]
        let loopHead = match frame with
                       | LoopFrame(lh, _, _) -> lh
                       | BlockFrame _ -> failwith "Continue targets Block, not Loop"
        bb.FinishAndStartBlock(TGoto loopHead, bb.NewBlock())
        AUndefined

    | C.TReturn(values) ->
        let v = if values.IsEmpty then AUndefined
                else exprToAtom ctx (List.head values)
        match ctx.LetRecReturn with
        | Some info ->
            // Inside LetRec function body: set return value and jump to dispatch
            bb.Emit(SSet(info.RetValVar, v))
            bb.FinishAndStartBlock(TGoto info.DispatchBlock, bb.NewBlock())
            AUndefined
        | None ->
            bb.FinishAndStartBlock(TReturn v, bb.NewBlock())
            AUndefined

    | C.TLetRec(funs, body) ->
        let bindingInfos =
            funs |> List.map (fun f ->
                let info = {
                    EntryBlock = bb.NewBlock()
                    DispatchBlock = bb.NewBlock()
                    RetAddrVar = bb.FreshVar(f.Name + "_ra")
                    RetValVar = bb.FreshVar(f.Name + "_rv")
                    Params = f.Params
                    CallSites = ResizeArray()
                }
                (f.Name, info))
        let bindingMap = bindingInfos |> Map.ofList
        let innerCtx = { ctx with LetRecBindings = Map.foldBack Map.add bindingMap ctx.LetRecBindings }

        // Jump past binding bodies
        let mainBlock = bb.NewBlock()
        bb.FinishAndStartBlock(TGoto mainBlock, bb.NewBlock())

        // Emit each binding body — TReturn inside redirects to dispatch block
        for f in funs do
            let info = Map.find f.Name bindingMap
            let bodyCtx = { innerCtx with LetRecReturn = Some { RetValVar = info.RetValVar; DispatchBlock = info.DispatchBlock } }
            bb.FinishAndStartBlock(TGoto info.EntryBlock, info.EntryBlock)
            let result = convertTerm bodyCtx f.Body
            bb.Emit(SSet(info.RetValVar, result))
            bb.FinishAndStartBlock(TGoto info.DispatchBlock, bb.NewBlock())

        // Emit main body
        bb.FinishAndStartBlock(TGoto mainBlock, mainBlock)
        let mainResult = convertTerm innerCtx body

        // Build dispatch blocks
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

        bb.FinishAndStartBlock(TGoto afterBlock, afterBlock)
        mainResult

    | C.TTry(body, exnVar, handler) ->
        let joinBlock = bb.NewBlock()
        let resultVar = bb.FreshVar("try_r")
        let handlerBlock = bb.NewBlock()
        let exnPayloadVar = bb.FreshVar("_exnPayload")

        let tryInfo = { HandlerBlock = handlerBlock; PayloadVar = exnPayloadVar }
        let bodyCtx = { ctx with TryStack = tryInfo :: ctx.TryStack }
        let bodyVal = convertTerm bodyCtx body
        bb.Emit(SSet(resultVar, bodyVal))
        bb.FinishAndStartBlock(TGoto joinBlock, handlerBlock)

        // Bind exception variable
        bb.Emit(SSet(exnVar, AVar exnPayloadVar))
        let hVal = convertTerm ctx handler
        bb.Emit(SSet(resultVar, hVal))
        bb.FinishAndStartBlock(TGoto joinBlock, joinBlock)

        AVar resultVar

    | C.TThrow(tag, payload) ->
        match ctx.TryStack with
        | tryInfo :: _ ->
            let payloadVal =
                if payload.IsEmpty then AInt 0L
                else exprToAtom ctx (List.head payload)
            bb.Emit(SSet(tryInfo.PayloadVar, payloadVal))
            bb.FinishAndStartBlock(TGoto tryInfo.HandlerBlock, bb.NewBlock())
            AUndefined
        | [] ->
            let payloadAtoms = payload |> List.map (exprToAtom ctx)
            bb.FinishAndStartBlock(TThrow(tag, payloadAtoms), bb.NewBlock())
            AUndefined

    | C.TAwait(promise, asyncPromise, resultVar, cont) ->
        let p = exprToAtom ctx promise
        bb.Emit(SAwait(resultVar, p, asyncPromise))
        convertTerm ctx cont

    | C.TYield(value, genState, resultVar, cont) ->
        let v = exprToAtom ctx value
        bb.Emit(SYield(resultVar, v, genState))
        convertTerm ctx cont

// ============================================================================
// Entry points
// ============================================================================

let convertFunction (gen: FreshGen) (extras: ResizeArray<CoreFunDef>) (f: C.FunDef) : CoreFunDef =
    let bb = BlockBuilder(gen)
    let entryId = bb.CurrentBlockId
    let ctx = {
        Gen = gen
        Builder = bb
        CtrlStack = []
        TryStack = []
        ExtraFunctions = extras
        LetRecBindings = Map.empty
        LetRecReturn = None
    }
    let result = convertTerm ctx f.Body
    let _ = bb.Finish(THalt result)
    { Name = f.Name
      Params = f.Params
      Blocks = bb.GetBlocks()
      Entry = entryId }

let convert (m: C.Module) : CoreModule =
    let gen = FreshGen()
    let extras = ResizeArray<CoreFunDef>()
    let functions = m.Functions |> List.map (fun f ->
        try convertFunction gen extras f
        with ex ->
            eprintfn "[CoreToCFG] CRASH in function '%s': %s" f.Name ex.Message
            reraise())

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
        LetRecReturn = None
    }
    let mainResult = convertTerm mainCtx m.Main
    let _ = mainBb.Finish(THalt mainResult)

    { Functions = (functions @ Seq.toList extras @ Seq.toList mainExtras)
      MainBlocks = mainBb.GetBlocks()
      MainEntry = 0 }
