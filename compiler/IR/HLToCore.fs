/// HighLang → Core IR conversion
/// Structural tree-to-tree translation applying Expr/Stmt/Term discipline.
/// Key: HL is expression-oriented (everything returns a value).
/// Core separates Expr (pure), Stmt (effects), Term (control).
///
/// Strategy: convertTerm puts HL in tail/control position.
/// exprOf extracts a pure value, accumulating side-effect stmts.
module Js.IR.HLToCore

open Js.IR.Types
open Js.IR.Ident
open Js.IR.SemanticDomains
open System.Collections.Generic
module HL = Js.IR.HighLang
module C = Js.IR.Core

// ============================================================================
// Fresh name generator
// ============================================================================

type private FlowFrame = CheckRight of HL.Expr * HL.Expr | Cache of HL.Expr

/// The nodes HasControlFlow looks through: everything else answers by itself.
let inline private isFlowSpine (e: HL.Expr) =
    match e with
    | HL.Seq _ | HL.Let _ | HL.Set _ -> true
    | _ -> false

/// HasControlFlow of a node that is not a Seq, Let or Set.
let private isControlFlowNode (e: HL.Expr) =
    match e with
    | HL.IfTaggedBool _ | HL.IfRawBool _ | HL.Block _ | HL.Loop _
    | HL.Break _ | HL.Continue _ | HL.Return _ | HL.LetRec _
    | HL.Throw _ | HL.Try _ | HL.Lambda _ -> true
    | _ -> false

type FreshGen() =
    let mutable counter = 0
    let mutable sourceCounter = 2
    // Scoped sets with an undo log, as the renames: a persistent Set compared
    // identifiers through the generic comparer, boxing both at every step.
    let knownFunctions = System.Collections.Generic.HashSet<Ident>()
    let declaredVars = System.Collections.Generic.HashSet<Ident>()
    // (in declaredVars rather than knownFunctions, name, whether it was present)
    let setUndo = System.Collections.Generic.Stack<struct (bool * Ident * bool)>()
    let renames = System.Collections.Generic.Dictionary<Ident, Ident>()
    // Each scope saves a mark; undo writes in reverse, including repeated declarations.
    let renameUndo = System.Collections.Generic.Stack<struct (Ident * Ident voption)>()
    let scopeStack = System.Collections.Generic.Stack<struct (int * int)>()
    // Identity keys: the lowering pre-pass rebuilds nodes but shares their descendants.
    // The same suffix of a Seq/Let chain is queried at every parent; remembering
    // each answer makes that analysis linear rather than quadratic in chain length.
    let flowCache = System.Collections.Generic.Dictionary<HL.Expr, bool>(HashIdentity.Reference)
    let flowWork = Stack<FlowFrame>()
    member _.HasControlFlow(e: HL.Expr) =
        let mutable node = e
        let mutable visit = true
        let mutable result = false
        let mutable running = true
        while running do
            if visit then
                visit <- false
                match node with
                | HL.IfTaggedBool _ | HL.IfRawBool _ | HL.Block _ | HL.Loop _
                | HL.Break _ | HL.Continue _ | HL.Return _ | HL.LetRec _
                | HL.Throw _ | HL.Try _ | HL.Lambda _ -> result <- true
                // A node whose operands answer by themselves costs no more than a
                // cache lookup: answer it without hashing it (an identity hash is
                // costly the first time an object is hashed).
                | HL.Seq(a, b) | HL.Let(_, a, b) when not (isFlowSpine a) && not (isFlowSpine b) ->
                    result <- isControlFlowNode a || isControlFlowNode b
                | HL.Set(_, v) when not (isFlowSpine v) ->
                    result <- isControlFlowNode v
                | HL.Seq(a, b) | HL.Let(_, a, b) ->
                    match flowCache.TryGetValue node with
                    | true, hit -> result <- hit
                    | _ -> flowWork.Push(CheckRight(node, b)); node <- a; visit <- true
                | HL.Set(_, v) ->
                    match flowCache.TryGetValue node with
                    | true, hit -> result <- hit
                    | _ -> flowWork.Push(Cache node); node <- v; visit <- true
                | _ -> result <- false
            elif flowWork.Count = 0 then running <- false
            else
                match flowWork.Pop() with
                | CheckRight(parent, b) when not result ->
                    flowWork.Push(Cache parent); node <- b; visit <- true
                | CheckRight(parent, _) | Cache parent -> flowCache.Add(parent, result)
        result
    member _.Fresh(prefix: string) : Ident =
        counter <- counter + 1
        Ident.gen (prefix + "_" + string counter)
    member _.FreshSourceLike(v: Ident) : Ident =
        let fresh = Ident.renamed v (Ident.name v) sourceCounter
        sourceCounter <- sourceCounter + 1
        fresh
    member _.Lookup(name: Ident) =
        match renames.TryGetValue name with
        | true, fresh -> fresh
        | false, _ -> name
    member private _.AddTo(declared: bool, name: Ident) =
        if (if declared then declaredVars else knownFunctions).Add name && scopeStack.Count <> 0 then
            setUndo.Push(struct (declared, name, false))
    member private _.RemoveFrom(declared: bool, name: Ident) =
        if (if declared then declaredVars else knownFunctions).Remove name && scopeStack.Count <> 0 then
            setUndo.Push(struct (declared, name, true))
    member _.PushScope() = scopeStack.Push(struct (setUndo.Count, renameUndo.Count))
    member _.PopScope() =
        let struct (setMark, mark) = scopeStack.Pop()
        while setUndo.Count > setMark do
            let struct (declared, name, present) = setUndo.Pop()
            let set = if declared then declaredVars else knownFunctions
            if present then set.Add name |> ignore else set.Remove name |> ignore
        while renameUndo.Count > mark do
            let struct (name, previous) = renameUndo.Pop()
            match previous with
            | ValueSome fresh -> renames.[name] <- fresh
            | ValueNone -> renames.Remove name |> ignore
    member _.IsKnownFunction(name: Ident) = knownFunctions.Contains name
    member this.AddKnownFunction(name: Ident) = this.AddTo(false, name)
    /// Track a variable as declared (via HL.Let or function param).
    /// Removes the name from knownFunctions so params shadow letrec names.
    member this.DeclareVar(name: Ident) =
        let fresh =
            if Ident.isSource name then
                let fresh = this.FreshSourceLike name
                fresh
            else
                name
        if scopeStack.Count <> 0 then
            let previous =
                match renames.TryGetValue name with
                | true, old -> ValueSome old
                | false, _ -> ValueNone
            renameUndo.Push(struct (name, previous))
        renames.[name] <- fresh
        this.AddTo(true, fresh)
        this.RemoveFrom(false, name)
        this.RemoveFrom(false, fresh)
        fresh
    /// Check if a variable is declared (HL.Let, param, or LetRec function name).
    /// HL.Set to an undeclared variable should emit SLet (first definition).
    member this.IsDeclared(name: Ident) =
        let resolved = this.Lookup name
        declaredVars.Contains(resolved) || knownFunctions.Contains(name) || knownFunctions.Contains(resolved)
    member _.ScopeDepth = scopeStack.Count

// ============================================================================
// HL.Literal → Core.Expr
// ============================================================================

let litToExpr (lit: HL.Literal) : C.Expr =
    match lit with
    | HL.LInt n -> C.ELit n
    | HL.LFloat f -> C.EFloat f
    | HL.LBool b -> C.EBool b
    | HL.LString s -> C.EString s
    | HL.LNull -> C.ENull
    | HL.LUndefined -> C.EUndefined

// ============================================================================
// Helpers
// ============================================================================

/// Wrap a term with preceding statements
let wrapStmts (stmts: C.Stmt list) (term: C.Term) : C.Term =
    match stmts with
    | [] -> term
    | _ ->
        match term with
        | C.TSeq(existingStmts, innerTerm) -> C.TSeq(stmts @ existingStmts, innerTerm)
        | _ -> C.TSeq(stmts, term)

/// Local part of the simplicity test, for bottom-up analyses that already
/// know the answers for the immediate children.
let isSimpleNode = function
    | HL.Lit _ | HL.Var _ | HL.Op _ | HL.JsOp _ | HL.JsNewArray _
    | HL.SemanticBuiltin _ | HL.Intrinsic _ | HL.RuntimeCall _ | HL.JsCall _
    | HL.PlainClosureCall _ | HL.WasmCall _ | HL.Load _ | HL.JsPropGet _
    | HL.JsPropGetDyn _ | HL.ICGet _ -> true
    | _ -> false

/// Check if an HL expression is "simple" (no control flow, directly translatable to Expr)
let isSimple (e: HL.Expr) : bool =
    let work = Stack<HL.Expr>()
    work.Push e
    let mutable simple = true
    while simple && work.Count > 0 do
        let node = work.Pop()
        simple <- isSimpleNode node
        if simple then HL.pushChildrenReverse work.Push node
    simple


/// Replace all THalt(x) in a term with cont(x).
/// Used to graft continuations onto control-flow exits.
/// Does NOT recurse into TBlock/TLoop — those are self-contained and
/// produce their own result (via TBreak). Uses TSeqTerm to sequence them.
let replaceHalt (cont: C.Expr -> C.Term) (term: C.Term) : C.Term =
    let work = Stack<struct (bool * C.Term)>()
    let results = Stack<C.Term>()
    let visit t = work.Push(struct (false, t))
    visit term
    while work.Count <> 0 do
        let struct (finish, t) = work.Pop()
        if finish then
            let last = results.Pop()
            results.Push(
                match t with
                | C.TSeq(ss, _) -> C.TSeq(ss, last)
                | C.TSeqTerm(a, _) -> C.TSeqTerm(a, last)
                | C.TLetRec(fs, _) -> C.TLetRec(fs, last)
                | C.TIfTaggedBool(c, _, _) -> C.TIfTaggedBool(c, results.Pop(), last)
                | C.TIfRawBool(c, _, _) -> C.TIfRawBool(c, results.Pop(), last)
                | C.TTry(_, v, _) -> C.TTry(results.Pop(), v, last)
                | _ -> invalidOp "unexpected halt-replacement frame")
        else
            match t with
            | C.THalt e -> results.Push(cont e)
            | C.TBlock _ | C.TLoop _ -> results.Push(C.TSeqTerm(t, cont C.EUndefined))
            | C.TBreak _ | C.TContinue _ | C.TReturn _ | C.TThrow _ -> results.Push t
            | C.TSeq(_, b) | C.TSeqTerm(_, b) | C.TLetRec(_, b) ->
                work.Push(struct (true, t)); visit b
            | C.TIfTaggedBool(_, a, b) | C.TIfRawBool(_, a, b) | C.TTry(a, _, b) ->
                work.Push(struct (true, t)); visit b; visit a
    results.Pop()

/// A language pack's HighLang builtins that are not runtime calls but lower straight to Core
/// expressions over the converted operands (the F# pack's arithmetic). Set by Backend.install.
let mutable packBuiltinLowering : SemanticBuiltinRef -> C.Expr list -> C.Expr option = fun _ _ -> None

let wrapBinds (binds: (Ident * HL.Expr) list) (e: HL.Expr) : HL.Expr =
    (e, List.rev binds) ||> List.fold (fun body (n, rhs) -> HL.Let([n], rhs, body))

type private LiftFrame =
    | LiftVisit of HL.Expr * asArgument:bool
    | LiftFinish of HL.Expr * asArgument:bool * first:int * revision:int

/// Publish an argument's fresh name immediately after lowering it (before the next
/// sibling). Finish frames consume a contiguous window of child results.
let liftCF (gen: FreshGen) (e: HL.Expr) : HL.Expr =
    let work = Stack<LiftFrame>()
    let results = ResizeArray<struct (HL.Expr * (Ident * HL.Expr) voption)>()
    let mutable revision = 0
    let visit arg node = work.Push(LiftVisit(node, arg))
    let publish arg node =
        if arg && gen.HasControlFlow node then
            let tmp = gen.Fresh "_cf"
            revision <- revision + 1
            results.Add(struct (HL.Var tmp, ValueSome(tmp, node)))
        else
            results.Add(struct (node, ValueNone))
    visit false e
    while work.Count <> 0 do
        match work.Pop() with
        | LiftVisit(node, arg) ->
            match node with
            | HL.Lit _ | HL.Var _ | HL.Continue _ | HL.Lambda _ -> publish arg node
            | _ ->
                work.Push(LiftFinish(node, arg, results.Count, revision))
                match node with
                | HL.IfTaggedBool(c, t, f) | HL.IfRawBool(c, t, f) ->
                    visit false f; visit false t; visit true c
                | HL.Let _ | HL.Set _ | HL.LetRec _ | HL.Seq _ | HL.Block _ | HL.Loop _ | HL.Try _ ->
                    HL.pushChildrenReverse (visit false) node
                | _ -> HL.pushChildrenReverse (visit true) node
        | LiftFinish(node, arg, first, before) ->
            let mutable rebuilt = node
            if before <> revision then
                let mutable i = first
                rebuilt <- HL.mapImmediate (fun _ ->
                    let struct (v, _) = results.[i]
                    i <- i + 1
                    v) node
                for j = results.Count - 1 downto first do
                    match results.[j] with
                    | struct (_, ValueSome(n, rhs)) -> rebuilt <- HL.Let([n], rhs, rebuilt)
                    | _ -> ()
            results.RemoveRange(first, results.Count - first)
            publish arg rebuilt
    let struct (result, _) = results.[0]
    result

let liftArg (gen: FreshGen) (e: HL.Expr) : HL.Expr * (Ident * HL.Expr) list =
    let v = liftCF gen e
    if gen.HasControlFlow v then
        let tmp = gen.Fresh "_cf"
        HL.Var tmp, [tmp, v]
    else v, []

let liftArgs (gen: FreshGen) (args: HL.Expr list) : HL.Expr list * (Ident * HL.Expr) list =
    let results = List.map (liftArg gen) args
    List.map fst results, List.collect snd results

// ============================================================================
// HL.Expr → (Core.Stmt list, Core.Expr)
// Returns accumulated side-effect stmts + the pure result expression.
// Used for expressions in value position (arguments, RHS of let, etc.)
// ============================================================================

type private ValueFrame =
    | ValueVisit of HL.Expr * discard:bool
    | FinishValue of HL.Expr * discard:bool * directJsCall:bool
    | EnterBinding of Ident * HL.Expr * discard:bool
    | LeaveBinding
    | FinishSet of Ident * discard:bool

/// Value and effect positions share a left-to-right statement sink. In particular,
/// finishing a deeply nested operand never copies its accumulated statements.
type private ValueLowerer(gen: FreshGen) =
    let work = Stack<ValueFrame>()
    let values = Stack<C.Expr>()
    let mutable stmts = []
    let emit s = stmts <- s :: stmts
    let takeStmts () =
        let result = List.rev stmts
        stmts <- []
        result
    let publish discard value =
        if not discard then values.Push value
        else
            match value with
            | C.ELit _ | C.EFloat _ | C.EString _ | C.EBool _ | C.EVar _ | C.ENull | C.EUndefined -> ()
            | _ -> emit (C.SDo value)
    let popArgs xs = ([], xs) ||> List.fold (fun acc _ -> values.Pop() :: acc)
    let visit discard node = work.Push(ValueVisit(node, discard))
    let lower discard node =
        visit discard node
        while work.Count <> 0 do
            match work.Pop() with
            | ValueVisit(e, discard) ->
                match e with
                | HL.Lit lit -> publish discard (litToExpr lit)
                | HL.Var x ->
                    publish discard (if gen.IsKnownFunction x then C.EFuncAddr x else C.EVar(gen.Lookup x))
                | HL.Let(ns, rhs, body) when not (gen.HasControlFlow rhs) && not (gen.HasControlFlow body) ->
                    work.Push(EnterBinding(List.head ns, body, discard))
                    visit false rhs
                | HL.Set(n, rhs) when not (gen.HasControlFlow rhs) ->
                    work.Push(FinishSet(n, discard)); visit false rhs
                | HL.Seq(a, b) when not (gen.HasControlFlow a) && (not discard || not (gen.HasControlFlow b)) ->
                    visit discard b; visit true a
                | HL.Lambda _ when not discard -> failwith "Lambda should be closure-converted before HLToCore"
                | HL.Let _ | HL.Set _ | HL.Seq _ | HL.Lambda _ | HL.IfTaggedBool _ | HL.IfRawBool _
                | HL.Block _ | HL.Loop _ | HL.Break _ | HL.Continue _ | HL.Return _ | HL.LetRec _ | HL.Throw _ | HL.Try _ ->
                    if discard then failwithf "stmtsOf: unexpected control flow in %A (should be handled by convertTerm)" (e.GetType().Name)
                    else failwithf "Control flow in value position: %A (should be handled by convertTerm)" (e.GetType().Name)
                | _ ->
                    let direct = match e with HL.JsCall(HL.Var n, _) -> gen.IsKnownFunction n | _ -> false
                    work.Push(FinishValue(e, discard, direct))
                    HL.pushChildrenReverse (visit false) e
            | EnterBinding(n, body, discard) ->
                gen.PushScope()
                emit (C.SLet(gen.DeclareVar n, values.Pop()))
                work.Push LeaveBinding
                visit discard body
            | LeaveBinding -> gen.PopScope()
            | FinishSet(n, discard) ->
                let rhs = values.Pop()
                let declared = gen.IsDeclared n
                let n = if declared then gen.Lookup n else gen.DeclareVar n
                emit (if declared then C.SSet(n, rhs) else C.SLet(n, rhs))
                if not discard then values.Push(C.EVar n)
            | FinishValue(e, discard, direct) ->
                let result =
                    match e with
                    | HL.Op(op, xs) -> C.EPrim(op, popArgs xs)
                    | HL.JsOp(op, xs) -> C.EJsPrim(op, popArgs xs)
                    | HL.Load(w, k, _) -> C.ELoad(w, k, values.Pop())
                    | HL.JsPropGet(_, p) -> C.EJsPropGet(values.Pop(), p)
                    | HL.JsPropGetDyn _ ->
                        let k = values.Pop()
                        C.EJsPropGetDyn(values.Pop(), k)
                    | HL.ICGet(_, h, ic) -> C.EICGet(values.Pop(), h, ic)
                    | HL.JsNewArray xs -> C.EJsNewArray(popArgs xs)
                    | HL.RuntimeCall(_, xs) | HL.JsCall(_, xs) | HL.PlainClosureCall(_, xs) | HL.WasmCall(_, xs) ->
                        let args = popArgs xs
                        let f = values.Pop()
                        match e with
                        | HL.RuntimeCall _ -> C.ERuntimeCall(f, args)
                        | HL.JsCall _ when direct -> C.EJsCall(f, args)
                        | HL.JsCall _ -> C.EJsClosureCall(f, args)
                        | HL.PlainClosureCall _ -> C.EPlainClosureCall(f, args, ValueNone)
                        | _ -> C.ECall(f, args)
                    | HL.SemanticBuiltin(b, xs) ->
                        let args = popArgs xs
                        match packBuiltinLowering b args with Some v -> v | None -> C.ESemanticBuiltin(b, args)
                    | HL.Intrinsic(i, xs) -> C.EIntrinsic(i, popArgs xs)
                    | HL.Store(w, _, _) ->
                        let v = values.Pop()
                        emit (C.SStore(w, values.Pop(), v))
                        C.ELit 0L
                    | HL.JsPropSet _ | HL.JsPropSetDyn _ ->
                        let v = values.Pop()
                        let v =
                            if discard then v else
                            let tmp = gen.Fresh "_v"
                            emit (C.SLet(tmp, v))
                            C.EVar tmp
                        match e with
                        | HL.JsPropSet(_, p, _) -> emit (C.SJsPropSet(values.Pop(), p, v))
                        | _ ->
                            let k = values.Pop()
                            emit (C.SJsPropSetDyn(values.Pop(), k, v))
                        v
                    | _ -> invalidOp "unexpected value frame"
                // Discarded property stores are already complete statements, even
                // when their RHS is a call (do not emit that call a second time).
                match e with
                | HL.JsPropSet _ | HL.JsPropSetDyn _ when discard -> ()
                | _ -> publish discard result
    member _.Expr e =
        lower false e
        takeStmts(), values.Pop()
    member _.Args xs =
        let args = xs |> List.map (fun e -> lower false e; values.Pop())
        takeStmts(), args
    member _.Stmts e =
        lower true e
        takeStmts()

let exprOf gen e = ValueLowerer(gen).Expr e
let argsOf gen args = ValueLowerer(gen).Args args
let stmtsOf gen e = ValueLowerer(gen).Stmts e

// ============================================================================
// HL.Expr → Core.Term (tail / control position)
// ============================================================================

let convertCatchChain (_gen: FreshGen) (catches: (int * Ident list * C.Term) list)
                      (catchAll: C.Term option) (tagVar: Ident) : C.Term =
    let mutable term = match catchAll with Some h -> h | None -> C.TThrow(-1, [C.EVar tagVar])
    for tag, binds, handler in List.rev catches do
        let cmp = C.EPrim(ICmp(W64, Eq), [C.EVar tagVar; C.ELit(int64 tag)])
        let assigns = binds |> List.mapi (fun i n ->
            C.SSet(n, C.ESemanticBuiltin(HL.semanticBuiltinRef RuntimeSemantics "get_exn_payload", [C.ELit(int64 i)])))
        term <- C.TIfRawBool(cmp, wrapStmts assigns handler, term)
    term

type private TermFrame =
    | TermVisit of loopTail:bool * HL.Expr
    | Prepend of C.Stmt list
    | PopScope
    | AfterLetRhs of Ident * loopTail:bool * HL.Expr
    | AfterSetRhs of Ident * declared:bool * loopTail:bool
    | DiscardLeft of loopTail:bool * HL.Expr
    | JoinTerms of C.Term
    | Branch of tagged:bool * C.Expr * C.Stmt list
    | FinishBlock of loop:bool
    | StartFun of Ident * HL.Params * Ident option * HL.Expr * ResizeArray<C.FunDef>
    | FinishFun of Ident * Ident list * Ident option * FunConv * ResizeArray<C.FunDef>
    | FinishGroup of ResizeArray<C.FunDef>
    | StartCatch of int * Ident list * HL.Expr * ResizeArray<int * Ident list * C.Term>
    | FinishCatch of int * Ident list * ResizeArray<int * Ident list * C.Term>
    | FinishTry of Ident * ResizeArray<int * Ident list * C.Term> * hasFallback:bool

let private lowerTerm gen loopTail root =
    let values = ValueLowerer(gen)
    let work = Stack<TermFrame>()
    let terms = Stack<C.Term>()
    let visit loop e = work.Push(TermVisit(loop, e))
    let tail loop e = if loop then C.TContinue(0, []) else C.THalt e
    let write n declared v = if declared then C.SSet(n, v) else C.SLet(n, v)
    let assign n declared v = wrapStmts [write n declared v] (C.THalt C.EUndefined)
    let discard = function
        | C.ELit _ | C.EVar _ | C.EUndefined -> C.THalt C.EUndefined
        | v -> wrapStmts [C.SDo v] (C.THalt C.EUndefined)
    let prepend ss = if not (List.isEmpty ss) then work.Push(Prepend ss)
    visit loopTail root
    while work.Count <> 0 do
        match work.Pop() with
        | TermVisit(loop, e) ->
            match e with
            | HL.Let(ns, rhs, body) ->
                let n = List.head ns
                if gen.HasControlFlow rhs then
                    work.Push(AfterLetRhs(n, loop, body)); visit false rhs
                else
                    let ss, v = values.Expr rhs
                    gen.PushScope()
                    prepend (ss @ [C.SLet(gen.DeclareVar n, v)])
                    work.Push PopScope
                    visit loop body
            | HL.Set(n, rhs) ->
                let declared = gen.IsDeclared n
                if gen.HasControlFlow rhs then
                    work.Push(AfterSetRhs(n, declared, loop)); visit false rhs
                else
                    let ss, v = values.Expr rhs
                    let n = if declared then gen.Lookup n else gen.DeclareVar n
                    terms.Push(wrapStmts (ss @ [write n declared v]) (tail loop (C.EVar n)))
            | HL.Seq(a, b) ->
                if gen.HasControlFlow a then
                    work.Push(DiscardLeft(loop, b)); visit false a
                else
                    prepend (values.Stmts a)
                    visit loop b
            | HL.IfTaggedBool(c, a, b) | HL.IfRawBool(c, a, b) ->
                let ss, v = values.Expr c
                let tagged = match e with HL.IfTaggedBool _ -> true | _ -> false
                work.Push(Branch(tagged, v, ss))
                visit loop b; visit loop a
            | HL.Block b -> work.Push(FinishBlock false); visit false b
            | HL.Loop b -> work.Push(FinishBlock true); visit true b
            | HL.Continue d -> terms.Push(C.TContinue(d, []))
            | HL.Break(_, xs) | HL.Return xs | HL.Throw(_, xs) ->
                let ss, args = values.Args xs
                let t = match e with HL.Break(d, _) -> C.TBreak(d, args) | HL.Throw(d, _) -> C.TThrow(d, args) | _ -> C.TReturn args
                terms.Push(wrapStmts ss t)
            | HL.LetRec(fs, body) ->
                let defs = ResizeArray<C.FunDef>()
                gen.PushScope()
                for n, _, _, _ in fs do gen.AddKnownFunction n
                work.Push(FinishGroup defs)
                visit false body
                for n, ps, rest, b in List.rev fs do work.Push(StartFun(n, ps, rest, b, defs))
            | HL.Try(body, cs, fallback) ->
                let exnVar = gen.Fresh "_exn" |> Ident.withKind ValueKind.Value
                let handlers = ResizeArray<_>()
                work.Push(FinishTry(exnVar, handlers, Option.isSome fallback))
                Option.iter (visit false) fallback
                for tag, ns, h in List.rev cs do work.Push(StartCatch(tag, ns, h, handlers))
                visit false body
            | HL.JsPropSet(o, prop, v) ->
                let s1, o = values.Expr o
                let s2, v = values.Expr v
                terms.Push(wrapStmts (s1 @ s2 @ [C.SJsPropSet(o, prop, v)]) (tail loop v))
            | HL.JsPropSetDyn(o, k, v) ->
                let s1, o = values.Expr o
                let s2, k = values.Expr k
                let s3, v = values.Expr v
                terms.Push(wrapStmts (s1 @ s2 @ s3 @ [C.SJsPropSetDyn(o, k, v)]) (tail loop v))
            | _ ->
                let ss, v = values.Expr e
                terms.Push(wrapStmts ss (tail loop v))
        | AfterLetRhs(n, loop, body) ->
            gen.PushScope()
            let n = gen.DeclareVar n
            let rhs = replaceHalt (assign n true) (terms.Pop())
            prepend [C.SLet(n, C.EUndefined)]
            work.Push(JoinTerms rhs)
            work.Push PopScope
            visit loop body
        | AfterSetRhs(n, declared, loop) ->
            let n = if declared then gen.Lookup n else gen.DeclareVar n
            let rhs = replaceHalt (assign n declared) (terms.Pop())
            terms.Push(C.TSeqTerm(rhs, tail loop (C.EVar n)))
        | DiscardLeft(loop, b) ->
            work.Push(JoinTerms(replaceHalt discard (terms.Pop())))
            visit loop b
        | JoinTerms a -> terms.Push(C.TSeqTerm(a, terms.Pop()))
        | PopScope -> gen.PopScope()
        | Prepend ss -> terms.Push(wrapStmts ss (terms.Pop()))
        | FinishBlock loop ->
            let b = terms.Pop()
            terms.Push(if loop then C.TLoop b else C.TBlock b)
        | Branch(tagged, c, ss) ->
            let b = terms.Pop()
            let a = terms.Pop()
            terms.Push(wrapStmts ss (if tagged then C.TIfTaggedBool(c, a, b) else C.TIfRawBool(c, a, b)))
        | StartFun(n, ps, rest, b, defs) ->
            gen.PushScope()
            let args = HL.Params.all ps |> List.map gen.DeclareVar
            let rest = Option.map gen.DeclareVar rest
            work.Push(FinishFun(n, args, rest, HL.Params.conv ps, defs))
            visit false b
        | FinishFun(n, ps, rest, conv, defs) ->
            gen.PopScope()
            defs.Add { Name = n; Params = ps; Rest = rest; Conv = conv; Body = terms.Pop() }
        | FinishGroup defs ->
            gen.PopScope()
            terms.Push(C.TLetRec(List.ofSeq defs, terms.Pop()))
        | StartCatch(tag, ns, h, handlers) ->
            gen.PushScope()
            work.Push(FinishCatch(tag, List.map gen.DeclareVar ns, handlers))
            visit false h
        | FinishCatch(tag, ns, handlers) ->
            gen.PopScope()
            handlers.Add(tag, ns, terms.Pop())
        | FinishTry(exnVar, handlers, hasFallback) ->
            let fallback = if hasFallback then Some(terms.Pop()) else None
            let cs = List.ofSeq handlers
            let handler =
                match cs, fallback with
                | [_, ns, h], None -> wrapStmts (List.map (fun n -> C.SSet(n, C.EVar exnVar)) ns) h
                | [], Some h -> h
                | _ ->
                    let tag = gen.Fresh "exn_tag" |> Ident.withKind ValueKind.Int
                    let get = C.ESemanticBuiltin(HL.semanticBuiltinRef RuntimeSemantics "get_exn_tag", [])
                    wrapStmts [C.SLet(tag, get)] (convertCatchChain gen cs fallback tag)
            let preDefs = cs |> List.collect (fun (_, ns, _) -> List.map (fun n -> C.SLet(n, C.EUndefined)) ns)
            terms.Push(wrapStmts preDefs (C.TTry(terms.Pop(), exnVar, handler)))
    terms.Pop()

let convertTerm gen e = lowerTerm gen false e
let convertTermLoop gen e = lowerTerm gen true e
let convertTry gen body catches catchAll = convertTerm gen (HL.Try(body, catches, catchAll))

let convert (m: HL.Module) : C.Module =
    let main = HL.requireCoreBoundarySemantics "HLToCore" m.Main
    let gen = FreshGen()
    { C.Module.Main = convertTerm gen (liftCF gen main) }
