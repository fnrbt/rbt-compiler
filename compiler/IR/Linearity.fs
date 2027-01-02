/// CpsExpr -> LExpr + Real Affine / Single-Use & Escape Analysis.
///
/// Variable names carry over from CPS unchanged (without redundant dup/drop nodes),
/// and this module provides exact, sound usage-multiplicity (`Zero | One | Many`)
/// and escape analysis (`LocalNonEscaping | ContOnly | Escaping`) plus a structural
/// soundness verifier over `LExpr` and `LProgram` for downstream functional passes
/// (worker/wrapper unboxing, SROA, non-escaping stack allocation, and LowIR lowering).
module Js.IR.Linearity

open Js.IR.Ident
open Js.IR.CpsConvert
open Js.IR.Types
open Js.IR.SemanticDomains
open System.Collections.Generic

// ============================================================================
// Linear CPS IR (CpsExpr + linearity nodes)
// ============================================================================

/// Lambda/continuation classification (mirrored from CpsConvert)
type LambdaKind =
    | OneShot      // Administrative: join points, loops - stack/inline
    /// Stored or returned: lifted into a function reached through a heap
    /// closure. `hasEnv` states that the continuation's first parameter is its
    /// closure environment (set where the env parameter is introduced).
    | Escaping of hasEnv: bool

/// Linear CPS values
type LValue =
    | LConst of int64
    | LVar of Ident

/// Linear CPS primitives
type LPrim =
    | LOp of Js.IR.Types.Op
    | LJsOp of Js.IR.Types.JsOp
    | LBuiltin of string
    | LSemanticBuiltin of HighLang.SemanticBuiltinRef
    | LIntrinsic of Js.IR.Types.Intrinsic

let lprimSemanticDomain = function
    | LOp _
    | LIntrinsic _ -> MachineSemantics
    | LJsOp _ -> JavaScriptSemantics
    | LBuiltin _ -> UnknownSemantics
    | LSemanticBuiltin builtin -> builtin.Domain

let lprimBuiltinName = function
    | LBuiltin name -> Some name
    | LSemanticBuiltin builtin -> Some builtin.Name
    | _ -> None

let (|BuiltinName|_|) prim =
    lprimBuiltinName prim

let lprimSemanticDomainMismatches context prim =
    SemanticDomains.semanticDomainMismatchErrors
        HighLang.builtinSemanticDomain
        context
        (Some "Linear")
        (function LBuiltin name -> Some name | _ -> None)
        (function LSemanticBuiltin builtin -> Some builtin | _ -> None)
        prim

let requireLPrimSemanticDomain context prim =
    match lprimSemanticDomainMismatches context prim with
    | [] -> prim
    | errors ->
        failwithf "Linear semantic builtin validation failed for %s:\n%s" context (String.concat "\n" errors)

/// Linear CPS expressions
type LExpr =
    // Bind value
    | LLetVal of var: Ident * value: LValue * body: LExpr

    // Primitive operation
    | LLetPrim of var: Ident * prim: LPrim * args: LValue list * body: LExpr

    // Memory operations
    | LLetLoad of var: Ident * width: Js.IR.Types.Width * kind: Js.IR.Types.LoadKind * ptr: LValue * body: LExpr
    | LStore of width: Js.IR.Types.Width * ptr: LValue * value: LValue * body: LExpr

    // Box operations (will lower to memory)
    | LLetAllocBox of var: Ident * initial: LValue * body: LExpr
    | LLetLoadBox of var: Ident * box: LValue * body: LExpr
    | LStoreBox of box: LValue * value: LValue * body: LExpr

    // Closure operations (will lower to memory)
    | LLetMakeClosure of var: Ident * funcName: Ident * captures: LValue list * body: LExpr
    | LLetEnvGet of var: Ident * env: Ident * slot: int * body: LExpr

    // JS structural
    | LLetJsPropGet of var: Ident * obj: LValue * prop: string * body: LExpr
    | LJsPropSet of obj: LValue * prop: string * value: LValue * body: LExpr
    | LLetJsPropGetDyn of var: Ident * obj: LValue * key: LValue * body: LExpr
    | LJsPropSetDyn of obj: LValue * key: LValue * value: LValue * body: LExpr
    | LLetJsNewArray of var: Ident * elems: LValue list * body: LExpr
    | LLetFuncAddr of var: Ident * funcName: Ident * body: LExpr
    | LLetICGet of var: Ident * obj: LValue * propHash: int64 * icDataAddr: int64 * body: LExpr

    // Continuation definition and application
    | LLetCont of name: Ident * params: Ident list * kind: LambdaKind * contBody: LExpr * body: LExpr
    | LAppCont of cont: Ident * args: LValue list

    // Conditional
    | LIfTaggedBool of cond: LValue * thn: LExpr * els: LExpr
    | LIfRawBool of cond: LValue * thn: LExpr * els: LExpr

    // Calls
    | LCall of var: Ident * func: Ident * args: LValue list * body: LExpr
    | LCallIndirect of var: Ident * addr: LValue * args: LValue list * body: LExpr
    | LJsCall of var: Ident * func: Ident * args: LValue list * body: LExpr
    | LJsCallIndirect of var: Ident * addr: LValue * args: LValue list * body: LExpr
    | LJsClosureCall of var: Ident * closure: LValue * args: LValue list * body: LExpr
    | LInternalClosureCall of var: Ident * closure: LValue * args: LValue list * body: LExpr

    // Exception handling
    | LPushCatch of handler: Ident * body: LExpr
    | LPopCatch of body: LExpr
    | LTry of body: LExpr
           * catches: (int * Ident list * LExpr) list
           * catchAll: LExpr option
    | LThrow of tag: int * payload: LValue list

    // Symmetric continuation tiering (guard fail / OSR-up / deopt-down)
    | LGuard of cond: LValue * siteId: int * liveArgs: LValue list * body: LExpr
    | LTransfer of siteId: int * liveArgs: LValue list

    // Halt
    | LHalt of LValue

/// Linear function definition
type LFunDef = {
    Name: Ident
    /// [this]? @ [env]? @ ordinary parameters @ lambda-lifted captures, as `Conv` states.
    Params: Ident list
    /// Which leading parameters are the receiver / the closure environment.
    Conv: FunConv
    Body: LExpr
}

/// Linear program
type LProgram = {
    Functions: LFunDef list
    Main: LExpr
}

// ============================================================================
// Language-pack extension point
// ============================================================================

/// A whole-program pass over the linear IR supplied by a language pack
/// (see Js.IR.Backend.install). The generic pipeline runs none.
type ProgramPass = {
    Name: string
    Run: LProgram -> LProgram
}

/// Pack passes run, in list order, on the freshly linearized program.
let mutable packProgramPasses : ProgramPass list = []

// ============================================================================
// Free variable collection for LExpr (syntactic - no analysis needed)
// ============================================================================

type private FreeVarWork =
    | VisitFree of LExpr
    | FinishBinding of Ident option * Set<Ident>
    | RemoveParams of Ident list
    | FinishCont
    | FinishIf of Set<Ident>
    | FinishTry of handlerCount: int * hasCatchAll: bool

/// Fold each subtree exactly once. Keep the order of set operations: equal
/// identifiers may carry different kind annotations at different occurrences.
let freeVarsL (e: LExpr) : Set<Ident> =
    let freeValue v =
        match v with
        | LVar x -> Set.singleton x
        | LConst _ -> Set.empty

    let freeValues vs = vs |> List.map freeValue |> Set.unionMany

    let work = Stack<FreeVarWork>()
    let results = Stack<Set<Ident>>()
    let step bound uses body =
        work.Push(FinishBinding(bound, uses))
        work.Push(VisitFree body)
    let visit cur =
        match cur with
        | LLetVal(var, value, body) -> step (Some var) (freeValue value) body
        | LLetPrim(var, _, args, body) -> step (Some var) (freeValues args) body
        | LLetLoad(var, _, _, ptr, body) -> step (Some var) (freeValue ptr) body
        | LStore(_, ptr, value, body) -> step None (Set.union (freeValue ptr) (freeValue value)) body
        | LLetAllocBox(var, initial, body) -> step (Some var) (freeValue initial) body
        | LLetLoadBox(var, box, body) -> step (Some var) (freeValue box) body
        | LStoreBox(box, value, body) -> step None (Set.union (freeValue box) (freeValue value)) body
        | LLetMakeClosure(var, _, captures, body) -> step (Some var) (freeValues captures) body
        | LLetEnvGet(var, env, _, body) -> step (Some var) (Set.singleton env) body
        | LLetJsPropGet(var, obj, _, body) -> step (Some var) (freeValue obj) body
        | LJsPropSet(obj, _, value, body) -> step None (Set.union (freeValue obj) (freeValue value)) body
        | LLetJsPropGetDyn(var, obj, key, body) -> step (Some var) (Set.union (freeValue obj) (freeValue key)) body
        | LJsPropSetDyn(obj, key, value, body) ->
            step None (Set.unionMany [freeValue obj; freeValue key; freeValue value]) body
        | LLetJsNewArray(var, elems, body) -> step (Some var) (freeValues elems) body
        | LLetFuncAddr(var, _, body) -> step (Some var) Set.empty body
        | LLetICGet(var, obj, _, _, body) -> step (Some var) (freeValue obj) body
        | LPushCatch(_, body)
        | LPopCatch body -> work.Push(VisitFree body)
        | LGuard(cond, _, liveArgs, body) ->
            step None (Set.union (freeValue cond) (freeValues liveArgs)) body
        | LLetCont(_, pars, _, contBody, body) ->
            work.Push(FinishCont)
            work.Push(VisitFree body)
            work.Push(RemoveParams pars)
            work.Push(VisitFree contBody)
        | LCall(var, _, args, body)
        | LJsCall(var, _, args, body) -> step (Some var) (freeValues args) body
        | LCallIndirect(var, addr, args, body)
        | LJsCallIndirect(var, addr, args, body)
        | LJsClosureCall(var, addr, args, body)
        | LInternalClosureCall(var, addr, args, body) ->
            step (Some var) (Set.union (freeValue addr) (freeValues args)) body
        | LAppCont(_, args) -> results.Push(freeValues args)
        | LIfTaggedBool(cond, thn, els)
        | LIfRawBool(cond, thn, els) ->
            work.Push(FinishIf(freeValue cond))
            work.Push(VisitFree els)
            work.Push(VisitFree thn)
        | LTry(body, catches, catchAll) ->
            work.Push(FinishTry(catches.Length, catchAll.IsSome))
            catchAll |> Option.iter (fun h -> work.Push(VisitFree h))
            for _, pars, h in List.rev catches do
                work.Push(RemoveParams pars)
                work.Push(VisitFree h)
            work.Push(VisitFree body)
        | LThrow(_, payload) -> results.Push(freeValues payload)
        | LTransfer(_, liveArgs) -> results.Push(freeValues liveArgs)
        | LHalt v -> results.Push(freeValue v)

    work.Push(VisitFree e)
    while work.Count > 0 do
        match work.Pop() with
        | VisitFree expr -> visit expr
        | FinishBinding(bound, uses) ->
            let body = results.Pop()
            results.Push(Set.union uses (match bound with Some v -> Set.remove v body | None -> body))
        | RemoveParams pars -> results.Push(Set.difference (results.Pop()) (Set.ofList pars))
        | FinishCont ->
            let body = results.Pop()
            results.Push(Set.union (results.Pop()) body)
        | FinishIf cond ->
            let els = results.Pop()
            results.Push(Set.unionMany [cond; results.Pop(); els])
        | FinishTry(count, hasCatchAll) ->
            let catchAll = if hasCatchAll then results.Pop() else Set.empty
            let mutable catches = []
            for _ = 1 to count do catches <- results.Pop() :: catches
            results.Push(Set.unionMany (results.Pop() :: catchAll :: catches))
    results.Pop()

[<Struct>]
type private ScanWork =
    | ScanExpr of node: LExpr
    | ScanHandlers of remaining: (int * Ident list * LExpr) list

/// Source-order preorder. The shallow variant follows the continuation's
/// enclosing body but not its definition (which has its own environment).
let internal existsLExpr includeDefinitions predicate (expr: LExpr) =
    let work = Stack<ScanWork>()
    let push node = work.Push(ScanExpr node)
    let mutable found = false
    let visit node =
        if predicate node then found <- true
        else
          match node with
          | LLetEnvGet(_, _, _, body)
          | LLetVal(_, _, body)
          | LLetPrim(_, _, _, body)
          | LLetLoad(_, _, _, _, body)
          | LStore(_, _, _, body)
          | LLetAllocBox(_, _, body)
          | LLetLoadBox(_, _, body)
          | LStoreBox(_, _, body)
          | LLetMakeClosure(_, _, _, body)
          | LLetJsPropGet(_, _, _, body)
          | LJsPropSet(_, _, _, body)
          | LLetJsPropGetDyn(_, _, _, body)
          | LJsPropSetDyn(_, _, _, body)
          | LLetJsNewArray(_, _, body)
          | LLetFuncAddr(_, _, body)
          | LLetICGet(_, _, _, _, body)
          | LCall(_, _, _, body)
          | LCallIndirect(_, _, _, body)
          | LJsCall(_, _, _, body)
          | LJsCallIndirect(_, _, _, body)
          | LJsClosureCall(_, _, _, body)
          | LInternalClosureCall(_, _, _, body)
          | LPushCatch(_, body)
          | LPopCatch body -> push body
          | LGuard(_, _, _, body) -> push body
          | LLetCont(_, _, _, contBody, body) ->
              push body
              if includeDefinitions then push contBody
          | LIfTaggedBool(_, thn, els)
          | LIfRawBool(_, thn, els) ->
              push els
              push thn
          | LTry(body, catches, catchAll) ->
              catchAll |> Option.iter push
              if not catches.IsEmpty then work.Push(ScanHandlers catches)
              push body
          | LAppCont _ | LThrow _ | LTransfer _ | LHalt _ -> ()
    push expr
    while not found && work.Count > 0 do
        match work.Pop() with
        | ScanExpr node -> visit node
        | ScanHandlers((_, _, handler) :: rest) ->
            if not rest.IsEmpty then work.Push(ScanHandlers rest)
            visit handler
        | ScanHandlers [] -> ()
    found

let iterLExpr action expr =
    existsLExpr true (fun node -> action node; false) expr |> ignore

let private containsEnvGet expr =
    existsLExpr false (function LLetEnvGet _ -> true | _ -> false) expr

let private readsClosureEnv expr =
    existsLExpr true (function LLetEnvGet(_, env, _, _) -> env = Ident.closureEnv | _ -> false) expr

/// A function's convention and parameters as declared, except that a function
/// whose body reads the closure environment without having it in scope gets an
/// env parameter here, and its convention says so. (A function that receives
/// the environment as an ordinary parameter - a lambda-lifted capture - keeps
/// its declared convention.)
let private resolveEnvParam (conv: FunConv) (pars: Ident list) (body: LExpr) : FunConv * Ident list =
    if conv.HasEnv then
        conv, pars
    elif readsClosureEnv body && not (List.contains Ident.closureEnv pars) then
        FunConv.addEnv Ident.closureEnv conv pars
    else
        conv, pars

// ============================================================================
// Linearization transformation
// ============================================================================

type FreshGen() =
    let mutable counter = 0
    member _.Fresh(prefix: string) : Ident =
        counter <- counter + 1
        Ident.gen (prefix + "_" + string counter)

/// Context for the CPS -> L translation
type LinearCtx = {
    Fresh: FreshGen
    /// Functions hoisted out of CpsLetRec during translation.
    HoistedFuns: ResizeArray<LFunDef>
    /// The parameters of the continuations in scope, by name.
    Conts: Map<Ident, Ident list>
}

/// The temporary that carries a call's result to `cont`: a renaming of the continuation's
/// parameter, which binds the result in the source program and states its kind.
let private callResult (ctx: LinearCtx) (cont: Ident) (prefix: string) : Ident =
    let tmp = ctx.Fresh.Fresh prefix
    match Map.tryFind cont ctx.Conts with
    | Some [p] -> Ident.renamed p (Ident.name tmp) (Ident.ns tmp)
    | _ -> tmp

type private LinearizeWorkItem = {
    Ctx: LinearCtx
    Expr: CpsExpr
    Stack: (LExpr -> LExpr) list
    Cont: LExpr -> unit
}

[<Struct>]
type private LinearizeAction =
    | Translate of item: LinearizeWorkItem
    | Deliver of cont: (LExpr -> unit) * value: LExpr

/// Convert CpsValue to LValue. Names carry over unchanged: a variable may be
/// referenced at any number of use sites.
let linearizeValue (v: CpsValue) : LValue =
    match v with
    | CpsConst n -> LConst n
    | CpsVar x -> LVar x

let linearizeValues (vs: CpsValue list) : LValue list =
    vs |> List.map linearizeValue

/// Convert CpsPrim to LPrim
let linearizePrim (p: CpsPrim) : LPrim =
    let p = CpsConvert.requirePrimSemanticDomain "linearizePrim" p
    match p with
    | CpsOp op -> LOp op
    | CpsJsOp op -> LJsOp op
    | CpsBuiltin name ->
        failwithf "Linearization requires explicit CpsSemanticBuiltin nodes; found legacy builtin '%s'" name
    | CpsSemanticBuiltin builtin -> LSemanticBuiltin builtin
    | CpsIntrinsic intr -> LIntrinsic intr

/// Translate a CPS expression to L (iterative for sequential cases, stack-safe).
let linearize (ctx: LinearCtx) (e: CpsExpr) : LExpr =
    let applyStack (result: LExpr) (stack: (LExpr -> LExpr) list) : LExpr =
        let mutable res = result
        let mutable remaining = stack
        while not (List.isEmpty remaining) do
            match remaining with
            | [] -> ()
            | frame :: rest ->
                res <- frame res
                remaining <- rest
        res

    let work = Stack<LinearizeAction>()
    let mutable result : LExpr option = None

    let push ctx expr stack cont =
        work.Push(Translate { Ctx = ctx; Expr = expr; Stack = stack; Cont = cont })

    let addEnvGets envParam (fvs: Ident list) innerBody =
        let captures = Array.ofList fvs
        let mutable body = innerBody
        for slot = captures.Length - 1 downto 0 do
            body <- LLetEnvGet(captures.[slot], envParam, slot, body)
        body

    let rec scheduleCatchHandlers (curCtx: LinearCtx) (catches: (int * Ident list * CpsExpr) list)
                                 (acc: (int * Ident list * LExpr) list)
                                 (finish: (int * Ident list * LExpr) list -> unit) =
        match catches with
        | [] -> finish (List.rev acc)
        | (tag, pars, h) :: rest ->
            push curCtx h [] (fun lh ->
                scheduleCatchHandlers curCtx rest ((tag, pars, lh) :: acc) finish)

    push ctx e [] (fun l -> result <- Some l)

    let translate (item: LinearizeWorkItem) =
        let mutable curCtx = item.Ctx
        let mutable curExpr = item.Expr
        let mutable curStack = item.Stack
        let mutable continuePeeling = true

        while continuePeeling do
            match curExpr with
            | CpsLetVal(var, value, body) ->
                let lv = linearizeValue value
                curStack <- (fun result -> LLetVal(var, lv, result)) :: curStack
                curExpr <- body
            | CpsLetPrim(var, prim, args, body) ->
                let largs = linearizeValues args
                curStack <- (fun result -> LLetPrim(var, linearizePrim prim, largs, result)) :: curStack
                curExpr <- body
            | CpsLetLoad(var, width, kind, ptr, body) ->
                let lptr = linearizeValue ptr
                curStack <- (fun result -> LLetLoad(var, width, kind, lptr, result)) :: curStack
                curExpr <- body
            | CpsStore(width, ptr, value, body) ->
                let lptr = linearizeValue ptr
                let lvalue = linearizeValue value
                curStack <- (fun result -> LStore(width, lptr, lvalue, result)) :: curStack
                curExpr <- body
            | CpsLetAllocBox(var, initial, body) ->
                let linitial = linearizeValue initial
                curStack <- (fun result -> LLetAllocBox(var, linitial, result)) :: curStack
                curExpr <- body
            | CpsLetLoadBox(var, box, body) ->
                let lbox = linearizeValue box
                curStack <- (fun result -> LLetLoadBox(var, lbox, result)) :: curStack
                curExpr <- body
            | CpsStoreBox(box, value, body) ->
                let lbox = linearizeValue box
                let lvalue = linearizeValue value
                curStack <- (fun result -> LStoreBox(lbox, lvalue, result)) :: curStack
                curExpr <- body
            | CpsLetMakeClosure(var, funcName, captures, body) ->
                let lcaptures = linearizeValues captures
                curStack <- (fun result -> LLetMakeClosure(var, funcName, lcaptures, result)) :: curStack
                curExpr <- body
            | CpsLetEnvGet(var, slot, body) ->
                curStack <- (fun result -> LLetEnvGet(var, Ident.closureEnv, slot, result)) :: curStack
                curExpr <- body
            | CpsLetJsPropGet(var, obj, prop, body) ->
                let lobj = linearizeValue obj
                curStack <- (fun result -> LLetJsPropGet(var, lobj, prop, result)) :: curStack
                curExpr <- body
            | CpsJsPropSet(obj, prop, value, body) ->
                let lobj = linearizeValue obj
                let lvalue = linearizeValue value
                curStack <- (fun result -> LJsPropSet(lobj, prop, lvalue, result)) :: curStack
                curExpr <- body
            | CpsLetJsPropGetDyn(var, obj, key, body) ->
                let lobj = linearizeValue obj
                let lkey = linearizeValue key
                curStack <- (fun result -> LLetJsPropGetDyn(var, lobj, lkey, result)) :: curStack
                curExpr <- body
            | CpsJsPropSetDyn(obj, key, value, body) ->
                let lobj = linearizeValue obj
                let lkey = linearizeValue key
                let lvalue = linearizeValue value
                curStack <- (fun result -> LJsPropSetDyn(lobj, lkey, lvalue, result)) :: curStack
                curExpr <- body
            | CpsLetJsNewArray(var, elems, body) ->
                let lelems = linearizeValues elems
                curStack <- (fun result -> LLetJsNewArray(var, lelems, result)) :: curStack
                curExpr <- body
            | CpsLetFuncAddr(var, funcName, body) ->
                curStack <- (fun result -> LLetFuncAddr(var, funcName, result)) :: curStack
                curExpr <- body
            | CpsLetICGet(var, obj, propHash, icDataAddr, body) ->
                let lobj = linearizeValue obj
                curStack <- (fun result -> LLetICGet(var, lobj, propHash, icDataAddr, result)) :: curStack
                curExpr <- body
            | CpsPushCatch(handler, body) ->
                curStack <- (fun result -> LPushCatch(handler, result)) :: curStack
                curExpr <- body
            | CpsPopCatch body ->
                curStack <- (fun result -> LPopCatch result) :: curStack
                curExpr <- body
            | CpsGuard(cond, siteId, liveArgs, body) ->
                let lcond = linearizeValue cond
                let lliveArgs = linearizeValues liveArgs
                curStack <- (fun result -> LGuard(lcond, siteId, lliveArgs, result)) :: curStack
                curExpr <- body
            | _ ->
                continuePeeling <- false

        match curExpr with
        | CpsAppFun(func, args, cont) ->
            let largs = linearizeValues args
            let tmp = callResult curCtx cont "call"
            item.Cont (applyStack (LCall(tmp, func, largs, LAppCont(cont, [LVar tmp]))) curStack)
        | CpsAppFunIndirect(addr, args, cont) ->
            let laddr = linearizeValue addr
            let largs = linearizeValues args
            let tmp = callResult curCtx cont "calli"
            item.Cont (applyStack (LCallIndirect(tmp, laddr, largs, LAppCont(cont, [LVar tmp]))) curStack)
        | CpsAppJsFun(func, args, cont) ->
            let largs = linearizeValues args
            let tmp = callResult curCtx cont "js_call"
            item.Cont (applyStack (LJsCall(tmp, func, largs, LAppCont(cont, [LVar tmp]))) curStack)
        | CpsAppJsFunIndirect(addr, args, cont) ->
            let laddr = linearizeValue addr
            let largs = linearizeValues args
            let tmp = callResult curCtx cont "js_calli"
            item.Cont (applyStack (LJsCallIndirect(tmp, laddr, largs, LAppCont(cont, [LVar tmp]))) curStack)
        | CpsAppJsClosure(closure, args, cont) ->
            let lclosure = linearizeValue closure
            let largs = linearizeValues args
            let tmp = callResult curCtx cont "js_clo"
            item.Cont (applyStack (LJsClosureCall(tmp, lclosure, largs, LAppCont(cont, [LVar tmp]))) curStack)
        | CpsAppInternalClosure(closure, args, cont) ->
            let lclosure = linearizeValue closure
            let largs = linearizeValues args
            let tmp = callResult curCtx cont "clo"
            item.Cont (applyStack (LInternalClosureCall(tmp, lclosure, largs, LAppCont(cont, [LVar tmp]))) curStack)
        | CpsIfTaggedBool(cond, thn, els) ->
            let lcond = linearizeValue cond
            push curCtx thn [] (fun lthn ->
                push curCtx els ((fun lels -> LIfTaggedBool(lcond, lthn, lels)) :: curStack) item.Cont)
        | CpsIfRawBool(cond, thn, els) ->
            let lcond = linearizeValue cond
            push curCtx thn [] (fun lthn ->
                push curCtx els ((fun lels -> LIfRawBool(lcond, lthn, lels)) :: curStack) item.Cont)
        | CpsTry(body, catches, catchAll) ->
            push curCtx body [] (fun lbody ->
                scheduleCatchHandlers curCtx catches [] (fun lcatches ->
                    match catchAll with
                    | Some h ->
                        push curCtx h ((fun lh -> LTry(lbody, lcatches, Some lh)) :: curStack) item.Cont
                    | None ->
                        work.Push(Deliver(item.Cont, applyStack (LTry(lbody, lcatches, None)) curStack))))
        | CpsAppCont(cont, args) ->
            let largs = linearizeValues args
            item.Cont (applyStack (LAppCont(cont, largs)) curStack)
        | CpsThrow(tag, payload) ->
            let lpayload = linearizeValues payload
            item.Cont (applyStack (LThrow(tag, lpayload)) curStack)
        | CpsTransfer(siteId, liveArgs) ->
            let lliveArgs = linearizeValues liveArgs
            item.Cont (applyStack (LTransfer(siteId, lliveArgs)) curStack)
        | CpsHalt v ->
            let lv = linearizeValue v
            item.Cont (applyStack (LHalt lv) curStack)
        | CpsLetCont(name, pars, kind, contBody, body) ->
            let bodyCtx = { curCtx with Conts = Map.add name pars curCtx.Conts }
            push curCtx contBody [] (fun lcontBody ->
                let lkind =
                    match kind with
                    | CpsConvert.OneShot -> OneShot
                    | CpsConvert.Escaping -> Escaping false

                match lkind with
                | OneShot ->
                    push bodyCtx body ((fun result -> LLetCont(name, pars, OneShot, lcontBody, result)) :: curStack) item.Cont
                | Escaping _ ->
                    let bodyFreeVars = freeVarsL lcontBody
                    let freeVars = Set.difference bodyFreeVars (Set.ofList pars) |> Set.toList
                    let isSelfRef = List.contains name freeVars
                    let captureVars = if isSelfRef then List.filter (fun v -> v <> name) freeVars else freeVars
                    let needsEnvParam = containsEnvGet lcontBody

                    if List.isEmpty captureVars && not isSelfRef && not needsEnvParam then
                        let frame =
                            fun result ->
                                LLetCont(name, pars, Escaping false, lcontBody,
                                    LLetMakeClosure(name, name, [], result))
                        push bodyCtx body (frame :: curStack) item.Cont
                    else
                        let envParam = Ident.genStated ("env_" + Ident.toLabel name) ValueKind.Ref
                        let envParams = envParam :: pars
                        let lcontBodyWithEnv = addEnvGets envParam captureVars lcontBody
                        let lcontBodyFinal =
                            if isSelfRef then LLetVal(name, LVar envParam, lcontBodyWithEnv)
                            else lcontBodyWithEnv
                        let captureVals = captureVars |> List.map LVar
                        // The env parameter is introduced here, so it is recorded here.
                        let frame =
                            fun result ->
                                LLetCont(name, envParams, Escaping true, lcontBodyFinal,
                                    LLetMakeClosure(name, name, captureVals, result))
                        push bodyCtx body (frame :: curStack) item.Cont)
        | CpsLetRec(funs, body) ->
            let rec scheduleFuns (remaining: CpsFunDef list) : unit =
                match remaining with
                | [] -> push curCtx body curStack item.Cont
                | f :: rest ->
                    push curCtx f.Body [] (fun lfunBody ->
                        let conv, pars = resolveEnvParam f.Conv f.Params lfunBody
                        curCtx.HoistedFuns.Add(({ Name = f.Name; Params = pars; Conv = conv; Body = lfunBody } : LFunDef))
                        scheduleFuns rest)
            scheduleFuns funs
        | _ ->
            failwith "internal linearize: unhandled sequential form after peeling"

    while work.Count > 0 do
        match work.Pop() with
        | Translate item -> translate item
        | Deliver(cont, value) -> cont value

    match result with
    | Some l -> l
    | None -> failwith "linearize produced no result"

// ============================================================================
// Wave 3: Real Affine / Single-Use & Escape Analysis + Structural Verifier
// ============================================================================

/// Syntactic usage multiplicity of a value or continuation binding.
[<Struct>]
type UsageMultiplicity =
    | Zero
    | One
    | Many

/// Escape classification of a value binding within a function/program.
/// Ordered lattice: LocalNonEscaping < ContOnly < Escaping.
[<Struct; RequireQualifiedAccess>]
type EscapeState =
    | LocalNonEscaping
    | ContOnly
    | Escaping

/// Origin classification of a bound variable.
type ValueOrigin =
    | OriginParam
    | OriginConst
    | OriginClosure of funcName: Ident * captureCount: int
    | OriginAggregate of ctorName: string * arity: int
    | OriginBox
    | OriginJsArray of arity: int
    | OriginOther

/// Analyzed usage and escape facts for a single binding.
type BindingInfo = {
    Var: Ident
    Origin: ValueOrigin
    Uses: UsageMultiplicity
    ExactUseCount: int
    Escape: EscapeState
    IsReadOnly: bool
}

/// Complete intra-procedural affine/usage and escape analysis for one LExpr.
type LinearityAnalysis = {
    Bindings: Dictionary<Ident, BindingInfo>
    ContUses: Dictionary<Ident, UsageMultiplicity>
    ContExactUses: Dictionary<Ident, int>
    EscapingConts: HashSet<Ident>
    DuplicateBinders: HashSet<Ident>
}

/// Interprocedural affine/usage and escape analysis for an entire LProgram.
type ProgramLinearityAnalysis = {
    Functions: Dictionary<Ident, LinearityAnalysis>
    Main: LinearityAnalysis
    /// Per-function parameter escape summaries (index -> EscapeState).
    ParamEscapes: Dictionary<Ident, EscapeState[]>
    /// Functions whose address is taken, captured in a closure, or called dynamically.
    FuncEscapes: HashSet<Ident>
}

let private joinEscape (a: EscapeState) (b: EscapeState) : EscapeState =
    match a, b with
    | EscapeState.Escaping, _ | _, EscapeState.Escaping -> EscapeState.Escaping
    | EscapeState.ContOnly, _ | _, EscapeState.ContOnly -> EscapeState.ContOnly
    | EscapeState.LocalNonEscaping, EscapeState.LocalNonEscaping -> EscapeState.LocalNonEscaping

let private multiplicityOfCount (n: int) : UsageMultiplicity =
    if n <= 0 then Zero
    elif n = 1 then One
    else Many

let isAggregateCtorName (name: string) : bool =
    name = "fsharp_tuple_new"
    || name.StartsWith("fsharp_tuple_new:", System.StringComparison.Ordinal)
    || name.StartsWith("fsharp_record_new:", System.StringComparison.Ordinal)
    || name.StartsWith("fsharp_union_new:", System.StringComparison.Ordinal)
    || name = "fsharp_list_cons"
    || name.StartsWith("fsharp_list_cons:", System.StringComparison.Ordinal)
    || name = "fsharp_array_new"
    || name.StartsWith("fsharp_array_new:", System.StringComparison.Ordinal)

let isAggregateCtorPrim (prim: LPrim) : string option =
    match lprimBuiltinName prim with
    | Some name when isAggregateCtorName name -> Some name
    | _ -> None

let isMutatingAggregateBuiltinName (name: string) : bool =
    name.Contains("_set", System.StringComparison.Ordinal)
    || name.Contains("_add_smi", System.StringComparison.Ordinal)

let isNonEscapingReadBuiltinName (name: string) : bool =
    name = "fsharp_private_field_get"
    || name = "fsharp_private_field_get_unchecked"
    || name = "fsharp_private_field_get_smi"
    || name = "fsharp_private_field_get_smi_unchecked"
    || name = "fsharp_private_immutable_field_get"
    || name = "fsharp_private_immutable_field_get_unchecked"
    || name = "fsharp_private_immutable_field_get_raw"
    || name = "fsharp_private_immutable_field_get_smi"
    || name = "fsharp_compact_field_get"
    || name = "fsharp_compact_field_get_smi"
    || name = "fsharp_field_get"
    || name = "fsharp_tuple_get"
    || name = "fsharp_record_get"
    || name = "fsharp_private_union_tag"
    || name = "fsharp_union_tag"
    || name = "fsharp_private_union_field"
    || name = "fsharp_union_field"
    || name = "fsharp_list_head"
    || name = "fsharp_list_tail"
    || name = "fsharp_list_is_empty"
    || name = "arr_len_smi"
    || name = "arr_get_index"
    || name = "fsharp_array_len"
    || name = "fsharp_array_len_smi"
    || name = "fsharp_array_get"
    || name = "fsharp_array_get_unchecked"
    || name = "fsharp_array_get_index"
    || name = "fsharp_array_get_index_raw"
    || name = "fsharp_array_get_index_raw_unchecked"
    || name = "fsharp_array_get_index_raw_known_length"
    || name = "fsharp_byte_array_len"
    || name = "fsharp_byte_array_len_smi"
    || name = "fsharp_byte_array_get"
    || name = "fsharp_byte_array_get_unchecked"
    || name = "fsharp_string_length_value"
    || name = "fsharp_string_length_unchecked_value"
    || name = "fsharp_string_length_smi"
    || name = "fsharp_string_char_code_at"
    || name = "fsharp_string_char_code_at_unchecked"
    || name = "fsharp_private_ref_get"

type private MutableBindingState = {
    Var: Ident
    mutable Origin: ValueOrigin
    mutable UseCount: int
    mutable Escape: EscapeState
    mutable IsReadOnly: bool
}

/// Analyze an LExpr with optional interprocedural callee parameter escape summaries.
let private analyzeExprCore
    (paramEscapesOpt: Dictionary<Ident, EscapeState[]> option)
    (pars: Ident list)
    (expr: LExpr)
    : LinearityAnalysis =
    let states = Dictionary<Ident, MutableBindingState>()
    let dupBinders = HashSet<Ident>()
    let contDefs = Dictionary<Ident, LambdaKind * Ident list>()
    let contUses = Dictionary<Ident, int>()
    let escapingConts = HashSet<Ident>()
    // Flow edges: if dst.Escape increases, src.Escape must be at least dst.Escape.
    // Stored as reverse adjacency: dst -> list of src (for O(V+E) worklist propagation).
    let reverseFlow = Dictionary<Ident, ResizeArray<Ident>>()
    let addFlowEdge (src: Ident) (dst: Ident) =
        if src <> dst then
            match reverseFlow.TryGetValue dst with
            | true, list -> list.Add src
            | false, _ ->
                let list = ResizeArray<Ident>(2)
                list.Add src
                reverseFlow.[dst] <- list

    let ensureState (v: Ident) (origin: ValueOrigin) (isBinder: bool) =
        match states.TryGetValue v with
        | true, st ->
            if isBinder then
                dupBinders.Add v |> ignore
                st.Escape <- EscapeState.Escaping
                st.IsReadOnly <- false
            st
        | false, _ ->
            let st = { Var = v; Origin = origin; UseCount = 0; Escape = EscapeState.LocalNonEscaping; IsReadOnly = true }
            states.[v] <- st
            st

    let noteUse (v: Ident) =
        match states.TryGetValue v with
        | true, st -> st.UseCount <- st.UseCount + 1
        | false, _ ->
            let st = { Var = v; Origin = OriginOther; UseCount = 1; Escape = EscapeState.Escaping; IsReadOnly = false }
            states.[v] <- st

    let noteUseVal = function
        | LVar v -> noteUse v
        | LConst _ -> ()

    let raiseEscape (v: Ident) (level: EscapeState) =
        let st =
            match states.TryGetValue v with
            | true, s -> s
            | false, _ ->
                let s = { Var = v; Origin = OriginOther; UseCount = 0; Escape = EscapeState.LocalNonEscaping; IsReadOnly = true }
                states.[v] <- s
                s
        st.Escape <- joinEscape st.Escape level

    let raiseEscapeVal (level: EscapeState) = function
        | LVar v -> raiseEscape v level
        | LConst _ -> ()

    let markMutatedVal = function
        | LVar v ->
            match states.TryGetValue v with
            | true, st -> st.IsReadOnly <- false
            | false, _ -> ()
        | LConst _ -> ()

    let noteContUse (k: Ident) =
        match contUses.TryGetValue k with
        | true, n -> contUses.[k] <- n + 1
        | false, _ -> contUses.[k] <- 1

    for p in pars do
        ensureState p OriginParam true |> ignore

    // Pass 1: Collect all continuation definitions (so forward/recursive LAppCont resolves cleanly)
    let workScan = Stack<LExpr>()
    workScan.Push expr
    while workScan.Count > 0 do
        let node = workScan.Pop()
        match node with
        | LLetCont(name, cPars, kind, contBody, body) ->
            if contDefs.ContainsKey name then
                dupBinders.Add name |> ignore
                escapingConts.Add name |> ignore
            else
                contDefs.[name] <- (kind, cPars)
                match kind with
                | Escaping _ -> escapingConts.Add name |> ignore
                | OneShot -> ()
            workScan.Push body
            workScan.Push contBody
        | LPushCatch(handler, body) ->
            escapingConts.Add handler |> ignore
            workScan.Push body
        | LLetVal(_, _, b) | LLetPrim(_, _, _, b) | LLetLoad(_, _, _, _, b) | LStore(_, _, _, b)
        | LLetAllocBox(_, _, b) | LLetLoadBox(_, _, b) | LStoreBox(_, _, b)
        | LLetMakeClosure(_, _, _, b) | LLetEnvGet(_, _, _, b)
        | LLetJsPropGet(_, _, _, b) | LJsPropSet(_, _, _, b)
        | LLetJsPropGetDyn(_, _, _, b) | LJsPropSetDyn(_, _, _, b)
        | LLetJsNewArray(_, _, b) | LLetFuncAddr(_, _, b) | LLetICGet(_, _, _, _, b)
        | LCall(_, _, _, b) | LCallIndirect(_, _, _, b)
        | LJsCall(_, _, _, b) | LJsCallIndirect(_, _, _, b)
        | LJsClosureCall(_, _, _, b) | LInternalClosureCall(_, _, _, b)
        | LPopCatch b
        | LGuard(_, _, _, b) ->
            workScan.Push b
        | LIfTaggedBool(_, t, f) | LIfRawBool(_, t, f) ->
            workScan.Push f
            workScan.Push t
        | LTry(b, catches, catchAll) ->
            Option.iter workScan.Push catchAll
            for _, _, h in List.rev catches do workScan.Push h
            workScan.Push b
        | LAppCont _ | LThrow _ | LTransfer _ | LHalt _ -> ()

    // Pass 2: Walk all expressions, count uses, classify origins, record escape sinks & flow edges.
    let work = Stack<LExpr>()
    work.Push expr
    while work.Count > 0 do
        let node = work.Pop()
        match node with
        | LLetVal(v, value, body) ->
            let orig = match value with LConst _ -> OriginConst | LVar _ -> OriginOther
            ensureState v orig true |> ignore
            noteUseVal value
            match value with
            | LVar src -> addFlowEdge src v
            | LConst _ -> ()
            work.Push body
        | LLetPrim(v, prim, args, body) ->
            let orig =
                match isAggregateCtorPrim prim with
                | Some ctorName -> OriginAggregate(ctorName, args.Length)
                | None -> OriginOther
            ensureState v orig true |> ignore
            for a in args do noteUseVal a
            match prim with
            | LOp _ ->
                // Pure integer/bitwise/compare ops never escape their operands.
                ()
            | _ ->
                match lprimBuiltinName prim with
                | Some name when isAggregateCtorName name ->
                    // Elements escape iff the constructed aggregate escapes.
                    for a in args do
                        match a with
                        | LVar elem -> addFlowEdge elem v
                        | LConst _ -> ()
                | Some name when isNonEscapingReadBuiltinName name ->
                    // Reading a field, tag, or length does not escape the aggregate itself.
                    ()
                | Some name when isMutatingAggregateBuiltinName name ->
                    // Target aggregate is mutated (not read-only); stored value conservatively escapes.
                    match args with
                    | target :: rest ->
                        markMutatedVal target
                        for a in rest do raiseEscapeVal EscapeState.Escaping a
                    | [] -> ()
                | _ ->
                    // Unknown/effectful builtin, LJsOp, or LIntrinsic: conservatively escape all args.
                    for a in args do raiseEscapeVal EscapeState.Escaping a
            work.Push body
        | LLetLoad(v, _, _, ptr, body) ->
            ensureState v OriginOther true |> ignore
            noteUseVal ptr
            work.Push body
        | LStore(_, ptr, value, body) ->
            noteUseVal ptr
            noteUseVal value
            markMutatedVal ptr
            raiseEscapeVal EscapeState.Escaping value
            work.Push body
        | LLetAllocBox(v, initial, body) ->
            ensureState v OriginBox true |> ignore
            noteUseVal initial
            match initial with
            | LVar src -> addFlowEdge src v
            | LConst _ -> ()
            work.Push body
        | LLetLoadBox(v, box, body) ->
            ensureState v OriginOther true |> ignore
            noteUseVal box
            work.Push body
        | LStoreBox(box, value, body) ->
            noteUseVal box
            noteUseVal value
            markMutatedVal box
            match box, value with
            | LVar bx, LVar src -> addFlowEdge src bx
            | _, LVar src -> raiseEscape src EscapeState.Escaping
            | _ -> ()
            work.Push body
        | LLetMakeClosure(v, funcName, captures, body) ->
            ensureState v (OriginClosure(funcName, captures.Length)) true |> ignore
            for c in captures do
                noteUseVal c
                match c with
                | LVar cap -> addFlowEdge cap v
                | LConst _ -> ()
            work.Push body
        | LLetEnvGet(v, env, _, body) ->
            ensureState v OriginOther true |> ignore
            noteUse env
            work.Push body
        | LLetJsPropGet(v, obj, _, body) ->
            ensureState v OriginOther true |> ignore
            noteUseVal obj
            raiseEscapeVal EscapeState.Escaping obj
            work.Push body
        | LJsPropSet(obj, _, value, body) ->
            noteUseVal obj
            noteUseVal value
            markMutatedVal obj
            raiseEscapeVal EscapeState.Escaping obj
            raiseEscapeVal EscapeState.Escaping value
            work.Push body
        | LLetJsPropGetDyn(v, obj, key, body) ->
            ensureState v OriginOther true |> ignore
            noteUseVal obj
            noteUseVal key
            raiseEscapeVal EscapeState.Escaping obj
            raiseEscapeVal EscapeState.Escaping key
            work.Push body
        | LJsPropSetDyn(obj, key, value, body) ->
            noteUseVal obj
            noteUseVal key
            noteUseVal value
            markMutatedVal obj
            raiseEscapeVal EscapeState.Escaping obj
            raiseEscapeVal EscapeState.Escaping key
            raiseEscapeVal EscapeState.Escaping value
            work.Push body
        | LLetJsNewArray(v, elems, body) ->
            ensureState v (OriginJsArray elems.Length) true |> ignore
            for e in elems do
                noteUseVal e
                match e with
                | LVar elem -> addFlowEdge elem v
                | LConst _ -> ()
            work.Push body
        | LLetFuncAddr(v, _, body) ->
            ensureState v OriginOther true |> ignore
            work.Push body
        | LLetICGet(v, obj, _, _, body) ->
            ensureState v OriginOther true |> ignore
            noteUseVal obj
            raiseEscapeVal EscapeState.Escaping obj
            work.Push body
        | LLetCont(name, cPars, kind, contBody, body) ->
            for p in cPars do
                let st = ensureState p OriginParam true
                match kind with
                | Escaping _ -> st.Escape <- EscapeState.Escaping
                | OneShot -> ()
            if escapingConts.Contains name then
                for p in cPars do raiseEscape p EscapeState.Escaping
            work.Push body
            work.Push contBody
        | LAppCont(cont, args) ->
            noteContUse cont
            for a in args do noteUseVal a
            match contDefs.TryGetValue cont with
            | true, (OneShot, cPars) when not (escapingConts.Contains cont) && cPars.Length = args.Length ->
                List.iter2 (fun p a ->
                    match a with
                    | LVar src ->
                        raiseEscape src EscapeState.ContOnly
                        addFlowEdge src p
                    | LConst _ -> ()) cPars args
            | _ ->
                escapingConts.Add cont |> ignore
                for a in args do raiseEscapeVal EscapeState.Escaping a
        | LIfTaggedBool(cond, thn, els)
        | LIfRawBool(cond, thn, els) ->
            noteUseVal cond
            work.Push els
            work.Push thn
        | LCall(v, func, args, body) ->
            ensureState v OriginOther true |> ignore
            for a in args do noteUseVal a
            match paramEscapesOpt with
            | Some summaries ->
                match summaries.TryGetValue func with
                | true, pEscs when pEscs.Length = args.Length ->
                    args |> List.iteri (fun i a ->
                        match pEscs.[i] with
                        | EscapeState.Escaping -> raiseEscapeVal EscapeState.Escaping a
                        | EscapeState.ContOnly -> raiseEscapeVal EscapeState.ContOnly a
                        | EscapeState.LocalNonEscaping -> ())
                | _ ->
                    for a in args do raiseEscapeVal EscapeState.Escaping a
            | None ->
                for a in args do raiseEscapeVal EscapeState.Escaping a
            work.Push body
        | LCallIndirect(v, addr, args, body)
        | LJsCallIndirect(v, addr, args, body)
        | LJsClosureCall(v, addr, args, body) ->
            ensureState v OriginOther true |> ignore
            noteUseVal addr
            raiseEscapeVal EscapeState.Escaping addr
            for a in args do
                noteUseVal a
                raiseEscapeVal EscapeState.Escaping a
            work.Push body
        | LInternalClosureCall(v, closure, args, body) ->
            ensureState v OriginOther true |> ignore
            noteUseVal closure
            // Calling a closure via LInternalClosureCall passes closure as env unless proven safe.
            raiseEscapeVal EscapeState.Escaping closure
            for a in args do
                noteUseVal a
                raiseEscapeVal EscapeState.Escaping a
            work.Push body
        | LJsCall(v, _, args, body) ->
            ensureState v OriginOther true |> ignore
            for a in args do
                noteUseVal a
                raiseEscapeVal EscapeState.Escaping a
            work.Push body
        | LPushCatch(handler, body) ->
            noteContUse handler
            escapingConts.Add handler |> ignore
            work.Push body
        | LPopCatch body ->
            work.Push body
        | LGuard(cond, _, liveArgs, body) ->
            noteUseVal cond
            raiseEscapeVal EscapeState.Escaping cond
            for a in liveArgs do
                noteUseVal a
                raiseEscapeVal EscapeState.Escaping a
            work.Push body
        | LTry(tryBody, catches, catchAll) ->
            Option.iter work.Push catchAll
            for _, cPars, h in List.rev catches do
                for p in cPars do
                    let st = ensureState p OriginParam true
                    st.Escape <- EscapeState.Escaping
                work.Push h
            work.Push tryBody
        | LThrow(_, payload) ->
            for a in payload do
                noteUseVal a
                raiseEscapeVal EscapeState.Escaping a
        | LTransfer(_, liveArgs) ->
            for a in liveArgs do
                noteUseVal a
                raiseEscapeVal EscapeState.Escaping a
        | LHalt value ->
            noteUseVal value
            raiseEscapeVal EscapeState.Escaping value

    // Pass 3: Monotone worklist fixpoint propagation over reverseFlow edges.
    let q = Queue<Ident>()
    let inQueue = HashSet<Ident>()
    for kv in states do
        if kv.Value.Escape <> EscapeState.LocalNonEscaping && reverseFlow.ContainsKey kv.Key then
            if inQueue.Add kv.Key then q.Enqueue kv.Key
    while q.Count > 0 do
        let dst = q.Dequeue()
        inQueue.Remove dst |> ignore
        let dstEsc = states.[dst].Escape
        match reverseFlow.TryGetValue dst with
        | true, srcs ->
            for src in srcs do
                match states.TryGetValue src with
                | true, srcSt ->
                    let nextEsc = joinEscape srcSt.Escape dstEsc
                    if nextEsc <> srcSt.Escape then
                        srcSt.Escape <- nextEsc
                        if reverseFlow.ContainsKey src && inQueue.Add src then
                            q.Enqueue src
                | false, _ -> ()
        | false, _ -> ()

    // Materialize immutable results
    let bindings = Dictionary<Ident, BindingInfo>(states.Count)
    for kv in states do
        let st = kv.Value
        let isDup = dupBinders.Contains kv.Key
        bindings.[kv.Key] <- {
            Var = st.Var
            Origin = st.Origin
            Uses = if isDup then Many else multiplicityOfCount st.UseCount
            ExactUseCount = st.UseCount
            Escape = if isDup then EscapeState.Escaping else st.Escape
            IsReadOnly = (not isDup) && st.IsReadOnly
        }
    let contMult = Dictionary<Ident, UsageMultiplicity>(contUses.Count)
    for kv in contUses do
        contMult.[kv.Key] <- multiplicityOfCount kv.Value
    for kv in contDefs do
        if not (contUses.ContainsKey kv.Key) then
            contUses.[kv.Key] <- 0
            contMult.[kv.Key] <- Zero
    { Bindings = bindings
      ContUses = contMult
      ContExactUses = contUses
      EscapingConts = escapingConts
      DuplicateBinders = dupBinders }

/// Intra-procedural affine usage-multiplicity and escape analysis on a single LExpr.
let analyzeExpr (pars: Ident list) (expr: LExpr) : LinearityAnalysis =
    analyzeExprCore None pars expr

/// Interprocedural affine usage-multiplicity and escape analysis on an LProgram.
/// Computes parameter escape summaries to a bounded fixpoint so passing a local
/// aggregate to an internal read-only helper preserves non-escaping status.
let analyzeProgram (prog: LProgram) : ProgramLinearityAnalysis =
    let funcEscapes = HashSet<Ident>()
    let scanFuncEscapes (expr: LExpr) =
        iterLExpr (function
            | LLetFuncAddr(_, fn, _)
            | LLetMakeClosure(_, fn, _, _)
            | LJsCall(_, fn, _, _) -> funcEscapes.Add fn |> ignore
            | _ -> ()) expr
    for f in prog.Functions do scanFuncEscapes f.Body
    scanFuncEscapes prog.Main

    // Build reverse call graph (callee -> callers) so the bounded fixpoint only re-analyzes
    // functions whose callee summaries actually changed.
    let funsArr = List.toArray prog.Functions
    let funIdx = Dictionary<Ident, int>(funsArr.Length)
    for fi = 0 to funsArr.Length - 1 do
        funIdx.[funsArr.[fi].Name] <- fi
    let callers = Array.init funsArr.Length (fun _ -> ResizeArray<int>())
    for fi = 0 to funsArr.Length - 1 do
        let seen = HashSet<int>()
        iterLExpr (function
            | LCall(_, callee, _, _) ->
                match funIdx.TryGetValue callee with
                | true, ci ->
                    if seen.Add ci then callers.[ci].Add fi
                | false, _ -> ()
            | _ -> ()) funsArr.[fi].Body

    // Seed parameter escape summaries optimistically as LocalNonEscaping (monotone upward!).
    let paramEscapes = Dictionary<Ident, EscapeState[]>(funsArr.Length)
    for f in funsArr do
        let initial =
            if f.Conv.HasThis || f.Conv.HasEnv then Array.create f.Params.Length EscapeState.Escaping
            else Array.create f.Params.Length EscapeState.LocalNonEscaping
        paramEscapes.[f.Name] <- initial

    let funcAnalyses = Dictionary<Ident, LinearityAnalysis>(funsArr.Length)
    let mutable dirty = Array.create funsArr.Length true
    let mutable changed = true
    let mutable round = 0
    while changed && round < 8 do
        changed <- false
        round <- round + 1
        let nextDirty = Array.create funsArr.Length false
        for fi = 0 to funsArr.Length - 1 do
            if dirty.[fi] then
                let f = funsArr.[fi]
                let an = analyzeExprCore (Some paramEscapes) f.Params f.Body
                funcAnalyses.[f.Name] <- an
                let summary = paramEscapes.[f.Name]
                let mutable summaryChanged = false
                f.Params |> List.iteri (fun i p ->
                    let pEsc =
                        match an.Bindings.TryGetValue p with
                        | true, info -> info.Escape
                        | false, _ -> EscapeState.Escaping
                    let joined = joinEscape summary.[i] pEsc
                    if joined <> summary.[i] then
                        summary.[i] <- joined
                        summaryChanged <- true)
                if summaryChanged then
                    for callerIdx in callers.[fi] do
                        if not nextDirty.[callerIdx] then
                            nextDirty.[callerIdx] <- true
                            changed <- true
        dirty <- nextDirty
    // If the bounded fixpoint did not converge, conservatively promote all remaining
    // parameter summaries to Escaping and refresh only callers whose callees changed
    // so deep (>= 9-hop) call chains can never under-approximate escape.
    if changed then
        let refreshDirty = Array.create funsArr.Length false
        for fi = 0 to funsArr.Length - 1 do
            let summary = paramEscapes.[funsArr.[fi].Name]
            let mutable promoted = false
            for i = 0 to summary.Length - 1 do
                if summary.[i] <> EscapeState.Escaping then
                    summary.[i] <- EscapeState.Escaping
                    promoted <- true
            if promoted then
                for callerIdx in callers.[fi] do
                    refreshDirty.[callerIdx] <- true
        for fi = 0 to funsArr.Length - 1 do
            if refreshDirty.[fi] then
                let f = funsArr.[fi]
                funcAnalyses.[f.Name] <- analyzeExprCore (Some paramEscapes) f.Params f.Body
    let mainAnalysis = analyzeExprCore (Some paramEscapes) [] prog.Main
    { Functions = funcAnalyses
      Main = mainAnalysis
      ParamEscapes = paramEscapes
      FuncEscapes = funcEscapes }

/// Independent structural soundness verifier for LinearityAnalysis.
/// Confirms every `Zero`, `One`, `LocalNonEscaping`, and `ContOnly` claim in `analysis`
/// against an independent walk of `expr`.
let verifyAnalysisWithSummaries
    (paramEscapesOpt: Dictionary<Ident, EscapeState[]> option)
    (pars: Ident list)
    (expr: LExpr)
    (analysis: LinearityAnalysis)
    : Result<unit, string list> =
    let errors = ResizeArray<string>()
    let addErr msg =
        if errors.Count < 32 then errors.Add msg

    // Collect independent use counts and cont definitions.
    let actualUses = Dictionary<Ident, int>()
    let contDefs = Dictionary<Ident, LambdaKind * Ident list>()
    let catchHandlers = HashSet<Ident>()
    iterLExpr (function
        | LLetCont(k, cPars, kind, _, _) -> contDefs.[k] <- (kind, cPars)
        | LPushCatch(h, _) -> catchHandlers.Add h |> ignore
        | _ -> ()) expr

    let countUse (v: Ident) =
        match actualUses.TryGetValue v with
        | true, n -> actualUses.[v] <- n + 1
        | false, _ -> actualUses.[v] <- 1
    let countVal = function LVar v -> countUse v | LConst _ -> ()

    let assertNotLocal (context: string) (v: Ident) =
        match analysis.Bindings.TryGetValue v with
        | true, info when info.Escape = EscapeState.LocalNonEscaping ->
            addErr (sprintf "Unsound LocalNonEscaping on '%s': %s" (Ident.toLabel v) context)
        | _ -> ()

    let assertEscaping (context: string) (v: Ident) =
        match analysis.Bindings.TryGetValue v with
        | true, info when info.Escape <> EscapeState.Escaping ->
            addErr (sprintf "Unsound %A on '%s' (must be Escaping): %s" info.Escape (Ident.toLabel v) context)
        | _ -> ()

    let assertEscapingVal (context: string) = function
        | LVar v -> assertEscaping context v
        | LConst _ -> ()

    let assertFlowSound (context: string) (src: Ident) (dst: Ident) =
        match analysis.Bindings.TryGetValue src, analysis.Bindings.TryGetValue dst with
        | (true, sInfo), (true, dInfo) ->
            let required = joinEscape sInfo.Escape dInfo.Escape
            if required <> sInfo.Escape then
                addErr (sprintf "Unsound escape flow '%s' (%A) -> '%s' (%A): %s"
                    (Ident.toLabel src) sInfo.Escape (Ident.toLabel dst) dInfo.Escape context)
        | _ -> ()

    // Independent walk checking every single node's escape & use constraints.
    iterLExpr (fun node ->
        match node with
        | LLetVal(v, value, _) ->
            countVal value
            match value with LVar src -> assertFlowSound "LLetVal alias" src v | LConst _ -> ()
        | LLetPrim(v, prim, args, _) ->
            for a in args do countVal a
            match prim with
            | LOp _ -> ()
            | _ ->
                match lprimBuiltinName prim with
                | Some name when isAggregateCtorName name ->
                    for a in args do
                        match a with LVar elem -> assertFlowSound ("ctor " + name) elem v | LConst _ -> ()
                | Some name when isNonEscapingReadBuiltinName name -> ()
                | Some name when isMutatingAggregateBuiltinName name ->
                    match args with
                    | _ :: rest -> for a in rest do assertEscapingVal ("mutating prim " + name) a
                    | [] -> ()
                | _ ->
                    for a in args do assertEscapingVal "escaping prim arg" a
        | LLetLoad(_, _, _, ptr, _) -> countVal ptr
        | LStore(_, ptr, value, _) ->
            countVal ptr; countVal value
            assertEscapingVal "LStore value" value
        | LLetAllocBox(v, init, _) ->
            countVal init
            match init with LVar src -> assertFlowSound "LLetAllocBox init" src v | LConst _ -> ()
        | LLetLoadBox(_, bx, _) -> countVal bx
        | LStoreBox(bx, value, _) ->
            countVal bx; countVal value
            match bx, value with
            | LVar b, LVar src -> assertFlowSound "LStoreBox" src b
            | _, LVar src -> assertEscaping "LStoreBox into non-var" src
            | _ -> ()
        | LLetMakeClosure(v, _, caps, _) ->
            for c in caps do
                countVal c
                match c with LVar cap -> assertFlowSound "LLetMakeClosure capture" cap v | LConst _ -> ()
        | LLetEnvGet(_, env, _, _) -> countUse env
        | LLetJsPropGet(_, obj, _, _) | LLetICGet(_, obj, _, _, _) ->
            countVal obj; assertEscapingVal "JS prop/IC get" obj
        | LJsPropSet(obj, _, value, _) ->
            countVal obj; countVal value
            assertEscapingVal "JS prop set obj" obj
            assertEscapingVal "JS prop set val" value
        | LLetJsPropGetDyn(_, obj, key, _) ->
            countVal obj; countVal key
            assertEscapingVal "JS dyn prop get obj" obj
            assertEscapingVal "JS dyn prop get key" key
        | LJsPropSetDyn(obj, key, value, _) ->
            countVal obj; countVal key; countVal value
            assertEscapingVal "JS dyn prop set obj" obj
            assertEscapingVal "JS dyn prop set key" key
            assertEscapingVal "JS dyn prop set val" value
        | LLetJsNewArray(v, elems, _) ->
            for e in elems do
                countVal e
                match e with LVar elem -> assertFlowSound "LLetJsNewArray elem" elem v | LConst _ -> ()
        | LLetFuncAddr _ | LPushCatch _ | LPopCatch _ | LLetCont _ | LTry _ -> ()
        | LGuard(cond, _, liveArgs, _) ->
            countVal cond
            for a in liveArgs do countVal a; assertEscapingVal "LGuard liveArgs" a
        | LAppCont(cont, args) ->
            for a in args do countVal a
            match contDefs.TryGetValue cont with
            | true, (OneShot, cPars) when not (catchHandlers.Contains cont) && cPars.Length = args.Length ->
                List.iter2 (fun p a ->
                    match a with
                    | LVar src ->
                        assertNotLocal ("passed to OneShot cont " + Ident.toLabel cont) src
                        assertFlowSound ("LAppCont " + Ident.toLabel cont) src p
                    | LConst _ -> ()) cPars args
            | _ ->
                for a in args do assertEscapingVal ("LAppCont escaping/unknown " + Ident.toLabel cont) a
        | LIfTaggedBool(cond, _, _) | LIfRawBool(cond, _, _) -> countVal cond
        | LCall(_, func, args, _) ->
            for a in args do countVal a
            match paramEscapesOpt with
            | Some summaries ->
                match summaries.TryGetValue func with
                | true, pEscs when pEscs.Length = args.Length ->
                    args |> List.iteri (fun i a ->
                        match a, pEscs.[i] with
                        | LVar v, EscapeState.Escaping -> assertEscaping ("LCall escaping param " + Ident.toLabel func) v
                        | LVar v, EscapeState.ContOnly -> assertNotLocal ("LCall cont-only param " + Ident.toLabel func) v
                        | _ -> ())
                | _ ->
                    for a in args do assertEscapingVal ("LCall unknown " + Ident.toLabel func) a
            | None ->
                for a in args do assertEscapingVal ("LCall " + Ident.toLabel func) a
        | LCallIndirect(_, addr, args, _)
        | LJsCallIndirect(_, addr, args, _)
        | LJsClosureCall(_, addr, args, _)
        | LInternalClosureCall(_, addr, args, _) ->
            countVal addr; assertEscapingVal "indirect/closure callee" addr
            for a in args do countVal a; assertEscapingVal "indirect/closure arg" a
        | LJsCall(_, _, args, _) ->
            for a in args do countVal a; assertEscapingVal "LJsCall arg" a
        | LThrow(_, payload) ->
            for a in payload do countVal a; assertEscapingVal "LThrow payload" a
        | LTransfer(_, liveArgs) ->
            for a in liveArgs do countVal a; assertEscapingVal "LTransfer liveArgs" a
        | LHalt v ->
            countVal v; assertEscapingVal "LHalt return" v) expr

    // Verify usage multiplicity claims against actual syntactic use counts.
    for kv in analysis.Bindings do
        let v = kv.Key
        let info = kv.Value
        let actual = match actualUses.TryGetValue v with true, n -> n | false, _ -> 0
        match info.Uses with
        | Zero when actual <> 0 ->
            addErr (sprintf "Unsound Zero multiplicity on '%s': actual syntactic uses = %d" (Ident.toLabel v) actual)
        | One when actual > 1 ->
            addErr (sprintf "Unsound One multiplicity on '%s': actual syntactic uses = %d" (Ident.toLabel v) actual)
        | _ -> ()

    ignore pars
    if errors.Count = 0 then Ok () else Error (List.ofSeq errors)

let verifyAnalysis (pars: Ident list) (expr: LExpr) (analysis: LinearityAnalysis) : Result<unit, string list> =
    verifyAnalysisWithSummaries None pars expr analysis

let verifyProgramAnalysis (prog: LProgram) (analysis: ProgramLinearityAnalysis) : Result<unit, string list> =
    let errors = ResizeArray<string>()
    for f in prog.Functions do
        match analysis.Functions.TryGetValue f.Name with
        | true, an ->
            match verifyAnalysisWithSummaries (Some analysis.ParamEscapes) f.Params f.Body an with
            | Ok () -> ()
            | Error errs ->
                for e in errs do errors.Add (sprintf "[%s] %s" (Ident.toLabel f.Name) e)
        | false, _ ->
            errors.Add (sprintf "Missing LinearityAnalysis for function '%s'" (Ident.toLabel f.Name))
    match verifyAnalysisWithSummaries (Some analysis.ParamEscapes) [] prog.Main analysis.Main with
    | Ok () -> ()
    | Error errs ->
        for e in errs do errors.Add ("[main] " + e)
    if errors.Count = 0 then Ok () else Error (List.ofSeq errors)

// ============================================================================
// Entry points
// ============================================================================

/// Linearize a CPS program
let linearizeProgramWithOptimizationContract (optimizationContract: ProgramOptimizationContract) (prog: CpsProgram) : LProgram =
    let fresh = FreshGen()
    let hoisted = ResizeArray<LFunDef>()

    let linearizeFun (f: CpsFunDef) : LFunDef =
        let sw = System.Diagnostics.Stopwatch.StartNew()
        let ctx = { Fresh = fresh; HoistedFuns = hoisted; Conts = Map.empty }
        let body = linearize ctx f.Body
        let t = sw.ElapsedMilliseconds
        if t > 200L then
            System.Console.Error.WriteLine("[linearity-func] '" + (Ident.toLabel f.Name) + "' linearized in "
                + string t + "ms")
        let conv, pars = resolveEnvParam f.Conv f.Params body
        { Name = f.Name
          Params = pars
          Conv = conv
          Body = body }

    let linearProgram =
        { Functions = (prog.Functions |> List.map linearizeFun) @ (hoisted |> Seq.toList)
          Main = linearize { Fresh = fresh; HoistedFuns = hoisted; Conts = Map.empty } prog.Main }
    let optimized =
        (linearProgram, packProgramPasses)
        ||> List.fold (fun program pass -> pass.Run program)
    optimized

let linearizeProgram (prog: CpsProgram) : LProgram =
    linearizeProgramWithOptimizationContract ProgramOptimizationContract.openWorld prog

// ============================================================================
// Pretty printer
// ============================================================================

let prettyValue (v: LValue) : string =
    match v with
    | LConst n -> string n
    | LVar x -> Ident.toLabel x

let writePrettyExpr (writer: System.IO.TextWriter) indent (e: LExpr) =
    let p = ExprPrinter<LExpr>(writer, indent)
    let values args = args |> List.map prettyValue |> String.concat ", "
    let names args = args |> List.map Ident.toLabel |> String.concat ", "
    let label = Ident.toLabel
    p.Run(e, fun depth node ->
        match node with
        | LLetVal(x, v, body) -> p.Next(depth, body, sprintf "let %s = %s" (label x) (prettyValue v))
        | LLetPrim(x, prim, args, body) ->
            let primStr =
                match prim with
                | LOp op -> sprintf "%A" op
                | LJsOp op -> sprintf "%A" op
                | LBuiltin name -> name
                | LSemanticBuiltin builtin -> sprintf "%s:%s" (HighLang.semanticDomainName builtin.Domain) builtin.Name
                | LIntrinsic intr -> sprintf "%A" intr
            p.Next(depth, body, sprintf "let %s = %s(%s)" (label x) primStr (values args))
        | LLetCont(name, pars, kind, contBody, body) ->
            let kindStr = match kind with OneShot -> "oneshot" | Escaping false -> "escaping" | Escaping true -> "escaping+env"
            p.Split(depth, sprintf "letcont[%s] %s(%s) =" kindStr (label name) (names pars), contBody, "in\n", depth, body)
        | LAppCont(cont, args) -> p.Text(sprintf "%s(%s)" (label cont) (values args))
        | LIfTaggedBool(c, t, f) ->
            p.Split(depth, sprintf "if[js-bool] %s then" (prettyValue c), t, "else\n", depth + 1, f)
        | LIfRawBool(c, t, f) ->
            p.Split(depth, sprintf "if[raw-bool] %s then" (prettyValue c), t, "else\n", depth + 1, f)
        | LHalt v -> p.Text(sprintf "halt %s" (prettyValue v))
        | LStore(width, ptr, v, body) ->
            p.Next(depth, body, sprintf "store[%A] %s <- %s" width (prettyValue ptr) (prettyValue v))
        | LLetLoad(x, width, _, ptr, body) ->
            p.Next(depth, body, sprintf "let %s = load[%A] %s" (label x) width (prettyValue ptr))
        | LLetAllocBox(x, init, body) -> p.Next(depth, body, sprintf "let %s = allocbox(%s)" (label x) (prettyValue init))
        | LLetLoadBox(x, box, body) -> p.Next(depth, body, sprintf "let %s = loadbox(%s)" (label x) (prettyValue box))
        | LStoreBox(box, v, body) -> p.Next(depth, body, sprintf "storebox %s <- %s" (prettyValue box) (prettyValue v))
        | LCall(x, fn, args, body) -> p.Next(depth, body, sprintf "let %s = call %s(%s)" (label x) (label fn) (values args))
        | LCallIndirect(x, addr, args, body) ->
            p.Next(depth, body, sprintf "let %s = call_indirect %s(%s)" (label x) (prettyValue addr) (values args))
        | LJsCall(x, fn, args, body) ->
            p.Next(depth, body, sprintf "let %s = js_call %s(%s)" (label x) (label fn) (values args))
        | LJsCallIndirect(x, addr, args, body) ->
            p.Next(depth, body, sprintf "let %s = js_call_indirect %s(%s)" (label x) (prettyValue addr) (values args))
        | LJsClosureCall(x, clo, args, body) ->
            p.Next(depth, body, sprintf "let %s = js_closure_call %s(%s)" (label x) (prettyValue clo) (values args))
        | LInternalClosureCall(x, clo, args, body) ->
            p.Next(depth, body, sprintf "let %s = internal_closure_call %s(%s)" (label x) (prettyValue clo) (values args))
        | LLetFuncAddr(x, fn, body) -> p.Next(depth, body, sprintf "let %s = &%s" (label x) (label fn))
        | LLetMakeClosure(x, fn, caps, body) ->
            p.Next(depth, body, sprintf "let %s = closure(%s, [%s])" (label x) (label fn) (values caps))
        | LLetJsPropGet(x, obj, prop, body) ->
            p.Next(depth, body, sprintf "let %s = %s.%s" (label x) (prettyValue obj) prop)
        | LLetJsPropGetDyn(x, obj, key, body) ->
            p.Next(depth, body, sprintf "let %s = %s[%s]" (label x) (prettyValue obj) (prettyValue key))
        | LJsPropSet(obj, prop, v, body) ->
            p.Next(depth, body, sprintf "%s.%s = %s" (prettyValue obj) prop (prettyValue v))
        | LJsPropSetDyn(obj, key, v, body) ->
            p.Next(depth, body, sprintf "%s[%s] = %s" (prettyValue obj) (prettyValue key) (prettyValue v))
        | LLetJsNewArray(x, elems, body) -> p.Next(depth, body, sprintf "let %s = [%s]" (label x) (values elems))
        | LLetICGet(x, obj, hash, _, body) ->
            p.Next(depth, body, sprintf "let %s = ic_get(%s, 0x%X)" (label x) (prettyValue obj) hash)
        | LLetEnvGet(x, env, slot, body) -> p.Next(depth, body, sprintf "let %s = %s[%d]" (label x) (label env) slot)
        | LPushCatch(handler, body) -> p.Next(depth, body, sprintf "push_catch %s" (label handler))
        | LPopCatch body -> p.Next(depth, body, "pop_catch")
        | LGuard(cond, siteId, liveArgs, body) ->
            p.Next(depth, body, sprintf "guard %s else transfer #%d(%s)" (prettyValue cond) siteId (values liveArgs))
        | LTry(body, catches, catchAll) ->
            p.Text("try =\n")
            match catchAll with
            | Some h ->
                p.PushNode(depth + 1, h)
                p.PushIndented(depth, "catch_all =\n")
                p.PushText("\n")
            | None -> ()
            let mutable separator = false
            for tag, pars, h in List.rev catches do
                if separator then p.PushText("\n")
                p.PushNode(depth + 1, h)
                p.PushIndented(depth, sprintf "catch #%d (%s) =\n" tag (names pars))
                separator <- true
            p.PushText("\n")
            p.PushNode(depth + 1, body)
        | LThrow(tag, payload) -> p.Text(sprintf "throw #%d(%s)" tag (values payload))
        | LTransfer(siteId, liveArgs) -> p.Text(sprintf "transfer #%d(%s)" siteId (values liveArgs)))

let prettyExpr (indent: string) (e: LExpr) : string =
    use writer = new System.IO.StringWriter()
    writePrettyExpr writer indent e
    writer.ToString()
