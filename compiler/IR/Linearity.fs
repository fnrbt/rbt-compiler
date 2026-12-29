/// CpsExpr -> LExpr.
///
/// Despite the name, this module no longer enforces linearity: variable names
/// carry over from CPS unchanged and may be referenced at any number of use
/// sites. The dup/drop nodes that made every variable single-use were erased
/// again by LowerToLowIR (LetDup aliased both names to one vreg; Drop lowered
/// to nothing) and fed nothing else -- GC stack maps are built in LowCodeGen
/// from per-vreg root classification and liveness -- so they were removed.
/// The module name is kept only to avoid churning every call site.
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
          | LAppCont _ | LThrow _ | LHalt _ -> ()
    push expr
    while not found && work.Count > 0 do
        match work.Pop() with
        | ScanExpr node -> visit node
        | ScanHandlers((_, _, handler) :: rest) ->
            if not rest.IsEmpty then work.Push(ScanHandlers rest)
            visit handler
        | ScanHandlers [] -> ()
    found

let internal iterLExpr action expr =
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
        | LThrow(tag, payload) -> p.Text(sprintf "throw #%d(%s)" tag (values payload)))

let prettyExpr (indent: string) (e: LExpr) : string =
    use writer = new System.IO.StringWriter()
    writePrettyExpr writer indent e
    writer.ToString()
