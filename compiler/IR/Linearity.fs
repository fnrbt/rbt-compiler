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
open System.Threading

// ============================================================================
// Linear CPS IR (CpsExpr + linearity nodes)
// ============================================================================

/// Lambda/continuation classification (mirrored from CpsConvert)
type LambdaKind =
    | OneShot      // Administrative: join points, loops - stack/inline
    | Escaping     // User lambdas: stored, returned - needs heap closure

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

let private semanticBuiltin domain name =
    LSemanticBuiltin(HighLang.semanticBuiltinRef domain name)

let private fsharpBuiltin name =
    semanticBuiltin FSharpSemantics name

let private javaScriptBuiltin name =
    semanticBuiltin JavaScriptSemantics name

let private runtimeBuiltin name =
    semanticBuiltin RuntimeSemantics name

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
    | LLetLoad of var: Ident * width: Js.IR.Types.Width * ptr: LValue * body: LExpr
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
    | LLetJsArrayGet of var: Ident * arr: LValue * idx: LValue * body: LExpr
    | LJsArraySet of arr: LValue * idx: LValue * value: LValue * body: LExpr
    | LLetJsNewArray of var: Ident * elems: LValue list * body: LExpr
    | LLetJsNewObject of var: Ident * props: (string * LValue) list * body: LExpr
    | LLetFuncAddr of var: Ident * funcName: Ident * body: LExpr
    | LLetICGet of var: Ident * obj: LValue * propHash: int64 * icDataAddr: int64 * body: LExpr

    // Continuation definition and application
    | LLetCont of name: Ident * params: Ident list * kind: LambdaKind * contBody: LExpr * body: LExpr
    | LAppCont of cont: Ident * args: LValue list

    // Conditional
    | LIfJsBool of cond: LValue * thn: LExpr * els: LExpr
    | LIfRawBool of cond: LValue * thn: LExpr * els: LExpr

    // Calls
    | LCall of var: Ident * func: Ident * args: LValue list * body: LExpr
    | LCallIndirect of var: Ident * addr: LValue * args: LValue list * body: LExpr
    | LJsCall of var: Ident * func: Ident * args: LValue list * body: LExpr
    | LJsCallIndirect of var: Ident * addr: LValue * args: LValue list * body: LExpr
    | LJsClosureCall of var: Ident * closure: LValue * args: LValue list * body: LExpr
    | LInternalClosureCall of var: Ident * closure: LValue * args: LValue list * body: LExpr
    | LFSharpClosureCall of var: Ident * closure: LValue * args: LValue list * body: LExpr

    // Exception handling
    | LPushCatch of handler: Ident * body: LExpr
    | LPopCatch of body: LExpr
    | LTry of body: LExpr
           * catches: (int * Ident list * LExpr) list
           * catchAll: LExpr option
    | LThrow of tag: int * payload: LValue list
    | LRethrow of depth: int

    // Halt
    | LHalt of LValue

/// Linear function definition
type LFunDef = {
    Name: Ident
    Params: Ident list
    HasThisParam: bool
    HasEnvParam: bool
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

let private rebuildIfLike raw cond thn els =
    if raw then LIfRawBool(cond, thn, els) else LIfJsBool(cond, thn, els)

let private isEnvParam (p: Ident) =
    let name = Ident.name p
    name = "env" || name.StartsWith("env_") || name.StartsWith("env$")

let private detectFunParams (ps: Ident list) : bool * bool =
    let isThisParam p =
        let name = Ident.name p
        name = "this"
        || name = "thisArg"
        || name = "_thisArg"
        || name = "thisValue"
        || name = "_thisValue"
        || name.StartsWith("thisArg_")
        || name.StartsWith("_thisArg_")
        || name.StartsWith("arrowThis")
    let hasThis =
        match ps with
        | _ :: second :: _ when isEnvParam second -> true
        | first :: _ ->
            isThisParam first
        | [] -> false
    let hasEnv =
        match ps with
        | _ :: second :: _ when isEnvParam second -> true
        | first :: _ -> isEnvParam first
        | [] -> false
    hasThis, hasEnv

// ============================================================================
// Free variable collection for LExpr (syntactic - no analysis needed)
// ============================================================================

/// Collect free variables in an LExpr
let rec freeVarsL (e: LExpr) : Set<Ident> =
    let freeValue v =
        match v with
        | LVar x -> Set.singleton x
        | LConst _ -> Set.empty

    let freeValues vs = vs |> List.map freeValue |> Set.unionMany

    match e with
    | LLetVal(var, value, body) ->
        Set.union (freeValue value) (Set.remove var (freeVarsL body))

    | LLetPrim(var, _, args, body) ->
        Set.union (freeValues args) (Set.remove var (freeVarsL body))

    | LLetLoad(var, _, ptr, body) ->
        Set.union (freeValue ptr) (Set.remove var (freeVarsL body))

    | LStore(_, ptr, value, body) ->
        Set.unionMany [freeValue ptr; freeValue value; freeVarsL body]

    | LLetAllocBox(var, initial, body) ->
        Set.union (freeValue initial) (Set.remove var (freeVarsL body))

    | LLetLoadBox(var, box, body) ->
        Set.union (freeValue box) (Set.remove var (freeVarsL body))

    | LStoreBox(box, value, body) ->
        Set.unionMany [freeValue box; freeValue value; freeVarsL body]

    | LLetMakeClosure(var, _, captures, body) ->
        Set.union (freeValues captures) (Set.remove var (freeVarsL body))

    | LLetEnvGet(var, env, _, body) ->
        Set.add env (Set.remove var (freeVarsL body))

    | LLetJsPropGet(var, obj, _, body) ->
        Set.union (freeValue obj) (Set.remove var (freeVarsL body))

    | LJsPropSet(obj, _, value, body) ->
        Set.unionMany [freeValue obj; freeValue value; freeVarsL body]

    | LLetJsPropGetDyn(var, obj, key, body) ->
        Set.unionMany [freeValue obj; freeValue key; Set.remove var (freeVarsL body)]

    | LJsPropSetDyn(obj, key, value, body) ->
        Set.unionMany [freeValue obj; freeValue key; freeValue value; freeVarsL body]

    | LLetJsArrayGet(var, arr, idx, body) ->
        Set.unionMany [freeValue arr; freeValue idx; Set.remove var (freeVarsL body)]

    | LJsArraySet(arr, idx, value, body) ->
        Set.unionMany [freeValue arr; freeValue idx; freeValue value; freeVarsL body]

    | LLetJsNewArray(var, elems, body) ->
        Set.union (freeValues elems) (Set.remove var (freeVarsL body))

    | LLetJsNewObject(var, props, body) ->
        let propFvs = props |> List.map (snd >> freeValue) |> Set.unionMany
        Set.union propFvs (Set.remove var (freeVarsL body))

    | LLetFuncAddr(var, _, body) ->
        Set.remove var (freeVarsL body)

    | LLetICGet(var, obj, _, _, body) ->
        Set.union (freeValue obj) (Set.remove var (freeVarsL body))

    | LPushCatch(_, body)
    | LPopCatch body ->
        freeVarsL body

    | LLetCont(name, pars, _, contBody, body) ->
        // Free vars of cont body minus params, union with free vars of body
        let contFv = Set.difference (freeVarsL contBody) (Set.ofList pars)
        Set.union contFv (freeVarsL body)

    | LAppCont(_, args) ->
        freeValues args

    | LIfJsBool(cond, thn, els)
    | LIfRawBool(cond, thn, els) ->
        Set.unionMany [freeValue cond; freeVarsL thn; freeVarsL els]

    | LCall(var, _, args, body) ->
        Set.union (freeValues args) (Set.remove var (freeVarsL body))

    | LCallIndirect(var, addr, args, body) ->
        Set.unionMany [freeValue addr; freeValues args; Set.remove var (freeVarsL body)]

    | LJsCall(var, _, args, body) ->
        Set.union (freeValues args) (Set.remove var (freeVarsL body))

    | LJsCallIndirect(var, addr, args, body) ->
        Set.unionMany [freeValue addr; freeValues args; Set.remove var (freeVarsL body)]

    | LJsClosureCall(var, closure, args, body) ->
        Set.unionMany [freeValue closure; freeValues args; Set.remove var (freeVarsL body)]
    | LInternalClosureCall(var, closure, args, body) ->
        Set.unionMany [freeValue closure; freeValues args; Set.remove var (freeVarsL body)]
    | LFSharpClosureCall(var, closure, args, body) ->
        Set.unionMany [freeValue closure; freeValues args; Set.remove var (freeVarsL body)]

    | LTry(body, catches, catchAll) ->
        let bodyFv = freeVarsL body
        let catchFvs = catches |> List.map (fun (_, pars, h) ->
            Set.difference (freeVarsL h) (Set.ofList pars))
        let catchAllFv = catchAll |> Option.map freeVarsL |> Option.defaultValue Set.empty
        Set.unionMany (bodyFv :: catchAllFv :: catchFvs)

    | LThrow(_, payload) ->
        freeValues payload

    | LRethrow _ ->
        Set.empty

    | LHalt v ->
        freeValue v

let rec private containsEnvGet (e: LExpr) : bool =
    match e with
    | LLetEnvGet _ -> true
    | LLetVal(_, _, body)
    | LLetPrim(_, _, _, body)
    | LLetLoad(_, _, _, body)
    | LStore(_, _, _, body)
    | LLetAllocBox(_, _, body)
    | LLetLoadBox(_, _, body)
    | LStoreBox(_, _, body)
    | LLetMakeClosure(_, _, _, body)
    | LLetJsPropGet(_, _, _, body)
    | LJsPropSet(_, _, _, body)
    | LLetJsPropGetDyn(_, _, _, body)
    | LJsPropSetDyn(_, _, _, body)
    | LLetJsArrayGet(_, _, _, body)
    | LJsArraySet(_, _, _, body)
    | LLetJsNewArray(_, _, body)
    | LLetJsNewObject(_, _, body)
    | LLetFuncAddr(_, _, body)
    | LLetICGet(_, _, _, _, body)
    | LCall(_, _, _, body)
    | LCallIndirect(_, _, _, body)
    | LJsCall(_, _, _, body)
    | LJsCallIndirect(_, _, _, body)
    | LJsClosureCall(_, _, _, body)
    | LInternalClosureCall(_, _, _, body)
    | LFSharpClosureCall(_, _, _, body)
    | LPushCatch(_, body)
    | LPopCatch body
    | LLetCont(_, _, _, _, body) -> containsEnvGet body
    | LAppCont _ | LThrow _ | LRethrow _ | LHalt _ -> false
    | LIfJsBool(_, thn, els)
    | LIfRawBool(_, thn, els) -> containsEnvGet thn || containsEnvGet els
    | LTry(body, catches, catchAll) ->
        containsEnvGet body
        || (catches |> List.exists (fun (_, _, h) -> containsEnvGet h))
        || (catchAll |> Option.exists containsEnvGet)

let private tryFindEnvId (expr: LExpr) : Ident option =
    let work = System.Collections.Generic.Stack<LExpr>()
    work.Push(expr)
    let mutable found = None
    while Option.isNone found && work.Count > 0 do
        match work.Pop() with
        | LLetEnvGet(_, env, _, body) ->
            found <- Some env
            work.Push(body)
        | LLetVal(_, _, body)
        | LLetPrim(_, _, _, body)
        | LLetLoad(_, _, _, body)
        | LStore(_, _, _, body)
        | LLetAllocBox(_, _, body)
        | LLetLoadBox(_, _, body)
        | LStoreBox(_, _, body)
        | LLetMakeClosure(_, _, _, body)
        | LLetJsPropGet(_, _, _, body)
        | LJsPropSet(_, _, _, body)
        | LLetJsPropGetDyn(_, _, _, body)
        | LJsPropSetDyn(_, _, _, body)
        | LLetJsArrayGet(_, _, _, body)
        | LJsArraySet(_, _, _, body)
        | LLetJsNewArray(_, _, body)
        | LLetJsNewObject(_, _, body)
        | LLetFuncAddr(_, _, body)
        | LLetICGet(_, _, _, _, body)
        | LCall(_, _, _, body)
        | LCallIndirect(_, _, _, body)
        | LJsCall(_, _, _, body)
        | LJsCallIndirect(_, _, _, body)
        | LJsClosureCall(_, _, _, body)
        | LInternalClosureCall(_, _, _, body)
        | LFSharpClosureCall(_, _, _, body) ->
            work.Push(body)
        | LPushCatch(_, body)
        | LPopCatch body ->
            work.Push(body)
        | LLetCont(_, _, _, contBody, body) ->
            work.Push(body)
            work.Push(contBody)
        | LIfJsBool(_, thn, els)
        | LIfRawBool(_, thn, els) ->
            work.Push(els)
            work.Push(thn)
        | LTry(body, catches, catchAll) ->
            work.Push(body)
            for (_, _, handler) in catches do work.Push(handler)
            catchAll |> Option.iter work.Push
        | LAppCont _ | LThrow _ | LRethrow _ | LHalt _ -> ()
    found

let private repairEnvParamFromBody (pars: Ident list) (body: LExpr) =
    let hasThisParam, hasEnvParam = detectFunParams pars
    if hasEnvParam then
        pars, hasThisParam, hasEnvParam
    else
        match tryFindEnvId body with
        | None -> pars, hasThisParam, hasEnvParam
        | Some envParam ->
            let pars' =
                if List.contains envParam pars then pars
                else
                    match pars with
                    | first :: rest when hasThisParam -> first :: envParam :: rest
                    | _ -> envParam :: pars
            let hasThisParam', hasEnvParam' = detectFunParams pars'
            pars', hasThisParam', hasEnvParam'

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
}

type private LinearizeWorkItem = {
    Ctx: LinearCtx
    Expr: CpsExpr
    Stack: (LExpr -> LExpr) list
    Cont: LExpr -> unit
}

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

    let work = System.Collections.Generic.Stack<LinearizeWorkItem>()
    let mutable result : LExpr option = None

    let push ctx expr stack cont =
        work.Push({ Ctx = ctx; Expr = expr; Stack = stack; Cont = cont })

    let rec addEnvGets (envParam: Ident) (slot: int) (fvs: Ident list) (innerBody: LExpr) : LExpr =
        match fvs with
        | [] -> innerBody
        | fv :: rest -> LLetEnvGet(fv, envParam, slot, addEnvGets envParam (slot + 1) rest innerBody)

    let rec scheduleCatchHandlers (curCtx: LinearCtx) (catches: (int * Ident list * CpsExpr) list)
                                 (acc: (int * Ident list * LExpr) list)
                                 (finish: (int * Ident list * LExpr) list -> unit) =
        match catches with
        | [] -> finish (List.rev acc)
        | (tag, pars, h) :: rest ->
            push curCtx h [] (fun lh ->
                scheduleCatchHandlers curCtx rest ((tag, pars, lh) :: acc) finish)

    push ctx e [] (fun l -> result <- Some l)

    while work.Count > 0 do
        let item = work.Pop()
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
            | CpsLetLoad(var, width, ptr, body) ->
                let lptr = linearizeValue ptr
                curStack <- (fun result -> LLetLoad(var, width, lptr, result)) :: curStack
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
                curStack <- (fun result -> LLetEnvGet(var, Ident.gen "env", slot, result)) :: curStack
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
            | CpsLetJsArrayGet(var, arr, idx, body) ->
                let larr = linearizeValue arr
                let lidx = linearizeValue idx
                curStack <- (fun result -> LLetJsArrayGet(var, larr, lidx, result)) :: curStack
                curExpr <- body
            | CpsJsArraySet(arr, idx, value, body) ->
                let larr = linearizeValue arr
                let lidx = linearizeValue idx
                let lvalue = linearizeValue value
                curStack <- (fun result -> LJsArraySet(larr, lidx, lvalue, result)) :: curStack
                curExpr <- body
            | CpsLetJsNewArray(var, elems, body) ->
                let lelems = linearizeValues elems
                curStack <- (fun result -> LLetJsNewArray(var, lelems, result)) :: curStack
                curExpr <- body
            | CpsLetJsNewObject(var, props, body) ->
                let lprops = props |> List.map (fun (name, v) -> (name, linearizeValue v))
                curStack <- (fun result -> LLetJsNewObject(var, lprops, result)) :: curStack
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
            let tmp = curCtx.Fresh.Fresh "call"
            item.Cont (applyStack (LCall(tmp, func, largs, LAppCont(cont, [LVar tmp]))) curStack)
        | CpsAppFunIndirect(addr, args, cont) ->
            let laddr = linearizeValue addr
            let largs = linearizeValues args
            let tmp = curCtx.Fresh.Fresh "calli"
            item.Cont (applyStack (LCallIndirect(tmp, laddr, largs, LAppCont(cont, [LVar tmp]))) curStack)
        | CpsAppJsFun(func, args, cont) ->
            let largs = linearizeValues args
            let tmp = curCtx.Fresh.Fresh "js_call"
            item.Cont (applyStack (LJsCall(tmp, func, largs, LAppCont(cont, [LVar tmp]))) curStack)
        | CpsAppJsFunIndirect(addr, args, cont) ->
            let laddr = linearizeValue addr
            let largs = linearizeValues args
            let tmp = curCtx.Fresh.Fresh "js_calli"
            item.Cont (applyStack (LJsCallIndirect(tmp, laddr, largs, LAppCont(cont, [LVar tmp]))) curStack)
        | CpsAppJsClosure(closure, args, cont) ->
            let lclosure = linearizeValue closure
            let largs = linearizeValues args
            let tmp = curCtx.Fresh.Fresh "js_clo"
            item.Cont (applyStack (LJsClosureCall(tmp, lclosure, largs, LAppCont(cont, [LVar tmp]))) curStack)
        | CpsAppInternalClosure(closure, args, cont) ->
            let lclosure = linearizeValue closure
            let largs = linearizeValues args
            let tmp = curCtx.Fresh.Fresh "clo"
            item.Cont (applyStack (LInternalClosureCall(tmp, lclosure, largs, LAppCont(cont, [LVar tmp]))) curStack)
        | CpsAppFSharpClosure(closure, args, cont) ->
            let lclosure = linearizeValue closure
            let largs = linearizeValues args
            let tmp = curCtx.Fresh.Fresh "fsharp_clo"
            item.Cont (applyStack (LFSharpClosureCall(tmp, lclosure, largs, LAppCont(cont, [LVar tmp]))) curStack)
        | CpsIfJsBool(cond, thn, els) ->
            let lcond = linearizeValue cond
            push curCtx thn [] (fun lthn ->
                push curCtx els [] (fun lels ->
                    item.Cont (applyStack (LIfJsBool(lcond, lthn, lels)) curStack)))
        | CpsIfRawBool(cond, thn, els) ->
            let lcond = linearizeValue cond
            push curCtx thn [] (fun lthn ->
                push curCtx els [] (fun lels ->
                    item.Cont (applyStack (LIfRawBool(lcond, lthn, lels)) curStack)))
        | CpsTry(body, catches, catchAll) ->
            push curCtx body [] (fun lbody ->
                scheduleCatchHandlers curCtx catches [] (fun lcatches ->
                    match catchAll with
                    | Some h ->
                        push curCtx h [] (fun lcatchAll ->
                            item.Cont (applyStack (LTry(lbody, lcatches, Some lcatchAll)) curStack))
                    | None ->
                        item.Cont (applyStack (LTry(lbody, lcatches, None)) curStack)))
        | CpsAppCont(cont, args) ->
            let largs = linearizeValues args
            item.Cont (applyStack (LAppCont(cont, largs)) curStack)
        | CpsThrow(tag, payload) ->
            let lpayload = linearizeValues payload
            item.Cont (applyStack (LThrow(tag, lpayload)) curStack)
        | CpsRethrow depth ->
            item.Cont (applyStack (LRethrow depth) curStack)
        | CpsHalt v ->
            let lv = linearizeValue v
            item.Cont (applyStack (LHalt lv) curStack)
        | CpsLetCont(name, pars, kind, contBody, body) ->
            push curCtx contBody [] (fun lcontBody ->
                let lkind =
                    match kind with
                    | CpsConvert.OneShot -> OneShot
                    | CpsConvert.Escaping -> Escaping

                match lkind with
                | OneShot ->
                    push curCtx body ((fun result -> LLetCont(name, pars, OneShot, lcontBody, result)) :: curStack) item.Cont
                | Escaping ->
                    let bodyFreeVars = freeVarsL lcontBody
                    let freeVars = Set.difference bodyFreeVars (Set.ofList pars) |> Set.toList
                    let isSelfRef = List.contains name freeVars
                    let captureVars = if isSelfRef then List.filter (fun v -> v <> name) freeVars else freeVars
                    let needsEnvParam = containsEnvGet lcontBody

                    if List.isEmpty captureVars && not isSelfRef && not needsEnvParam then
                        let frame =
                            fun result ->
                                LLetCont(name, pars, lkind, lcontBody,
                                    LLetMakeClosure(name, name, [], result))
                        push curCtx body (frame :: curStack) item.Cont
                    else
                        let envParam = Ident.gen ("env_" + Ident.toLabel name)
                        let envParams = envParam :: pars
                        let lcontBodyWithEnv = addEnvGets envParam 0 captureVars lcontBody
                        let lcontBodyFinal =
                            if isSelfRef then LLetVal(name, LVar envParam, lcontBodyWithEnv)
                            else lcontBodyWithEnv
                        let captureVals = captureVars |> List.map LVar
                        let frame =
                            fun result ->
                                LLetCont(name, envParams, lkind, lcontBodyFinal,
                                    LLetMakeClosure(name, name, captureVals, result))
                        push curCtx body (frame :: curStack) item.Cont)
        | CpsLetRec(funs, body) ->
            let rec scheduleFuns (remaining: CpsFunDef list) : unit =
                match remaining with
                | [] -> push curCtx body curStack item.Cont
                | f :: rest ->
                    push curCtx f.Body [] (fun lfunBody ->
                        let pars, hasThisParam, hasEnvParam = repairEnvParamFromBody f.Params lfunBody
                        curCtx.HoistedFuns.Add(({ Name = f.Name; Params = pars; HasThisParam = hasThisParam; HasEnvParam = hasEnvParam; Body = lfunBody } : LFunDef))
                        scheduleFuns rest)
            scheduleFuns funs
        | _ ->
            failwith "internal linearize: unhandled sequential form after peeling"

    match result with
    | Some l -> l
    | None -> failwith "linearize produced no result"

// ============================================================================
// Entry points
// ============================================================================

/// Linearize a CPS program
let private linearizeProgramDirect (optimizationContract: ProgramOptimizationContract) (prog: CpsProgram) : LProgram =
    let fresh = FreshGen()
    let hoisted = ResizeArray<LFunDef>()

    let linearizeFun (f: CpsFunDef) : LFunDef =
        let sw = System.Diagnostics.Stopwatch.StartNew()
        let ctx = { Fresh = fresh; HoistedFuns = hoisted }
        let body = linearize ctx f.Body
        let t = sw.ElapsedMilliseconds
        if t > 200L then
            eprintfn "[linearity-func] '%s' linearized in %dms" (Ident.toLabel f.Name) t
        let pars, hasThisParam, hasEnvParam = repairEnvParamFromBody f.Params body
        { Name = f.Name
          Params = pars
          HasThisParam = hasThisParam
          HasEnvParam = hasEnvParam
          Body = body }

    let linearProgram =
        { Functions = (prog.Functions |> List.map linearizeFun) @ (hoisted |> Seq.toList)
          Main = linearize { Fresh = fresh; HoistedFuns = hoisted } prog.Main }
    let optimized =
        (linearProgram, packProgramPasses)
        ||> List.fold (fun program pass -> pass.Run program)
    optimized

let linearizeProgramWithOptimizationContract (optimizationContract: ProgramOptimizationContract) (prog: CpsProgram) : LProgram =
    let mutable result = Unchecked.defaultof<LProgram>
    let mutable error: exn option = None
    let worker =
        Thread(ThreadStart(fun () ->
            try
                result <- linearizeProgramDirect optimizationContract prog
            with ex ->
                error <- Some ex
        ), 1024 * 1024 * 1024)
    worker.Start()
    worker.Join()
    match error with
    | Some ex -> raise ex
    | None -> result

let linearizeProgram (prog: CpsProgram) : LProgram =
    linearizeProgramWithOptimizationContract ProgramOptimizationContract.openWorld prog

// ============================================================================
// Pretty printer
// ============================================================================

let rec prettyValue (v: LValue) : string =
    match v with
    | LConst n -> string n
    | LVar x -> Ident.toLabel x

let rec prettyExpr (indent: string) (e: LExpr) : string =
    let i = indent + "  "
    match e with
    | LLetVal(x, v, body) ->
        sprintf "%slet %s = %s\n%s" indent (Ident.toLabel x) (prettyValue v) (prettyExpr indent body)
    | LLetPrim(x, prim, args, body) ->
        let primStr =
            match prim with
            | LOp op -> sprintf "%A" op
            | LJsOp op -> sprintf "%A" op
            | LBuiltin name -> name
            | LSemanticBuiltin builtin -> sprintf "%s:%s" (HighLang.semanticDomainName builtin.Domain) builtin.Name
            | LIntrinsic intr -> sprintf "%A" intr
        let argsStr = args |> List.map prettyValue |> String.concat ", "
        sprintf "%slet %s = %s(%s)\n%s" indent (Ident.toLabel x) primStr argsStr (prettyExpr indent body)
    | LLetCont(name, pars, kind, contBody, body) ->
        let kindStr = match kind with OneShot -> "oneshot" | Escaping -> "escaping"
        sprintf "%sletcont[%s] %s(%s) =\n%s%sin\n%s" indent kindStr (Ident.toLabel name) (pars |> List.map Ident.toLabel |> String.concat ", ") (prettyExpr i contBody) indent (prettyExpr indent body)
    | LAppCont(cont, args) ->
        sprintf "%s%s(%s)" indent (Ident.toLabel cont) (args |> List.map prettyValue |> String.concat ", ")
    | LIfJsBool(c, t, e) ->
        sprintf "%sif[js-bool] %s then\n%s%selse\n%s" indent (prettyValue c) (prettyExpr i t) indent (prettyExpr i e)
    | LIfRawBool(c, t, e) ->
        sprintf "%sif[raw-bool] %s then\n%s%selse\n%s" indent (prettyValue c) (prettyExpr i t) indent (prettyExpr i e)
    | LHalt v ->
        sprintf "%shalt %s" indent (prettyValue v)
    | LStore(width, ptr, value, body) ->
        sprintf "%sstore[%A] %s <- %s\n%s" indent width (prettyValue ptr) (prettyValue value) (prettyExpr indent body)
    | LLetLoad(x, width, ptr, body) ->
        sprintf "%slet %s = load[%A] %s\n%s" indent (Ident.toLabel x) width (prettyValue ptr) (prettyExpr indent body)
    | LLetAllocBox(x, init, body) ->
        sprintf "%slet %s = allocbox(%s)\n%s" indent (Ident.toLabel x) (prettyValue init) (prettyExpr indent body)
    | LLetLoadBox(x, box, body) ->
        sprintf "%slet %s = loadbox(%s)\n%s" indent (Ident.toLabel x) (prettyValue box) (prettyExpr indent body)
    | LStoreBox(box, value, body) ->
        sprintf "%sstorebox %s <- %s\n%s" indent (prettyValue box) (prettyValue value) (prettyExpr indent body)
    | LCall(x, func, args, body) ->
        let argsStr = args |> List.map prettyValue |> String.concat ", "
        sprintf "%slet %s = call %s(%s)\n%s" indent (Ident.toLabel x) (Ident.toLabel func) argsStr (prettyExpr indent body)
    | LCallIndirect(x, addr, args, body) ->
        let argsStr = args |> List.map prettyValue |> String.concat ", "
        sprintf "%slet %s = call_indirect %s(%s)\n%s" indent (Ident.toLabel x) (prettyValue addr) argsStr (prettyExpr indent body)
    | LJsCall(x, func, args, body) ->
        let argsStr = args |> List.map prettyValue |> String.concat ", "
        sprintf "%slet %s = js_call %s(%s)\n%s" indent (Ident.toLabel x) (Ident.toLabel func) argsStr (prettyExpr indent body)
    | LJsCallIndirect(x, addr, args, body) ->
        let argsStr = args |> List.map prettyValue |> String.concat ", "
        sprintf "%slet %s = js_call_indirect %s(%s)\n%s" indent (Ident.toLabel x) (prettyValue addr) argsStr (prettyExpr indent body)
    | LJsClosureCall(x, closure, args, body) ->
        let argsStr = args |> List.map prettyValue |> String.concat ", "
        sprintf "%slet %s = js_closure_call %s(%s)\n%s" indent (Ident.toLabel x) (prettyValue closure) argsStr (prettyExpr indent body)
    | LLetFuncAddr(x, funcName, body) ->
        sprintf "%slet %s = &%s\n%s" indent (Ident.toLabel x) (Ident.toLabel funcName) (prettyExpr indent body)
    | LLetMakeClosure(x, funcName, caps, body) ->
        sprintf "%slet %s = closure(%s, [%s])\n%s" indent (Ident.toLabel x) (Ident.toLabel funcName) (caps |> List.map prettyValue |> String.concat ", ") (prettyExpr indent body)
    | LLetJsNewObject(x, props, body) ->
        let propsStr = props |> List.map (fun (k, v) -> sprintf "%s: %s" k (prettyValue v)) |> String.concat ", "
        sprintf "%slet %s = { %s }\n%s" indent (Ident.toLabel x) propsStr (prettyExpr indent body)
    | LLetJsPropGet(x, obj, prop, body) ->
        sprintf "%slet %s = %s.%s\n%s" indent (Ident.toLabel x) (prettyValue obj) prop (prettyExpr indent body)
    | LLetJsPropGetDyn(x, obj, key, body) ->
        sprintf "%slet %s = %s[%s]\n%s" indent (Ident.toLabel x) (prettyValue obj) (prettyValue key) (prettyExpr indent body)
    | LJsPropSet(obj, prop, v, body) ->
        sprintf "%s%s.%s = %s\n%s" indent (prettyValue obj) prop (prettyValue v) (prettyExpr indent body)
    | LJsPropSetDyn(obj, key, v, body) ->
        sprintf "%s%s[%s] = %s\n%s" indent (prettyValue obj) (prettyValue key) (prettyValue v) (prettyExpr indent body)
    | LLetJsArrayGet(x, arr, idx, body) ->
        sprintf "%slet %s = %s[%s]\n%s" indent (Ident.toLabel x) (prettyValue arr) (prettyValue idx) (prettyExpr indent body)
    | LJsArraySet(arr, idx, v, body) ->
        sprintf "%s%s[%s] = %s\n%s" indent (prettyValue arr) (prettyValue idx) (prettyValue v) (prettyExpr indent body)
    | LLetJsNewArray(x, elems, body) ->
        sprintf "%slet %s = [%s]\n%s" indent (Ident.toLabel x) (elems |> List.map prettyValue |> String.concat ", ") (prettyExpr indent body)
    | LLetICGet(x, obj, propHash, _, body) ->
        sprintf "%slet %s = ic_get(%s, 0x%X)\n%s" indent (Ident.toLabel x) (prettyValue obj) propHash (prettyExpr indent body)
    | LTry(body, catches, catchAll) ->
        let catchesStr =
            catches
            |> List.map (fun (tag, pars, h) ->
                sprintf "%scatch #%d (%s) =\n%s" indent tag (pars |> List.map Ident.toLabel |> String.concat ", ") (prettyExpr i h))
            |> String.concat "\n"
        let catchAllStr =
            match catchAll with
            | Some h -> sprintf "\n%scatch_all =\n%s" indent (prettyExpr i h)
            | None -> ""
        sprintf "%stry =\n%s\n%s%s" indent (prettyExpr i body) catchesStr catchAllStr
    | LInternalClosureCall(x, clo, args, body) ->
        sprintf "%slet %s = internal_closure_call %s(%s)\n%s" indent (Ident.toLabel x) (prettyValue clo) (args |> List.map prettyValue |> String.concat ", ") (prettyExpr indent body)
    | LFSharpClosureCall(x, clo, args, body) ->
        sprintf "%slet %s = fsharp_closure_call %s(%s)\n%s" indent (Ident.toLabel x) (prettyValue clo) (args |> List.map prettyValue |> String.concat ", ") (prettyExpr indent body)
    | LLetEnvGet(x, env, slot, body) ->
        sprintf "%slet %s = %s[%d]\n%s" indent (Ident.toLabel x) (Ident.toLabel env) slot (prettyExpr indent body)
    | LPushCatch(handler, body) ->
        sprintf "%spush_catch %s\n%s" indent (Ident.toLabel handler) (prettyExpr indent body)
    | LPopCatch body ->
        sprintf "%spop_catch\n%s" indent (prettyExpr indent body)
    | LThrow(tag, payload) ->
        sprintf "%sthrow #%d(%s)" indent tag (payload |> List.map prettyValue |> String.concat ", ")
    | LRethrow depth ->
        sprintf "%srethrow %d" indent depth
    | _ -> sprintf "%s<unhandled>" indent
