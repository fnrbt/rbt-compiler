/// Linearity Pass for CPS
/// Transforms CpsExpr to enforce linear use of variables:
/// - Variables used 0 times → insert Drop
/// - Variables used 2+ times → insert LetDup
///
/// After this pass, each variable is used exactly once.
module Js.IR.Linearity

open Js.IR.Ident
open Js.IR.CpsConvert
open System.Threading

// ============================================================================
// Linear CPS IR (CpsExpr + linearity nodes)
// ============================================================================

/// Lambda/continuation classification (mirrored from CpsConvert)
type LambdaKind =
    | OneShot      // Administrative: join points, loops - stack/inline
    | AwaitResume  // Await continuation: OneShot semantics, but lifted to function for saving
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
    | LIntrinsic of Js.IR.Types.Intrinsic

/// Linear CPS expressions
type LExpr =
    // Bind value
    | LLetVal of var: Ident * value: LValue * body: LExpr

    // Primitive operation
    | LLetPrim of var: Ident * prim: LPrim * args: LValue list * body: LExpr

    // Linearity management
    | LLetDup of var1: Ident * var2: Ident * source: LValue * body: LExpr
    | LDrop of var: Ident * body: LExpr

    // Memory operations
    | LLetLoad of var: Ident * width: Js.IR.Types.Width * ptr: LValue * body: LExpr
    | LStore of width: Js.IR.Types.Width * ptr: LValue * value: LValue * body: LExpr

    // Box operations (will lower to memory)
    | LLetAllocBox of var: Ident * initial: LValue * body: LExpr
    | LLetLoadBox of var: Ident * box: LValue * body: LExpr
    | LStoreBox of box: LValue * value: LValue * body: LExpr

    // Closure operations (will lower to memory)
    | LLetMakeClosure of var: Ident * funcName: Ident * captures: LValue list * body: LExpr
    | LLetEnvGet of var: Ident * slot: int * body: LExpr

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
    | LLetAwait of var: Ident * promise: LValue * asyncPromise: Ident * resumeCont: Ident * resumeBody: LExpr

    // Continuation definition and application
    | LLetCont of name: Ident * params: Ident list * kind: LambdaKind * contBody: LExpr * body: LExpr
    | LAppCont of cont: Ident * args: LValue list

    // Conditional
    | LIf of cond: LValue * thn: LExpr * els: LExpr

    // Calls
    | LCall of var: Ident * func: Ident * args: LValue list * body: LExpr
    | LCallIndirect of var: Ident * addr: LValue * args: LValue list * body: LExpr
    | LClosureCall of var: Ident * closure: LValue * args: LValue list * body: LExpr

    // Exception handling
    | LTry of body: LExpr
           * catches: (int * Ident list * LExpr) list
           * catchAll: LExpr option
    | LThrow of tag: int * payload: LValue list
    | LRethrow of depth: int

    // Note: LAwait no longer exists - await is expanded at CPS level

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

let private detectFunParams (ps: Ident list) : bool * bool =
    let hasThis =
        match ps with
        | first :: _ ->
            first = Ident.gen "this" || (Ident.name first).StartsWith("arrowThis")
        | [] -> false
    let hasEnv =
        match ps with
        | _ :: second :: _ when hasThis -> second = Ident.gen "env"
        | first :: _ -> first = Ident.gen "env"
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

    | LLetDup(var1, var2, src, body) ->
        let bodyFv = freeVarsL body
        Set.union (freeValue src) (bodyFv |> Set.remove var1 |> Set.remove var2)

    | LDrop(var, body) ->
        Set.add var (freeVarsL body)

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

    | LLetEnvGet(var, _, body) ->
        Set.remove var (freeVarsL body)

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

    | LLetAwait(var, promise, asyncPromise, resumeCont, resumeBody) ->
        Set.unionMany [
            freeValue promise
            Set.ofList [asyncPromise; resumeCont]
            Set.remove var (freeVarsL resumeBody)
        ]

    | LLetCont(name, pars, _, contBody, body) ->
        // Free vars of cont body minus params, union with free vars of body
        let contFv = Set.difference (freeVarsL contBody) (Set.ofList pars)
        Set.union contFv (freeVarsL body)

    | LAppCont(_, args) ->
        freeValues args

    | LIf(cond, thn, els) ->
        Set.unionMany [freeValue cond; freeVarsL thn; freeVarsL els]

    | LCall(var, _, args, body) ->
        Set.union (freeValues args) (Set.remove var (freeVarsL body))

    | LCallIndirect(var, addr, args, body) ->
        Set.unionMany [freeValue addr; freeValues args; Set.remove var (freeVarsL body)]

    | LClosureCall(var, closure, args, body) ->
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
    | LLetDup(_, _, _, body)
    | LDrop(_, body)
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
    | LClosureCall(_, _, _, body)
    | LLetCont(_, _, _, _, body) -> containsEnvGet body
    | LAppCont _ | LThrow _ | LRethrow _ | LHalt _ -> false
    | LLetAwait(_, _, _, _, resumeBody) -> containsEnvGet resumeBody
    | LIf(_, thn, els) -> containsEnvGet thn || containsEnvGet els
    | LTry(body, catches, catchAll) ->
        containsEnvGet body
        || (catches |> List.exists (fun (_, _, h) -> containsEnvGet h))
        || (catchAll |> Option.exists containsEnvGet)

// ============================================================================
// Use counting
// ============================================================================

/// Count uses of each variable in an expression using a single mutable dictionary.
/// Iterative walk to avoid stack overflows on long cons-shaped CPS terms.
let countUses (e: CpsExpr) : System.Collections.Generic.Dictionary<Ident, int> =
    let counts = System.Collections.Generic.Dictionary<Ident, int>()
    let inline addUse (var: Ident) =
        match counts.TryGetValue(var) with
        | true, n -> counts.[var] <- n + 1
        | _ -> counts.[var] <- 1
    let countValue = function CpsVar x -> addUse x | CpsConst _ -> ()
    let countValues vs = List.iter countValue vs
    let work = System.Collections.Generic.Stack<CpsExpr>()
    work.Push(e)
    while work.Count > 0 do
        match work.Pop() with
        | CpsLetVal(_, v, body) ->
            countValue v
            work.Push(body)
        | CpsLetPrim(_, _, args, body) ->
            countValues args
            work.Push(body)
        | CpsLetLoad(_, _, ptr, body) ->
            countValue ptr
            work.Push(body)
        | CpsStore(_, ptr, value, body) ->
            countValue ptr
            countValue value
            work.Push(body)
        | CpsLetAllocBox(_, initial, body) ->
            countValue initial
            work.Push(body)
        | CpsLetLoadBox(_, box, body) ->
            countValue box
            work.Push(body)
        | CpsStoreBox(box, value, body) ->
            countValue box
            countValue value
            work.Push(body)
        | CpsLetMakeClosure(_, _, captures, body) ->
            countValues captures
            work.Push(body)
        | CpsLetEnvGet(_, _, body) ->
            work.Push(body)
        | CpsLetJsPropGet(_, obj, _, body) ->
            countValue obj
            work.Push(body)
        | CpsJsPropSet(obj, _, value, body) ->
            countValue obj
            countValue value
            work.Push(body)
        | CpsLetJsPropGetDyn(_, obj, key, body) ->
            countValue obj
            countValue key
            work.Push(body)
        | CpsJsPropSetDyn(obj, key, value, body) ->
            countValue obj
            countValue key
            countValue value
            work.Push(body)
        | CpsLetJsArrayGet(_, arr, idx, body) ->
            countValue arr
            countValue idx
            work.Push(body)
        | CpsJsArraySet(arr, idx, value, body) ->
            countValue arr
            countValue idx
            countValue value
            work.Push(body)
        | CpsLetJsNewArray(_, elems, body) ->
            countValues elems
            work.Push(body)
        | CpsLetJsNewObject(_, props, body) ->
            List.iter (snd >> countValue) props
            work.Push(body)
        | CpsLetFuncAddr(_, _, body) ->
            work.Push(body)
        | CpsLetICGet(_, obj, _, _, body) ->
            countValue obj
            work.Push(body)
        | CpsAppFun(_, args, _) ->
            countValues args
        | CpsAppFunIndirect(addr, args, _) ->
            countValue addr
            countValues args
        | CpsAppClosure(closure, args, _) ->
            countValue closure
            countValues args
        | CpsLetCont(_, _, _, contBody, body) ->
            work.Push(body)
            work.Push(contBody)
        | CpsIf(cond, thn, els) ->
            countValue cond
            work.Push(els)
            work.Push(thn)
        | CpsLetRec(funs, body) ->
            work.Push(body)
            for f in funs do work.Push(f.Body)
        | CpsTry(body, catches, catchAll) ->
            work.Push(body)
            for (_, _, h) in catches do work.Push(h)
            match catchAll with
            | Some h -> work.Push(h)
            | None -> ()
        | CpsAppCont(_, args) ->
            countValues args
        | CpsThrow(_, payload) ->
            countValues payload
        | CpsRethrow _ -> ()
        | CpsHalt v ->
            countValue v

    counts

// ============================================================================
// Linearization transformation
// ============================================================================

type FreshGen() =
    let mutable counter = 0
    member _.Fresh(prefix: string) : Ident =
        counter <- counter + 1
        Ident.gen (prefix + "_" + string counter)

/// Context for linearization
type LinearCtx = {
    Fresh: FreshGen
    /// Mutable map from original var to list of available copies
    /// Consuming a copy shortens the list; empty means consumed
    Copies: System.Collections.Generic.Dictionary<Ident, Ident list>
    /// Functions hoisted out of CpsLetRec during linearization.
    HoistedFuns: ResizeArray<LFunDef>
}

type private LinearizeWorkItem = {
    Ctx: LinearCtx
    Expr: CpsExpr
    Stack: (LExpr -> LExpr) list
    Cont: LExpr -> unit
}

/// Get a copy of a variable (consumes one copy, mutates ctx.Copies)
let getCopy (ctx: LinearCtx) (var: Ident) : Ident =
    match ctx.Copies.TryGetValue(var) with
    | true, (copy :: rest) ->
        ctx.Copies.[var] <- rest
        copy
    | true, [] ->
        failwithf "Variable %s already consumed (no copies left)" (Ident.toLabel var)
    | false, _ ->
        // Not tracked, use as-is (external variable)
        var

/// Convert CpsValue to LValue, consuming a copy if needed (mutates ctx.Copies)
let linearizeValue (ctx: LinearCtx) (v: CpsValue) : LValue =
    match v with
    | CpsConst n -> LConst n
    | CpsVar x -> LVar (getCopy ctx x)

/// Convert list of values (mutates ctx.Copies)
let linearizeValues (ctx: LinearCtx) (vs: CpsValue list) : LValue list =
    vs |> List.map (linearizeValue ctx)

/// Convert CpsPrim to LPrim
let linearizePrim (p: CpsPrim) : LPrim =
    match p with
    | CpsOp op -> LOp op
    | CpsJsOp op -> LJsOp op
    | CpsBuiltin name -> LBuiltin name
    | CpsIntrinsic intr -> LIntrinsic intr

/// Linearize an expression (iterative for sequential cases, stack-safe)
/// For each binding, we look up pre-computed use counts and insert LetDup as needed
let rec linearize (ctx: LinearCtx) (e: CpsExpr) : LExpr =
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let counts = countUses e
    let tCount = sw.ElapsedMilliseconds
    sw.Restart()
    let result = linearizeWithCounts ctx counts e
    let tLinear = sw.ElapsedMilliseconds
    if tCount > 100L || tLinear > 100L then
        eprintfn "[linearity-detail] countUses=%dms linearizeWithCounts=%dms entries=%d" tCount tLinear counts.Count
    result

and linearizeWithCounts (ctx: LinearCtx) (useCounts: System.Collections.Generic.Dictionary<Ident, int>) (e: CpsExpr) : LExpr =
    let inline getUseCount (var: Ident) =
        match useCounts.TryGetValue(var) with
        | true, n -> n
        | _ -> 0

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

    let rec addEnvGets (slot: int) (fvs: Ident list) (innerBody: LExpr) : LExpr =
        match fvs with
        | [] -> innerBody
        | fv :: rest -> LLetEnvGet(fv, slot, addEnvGets (slot + 1) rest innerBody)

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
                let lv = linearizeValue curCtx value
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetVal(var, lv, wrapper result)) :: curStack
                curExpr <- body
            | CpsLetPrim(var, prim, args, body) ->
                let largs = linearizeValues curCtx args
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetPrim(var, linearizePrim prim, largs, wrapper result)) :: curStack
                curExpr <- body
            | CpsLetLoad(var, width, ptr, body) ->
                let lptr = linearizeValue curCtx ptr
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetLoad(var, width, lptr, wrapper result)) :: curStack
                curExpr <- body
            | CpsStore(width, ptr, value, body) ->
                let lptr = linearizeValue curCtx ptr
                let lvalue = linearizeValue curCtx value
                curStack <- (fun result -> LStore(width, lptr, lvalue, result)) :: curStack
                curExpr <- body
            | CpsLetAllocBox(var, initial, body) ->
                let linitial = linearizeValue curCtx initial
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetAllocBox(var, linitial, wrapper result)) :: curStack
                curExpr <- body
            | CpsLetLoadBox(var, box, body) ->
                let lbox = linearizeValue curCtx box
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetLoadBox(var, lbox, wrapper result)) :: curStack
                curExpr <- body
            | CpsStoreBox(box, value, body) ->
                let lbox = linearizeValue curCtx box
                let lvalue = linearizeValue curCtx value
                curStack <- (fun result -> LStoreBox(lbox, lvalue, result)) :: curStack
                curExpr <- body
            | CpsLetMakeClosure(var, funcName, captures, body) ->
                let lcaptures = linearizeValues curCtx captures
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetMakeClosure(var, funcName, lcaptures, wrapper result)) :: curStack
                curExpr <- body
            | CpsLetEnvGet(var, slot, body) ->
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetEnvGet(var, slot, wrapper result)) :: curStack
                curExpr <- body
            | CpsLetJsPropGet(var, obj, prop, body) ->
                let lobj = linearizeValue curCtx obj
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetJsPropGet(var, lobj, prop, wrapper result)) :: curStack
                curExpr <- body
            | CpsJsPropSet(obj, prop, value, body) ->
                let lobj = linearizeValue curCtx obj
                let lvalue = linearizeValue curCtx value
                curStack <- (fun result -> LJsPropSet(lobj, prop, lvalue, result)) :: curStack
                curExpr <- body
            | CpsLetJsPropGetDyn(var, obj, key, body) ->
                let lobj = linearizeValue curCtx obj
                let lkey = linearizeValue curCtx key
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetJsPropGetDyn(var, lobj, lkey, wrapper result)) :: curStack
                curExpr <- body
            | CpsJsPropSetDyn(obj, key, value, body) ->
                let lobj = linearizeValue curCtx obj
                let lkey = linearizeValue curCtx key
                let lvalue = linearizeValue curCtx value
                curStack <- (fun result -> LJsPropSetDyn(lobj, lkey, lvalue, result)) :: curStack
                curExpr <- body
            | CpsLetJsArrayGet(var, arr, idx, body) ->
                let larr = linearizeValue curCtx arr
                let lidx = linearizeValue curCtx idx
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetJsArrayGet(var, larr, lidx, wrapper result)) :: curStack
                curExpr <- body
            | CpsJsArraySet(arr, idx, value, body) ->
                let larr = linearizeValue curCtx arr
                let lidx = linearizeValue curCtx idx
                let lvalue = linearizeValue curCtx value
                curStack <- (fun result -> LJsArraySet(larr, lidx, lvalue, result)) :: curStack
                curExpr <- body
            | CpsLetJsNewArray(var, elems, body) ->
                let lelems = linearizeValues curCtx elems
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetJsNewArray(var, lelems, wrapper result)) :: curStack
                curExpr <- body
            | CpsLetJsNewObject(var, props, body) ->
                let lprops = props |> List.map (fun (name, v) -> (name, linearizeValue curCtx v))
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetJsNewObject(var, lprops, wrapper result)) :: curStack
                curExpr <- body
            | CpsLetFuncAddr(var, funcName, body) ->
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetFuncAddr(var, funcName, wrapper result)) :: curStack
                curExpr <- body
            | CpsLetICGet(var, obj, propHash, icDataAddr, body) ->
                let lobj = linearizeValue curCtx obj
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetICGet(var, lobj, propHash, icDataAddr, wrapper result)) :: curStack
                curExpr <- body
            | _ ->
                continuePeeling <- false

        match curExpr with
        | CpsAppFun(func, args, cont) ->
            let largs = linearizeValues curCtx args
            let tmp = curCtx.Fresh.Fresh "call"
            item.Cont (applyStack (LCall(tmp, func, largs, LAppCont(cont, [LVar tmp]))) curStack)
        | CpsAppFunIndirect(addr, args, cont) ->
            let laddr = linearizeValue curCtx addr
            let largs = linearizeValues curCtx args
            let tmp = curCtx.Fresh.Fresh "calli"
            item.Cont (applyStack (LCallIndirect(tmp, laddr, largs, LAppCont(cont, [LVar tmp]))) curStack)
        | CpsAppClosure(closure, args, cont) ->
            let lclosure = linearizeValue curCtx closure
            let largs = linearizeValues curCtx args
            let tmp = curCtx.Fresh.Fresh "clo"
            item.Cont (applyStack (LClosureCall(tmp, lclosure, largs, LAppCont(cont, [LVar tmp]))) curStack)
        | CpsIf(cond, thn, els) ->
            let lcond = linearizeValue curCtx cond
            push curCtx thn [] (fun lthn ->
                push curCtx els [] (fun lels ->
                    item.Cont (applyStack (LIf(lcond, lthn, lels)) curStack)))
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
            let largs = linearizeValues curCtx args
            item.Cont (applyStack (LAppCont(cont, largs)) curStack)
        | CpsThrow(tag, payload) ->
            let lpayload = linearizeValues curCtx payload
            item.Cont (applyStack (LThrow(tag, lpayload)) curStack)
        | CpsRethrow depth ->
            item.Cont (applyStack (LRethrow depth) curStack)
        | CpsHalt v ->
            let lv = linearizeValue curCtx v
            item.Cont (applyStack (LHalt lv) curStack)
        | CpsLetCont(name, pars, kind, contBody, body) ->
            let contCtx = { curCtx with Copies = System.Collections.Generic.Dictionary<Ident, Ident list>() }
            push contCtx contBody [] (fun lcontBody ->
                let lkind =
                    match kind with
                    | CpsConvert.OneShot -> OneShot
                    | CpsConvert.AwaitResume -> AwaitResume
                    | CpsConvert.Escaping -> Escaping

                match lkind with
                | OneShot ->
                    push curCtx body ((fun result -> LLetCont(name, pars, OneShot, lcontBody, result)) :: curStack) item.Cont
                | AwaitResume
                | Escaping ->
                    match lkind, pars, body with
                    | AwaitResume, [resumeParam], CpsLetPrim(v, CpsBuiltin "await", [promise; CpsVar asyncPromise], CpsAppCont(kname, [CpsVar arg]))
                        when kname = name && v = arg ->
                        let promiseValue = linearizeValue curCtx promise
                        let awaitBody = LLetAwait(resumeParam, promiseValue, asyncPromise, name, lcontBody)
                        let freeVars = freeVarsL awaitBody |> Set.toList
                        let isSelfRef = List.contains name freeVars
                        let captureVars = if isSelfRef then List.filter (fun v -> v <> name) freeVars else freeVars
                        let needsEnvParam = containsEnvGet awaitBody

                        if List.isEmpty captureVars && not isSelfRef && not needsEnvParam then
                            item.Cont (applyStack (LLetCont(name, [], AwaitResume, awaitBody,
                                LLetMakeClosure(name, name, [], awaitBody))) curStack)
                        else
                            let envParam = Ident.gen "env"
                            let envParams = [envParam]
                            let awaitBodyWithEnv = addEnvGets 0 captureVars awaitBody
                            let awaitBodyFinal =
                                if isSelfRef then LLetVal(name, LVar envParam, awaitBodyWithEnv)
                                else awaitBodyWithEnv
                            let captureVals = captureVars |> List.map (fun fv -> linearizeValue curCtx (CpsVar fv))
                            item.Cont (applyStack (LLetCont(name, envParams, AwaitResume, awaitBodyFinal,
                                LLetMakeClosure(name, name, captureVals, awaitBody))) curStack)
                    | _ ->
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
                        let envParam = Ident.gen "env"
                        let envParams = envParam :: pars
                        let lcontBodyWithEnv = addEnvGets 0 captureVars lcontBody
                        let lcontBodyFinal =
                            if isSelfRef then LLetVal(name, LVar envParam, lcontBodyWithEnv)
                            else lcontBodyWithEnv
                        let captureVals = captureVars |> List.map (fun fv -> linearizeValue curCtx (CpsVar fv))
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
                    let funCtx = { curCtx with Copies = System.Collections.Generic.Dictionary<Ident, Ident list>() }
                    push funCtx f.Body [] (fun lfunBody ->
                        let hasThisParam, hasEnvParam = detectFunParams f.Params
                        curCtx.HoistedFuns.Add(({ Name = f.Name; Params = f.Params; HasThisParam = hasThisParam; HasEnvParam = hasEnvParam; Body = lfunBody } : LFunDef))
                        scheduleFuns rest)
            scheduleFuns funs
        | _ ->
            failwith "internal linearizeWithCounts: unhandled sequential form after peeling"

    match result with
    | Some l -> l
    | None -> failwith "linearizeWithCounts produced no result"

/// Create copies for a variable based on use count
/// Returns: list of copy names, wrapper function
and createCopies (fresh: FreshGen) (var: Ident) (uses: int) : Ident list * (LExpr -> LExpr) =
    match uses with
    | 0 ->
        // Not used - will need Drop
        [], fun body -> LDrop(var, body)
    | 1 ->
        // Used exactly once - no duplication needed
        [var], id
    | n ->
        // Used multiple times - create n-1 dups
        // Chain of dups: var -> (var, copy1) -> (copy1, copy2) -> ...
        let rec makeDups prev remaining acc wrappers =
            if remaining <= 1 then
                prev :: acc, wrappers
            else
                let copy = fresh.Fresh "dup"
                let wrapper body = LLetDup(prev, copy, LVar prev, body)
                makeDups copy (remaining - 1) (prev :: acc) (wrapper :: wrappers)
        let copies, wrappers = makeDups var n [] []
        // Compose wrappers so that the first dup (var -> copy1) is outermost
        // (acc >> w)(x) = w(acc(x)), so wrappers are applied in list order
        let wrapper = wrappers |> List.fold (fun acc w -> acc >> w) id
        copies, wrapper

// ============================================================================
// Entry points
// ============================================================================

/// Linearize a CPS program
let private linearizeProgramDirect (prog: CpsProgram) : LProgram =
    let fresh = FreshGen()
    let hoisted = ResizeArray<LFunDef>()

    let linearizeFun (f: CpsFunDef) : LFunDef =
        let sw = System.Diagnostics.Stopwatch.StartNew()
        let ctx = { Fresh = fresh; Copies = System.Collections.Generic.Dictionary<Ident, Ident list>(); HoistedFuns = hoisted }
        let body = linearize ctx f.Body
        let t = sw.ElapsedMilliseconds
        if t > 200L then
            eprintfn "[linearity-func] '%s' linearized in %dms" (Ident.toLabel f.Name) t
        let hasThisParam, hasEnvParam = detectFunParams f.Params
        { Name = f.Name
          Params = f.Params
          HasThisParam = hasThisParam
          HasEnvParam = hasEnvParam
          Body = body }

    { Functions = (prog.Functions |> List.map linearizeFun) @ (hoisted |> Seq.toList)
      Main = linearize { Fresh = fresh; Copies = System.Collections.Generic.Dictionary<Ident, Ident list>(); HoistedFuns = hoisted } prog.Main }

let linearizeProgram (prog: CpsProgram) : LProgram =
    let mutable result = Unchecked.defaultof<LProgram>
    let mutable error: exn option = None
    let worker =
        Thread(ThreadStart(fun () ->
            try
                result <- linearizeProgramDirect prog
            with ex ->
                error <- Some ex
        ), 1024 * 1024 * 1024)
    worker.Start()
    worker.Join()
    match error with
    | Some ex -> raise ex
    | None -> result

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
    | LLetPrim(x, _, args, body) ->
        let argsStr = args |> List.map prettyValue |> String.concat ", "
        sprintf "%slet %s = prim(%s)\n%s" indent (Ident.toLabel x) argsStr (prettyExpr indent body)
    | LLetDup(x1, x2, src, body) ->
        sprintf "%slet (%s, %s) = dup(%s)\n%s" indent (Ident.toLabel x1) (Ident.toLabel x2) (prettyValue src) (prettyExpr indent body)
    | LDrop(x, body) ->
        sprintf "%sdrop %s\n%s" indent (Ident.toLabel x) (prettyExpr indent body)
    | LLetCont(name, pars, kind, contBody, body) ->
        let kindStr = match kind with OneShot -> "oneshot" | AwaitResume -> "await-resume" | Escaping -> "escaping"
        sprintf "%sletcont[%s] %s(%s) =\n%s%sin\n%s" indent kindStr (Ident.toLabel name) (pars |> List.map Ident.toLabel |> String.concat ", ") (prettyExpr i contBody) indent (prettyExpr indent body)
    | LAppCont(cont, args) ->
        sprintf "%s%s(%s)" indent (Ident.toLabel cont) (args |> List.map prettyValue |> String.concat ", ")
    | LIf(c, t, e) ->
        sprintf "%sif %s then\n%s%selse\n%s" indent (prettyValue c) (prettyExpr i t) indent (prettyExpr i e)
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
    | LLetAwait(x, promise, asyncPromise, resumeCont, resumeBody) ->
        sprintf "%slet %s = await %s (asyncPromise=%s, resume=%s) in\n%s"
            indent
            (Ident.toLabel x)
            (prettyValue promise)
            (Ident.toLabel asyncPromise)
            (Ident.toLabel resumeCont)
            (prettyExpr i resumeBody)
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
    | LClosureCall(x, clo, args, body) ->
        sprintf "%slet %s = closure_call %s(%s)\n%s" indent (Ident.toLabel x) (prettyValue clo) (args |> List.map prettyValue |> String.concat ", ") (prettyExpr indent body)
    | LLetEnvGet(x, slot, body) ->
        sprintf "%slet %s = env[%d]\n%s" indent (Ident.toLabel x) slot (prettyExpr indent body)
    | _ -> sprintf "%s<unhandled>" indent
