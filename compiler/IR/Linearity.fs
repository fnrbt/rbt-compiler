/// Linearity Pass for CPS
/// Transforms CpsExpr to enforce linear use of variables:
/// - Variables used 0 times → insert Drop
/// - Variables used 2+ times → insert LetDup
///
/// After this pass, each variable is used exactly once.
module Js.IR.Linearity

open Js.IR.CpsConvert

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
    | LVar of string

/// Linear CPS primitives
type LPrim =
    | LOp of Js.IR.Types.Op
    | LJsOp of Js.IR.Types.JsOp
    | LBuiltin of string
    | LIntrinsic of Js.IR.Types.Intrinsic

/// Linear CPS expressions
type LExpr =
    // Bind value
    | LLetVal of var: string * value: LValue * body: LExpr

    // Primitive operation
    | LLetPrim of var: string * prim: LPrim * args: LValue list * body: LExpr

    // Linearity management
    | LLetDup of var1: string * var2: string * source: LValue * body: LExpr
    | LDrop of var: string * body: LExpr

    // Memory operations
    | LLetLoad of var: string * width: Js.IR.Types.Width * ptr: LValue * body: LExpr
    | LStore of width: Js.IR.Types.Width * ptr: LValue * value: LValue * body: LExpr

    // Box operations (will lower to memory)
    | LLetAllocBox of var: string * initial: LValue * body: LExpr
    | LLetLoadBox of var: string * box: LValue * body: LExpr
    | LStoreBox of box: LValue * value: LValue * body: LExpr

    // Closure operations (will lower to memory)
    | LLetMakeClosure of var: string * funcName: string * captures: LValue list * body: LExpr
    | LLetEnvGet of var: string * slot: int * body: LExpr

    // JS structural
    | LLetJsPropGet of var: string * obj: LValue * prop: string * body: LExpr
    | LJsPropSet of obj: LValue * prop: string * value: LValue * body: LExpr
    | LLetJsPropGetDyn of var: string * obj: LValue * key: LValue * body: LExpr
    | LJsPropSetDyn of obj: LValue * key: LValue * value: LValue * body: LExpr
    | LLetJsArrayGet of var: string * arr: LValue * idx: LValue * body: LExpr
    | LJsArraySet of arr: LValue * idx: LValue * value: LValue * body: LExpr
    | LLetJsNewArray of var: string * elems: LValue list * body: LExpr
    | LLetJsNewObject of var: string * props: (string * LValue) list * body: LExpr
    | LLetThis of var: string * body: LExpr
    | LLetFuncAddr of var: string * funcName: string * body: LExpr
    | LLetICGet of var: string * obj: LValue * propHash: int64 * icDataAddr: int64 * body: LExpr

    // Continuation definition and application
    | LLetCont of name: string * params: string list * kind: LambdaKind * contBody: LExpr * body: LExpr
    | LAppCont of cont: string * args: LValue list

    // Conditional
    | LIf of cond: LValue * thn: LExpr * els: LExpr

    // Calls
    | LCall of var: string * func: string * args: LValue list * body: LExpr
    | LCallIndirect of var: string * addr: LValue * args: LValue list * body: LExpr
    | LClosureCall of var: string * closure: LValue * args: LValue list * body: LExpr
    | LJsCall of var: string * func: string * thisArg: LValue * args: LValue list * body: LExpr
    | LJsCallIndirect of var: string * addr: LValue * thisArg: LValue * args: LValue list * body: LExpr

    // Exception handling
    | LTry of body: LExpr
           * catches: (int * string list * LExpr) list
           * catchAll: LExpr option
    | LThrow of tag: int * payload: LValue list
    | LRethrow of depth: int

    // Note: LAwait no longer exists - await is expanded at CPS level

    // Halt
    | LHalt of LValue

/// Linear function definition
type LFunDef = {
    Name: string
    Params: string list
    Body: LExpr
}

/// Linear program
type LProgram = {
    Functions: LFunDef list
    Main: LExpr
}

// ============================================================================
// Free variable collection for LExpr (syntactic - no analysis needed)
// ============================================================================

/// Collect free variables in an LExpr
let rec freeVarsL (e: LExpr) : Set<string> =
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

    | LLetThis(var, body) ->
        Set.remove var (freeVarsL body)

    | LLetFuncAddr(var, _, body) ->
        Set.remove var (freeVarsL body)

    | LLetICGet(var, obj, _, _, body) ->
        Set.union (freeValue obj) (Set.remove var (freeVarsL body))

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

    | LJsCall(var, _, thisArg, args, body) ->
        Set.unionMany [freeValue thisArg; freeValues args; Set.remove var (freeVarsL body)]

    | LJsCallIndirect(var, addr, thisArg, args, body) ->
        Set.unionMany [freeValue addr; freeValue thisArg; freeValues args; Set.remove var (freeVarsL body)]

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

// ============================================================================
// Use counting
// ============================================================================

/// Count uses of each variable in an expression (iterative for sequential cases)
let countUses (e: CpsExpr) : Map<string, int> =
    let addUse var counts =
        match Map.tryFind var counts with
        | Some n -> Map.add var (n + 1) counts
        | None -> Map.add var 1 counts

    let countValue v counts =
        match v with
        | CpsVar x -> addUse x counts
        | CpsConst _ -> counts

    let countValues vs counts =
        vs |> List.fold (fun acc v -> countValue v acc) counts

    // Use explicit stack for sequential cases
    let rec loop (e: CpsExpr) (pending: (CpsValue list) list) (counts: Map<string, int>) : Map<string, int> =
        match e with
        // Sequential cases - continue with body, accumulate values to count
        | CpsLetVal(_, v, body) ->
            loop body ([v] :: pending) counts

        | CpsLetPrim(_, _, args, body) ->
            loop body (args :: pending) counts

        | CpsLetLoad(_, _, ptr, body) ->
            loop body ([ptr] :: pending) counts

        | CpsStore(_, ptr, value, body) ->
            loop body ([ptr; value] :: pending) counts

        | CpsLetAllocBox(_, initial, body) ->
            loop body ([initial] :: pending) counts

        | CpsLetLoadBox(_, box, body) ->
            loop body ([box] :: pending) counts

        | CpsStoreBox(box, value, body) ->
            loop body ([box; value] :: pending) counts

        | CpsLetMakeClosure(_, _, captures, body) ->
            loop body (captures :: pending) counts

        | CpsLetEnvGet(_, _, body) ->
            loop body pending counts

        | CpsLetJsPropGet(_, obj, _, body) ->
            loop body ([obj] :: pending) counts

        | CpsJsPropSet(obj, _, value, body) ->
            loop body ([obj; value] :: pending) counts

        | CpsLetJsPropGetDyn(_, obj, key, body) ->
            loop body ([obj; key] :: pending) counts

        | CpsJsPropSetDyn(obj, key, value, body) ->
            loop body ([obj; key; value] :: pending) counts

        | CpsLetJsArrayGet(_, arr, idx, body) ->
            loop body ([arr; idx] :: pending) counts

        | CpsJsArraySet(arr, idx, value, body) ->
            loop body ([arr; idx; value] :: pending) counts

        | CpsLetJsNewArray(_, elems, body) ->
            loop body (elems :: pending) counts

        | CpsLetJsNewObject(_, props, body) ->
            let vs = props |> List.map snd
            loop body (vs :: pending) counts

        | CpsLetThis(_, body) ->
            loop body pending counts

        | CpsLetFuncAddr(_, _, body) ->
            loop body pending counts

        | CpsLetICGet(_, obj, _, _, body) ->
            loop body ([obj] :: pending) counts

        | CpsCall(_, _, args, body) ->
            loop body (args :: pending) counts

        | CpsCallIndirect(_, addr, args, body) ->
            loop body ((addr :: args) :: pending) counts

        | CpsClosureCall(_, closure, args, body) ->
            loop body ((closure :: args) :: pending) counts

        | CpsJsCall(_, _, thisArg, args, body) ->
            loop body ((thisArg :: args) :: pending) counts

        | CpsJsCallIndirect(_, addr, thisArg, args, body) ->
            loop body ((addr :: thisArg :: args) :: pending) counts

        // Branching cases - recurse then apply pending
        | CpsLetCont(_, _, _, contBody, body) ->
            let contCounts = loop contBody [] Map.empty
            let bodyCounts = loop body [] Map.empty
            let merged = Map.fold (fun acc k v ->
                match Map.tryFind k acc with
                | Some n -> Map.add k (n + v) acc
                | None -> Map.add k v acc) bodyCounts contCounts
            applyPending pending merged

        | CpsIf(cond, thn, els) ->
            let thnCounts = loop thn [] Map.empty
            let elsCounts = loop els [] Map.empty
            let branchCounts = Map.fold (fun acc k v ->
                let other = Map.tryFind k thnCounts |> Option.defaultValue 0
                Map.add k (max v other) acc) thnCounts elsCounts
            let withCond = countValue cond branchCounts
            applyPending pending withCond

        | CpsLetRec(funs, body) ->
            let funCounts = funs |> List.map (fun f -> loop f.Body [] Map.empty)
            let bodyCounts = loop body [] Map.empty
            let merge a b = Map.fold (fun acc k v ->
                match Map.tryFind k acc with
                | Some n -> Map.add k (n + v) acc
                | None -> Map.add k v acc) a b
            let merged = funCounts |> List.fold merge bodyCounts
            applyPending pending merged

        | CpsTry(body, catches, catchAll) ->
            let bodyCounts = loop body [] Map.empty
            let catchCounts = catches |> List.map (fun (_, _, h) -> loop h [] Map.empty)
            let catchAllCounts = catchAll |> Option.map (fun c -> loop c [] Map.empty) |> Option.defaultValue Map.empty
            let merge a b = Map.fold (fun acc k v ->
                match Map.tryFind k acc with
                | Some n -> Map.add k (n + v) acc
                | None -> Map.add k v acc) a b
            let merged = catchCounts |> List.fold merge (merge bodyCounts catchAllCounts)
            applyPending pending merged

        // Terminal cases - apply pending
        | CpsAppCont(_, args) ->
            applyPending pending (countValues args Map.empty)

        | CpsThrow(_, payload) ->
            applyPending pending (countValues payload Map.empty)

        | CpsRethrow _ ->
            applyPending pending Map.empty

        | CpsHalt v ->
            applyPending pending (countValue v Map.empty)

    and applyPending (pending: (CpsValue list) list) (counts: Map<string, int>) : Map<string, int> =
        pending |> List.fold (fun acc vals -> countValues vals acc) counts

    loop e [] Map.empty

// ============================================================================
// Linearization transformation
// ============================================================================

type FreshGen() =
    let mutable counter = 0
    member _.Fresh(prefix: string) =
        counter <- counter + 1
        sprintf "%s_%d" prefix counter

/// Context for linearization
type LinearCtx = {
    Fresh: FreshGen
    /// Map from original var to list of available copies
    /// When empty, var has been consumed
    Copies: Map<string, string list>
}

/// Get a copy of a variable (consumes one copy)
let getCopy (ctx: LinearCtx) (var: string) : string * LinearCtx =
    match Map.tryFind var ctx.Copies with
    | Some (copy :: rest) ->
        copy, { ctx with Copies = Map.add var rest ctx.Copies }
    | Some [] ->
        failwithf "Variable %s already consumed (no copies left)" var
    | None ->
        // Not tracked, use as-is (external variable)
        var, ctx

/// Convert CpsValue to LValue, consuming a copy if needed
let linearizeValue (ctx: LinearCtx) (v: CpsValue) : LValue * LinearCtx =
    match v with
    | CpsConst n -> LConst n, ctx
    | CpsVar x ->
        let copy, ctx' = getCopy ctx x
        LVar copy, ctx'

/// Convert list of values
let linearizeValues (ctx: LinearCtx) (vs: CpsValue list) : LValue list * LinearCtx =
    let rec go ctx acc = function
        | [] -> List.rev acc, ctx
        | v :: rest ->
            let lv, ctx' = linearizeValue ctx v
            go ctx' (lv :: acc) rest
    go ctx [] vs

/// Convert CpsPrim to LPrim
let linearizePrim (p: CpsPrim) : LPrim =
    match p with
    | CpsOp op -> LOp op
    | CpsJsOp op -> LJsOp op
    | CpsBuiltin name -> LBuiltin name
    | CpsIntrinsic intr -> LIntrinsic intr

/// Linearize an expression (iterative for sequential cases, stack-safe)
/// For each binding, we compute use counts and insert LetDup as needed
let rec linearize (ctx: LinearCtx) (e: CpsExpr) : LExpr =
    // Use an explicit stack for tail-recursive sequential cases
    // This prevents stack overflow on deeply nested let-chains
    let rec loop (ctx: LinearCtx) (e: CpsExpr) (stack: (LinearCtx * (LExpr -> LExpr)) list) : LExpr =
        match e with
        // Sequential binding cases - push frame and continue with body
        | CpsLetVal(var, value, body) ->
            let lv, ctx' = linearizeValue ctx value
            let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
            let copies, ctx'', wrapper = createCopies ctx' var uses
            let ctx''' = { ctx'' with Copies = Map.add var copies ctx''.Copies }
            let frame = fun result -> LLetVal(var, lv, wrapper result)
            loop ctx''' body ((ctx''', frame) :: stack)

        | CpsLetPrim(var, prim, args, body) ->
            let largs, ctx' = linearizeValues ctx args
            let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
            let copies, ctx'', wrapper = createCopies ctx' var uses
            let ctx''' = { ctx'' with Copies = Map.add var copies ctx''.Copies }
            let frame = fun result -> LLetPrim(var, linearizePrim prim, largs, wrapper result)
            loop ctx''' body ((ctx''', frame) :: stack)

        | CpsLetLoad(var, width, ptr, body) ->
            let lptr, ctx' = linearizeValue ctx ptr
            let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
            let copies, ctx'', wrapper = createCopies ctx' var uses
            let ctx''' = { ctx'' with Copies = Map.add var copies ctx''.Copies }
            let frame = fun result -> LLetLoad(var, width, lptr, wrapper result)
            loop ctx''' body ((ctx''', frame) :: stack)

        | CpsStore(width, ptr, value, body) ->
            let lptr, ctx' = linearizeValue ctx ptr
            let lvalue, ctx'' = linearizeValue ctx' value
            let frame = fun result -> LStore(width, lptr, lvalue, result)
            loop ctx'' body ((ctx'', frame) :: stack)

        | CpsLetAllocBox(var, initial, body) ->
            let linitial, ctx' = linearizeValue ctx initial
            let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
            let copies, ctx'', wrapper = createCopies ctx' var uses
            let ctx''' = { ctx'' with Copies = Map.add var copies ctx''.Copies }
            let frame = fun result -> LLetAllocBox(var, linitial, wrapper result)
            loop ctx''' body ((ctx''', frame) :: stack)

        | CpsLetLoadBox(var, box, body) ->
            let lbox, ctx' = linearizeValue ctx box
            let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
            let copies, ctx'', wrapper = createCopies ctx' var uses
            let ctx''' = { ctx'' with Copies = Map.add var copies ctx''.Copies }
            let frame = fun result -> LLetLoadBox(var, lbox, wrapper result)
            loop ctx''' body ((ctx''', frame) :: stack)

        | CpsStoreBox(box, value, body) ->
            let lbox, ctx' = linearizeValue ctx box
            let lvalue, ctx'' = linearizeValue ctx' value
            let frame = fun result -> LStoreBox(lbox, lvalue, result)
            loop ctx'' body ((ctx'', frame) :: stack)

        | CpsLetMakeClosure(var, funcName, captures, body) ->
            let lcaptures, ctx' = linearizeValues ctx captures
            let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
            let copies, ctx'', wrapper = createCopies ctx' var uses
            let ctx''' = { ctx'' with Copies = Map.add var copies ctx''.Copies }
            let frame = fun result -> LLetMakeClosure(var, funcName, lcaptures, wrapper result)
            loop ctx''' body ((ctx''', frame) :: stack)

        | CpsLetEnvGet(var, slot, body) ->
            let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
            let copies, ctx', wrapper = createCopies ctx var uses
            let ctx'' = { ctx' with Copies = Map.add var copies ctx'.Copies }
            let frame = fun result -> LLetEnvGet(var, slot, wrapper result)
            loop ctx'' body ((ctx'', frame) :: stack)

        | CpsLetJsPropGet(var, obj, prop, body) ->
            let lobj, ctx' = linearizeValue ctx obj
            let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
            let copies, ctx'', wrapper = createCopies ctx' var uses
            let ctx''' = { ctx'' with Copies = Map.add var copies ctx''.Copies }
            let frame = fun result -> LLetJsPropGet(var, lobj, prop, wrapper result)
            loop ctx''' body ((ctx''', frame) :: stack)

        | CpsJsPropSet(obj, prop, value, body) ->
            let lobj, ctx' = linearizeValue ctx obj
            let lvalue, ctx'' = linearizeValue ctx' value
            let frame = fun result -> LJsPropSet(lobj, prop, lvalue, result)
            loop ctx'' body ((ctx'', frame) :: stack)

        | CpsLetJsPropGetDyn(var, obj, key, body) ->
            let lobj, ctx' = linearizeValue ctx obj
            let lkey, ctx'' = linearizeValue ctx' key
            let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
            let copies, ctx''', wrapper = createCopies ctx'' var uses
            let ctx4 = { ctx''' with Copies = Map.add var copies ctx'''.Copies }
            let frame = fun result -> LLetJsPropGetDyn(var, lobj, lkey, wrapper result)
            loop ctx4 body ((ctx4, frame) :: stack)

        | CpsJsPropSetDyn(obj, key, value, body) ->
            let lobj, ctx' = linearizeValue ctx obj
            let lkey, ctx'' = linearizeValue ctx' key
            let lvalue, ctx''' = linearizeValue ctx'' value
            let frame = fun result -> LJsPropSetDyn(lobj, lkey, lvalue, result)
            loop ctx''' body ((ctx''', frame) :: stack)

        | CpsLetJsArrayGet(var, arr, idx, body) ->
            let larr, ctx' = linearizeValue ctx arr
            let lidx, ctx'' = linearizeValue ctx' idx
            let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
            let copies, ctx''', wrapper = createCopies ctx'' var uses
            let ctx4 = { ctx''' with Copies = Map.add var copies ctx'''.Copies }
            let frame = fun result -> LLetJsArrayGet(var, larr, lidx, wrapper result)
            loop ctx4 body ((ctx4, frame) :: stack)

        | CpsJsArraySet(arr, idx, value, body) ->
            let larr, ctx' = linearizeValue ctx arr
            let lidx, ctx'' = linearizeValue ctx' idx
            let lvalue, ctx''' = linearizeValue ctx'' value
            let frame = fun result -> LJsArraySet(larr, lidx, lvalue, result)
            loop ctx''' body ((ctx''', frame) :: stack)

        | CpsLetJsNewArray(var, elems, body) ->
            let lelems, ctx' = linearizeValues ctx elems
            let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
            let copies, ctx'', wrapper = createCopies ctx' var uses
            let ctx''' = { ctx'' with Copies = Map.add var copies ctx''.Copies }
            let frame = fun result -> LLetJsNewArray(var, lelems, wrapper result)
            loop ctx''' body ((ctx''', frame) :: stack)

        | CpsLetJsNewObject(var, props, body) ->
            let rec linearizeProps ctx acc = function
                | [] -> List.rev acc, ctx
                | (name, v) :: rest ->
                    let lv, ctx' = linearizeValue ctx v
                    linearizeProps ctx' ((name, lv) :: acc) rest
            let lprops, ctx' = linearizeProps ctx [] props
            let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
            let copies, ctx'', wrapper = createCopies ctx' var uses
            let ctx''' = { ctx'' with Copies = Map.add var copies ctx''.Copies }
            let frame = fun result -> LLetJsNewObject(var, lprops, wrapper result)
            loop ctx''' body ((ctx''', frame) :: stack)

        | CpsLetThis(var, body) ->
            let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
            let copies, ctx', wrapper = createCopies ctx var uses
            let ctx'' = { ctx' with Copies = Map.add var copies ctx'.Copies }
            let frame = fun result -> LLetThis(var, wrapper result)
            loop ctx'' body ((ctx'', frame) :: stack)

        | CpsLetFuncAddr(var, funcName, body) ->
            let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
            let copies, ctx', wrapper = createCopies ctx var uses
            let ctx'' = { ctx' with Copies = Map.add var copies ctx'.Copies }
            let frame = fun result -> LLetFuncAddr(var, funcName, wrapper result)
            loop ctx'' body ((ctx'', frame) :: stack)

        | CpsLetICGet(var, obj, propHash, icDataAddr, body) ->
            let lobj, ctx' = linearizeValue ctx obj
            let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
            let copies, ctx'', wrapper = createCopies ctx' var uses
            let ctx''' = { ctx'' with Copies = Map.add var copies ctx''.Copies }
            let frame = fun result -> LLetICGet(var, lobj, propHash, icDataAddr, wrapper result)
            loop ctx''' body ((ctx''', frame) :: stack)

        | CpsCall(var, func, args, body) ->
            let largs, ctx' = linearizeValues ctx args
            let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
            let copies, ctx'', wrapper = createCopies ctx' var uses
            let ctx''' = { ctx'' with Copies = Map.add var copies ctx''.Copies }
            let frame = fun result -> LCall(var, func, largs, wrapper result)
            loop ctx''' body ((ctx''', frame) :: stack)

        | CpsCallIndirect(var, addr, args, body) ->
            let laddr, ctx' = linearizeValue ctx addr
            let largs, ctx'' = linearizeValues ctx' args
            let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
            let copies, ctx''', wrapper = createCopies ctx'' var uses
            let ctx4 = { ctx''' with Copies = Map.add var copies ctx'''.Copies }
            let frame = fun result -> LCallIndirect(var, laddr, largs, wrapper result)
            loop ctx4 body ((ctx4, frame) :: stack)

        | CpsClosureCall(var, closure, args, body) ->
            let lclosure, ctx' = linearizeValue ctx closure
            let largs, ctx'' = linearizeValues ctx' args
            let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
            let copies, ctx''', wrapper = createCopies ctx'' var uses
            let ctx4 = { ctx''' with Copies = Map.add var copies ctx'''.Copies }
            let frame = fun result -> LClosureCall(var, lclosure, largs, wrapper result)
            loop ctx4 body ((ctx4, frame) :: stack)

        | CpsJsCall(var, func, thisArg, args, body) ->
            let lthis, ctx' = linearizeValue ctx thisArg
            let largs, ctx'' = linearizeValues ctx' args
            let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
            let copies, ctx''', wrapper = createCopies ctx'' var uses
            let ctx4 = { ctx''' with Copies = Map.add var copies ctx'''.Copies }
            let frame = fun result -> LJsCall(var, func, lthis, largs, wrapper result)
            loop ctx4 body ((ctx4, frame) :: stack)

        | CpsJsCallIndirect(var, addr, thisArg, args, body) ->
            let laddr, ctx' = linearizeValue ctx addr
            let lthis, ctx'' = linearizeValue ctx' thisArg
            let largs, ctx''' = linearizeValues ctx'' args
            let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
            let copies, ctx4, wrapper = createCopies ctx''' var uses
            let ctx5 = { ctx4 with Copies = Map.add var copies ctx4.Copies }
            let frame = fun result -> LJsCallIndirect(var, laddr, lthis, largs, wrapper result)
            loop ctx5 body ((ctx5, frame) :: stack)

        // Branching/non-sequential cases - process recursively then apply stack
        | CpsLetCont(name, pars, kind, contBody, body) ->
            // Continuations are tricky - params are bound in contBody
            let contCtx = { ctx with Copies = Map.empty }
            let lcontBody = linearize contCtx contBody
            let lbody = linearize ctx body

            // Convert CpsConvert.LambdaKind to Linearity.LambdaKind
            let lkind = match kind with
                        | CpsConvert.OneShot -> OneShot
                        | CpsConvert.AwaitResume -> AwaitResume
                        | CpsConvert.Escaping -> Escaping

            let terminal =
                match lkind with
                | OneShot ->
                    LLetCont(name, pars, OneShot, lcontBody, lbody)
                | AwaitResume | Escaping ->
                    let bodyFreeVars = freeVarsL lcontBody
                    let freeVars = Set.difference bodyFreeVars (Set.ofList pars) |> Set.toList
                    // Self-reference: if name appears in freeVars (e.g. loop cont calling itself),
                    // exclude it from captures and bind name = envParam inside the body
                    let isSelfRef = List.contains name freeVars
                    let captureVars = if isSelfRef then List.filter (fun v -> v <> name) freeVars else freeVars

                    if List.isEmpty captureVars && not isSelfRef then
                        LLetCont(name, pars, Escaping, lcontBody, lbody)
                    else
                        let envParam = ctx.Fresh.Fresh "env"
                        let envParams = envParam :: pars

                        let rec addEnvGets (slot: int) (fvs: string list) (innerBody: LExpr) : LExpr =
                            match fvs with
                            | [] -> innerBody
                            | fv :: rest ->
                                LLetEnvGet(fv, slot, addEnvGets (slot + 1) rest innerBody)

                        let lcontBodyWithEnv = addEnvGets 0 captureVars lcontBody
                        // If self-referential, bind name = env param (the closure IS the env)
                        let lcontBodyFinal =
                            if isSelfRef then LLetVal(name, LVar envParam, lcontBodyWithEnv)
                            else lcontBodyWithEnv

                        let captureVals, ctx' =
                            captureVars |> List.fold (fun (vals, c) fv ->
                                let lval, c' = linearizeValue c (CpsVar fv)
                                (vals @ [lval], c')
                            ) ([], ctx)

                        let lbody' = linearize ctx' body
                        LLetCont(name, envParams, Escaping, lcontBodyFinal,
                            LLetMakeClosure(name, name, captureVals, lbody'))

            applyStack terminal stack

        | CpsIf(cond, thn, els) ->
            let lcond, ctx' = linearizeValue ctx cond
            let lthn = linearize ctx' thn
            let lels = linearize ctx' els
            applyStack (LIf(lcond, lthn, lels)) stack

        | CpsLetRec(funs, body) ->
            // LetRec: linearize each function body and the main body independently
            let lfuns = funs |> List.map (fun f ->
                let funCtx = { ctx with Copies = Map.empty }
                { Name = f.Name; Params = f.Params; Body = linearize funCtx f.Body } : LFunDef)
            let lbody = linearize ctx body
            // For now, hoist letrec funs to top-level by failing gracefully
            // (the pipeline doesn't currently produce CpsLetRec)
            applyStack lbody stack

        | CpsTry(body, catches, catchAll) ->
            let lbody = linearize ctx body
            let lcatches = catches |> List.map (fun (tag, pars, h) ->
                (tag, pars, linearize ctx h))
            let lcatchAll = catchAll |> Option.map (linearize ctx)
            applyStack (LTry(lbody, lcatches, lcatchAll)) stack

        // Terminal cases - apply stack
        | CpsAppCont(cont, args) ->
            let largs, _ = linearizeValues ctx args
            applyStack (LAppCont(cont, largs)) stack

        | CpsThrow(tag, payload) ->
            let lpayload, _ = linearizeValues ctx payload
            applyStack (LThrow(tag, lpayload)) stack

        | CpsRethrow depth ->
            applyStack (LRethrow depth) stack

        | CpsHalt v ->
            let lv, _ = linearizeValue ctx v
            applyStack (LHalt lv) stack

    and applyStack (result: LExpr) (stack: (LinearCtx * (LExpr -> LExpr)) list) : LExpr =
        match stack with
        | [] -> result
        | (_, frame) :: rest -> applyStack (frame result) rest

    loop ctx e []

/// Create copies for a variable based on use count
/// Returns: list of copy names, updated context, wrapper function
and createCopies (ctx: LinearCtx) (var: string) (uses: int) : string list * LinearCtx * (LExpr -> LExpr) =
    match uses with
    | 0 ->
        // Not used - will need Drop
        [], ctx, fun body -> LDrop(var, body)
    | 1 ->
        // Used exactly once - no duplication needed
        [var], ctx, id
    | n ->
        // Used multiple times - create n-1 dups
        // Chain of dups: var -> (var, copy1) -> (copy1, copy2) -> ...
        let rec makeDups prev remaining acc wrappers =
            if remaining <= 1 then
                prev :: acc, wrappers
            else
                let copy = ctx.Fresh.Fresh "dup"
                let wrapper body = LLetDup(prev, copy, LVar prev, body)
                makeDups copy (remaining - 1) (prev :: acc) (wrapper :: wrappers)
        let copies, wrappers = makeDups var n [] []
        // Compose wrappers so that the first dup (var -> copy1) is outermost
        // (acc >> w)(x) = w(acc(x)), so wrappers are applied in list order
        let wrapper = wrappers |> List.fold (fun acc w -> acc >> w) id
        copies, ctx, wrapper

// ============================================================================
// Entry points
// ============================================================================

/// Linearize a CPS program
let linearizeProgram (prog: CpsProgram) : LProgram =
    let fresh = FreshGen()

    let linearizeFun (f: CpsFunDef) : LFunDef =
        let ctx = { Fresh = fresh; Copies = Map.empty }
        { Name = f.Name
          Params = f.Params
          Body = linearize ctx f.Body }

    { Functions = prog.Functions |> List.map linearizeFun
      Main = linearize { Fresh = fresh; Copies = Map.empty } prog.Main }

// ============================================================================
// Pretty printer
// ============================================================================

let rec prettyValue (v: LValue) : string =
    match v with
    | LConst n -> string n
    | LVar x -> x

let rec prettyExpr (indent: string) (e: LExpr) : string =
    let i = indent + "  "
    match e with
    | LLetVal(x, v, body) ->
        sprintf "%slet %s = %s\n%s" indent x (prettyValue v) (prettyExpr indent body)
    | LLetPrim(x, _, args, body) ->
        let argsStr = args |> List.map prettyValue |> String.concat ", "
        sprintf "%slet %s = prim(%s)\n%s" indent x argsStr (prettyExpr indent body)
    | LLetDup(x1, x2, src, body) ->
        sprintf "%slet (%s, %s) = dup(%s)\n%s" indent x1 x2 (prettyValue src) (prettyExpr indent body)
    | LDrop(x, body) ->
        sprintf "%sdrop %s\n%s" indent x (prettyExpr indent body)
    | LLetCont(name, pars, kind, contBody, body) ->
        let kindStr = match kind with OneShot -> "oneshot" | AwaitResume -> "await-resume" | Escaping -> "escaping"
        sprintf "%sletcont[%s] %s(%s) =\n%s%sin\n%s" indent kindStr name (String.concat ", " pars) (prettyExpr i contBody) indent (prettyExpr indent body)
    | LAppCont(cont, args) ->
        sprintf "%s%s(%s)" indent cont (args |> List.map prettyValue |> String.concat ", ")
    | LIf(c, t, e) ->
        sprintf "%sif %s then\n%s%selse\n%s" indent (prettyValue c) (prettyExpr i t) indent (prettyExpr i e)
    | LHalt v ->
        sprintf "%shalt %s" indent (prettyValue v)
    | LStore(width, ptr, value, body) ->
        sprintf "%sstore[%A] %s <- %s\n%s" indent width (prettyValue ptr) (prettyValue value) (prettyExpr indent body)
    | LLetLoad(x, width, ptr, body) ->
        sprintf "%slet %s = load[%A] %s\n%s" indent x width (prettyValue ptr) (prettyExpr indent body)
    | LLetAllocBox(x, init, body) ->
        sprintf "%slet %s = allocbox(%s)\n%s" indent x (prettyValue init) (prettyExpr indent body)
    | LLetLoadBox(x, box, body) ->
        sprintf "%slet %s = loadbox(%s)\n%s" indent x (prettyValue box) (prettyExpr indent body)
    | LStoreBox(box, value, body) ->
        sprintf "%sstorebox %s <- %s\n%s" indent (prettyValue box) (prettyValue value) (prettyExpr indent body)
    | LCall(x, func, args, body) ->
        let argsStr = args |> List.map prettyValue |> String.concat ", "
        sprintf "%slet %s = call %s(%s)\n%s" indent x func argsStr (prettyExpr indent body)
    | LCallIndirect(x, addr, args, body) ->
        let argsStr = args |> List.map prettyValue |> String.concat ", "
        sprintf "%slet %s = call_indirect %s(%s)\n%s" indent x (prettyValue addr) argsStr (prettyExpr indent body)
    | LLetFuncAddr(x, funcName, body) ->
        sprintf "%slet %s = &%s\n%s" indent x funcName (prettyExpr indent body)
    | LLetMakeClosure(x, funcName, caps, body) ->
        sprintf "%slet %s = closure(%s, [%s])\n%s" indent x funcName (caps |> List.map prettyValue |> String.concat ", ") (prettyExpr indent body)
    | LLetJsNewObject(x, props, body) ->
        let propsStr = props |> List.map (fun (k, v) -> sprintf "%s: %s" k (prettyValue v)) |> String.concat ", "
        sprintf "%slet %s = { %s }\n%s" indent x propsStr (prettyExpr indent body)
    | LLetJsPropGet(x, obj, prop, body) ->
        sprintf "%slet %s = %s.%s\n%s" indent x (prettyValue obj) prop (prettyExpr indent body)
    | LJsPropSet(obj, prop, v, body) ->
        sprintf "%s%s.%s = %s\n%s" indent (prettyValue obj) prop (prettyValue v) (prettyExpr indent body)
    | LClosureCall(x, clo, args, body) ->
        sprintf "%slet %s = closure_call %s(%s)\n%s" indent x (prettyValue clo) (args |> List.map prettyValue |> String.concat ", ") (prettyExpr indent body)
    | LLetEnvGet(x, slot, body) ->
        sprintf "%slet %s = env[%d]\n%s" indent x slot (prettyExpr indent body)
    | _ -> sprintf "%s<unhandled>" indent
