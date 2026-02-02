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

/// Count uses of each variable in an expression
let rec countUses (e: CpsExpr) : Map<string, int> =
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

    match e with
    | CpsLetVal(_, v, body) ->
        countValue v (countUses body)

    | CpsLetPrim(_, _, args, body) ->
        countValues args (countUses body)

    | CpsLetLoad(_, _, ptr, body) ->
        countValue ptr (countUses body)

    | CpsStore(_, ptr, value, body) ->
        countValue ptr (countValue value (countUses body))

    | CpsLetAllocBox(_, initial, body) ->
        countValue initial (countUses body)

    | CpsLetLoadBox(_, box, body) ->
        countValue box (countUses body)

    | CpsStoreBox(box, value, body) ->
        countValue box (countValue value (countUses body))

    | CpsLetMakeClosure(_, _, captures, body) ->
        countValues captures (countUses body)

    | CpsLetEnvGet(_, _, body) ->
        countUses body

    | CpsLetJsPropGet(_, obj, _, body) ->
        countValue obj (countUses body)

    | CpsJsPropSet(obj, _, value, body) ->
        countValue obj (countValue value (countUses body))

    | CpsLetJsPropGetDyn(_, obj, key, body) ->
        countValue obj (countValue key (countUses body))

    | CpsJsPropSetDyn(obj, key, value, body) ->
        countValue obj (countValue key (countValue value (countUses body)))

    | CpsLetJsArrayGet(_, arr, idx, body) ->
        countValue arr (countValue idx (countUses body))

    | CpsJsArraySet(arr, idx, value, body) ->
        countValue arr (countValue idx (countValue value (countUses body)))

    | CpsLetJsNewArray(_, elems, body) ->
        countValues elems (countUses body)

    | CpsLetJsNewObject(_, props, body) ->
        props |> List.fold (fun acc (_, v) -> countValue v acc) (countUses body)

    | CpsLetThis(_, body) ->
        countUses body

    | CpsLetFuncAddr(_, _, body) ->
        countUses body

    | CpsLetICGet(_, obj, _, _, body) ->
        countValue obj (countUses body)

    | CpsLetCont(_, _, _, contBody, body) ->
        // Merge counts from both branches
        let contCounts = countUses contBody
        let bodyCounts = countUses body
        Map.fold (fun acc k v ->
            match Map.tryFind k acc with
            | Some n -> Map.add k (n + v) acc
            | None -> Map.add k v acc) bodyCounts contCounts

    | CpsAppCont(_, args) ->
        countValues args Map.empty

    | CpsIf(cond, thn, els) ->
        // Condition is used once, branches are alternatives (max of uses)
        let thnCounts = countUses thn
        let elsCounts = countUses els
        let branchCounts = Map.fold (fun acc k v ->
            let other = Map.tryFind k elsCounts |> Option.defaultValue 0
            Map.add k (max v other) acc) thnCounts elsCounts
        // Add els-only vars
        let branchCounts = Map.fold (fun acc k v ->
            if Map.containsKey k acc then acc
            else Map.add k v acc) branchCounts elsCounts
        countValue cond branchCounts

    | CpsCall(_, _, args, body) ->
        countValues args (countUses body)

    | CpsCallIndirect(_, addr, args, body) ->
        countValue addr (countValues args (countUses body))

    | CpsClosureCall(_, closure, args, body) ->
        countValue closure (countValues args (countUses body))

    | CpsJsCall(_, _, thisArg, args, body) ->
        countValue thisArg (countValues args (countUses body))

    | CpsJsCallIndirect(_, addr, thisArg, args, body) ->
        countValue addr (countValue thisArg (countValues args (countUses body)))

    | CpsTry(body, catches, catchAll) ->
        let bodyCounts = countUses body
        let catchCounts = catches |> List.map (fun (_, _, h) -> countUses h)
        let catchAllCounts = catchAll |> Option.map countUses |> Option.defaultValue Map.empty
        // Merge all (conservative: sum all uses)
        let merge a b = Map.fold (fun acc k v ->
            match Map.tryFind k acc with
            | Some n -> Map.add k (n + v) acc
            | None -> Map.add k v acc) a b
        catchCounts |> List.fold merge (merge bodyCounts catchAllCounts)

    | CpsThrow(_, payload) ->
        countValues payload Map.empty

    | CpsRethrow _ ->
        Map.empty

    | CpsHalt v ->
        countValue v Map.empty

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

/// Linearize an expression
/// For each binding, we compute use counts and insert LetDup as needed
let rec linearize (ctx: LinearCtx) (e: CpsExpr) : LExpr =
    match e with
    | CpsLetVal(var, value, body) ->
        let lv, ctx' = linearizeValue ctx value
        // Count uses of var in body
        let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
        // Create copies if needed
        let copies, ctx'', wrapper = createCopies ctx' var uses
        let ctx''' = { ctx'' with Copies = Map.add var copies ctx''.Copies }
        // Wrapper goes INSIDE the let, not outside: let x = v in <wrapper body>
        LLetVal(var, lv, wrapper (linearize ctx''' body))

    | CpsLetPrim(var, prim, args, body) ->
        let largs, ctx' = linearizeValues ctx args
        let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
        let copies, ctx'', wrapper = createCopies ctx' var uses
        let ctx''' = { ctx'' with Copies = Map.add var copies ctx''.Copies }
        LLetPrim(var, linearizePrim prim, largs, wrapper (linearize ctx''' body))

    | CpsLetLoad(var, width, ptr, body) ->
        let lptr, ctx' = linearizeValue ctx ptr
        let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
        let copies, ctx'', wrapper = createCopies ctx' var uses
        let ctx''' = { ctx'' with Copies = Map.add var copies ctx''.Copies }
        LLetLoad(var, width, lptr, wrapper (linearize ctx''' body))

    | CpsStore(width, ptr, value, body) ->
        let lptr, ctx' = linearizeValue ctx ptr
        let lvalue, ctx'' = linearizeValue ctx' value
        LStore(width, lptr, lvalue, linearize ctx'' body)

    | CpsLetAllocBox(var, initial, body) ->
        let linitial, ctx' = linearizeValue ctx initial
        let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
        let copies, ctx'', wrapper = createCopies ctx' var uses
        let ctx''' = { ctx'' with Copies = Map.add var copies ctx''.Copies }
        LLetAllocBox(var, linitial, wrapper (linearize ctx''' body))

    | CpsLetLoadBox(var, box, body) ->
        let lbox, ctx' = linearizeValue ctx box
        let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
        let copies, ctx'', wrapper = createCopies ctx' var uses
        let ctx''' = { ctx'' with Copies = Map.add var copies ctx''.Copies }
        LLetLoadBox(var, lbox, wrapper (linearize ctx''' body))

    | CpsStoreBox(box, value, body) ->
        let lbox, ctx' = linearizeValue ctx box
        let lvalue, ctx'' = linearizeValue ctx' value
        LStoreBox(lbox, lvalue, linearize ctx'' body)

    | CpsLetMakeClosure(var, funcName, captures, body) ->
        let lcaptures, ctx' = linearizeValues ctx captures
        let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
        let copies, ctx'', wrapper = createCopies ctx' var uses
        let ctx''' = { ctx'' with Copies = Map.add var copies ctx''.Copies }
        LLetMakeClosure(var, funcName, lcaptures, wrapper (linearize ctx''' body))

    | CpsLetEnvGet(var, slot, body) ->
        let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
        let copies, ctx', wrapper = createCopies ctx var uses
        let ctx'' = { ctx' with Copies = Map.add var copies ctx'.Copies }
        LLetEnvGet(var, slot, wrapper (linearize ctx'' body))

    | CpsLetJsPropGet(var, obj, prop, body) ->
        let lobj, ctx' = linearizeValue ctx obj
        let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
        let copies, ctx'', wrapper = createCopies ctx' var uses
        let ctx''' = { ctx'' with Copies = Map.add var copies ctx''.Copies }
        LLetJsPropGet(var, lobj, prop, wrapper (linearize ctx''' body))

    | CpsJsPropSet(obj, prop, value, body) ->
        let lobj, ctx' = linearizeValue ctx obj
        let lvalue, ctx'' = linearizeValue ctx' value
        LJsPropSet(lobj, prop, lvalue, linearize ctx'' body)

    | CpsLetJsPropGetDyn(var, obj, key, body) ->
        let lobj, ctx' = linearizeValue ctx obj
        let lkey, ctx'' = linearizeValue ctx' key
        let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
        let copies, ctx''', wrapper = createCopies ctx'' var uses
        let ctx4 = { ctx''' with Copies = Map.add var copies ctx'''.Copies }
        LLetJsPropGetDyn(var, lobj, lkey, wrapper (linearize ctx4 body))

    | CpsJsPropSetDyn(obj, key, value, body) ->
        let lobj, ctx' = linearizeValue ctx obj
        let lkey, ctx'' = linearizeValue ctx' key
        let lvalue, ctx''' = linearizeValue ctx'' value
        LJsPropSetDyn(lobj, lkey, lvalue, linearize ctx''' body)

    | CpsLetJsArrayGet(var, arr, idx, body) ->
        let larr, ctx' = linearizeValue ctx arr
        let lidx, ctx'' = linearizeValue ctx' idx
        let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
        let copies, ctx''', wrapper = createCopies ctx'' var uses
        let ctx4 = { ctx''' with Copies = Map.add var copies ctx'''.Copies }
        LLetJsArrayGet(var, larr, lidx, wrapper (linearize ctx4 body))

    | CpsJsArraySet(arr, idx, value, body) ->
        let larr, ctx' = linearizeValue ctx arr
        let lidx, ctx'' = linearizeValue ctx' idx
        let lvalue, ctx''' = linearizeValue ctx'' value
        LJsArraySet(larr, lidx, lvalue, linearize ctx''' body)

    | CpsLetJsNewArray(var, elems, body) ->
        let lelems, ctx' = linearizeValues ctx elems
        let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
        let copies, ctx'', wrapper = createCopies ctx' var uses
        let ctx''' = { ctx'' with Copies = Map.add var copies ctx''.Copies }
        LLetJsNewArray(var, lelems, wrapper (linearize ctx''' body))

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
        LLetJsNewObject(var, lprops, wrapper (linearize ctx''' body))

    | CpsLetThis(var, body) ->
        let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
        let copies, ctx', wrapper = createCopies ctx var uses
        let ctx'' = { ctx' with Copies = Map.add var copies ctx'.Copies }
        LLetThis(var, wrapper (linearize ctx'' body))

    | CpsLetFuncAddr(var, funcName, body) ->
        let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
        let copies, ctx', wrapper = createCopies ctx var uses
        let ctx'' = { ctx' with Copies = Map.add var copies ctx'.Copies }
        LLetFuncAddr(var, funcName, wrapper (linearize ctx'' body))

    | CpsLetICGet(var, obj, propHash, icDataAddr, body) ->
        let lobj, ctx' = linearizeValue ctx obj
        let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
        let copies, ctx'', wrapper = createCopies ctx' var uses
        let ctx''' = { ctx'' with Copies = Map.add var copies ctx''.Copies }
        LLetICGet(var, lobj, propHash, icDataAddr, wrapper (linearize ctx''' body))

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

        match lkind with
        | OneShot ->
            // Administrative continuation: keep as-is, no closure allocation
            LLetCont(name, pars, OneShot, lcontBody, lbody)
        | AwaitResume | Escaping ->
            // User lambda: collect free vars and create closure
            // Free vars of the body minus the parameters
            let bodyFreeVars = freeVarsL lcontBody
            let freeVars = Set.difference bodyFreeVars (Set.ofList pars) |> Set.toList

            if List.isEmpty freeVars then
                // No captures needed - just a regular continuation
                LLetCont(name, pars, Escaping, lcontBody, lbody)
            else
                // Need to create a closure that captures free vars
                // 1. Wrap contBody to add LLetEnvGet for each captured var
                // 2. Create LLetMakeClosure with captures
                // The continuation body needs env parameter (prepended to params)
                let envParam = ctx.Fresh.Fresh "env"
                let envParams = envParam :: pars

                // Add LLetEnvGet at start of body for each captured var
                let rec addEnvGets (slot: int) (fvs: string list) (innerBody: LExpr) : LExpr =
                    match fvs with
                    | [] -> innerBody
                    | fv :: rest ->
                        LLetEnvGet(fv, slot, addEnvGets (slot + 1) rest innerBody)

                let lcontBodyWithEnv = addEnvGets 0 freeVars lcontBody

                // Convert free vars to LValues for capture
                // IMPORTANT: Use the outer context to get proper copy names
                // The free vars are original names (from contBody linearized with empty Copies),
                // but the outer scope might have copies. We need to linearize the captures
                // in the outer scope to get the right names.
                let captureVals, ctx' =
                    freeVars |> List.fold (fun (vals, c) fv ->
                        let lval, c' = linearizeValue c (CpsVar fv)
                        (vals @ [lval], c')
                    ) ([], ctx)

                // The continuation becomes a closure
                // LLetCont defines the closure body, then LLetMakeClosure creates the value
                // Use ctx' (after consuming captures) to linearize the rest of the body
                let lbody' = linearize ctx' body
                LLetCont(name, envParams, Escaping, lcontBodyWithEnv,
                    LLetMakeClosure(name, name, captureVals, lbody'))

    | CpsAppCont(cont, args) ->
        let largs, _ = linearizeValues ctx args
        LAppCont(cont, largs)

    | CpsIf(cond, thn, els) ->
        let lcond, ctx' = linearizeValue ctx cond
        // Both branches need same context (they're alternatives)
        let lthn = linearize ctx' thn
        let lels = linearize ctx' els
        LIf(lcond, lthn, lels)

    | CpsCall(var, func, args, body) ->
        let largs, ctx' = linearizeValues ctx args
        let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
        let copies, ctx'', wrapper = createCopies ctx' var uses
        let ctx''' = { ctx'' with Copies = Map.add var copies ctx''.Copies }
        LCall(var, func, largs, wrapper (linearize ctx''' body))

    | CpsCallIndirect(var, addr, args, body) ->
        let laddr, ctx' = linearizeValue ctx addr
        let largs, ctx'' = linearizeValues ctx' args
        let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
        let copies, ctx''', wrapper = createCopies ctx'' var uses
        let ctx4 = { ctx''' with Copies = Map.add var copies ctx'''.Copies }
        LCallIndirect(var, laddr, largs, wrapper (linearize ctx4 body))

    | CpsClosureCall(var, closure, args, body) ->
        let lclosure, ctx' = linearizeValue ctx closure
        let largs, ctx'' = linearizeValues ctx' args
        let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
        let copies, ctx''', wrapper = createCopies ctx'' var uses
        let ctx4 = { ctx''' with Copies = Map.add var copies ctx'''.Copies }
        LClosureCall(var, lclosure, largs, wrapper (linearize ctx4 body))

    | CpsJsCall(var, func, thisArg, args, body) ->
        let lthis, ctx' = linearizeValue ctx thisArg
        let largs, ctx'' = linearizeValues ctx' args
        let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
        let copies, ctx''', wrapper = createCopies ctx'' var uses
        let ctx4 = { ctx''' with Copies = Map.add var copies ctx'''.Copies }
        LJsCall(var, func, lthis, largs, wrapper (linearize ctx4 body))

    | CpsJsCallIndirect(var, addr, thisArg, args, body) ->
        let laddr, ctx' = linearizeValue ctx addr
        let lthis, ctx'' = linearizeValue ctx' thisArg
        let largs, ctx''' = linearizeValues ctx'' args
        let uses = countUses body |> Map.tryFind var |> Option.defaultValue 0
        let copies, ctx4, wrapper = createCopies ctx''' var uses
        let ctx5 = { ctx4 with Copies = Map.add var copies ctx4.Copies }
        LJsCallIndirect(var, laddr, lthis, largs, wrapper (linearize ctx5 body))

    | CpsTry(body, catches, catchAll) ->
        let lbody = linearize ctx body
        let lcatches = catches |> List.map (fun (tag, pars, h) ->
            (tag, pars, linearize ctx h))
        let lcatchAll = catchAll |> Option.map (linearize ctx)
        LTry(lbody, lcatches, lcatchAll)

    | CpsThrow(tag, payload) ->
        let lpayload, _ = linearizeValues ctx payload
        LThrow(tag, lpayload)

    | CpsRethrow depth ->
        LRethrow depth

    | CpsHalt v ->
        let lv, _ = linearizeValue ctx v
        LHalt lv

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
    | _ -> sprintf "%s<unhandled>" indent
