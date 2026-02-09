/// CPS Conversion
/// Converts ANF to CPS (Continuation-Passing Style)
///
/// Produces CPS where:
/// - Every expression calls a continuation
/// - Continuations accept multiple values
/// - Assignments become bindings (except boxed vars)
/// - Try/Catch as region markers, Throw/Rethrow as terminators
module Js.IR.CpsConvert

open Js.IR.Types
open Js.IR.ANF

// ============================================================================
// CPS IR
// ============================================================================

/// Lambda/continuation classification
type LambdaKind =
    | OneShot      // Administrative: join points, loops - stack/inline
    | AwaitResume  // Await continuation: OneShot semantics, but lifted to function for saving
    | Escaping     // User lambdas: stored, returned - needs heap closure

/// CPS values (atomic)
type CpsValue =
    | CpsConst of int64
    | CpsVar of string

/// CPS primitives
type CpsPrim =
    | CpsOp of Op
    | CpsJsOp of JsOp
    | CpsBuiltin of string
    | CpsIntrinsic of Intrinsic

/// CPS expressions (all tail position)
type CpsExpr =
    // Bind value
    | CpsLetVal of var: string * value: CpsValue * body: CpsExpr

    // Primitive operation
    | CpsLetPrim of var: string * prim: CpsPrim * args: CpsValue list * body: CpsExpr

    // Memory operations
    | CpsLetLoad of var: string * width: Width * ptr: CpsValue * body: CpsExpr
    | CpsStore of width: Width * ptr: CpsValue * value: CpsValue * body: CpsExpr

    // Box operations
    | CpsLetAllocBox of var: string * initial: CpsValue * body: CpsExpr
    | CpsLetLoadBox of var: string * box: CpsValue * body: CpsExpr
    | CpsStoreBox of box: CpsValue * value: CpsValue * body: CpsExpr

    // Closure operations
    | CpsLetMakeClosure of var: string * funcName: string * captures: CpsValue list * body: CpsExpr
    | CpsLetEnvGet of var: string * slot: int * body: CpsExpr

    // JS structural
    | CpsLetJsPropGet of var: string * obj: CpsValue * prop: string * body: CpsExpr
    | CpsJsPropSet of obj: CpsValue * prop: string * value: CpsValue * body: CpsExpr
    | CpsLetJsPropGetDyn of var: string * obj: CpsValue * key: CpsValue * body: CpsExpr
    | CpsJsPropSetDyn of obj: CpsValue * key: CpsValue * value: CpsValue * body: CpsExpr
    | CpsLetJsArrayGet of var: string * arr: CpsValue * idx: CpsValue * body: CpsExpr
    | CpsJsArraySet of arr: CpsValue * idx: CpsValue * value: CpsValue * body: CpsExpr
    | CpsLetJsNewArray of var: string * elems: CpsValue list * body: CpsExpr
    | CpsLetJsNewObject of var: string * props: (string * CpsValue) list * body: CpsExpr
    | CpsLetThis of var: string * body: CpsExpr
    | CpsLetFuncAddr of var: string * funcName: string * body: CpsExpr
    | CpsLetICGet of var: string * obj: CpsValue * propHash: int64 * icDataAddr: int64 * body: CpsExpr

    // Continuation definition and application
    | CpsLetCont of name: string * params: string list * kind: LambdaKind * contBody: CpsExpr * body: CpsExpr
    | CpsAppCont of cont: string * args: CpsValue list

    // Conditional
    | CpsIf of cond: CpsValue * thn: CpsExpr * els: CpsExpr

    // Calls (with continuation)
    | CpsCall of var: string * func: string * args: CpsValue list * body: CpsExpr
    | CpsCallIndirect of var: string * addr: CpsValue * args: CpsValue list * body: CpsExpr
    | CpsClosureCall of var: string * closure: CpsValue * args: CpsValue list * body: CpsExpr
    | CpsJsCall of var: string * func: string * thisArg: CpsValue * args: CpsValue list * body: CpsExpr
    | CpsJsCallIndirect of var: string * addr: CpsValue * thisArg: CpsValue * args: CpsValue list * body: CpsExpr

    // Exception handling (regions, not edges)
    | CpsTry of body: CpsExpr
             * catches: (int * string list * CpsExpr) list
             * catchAll: CpsExpr option
    | CpsThrow of tag: int * payload: CpsValue list
    | CpsRethrow of depth: int

    // Note: CpsAwait no longer exists - await is expanded to control flow at CPS level
    // using builtins: __promise_get_state, __promise_get_value, __promise_set_continuation

    // Mutually recursive local functions
    | CpsLetRec of CpsFunDef list * CpsExpr

    // Halt (function return)
    | CpsHalt of CpsValue

/// CPS function definition
and CpsFunDef = {
    Name: string
    Params: string list
    Body: CpsExpr
}

/// CPS program
type CpsProgram = {
    Functions: CpsFunDef list
    Main: CpsExpr
}

// ============================================================================
// Fresh name generator
// ============================================================================

type FreshGen() =
    let mutable counter = 0
    member _.Fresh(prefix: string) =
        counter <- counter + 1
        sprintf "%s_%d" prefix counter
    member _.FreshCont() =
        counter <- counter + 1
        sprintf "k_%d" counter

// ============================================================================
// Control frame for structured control flow
// ============================================================================

/// Control frame for Block/Loop
type CtrlFrame = {
    /// Continuation for loop (None for Block)
    LoopCont: string option
    /// Continuation for break
    BreakCont: string
    /// Variables to thread through (live across iterations)
    LiveVars: string list
}

/// CPS conversion context
type CpsCtx = {
    Fresh: FreshGen
    /// Current control stack
    CtrlStack: CtrlFrame list
    /// Current mutable state: original var -> current binding name
    MutState: Map<string, string>
    /// Variables known to be in scope (for detecting loop-local vars)
    KnownVars: Set<string>
}

// ============================================================================
// Value conversion
// ============================================================================

/// Convert ANF Value to CPS Value
let convertValue (ctx: CpsCtx) (v: Value) : CpsValue =
    match v with
    | VVar x ->
        // Check if this variable has been renamed due to mutation
        match Map.tryFind x ctx.MutState with
        | Some renamed -> CpsVar renamed
        | None -> CpsVar x
    | VInt n -> CpsConst n
    | VFloat _ -> failwith "Float not yet supported in CPS"
    | VBool b -> CpsConst (if b then Tag.True else Tag.False)
    | VString _ -> failwith "String not yet supported in CPS"
    | VNull -> CpsConst Tag.Null
    | VUndefined -> CpsConst Tag.Undefined

/// Convert a list of values
let convertValues (ctx: CpsCtx) (vs: Value list) : CpsValue list =
    vs |> List.map (convertValue ctx)

// ============================================================================
// CPS conversion
// ============================================================================

/// Convert AExpr to CpsExpr
/// k: continuation that receives the result value
let rec cps (ctx: CpsCtx) (e: AExpr) (k: CpsValue -> CpsCtx -> CpsExpr) : CpsExpr =
    match e with
    | AVal v ->
        k (convertValue ctx v) ctx

    | ALet(names, rhs, body) ->
        cpsComplex ctx names rhs (fun ctx' ->
            // When a variable is re-bound via let, remove it from MutState
            // so the fresh binding takes precedence over any loop parameter alias
            let cleanedMutState = names |> List.fold (fun m n -> Map.remove n m) ctx'.MutState
            let ctx'' = { ctx' with KnownVars = Set.union ctx'.KnownVars (Set.ofList names); MutState = cleanedMutState }
            cps ctx'' body k)

    | ASeq(e1, e2) ->
        cps ctx e1 (fun _ ctx' ->
            cps ctx' e2 k)

    | AIf(c, t, e) ->
        let cv = convertValue ctx c
        // Create join continuation for the result (OneShot - administrative)
        let kJoin = ctx.Fresh.FreshCont()
        let result = ctx.Fresh.Fresh "r"
        CpsLetCont(kJoin, [result], OneShot,
            k (CpsVar result) ctx,
            CpsIf(cv,
                cps ctx t (fun tv ctx' -> CpsAppCont(kJoin, [tv])),
                cps ctx e (fun ev ctx' -> CpsAppCont(kJoin, [ev]))))

    | ABlock(body) ->
        // Create break continuation (OneShot - administrative)
        let kBreak = ctx.Fresh.FreshCont()
        let result = ctx.Fresh.Fresh "r"
        let frame = { LoopCont = None; BreakCont = kBreak; LiveVars = [] }
        let ctx' = { ctx with CtrlStack = frame :: ctx.CtrlStack }
        CpsLetCont(kBreak, [result], OneShot,
            k (CpsVar result) ctx,
            cps ctx' body (fun v ctx'' ->
                // Normal completion: break with value
                CpsAppCont(kBreak, [v])))

    | ALoop(body) ->
        // Create loop and break continuations (OneShot - administrative)
        let kLoop = ctx.Fresh.FreshCont()
        let kBreak = ctx.Fresh.FreshCont()
        let result = ctx.Fresh.Fresh "r"

        // Find all variables mutated inside the loop - these need to be threaded
        let mutatedInLoop = ANF.mutatedVarsExpr body

        // Variables to thread: those mutated in the loop that are visible in outer scope
        // We create fresh parameter names for each, and map the originals to them
        let mutatedList = Set.toList mutatedInLoop
        let loopParams = mutatedList |> List.map (fun v -> ctx.Fresh.Fresh ("loop_" + v))

        // Create initial context mapping for the loop: original -> loop param
        let loopMutState =
            List.zip mutatedList loopParams
            |> List.fold (fun m (orig, param) -> Map.add orig param m) ctx.MutState

        // Break continuation: receives result + mutated variable values
        // After break, context should map originals to fresh params so subsequent code sees updates
        let breakOutParams = mutatedList |> List.map (fun v -> ctx.Fresh.Fresh ("out_" + v))
        let breakParams = result :: breakOutParams
        let outMutState =
            List.zip mutatedList breakOutParams
            |> List.fold (fun m (orig, param) -> Map.add orig param m) ctx.MutState
        let outCtx = { ctx with MutState = outMutState }

        let frame = { LoopCont = Some kLoop; BreakCont = kBreak; LiveVars = mutatedList }
        let loopCtx = { ctx with CtrlStack = frame :: ctx.CtrlStack; MutState = loopMutState }

        // Get initial values for the loop (from current context)
        // For loop-local variables (not yet in scope), use undefined
        let initialValues = mutatedList |> List.map (fun v ->
            match Map.tryFind v ctx.MutState with
            | Some renamed -> CpsVar renamed
            | None ->
                if Set.contains v ctx.KnownVars then CpsVar v
                else CpsConst Tag.Undefined)

        let breakBody = k (CpsVar result) outCtx
        CpsLetCont(kBreak, breakParams, OneShot,
            breakBody,  // Use updated context after break
            CpsLetCont(kLoop, loopParams, OneShot,
                cps loopCtx body (fun _ ctx'' ->
                    // Body completes: loop again with updated values
                    let updatedValues = mutatedList |> List.map (fun v ->
                        match Map.tryFind v ctx''.MutState with
                        | Some renamed -> CpsVar renamed
                        | None -> CpsVar v)
                    CpsAppCont(kLoop, updatedValues)),
                CpsAppCont(kLoop, initialValues)))  // Enter loop

    | ABreak(depth, vs) ->
        if depth < ctx.CtrlStack.Length then
            let frame = ctx.CtrlStack.[depth]
            let v = if List.isEmpty vs then CpsConst Tag.Undefined else convertValue ctx (List.head vs)
            // Pass break value + current values of all live mutable variables
            let mutatedValues = frame.LiveVars |> List.map (fun var ->
                match Map.tryFind var ctx.MutState with
                | Some renamed -> CpsVar renamed
                | None -> CpsVar var)
            CpsAppCont(frame.BreakCont, v :: mutatedValues)
        else
            failwithf "Break depth %d exceeds control stack" depth

    | AContinue(depth) ->
        if depth < ctx.CtrlStack.Length then
            let frame = ctx.CtrlStack.[depth]
            match frame.LoopCont with
            | Some loopCont ->
                // Pass updated values for all live mutable variables
                let updatedValues = frame.LiveVars |> List.map (fun v ->
                    match Map.tryFind v ctx.MutState with
                    | Some renamed -> CpsVar renamed
                    | None -> CpsVar v)
                CpsAppCont(loopCont, updatedValues)
            | None -> failwith "Continue targets a Block, not a Loop"
        else
            failwithf "Continue depth %d exceeds control stack" depth

    | AReturn(vs) ->
        let v = if List.isEmpty vs then CpsConst Tag.Undefined else convertValue ctx (List.head vs)
        CpsHalt v

    | ATry(body, catches, catchAll) ->
        CpsTry(
            cps ctx body k,
            catches |> List.map (fun (tag, binds, h) ->
                (tag, binds, cps ctx h k)),
            catchAll |> Option.map (fun h -> cps ctx h k))

    | AThrow(tag, payload) ->
        CpsThrow(tag, convertValues ctx payload)

    | ARethrow(depth) ->
        CpsRethrow depth

/// Convert complex expression, binding results to names
and cpsComplex (ctx: CpsCtx) (names: string list) (c: AComplex) (k: CpsCtx -> CpsExpr) : CpsExpr =
    match c with
    | CVal v ->
        // Simple value binding
        let value = convertValue ctx v
        let result = if List.isEmpty names then ctx.Fresh.Fresh "r" else List.head names
        CpsLetVal(result, value, k ctx)

    | CSet(name, v) ->
        // Mutation: create new binding for the variable
        let value = convertValue ctx v
        let newName = ctx.Fresh.Fresh ("mut_" + name)
        let ctx' = { ctx with MutState = Map.add name newName ctx.MutState; KnownVars = Set.add name ctx.KnownVars }
        CpsLetVal(newName, value, k ctx')

    | COp(op, args) ->
        let argVals = convertValues ctx args
        let result = if names.IsEmpty then ctx.Fresh.Fresh "r" else List.head names
        CpsLetPrim(result, CpsOp op, argVals, k ctx)

    | CJsOp(op, args) ->
        let argVals = convertValues ctx args
        let result = if names.IsEmpty then ctx.Fresh.Fresh "r" else List.head names
        CpsLetPrim(result, CpsJsOp op, argVals, k ctx)

    | CLoad(w, ptr) ->
        let ptrVal = convertValue ctx ptr
        let result = if names.IsEmpty then ctx.Fresh.Fresh "r" else List.head names
        CpsLetLoad(result, w, ptrVal, k ctx)

    | CStore(w, ptr, v) ->
        let ptrVal = convertValue ctx ptr
        let vVal = convertValue ctx v
        CpsStore(w, ptrVal, vVal, k ctx)

    | CCall(f, args) ->
        let argVals = convertValues ctx args
        let result = if names.IsEmpty then ctx.Fresh.Fresh "r" else List.head names
        CpsCall(result, f, argVals, k ctx)

    | CCallIndirect(addr, args) ->
        let addrVal = convertValue ctx addr
        let argVals = convertValues ctx args
        let result = if names.IsEmpty then ctx.Fresh.Fresh "r" else List.head names
        CpsCallIndirect(result, addrVal, argVals, k ctx)

    | CBuiltin(name, args) ->
        let argVals = convertValues ctx args
        let result = if names.IsEmpty then ctx.Fresh.Fresh "r" else List.head names
        CpsLetPrim(result, CpsBuiltin name, argVals, k ctx)

    | CIntrinsic(intr, args) ->
        let argVals = convertValues ctx args
        let result = if names.IsEmpty then ctx.Fresh.Fresh "r" else List.head names
        CpsLetPrim(result, CpsIntrinsic intr, argVals, k ctx)

    | CJsPropGet(obj, prop) ->
        let objVal = convertValue ctx obj
        let result = if names.IsEmpty then ctx.Fresh.Fresh "r" else List.head names
        CpsLetJsPropGet(result, objVal, prop, k ctx)

    | CJsPropSet(obj, prop, v) ->
        let objVal = convertValue ctx obj
        let vVal = convertValue ctx v
        CpsJsPropSet(objVal, prop, vVal, k ctx)

    | CJsPropGetDyn(obj, key) ->
        let objVal = convertValue ctx obj
        let keyVal = convertValue ctx key
        let result = if names.IsEmpty then ctx.Fresh.Fresh "r" else List.head names
        CpsLetJsPropGetDyn(result, objVal, keyVal, k ctx)

    | CJsPropSetDyn(obj, key, v) ->
        let objVal = convertValue ctx obj
        let keyVal = convertValue ctx key
        let vVal = convertValue ctx v
        CpsJsPropSetDyn(objVal, keyVal, vVal, k ctx)

    | CJsArrayGet(arr, idx) ->
        let arrVal = convertValue ctx arr
        let idxVal = convertValue ctx idx
        let result = if names.IsEmpty then ctx.Fresh.Fresh "r" else List.head names
        CpsLetJsArrayGet(result, arrVal, idxVal, k ctx)

    | CJsArraySet(arr, idx, v) ->
        let arrVal = convertValue ctx arr
        let idxVal = convertValue ctx idx
        let vVal = convertValue ctx v
        CpsJsArraySet(arrVal, idxVal, vVal, k ctx)

    | CJsNewArray(elems) ->
        let elemVals = convertValues ctx elems
        let result = if names.IsEmpty then ctx.Fresh.Fresh "r" else List.head names
        CpsLetJsNewArray(result, elemVals, k ctx)

    | CJsNewObject(props) ->
        let propVals = props |> List.map (fun (n, v) -> (n, convertValue ctx v))
        let result = if names.IsEmpty then ctx.Fresh.Fresh "r" else List.head names
        CpsLetJsNewObject(result, propVals, k ctx)

    | CJsCall(f, thisArg, args) ->
        let thisVal = convertValue ctx thisArg
        let argVals = convertValues ctx args
        let result = if names.IsEmpty then ctx.Fresh.Fresh "r" else List.head names
        CpsJsCall(result, f, thisVal, argVals, k ctx)

    | CJsCallIndirect(addr, thisArg, args) ->
        let addrVal = convertValue ctx addr
        let thisVal = convertValue ctx thisArg
        let argVals = convertValues ctx args
        let result = if names.IsEmpty then ctx.Fresh.Fresh "r" else List.head names
        CpsJsCallIndirect(result, addrVal, thisVal, argVals, k ctx)

    | CThis ->
        let result = if names.IsEmpty then ctx.Fresh.Fresh "this" else List.head names
        CpsLetThis(result, k ctx)

    | CFuncAddr(name) ->
        let result = if names.IsEmpty then ctx.Fresh.Fresh "addr" else List.head names
        CpsLetFuncAddr(result, name, k ctx)

    | CICGet(obj, h, ic) ->
        let objVal = convertValue ctx obj
        let result = if names.IsEmpty then ctx.Fresh.Fresh "r" else List.head names
        CpsLetICGet(result, objVal, h, ic, k ctx)

    | CAllocBox(v) ->
        let vVal = convertValue ctx v
        let result = if names.IsEmpty then ctx.Fresh.Fresh "box" else List.head names
        CpsLetAllocBox(result, vVal, k ctx)

    | CLoadBox(b) ->
        let bVal = convertValue ctx b
        let result = if names.IsEmpty then ctx.Fresh.Fresh "r" else List.head names
        CpsLetLoadBox(result, bVal, k ctx)

    | CStoreBox(b, v) ->
        let bVal = convertValue ctx b
        let vVal = convertValue ctx v
        CpsStoreBox(bVal, vVal, k ctx)

    | CMakeClosure(funcName, caps) ->
        let capVals = convertValues ctx caps
        let result = if names.IsEmpty then ctx.Fresh.Fresh "clo" else List.head names
        CpsLetMakeClosure(result, funcName, capVals, k ctx)

    | CEnvGet(slot) ->
        let result = if names.IsEmpty then ctx.Fresh.Fresh "env" else List.head names
        CpsLetEnvGet(result, slot, k ctx)

    | CClosureCall(clo, args) ->
        let cloVal = convertValue ctx clo
        let argVals = convertValues ctx args
        let result = if names.IsEmpty then ctx.Fresh.Fresh "r" else List.head names
        CpsClosureCall(result, cloVal, argVals, k ctx)

    | CLambda(pars, body) ->
        // User lambda - mark as Escaping, pass through for closure conversion in linearization
        // Create a continuation that represents the lambda body
        let kLambda = ctx.Fresh.FreshCont()
        let result = if names.IsEmpty then ctx.Fresh.Fresh "lam" else List.head names
        // The lambda body is converted to CPS and wrapped in a continuation
        // Closure conversion will happen in linearization pass
        CpsLetCont(kLambda, pars, Escaping,
            cps ctx body (fun v _ -> CpsHalt v),
            // The continuation name serves as the lambda result
            // We need to create a closure from it - but that happens in linearization
            CpsLetVal(result, CpsVar kLambda, k ctx))

    | CAwait(promise, asyncPromise) ->
        // Await expands into control flow at CPS level using simple promise builtins
        // No special CpsAwait node - just regular if/continuation/builtin calls
        let promiseVal = convertValue ctx promise
        let kResume = ctx.Fresh.FreshCont()
        let result = if names.IsEmpty then ctx.Fresh.Fresh "awaited" else List.head names

        // Temporaries for checks
        let isHeapVar = ctx.Fresh.Fresh "is_heap"
        let stateVar = ctx.Fresh.Fresh "promise_state"
        let valueVar = ctx.Fresh.Fresh "promise_value"

        // Create AwaitResume continuation - semantically OneShot but lifted to a function
        // The continuation takes the awaited result as parameter
        // Note: Linearization will convert this to a closure if it has free variables.
        // After linearization, kResume will be bound to the closure value.
        // 3-bit tagging check:
        // - Heap pointers have tag 000 (low 3 bits = 0)
        // - SMIs have tag 001 (low 3 bits = 1)
        // - null=010, undefined=011, false=100, true=101
        // So heap pointer check: (val & 7) == 0 && val != 0
        let tagVar = ctx.Fresh.Fresh "tag"
        let isHeapVar2 = ctx.Fresh.Fresh "is_heap2"
        let isNonZero = ctx.Fresh.Fresh "is_nonzero"

        CpsLetCont(kResume, [result], AwaitResume,
            k ctx,  // After resumption, continue with the rest
            // First check: is the awaited value a heap pointer (potential promise)?
            // With 3-bit tagging: heap pointers have tag=000, so (val & 7) == 0 && val != 0
            CpsLetPrim(tagVar, CpsOp (Types.IAnd Types.W64), [promiseVal; CpsConst 7L],
                CpsLetPrim(isHeapVar, CpsOp (Types.ICmp(Types.W64, Types.Eq)), [CpsVar tagVar; CpsConst 0L],
                    CpsLetPrim(isNonZero, CpsOp (Types.ICmp(Types.W64, Ne)), [promiseVal; CpsConst 0L],
                        CpsLetPrim(isHeapVar2, CpsOp (Types.IAnd Types.W64), [CpsVar isHeapVar; CpsVar isNonZero],
                            CpsIf(CpsVar isHeapVar2,
                                // Is a heap pointer - check promise state
                                CpsLetPrim(stateVar, CpsBuiltin "__promise_get_state", [promiseVal],
                                    // if state == 0 (resolved)
                                    CpsIf(CpsVar stateVar,
                                        // state != 0 (pending): save continuation and return async promise
                                        CpsLetPrim("_", CpsBuiltin "__promise_set_continuation", [promiseVal; CpsVar kResume],
                                            // Return the async function's own promise
                                            CpsHalt(convertValue ctx (VVar asyncPromise))),
                                        // state == 0 (resolved): get value and call resume continuation
                                        CpsLetPrim(valueVar, CpsBuiltin "__promise_get_value", [promiseVal],
                                            CpsAppCont(kResume, [CpsVar valueVar])))),
                                // Not a heap pointer - treat as immediate value, resume directly
                                CpsAppCont(kResume, [promiseVal])))))))


// ============================================================================
// Entry points
// ============================================================================

/// Convert an ANF function to CPS
let convertFunction (f: AFunDef) : CpsFunDef =
    let fresh = FreshGen()
    let ctx = {
        Fresh = fresh
        CtrlStack = []
        MutState = Map.empty
        KnownVars = Set.ofList f.Params
    }
    let body = cps ctx f.Body (fun v _ -> CpsHalt v)
    { Name = f.Name; Params = f.Params; Body = body }

/// Convert an ANF module to CPS
let convertModule (m: AModule) : CpsProgram =
    let convertedFuncs = m.Functions |> List.map convertFunction

    let fresh = FreshGen()
    let mainCtx = {
        Fresh = fresh
        CtrlStack = []
        MutState = Map.empty
        KnownVars = Set.empty
    }
    let mainBody = cps mainCtx m.Main (fun v _ -> CpsHalt v)

    { Functions = convertedFuncs; Main = mainBody }

// ============================================================================
// Pretty printer
// ============================================================================

let rec prettyValue (v: CpsValue) : string =
    match v with
    | CpsConst n -> string n
    | CpsVar x -> x

let rec prettyExpr (indent: string) (e: CpsExpr) : string =
    let i = indent + "  "
    match e with
    | CpsLetVal(x, v, body) ->
        sprintf "%slet %s = %s\n%s" indent x (prettyValue v) (prettyExpr indent body)
    | CpsLetPrim(x, prim, args, body) ->
        let primStr = match prim with
                      | CpsOp op -> sprintf "%A" op
                      | CpsJsOp op -> sprintf "%A" op
                      | CpsBuiltin n -> n
                      | CpsIntrinsic i -> sprintf "%A" i
        let argsStr = args |> List.map prettyValue |> String.concat ", "
        sprintf "%slet %s = %s(%s)\n%s" indent x primStr argsStr (prettyExpr indent body)
    | CpsLetCont(name, params, kind, contBody, body) ->
        let kindStr = match kind with OneShot -> "oneshot" | AwaitResume -> "await-resume" | Escaping -> "escaping"
        let paramsStr = String.concat ", " params
        sprintf "%sletcont[%s] %s(%s) =\n%s%sin\n%s" indent kindStr name paramsStr (prettyExpr i contBody) indent (prettyExpr indent body)
    | CpsAppCont(cont, args) ->
        let argsStr = args |> List.map prettyValue |> String.concat ", "
        sprintf "%s%s(%s)" indent cont argsStr
    | CpsIf(c, t, e) ->
        sprintf "%sif %s then\n%s%selse\n%s" indent (prettyValue c) (prettyExpr i t) indent (prettyExpr i e)
    | CpsCall(x, f, args, body) ->
        let argsStr = args |> List.map prettyValue |> String.concat ", "
        sprintf "%slet %s = call %s(%s)\n%s" indent x f argsStr (prettyExpr indent body)
    | CpsLetRec(funs, body) ->
        let funsStr =
            funs |> List.map (fun f ->
                sprintf "%s  fun %s(%s) =\n%s" indent f.Name (String.concat ", " f.Params) (prettyExpr (i + "  ") f.Body))
            |> String.concat "\n"
        sprintf "%sletrec\n%s\n%sin\n%s" indent funsStr indent (prettyExpr indent body)
    | CpsHalt v ->
        sprintf "%shalt %s" indent (prettyValue v)
    | CpsTry(body, catches, catchAll) ->
        let catchStr = catches |> List.map (fun (tag, binds, h) ->
            sprintf "%scatch #%d(%s):\n%s" indent tag (String.concat ", " binds) (prettyExpr i h))
        let catchAllStr = catchAll |> Option.map (fun h ->
            sprintf "%scatch_all:\n%s" indent (prettyExpr i h)) |> Option.defaultValue ""
        sprintf "%stry {\n%s%s} %s%s" indent (prettyExpr i body) indent (String.concat "" catchStr) catchAllStr
    | CpsThrow(tag, payload) ->
        sprintf "%sthrow #%d(%s)" indent tag (payload |> List.map prettyValue |> String.concat ", ")
    | CpsLetLoad(x, w, ptr, body) ->
        sprintf "%slet %s = load[%A] %s\n%s" indent x w (prettyValue ptr) (prettyExpr indent body)
    | CpsStore(w, ptr, v, body) ->
        sprintf "%sstore[%A] %s <- %s\n%s" indent w (prettyValue ptr) (prettyValue v) (prettyExpr indent body)
    | CpsLetMakeClosure(x, funcName, caps, body) ->
        sprintf "%slet %s = closure(%s, [%s])\n%s" indent x funcName (caps |> List.map prettyValue |> String.concat ", ") (prettyExpr indent body)
    | CpsLetFuncAddr(x, funcName, body) ->
        sprintf "%slet %s = &%s\n%s" indent x funcName (prettyExpr indent body)
    | CpsLetJsNewObject(x, props, body) ->
        let propsStr = props |> List.map (fun (k, v) -> sprintf "%s: %s" k (prettyValue v)) |> String.concat ", "
        sprintf "%slet %s = { %s }\n%s" indent x propsStr (prettyExpr indent body)
    | CpsJsPropSet(obj, prop, v, body) ->
        sprintf "%s%s.%s = %s\n%s" indent (prettyValue obj) prop (prettyValue v) (prettyExpr indent body)
    | CpsCallIndirect(x, addr, args, body) ->
        sprintf "%slet %s = call_indirect %s(%s)\n%s" indent x (prettyValue addr) (args |> List.map prettyValue |> String.concat ", ") (prettyExpr indent body)
    | CpsClosureCall(x, clo, args, body) ->
        sprintf "%slet %s = closure_call %s(%s)\n%s" indent x (prettyValue clo) (args |> List.map prettyValue |> String.concat ", ") (prettyExpr indent body)
    | _ -> sprintf "%s<unhandled>" indent

let prettyProgram (p: CpsProgram) : string =
    let funcs = p.Functions |> List.map (fun f ->
        sprintf "fun %s(%s) =\n%s" f.Name (String.concat ", " f.Params) (prettyExpr "  " f.Body))
    let main = sprintf "main =\n%s" (prettyExpr "  " p.Main)
    String.concat "\n\n" (funcs @ [main])
