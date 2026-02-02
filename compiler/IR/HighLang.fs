/// HighLang - Expression-oriented high-level IR
/// Unified IR for F# quotations, JavaScript, and WASM
/// Supports multi-value returns, WASM-style exceptions, multi-level break/continue
module Js.IR.HighLang

open Js.IR.Types

// ============================================================================
// Literals
// ============================================================================

type Literal =
    | LInt of int64
    | LFloat of float
    | LBool of bool
    | LString of string
    | LNull
    | LUndefined

// ============================================================================
// Expressions
// ============================================================================

type Expr =
    // Values
    | Lit of Literal
    | Var of string

    // Bindings
    | Let of names:string list * value:Expr * body:Expr   // multi-value binding
    | Set of name:string * value:Expr                      // mutation, returns assigned value
    | LetRec of bindings:(string * string list * Expr) list * body:Expr  // mutual recursion
    | Lambda of params:string list * body:Expr

    // Sequence (binary)
    | Seq of Expr * Expr

    // Control flow
    | If of cond:Expr * thn:Expr * els:Expr
    | Block of body:Expr                       // labeled scope - Break exits (for WASM block)
    | Loop of body:Expr                        // break exits with value(s), continue restarts
    | Break of depth:int * values:Expr list    // break N levels, multi-value
    | Continue of depth:int
    | Return of values:Expr list               // 0+ values

    // Low-level ops
    | Op of Op * Expr list                     // width-explicit (IAdd W64)
    | Load of Width * Expr
    | Store of Width * Expr * Expr             // ptr, value; returns value

    // JS ops (compiler can reason about semantics)
    | JsOp of JsOp * Expr list

    // JS structural
    | JsPropGet of obj:Expr * prop:string
    | JsPropSet of obj:Expr * prop:string * value:Expr
    | JsPropGetDyn of obj:Expr * key:Expr
    | JsPropSetDyn of obj:Expr * key:Expr * value:Expr
    | JsArrayGet of arr:Expr * idx:Expr
    | JsArraySet of arr:Expr * idx:Expr * value:Expr
    | JsNewArray of elems:Expr list
    | JsNewObject of props:(string * Expr) list

    // Calls
    | Call of func:string * args:Expr list
    | CallIndirect of addr:Expr * args:Expr list
    | Builtin of name:string * args:Expr list           // extensible runtime
    | Intrinsic of Intrinsic * args:Expr list           // fixed set

    // Exceptions (WASM-style)
    | Throw of tag:int * payload:Expr list
    | Try of body:Expr
           * catches:(int * string list * Expr) list    // (tag, bindings, handler)
           * catchAll:Expr option
    | Rethrow of depth:int                              // depth into catch stack

    // JS-specific constructs (for JS compiler)
    | JsCall of func:string * thisArg:Expr * args:Expr list    // JS call with 'this'
    | JsCallIndirect of addr:Expr * thisArg:Expr * args:Expr list  // indirect JS call
    | This                                              // JavaScript 'this' reference
    | FuncAddr of name:string                           // get function address by name
    | ICGet of obj:Expr * propHash:int64 * icDataAddr:int64  // inline cache get

    // Async/await
    | Await of promise:Expr                             // await a promise-like value

// ============================================================================
// Module structure
// ============================================================================

type FunDef = {
    Name: string
    Params: string list
    ResultCount: int        // number of return values
    Body: Expr
}

type Module = {
    Functions: FunDef list
    Main: Expr
}

// ============================================================================
// Helpers
// ============================================================================

/// Create a simple int constant
let lit n = Lit(LInt n)

/// Create a variable reference
let var s = Var s

/// Create a single-value let binding
let letVal name value body = Let([name], value, body)

/// Create a sequence from a list (right-associative)
let rec seqList = function
    | [] -> Lit(LInt 0L)
    | [e] -> e
    | e :: rest -> Seq(e, seqList rest)

/// Create a while loop (sugar for Loop + If + Break/Continue)
let whileLoop cond body =
    Loop(If(cond, Seq(body, Continue 0), Break(0, [])))

// ============================================================================
// Imperative-style helpers (for compatibility with old-style IR code)
// ============================================================================

/// Constant (alias for Lit(LInt n))
let Const n = Lit(LInt n)

/// Assign as Set (for imperative code where variables are mutable)
let Assign(name, value) = Set(name, value)

/// While loop (alias for whileLoop)
let While(cond, body) = whileLoop cond body

/// Pointer addition (alias for IAdd W64)
let PtrAdd(a, b) = Op(IAdd W64, [a; b])

/// Allocation pointer read (maps to R12 at codegen)
let AllocPtr = Builtin("AllocPtr", [])

/// Allocation pointer write with new value (maps to R12 at codegen)
let AllocPtrSet value = Builtin("AllocPtrSet", [value])

/// Load with integer width (8, 32, 64)
let loadN width ptr =
    let w = match width with 8 -> W8 | 32 -> W32 | 64 -> W64 | _ -> W64
    Load(w, ptr)

/// Store with integer width (8, 32, 64)
let storeN width ptr value =
    let w = match width with 8 -> W8 | 32 -> W32 | 64 -> W64 | _ -> W64
    Store(w, ptr, value)

// ============================================================================
// Pretty printing
// ============================================================================

let rec prettyPrint (expr: Expr) : string =
    let indent s = s |> String.collect (fun c -> if c = '\n' then "\n  " else string c)
    match expr with
    | Lit(LInt n) -> sprintf "%d" n
    | Lit(LFloat f) -> sprintf "%f" f
    | Lit(LBool b) -> if b then "true" else "false"
    | Lit(LString s) -> sprintf "\"%s\"" s
    | Lit LNull -> "null"
    | Lit LUndefined -> "undefined"
    | Var v -> v
    | Let(names, value, body) ->
        sprintf "let %s = %s in\n%s" (String.concat ", " names) (prettyPrint value) (prettyPrint body)
    | Set(name, value) ->
        sprintf "%s := %s" name (prettyPrint value)
    | LetRec(bindings, body) ->
        let bindStr = bindings |> List.map (fun (n, ps, b) ->
            sprintf "%s(%s) = %s" n (String.concat ", " ps) (prettyPrint b))
        sprintf "letrec %s in\n%s" (String.concat " and " bindStr) (prettyPrint body)
    | Lambda(params, body) ->
        sprintf "fun(%s) -> %s" (String.concat ", " params) (prettyPrint body)
    | Seq(a, b) ->
        sprintf "%s;\n%s" (prettyPrint a) (prettyPrint b)
    | If(c, t, e) ->
        sprintf "if %s then\n  %s\nelse\n  %s" (prettyPrint c) (indent (prettyPrint t)) (indent (prettyPrint e))
    | Block body ->
        sprintf "block {\n  %s\n}" (indent (prettyPrint body))
    | Loop body ->
        sprintf "loop {\n  %s\n}" (indent (prettyPrint body))
    | Break(d, vs) ->
        sprintf "break %d (%s)" d (vs |> List.map prettyPrint |> String.concat ", ")
    | Continue d ->
        sprintf "continue %d" d
    | Return vs ->
        sprintf "return (%s)" (vs |> List.map prettyPrint |> String.concat ", ")
    | Op(op, args) ->
        sprintf "%A(%s)" op (args |> List.map prettyPrint |> String.concat ", ")
    | Load(w, ptr) ->
        sprintf "load%A(%s)" w (prettyPrint ptr)
    | Store(w, ptr, v) ->
        sprintf "store%A(%s, %s)" w (prettyPrint ptr) (prettyPrint v)
    | JsOp(op, args) ->
        sprintf "%A(%s)" op (args |> List.map prettyPrint |> String.concat ", ")
    | JsPropGet(obj, prop) ->
        sprintf "%s.%s" (prettyPrint obj) prop
    | JsPropSet(obj, prop, v) ->
        sprintf "%s.%s = %s" (prettyPrint obj) prop (prettyPrint v)
    | JsPropGetDyn(obj, key) ->
        sprintf "%s[%s]" (prettyPrint obj) (prettyPrint key)
    | JsPropSetDyn(obj, key, v) ->
        sprintf "%s[%s] = %s" (prettyPrint obj) (prettyPrint key) (prettyPrint v)
    | JsArrayGet(arr, idx) ->
        sprintf "%s[%s]" (prettyPrint arr) (prettyPrint idx)
    | JsArraySet(arr, idx, v) ->
        sprintf "%s[%s] = %s" (prettyPrint arr) (prettyPrint idx) (prettyPrint v)
    | JsNewArray elems ->
        sprintf "[%s]" (elems |> List.map prettyPrint |> String.concat ", ")
    | JsNewObject props ->
        sprintf "{ %s }" (props |> List.map (fun (k, v) -> sprintf "%s: %s" k (prettyPrint v)) |> String.concat ", ")
    | Call(f, args) ->
        sprintf "%s(%s)" f (args |> List.map prettyPrint |> String.concat ", ")
    | CallIndirect(addr, args) ->
        sprintf "call_indirect(%s)(%s)" (prettyPrint addr) (args |> List.map prettyPrint |> String.concat ", ")
    | Builtin(name, args) ->
        sprintf "@%s(%s)" name (args |> List.map prettyPrint |> String.concat ", ")
    | Intrinsic(intr, args) ->
        sprintf "%%%A(%s)" intr (args |> List.map prettyPrint |> String.concat ", ")
    | Throw(tag, payload) ->
        sprintf "throw #%d (%s)" tag (payload |> List.map prettyPrint |> String.concat ", ")
    | Try(body, catches, catchAll) ->
        let catchStr = catches |> List.map (fun (tag, bindings, handler) ->
            sprintf "catch #%d (%s) -> %s" tag (String.concat ", " bindings) (prettyPrint handler))
        let catchAllStr = catchAll |> Option.map (fun h -> sprintf "catch_all -> %s" (prettyPrint h)) |> Option.defaultValue ""
        sprintf "try {\n  %s\n} %s %s" (indent (prettyPrint body)) (String.concat " " catchStr) catchAllStr
    | Rethrow d ->
        sprintf "rethrow %d" d
    | JsCall(f, thisArg, args) ->
        sprintf "js_call %s(%s)(%s)" f (prettyPrint thisArg) (args |> List.map prettyPrint |> String.concat ", ")
    | JsCallIndirect(addr, thisArg, args) ->
        sprintf "js_call_indirect(%s)(%s)(%s)" (prettyPrint addr) (prettyPrint thisArg) (args |> List.map prettyPrint |> String.concat ", ")
    | This -> "this"
    | FuncAddr name -> sprintf "&%s" name
    | ICGet(obj, propHash, icDataAddr) ->
        sprintf "ic_get(%s, 0x%X, 0x%X)" (prettyPrint obj) propHash icDataAddr
    | Await(promise) ->
        sprintf "await %s" (prettyPrint promise)

// ============================================================================
// Analysis: find modified variables
// ============================================================================

/// Find all variables that are modified (Set) in an expression
let rec modifiedVars (expr: Expr) : Set<string> =
    match expr with
    | Lit _ | Var _ -> Set.empty
    | Let(_, value, body) -> Set.union (modifiedVars value) (modifiedVars body)
    | Set(name, value) -> Set.add name (modifiedVars value)
    | LetRec(bindings, body) ->
        let bindingMods = bindings |> List.map (fun (_, _, b) -> modifiedVars b) |> Set.unionMany
        Set.union bindingMods (modifiedVars body)
    | Lambda(_, body) -> modifiedVars body
    | Seq(a, b) -> Set.union (modifiedVars a) (modifiedVars b)
    | If(c, t, e) -> Set.unionMany [modifiedVars c; modifiedVars t; modifiedVars e]
    | Block body -> modifiedVars body
    | Loop body -> modifiedVars body
    | Break(_, vs) -> vs |> List.map modifiedVars |> Set.unionMany
    | Continue _ -> Set.empty
    | Return vs -> vs |> List.map modifiedVars |> Set.unionMany
    | Op(_, args) -> args |> List.map modifiedVars |> Set.unionMany
    | Load(_, ptr) -> modifiedVars ptr
    | Store(_, ptr, v) -> Set.union (modifiedVars ptr) (modifiedVars v)
    | JsOp(_, args) -> args |> List.map modifiedVars |> Set.unionMany
    | JsPropGet(obj, _) -> modifiedVars obj
    | JsPropSet(obj, _, v) -> Set.union (modifiedVars obj) (modifiedVars v)
    | JsPropGetDyn(obj, key) -> Set.union (modifiedVars obj) (modifiedVars key)
    | JsPropSetDyn(obj, key, v) -> Set.unionMany [modifiedVars obj; modifiedVars key; modifiedVars v]
    | JsArrayGet(arr, idx) -> Set.union (modifiedVars arr) (modifiedVars idx)
    | JsArraySet(arr, idx, v) -> Set.unionMany [modifiedVars arr; modifiedVars idx; modifiedVars v]
    | JsNewArray elems -> elems |> List.map modifiedVars |> Set.unionMany
    | JsNewObject props -> props |> List.map (snd >> modifiedVars) |> Set.unionMany
    | Call(_, args) -> args |> List.map modifiedVars |> Set.unionMany
    | CallIndirect(addr, args) -> Set.union (modifiedVars addr) (args |> List.map modifiedVars |> Set.unionMany)
    | Builtin(_, args) -> args |> List.map modifiedVars |> Set.unionMany
    | Intrinsic(_, args) -> args |> List.map modifiedVars |> Set.unionMany
    | Throw(_, payload) -> payload |> List.map modifiedVars |> Set.unionMany
    | Try(body, catches, catchAll) ->
        let bodyMods = modifiedVars body
        let catchMods = catches |> List.map (fun (_, _, h) -> modifiedVars h) |> Set.unionMany
        let catchAllMods = catchAll |> Option.map modifiedVars |> Option.defaultValue Set.empty
        Set.unionMany [bodyMods; catchMods; catchAllMods]
    | Rethrow _ -> Set.empty
    | JsCall(_, thisArg, args) -> Set.union (modifiedVars thisArg) (args |> List.map modifiedVars |> Set.unionMany)
    | JsCallIndirect(addr, thisArg, args) -> Set.unionMany [modifiedVars addr; modifiedVars thisArg; args |> List.map modifiedVars |> Set.unionMany]
    | This -> Set.empty
    | FuncAddr _ -> Set.empty
    | ICGet(obj, _, _) -> modifiedVars obj
    | Await(promise) -> modifiedVars promise

// ============================================================================
// CPS Transformation: HighLang.Expr → LinearCps.Expr
// ============================================================================

/// Alias for LinearCps to avoid shadowing HighLang types
module LC = Js.IR.LinearCps

module CPS =
    /// Fresh variable generator for CPS transformation
    type FreshGen() =
        let mutable counter = 0
        member _.Fresh(prefix: string) =
            counter <- counter + 1
            sprintf "%s%d" prefix counter
        member _.FreshCont() =
            counter <- counter + 1
            sprintf "k%d" counter

    /// Control flow frame: loopCont (if in loop), breakCont, mutable vars for loop
    type CtrlFrame = {
        LoopCont: string option  // None for Block, Some for Loop
        BreakCont: string
        MutVars: string list     // Variables modified in this loop (for threading)
    }

    /// Transform HighLang.Expr to LinearCps.Expr with mutable variable tracking
    /// mutState: Map from original var names to their current binding names
    /// Continuation k takes result value AND updated mutable state
    let rec transformWithCtrlAndMut (fresh: FreshGen) (ctrl: CtrlFrame list) (mutState: Map<string, string>) (expr: Expr) (k: LC.Value -> Map<string, string> -> LC.Expr) : LC.Expr =
        // Helper to transform with current state
        let tr e k = transformWithCtrlAndMut fresh ctrl mutState e k
        let trArgs args k = transformArgsWithCtrlAndMut fresh ctrl mutState args k

        // Get current binding name for a variable (may be renamed due to mutation)
        let currentName name =
            match Map.tryFind name mutState with
            | Some n -> n
            | None -> name

        match expr with
        | Lit(LInt n) ->
            let v = fresh.Fresh("v")
            LC.LetVal(v, LC.Const n, k (LC.Var v) mutState)

        | Lit(LBool b) ->
            let v = fresh.Fresh("v")
            LC.LetVal(v, LC.Const (if b then 1L else 0L), k (LC.Var v) mutState)

        | Lit(LNull) | Lit(LUndefined) ->
            let v = fresh.Fresh("v")
            LC.LetVal(v, LC.Const 0L, k (LC.Var v) mutState)

        | Lit(LFloat _) | Lit(LString _) ->
            failwith "Float and string literals not yet supported in CPS transform"

        | Var name ->
            // Use current binding for the variable
            k (LC.Var (currentName name)) mutState

        | Let([name], value, body) ->
            // Single-value let binding
            tr value (fun v st ->
                LC.LetVal(name, v, transformWithCtrlAndMut fresh ctrl st body k))

        | Let(names, value, body) when names.Length > 1 ->
            // Multi-value let binding (WASM style) - for now treat as error
            failwith "Multi-value let bindings not yet supported in CPS transform"

        | Let([], value, body) ->
            // No bindings - just sequence
            tr value (fun _ st -> transformWithCtrlAndMut fresh ctrl st body k)

        | Set(name, value) ->
            // Mutation: evaluate value, create new binding, update mutable state
            tr value (fun v st ->
                let newName = fresh.Fresh("mut_" + name)
                let newState = Map.add name newName st
                LC.LetVal(newName, v, k (LC.Var newName) newState))

        | Seq(a, b) ->
            // Sequence: evaluate a, discard result, evaluate b with updated state
            tr a (fun _ st -> transformWithCtrlAndMut fresh ctrl st b k)

        | If(cond, thn, els) ->
            // If: evaluate condition, branch
            tr cond (fun cv st ->
                // Create a join continuation for the result
                // Need to thread mutable state through the join
                let kJoin = fresh.FreshCont()
                let result = fresh.Fresh("r")
                // Collect all possibly-modified vars from both branches
                let thnMods = modifiedVars thn |> Set.toList
                let elsMods = modifiedVars els |> Set.toList
                let allMods = (Set.union (Set.ofList thnMods) (Set.ofList elsMods)) |> Set.toList
                // Join params: result + all modified vars
                let joinParams = result :: (allMods |> List.map (fun v -> fresh.Fresh("join_" + v)))
                let joinParamMap = List.zip allMods (List.tail joinParams) |> Map.ofList
                // After join, update mutState with join param names
                let postJoinState = allMods |> List.fold (fun acc v -> Map.add v (Map.find v joinParamMap) acc) st
                LC.LetCont(kJoin, joinParams,
                    k (LC.Var result) postJoinState,
                    LC.If(cv,
                        transformWithCtrlAndMut fresh ctrl st thn (fun tv thnSt ->
                            let args = tv :: (allMods |> List.map (fun v ->
                                LC.Var (match Map.tryFind v thnSt with Some n -> n | None -> v)))
                            LC.AppCont(kJoin, args)),
                        transformWithCtrlAndMut fresh ctrl st els (fun ev elsSt ->
                            let args = ev :: (allMods |> List.map (fun v ->
                                LC.Var (match Map.tryFind v elsSt with Some n -> n | None -> v)))
                            LC.AppCont(kJoin, args)))))

        | Op(op, args) ->
            // Primitive operation: evaluate args, apply op
            trArgs args (fun argVals st ->
                let result = fresh.Fresh("r")
                LC.LetPrim(result, LC.POp op, argVals, k (LC.Var result) st))

        | Builtin(name, args) ->
            // Builtin call
            trArgs args (fun argVals st ->
                let result = fresh.Fresh("r")
                LC.LetPrim(result, LC.PBuiltin name, argVals, k (LC.Var result) st))

        | Intrinsic(intr, args) ->
            // Intrinsic
            trArgs args (fun argVals st ->
                let result = fresh.Fresh("r")
                LC.LetPrim(result, LC.PIntrinsic intr, argVals, k (LC.Var result) st))

        | JsOp(jsOp, args) ->
            // JS operation
            trArgs args (fun argVals st ->
                let result = fresh.Fresh("r")
                LC.LetPrim(result, LC.PJsOp jsOp, argVals, k (LC.Var result) st))

        | Load(width, ptr) ->
            tr ptr (fun pv st ->
                let result = fresh.Fresh("r")
                LC.LetLoad(result, width, pv, k (LC.Var result) st))

        | Store(width, ptr, value) ->
            tr ptr (fun pv st1 ->
                transformWithCtrlAndMut fresh ctrl st1 value (fun vv st2 ->
                    LC.Store(width, pv, vv, k vv st2)))

        | Call(func, args) ->
            trArgs args (fun argVals st ->
                let result = fresh.Fresh("r")
                LC.Call(result, func, argVals, k (LC.Var result) st))

        | CallIndirect(addr, args) ->
            tr addr (fun av st1 ->
                transformArgsWithCtrlAndMut fresh ctrl st1 args (fun argVals st2 ->
                    let result = fresh.Fresh("r")
                    LC.CallIndirect(result, av, argVals, k (LC.Var result) st2)))

        | Return([value]) ->
            // Single-value return
            tr value (fun v _ -> LC.Halt v)

        | Return([]) ->
            // Unit return
            let v = fresh.Fresh("v")
            LC.LetVal(v, LC.Const 0L, LC.Halt(LC.Var v))

        | Return(values) ->
            // Multi-value return - for now just return first
            tr (List.head values) (fun v _ -> LC.Halt v)

        | JsPropGet(obj, prop) ->
            tr obj (fun ov st ->
                let result = fresh.Fresh("r")
                LC.LetJsPropGet(result, ov, prop, k (LC.Var result) st))

        | JsPropSet(obj, prop, value) ->
            tr obj (fun ov st1 ->
                transformWithCtrlAndMut fresh ctrl st1 value (fun vv st2 ->
                    LC.JsPropSet(ov, prop, vv, k vv st2)))

        | JsPropGetDyn(obj, key) ->
            tr obj (fun ov st1 ->
                transformWithCtrlAndMut fresh ctrl st1 key (fun kv st2 ->
                    let result = fresh.Fresh("r")
                    LC.LetJsPropGetDyn(result, ov, kv, k (LC.Var result) st2)))

        | JsPropSetDyn(obj, key, value) ->
            tr obj (fun ov st1 ->
                transformWithCtrlAndMut fresh ctrl st1 key (fun kv st2 ->
                    transformWithCtrlAndMut fresh ctrl st2 value (fun vv st3 ->
                        LC.JsPropSetDyn(ov, kv, vv, k vv st3))))

        | JsArrayGet(arr, idx) ->
            tr arr (fun av st1 ->
                transformWithCtrlAndMut fresh ctrl st1 idx (fun iv st2 ->
                    let result = fresh.Fresh("r")
                    LC.LetJsArrayGet(result, av, iv, k (LC.Var result) st2)))

        | JsArraySet(arr, idx, value) ->
            tr arr (fun av st1 ->
                transformWithCtrlAndMut fresh ctrl st1 idx (fun iv st2 ->
                    transformWithCtrlAndMut fresh ctrl st2 value (fun vv st3 ->
                        LC.JsArraySet(av, iv, vv, k vv st3))))

        | JsNewArray(elems) ->
            trArgs elems (fun elemVals st ->
                let result = fresh.Fresh("r")
                LC.LetJsNewArray(result, elemVals, k (LC.Var result) st))

        | JsNewObject(props) ->
            let (names, values) = props |> List.unzip
            trArgs values (fun propVals st ->
                let result = fresh.Fresh("r")
                LC.LetJsNewObject(result, List.zip names propVals, k (LC.Var result) st))

        | Block(body) ->
            // Block: create break continuation, push onto control stack
            // Find all variables modified inside the block to thread through
            let mutVars = modifiedVars body |> Set.toList
            let kBreak = fresh.FreshCont()
            let result = fresh.Fresh("r")
            // Create fresh names for break continuation parameters
            let breakParams = mutVars |> List.map (fun v -> fresh.Fresh("blk_" + v))
            let breakParamMap = List.zip mutVars breakParams |> Map.ofList
            let newCtrl = { LoopCont = None; BreakCont = kBreak; MutVars = mutVars } :: ctrl
            // After block, update mutState with break param names
            let postBlockState = mutVars |> List.fold (fun acc v -> Map.add v (Map.find v breakParamMap) acc) mutState
            // Break continuation takes result + all modified variables
            LC.LetCont(kBreak, result :: breakParams,
                k (LC.Var result) postBlockState,
                transformWithCtrlAndMut fresh newCtrl mutState body (fun v finalSt ->
                    // If body completes normally, break with its value and current mutable state
                    let args = v :: (mutVars |> List.map (fun var ->
                        match Map.tryFind var finalSt with
                        | Some name -> LC.Var name
                        | None -> LC.Var (currentName var)))
                    LC.AppCont(kBreak, args)))

        | Loop(body) ->
            // Loop: create loop and break continuations, push onto control stack
            // Find mutable variables in the loop body to thread through
            let mutVars = modifiedVars body |> Set.toList
            let kLoop = fresh.FreshCont()
            let kBreak = fresh.FreshCont()
            let result = fresh.Fresh("r")
            // Create fresh names for loop parameters (used inside loop)
            let loopParams = mutVars |> List.map (fun v -> fresh.Fresh("lp_" + v))
            let paramMap = List.zip mutVars loopParams |> Map.ofList
            // Create fresh names for break continuation parameters (used after loop)
            let breakParams = mutVars |> List.map (fun v -> fresh.Fresh("lb_" + v))
            let breakParamMap = List.zip mutVars breakParams |> Map.ofList
            let newCtrl = { LoopCont = Some kLoop; BreakCont = kBreak; MutVars = mutVars } :: ctrl
            // After loop, update mutState with break param names
            let postLoopState = mutVars |> List.fold (fun acc v -> Map.add v (Map.find v breakParamMap) acc) mutState
            // Break continuation takes result + all modified variables
            LC.LetCont(kBreak, result :: breakParams,
                k (LC.Var result) postLoopState,
                LC.LetCont(kLoop, loopParams,
                    transformWithCtrlAndMut fresh newCtrl paramMap body (fun _ finalSt ->
                        // If body completes normally, loop back with current mutable state
                        let loopArgs = mutVars |> List.map (fun v ->
                            match Map.tryFind v finalSt with
                            | Some name -> LC.Var name
                            | None -> LC.Var (Map.find v paramMap))
                        LC.AppCont(kLoop, loopArgs)),
                    // Initial call with current variable values
                    LC.AppCont(kLoop, mutVars |> List.map (fun v -> LC.Var (currentName v)))))

        | Break(depth, values) ->
            // Look up break continuation at specified depth
            if depth < ctrl.Length then
                let frame = ctrl.[depth]
                let v = if values.IsEmpty then Lit(LInt 0L) else List.head values
                tr v (fun rv _ ->
                    // Pass break value + current mutable state for all tracked variables
                    let args = rv :: (frame.MutVars |> List.map (fun var -> LC.Var (currentName var)))
                    LC.AppCont(frame.BreakCont, args))
            else
                failwithf "Break depth %d exceeds control stack depth %d" depth ctrl.Length

        | Continue(depth) ->
            // Look up loop continuation at specified depth
            if depth < ctrl.Length then
                let frame = ctrl.[depth]
                match frame.LoopCont with
                | Some loopCont ->
                    // Pass current values of all mutable variables for this loop
                    let args = frame.MutVars |> List.map (fun v -> LC.Var (currentName v))
                    LC.AppCont(loopCont, args)
                | None -> failwithf "Continue at depth %d targets a Block, not a Loop" depth
            else
                failwithf "Continue depth %d exceeds control stack depth %d" depth ctrl.Length

        | Lambda(_, _) ->
            failwith "Lambda not yet supported in CPS transform (needs closure conversion)"

        | LetRec(_, _) ->
            failwith "LetRec not yet supported in CPS transform"

        | Throw(tag, payload) ->
            // Throw: evaluate payload, then throw to exception handler
            trArgs payload (fun payloadVals st ->
                LC.Throw("__exn", if payloadVals.IsEmpty then LC.Const 0L else List.head payloadVals))

        | Try(body, catches, catchAll) ->
            // Try: setup exception region, evaluate body
            // For now, we lower to a simple structure that the runtime interprets
            // The body is evaluated with a push of exception handler
            let kJoin = fresh.FreshCont()
            let result = fresh.Fresh "r"

            // Create the join continuation for after try/catch
            LC.LetCont(kJoin, [result],
                k (LC.Var result) mutState,

                // Build catch handlers as nested continuations
                let rec buildCatches catches catchAll bodyExpr =
                    match catches with
                    | [] ->
                        match catchAll with
                        | Some h ->
                            // catch_all handler
                            let kCatchAll = fresh.FreshCont()
                            let exnVal = fresh.Fresh "exn"
                            LC.LetCont(kCatchAll, [exnVal],
                                transformWithCtrlAndMut fresh ctrl mutState h (fun hv st ->
                                    LC.AppCont(kJoin, [hv])),
                                LC.PushCatchFrame(LC.Const 0L, kCatchAll,
                                    bodyExpr,
                                    LC.AppCont(kJoin, [LC.Const 0L])))
                        | None -> bodyExpr
                    | (tag, binds, handler) :: rest ->
                        let kCatch = fresh.FreshCont()
                        let catchParams = if List.isEmpty binds then [fresh.Fresh "exn"] else binds
                        LC.LetCont(kCatch, catchParams,
                            transformWithCtrlAndMut fresh ctrl mutState handler (fun hv st ->
                                LC.AppCont(kJoin, [hv])),
                            buildCatches rest catchAll bodyExpr)

                // Transform the try body
                let bodyTransformed = transformWithCtrlAndMut fresh ctrl mutState body (fun bv st ->
                    LC.AppCont(kJoin, [bv]))

                buildCatches catches catchAll bodyTransformed)

        | Rethrow(depth) ->
            // Rethrow: propagate exception to outer handler
            LC.ThrowWithUnwind(LC.Const 0L, LC.Const 0L)

        // JS-specific constructs
        | JsCall(func, thisArg, args) ->
            tr thisArg (fun tv st1 ->
                transformArgsWithCtrlAndMut fresh ctrl st1 args (fun avs st2 ->
                    let result = fresh.Fresh("r")
                    LC.JsCall(result, func, tv, avs, k (LC.Var result) st2)))

        | JsCallIndirect(addr, thisArg, args) ->
            tr addr (fun addrV st1 ->
                transformWithCtrlAndMut fresh ctrl st1 thisArg (fun tv st2 ->
                    transformArgsWithCtrlAndMut fresh ctrl st2 args (fun avs st3 ->
                        let result = fresh.Fresh("r")
                        LC.JsCallIndirect(result, addrV, tv, avs, k (LC.Var result) st3))))

        | This ->
            let result = fresh.Fresh("this")
            LC.LetThis(result, k (LC.Var result) mutState)

        | FuncAddr(name) ->
            let result = fresh.Fresh("addr")
            LC.LetFuncAddr(result, name, k (LC.Var result) mutState)

        | ICGet(obj, propHash, icDataAddr) ->
            tr obj (fun ov st ->
                let result = fresh.Fresh("r")
                LC.LetICGet(result, ov, propHash, icDataAddr, k (LC.Var result) st))

        | Await(promise) ->
            // Transform await to LetAwait node
            // This suspends at await point and resumes when promise resolves
            tr promise (fun pv st ->
                let result = fresh.Fresh("awaited")
                LC.LetAwait(result, pv, k (LC.Var result) st))

    /// Transform a list of arguments left-to-right (with control stack and mutable state)
    and transformArgsWithCtrlAndMut (fresh: FreshGen) (ctrl: CtrlFrame list) (mutState: Map<string, string>) (args: Expr list) (k: LC.Value list -> Map<string, string> -> LC.Expr) : LC.Expr =
        match args with
        | [] -> k [] mutState
        | arg :: rest ->
            transformWithCtrlAndMut fresh ctrl mutState arg (fun v st ->
                transformArgsWithCtrlAndMut fresh ctrl st rest (fun vs st2 -> k (v :: vs) st2))

    /// Transform HighLang.Expr to LinearCps.Expr (entry point)
    /// Uses the mutable-state-tracking version internally
    let rec transformWithCtrl (fresh: FreshGen) (ctrl: CtrlFrame list) (expr: Expr) (k: LC.Value -> LC.Expr) : LC.Expr =
        transformWithCtrlAndMut fresh ctrl Map.empty expr (fun v _ -> k v)

    /// Transform a list of arguments left-to-right (with control stack)
    and transformArgsWithCtrl (fresh: FreshGen) (ctrl: CtrlFrame list) (args: Expr list) (k: LC.Value list -> LC.Expr) : LC.Expr =
        transformArgsWithCtrlAndMut fresh ctrl Map.empty args (fun vs _ -> k vs)

    /// Legacy transform wrapper (starts with empty control stack)
    and transform (fresh: FreshGen) (expr: Expr) (k: LC.Value -> LC.Expr) : LC.Expr =
        transformWithCtrl fresh [] expr k

    /// Legacy transformArgs wrapper (starts with empty control stack)
    and transformArgs (fresh: FreshGen) (args: Expr list) (k: LC.Value list -> LC.Expr) : LC.Expr =
        transformArgsWithCtrl fresh [] args k

/// Transform a HighLang expression to LinearCps
let transform (expr: Expr) : LC.Expr =
    let fresh = CPS.FreshGen()
    CPS.transform fresh expr (fun v -> LC.Halt v)

/// Transform a HighLang module to LinearCps program
let transformProgram (m: Module) : LC.Program =
    let fresh = CPS.FreshGen()
    let transformedFuncs =
        m.Functions |> List.map (fun f ->
            { LC.FunDef.Name = f.Name
              LC.FunDef.Params = f.Params
              LC.FunDef.Body = CPS.transform fresh f.Body (fun v -> LC.Halt v) })
    { LC.Program.Functions = transformedFuncs
      LC.Program.Main = CPS.transform fresh m.Main (fun v -> LC.Halt v) }
