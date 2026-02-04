/// ANF (A-Normal Form) Conversion
/// Pass 1 of the CPS pipeline
///
/// After ANF:
/// - Operands of all operations are Values (Var | Lit)
/// - Evaluation order is explicit
/// - No nested Set inside expressions
/// - Multi-values flow explicitly
/// - Control constructs remain expression-valued
module Js.IR.ANF

open Js.IR.Types

// ============================================================================
// ANF IR - values are atomic, operations are let-bound
// ============================================================================

/// Atomic values (can appear as operands)
type Value =
    | VVar of string
    | VInt of int64
    | VFloat of float
    | VBool of bool
    | VString of string
    | VNull
    | VUndefined

/// ANF expressions
type AExpr =
    // Values
    | AVal of Value

    // Let binding: let names = rhs in body
    // rhs must be an AComplex (not nested AExpr)
    | ALet of names: string list * rhs: AComplex * body: AExpr

    // Sequence (effect then expression)
    | ASeq of AComplex * AExpr

    // Control flow (remain expression-valued)
    | AIf of cond: Value * thn: AExpr * els: AExpr
    | ABlock of body: AExpr
    | ALoop of body: AExpr

    // Terminators
    | ABreak of depth: int * values: Value list
    | AContinue of depth: int
    | AReturn of values: Value list

    // Exceptions
    | AThrow of tag: int * payload: Value list
    | ATry of body: AExpr
           * catches: (int * string list * AExpr) list
           * catchAll: AExpr option
    | ARethrow of depth: int

/// Complex expressions (can only appear as rhs of let)
and AComplex =
    // Simple value (identity - just returns the value)
    | CVal of Value

    // Assignment (returns unit, mutates variable)
    | CSet of name: string * value: Value

    // Operations
    | COp of Op * Value list
    | CJsOp of JsOp * Value list
    | CLoad of Width * Value
    | CStore of Width * ptr: Value * value: Value

    // Calls
    | CCall of func: string * args: Value list
    | CCallIndirect of addr: Value * args: Value list
    | CBuiltin of name: string * args: Value list
    | CIntrinsic of Intrinsic * args: Value list

    // JS structural
    | CJsPropGet of obj: Value * prop: string
    | CJsPropSet of obj: Value * prop: string * value: Value
    | CJsPropGetDyn of obj: Value * key: Value
    | CJsPropSetDyn of obj: Value * key: Value * value: Value
    | CJsArrayGet of arr: Value * idx: Value
    | CJsArraySet of arr: Value * idx: Value * value: Value
    | CJsNewArray of Value list
    | CJsNewObject of (string * Value) list

    // JS calls
    | CJsCall of func: string * thisArg: Value * args: Value list
    | CJsCallIndirect of addr: Value * thisArg: Value * args: Value list
    | CThis
    | CFuncAddr of string
    | CICGet of obj: Value * propHash: int64 * icDataAddr: int64

    // Lambda (before closure conversion)
    | CLambda of params: string list * body: AExpr

    // Closure operations (after closure conversion)
    | CAllocBox of initial: Value
    | CLoadBox of box: Value
    | CStoreBox of box: Value * value: Value
    | CMakeClosure of funcName: string * captures: Value list
    | CEnvGet of slot: int
    | CClosureCall of closure: Value * args: Value list

    // Async/await
    | CAwait of promise: Value * asyncPromise: string   // await promise; asyncPromise is the async function's own promise

    // Loop as effect (for sequencing loops followed by expressions)
    | CLoopEffect of body: AExpr

/// Function definition
type AFunDef = {
    Name: string
    Params: string list
    EnvLayout: string list      // Captured variable names (empty before closure conversion)
    BoxedParams: Set<string>    // Which params are boxed (empty before closure conversion)
    ResultCount: int
    Body: AExpr
}

/// Module
type AModule = {
    Functions: AFunDef list
    Main: AExpr
}

// ============================================================================
// Closure Conversion (integrated into ANF pass)
// ============================================================================

/// Variable classification for boxing decision
type VarInfo = {
    Captured: bool
    Mutated: bool
    Escaped: bool
}

let needsBox (info: VarInfo) : bool =
    (info.Captured && info.Mutated) || info.Escaped

/// Find free variables in an ANF expression
let rec freeVarsExpr (bound: Set<string>) (e: AExpr) : Set<string> =
    match e with
    | AVal v -> freeVarsValue bound v
    | ALet(names, rhs, body) ->
        let rhsFv = freeVarsComplex bound rhs
        let bound' = Set.union bound (Set.ofList names)
        Set.union rhsFv (freeVarsExpr bound' body)
    | ASeq(eff, body) ->
        Set.union (freeVarsComplex bound eff) (freeVarsExpr bound body)
    | AIf(c, t, e) ->
        Set.unionMany [freeVarsValue bound c; freeVarsExpr bound t; freeVarsExpr bound e]
    | ABlock(body) -> freeVarsExpr bound body
    | ALoop(body) -> freeVarsExpr bound body
    | ABreak(_, vs) -> vs |> List.map (freeVarsValue bound) |> Set.unionMany
    | AContinue _ -> Set.empty
    | AReturn(vs) -> vs |> List.map (freeVarsValue bound) |> Set.unionMany
    | AThrow(_, payload) -> payload |> List.map (freeVarsValue bound) |> Set.unionMany
    | ATry(body, catches, catchAll) ->
        let bodyFv = freeVarsExpr bound body
        let catchFvs = catches |> List.map (fun (_, binds, h) ->
            let bound' = Set.union bound (Set.ofList binds)
            freeVarsExpr bound' h)
        let catchAllFv = catchAll |> Option.map (freeVarsExpr bound) |> Option.defaultValue Set.empty
        Set.unionMany (bodyFv :: catchAllFv :: catchFvs)
    | ARethrow _ -> Set.empty

and freeVarsValue (bound: Set<string>) (v: Value) : Set<string> =
    match v with
    | VVar x -> if Set.contains x bound then Set.empty else Set.singleton x
    | _ -> Set.empty

and freeVarsComplex (bound: Set<string>) (c: AComplex) : Set<string> =
    match c with
    | CVal v -> freeVarsValue bound v
    | CSet(name, v) ->
        let vFv = freeVarsValue bound v
        if Set.contains name bound then vFv else Set.add name vFv
    | COp(_, args) | CJsOp(_, args) | CCall(_, args) | CBuiltin(_, args) | CIntrinsic(_, args) ->
        args |> List.map (freeVarsValue bound) |> Set.unionMany
    | CCallIndirect(addr, args) ->
        Set.union (freeVarsValue bound addr) (args |> List.map (freeVarsValue bound) |> Set.unionMany)
    | CLoad(_, ptr) -> freeVarsValue bound ptr
    | CStore(_, ptr, v) -> Set.union (freeVarsValue bound ptr) (freeVarsValue bound v)
    | CJsPropGet(obj, _) -> freeVarsValue bound obj
    | CJsPropSet(obj, _, v) -> Set.union (freeVarsValue bound obj) (freeVarsValue bound v)
    | CJsPropGetDyn(obj, key) -> Set.union (freeVarsValue bound obj) (freeVarsValue bound key)
    | CJsPropSetDyn(obj, key, v) -> Set.unionMany [freeVarsValue bound obj; freeVarsValue bound key; freeVarsValue bound v]
    | CJsArrayGet(arr, idx) -> Set.union (freeVarsValue bound arr) (freeVarsValue bound idx)
    | CJsArraySet(arr, idx, v) -> Set.unionMany [freeVarsValue bound arr; freeVarsValue bound idx; freeVarsValue bound v]
    | CJsNewArray(elems) -> elems |> List.map (freeVarsValue bound) |> Set.unionMany
    | CJsNewObject(props) -> props |> List.map (snd >> freeVarsValue bound) |> Set.unionMany
    | CJsCall(_, thisArg, args) ->
        Set.union (freeVarsValue bound thisArg) (args |> List.map (freeVarsValue bound) |> Set.unionMany)
    | CJsCallIndirect(addr, thisArg, args) ->
        Set.unionMany [freeVarsValue bound addr; freeVarsValue bound thisArg; args |> List.map (freeVarsValue bound) |> Set.unionMany]
    | CThis -> Set.empty
    | CFuncAddr _ -> Set.empty
    | CICGet(obj, _, _) -> freeVarsValue bound obj
    | CLambda(pars, body) ->
        let bound' = Set.union bound (Set.ofList pars)
        freeVarsExpr bound' body
    | CAllocBox(v) -> freeVarsValue bound v
    | CLoadBox(b) -> freeVarsValue bound b
    | CStoreBox(b, v) -> Set.union (freeVarsValue bound b) (freeVarsValue bound v)
    | CMakeClosure(_, caps) -> caps |> List.map (freeVarsValue bound) |> Set.unionMany
    | CEnvGet _ -> Set.empty
    | CClosureCall(clo, args) ->
        Set.union (freeVarsValue bound clo) (args |> List.map (freeVarsValue bound) |> Set.unionMany)
    | CAwait(promise, _) -> freeVarsValue bound promise
    | CLoopEffect(body) -> freeVarsExpr bound body

/// Find mutated variables
let rec mutatedVarsExpr (e: AExpr) : Set<string> =
    match e with
    | AVal _ -> Set.empty
    | ALet(_, rhs, body) -> Set.union (mutatedVarsComplex rhs) (mutatedVarsExpr body)
    | ASeq(eff, body) -> Set.union (mutatedVarsComplex eff) (mutatedVarsExpr body)
    | AIf(_, t, e) -> Set.union (mutatedVarsExpr t) (mutatedVarsExpr e)
    | ABlock(body) -> mutatedVarsExpr body
    | ALoop(body) -> mutatedVarsExpr body
    | ABreak _ | AContinue _ | AReturn _ | AThrow _ | ARethrow _ -> Set.empty
    | ATry(body, catches, catchAll) ->
        Set.unionMany [
            mutatedVarsExpr body
            catches |> List.map (fun (_, _, h) -> mutatedVarsExpr h) |> Set.unionMany
            catchAll |> Option.map mutatedVarsExpr |> Option.defaultValue Set.empty
        ]

and mutatedVarsComplex (c: AComplex) : Set<string> =
    match c with
    | CSet(name, _) -> Set.singleton name
    | CLambda(_, body) -> mutatedVarsExpr body
    | CLoopEffect(body) -> mutatedVarsExpr body
    | CAwait _ -> Set.empty
    | _ -> Set.empty

// ============================================================================
// Fresh name generator
// ============================================================================

type FreshGen() =
    let mutable counter = 0
    member _.Fresh(prefix: string) =
        counter <- counter + 1
        sprintf "%s_%d" prefix counter

// ============================================================================
// ANF Conversion from HighLang
// ============================================================================

module HL = Js.IR.HighLang

/// Convert HighLang.Expr to ANF
/// k: continuation that receives atomic values
let rec anf (fresh: FreshGen) (e: HL.Expr) (k: Value list -> AExpr) : AExpr =
    match e with
    // Values - already atomic
    | HL.Lit(HL.LInt n) -> k [VInt n]
    | HL.Lit(HL.LFloat f) -> k [VFloat f]
    | HL.Lit(HL.LBool b) -> k [VBool b]
    | HL.Lit(HL.LString s) -> k [VString s]
    | HL.Lit(HL.LNull) -> k [VNull]
    | HL.Lit(HL.LUndefined) -> k [VUndefined]
    | HL.Var x -> k [VVar x]

    // Let binding
    | HL.Let(names, rhs, body) ->
        // Always use anfComplex2 which preserves the original names
        anfComplex2 fresh rhs (fun c ->
            ALet(names, c, anf fresh body k))

    // Set (mutation)
    | HL.Set(name, rhs) ->
        anf fresh rhs (fun [v] ->
            let t = fresh.Fresh "t"
            ALet([t], CSet(name, v), k [VVar name]))

    // Sequence
    | HL.Seq(e1, e2) ->
        // Special case: Loop in sequence
        // Loop body always ends with terminators (Break/Continue) that don't call the continuation
        // So we need to explicitly sequence using CLoopEffect
        match e1, e2 with
        | HL.Loop(loopBody), _ ->
            // Loop is first in sequence: loop_effect { loop }; e2
            let loopBodyANF = anf fresh loopBody (fun _ -> AVal VUndefined)
            ASeq(CLoopEffect(ALoop loopBodyANF), anf fresh e2 k)
        | _, HL.Loop(loopBody) ->
            // Loop is second in sequence: e1; loop_effect { loop }; k
            anf fresh e1 (fun _ ->
                let loopBodyANF = anf fresh loopBody (fun _ -> AVal VUndefined)
                ASeq(CLoopEffect(ALoop loopBodyANF), k [VUndefined]))
        | _ ->
            anf fresh e1 (fun _ -> anf fresh e2 k)

    // If (expression-valued)
    | HL.If(cond, thn, els) ->
        anfValue fresh cond (fun cv ->
            AIf(cv, anf fresh thn k, anf fresh els k))

    // Block
    | HL.Block(body) ->
        ABlock(anf fresh body k)

    // Loop
    | HL.Loop(body) ->
        ALoop(anf fresh body k)

    // Break
    | HL.Break(d, vs) ->
        anfValues fresh vs (fun vals -> ABreak(d, vals))

    // Continue
    | HL.Continue(d) ->
        AContinue(d)

    // Return
    | HL.Return(vs) ->
        anfValues fresh vs (fun vals -> AReturn(vals))

    // Operations
    | HL.Op(op, args) ->
        anfValues fresh args (fun argVals ->
            let t = fresh.Fresh "r"
            ALet([t], COp(op, argVals), k [VVar t]))

    | HL.JsOp(op, args) ->
        anfValues fresh args (fun argVals ->
            let t = fresh.Fresh "r"
            ALet([t], CJsOp(op, argVals), k [VVar t]))

    | HL.Load(w, ptr) ->
        anfValue fresh ptr (fun pv ->
            let t = fresh.Fresh "r"
            ALet([t], CLoad(w, pv), k [VVar t]))

    | HL.Store(w, ptr, value) ->
        // Store is an effect - it doesn't produce a meaningful result
        // Pass 0L as the "result" since store doesn't return anything useful
        anfValue fresh ptr (fun pv ->
            anfValue fresh value (fun vv ->
                ALet([], CStore(w, pv, vv), k [VInt 0L])))

    // Calls
    | HL.Call(func, args) ->
        anfValues fresh args (fun argVals ->
            let t = fresh.Fresh "r"
            ALet([t], CCall(func, argVals), k [VVar t]))

    | HL.CallIndirect(addr, args) ->
        anfValue fresh addr (fun av ->
            anfValues fresh args (fun argVals ->
                let t = fresh.Fresh "r"
                ALet([t], CCallIndirect(av, argVals), k [VVar t])))

    | HL.Builtin(name, args) ->
        anfValues fresh args (fun argVals ->
            let t = fresh.Fresh "r"
            ALet([t], CBuiltin(name, argVals), k [VVar t]))

    | HL.Intrinsic(intr, args) ->
        anfValues fresh args (fun argVals ->
            let t = fresh.Fresh "r"
            ALet([t], CIntrinsic(intr, argVals), k [VVar t]))

    // JS structural
    | HL.JsPropGet(obj, prop) ->
        anfValue fresh obj (fun ov ->
            let t = fresh.Fresh "r"
            ALet([t], CJsPropGet(ov, prop), k [VVar t]))

    | HL.JsPropSet(obj, prop, value) ->
        anfValue fresh obj (fun ov ->
            anfValue fresh value (fun vv ->
                let t = fresh.Fresh "r"
                ALet([t], CJsPropSet(ov, prop, vv), k [VVar t])))

    | HL.JsPropGetDyn(obj, key) ->
        anfValue fresh obj (fun ov ->
            anfValue fresh key (fun kv ->
                let t = fresh.Fresh "r"
                ALet([t], CJsPropGetDyn(ov, kv), k [VVar t])))

    | HL.JsPropSetDyn(obj, key, value) ->
        anfValue fresh obj (fun ov ->
            anfValue fresh key (fun kv ->
                anfValue fresh value (fun vv ->
                    let t = fresh.Fresh "r"
                    ALet([t], CJsPropSetDyn(ov, kv, vv), k [VVar t]))))

    | HL.JsArrayGet(arr, idx) ->
        anfValue fresh arr (fun av ->
            anfValue fresh idx (fun iv ->
                let t = fresh.Fresh "r"
                ALet([t], CJsArrayGet(av, iv), k [VVar t])))

    | HL.JsArraySet(arr, idx, value) ->
        anfValue fresh arr (fun av ->
            anfValue fresh idx (fun iv ->
                anfValue fresh value (fun vv ->
                    let t = fresh.Fresh "r"
                    ALet([t], CJsArraySet(av, iv, vv), k [VVar t]))))

    | HL.JsNewArray(elems) ->
        anfValues fresh elems (fun elemVals ->
            let t = fresh.Fresh "r"
            ALet([t], CJsNewArray(elemVals), k [VVar t]))

    | HL.JsNewObject(props) ->
        let (names, values) = props |> List.unzip
        anfValues fresh values (fun propVals ->
            let t = fresh.Fresh "r"
            ALet([t], CJsNewObject(List.zip names propVals), k [VVar t]))

    // JS calls
    | HL.JsCall(func, thisArg, args) ->
        anfValue fresh thisArg (fun tv ->
            anfValues fresh args (fun avs ->
                let t = fresh.Fresh "r"
                ALet([t], CJsCall(func, tv, avs), k [VVar t])))

    | HL.JsCallIndirect(addr, thisArg, args) ->
        anfValue fresh addr (fun addrV ->
            anfValue fresh thisArg (fun tv ->
                anfValues fresh args (fun avs ->
                    let t = fresh.Fresh "r"
                    ALet([t], CJsCallIndirect(addrV, tv, avs), k [VVar t]))))

    | HL.This ->
        let t = fresh.Fresh "this"
        ALet([t], CThis, k [VVar t])

    | HL.FuncAddr(name) ->
        let t = fresh.Fresh "addr"
        ALet([t], CFuncAddr(name), k [VVar t])

    | HL.ICGet(obj, propHash, icDataAddr) ->
        anfValue fresh obj (fun ov ->
            let t = fresh.Fresh "r"
            ALet([t], CICGet(ov, propHash, icDataAddr), k [VVar t]))

    // Exceptions
    | HL.Throw(tag, payload) ->
        anfValues fresh payload (fun vals -> AThrow(tag, vals))

    | HL.Try(body, catches, catchAll) ->
        ATry(
            anf fresh body k,
            catches |> List.map (fun (tag, binds, h) -> (tag, binds, anf fresh h k)),
            catchAll |> Option.map (fun h -> anf fresh h k))

    | HL.Rethrow(d) ->
        ARethrow(d)

    // Lambda (kept as-is for closure conversion)
    | HL.Lambda(params, body) ->
        let t = fresh.Fresh "fn"
        ALet([t], CLambda(params, anf fresh body (fun vs -> AVal(List.head vs))), k [VVar t])

    | HL.LetRec(bindings, body) ->
        // LetRec needs special handling - for now just fail
        failwith "LetRec not yet supported in ANF"

    // Async/await
    | HL.Await(promise, asyncPromise) ->
        anfValue fresh promise (fun pv ->
            let t = fresh.Fresh "awaited"
            ALet([t], CAwait(pv, asyncPromise), k [VVar t]))

/// Convert single expression to a single Value
and anfValue (fresh: FreshGen) (e: HL.Expr) (k: Value -> AExpr) : AExpr =
    anf fresh e (fun vs ->
        match vs with
        | [v] -> k v
        | _ -> failwith "Expected single value")

/// Convert multiple expressions to Values (left-to-right)
and anfValues (fresh: FreshGen) (es: HL.Expr list) (k: Value list -> AExpr) : AExpr =
    match es with
    | [] -> k []
    | e :: rest ->
        anfValue fresh e (fun v ->
            anfValues fresh rest (fun vs -> k (v :: vs)))

/// Convert an expression to AComplex (for rhs of let)
and anfComplex (fresh: FreshGen) (e: HL.Expr) : AComplex =
    match e with
    | HL.Var x -> CVal(VVar x)
    | HL.Lit(HL.LInt n) -> CVal(VInt n)
    | HL.Lit(HL.LFloat f) -> CVal(VFloat f)
    | HL.Lit(HL.LBool b) -> CVal(VBool b)
    | HL.Lit(HL.LString s) -> CVal(VString s)
    | HL.Lit(HL.LNull) -> CVal VNull
    | HL.Lit(HL.LUndefined) -> CVal VUndefined
    | HL.Op(op, args) ->
        let argVals = args |> List.map (fun a -> exprToValue a)
        COp(op, argVals)
    | HL.Call(func, args) ->
        let argVals = args |> List.map exprToValue
        CCall(func, argVals)
    | _ -> failwithf "Cannot convert to AComplex: %A" e

/// Alternative: convert with continuation
and anfComplex2 (fresh: FreshGen) (e: HL.Expr) (k: AComplex -> AExpr) : AExpr =
    match e with
    // Simple values - don't wrap in calls
    | HL.Var x -> k (CVal(VVar x))
    | HL.Lit(HL.LInt n) -> k (CVal(VInt n))
    | HL.Lit(HL.LFloat f) -> k (CVal(VFloat f))
    | HL.Lit(HL.LBool b) -> k (CVal(VBool b))
    | HL.Lit(HL.LString s) -> k (CVal(VString s))
    | HL.Lit(HL.LNull) -> k (CVal VNull)
    | HL.Lit(HL.LUndefined) -> k (CVal VUndefined)
    // Operations
    | HL.Op(op, args) ->
        anfValues fresh args (fun argVals -> k (COp(op, argVals)))
    | HL.Call(func, args) ->
        anfValues fresh args (fun argVals -> k (CCall(func, argVals)))
    | HL.Builtin(name, args) ->
        anfValues fresh args (fun argVals -> k (CBuiltin(name, argVals)))
    | HL.Lambda(params, body) ->
        k (CLambda(params, anf fresh body (fun vs -> AVal(List.head vs))))
    | _ ->
        // For other expressions, normalize and wrap in CVal
        anf fresh e (fun [v] -> k (CVal v))

/// Try to extract a Value from a simple HL.Expr
and exprToValue (e: HL.Expr) : Value =
    match e with
    | HL.Var x -> VVar x
    | HL.Lit(HL.LInt n) -> VInt n
    | HL.Lit(HL.LFloat f) -> VFloat f
    | HL.Lit(HL.LBool b) -> VBool b
    | HL.Lit(HL.LString s) -> VString s
    | HL.Lit(HL.LNull) -> VNull
    | HL.Lit(HL.LUndefined) -> VUndefined
    | _ -> failwithf "Cannot convert to Value: %A" e

/// Rebuild a simple HL.Expr from a Value (for let rhs)
and rebuildExprFromValue (v: Value) : HL.Expr =
    match v with
    | VVar x -> HL.Var x
    | VInt n -> HL.Lit(HL.LInt n)
    | VFloat f -> HL.Lit(HL.LFloat f)
    | VBool b -> HL.Lit(HL.LBool b)
    | VString s -> HL.Lit(HL.LString s)
    | VNull -> HL.Lit(HL.LNull)
    | VUndefined -> HL.Lit(HL.LUndefined)

// ============================================================================
// Entry points
// ============================================================================

/// Convert a HighLang expression to ANF
let anfExpr (e: HL.Expr) : AExpr =
    let fresh = FreshGen()
    anf fresh e (fun vs -> AVal(List.head vs))

/// Convert a HighLang module to ANF
let anfModule (m: HL.Module) : AModule =
    let fresh = FreshGen()
    {
        Functions = m.Functions |> List.map (fun f ->
            { Name = f.Name
              Params = f.Params
              EnvLayout = []
              BoxedParams = Set.empty
              ResultCount = f.ResultCount
              Body = anf fresh f.Body (fun vs -> AVal(List.head vs)) })
        Main = anf fresh m.Main (fun vs -> AVal(List.head vs))
    }

// ============================================================================
// Pretty printer
// ============================================================================

let rec prettyValue (v: Value) : string =
    match v with
    | VVar x -> x
    | VInt n -> string n
    | VFloat f -> sprintf "%f" f
    | VBool b -> if b then "true" else "false"
    | VString s -> sprintf "\"%s\"" s
    | VNull -> "null"
    | VUndefined -> "undefined"

let rec prettyComplex (c: AComplex) : string =
    match c with
    | CVal v -> prettyValue v
    | CSet(name, v) -> sprintf "%s := %s" name (prettyValue v)
    | COp(op, args) -> sprintf "%A(%s)" op (args |> List.map prettyValue |> String.concat ", ")
    | CJsOp(op, args) -> sprintf "%A(%s)" op (args |> List.map prettyValue |> String.concat ", ")
    | CLoad(w, ptr) -> sprintf "load%A(%s)" w (prettyValue ptr)
    | CStore(w, ptr, v) -> sprintf "store%A(%s, %s)" w (prettyValue ptr) (prettyValue v)
    | CCall(f, args) -> sprintf "%s(%s)" f (args |> List.map prettyValue |> String.concat ", ")
    | CCallIndirect(addr, args) -> sprintf "call_indirect(%s)(%s)" (prettyValue addr) (args |> List.map prettyValue |> String.concat ", ")
    | CBuiltin(name, args) -> sprintf "@%s(%s)" name (args |> List.map prettyValue |> String.concat ", ")
    | CIntrinsic(intr, args) -> sprintf "%%%A(%s)" intr (args |> List.map prettyValue |> String.concat ", ")
    | CJsPropGet(obj, prop) -> sprintf "%s.%s" (prettyValue obj) prop
    | CJsPropSet(obj, prop, v) -> sprintf "%s.%s = %s" (prettyValue obj) prop (prettyValue v)
    | CJsPropGetDyn(obj, key) -> sprintf "%s[%s]" (prettyValue obj) (prettyValue key)
    | CJsPropSetDyn(obj, key, v) -> sprintf "%s[%s] = %s" (prettyValue obj) (prettyValue key) (prettyValue v)
    | CJsArrayGet(arr, idx) -> sprintf "%s[%s]" (prettyValue arr) (prettyValue idx)
    | CJsArraySet(arr, idx, v) -> sprintf "%s[%s] = %s" (prettyValue arr) (prettyValue idx) (prettyValue v)
    | CJsNewArray(elems) -> sprintf "[%s]" (elems |> List.map prettyValue |> String.concat ", ")
    | CJsNewObject(props) -> sprintf "{ %s }" (props |> List.map (fun (k, v) -> sprintf "%s: %s" k (prettyValue v)) |> String.concat ", ")
    | CJsCall(f, thisArg, args) -> sprintf "js_call %s(%s)(%s)" f (prettyValue thisArg) (args |> List.map prettyValue |> String.concat ", ")
    | CJsCallIndirect(addr, thisArg, args) -> sprintf "js_call_indirect(%s)(%s)(%s)" (prettyValue addr) (prettyValue thisArg) (args |> List.map prettyValue |> String.concat ", ")
    | CThis -> "this"
    | CFuncAddr(name) -> sprintf "&%s" name
    | CICGet(obj, h, ic) -> sprintf "ic_get(%s, 0x%X, 0x%X)" (prettyValue obj) h ic
    | CLambda(pars, body) -> sprintf "fun(%s) -> %s" (String.concat ", " pars) (prettyExpr body)
    | CAllocBox(v) -> sprintf "alloc_box(%s)" (prettyValue v)
    | CLoadBox(b) -> sprintf "load_box(%s)" (prettyValue b)
    | CStoreBox(b, v) -> sprintf "store_box(%s, %s)" (prettyValue b) (prettyValue v)
    | CMakeClosure(f, caps) -> sprintf "make_closure(%s, [%s])" f (caps |> List.map prettyValue |> String.concat ", ")
    | CEnvGet(slot) -> sprintf "env_get(%d)" slot
    | CClosureCall(clo, args) -> sprintf "closure_call(%s, [%s])" (prettyValue clo) (args |> List.map prettyValue |> String.concat ", ")
    | CAwait(promise, asyncPromise) -> sprintf "await(%s, %s)" (prettyValue promise) asyncPromise
    | CLoopEffect(body) -> sprintf "loop_effect {\n  %s\n}" (prettyExpr body |> fun s -> s.Replace("\n", "\n  "))

and prettyExpr (e: AExpr) : string =
    let indent s = s |> String.collect (fun c -> if c = '\n' then "\n  " else string c)
    match e with
    | AVal v -> prettyValue v
    | ALet(names, rhs, body) ->
        sprintf "let %s = %s in\n%s" (String.concat ", " names) (prettyComplex rhs) (prettyExpr body)
    | ASeq(eff, body) ->
        sprintf "%s;\n%s" (prettyComplex eff) (prettyExpr body)
    | AIf(c, t, e) ->
        sprintf "if %s then\n  %s\nelse\n  %s" (prettyValue c) (indent (prettyExpr t)) (indent (prettyExpr e))
    | ABlock(body) ->
        sprintf "block {\n  %s\n}" (indent (prettyExpr body))
    | ALoop(body) ->
        sprintf "loop {\n  %s\n}" (indent (prettyExpr body))
    | ABreak(d, vs) ->
        sprintf "break %d (%s)" d (vs |> List.map prettyValue |> String.concat ", ")
    | AContinue(d) ->
        sprintf "continue %d" d
    | AReturn(vs) ->
        sprintf "return (%s)" (vs |> List.map prettyValue |> String.concat ", ")
    | AThrow(tag, payload) ->
        sprintf "throw #%d (%s)" tag (payload |> List.map prettyValue |> String.concat ", ")
    | ATry(body, catches, catchAll) ->
        let catchStr = catches |> List.map (fun (tag, binds, h) ->
            sprintf "catch #%d (%s) -> %s" tag (String.concat ", " binds) (prettyExpr h))
        let catchAllStr = catchAll |> Option.map (fun h -> sprintf "catch_all -> %s" (prettyExpr h)) |> Option.defaultValue ""
        sprintf "try {\n  %s\n} %s %s" (indent (prettyExpr body)) (String.concat " " catchStr) catchAllStr
    | ARethrow(d) ->
        sprintf "rethrow %d" d
