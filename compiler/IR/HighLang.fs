/// HighLang - Expression-oriented high-level IR
/// Unified IR for F# quotations, JavaScript, and WASM
/// Supports multi-value returns, WASM-style exceptions, multi-level break/continue
module Js.IR.HighLang

open Js.IR.Types
open Js.IR.Ident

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
    | Var of Ident

    // Bindings
    | Let of names:Ident list * value:Expr * body:Expr   // multi-value binding
    | Set of name:Ident * value:Expr                      // mutation, returns assigned value
    | LetRec of bindings:(Ident * Ident list * Ident option * Expr) list * body:Expr  // mutual recursion (name, params, rest, body)
    | Lambda of params:Ident list * rest:Ident option * body:Expr

    // Sequence (binary)
    | Seq of Expr * Expr

    // Control flow
    // If keeps the historical boolean-value branch contract used by JS lowering:
    // raw 0/1 and tagged false/true values are both accepted. F#/helper scalar
    // booleans should use IfRawBool so later stages can branch with a zero test.
    | If of cond:Expr * thn:Expr * els:Expr
    | IfRawBool of cond:Expr * thn:Expr * els:Expr
    | IfJsTruthy of cond:Expr * thn:Expr * els:Expr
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
    | Call of func:Expr * args:Expr list
    | Builtin of name:string * args:Expr list           // extensible runtime
    | Intrinsic of Intrinsic * args:Expr list           // CPU-level (MemBarrier)

    // Exceptions (WASM-style)
    | Throw of tag:int * payload:Expr list
    | Try of body:Expr
           * catches:(int * Ident list * Expr) list    // (tag, bindings, handler)
           * catchAll:Expr option
    | Rethrow of depth:int                              // depth into catch stack

    // JS-specific constructs (for JS compiler)
    | ICGet of obj:Expr * propHash:int64 * icDataAddr:int64  // inline cache get

    // Async/await
    | Await of promise:Expr * asyncPromise:Ident       // await promise; asyncPromise is the async function's own promise to return if pending

    // Generators
    | Yield of value:Expr * generatorState:Ident       // yield value; generatorState is the generator's state variable

// ============================================================================
// Module structure
// ============================================================================

type Module = {
    Main: Expr
}

// ============================================================================
// Helpers
// ============================================================================

/// Create a simple int constant
let lit n = Lit(LInt n)

/// Create a variable reference
let var s = Var(src s)

/// Create a single-value let binding
let letVal name value body = Let([name], value, body)

/// Create a variable reference from an Ident
let varId id = Var id

/// Create a sequence from a list (right-associative, iterative to avoid stack overflow)
let seqList = function
    | [] -> Lit(LInt 0L)
    | [e] -> e
    | items ->
        let rev = List.rev items
        List.fold (fun acc e -> Seq(e, acc)) (List.head rev) (List.tail rev)

/// Create a while loop (sugar for Loop + If + Break/Continue)
let whileLoop cond body =
    Loop(IfRawBool(cond, Seq(body, Continue 0), Break(0, [])))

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

/// Heap base address (for pointer compression)
let HeapBase = Builtin("HeapBase", [])

/// Context pointer read (first parameter passed to JIT functions, contains heap state)
let CtxPtr = Builtin("CtxPtr", [])

/// Load with integer width (8, 16, 32, 64)
let loadN width ptr =
    let w = match width with 8 -> W8 | 16 -> W16 | 32 -> W32 | 64 -> W64 | _ -> W64
    Load(w, ptr)

/// Store with integer width (8, 16, 32, 64)
let storeN width ptr value =
    let w = match width with 8 -> W8 | 16 -> W16 | 32 -> W32 | 64 -> W64 | _ -> W64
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
    | Var v -> Ident.toLabel v
    | Let(names, value, body) ->
        sprintf "let %s = %s in\n%s" (names |> List.map Ident.toLabel |> String.concat ", ") (prettyPrint value) (prettyPrint body)
    | Set(name, value) ->
        sprintf "%s := %s" (Ident.toLabel name) (prettyPrint value)
    | LetRec(bindings, body) ->
        let bindStr = bindings |> List.map (fun (n, ps, rest, b) ->
            let restStr = rest |> Option.map (Ident.toLabel >> sprintf ", ...%s") |> Option.defaultValue ""
            sprintf "%s(%s%s) = %s" (Ident.toLabel n) (ps |> List.map Ident.toLabel |> String.concat ", ") restStr (prettyPrint b))
        sprintf "letrec %s in\n%s" (String.concat " and " bindStr) (prettyPrint body)
    | Lambda(params, rest, body) ->
        let restStr = rest |> Option.map (Ident.toLabel >> sprintf ", ...%s") |> Option.defaultValue ""
        sprintf "fun(%s%s) -> %s" (params |> List.map Ident.toLabel |> String.concat ", ") restStr (prettyPrint body)
    | Seq(a, b) ->
        sprintf "%s;\n%s" (prettyPrint a) (prettyPrint b)
    | If(c, t, e) ->
        sprintf "if[bool-value] %s then\n  %s\nelse\n  %s" (prettyPrint c) (indent (prettyPrint t)) (indent (prettyPrint e))
    | IfRawBool(c, t, e) ->
        sprintf "if[raw-bool] %s then\n  %s\nelse\n  %s" (prettyPrint c) (indent (prettyPrint t)) (indent (prettyPrint e))
    | IfJsTruthy(c, t, e) ->
        sprintf "if[js-truthy] %s then\n  %s\nelse\n  %s" (prettyPrint c) (indent (prettyPrint t)) (indent (prettyPrint e))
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
        sprintf "(%s)(%s)" (prettyPrint f) (args |> List.map prettyPrint |> String.concat ", ")
    | Builtin(name, args) ->
        sprintf "@%s(%s)" name (args |> List.map prettyPrint |> String.concat ", ")
    | Intrinsic(intr, args) ->
        sprintf "%%%A(%s)" intr (args |> List.map prettyPrint |> String.concat ", ")
    | Throw(tag, payload) ->
        sprintf "throw #%d (%s)" tag (payload |> List.map prettyPrint |> String.concat ", ")
    | Try(body, catches, catchAll) ->
        let catchStr = catches |> List.map (fun (tag, bindings, handler) ->
            sprintf "catch #%d (%s) -> %s" tag (bindings |> List.map Ident.toLabel |> String.concat ", ") (prettyPrint handler))
        let catchAllStr = catchAll |> Option.map (fun h -> sprintf "catch_all -> %s" (prettyPrint h)) |> Option.defaultValue ""
        sprintf "try {\n  %s\n} %s %s" (indent (prettyPrint body)) (String.concat " " catchStr) catchAllStr
    | Rethrow d ->
        sprintf "rethrow %d" d
    | ICGet(obj, propHash, icDataAddr) ->
        sprintf "ic_get(%s, 0x%X, 0x%X)" (prettyPrint obj) propHash icDataAddr
    | Await(promise, asyncPromise) ->
        sprintf "await %s (asyncPromise=%s)" (prettyPrint promise) (Ident.toLabel asyncPromise)
    | Yield(value, genState) ->
        sprintf "yield %s (genState=%s)" (prettyPrint value) (Ident.toLabel genState)

// ============================================================================
// Analysis: find modified variables
// ============================================================================

/// Find all variables that are modified (Set) in an expression
let rec modifiedVars (expr: Expr) : Set<Ident> =
    match expr with
    | Lit _ | Var _ -> Set.empty
    | Let(_, value, body) -> Set.union (modifiedVars value) (modifiedVars body)
    | Set(name, value) -> Set.add name (modifiedVars value)
    | LetRec(bindings, body) ->
        let bindingMods = bindings |> List.map (fun (_, _, _, b) -> modifiedVars b) |> Set.unionMany
        Set.union bindingMods (modifiedVars body)
    | Lambda(_, _, body) -> modifiedVars body
    | Seq(a, b) -> Set.union (modifiedVars a) (modifiedVars b)
    | If(c, t, e)
    | IfRawBool(c, t, e)
    | IfJsTruthy(c, t, e) -> Set.unionMany [modifiedVars c; modifiedVars t; modifiedVars e]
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
    | Call(f, args) -> Set.union (modifiedVars f) (args |> List.map modifiedVars |> Set.unionMany)
    | Builtin(_, args) -> args |> List.map modifiedVars |> Set.unionMany
    | Intrinsic(_, args) -> args |> List.map modifiedVars |> Set.unionMany
    | Throw(_, payload) -> payload |> List.map modifiedVars |> Set.unionMany
    | Try(body, catches, catchAll) ->
        let bodyMods = modifiedVars body
        let catchMods = catches |> List.map (fun (_, _, h) -> modifiedVars h) |> Set.unionMany
        let catchAllMods = catchAll |> Option.map modifiedVars |> Option.defaultValue Set.empty
        Set.unionMany [bodyMods; catchMods; catchAllMods]
    | Rethrow _ -> Set.empty
    | ICGet(obj, _, _) -> modifiedVars obj
    | Await(promise, _) -> modifiedVars promise
    | Yield(value, _) -> modifiedVars value

/// Find all free variables in an expression (referenced but not locally bound).
/// Iterative to stay stack-safe on deeply nested JS-generated HL trees.
let freeVars (expr: Expr) : Set<Ident> =
    let mutable free = Set.empty
    let work = System.Collections.Generic.Stack<Expr * Set<Ident>>()
    work.Push(expr, Set.empty)

    while work.Count > 0 do
        let cur, bound = work.Pop()
        match cur with
        | Lit _ -> ()
        | Var v ->
            if not (Set.contains v bound) then
                free <- Set.add v free
        | Let(names, value, body) ->
            work.Push(body, Set.union bound (Set.ofList names))
            work.Push(value, bound)
        | Set(name, value) ->
            if not (Set.contains name bound) then
                free <- Set.add name free
            work.Push(value, bound)
        | LetRec(bindings, body) ->
            let funcNames = bindings |> List.map (fun (n, _, _, _) -> n) |> Set.ofList
            let boundWithFuncs = Set.union bound funcNames
            work.Push(body, boundWithFuncs)
            for (_, parms, rest, b) in bindings do
                let mutable bodyBound = Set.union boundWithFuncs (Set.ofList parms)
                match rest with
                | Some r -> bodyBound <- Set.add r bodyBound
                | None -> ()
                work.Push(b, bodyBound)
        | Lambda(parms, rest, body) ->
            let mutable bodyBound = Set.union bound (Set.ofList parms)
            match rest with
            | Some r -> bodyBound <- Set.add r bodyBound
            | None -> ()
            work.Push(body, bodyBound)
        | Seq(a, b) ->
            work.Push(b, bound)
            work.Push(a, bound)
        | If(c, t, e)
        | IfRawBool(c, t, e)
        | IfJsTruthy(c, t, e) ->
            work.Push(e, bound)
            work.Push(t, bound)
            work.Push(c, bound)
        | Block body | Loop body ->
            work.Push(body, bound)
        | Break(_, vs) | Return vs ->
            for v in vs do work.Push(v, bound)
        | Continue _ -> ()
        | Op(_, args) | JsOp(_, args) | Builtin(_, args) | Intrinsic(_, args) ->
            for a in args do work.Push(a, bound)
        | Load(_, ptr) ->
            work.Push(ptr, bound)
        | Store(_, ptr, v) ->
            work.Push(v, bound)
            work.Push(ptr, bound)
        | JsPropGet(obj, _) | ICGet(obj, _, _) ->
            work.Push(obj, bound)
        | JsPropSet(obj, _, v) ->
            work.Push(v, bound)
            work.Push(obj, bound)
        | JsPropGetDyn(obj, key) | JsArrayGet(obj, key) ->
            work.Push(key, bound)
            work.Push(obj, bound)
        | JsPropSetDyn(obj, key, v) | JsArraySet(obj, key, v) ->
            work.Push(v, bound)
            work.Push(key, bound)
            work.Push(obj, bound)
        | JsNewArray elems ->
            for e in elems do work.Push(e, bound)
        | JsNewObject props ->
            for (_, v) in props do work.Push(v, bound)
        | Call(f, args) ->
            for a in args do work.Push(a, bound)
            work.Push(f, bound)
        | Throw(_, payload) ->
            for p in payload do work.Push(p, bound)
        | Try(body, catches, catchAll) ->
            work.Push(body, bound)
            for (_, bindings, h) in catches do
                work.Push(h, Set.union bound (Set.ofList bindings))
            match catchAll with
            | Some h -> work.Push(h, bound)
            | None -> ()
        | Rethrow _ -> ()
        | Await(promise, _) ->
            work.Push(promise, bound)
        | Yield(value, _) ->
            work.Push(value, bound)

    free
