/// CPS IR Types and Utilities
/// CPS (Continuation-Passing Style) intermediate representation
///
/// CPS is produced by CpsEmit (from SSA) via Pipeline.
/// Consumed by Contification, Linearity, and LowerToLowIR.
module Js.IR.CpsConvert

open Js.IR.Types
open Js.IR.Ident
open Js.IR.SemanticDomains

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
    | CpsVar of Ident

/// CPS primitives
type CpsPrim =
    | CpsOp of Op
    | CpsJsOp of JsOp
    | CpsBuiltin of string
    | CpsSemanticBuiltin of HighLang.SemanticBuiltinRef
    | CpsIntrinsic of Intrinsic

let cpsPrimSemanticDomain = function
    | CpsOp _
    | CpsIntrinsic _ -> MachineSemantics
    | CpsJsOp _ -> JavaScriptSemantics
    | CpsBuiltin _ -> UnknownSemantics
    | CpsSemanticBuiltin builtin -> builtin.Domain

let cpsPrimBuiltinName = function
    | CpsBuiltin name -> Some name
    | CpsSemanticBuiltin builtin -> Some builtin.Name
    | _ -> None

let primSemanticDomainMismatches context prim =
    SemanticDomains.semanticDomainMismatchErrors
        HighLang.builtinSemanticDomain
        context
        (Some "CPS")
        (function CpsBuiltin name -> Some name | _ -> None)
        (function CpsSemanticBuiltin builtin -> Some builtin | _ -> None)
        prim

let requirePrimSemanticDomain context prim =
    match primSemanticDomainMismatches context prim with
    | [] -> prim
    | errors ->
        failwithf "CPS semantic builtin validation failed for %s:\n%s" context (String.concat "\n" errors)

/// CPS expressions (all tail position)
type CpsExpr =
    // Bind value
    | CpsLetVal of var: Ident * value: CpsValue * body: CpsExpr

    // Primitive operation
    | CpsLetPrim of var: Ident * prim: CpsPrim * args: CpsValue list * body: CpsExpr

    // Memory operations
    | CpsLetLoad of var: Ident * width: Width * ptr: CpsValue * body: CpsExpr
    | CpsStore of width: Width * ptr: CpsValue * value: CpsValue * body: CpsExpr

    // Box operations
    | CpsLetAllocBox of var: Ident * initial: CpsValue * body: CpsExpr
    | CpsLetLoadBox of var: Ident * box: CpsValue * body: CpsExpr
    | CpsStoreBox of box: CpsValue * value: CpsValue * body: CpsExpr

    // Closure operations
    | CpsLetMakeClosure of var: Ident * funcName: Ident * captures: CpsValue list * body: CpsExpr
    | CpsLetEnvGet of var: Ident * slot: int * body: CpsExpr

    // JS structural
    | CpsLetJsPropGet of var: Ident * obj: CpsValue * prop: string * body: CpsExpr
    | CpsJsPropSet of obj: CpsValue * prop: string * value: CpsValue * body: CpsExpr
    | CpsLetJsPropGetDyn of var: Ident * obj: CpsValue * key: CpsValue * body: CpsExpr
    | CpsJsPropSetDyn of obj: CpsValue * key: CpsValue * value: CpsValue * body: CpsExpr
    | CpsLetJsArrayGet of var: Ident * arr: CpsValue * idx: CpsValue * body: CpsExpr
    | CpsJsArraySet of arr: CpsValue * idx: CpsValue * value: CpsValue * body: CpsExpr
    | CpsLetJsNewArray of var: Ident * elems: CpsValue list * body: CpsExpr
    | CpsLetJsNewObject of var: Ident * props: (string * CpsValue) list * body: CpsExpr
    | CpsLetFuncAddr of var: Ident * funcName: Ident * body: CpsExpr
    | CpsLetICGet of var: Ident * obj: CpsValue * propHash: int64 * icDataAddr: int64 * body: CpsExpr

    // Continuation definition and application
    | CpsLetCont of name: Ident * params: Ident list * kind: LambdaKind * contBody: CpsExpr * body: CpsExpr
    | CpsAppCont of cont: Ident * args: CpsValue list

    // Conditional
    | CpsIfJsBool of cond: CpsValue * thn: CpsExpr * els: CpsExpr
    | CpsIfRawBool of cond: CpsValue * thn: CpsExpr * els: CpsExpr

    // Calls (no return; continuation is explicit)
    | CpsAppFun of func: Ident * args: CpsValue list * cont: Ident
    | CpsAppFunIndirect of addr: CpsValue * args: CpsValue list * cont: Ident
    | CpsAppJsFun of func: Ident * args: CpsValue list * cont: Ident
    | CpsAppJsFunIndirect of addr: CpsValue * args: CpsValue list * cont: Ident
    | CpsAppJsClosure of closure: CpsValue * args: CpsValue list * cont: Ident
    | CpsAppInternalClosure of closure: CpsValue * args: CpsValue list * cont: Ident
    | CpsAppFSharpClosure of closure: CpsValue * args: CpsValue list * cont: Ident

    // Exception handling (regions, not edges)
    | CpsPushCatch of handler: Ident * body: CpsExpr
    | CpsPopCatch of body: CpsExpr
    | CpsTry of body: CpsExpr
             * catches: (int * Ident list * CpsExpr) list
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
    Name: Ident
    Params: Ident list
    Body: CpsExpr
}

/// CPS program
type CpsProgram = {
    Functions: CpsFunDef list
    Main: CpsExpr
}

// ============================================================================
// Pretty printer
// ============================================================================

let rec prettyValue (v: CpsValue) : string =
    match v with
    | CpsConst n -> string n
    | CpsVar x -> Ident.toLabel x

let rec prettyExpr (indent: string) (e: CpsExpr) : string =
    let i = indent + "  "
    match e with
    | CpsLetVal(x, v, body) ->
        sprintf "%slet %s = %s\n%s" indent (Ident.toLabel x) (prettyValue v) (prettyExpr indent body)
    | CpsLetPrim(x, prim, args, body) ->
        let primStr = match prim with
                      | CpsOp op -> sprintf "%A" op
                      | CpsJsOp op -> sprintf "%A" op
                      | CpsBuiltin n -> n
                      | CpsSemanticBuiltin builtin -> sprintf "%s:%s" (HighLang.semanticDomainName builtin.Domain) builtin.Name
                      | CpsIntrinsic i -> sprintf "%A" i
        let argsStr = args |> List.map prettyValue |> String.concat ", "
        sprintf "%slet %s = %s(%s)\n%s" indent (Ident.toLabel x) primStr argsStr (prettyExpr indent body)
    | CpsLetCont(name, params, kind, contBody, body) ->
        let kindStr = match kind with OneShot -> "oneshot" | AwaitResume -> "await-resume" | Escaping -> "escaping"
        let paramsStr = params |> List.map Ident.toLabel |> String.concat ", "
        sprintf "%sletcont[%s] %s(%s) =\n%s%sin\n%s" indent kindStr (Ident.toLabel name) paramsStr (prettyExpr i contBody) indent (prettyExpr indent body)
    | CpsAppCont(cont, args) ->
        let argsStr = args |> List.map prettyValue |> String.concat ", "
        sprintf "%s%s(%s)" indent (Ident.toLabel cont) argsStr
    | CpsIfJsBool(c, t, e) ->
        sprintf "%sif[js-bool] %s then\n%s%selse\n%s" indent (prettyValue c) (prettyExpr i t) indent (prettyExpr i e)
    | CpsIfRawBool(c, t, e) ->
        sprintf "%sif[raw-bool] %s then\n%s%selse\n%s" indent (prettyValue c) (prettyExpr i t) indent (prettyExpr i e)
    | CpsAppFun(f, args, k) ->
        let argsStr = args |> List.map prettyValue |> String.concat ", "
        sprintf "%scall %s(%s) -> %s" indent (Ident.toLabel f) argsStr (Ident.toLabel k)
    | CpsLetRec(funs, body) ->
        let funsStr =
            funs |> List.map (fun f ->
                sprintf "%s  fun %s(%s) =\n%s" indent (Ident.toLabel f.Name) (f.Params |> List.map Ident.toLabel |> String.concat ", ") (prettyExpr (i + "  ") f.Body))
            |> String.concat "\n"
        sprintf "%sletrec\n%s\n%sin\n%s" indent funsStr indent (prettyExpr indent body)
    | CpsHalt v ->
        sprintf "%shalt %s" indent (prettyValue v)
    | CpsTry(body, catches, catchAll) ->
        let catchStr = catches |> List.map (fun (tag, binds, h) ->
            sprintf "%scatch #%d(%s):\n%s" indent tag (binds |> List.map Ident.toLabel |> String.concat ", ") (prettyExpr i h))
        let catchAllStr = catchAll |> Option.map (fun h ->
            sprintf "%scatch_all:\n%s" indent (prettyExpr i h)) |> Option.defaultValue ""
        sprintf "%stry {\n%s%s} %s%s" indent (prettyExpr i body) indent (String.concat "" catchStr) catchAllStr
    | CpsThrow(tag, payload) ->
        sprintf "%sthrow #%d(%s)" indent tag (payload |> List.map prettyValue |> String.concat ", ")
    | CpsLetLoad(x, w, ptr, body) ->
        sprintf "%slet %s = load[%A] %s\n%s" indent (Ident.toLabel x) w (prettyValue ptr) (prettyExpr indent body)
    | CpsStore(w, ptr, v, body) ->
        sprintf "%sstore[%A] %s <- %s\n%s" indent w (prettyValue ptr) (prettyValue v) (prettyExpr indent body)
    | CpsLetMakeClosure(x, funcName, caps, body) ->
        sprintf "%slet %s = closure(%s, [%s])\n%s" indent (Ident.toLabel x) (Ident.toLabel funcName) (caps |> List.map prettyValue |> String.concat ", ") (prettyExpr indent body)
    | CpsLetFuncAddr(x, funcName, body) ->
        sprintf "%slet %s = &%s\n%s" indent (Ident.toLabel x) (Ident.toLabel funcName) (prettyExpr indent body)
    | CpsLetJsNewObject(x, props, body) ->
        let propsStr = props |> List.map (fun (k, v) -> sprintf "%s: %s" k (prettyValue v)) |> String.concat ", "
        sprintf "%slet %s = { %s }\n%s" indent (Ident.toLabel x) propsStr (prettyExpr indent body)
    | CpsLetJsNewArray(x, elems, body) ->
        let elemsStr = elems |> List.map prettyValue |> String.concat ", "
        sprintf "%slet %s = [%s]\n%s" indent (Ident.toLabel x) elemsStr (prettyExpr indent body)
    | CpsLetJsPropGet(x, obj, prop, body) ->
        sprintf "%slet %s = %s.%s\n%s" indent (Ident.toLabel x) (prettyValue obj) prop (prettyExpr indent body)
    | CpsPushCatch(handler, body) ->
        sprintf "%spush_catch %s\n%s" indent (Ident.toLabel handler) (prettyExpr indent body)
    | CpsPopCatch body ->
        sprintf "%spop_catch\n%s" indent (prettyExpr indent body)
    | CpsLetJsPropGetDyn(x, obj, key, body) ->
        sprintf "%slet %s = %s[%s]\n%s" indent (Ident.toLabel x) (prettyValue obj) (prettyValue key) (prettyExpr indent body)
    | CpsJsPropSet(obj, prop, v, body) ->
        sprintf "%s%s.%s = %s\n%s" indent (prettyValue obj) prop (prettyValue v) (prettyExpr indent body)
    | CpsJsPropSetDyn(obj, key, v, body) ->
        sprintf "%s%s[%s] = %s\n%s" indent (prettyValue obj) (prettyValue key) (prettyValue v) (prettyExpr indent body)
    | CpsLetJsArrayGet(x, arr, idx, body) ->
        sprintf "%slet %s = %s[%s]\n%s" indent (Ident.toLabel x) (prettyValue arr) (prettyValue idx) (prettyExpr indent body)
    | CpsJsArraySet(arr, idx, v, body) ->
        sprintf "%s%s[%s] = %s\n%s" indent (prettyValue arr) (prettyValue idx) (prettyValue v) (prettyExpr indent body)
    | CpsLetICGet(x, obj, hash, _, body) ->
        sprintf "%slet %s = ic_get(%s, 0x%X)\n%s" indent (Ident.toLabel x) (prettyValue obj) hash (prettyExpr indent body)
    | CpsLetAllocBox(x, init, body) ->
        sprintf "%slet %s = alloc_box(%s)\n%s" indent (Ident.toLabel x) (prettyValue init) (prettyExpr indent body)
    | CpsLetLoadBox(x, bx, body) ->
        sprintf "%slet %s = load_box(%s)\n%s" indent (Ident.toLabel x) (prettyValue bx) (prettyExpr indent body)
    | CpsStoreBox(bx, v, body) ->
        sprintf "%sstore_box %s <- %s\n%s" indent (prettyValue bx) (prettyValue v) (prettyExpr indent body)
    | CpsLetEnvGet(x, slot, body) ->
        sprintf "%slet %s = env[%d]\n%s" indent (Ident.toLabel x) slot (prettyExpr indent body)
    | CpsAppFunIndirect(addr, args, k) ->
        sprintf "%scall_indirect %s(%s) -> %s" indent (prettyValue addr) (args |> List.map prettyValue |> String.concat ", ") (Ident.toLabel k)
    | CpsAppJsFun(f, args, k) ->
        sprintf "%sjs_call %s(%s) -> %s" indent (Ident.toLabel f) (args |> List.map prettyValue |> String.concat ", ") (Ident.toLabel k)
    | CpsAppJsFunIndirect(addr, args, k) ->
        sprintf "%sjs_call_indirect %s(%s) -> %s" indent (prettyValue addr) (args |> List.map prettyValue |> String.concat ", ") (Ident.toLabel k)
    | CpsAppJsClosure(clo, args, k) ->
        sprintf "%sjs_closure_call %s(%s) -> %s" indent (prettyValue clo) (args |> List.map prettyValue |> String.concat ", ") (Ident.toLabel k)
    | CpsAppInternalClosure(clo, args, k) ->
        sprintf "%sinternal_closure_call %s(%s) -> %s" indent (prettyValue clo) (args |> List.map prettyValue |> String.concat ", ") (Ident.toLabel k)
    | CpsAppFSharpClosure(clo, args, k) ->
        sprintf "%sfsharp_closure_call %s(%s) -> %s" indent (prettyValue clo) (args |> List.map prettyValue |> String.concat ", ") (Ident.toLabel k)
    | _ -> sprintf "%s<unhandled>" indent

let prettyProgram (p: CpsProgram) : string =
    let funcs = p.Functions |> List.map (fun f ->
        sprintf "fun %s(%s) =\n%s" (Ident.toLabel f.Name) (f.Params |> List.map Ident.toLabel |> String.concat ", ") (prettyExpr "  " f.Body))
    let main = sprintf "main =\n%s" (prettyExpr "  " p.Main)
    String.concat "\n\n" (funcs @ [main])
