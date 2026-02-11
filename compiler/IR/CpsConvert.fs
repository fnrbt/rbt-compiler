/// CPS IR Types and Utilities
/// CPS (Continuation-Passing Style) intermediate representation
///
/// CPS is produced by CpsReadoff (from SSA) via Pipeline.
/// Consumed by Contification, Linearity, and LowerToLowIR.
module Js.IR.CpsConvert

open Js.IR.Types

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
    | CpsLetJsArgCount of var: string * body: CpsExpr
    | CpsLetJsArgsBase of var: string * body: CpsExpr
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
