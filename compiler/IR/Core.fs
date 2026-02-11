/// Core IR - Tree-structured, block-based, stackless IR
/// Three syntactic categories: Expr (pure), Stmt (effects), Term (control)
/// Sits between HighLang (expression-oriented) and CfgIR (flat CFG).
module Js.IR.Core

open Js.IR.Types

type Var = string

/// Pure — no control, no effects
type Expr =
    | ELit of int64
    | EFloat of float
    | EString of string
    | EBool of bool
    | ENull
    | EUndefined
    | EVar of Var
    | EPrim of Op * Expr list
    | EJsPrim of JsOp * Expr list
    | ELoad of Width * Expr
    | EJsPropGet of Expr * string
    | EJsPropGetDyn of Expr * Expr
    | EJsArrayGet of Expr * Expr
    | EJsNewArray of Expr list
    | EJsNewObject of (string * Expr) list
    | EFuncAddr of string
    | EThis
    | EJsArgCount
    | EJsArgsBase
    | EICGet of Expr * int64 * int64
    | ECall of string * Expr list
    | ECallIndirect of Expr * Expr list
    | EJsCall of string * Expr * Expr list
    | EJsCallIndirect of Expr * Expr * Expr list
    | EClosureCall of Expr * Expr list
    | EBuiltin of string * Expr list
    | EIntrinsic of Intrinsic * Expr list
    | EMakeClosure of string * Expr list
    | EEnvGet of int
    | EAllocBox of Expr
    | ELoadBox of Expr

/// Effects — no control flow
type Stmt =
    | SLet of Var * Expr
    | SSet of Var * Expr
    | SDo of Expr
    | SStore of Width * Expr * Expr
    | SJsPropSet of Expr * string * Expr
    | SJsPropSetDyn of Expr * Expr * Expr
    | SJsArraySet of Expr * Expr * Expr
    | SStoreBox of Expr * Expr

/// Control — tail position
type Term =
    | TSeq of Stmt list * Term
    | TSeqTerm of Term * Term               // run first term for effects, then second for result
    | TIf of Expr * Term * Term
    | TBlock of Term                        // labeled block; TBreak(0) exits
    | TLoop of Term                         // loop; TContinue(0) re-enters, TBreak(0) exits
    | TBreak of int * Expr list
    | TContinue of int * Expr list
    | TReturn of Expr list
    | TLetRec of FunDef list * Term
    | TTry of Term * Var * Term
    | TThrow of int * Expr list
    | THalt of Expr
    | TAwait of Expr * string * Var * Term        // await expr, asyncPromise, result var, continuation
    | TYield of Expr * string * Var * Term        // yield expr, genState, result var, continuation

and FunDef = {
    Name: string
    Params: Var list
    Body: Term
}

type Module = {
    Functions: FunDef list
    Main: Term
}

// ============================================================================
// Pretty printing
// ============================================================================

let rec prettyExpr (e: Expr) : string =
    let exprs xs = xs |> List.map prettyExpr |> String.concat ", "
    match e with
    | ELit n -> sprintf "%d" n
    | EFloat f -> sprintf "%f" f
    | EString s -> sprintf "\"%s\"" s
    | EBool b -> if b then "true" else "false"
    | ENull -> "null"
    | EUndefined -> "undefined"
    | EVar v -> v
    | EPrim(op, args) -> sprintf "%A(%s)" op (exprs args)
    | EJsPrim(op, args) -> sprintf "%A(%s)" op (exprs args)
    | ELoad(w, ptr) -> sprintf "load[%A](%s)" w (prettyExpr ptr)
    | EJsPropGet(obj, prop) -> sprintf "%s.%s" (prettyExpr obj) prop
    | EJsPropGetDyn(obj, key) -> sprintf "%s[%s]" (prettyExpr obj) (prettyExpr key)
    | EJsArrayGet(arr, idx) -> sprintf "%s[%s]" (prettyExpr arr) (prettyExpr idx)
    | EJsNewArray elems -> sprintf "[%s]" (exprs elems)
    | EJsNewObject props ->
        let ps = props |> List.map (fun (k, v) -> sprintf "%s: %s" k (prettyExpr v)) |> String.concat ", "
        sprintf "{ %s }" ps
    | EFuncAddr name -> sprintf "&%s" name
    | EThis -> "this"
    | EJsArgCount -> "js_arg_count"
    | EJsArgsBase -> "js_args_base"
    | EICGet(obj, h, ic) -> sprintf "ic_get(%s, 0x%X, 0x%X)" (prettyExpr obj) h ic
    | ECall(f, args) -> sprintf "%s(%s)" f (exprs args)
    | ECallIndirect(addr, args) -> sprintf "call_indirect(%s)(%s)" (prettyExpr addr) (exprs args)
    | EJsCall(f, this', args) -> sprintf "js_call %s(%s)(%s)" f (prettyExpr this') (exprs args)
    | EJsCallIndirect(addr, this', args) -> sprintf "js_call_indirect(%s)(%s)(%s)" (prettyExpr addr) (prettyExpr this') (exprs args)
    | EClosureCall(clo, args) -> sprintf "closure_call(%s)(%s)" (prettyExpr clo) (exprs args)
    | EBuiltin(name, args) -> sprintf "@%s(%s)" name (exprs args)
    | EIntrinsic(intr, args) -> sprintf "%%%A(%s)" intr (exprs args)
    | EMakeClosure(f, caps) -> sprintf "make_closure(%s, [%s])" f (exprs caps)
    | EEnvGet slot -> sprintf "env_get(%d)" slot
    | EAllocBox e -> sprintf "alloc_box(%s)" (prettyExpr e)
    | ELoadBox e -> sprintf "load_box(%s)" (prettyExpr e)

let prettyStmt (s: Stmt) : string =
    match s with
    | SLet(v, e) -> sprintf "let %s = %s" v (prettyExpr e)
    | SSet(v, e) -> sprintf "%s := %s" v (prettyExpr e)
    | SDo e -> sprintf "do %s" (prettyExpr e)
    | SStore(w, ptr, v) -> sprintf "store[%A](%s, %s)" w (prettyExpr ptr) (prettyExpr v)
    | SJsPropSet(obj, prop, v) -> sprintf "%s.%s = %s" (prettyExpr obj) prop (prettyExpr v)
    | SJsPropSetDyn(obj, key, v) -> sprintf "%s[%s] = %s" (prettyExpr obj) (prettyExpr key) (prettyExpr v)
    | SJsArraySet(arr, idx, v) -> sprintf "%s[%s] = %s" (prettyExpr arr) (prettyExpr idx) (prettyExpr v)
    | SStoreBox(b, v) -> sprintf "store_box(%s, %s)" (prettyExpr b) (prettyExpr v)

let rec prettyTerm (indent: string) (t: Term) : string =
    let i = indent + "  "
    let exprs xs = xs |> List.map prettyExpr |> String.concat ", "
    match t with
    | TSeq(stmts, term) ->
        let ss = stmts |> List.map (fun s -> indent + prettyStmt s) |> String.concat "\n"
        if ss = "" then prettyTerm indent term
        else ss + "\n" + prettyTerm indent term
    | TSeqTerm(t1, t2) ->
        sprintf "%s\n%s" (prettyTerm indent t1) (prettyTerm indent t2)
    | TIf(c, t, e) ->
        sprintf "%sif %s then\n%s\n%selse\n%s" indent (prettyExpr c) (prettyTerm i t) indent (prettyTerm i e)
    | TBlock body ->
        sprintf "%sblock {\n%s\n%s}" indent (prettyTerm i body) indent
    | TLoop body ->
        sprintf "%sloop {\n%s\n%s}" indent (prettyTerm i body) indent
    | TBreak(n, vs) ->
        sprintf "%sbreak %d (%s)" indent n (exprs vs)
    | TContinue(n, vs) ->
        sprintf "%scontinue %d (%s)" indent n (exprs vs)
    | TReturn vs ->
        sprintf "%sreturn (%s)" indent (exprs vs)
    | TLetRec(funs, body) ->
        let fs =
            funs |> List.map (fun fd ->
                sprintf "%s  %s(%s) =\n%s" indent fd.Name (String.concat ", " fd.Params) (prettyTerm (i + "  ") fd.Body))
            |> String.concat "\n"
        sprintf "%sletrec\n%s\n%sin\n%s" indent fs indent (prettyTerm indent body)
    | TTry(body, exn, handler) ->
        sprintf "%stry {\n%s\n%s} catch (%s) {\n%s\n%s}" indent (prettyTerm i body) indent exn (prettyTerm i handler) indent
    | TThrow(tag, payload) ->
        sprintf "%sthrow #%d(%s)" indent tag (exprs payload)
    | THalt e ->
        sprintf "%shalt %s" indent (prettyExpr e)
    | TAwait(e, ap, r, cont) ->
        sprintf "%s%s = await %s (asyncPromise=%s)\n%s" indent r (prettyExpr e) ap (prettyTerm indent cont)
    | TYield(e, gs, r, cont) ->
        sprintf "%s%s = yield %s (genState=%s)\n%s" indent r (prettyExpr e) gs (prettyTerm indent cont)

let prettyFun (f: FunDef) : string =
    sprintf "fun %s(%s) =\n%s" f.Name (String.concat ", " f.Params) (prettyTerm "  " f.Body)

let prettyModule (m: Module) : string =
    let funs = m.Functions |> List.map prettyFun |> String.concat "\n\n"
    let main = sprintf "main =\n%s" (prettyTerm "  " m.Main)
    if funs = "" then main
    else funs + "\n\n" + main
