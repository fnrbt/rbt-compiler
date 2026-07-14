/// Core IR - Tree-structured, block-based, stackless IR
/// Three syntactic categories: Expr (pure), Stmt (effects), Term (control)
/// Sits between HighLang (expression-oriented) and CfgIR (flat CFG).
module Js.IR.Core

open Js.IR.Types
open Js.IR.Ident

type Var = Ident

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
    | EFuncAddr of Ident
    | EICGet of Expr * int64 * int64
    | ECall of Expr * Expr list
    | ERuntimeCall of Expr * Expr list
    | EJsCall of Expr * Expr list
    | EJsClosureCall of Expr * Expr list
    | EInternalClosureCall of Expr * Expr list
    | EFSharpClosureCall of Expr * Expr list
    | EBuiltin of string * Expr list
    | ESemanticBuiltin of HighLang.SemanticBuiltinRef * Expr list
    | EIntrinsic of Intrinsic * Expr list
    | EMakeClosure of Ident * Expr list
    | EEnvGet of int
    | EAllocBox of Expr
    | ELoadBox of Expr

let exprSemanticDomainMismatches context expr =
    SemanticDomains.semanticDomainMismatchErrors
        HighLang.builtinSemanticDomain
        context
        None
        (fun _ -> None)
        (function ESemanticBuiltin(builtin, _) -> Some builtin | _ -> None)
        expr

let requireExprSemanticDomain context expr =
    match exprSemanticDomainMismatches context expr with
    | [] -> expr
    | errors ->
        failwithf "Core semantic builtin validation failed for %s:\n%s" context (String.concat "\n" errors)

let semanticBuiltinExpr domain name args =
    ESemanticBuiltin(HighLang.semanticBuiltinRef domain name, args)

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
    | TIfJsBool of Expr * Term * Term
    | TIfRawBool of Expr * Term * Term
    | TBlock of Term                        // labeled block; TBreak(0) exits
    | TLoop of Term                         // loop; TContinue(0) re-enters, TBreak(0) exits
    | TBreak of int * Expr list
    | TContinue of int * Expr list
    | TReturn of Expr list
    | TLetRec of FunDef list * Term
    | TTry of Term * Var * Term
    | TThrow of int * Expr list
    | THalt of Expr
    | TAwait of Expr * HighLang.AwaitPoint * Var * Term  // await expr, suspension site (asyncPromise + JsIR siteId), result var, continuation
    | TYield of Expr * Ident * Var * Term        // yield expr, genState, result var, continuation

and FunDef = {
    Name: Ident
    Params: Var list
    Rest: Ident option
    Body: Term
}

type Module = {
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
    | EVar v -> Ident.toLabel v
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
    | EFuncAddr name -> sprintf "&%s" (Ident.toLabel name)
    | EICGet(obj, h, ic) -> sprintf "ic_get(%s, 0x%X, 0x%X)" (prettyExpr obj) h ic
    | ECall(f, args) -> sprintf "(%s)(%s)" (prettyExpr f) (exprs args)
    | ERuntimeCall(f, args) -> sprintf "runtime_call(%s)(%s)" (prettyExpr f) (exprs args)
    | EJsCall(f, args) -> sprintf "js_call(%s)(%s)" (prettyExpr f) (exprs args)
    | EJsClosureCall(clo, args) -> sprintf "js_closure_call(%s)(%s)" (prettyExpr clo) (exprs args)
    | EInternalClosureCall(clo, args) -> sprintf "internal_closure_call(%s)(%s)" (prettyExpr clo) (exprs args)
    | EFSharpClosureCall(clo, args) -> sprintf "fsharp_closure_call(%s)(%s)" (prettyExpr clo) (exprs args)
    | EBuiltin(name, args) -> sprintf "@%s(%s)" name (exprs args)
    | ESemanticBuiltin(builtin, args) -> sprintf "@%s:%s(%s)" (HighLang.semanticDomainName builtin.Domain) builtin.Name (exprs args)
    | EIntrinsic(intr, args) -> sprintf "%%%A(%s)" intr (exprs args)
    | EMakeClosure(f, caps) -> sprintf "make_closure(%s, [%s])" (Ident.toLabel f) (exprs caps)
    | EEnvGet slot -> sprintf "env_get(%d)" slot
    | EAllocBox e -> sprintf "alloc_box(%s)" (prettyExpr e)
    | ELoadBox e -> sprintf "load_box(%s)" (prettyExpr e)

let prettyStmt (s: Stmt) : string =
    match s with
    | SLet(v, e) -> sprintf "let %s = %s" (Ident.toLabel v) (prettyExpr e)
    | SSet(v, e) -> sprintf "%s := %s" (Ident.toLabel v) (prettyExpr e)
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
    | TIfJsBool(c, t, e) ->
        sprintf "%sif[js-bool] %s then\n%s\n%selse\n%s" indent (prettyExpr c) (prettyTerm i t) indent (prettyTerm i e)
    | TIfRawBool(c, t, e) ->
        sprintf "%sif[raw-bool] %s then\n%s\n%selse\n%s" indent (prettyExpr c) (prettyTerm i t) indent (prettyTerm i e)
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
                let rest = match fd.Rest with Some r -> sprintf ", ...%s" (Ident.toLabel r) | None -> ""
                sprintf "%s  %s(%s%s) =\n%s" indent (Ident.toLabel fd.Name) (fd.Params |> List.map Ident.toLabel |> String.concat ", ") rest (prettyTerm (i + "  ") fd.Body))
            |> String.concat "\n"
        sprintf "%sletrec\n%s\n%sin\n%s" indent fs indent (prettyTerm indent body)
    | TTry(body, exn, handler) ->
        sprintf "%stry {\n%s\n%s} catch (%s) {\n%s\n%s}" indent (prettyTerm i body) indent (Ident.toLabel exn) (prettyTerm i handler) indent
    | TThrow(tag, payload) ->
        sprintf "%sthrow #%d(%s)" indent tag (exprs payload)
    | THalt e ->
        sprintf "%shalt %s" indent (prettyExpr e)
    | TAwait(e, site, r, cont) ->
        sprintf "%s%s = await %s (asyncPromise=%s, site=%d)\n%s" indent (Ident.toLabel r) (prettyExpr e) (Ident.toLabel site.AsyncPromise) site.SiteId (prettyTerm indent cont)
    | TYield(e, gs, r, cont) ->
        sprintf "%s%s = yield %s (genState=%s)\n%s" indent (Ident.toLabel r) (prettyExpr e) (Ident.toLabel gs) (prettyTerm indent cont)

let prettyFun (f: FunDef) : string =
    let rest = match f.Rest with Some r -> sprintf ", ...%s" (Ident.toLabel r) | None -> ""
    sprintf "fun %s(%s%s) =\n%s" (Ident.toLabel f.Name) (f.Params |> List.map Ident.toLabel |> String.concat ", ") rest (prettyTerm "  " f.Body)

let prettyModule (m: Module) : string =
    sprintf "main =\n%s" (prettyTerm "  " m.Main)
