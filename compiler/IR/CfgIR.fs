/// Core IR - Flat, CFG-friendly intermediate representation
/// Three syntactic categories: Atom (values), Expr (pure), Stmt (effects), Term (control)
/// Control flow cannot appear inside Expr or Stmt — all control is in Term.
module Js.IR.CfgIR

open Js.IR.Types
open Js.IR.Ident

// ============================================================================
// Block identifiers
// ============================================================================

type BlockId = int

// ============================================================================
// Variables
// ============================================================================

type Var = Ident

// ============================================================================
// Atomic values (no computation)
// ============================================================================

type Atom =
    | AInt of int64
    | AFloat of float
    | ABool of bool
    | AString of string
    | ANull
    | AUndefined
    | AVar of Var

// ============================================================================
// Pure expressions (no control flow, no side effects beyond reading)
// ============================================================================

type Expr =
    | EAtom of Atom
    | EOp of Op * Atom list
    | EJsOp of JsOp * Atom list
    | ELoad of Width * Atom
    | EJsPropGet of Atom * string
    | EJsPropGetDyn of Atom * Atom
    | EJsArrayGet of Atom * Atom
    | EJsNewArray of Atom list
    | EJsNewObject of (string * Atom) list
    | EFuncAddr of Ident
    | EICGet of Atom * int64 * int64
    | EAllocBox of Atom               // after boxing decision
    | ELoadBox of Atom                 // after boxing decision
    | EMakeClosure of Ident * Atom list   // after closure conversion
    | EEnvGet of int                       // after closure conversion

// ============================================================================
// Effectful statements (no control flow)
// ============================================================================

type Stmt =
    | SLet of Var list * Expr
    | SSet of Var * Atom                      // mutation (pre-SSA)
    | SStore of Width * Atom * Atom
    | SJsPropSet of Atom * string * Atom
    | SJsPropSetDyn of Atom * Atom * Atom
    | SJsArraySet of Atom * Atom * Atom
    | SStoreBox of Atom * Atom
    | SCall of Var * Ident * Atom list
    | SCallIndirect of Var * Atom * Atom list
    | SJsCall of Var * Ident * Atom list
    | SJsCallIndirect of Var * Atom * Atom list
    | SJsClosureCall of Var * Atom * Atom list
    | SInternalClosureCall of Var * Atom * Atom list
    | SFSharpClosureCall of Var * Atom * Atom list
    | SBuiltin of Var * string * Atom list
    | SSemanticBuiltin of Var * HighLang.SemanticBuiltinRef * Atom list
    | SIntrinsic of Var * Intrinsic * Atom list
    | SAwait of Var * Atom * HighLang.AwaitPoint * BlockId option
    | SYield of Var * Atom * Ident   // resultVar, yieldedValue, genStateVar
    // Runtime catch frame push/pop (for cross-function throws like IC TypeError)
    | SPushCatch of handlerBlock: BlockId
    | SPopCatch

let stmtSemanticDomainMismatches context stmt =
    SemanticDomains.semanticDomainMismatchErrors
        HighLang.builtinSemanticDomain
        context
        None
        (fun _ -> None)
        (function SSemanticBuiltin(_, builtin, _) -> Some builtin | _ -> None)
        stmt

let requireStmtSemanticDomain context stmt =
    match stmtSemanticDomainMismatches context stmt with
    | [] -> stmt
    | errors ->
        failwithf "CFG semantic builtin validation failed for %s:\n%s" context (String.concat "\n" errors)

// ============================================================================
// Block terminators (control flow)
// ============================================================================

type Term =
    | TGoto of BlockId
    | TIfJsBool of Atom * BlockId * BlockId
    | TIfRawBool of Atom * BlockId * BlockId
    | TReturn of Atom
    | TThrow of int * Atom list
    | THalt of Atom

// ============================================================================
// Blocks, functions, modules
// ============================================================================

type CoreBlock = {
    Id: BlockId
    Stmts: Stmt list
    Term: Term
}

type CoreFunDef = {
    Name: Ident
    Params: Var list
    Blocks: CoreBlock list
    Entry: BlockId
    /// Number of trailing params that are lambda-lifted captures (not user args).
    /// js_arg_count/js_args_base must skip these.
    CaptureCount: int
}

type CoreModule = {
    Functions: CoreFunDef list
    MainBlocks: CoreBlock list
    MainEntry: BlockId
}

// ============================================================================
// Pretty printing
// ============================================================================

let prettyAtom (a: Atom) : string =
    match a with
    | AInt n -> sprintf "%d" n
    | AFloat f -> sprintf "%f" f
    | ABool b -> if b then "true" else "false"
    | AString s -> sprintf "\"%s\"" s
    | ANull -> "null"
    | AUndefined -> "undefined"
    | AVar v -> Ident.toLabel v

let prettyExpr (e: Expr) : string =
    let atoms xs = xs |> List.map prettyAtom |> String.concat ", "
    match e with
    | EAtom a -> prettyAtom a
    | EOp(op, args) -> sprintf "%A(%s)" op (atoms args)
    | EJsOp(op, args) -> sprintf "%A(%s)" op (atoms args)
    | ELoad(w, ptr) -> sprintf "load[%A](%s)" w (prettyAtom ptr)
    | EJsPropGet(obj, prop) -> sprintf "%s.%s" (prettyAtom obj) prop
    | EJsPropGetDyn(obj, key) -> sprintf "%s[%s]" (prettyAtom obj) (prettyAtom key)
    | EJsArrayGet(arr, idx) -> sprintf "%s[%s]" (prettyAtom arr) (prettyAtom idx)
    | EJsNewArray elems -> sprintf "[%s]" (atoms elems)
    | EJsNewObject props ->
        let ps = props |> List.map (fun (k, v) -> sprintf "%s: %s" k (prettyAtom v)) |> String.concat ", "
        sprintf "{ %s }" ps
    | EFuncAddr name -> sprintf "&%s" (Ident.toLabel name)
    | EICGet(obj, h, ic) -> sprintf "ic_get(%s, 0x%X, 0x%X)" (prettyAtom obj) h ic
    | EAllocBox a -> sprintf "alloc_box(%s)" (prettyAtom a)
    | ELoadBox a -> sprintf "load_box(%s)" (prettyAtom a)
    | EMakeClosure(f, caps) -> sprintf "make_closure(%s, [%s])" (Ident.toLabel f) (atoms caps)
    | EEnvGet slot -> sprintf "env_get(%d)" slot

let prettyStmt (s: Stmt) : string =
    let atoms xs = xs |> List.map prettyAtom |> String.concat ", "
    match s with
    | SLet(vars, expr) ->
        sprintf "let %s = %s" (vars |> List.map Ident.toLabel |> String.concat ", ") (prettyExpr expr)
    | SSet(v, a) -> sprintf "%s := %s" (Ident.toLabel v) (prettyAtom a)
    | SStore(w, ptr, v) -> sprintf "store[%A](%s, %s)" w (prettyAtom ptr) (prettyAtom v)
    | SJsPropSet(obj, prop, v) -> sprintf "%s.%s = %s" (prettyAtom obj) prop (prettyAtom v)
    | SJsPropSetDyn(obj, key, v) -> sprintf "%s[%s] = %s" (prettyAtom obj) (prettyAtom key) (prettyAtom v)
    | SJsArraySet(arr, idx, v) -> sprintf "%s[%s] = %s" (prettyAtom arr) (prettyAtom idx) (prettyAtom v)
    | SStoreBox(b, v) -> sprintf "store_box(%s, %s)" (prettyAtom b) (prettyAtom v)
    | SCall(r, f, args) -> sprintf "let %s = call %s(%s)" (Ident.toLabel r) (Ident.toLabel f) (atoms args)
    | SCallIndirect(r, addr, args) -> sprintf "let %s = call_indirect(%s)(%s)" (Ident.toLabel r) (prettyAtom addr) (atoms args)
    | SJsCall(r, f, args) -> sprintf "let %s = js_call %s(%s)" (Ident.toLabel r) (Ident.toLabel f) (atoms args)
    | SJsCallIndirect(r, addr, args) -> sprintf "let %s = js_call_indirect(%s)(%s)" (Ident.toLabel r) (prettyAtom addr) (atoms args)
    | SJsClosureCall(r, clo, args) -> sprintf "let %s = js_closure_call(%s)(%s)" (Ident.toLabel r) (prettyAtom clo) (atoms args)
    | SInternalClosureCall(r, clo, args) -> sprintf "let %s = internal_closure_call(%s)(%s)" (Ident.toLabel r) (prettyAtom clo) (atoms args)
    | SFSharpClosureCall(r, clo, args) -> sprintf "let %s = fsharp_closure_call(%s)(%s)" (Ident.toLabel r) (prettyAtom clo) (atoms args)
    | SBuiltin(r, name, args) -> sprintf "let %s = @%s(%s)" (Ident.toLabel r) name (atoms args)
    | SSemanticBuiltin(r, builtin, args) -> sprintf "let %s = @%s:%s(%s)" (Ident.toLabel r) (HighLang.semanticDomainName builtin.Domain) builtin.Name (atoms args)
    | SIntrinsic(r, intr, args) -> sprintf "let %s = %%%A(%s)" (Ident.toLabel r) intr (atoms args)
    | SAwait(r, p, site, rejectedHandler) ->
        let rejectedStr = rejectedHandler |> Option.map (sprintf ", rejected=B%d") |> Option.defaultValue ""
        sprintf "let %s = await#%d(%s, %s%s)" (Ident.toLabel r) site.SiteId (prettyAtom p) (Ident.toLabel site.AsyncPromise) rejectedStr
    | SYield(r, v, gs) -> sprintf "let %s = yield(%s, %s)" (Ident.toLabel r) (prettyAtom v) (Ident.toLabel gs)
    | SPushCatch(hb) -> sprintf "push_catch(B%d)" hb
    | SPopCatch -> "pop_catch"

let prettyTerm (t: Term) : string =
    let atoms xs = xs |> List.map prettyAtom |> String.concat ", "
    match t with
    | TGoto bid -> sprintf "goto B%d" bid
    | TIfJsBool(c, t, e) -> sprintf "if[js-bool] %s then B%d else B%d" (prettyAtom c) t e
    | TIfRawBool(c, t, e) -> sprintf "if[raw-bool] %s then B%d else B%d" (prettyAtom c) t e
    | TReturn a -> sprintf "return %s" (prettyAtom a)
    | TThrow(tag, payload) -> sprintf "throw #%d(%s)" tag (atoms payload)
    | THalt a -> sprintf "halt %s" (prettyAtom a)

let prettyBlock (b: CoreBlock) : string =
    let stmts = b.Stmts |> List.map (fun s -> "    " + prettyStmt s) |> String.concat "\n"
    let term = "    " + prettyTerm b.Term
    if stmts = "" then
        sprintf "  B%d:\n%s" b.Id term
    else
        sprintf "  B%d:\n%s\n%s" b.Id stmts term

let prettyFun (f: CoreFunDef) : string =
    let blocks = f.Blocks |> List.map prettyBlock |> String.concat "\n"
    sprintf "fun %s(%s) entry=B%d\n%s" (Ident.toLabel f.Name) (f.Params |> List.map Ident.toLabel |> String.concat ", ") f.Entry blocks

let prettyModule (m: CoreModule) : string =
    let funs = m.Functions |> List.map prettyFun |> String.concat "\n\n"
    let mainBlocks = m.MainBlocks |> List.map prettyBlock |> String.concat "\n"
    sprintf "%s\n\nmain entry=B%d\n%s" funs m.MainEntry mainBlocks
