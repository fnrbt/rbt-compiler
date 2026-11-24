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
    | ELoad of Width * LoadKind * Expr
    | EJsPropGet of Expr * string
    | EJsPropGetDyn of Expr * Expr
    | EJsNewArray of Expr list
    | EFuncAddr of Ident
    | EICGet of Expr * int64 * int64
    | ECall of Expr * Expr list
    | ERuntimeCall of Expr * Expr list
    | EJsCall of Expr * Expr list
    | EJsClosureCall of Expr * Expr list
    /// A call through a closure. `result` is what the call returns when the program states it: the
    /// called function's definition, when the call is made where that function is known (closure
    /// conversion turns a call of a known local function into a call of its closure).
    | EInternalClosureCall of Expr * Expr list * result: ValueKind voption
    | EPlainClosureCall of Expr * Expr list * result: ValueKind voption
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

/// Effects — no control flow
type Stmt =
    | SLet of Var * Expr
    | SSet of Var * Expr
    | SDo of Expr
    | SStore of Width * Expr * Expr
    | SJsPropSet of Expr * string * Expr
    | SJsPropSetDyn of Expr * Expr * Expr
    | SStoreBox of Expr * Expr

/// Control — tail position
type Term =
    | TSeq of Stmt list * Term
    | TSeqTerm of Term * Term               // run first term for effects, then second for result
    | TIfTaggedBool of Expr * Term * Term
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

and FunDef = {
    Name: Ident
    /// [this]? @ [env]? @ ordinary parameters, as `Conv` states.
    Params: Var list
    Rest: Ident option
    /// Which leading parameters are the receiver / the closure environment.
    /// Set by HLToCore from the front-end's declaration; closure conversion
    /// sets `HasEnv` when it introduces the env parameter.
    Conv: FunConv
    Body: Term
}

type Module = {
    Main: Term
}


// ============================================================================
// Pretty printing
// ============================================================================

type private PrintToken =
    | LiteralText of string
    | Indent of int
    | Expression of Expr
    | Statement of Stmt
    | TermAt of int * Term
    | FunctionAt of int * FunDef

let private writePretty (writer: System.IO.TextWriter) (baseIndent: string) root =
    let work = System.Collections.Generic.Stack<PrintToken>()
    let text s = work.Push(LiteralText s)
    let expr x = work.Push(Expression x)
    let term d t = work.Push(TermAt(d, t))
    let emit (s: string) = writer.Write s
    let spaces = "                                                                "
    let indent d =
        emit baseIndent
        let mutable n = d * 2
        while n >= spaces.Length do
            emit spaces
            n <- n - spaces.Length
        if n <> 0 then writer.Write(System.MemoryExtensions.AsSpan(spaces, 0, n))
    let separated separator push xs =
        let mutable last = true
        for x in List.rev xs do
            if not last then text separator
            push x
            last <- false
    let args prefix xs =
        emit prefix; text ")"; separated ", " expr xs
    let call prefix f xs = args prefix xs; text ")("; expr f
    work.Push root
    while work.Count > 0 do
        match work.Pop() with
        | LiteralText s -> emit s
        | Indent d -> indent d
        | Expression e ->
            match e with
            | ELit n -> emit (sprintf "%d" n)
            | EFloat f -> emit (sprintf "%f" f)
            | EString s -> emit (sprintf "\"%s\"" s)
            | EBool b -> emit (if b then "true" else "false")
            | ENull -> emit "null"
            | EUndefined -> emit "undefined"
            | EVar v -> emit (Ident.toLabel v)
            | EPrim(op, xs) -> args (sprintf "%A(" op) xs
            | EJsPrim(op, xs) -> args (sprintf "%A(" op) xs
            | ELoad(w, _, p) -> emit (sprintf "load[%A](" w); text ")"; expr p
            | EJsPropGet(o, p) -> text ("." + p); expr o
            | EJsPropGetDyn(o, k) -> text "]"; expr k; text "["; expr o
            | EJsNewArray xs -> emit "["; text "]"; separated ", " expr xs
            | EFuncAddr n -> emit ("&" + Ident.toLabel n)
            | EICGet(o, h, ic) -> emit "ic_get("; text (sprintf ", 0x%X, 0x%X)" h ic); expr o
            | ECall(f, xs) -> call "(" f xs
            | ERuntimeCall(f, xs) -> call "runtime_call(" f xs
            | EJsCall(f, xs) -> call "js_call(" f xs
            | EJsClosureCall(f, xs) -> call "js_closure_call(" f xs
            | EInternalClosureCall(f, xs, _) -> call "internal_closure_call(" f xs
            | EPlainClosureCall(f, xs, _) -> call "plain_closure_call(" f xs
            | EBuiltin(n, xs) -> args ("@" + n + "(") xs
            | ESemanticBuiltin(b, xs) -> args (sprintf "@%s:%s(" (HighLang.semanticDomainName b.Domain) b.Name) xs
            | EIntrinsic(i, xs) -> args (sprintf "%%%A(" i) xs
            | EMakeClosure(n, xs) -> emit ("make_closure(" + Ident.toLabel n + ", ["); text "])"; separated ", " expr xs
            | EEnvGet n -> emit (sprintf "env_get(%d)" n)
            | EAllocBox v -> emit "alloc_box("; text ")"; expr v
            | ELoadBox v -> emit "load_box("; text ")"; expr v
        | Statement s ->
            match s with
            | SLet(n, v) -> emit ("let " + Ident.toLabel n + " = "); expr v
            | SSet(n, v) -> emit (Ident.toLabel n + " := "); expr v
            | SDo v -> emit "do "; expr v
            | SStore(w, p, v) -> emit (sprintf "store[%A](" w); text ")"; expr v; text ", "; expr p
            | SJsPropSet(o, p, v) -> expr v; text ("." + p + " = "); expr o
            | SJsPropSetDyn(o, k, v) -> expr v; text "] = "; expr k; text "["; expr o
            | SStoreBox(b, v) -> emit "store_box("; text ")"; expr v; text ", "; expr b
        | TermAt(d, t) ->
            match t with
            | TSeq(ss, b) ->
                term d b
                for s in List.rev ss do text "\n"; work.Push(Statement s); work.Push(Indent d)
            | TSeqTerm(a, b) -> term d b; text "\n"; term d a
            | TIfTaggedBool(c, a, b) | TIfRawBool(c, a, b) ->
                indent d; emit (match t with TIfTaggedBool _ -> "if[js-bool] " | _ -> "if[raw-bool] ")
                term (d + 1) b; text "else\n"; work.Push(Indent d); text "\n"
                term (d + 1) a; text " then\n"; expr c
            | TBlock b | TLoop b ->
                indent d; emit (match t with TBlock _ -> "block {\n" | _ -> "loop {\n")
                text "}"; work.Push(Indent d); text "\n"; term (d + 1) b
            | TBreak(n, xs) -> indent d; args (sprintf "break %d (" n) xs
            | TContinue(n, xs) -> indent d; args (sprintf "continue %d (" n) xs
            | TReturn xs -> indent d; args "return (" xs
            | TThrow(n, xs) -> indent d; args (sprintf "throw #%d(" n) xs
            | THalt x -> indent d; emit "halt "; expr x
            | TLetRec(fs, b) ->
                indent d; emit "letrec\n"
                term d b; text "in\n"; work.Push(Indent d); text "\n"
                separated "\n" (fun f -> work.Push(FunctionAt(d + 1, f))) fs
            | TTry(b, n, h) ->
                indent d; emit "try {\n"
                text "}"; work.Push(Indent d); text "\n"; term (d + 1) h
                text (sprintf "} catch (%s) {\n" (Ident.toLabel n)); work.Push(Indent d)
                text "\n"; term (d + 1) b
        | FunctionAt(d, f) ->
            indent d
            let rest = match f.Rest with Some r -> ", ..." + Ident.toLabel r | None -> ""
            emit (sprintf "%s(%s%s) =\n" (Ident.toLabel f.Name) (List.map Ident.toLabel f.Params |> String.concat ", ") rest)
            term (d + 1) f.Body

let writePrettyTerm writer indent t = writePretty writer indent (TermAt(0, t))

let private render indent token =
    use writer = new System.IO.StringWriter()
    writePretty writer indent token
    writer.ToString()

let prettyExpr e = render "" (Expression e)
let prettyStmt s = render "" (Statement s)
let prettyTerm indent t = render indent (TermAt(0, t))

let prettyFun (f: FunDef) : string =
    let rest = match f.Rest with Some r -> sprintf ", ...%s" (Ident.toLabel r) | None -> ""
    sprintf "fun %s(%s%s) =\n%s" (Ident.toLabel f.Name) (f.Params |> List.map Ident.toLabel |> String.concat ", ") rest (prettyTerm "  " f.Body)

let prettyModule (m: Module) : string =
    sprintf "main =\n%s" (prettyTerm "  " m.Main)
