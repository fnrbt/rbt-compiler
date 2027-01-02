/// CPS IR Types and Utilities
/// CPS (Continuation-Passing Style) intermediate representation
///
/// CPS is produced by CpsEmit (from SSA) via Pipeline.
/// Consumed by Linearity and LowerToLowIR.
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
    | CpsLetLoad of var: Ident * width: Width * kind: LoadKind * ptr: CpsValue * body: CpsExpr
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
    | CpsLetJsNewArray of var: Ident * elems: CpsValue list * body: CpsExpr
    | CpsLetFuncAddr of var: Ident * funcName: Ident * body: CpsExpr
    | CpsLetICGet of var: Ident * obj: CpsValue * propHash: int64 * icDataAddr: int64 * body: CpsExpr

    // Continuation definition and application
    | CpsLetCont of name: Ident * params: Ident list * kind: LambdaKind * contBody: CpsExpr * body: CpsExpr
    | CpsAppCont of cont: Ident * args: CpsValue list

    // Conditional
    | CpsIfTaggedBool of cond: CpsValue * thn: CpsExpr * els: CpsExpr
    | CpsIfRawBool of cond: CpsValue * thn: CpsExpr * els: CpsExpr

    // Calls (no return; continuation is explicit)
    | CpsAppFun of func: Ident * args: CpsValue list * cont: Ident
    | CpsAppFunIndirect of addr: CpsValue * args: CpsValue list * cont: Ident
    | CpsAppJsFun of func: Ident * args: CpsValue list * cont: Ident
    | CpsAppJsFunIndirect of addr: CpsValue * args: CpsValue list * cont: Ident
    | CpsAppJsClosure of closure: CpsValue * args: CpsValue list * cont: Ident
    | CpsAppInternalClosure of closure: CpsValue * args: CpsValue list * cont: Ident

    // Exception handling (regions, not edges)
    | CpsPushCatch of handler: Ident * body: CpsExpr
    | CpsPopCatch of body: CpsExpr
    | CpsTry of body: CpsExpr
             * catches: (int * Ident list * CpsExpr) list
             * catchAll: CpsExpr option
    | CpsThrow of tag: int * payload: CpsValue list

    // Symmetric continuation tiering (guard fail / OSR-up / deopt-down)
    | CpsGuard of cond: CpsValue * siteId: int * liveArgs: CpsValue list * body: CpsExpr
    | CpsTransfer of siteId: int * liveArgs: CpsValue list

    // Mutually recursive local functions
    | CpsLetRec of CpsFunDef list * CpsExpr

    // Halt (function return)
    | CpsHalt of CpsValue

/// CPS function definition
and CpsFunDef = {
    Name: Ident
    /// [this]? @ [env]? @ ordinary parameters @ lambda-lifted captures, as `Conv` states.
    Params: Ident list
    /// Which leading parameters are the receiver / the closure environment.
    Conv: FunConv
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

// Indentation is a depth, not a growing string retained by each pending arm.
// The sink owns buffering: dumps can stream, while prettyExpr keeps its string API.
type private PrintFrame<'expr> =
    | PrintNode of depth: int * expr: 'expr
    | PrintIndented of depth: int * text: string
    | PrintText of string

type internal ExprPrinter<'expr>(writer: System.IO.TextWriter, indent: string) =
    let work = System.Collections.Generic.Stack<PrintFrame<'expr>>()
    let spaces = Array.create 128 ' '
    let writeIndent depth =
        writer.Write(indent)
        let mutable remaining = depth * 2
        while remaining > 0 do
            let chunk = min remaining spaces.Length
            writer.Write(spaces, 0, chunk)
            remaining <- remaining - chunk

    member _.Text(text: string) = writer.Write(text)
    member _.PushText(text) = work.Push(PrintText text)
    member _.PushIndented(depth, text) = work.Push(PrintIndented(depth, text))
    member _.PushNode(depth, expr) = work.Push(PrintNode(depth, expr))
    member _.Next(depth, body, header: string) =
        writer.Write(header)
        writer.Write('\n')
        work.Push(PrintNode(depth, body))
    member _.Split(depth, header: string, first, divider, secondDepth, second) =
        writer.Write(header)
        writer.Write('\n')
        work.Push(PrintNode(secondDepth, second))
        work.Push(PrintIndented(depth, divider))
        work.Push(PrintNode(depth + 1, first))
    member _.Run(root, visit) =
        work.Push(PrintNode(0, root))
        while work.Count > 0 do
            match work.Pop() with
            | PrintText text -> writer.Write(text)
            | PrintIndented(depth, text) ->
                writeIndent depth
                writer.Write(text)
            | PrintNode(depth, node) ->
                writeIndent depth
                visit depth node

let prettyValue (v: CpsValue) : string =
    match v with
    | CpsConst n -> string n
    | CpsVar x -> Ident.toLabel x

let writePrettyExpr (writer: System.IO.TextWriter) indent (e: CpsExpr) =
    let p = ExprPrinter<CpsExpr>(writer, indent)
    let values args = args |> List.map prettyValue |> String.concat ", "
    let names args = args |> List.map Ident.toLabel |> String.concat ", "
    let label = Ident.toLabel
    p.Run(e, fun depth node ->
        match node with
        | CpsLetVal(x, v, body) ->
            p.Next(depth, body, sprintf "let %s = %s" (label x) (prettyValue v))
        | CpsLetPrim(x, prim, args, body) ->
            let primStr =
                match prim with
                | CpsOp op -> sprintf "%A" op
                | CpsJsOp op -> sprintf "%A" op
                | CpsBuiltin n -> n
                | CpsSemanticBuiltin builtin -> sprintf "%s:%s" (HighLang.semanticDomainName builtin.Domain) builtin.Name
                | CpsIntrinsic i -> sprintf "%A" i
            p.Next(depth, body, sprintf "let %s = %s(%s)" (label x) primStr (values args))
        | CpsLetCont(name, pars, kind, contBody, body) ->
            let kindStr = match kind with OneShot -> "oneshot" | Escaping -> "escaping"
            p.Split(depth, sprintf "letcont[%s] %s(%s) =" kindStr (label name) (names pars), contBody, "in\n", depth, body)
        | CpsAppCont(cont, args) -> p.Text(sprintf "%s(%s)" (label cont) (values args))
        | CpsIfTaggedBool(c, t, f) ->
            p.Split(depth, sprintf "if[js-bool] %s then" (prettyValue c), t, "else\n", depth + 1, f)
        | CpsIfRawBool(c, t, f) ->
            p.Split(depth, sprintf "if[raw-bool] %s then" (prettyValue c), t, "else\n", depth + 1, f)
        | CpsAppFun(f, args, k) -> p.Text(sprintf "call %s(%s) -> %s" (label f) (values args) (label k))
        | CpsLetRec(funs, body) ->
            p.Text("letrec\n")
            p.PushNode(depth, body)
            p.PushIndented(depth, "in\n")
            p.PushText("\n")
            let mutable separator = false
            for f in List.rev funs do
                if separator then p.PushText("\n")
                p.PushNode(depth + 2, f.Body)
                p.PushIndented(depth + 1, sprintf "fun %s(%s) =\n" (label f.Name) (names f.Params))
                separator <- true
        | CpsHalt v -> p.Text(sprintf "halt %s" (prettyValue v))
        | CpsTry(body, catches, catchAll) ->
            p.Text("try {\n")
            match catchAll with
            | Some h ->
                p.PushNode(depth + 1, h)
                p.PushIndented(depth, "catch_all:\n")
            | None -> ()
            for tag, pars, h in List.rev catches do
                p.PushNode(depth + 1, h)
                p.PushIndented(depth, sprintf "catch #%d(%s):\n" tag (names pars))
            p.PushIndented(depth, "} ")
            p.PushNode(depth + 1, body)
        | CpsThrow(tag, payload) -> p.Text(sprintf "throw #%d(%s)" tag (values payload))
        | CpsGuard(cond, siteId, liveArgs, body) ->
            p.Next(depth, body, sprintf "guard %s else transfer #%d(%s)" (prettyValue cond) siteId (values liveArgs))
        | CpsTransfer(siteId, liveArgs) ->
            p.Text(sprintf "transfer #%d(%s)" siteId (values liveArgs))
        | CpsLetLoad(x, w, _, ptr, body) ->
            p.Next(depth, body, sprintf "let %s = load[%A] %s" (label x) w (prettyValue ptr))
        | CpsStore(w, ptr, v, body) ->
            p.Next(depth, body, sprintf "store[%A] %s <- %s" w (prettyValue ptr) (prettyValue v))
        | CpsLetMakeClosure(x, fn, caps, body) ->
            p.Next(depth, body, sprintf "let %s = closure(%s, [%s])" (label x) (label fn) (values caps))
        | CpsLetFuncAddr(x, fn, body) -> p.Next(depth, body, sprintf "let %s = &%s" (label x) (label fn))
        | CpsLetJsNewArray(x, elems, body) -> p.Next(depth, body, sprintf "let %s = [%s]" (label x) (values elems))
        | CpsLetJsPropGet(x, obj, prop, body) ->
            p.Next(depth, body, sprintf "let %s = %s.%s" (label x) (prettyValue obj) prop)
        | CpsPushCatch(handler, body) -> p.Next(depth, body, sprintf "push_catch %s" (label handler))
        | CpsPopCatch body -> p.Next(depth, body, "pop_catch")
        | CpsLetJsPropGetDyn(x, obj, key, body) ->
            p.Next(depth, body, sprintf "let %s = %s[%s]" (label x) (prettyValue obj) (prettyValue key))
        | CpsJsPropSet(obj, prop, v, body) ->
            p.Next(depth, body, sprintf "%s.%s = %s" (prettyValue obj) prop (prettyValue v))
        | CpsJsPropSetDyn(obj, key, v, body) ->
            p.Next(depth, body, sprintf "%s[%s] = %s" (prettyValue obj) (prettyValue key) (prettyValue v))
        | CpsLetICGet(x, obj, hash, _, body) ->
            p.Next(depth, body, sprintf "let %s = ic_get(%s, 0x%X)" (label x) (prettyValue obj) hash)
        | CpsLetAllocBox(x, init, body) -> p.Next(depth, body, sprintf "let %s = alloc_box(%s)" (label x) (prettyValue init))
        | CpsLetLoadBox(x, bx, body) -> p.Next(depth, body, sprintf "let %s = load_box(%s)" (label x) (prettyValue bx))
        | CpsStoreBox(bx, v, body) -> p.Next(depth, body, sprintf "store_box %s <- %s" (prettyValue bx) (prettyValue v))
        | CpsLetEnvGet(x, slot, body) -> p.Next(depth, body, sprintf "let %s = env[%d]" (label x) slot)
        | CpsAppFunIndirect(addr, args, k) ->
            p.Text(sprintf "call_indirect %s(%s) -> %s" (prettyValue addr) (values args) (label k))
        | CpsAppJsFun(f, args, k) -> p.Text(sprintf "call[receiver] %s(%s) -> %s" (label f) (values args) (label k))
        | CpsAppJsFunIndirect(addr, args, k) ->
            p.Text(sprintf "call_indirect[receiver] %s(%s) -> %s" (prettyValue addr) (values args) (label k))
        | CpsAppJsClosure(clo, args, k) ->
            p.Text(sprintf "closure_call[receiver] %s(%s) -> %s" (prettyValue clo) (values args) (label k))
        | CpsAppInternalClosure(clo, args, k) ->
            p.Text(sprintf "internal_closure_call %s(%s) -> %s" (prettyValue clo) (values args) (label k)))

let prettyExpr (indent: string) (e: CpsExpr) : string =
    use writer = new System.IO.StringWriter()
    writePrettyExpr writer indent e
    writer.ToString()
