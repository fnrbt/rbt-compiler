/// Isolated optimizer cases. Check the output iteratively, including the names and
/// operands of every surviving branch, rather than comparing/printing deep Exprs.
module TestCps.FSharpHighStackChecks

open System
open Js.IR
open Js.IR.Ident
open Js.IR.Types
module H = HighLang
module Opt = HighLangOptimize

let private check msg condition = if not condition then failwith msg
let private withEnv name value run =
    let previous = Environment.GetEnvironmentVariable name
    try
        Environment.SetEnvironmentVariable(name, value)
        run()
    finally Environment.SetEnvironmentVariable(name, previous)

let private unchanged depth =
    let spine leaf =
        let mutable e = H.Var(src leaf)
        for i = depth downto 1 do e <- H.Op(IXor W64, [H.Const(int64 i); e])
        e
    // The add/sub cancellation rule must inspect the last node before finding
    // inequality. Fixed-point comparison has to inspect the unchanged module.
    let a, b = spine "a", spine "b"
    let root = H.Op(IAdd W64, [a; H.Op(ISub W64, [H.Var(src "y"); b])])
    let inspect name expr =
        let mutable e = expr
        for i = 1 to depth do
            match e with
            | H.Op(IXor W64, [H.Lit(H.LInt n); tail]) when n = int64 i -> e <- tail
            | _ -> failwithf "incorrect unchanged operand at %d" i
        match e with H.Var v when v = src name -> () | _ -> failwith "changed terminal variable"
    match (Opt.optimizeModule { H.Main = root }).Main with
    | H.Op(IAdd W64, [l; H.Op(ISub W64, [H.Var y; r])]) when y = src "y" -> inspect "a" l; inspect "b" r
    | _ -> failwith "cancelled unequal deep operands"

let private aliases depth =
    let fsharp name args = H.SemanticBuiltin(H.semanticBuiltinRef SemanticDomains.FSharpSemantics name, args)
    let lower = "fsharp_string_to_lower"
    let plain, folded = "fsharp_string_starts_with_lit", "fsharp_string_starts_with_lower_lit"
    let name i = src (sprintf "alias%d" i)
    let test v = fsharp plain [H.Var v; H.Const 1L; H.Const 97L]
    let last = name depth
    // The handler binds the innermost alias again. It must not be rewritten,
    // and its occurrence must not keep the outer alias live.
    let mutable e = H.Try(test last, [13, [last], test last], Some(test last))
    for i = depth downto 1 do e <- H.Let([name i], H.Var(name (i-1)), e)
    let input = src "input"
    let source = fsharp "fsharp_string_trim" [H.Var input]
    e <- H.Let([name 0], fsharp lower [source], e)
    let verify expected v = function
        | H.SemanticBuiltin(b, [H.Var x; H.Lit(H.LInt 1L); H.Lit(H.LInt 97L)]) ->
            check "incorrect literal test, source, or semantics" (b.Domain = SemanticDomains.FSharpSemantics && b.Name = expected && x = v)
        | _ -> failwith "missing literal test"
    withEnv "JS_HL_LOWERCASE_LITERAL_TESTS" "1" (fun () ->
        match Opt.optimizeExpr e with
        | H.Let([temp], H.SemanticBuiltin(trim, [H.Var v]), H.Try(body, [13, [caught], handler], Some fallback)) ->
            check "lost source evaluation or incorrect temp identity" (v = input && trim.Name = "fsharp_string_trim" && temp = gen "alias0_source" && caught = last)
            verify folded temp body; verify plain last handler; verify folded temp fallback
        | _ -> failwith "retained alias, duplicated source, or lost handler")

let private chooseAndOrder depth =
    let a, b, fn = src "a", src "b", src "f"
    let mutable e = H.JsNewArray [H.Var a; H.RuntimeCall(H.Var fn, []); H.Var b; H.Set(a, H.Const 11L); H.Var a; H.Set(b, H.Const 22L)]
    // Evaluating a discarded arm during *compilation* would overflow signed division.
    let dead = H.Op(IDiv W64, [H.Const Int64.MinValue; H.Const -1L])
    for i = 1 to depth do
        e <- if i % 2 = 0 then H.IfTaggedBool(H.Lit(H.LBool false), dead, e) else H.IfRawBool(H.Const 1L, e, dead)
    match (Opt.optimizeModule { H.Main = e }).Main with
    | H.Let([u], H.Var a1, H.Let([v], H.RuntimeCall(H.Var f, []), H.Let([w], H.Var b1,
            H.Let([z], H.Set(a2, H.Lit(H.LInt 11L)), H.JsNewArray [H.Var u'; H.Var v'; H.Var w'; H.Var z'; H.Var a3; H.Set(b2, H.Lit(H.LInt 22L))])))) ->
        check "incorrect effect order, variable save, or result reference" (a1 = a && a2 = a && a3 = a && b1 = b && b2 = b && f = fn && u = u' && v = v' && w = w' && z = z')
        let prefix = "__ordered_operand_"
        let mutable expected = Int32.Parse(u.Name.Substring(prefix.Length))
        for n in [u; v; w; z] do
            check "incorrect order-temp identity" (n = src (prefix + string expected))
            expected <- expected + 1
    | _ -> failwith "discarded an effect, saved a variable after its last write, or skipped a save"

let private mixedAnd depth =
    let name i = src (string i)
    let mutable cond = H.Var(name depth)
    for i = depth - 1 downto 0 do
        cond <- if i % 2 = 0 then H.IfRawBool(H.Var(name i), cond, H.Const 0L) else H.IfTaggedBool(H.Var(name i), cond, H.Lit(H.LBool false))
    let step = H.Set(src "result", H.Const 7L)
    match Opt.optimizeExpr (H.Loop(H.IfRawBool(cond, H.Seq(step, H.Continue 0), H.Break(0, [])))) with
    | H.Loop body ->
        let mutable cur = body
        for i = 0 to depth do
            let raw = min i (depth - 1) % 2 = 0
            match cur with
            | H.IfRawBool(H.Var v, next, H.Break(0, [])) when raw && v = name i -> cur <- next
            | H.IfTaggedBool(H.Var v, next, H.Break(0, [])) when not raw && v = name i -> cur <- next
            | _ -> failwithf "reordered or changed condition %d" i
        match cur with
        | H.Seq(H.Set(x, H.Lit(H.LInt 7L)), H.Continue 0) when x = src "result" -> ()
        | _ -> failwith "incorrect loop body or exit"
    | _ -> failwith "lost loop"

let private scopedInlining depth =
    let p, f, outer = src "p", src "f", src "outer"
    // The binder's RHS still sees the parameter; the body sees the new p.
    let mutable body = H.Let([p], H.Var p, H.Var p)
    for i = depth downto 1 do body <- H.Op(IXor W64, [H.Const(int64 i); body])
    let calls = H.Seq(H.RuntimeCall(H.Var f, [H.Var outer]), H.PlainClosureCall(H.Var f, [H.Var p]))
    let input = H.LetRec([f, H.Params.plain [p], None, body], calls)
    withEnv "JS_HL_INLINE_MAX_NODES" (string Int32.MaxValue) (fun () ->
        match Opt.optimizeExpr input with
        | H.LetRec([name, ps, None, _], H.Seq(inlined, H.PlainClosureCall(H.Var remaining, [H.Var argument]))) ->
            check "capture conflict inlined, pruned definition, or lost parameter" (name = f && ps.Args = [p] && remaining = f && argument = p)
            let mutable e = inlined
            for i = 1 to depth do
                match e with
                | H.Op(IXor W64, [H.Lit(H.LInt n); tail]) when n = int64 i -> e <- tail
                | _ -> failwithf "incorrect inlined body at %d" i
            match e with
            | H.Let([binder], H.Var rhs, H.Var reference) when binder = p && rhs = outer && reference = p -> ()
            | _ -> failwith "substitution crossed a shadowing binder"
        | _ -> failwith "incorrect scoped inline decisions")

let cases : (string * (int -> unit)) list =
    [ "fsharp-high-unchanged", unchanged
      "fsharp-lowercase-alias-scopes", aliases
      "fsharp-dead-arm-order", chooseAndOrder
      "fsharp-short-circuit-mixed", mixedAnd
      "fsharp-inline-scopes", scopedInlining ]
