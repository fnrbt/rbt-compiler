module TestCps.ParserNestedStackChecks

open System.Text
module A = Js.Lang.Ast
module P = Js.Lang.Parser

// Each layer crosses statement -> expression -> function body -> statement,
// then block -> for -> try -> function declaration -> the next layer.
let private mixedStatementsAndFunctions depth =
    let source = StringBuilder()
    for i = 0 to depth - 1 do
        source.Append("if ((function(v){return v;})(flag").Append(i)
              .Append(") ? yes").Append(i).Append(" : no").Append(i)
              .Append(") { for (; keep").Append(i)
              .Append("; ) { try { function f").Append(i).Append("() {") |> ignore
    source.Append("return done;") |> ignore
    for i = depth - 1 downto 0 do
        source.Append("} } catch (err").Append(i)
              .Append(") { 0; } finally { 1; } } }") |> ignore

    let mutable current =
        match P.parse (source.ToString()) with
        | [statement] -> statement
        | _ -> failwith "expected one outer if statement"
    for i = 0 to depth - 1 do
        match current with
        | A.SIf(
            A.ETernary(A.ECall(A.EFunction(None, ["v"], expressionBody), [A.EVar flag]),
                       A.EVar yesName, A.EVar noName),
            A.SBlock [A.SFor(None, Some(A.EVar keep), None,
                A.SBlock [A.STry([A.SFunction(fnName, [], functionBody)], catchName,
                                [A.SExpr(A.ENumber 0.)], Some [A.SExpr(A.ENumber 1.)])])], None)
            when flag = "flag" + string i && yesName = "yes" + string i
              && noName = "no" + string i && keep = "keep" + string i
              && fnName = "f" + string i && catchName = "err" + string i ->
            if not (List.exists (function A.SReturn(Some(A.EVar "v")) -> true | _ -> false) expressionBody) then
                failwithf "function-expression body changed at layer %d" i
            current <-
                match List.tryPick (function A.SIf _ as child -> Some child
                                             | A.SReturn _ as child -> Some child
                                             | _ -> None) functionBody with
                | Some child -> child
                | None -> failwithf "function-declaration body missing at layer %d" i
        | _ -> failwithf "mixed statement/expression nesting changed at layer %d" i
    match current with
    | A.SReturn(Some(A.EVar "done")) -> ()
    | _ -> failwith "innermost return changed"

// The location must still refer to the original late token when many suspended
// statement parses are pending. A second source must parse normally after failure.
let private lateDiagnosticAndRecovery depth =
    let source = StringBuilder()
    for _ = 1 to depth do source.Append("if (ok) {\n") |> ignore
    source.Append("  var x = (1 + );\n") |> ignore
    for _ = 1 to depth do source.Append("}\n") |> ignore
    let expected = sprintf "Unexpected token TRParen at line %d col 16" (depth + 1)
    let mutable actual = "<accepted invalid input>"
    try P.parse (source.ToString()) |> ignore
    with ex -> actual <- ex.Message
    if actual <> expected then failwithf "late parser diagnostic: expected %s, got %s" expected actual

    let recovered = P.parse "class Recovery { #value = 2; read(){ return this.#value; } }"
    let statements =
        match recovered with
        | [A.SSeq statements] -> statements
        | [statement] -> [statement]
        | _ -> failwith "unexpected class recovery program"
    if not (List.exists (function A.SFunction("Recovery", _, _) -> true | _ -> false) statements) then
        failwith "class declaration missing after failed parse"
    if not (List.exists (function A.SSyntheticDecl(_, A.ENumber _) -> true | _ -> false) statements) then
        failwith "private class declaration missing after failed parse"

let cases : (string * (int -> unit)) list =
    [ "parser-mixed-statements-and-functions", mixedStatementsAndFunctions
      "parser-late-diagnostic-recovery", lateDiagnosticAndRecovery ]
