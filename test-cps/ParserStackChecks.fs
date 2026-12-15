module TestCps.ParserStackChecks

module A = Js.Lang.Ast
module P = Js.Lang.Parser

let private fail label index = failwithf "%s: wrong node/order at %d" label index

let private directivePrefix depth =
    let source = System.String.Concat(Array.create depth "'use strict';") + "import.meta;"
    let program = P.parseModule "file:///stack.js" source
    let mutable rest = program
    for i = 1 to depth do
        match rest with
        | A.SUseStrict :: tail -> rest <- tail
        | _ -> fail "directive-prefix" i
    match rest with
    | [A.SSyntheticDecl("%importMeta", _); A.SExpr(A.EComma [A.EVar "%importMeta"])] -> ()
    | _ -> failwith "module metadata was inserted before the directive prefix"

let private unaryAndExponent depth =
    let prefix = System.String('!', depth)
    match P.parse ("(" + prefix + "x)**" + System.String.Join("**", Array.create depth "2") + ";") with
    | [A.SExpr expression] ->
        let mutable term = expression
        for i = 1 to depth do
            match term with
            | A.EBinary(A.Exp, left, right) ->
                if i = 1 then
                    let mutable operand = left
                    for j = 1 to depth do
                        match operand with
                        | A.EUnary(A.Not, next) -> operand <- next
                        | _ -> fail "unary-prefix" j
                    match operand with A.EVar "x" -> () | _ -> failwith "unary base changed"
                else
                    match left with A.ENumber 2. -> () | _ -> fail "exponent operand" i
                term <- right
            | _ -> fail "right-associated exponent" i
        match term with A.ENumber 2. -> () | _ -> failwith "exponent tail changed"
    | _ -> failwith "expected one exponent expression"

let private newChain depth =
    let source = System.String.Concat(Array.create depth "new ") + "Ctor();"
    match P.parse source with
    | [A.SExpr expression] ->
        let mutable term = expression
        for i = 1 to depth do
            match term with
            | A.ENew(inner, []) -> term <- inner
            | _ -> fail "new-constructor association" i
        match term with A.EVar "Ctor" -> () | _ -> failwith "constructor base changed"
    | _ -> failwith "expected one new expression"

let private groupingAndDiagnostic (_depth: int) =
    match P.parse "((1)+(2)); ((x)=>x)(1);" with
    | [A.SExpr(A.EBinary(A.Add, A.ENumber 1., A.ENumber 2.));
       A.SExpr(A.ECall(A.EArrowFunction(["x"], _), [A.ENumber 1.]))] -> ()
    | _ -> failwith "nested grouping or arrow syntax changed"
    match P.parse "(a=(b), c={x:(d)}, e=[(f)])=>a; (a=(b));" with
    | [A.SExpr(A.EArrowFunction(["a"; "c"; "e"], _));
       A.SExpr(A.EAssign(A.EVar "a", A.EVar "b"))] -> ()
    | _ -> failwith "arrow defaults or nested delimiters confused with grouping"
    match P.parse "a+b*c==d||e??f;" with
    | [A.SExpr(
        A.EBinary(A.NullCoalesce,
            A.EBinary(A.Or,
                A.EBinary(A.Eq,
                    A.EBinary(A.Add, A.EVar "a",
                        A.EBinary(A.Mul, A.EVar "b", A.EVar "c")),
                    A.EVar "d"),
                A.EVar "e"),
            A.EVar "f"))] -> ()
    | _ -> failwith "binary operator precedence changed"
    match P.parse "a in b instanceof c == d & e ^ f | g && h || i ?? j;" with
    | [A.SExpr(
        A.EBinary(A.NullCoalesce,
            A.EBinary(A.Or,
                A.EBinary(A.And,
                    A.EBinary(A.BitOr,
                        A.EBinary(A.BitXor,
                            A.EBinary(A.BitAnd,
                                A.EBinary(A.Eq,
                                    A.EBinary(A.InstanceOf,
                                        A.EBinary(A.In, A.EVar "a", A.EVar "b"),
                                        A.EVar "c"),
                                    A.EVar "d"),
                                A.EVar "e"),
                            A.EVar "f"),
                        A.EVar "g"),
                    A.EVar "h"),
                A.EVar "i"),
            A.EVar "j"))] -> ()
    | _ -> failwith "relational, equality, bitwise or logical precedence changed"
    match P.parse "a-b-c*d/e; -a**b**c;" with
    | [A.SExpr(A.EBinary(A.Sub,
          A.EBinary(A.Sub, A.EVar "a", A.EVar "b"),
          A.EBinary(A.Div,
              A.EBinary(A.Mul, A.EVar "c", A.EVar "d"),
              A.EVar "e")));
       A.SExpr(A.EBinary(A.Exp,
           A.EUnary(A.Neg, A.EVar "a"),
           A.EBinary(A.Exp, A.EVar "b", A.EVar "c")))] -> ()
    | _ -> failwith "noncommutative associativity or exponent/unary grouping changed"
    try
        P.parse "var x = (1 + );" |> ignore
        failwith "invalid expression accepted"
    with
    | ex when ex.Message.Contains("Unexpected token TRParen at line 1 col 14") -> ()

let private identifierNames (_depth: int) =
    match P.parse "({null:r._A.null, get break(){return 1}, set true(v){}, get(){}, async false(){}, *continue(){}});" with
    | [A.SExpr(A.EObject [
          A.PropName "null", A.EProperty(A.EProperty(A.EVar "r", "_A"), "null")
          A.PropGetter "break", A.EFunction(_, [], _)
          A.PropSetter "true", A.EFunction(_, ["v"], _)
          A.PropName "get", A.EFunction(_, [], _)
          A.PropName "false", A.EAsyncFunction(_, [], _)
          A.PropName "continue", A.EGeneratorFunction(_, [], _) ])] -> ()
    | _ -> failwith "property keys, accessors, or method kinds were not preserved"
    match P.parse "class C { get break(){return 1} set break(x){} static(){} static async(){} }" with
    | [A.SSeq statements] ->
        match statements |> List.tryPick (function
            | A.SExpr(A.ECall(A.EIntrinsic A.ClassDefineMembers, [A.EVar "C"; A.EArray groups])) -> Some groups
            | _ -> None) with
        | Some [A.ENumber 0.; A.EString "static"; A.EFunction _; A.EUndefined
                A.ENumber 2.; A.EString "break"; A.EFunction(_, [], _); A.EFunction(_, ["x"], _)
                A.ENumber 1.; A.EString "async"; A.EFunction _; A.EUndefined] -> ()
        | _ -> failwith "class accessor was not installed on the prototype with both halves"
    | _ -> failwith "expected class definition"
    match P.parse "const {true:t}=v; new ns.false(); async function f(){return ns?.break(await x).null}" with
    | [A.SSeq [A.SSyntheticDecl(_, A.EVar "v"); A.SConst("t", A.EProperty(_, "true"))]
       A.SExpr(A.ENew(A.EProperty(A.EVar "ns", "false"), []))
       A.SAsyncFunction("f", _, body)]
        when List.exists (function
            | A.SReturn(Some(A.ETernary(_, _, A.EProperty(A.ECall(A.EProperty(A.EVar "ns", "break"), _), "null")))) -> true
            | _ -> false) body -> ()
    | _ -> failwith "destructuring, constructor or optional-chain property key changed"
    for invalid in ["({null})"; "const {break}=v"; "({'get' null(){}})"; "({async\nnull(){}})"
                    "({\\u0067et null(){}})"; "class C { \\u0061sync true(){} }"] do
        let accepted = try P.parse invalid |> ignore; true with _ -> false
        if accepted then failwithf "accepted reserved shorthand or invalid modifier: %s" invalid

let private argumentsScan depth =
    // Token filtering is only a negative witness. An escaped reference in a
    // default counts, while a reference inside an ordinary child function does not.
    match P.parse "function outer(x){function child(y){return arguments[0]}return x} function defaults(x=\\u0061rguments[0]){return x}" with
    | [A.SFunction("outer", ["x"], outer); A.SFunction("defaults", ["...arguments"], _)]
        when List.exists (function A.SFunction("child", ["...arguments"], _) -> true | _ -> false) outer -> ()
    | _ -> failwith "arguments detection crossed a function boundary or skipped a default parameter"
    let source =
        "function f(x){'use strict';return x"
        + System.String.Concat(Array.create depth "+x")
        + "+arguments;}"
    match P.parse source with
    | [A.SFunction("f", ["...arguments"], body)] ->
        let mutable directiveSeen = false
        let mutable aliasSeen = false
        for statement in body do
            match statement with
            | A.SUseStrict -> directiveSeen <- true
            | A.SVar("x", Some(A.EIndex(A.EVar "arguments", A.ENumber 0.))) ->
                if not directiveSeen then failwith "argument alias hid the strict directive"
                aliasSeen <- true
            | _ -> ()
        if not aliasSeen then failwith "free arguments did not create the named-parameter alias"
        let mutable term =
            match List.tryPick (function A.SReturn(Some expr) -> Some expr | _ -> None) body with
            | Some expr -> expr
            | None -> failwith "function return missing"
        match term with
        | A.EBinary(A.Add, left, A.EVar "arguments") -> term <- left
        | _ -> failwith "arguments use lost from function return"
        for i = 1 to depth do
            match term with
            | A.EBinary(A.Add, left, A.EVar "x") -> term <- left
            | _ -> fail "argument scan operands" i
        match term with A.EVar "x" -> () | _ -> failwith "argument expression base changed"
    | _ -> failwith "expected rewritten function arguments"

let private assignments depth =
    let names = Array.init depth (fun i -> "x" + string i)
    let source = System.String.Join("=", names) + "=value;"
    match P.parse source with
    | [A.SExpr expression] ->
        let mutable term = expression
        for i = 0 to depth - 1 do
            match term with
            | A.EAssign(A.EVar name, right) when name = names.[i] -> term <- right
            | _ -> fail "right-associated assignment" i
        match term with A.EVar "value" -> () | _ -> failwith "assignment tail changed"
    | _ -> failwith "expected one assignment expression"

let private labels depth =
    let source = System.String.Concat(Array.init depth (fun i -> "l" + string i + ":")) + "x;"
    match P.parse source with
    | [statement] ->
        let mutable term = statement
        for i = 0 to depth - 1 do
            match term with
            | A.SLabel(name, next) when name = "l" + string i -> term <- next
            | _ -> fail "labeled-statement order" i
        match term with A.SExpr(A.EVar "x") -> () | _ -> failwith "label body changed"
    | _ -> failwith "expected one labeled statement"

let private destructuring depth =
    let source = "let " + System.String('[', depth) + "x" + System.String(']', depth) + " = values;"
    match P.parse source with
    | [A.SSeq statements] ->
        let mutable count = 0
        let mutable found = false
        for statement in statements do
            match statement with
            | A.SSyntheticDecl(_, A.EBuiltinCall("iter_take", _)) -> count <- count + 1
            | A.SLet("x", Some(A.EIndex _)) -> found <- true
            | _ -> fail "destructuring declarations" count
        if count <> depth || not found then failwith "nested destructuring arity/order changed"
    | _ -> failwith "expected a desugared destructuring declaration"

let private optionalAwaitTail depth =
    let source = "async function f(){return x?.m(await y)" + System.String.Concat(Array.create depth ".p") + ";}"
    match P.parse source with
    | [A.SAsyncFunction("f", _, body)] ->
        let mutable expression =
            match List.tryPick (function A.SReturn(Some(A.ETernary(_, _, direct))) -> Some direct | _ -> None) body with
            | Some value -> value
            | None -> failwith "await-bearing optional call did not use a direct conditional"
        for i = 1 to depth do
            match expression with
            | A.EProperty(next, "p") -> expression <- next
            | _ -> fail "optional member tail" i
        match expression with
        | A.ECall(A.EProperty(A.EVar "x", "m"), [A.EAwait(A.EVar "y")]) -> ()
        | _ -> failwith "optional member receiver or await argument changed"
    | _ -> failwith "expected an async function"

let private superMethod depth =
    let source = "class C extends B { m(){ return super.x" + System.String.Concat(Array.create depth "+1") + "; } }"
    let program = P.parse source
    let members =
        [ for statement in program do
            match statement with
            | A.SSeq items -> yield! items
            | other -> yield other ]
        |> List.tryPick (function
            | A.SExpr(A.ECall(A.EIntrinsic A.ClassDefineMembers, [A.EVar "C"; A.EArray members])) -> Some members
            | _ -> None)
    match members with
    | Some [A.ENumber 0.; A.EString "m"; A.EFunction(_, _, body); A.EUndefined] ->
        let mutable term =
            match List.tryPick (function A.SReturn(Some expr) -> Some expr | _ -> None) body with
            | Some value -> value
            | None -> failwith "method return missing"
        for i = 1 to depth do
            match term with
            | A.EBinary(A.Add, left, A.ENumber 1.) -> term <- left
            | _ -> fail "class method associativity" i
        match term with
        | A.EProperty(A.EBuiltinCall("js_object_get_prototype_static", [A.EProperty(A.EVar "C", "prototype")]), "x") -> ()
        | _ -> failwith "super lookup was not rewritten to the inherited prototype"
    | _ -> failwith "expected one class method"

let private nestedCalls depth =
    let source = System.String.Concat(Array.create depth "f(") + "x" + System.String(')', depth) + ";"
    match P.parse source with
    | [A.SExpr expression] ->
        let mutable term = expression
        for i = 1 to depth do
            match term with
            | A.ECall(A.EVar "f", [arg]) -> term <- arg
            | _ -> fail "nested-call argument" i
        match term with A.EVar "x" -> () | _ -> failwith "nested-call base changed"
    | _ -> failwith "expected one nested-call expression"

let private nestedTernary depth =
    let source = System.String.Concat(Array.create depth "x?") + "last"
                 + System.String.Concat(Array.create depth ":y") + ";"
    match P.parse source with
    | [A.SExpr expression] ->
        let mutable term = expression
        for i = 1 to depth do
            match term with
            | A.ETernary(A.EVar "x", thenExpr, A.EVar "y") -> term <- thenExpr
            | _ -> fail "nested-ternary branch" i
        match term with A.EVar "last" -> () | _ -> failwith "nested-ternary base changed"
    | _ -> failwith "expected one nested-ternary expression"

let private nestedGrouping depth =
    let source = System.String('(', depth) + "x" + System.String(')', depth) + ";"
    match P.parse source with
    | [A.SExpr(A.EVar "x")] -> ()
    | _ -> failwith "grouped nesting changed expression"

let cases : (string * (int -> unit)) list =
    [ "parser-directive-prefix", directivePrefix
      "parser-arguments-scan", argumentsScan
      "parser-new-chain", newChain
      "parser-grouping-diagnostic", groupingAndDiagnostic
      "parser-identifier-names", identifierNames
      "parser-unary-exponent", unaryAndExponent
      "parser-assignment-chain", assignments
      "parser-label-chain", labels
      "parser-nested-destructuring", destructuring
      "parser-optional-await-tail", optionalAwaitTail
      "parser-nested-calls", nestedCalls
      "parser-nested-ternary", nestedTernary
      "parser-nested-grouping", nestedGrouping
      "parser-super-method", superMethod ]
