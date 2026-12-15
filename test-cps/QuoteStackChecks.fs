/// Ordinary-stack QuoteLang fixtures: inspect HL directly, without running guest recursion.
module TestCps.QuoteStackChecks

open System
open Microsoft.FSharp.Quotations
open Microsoft.FSharp.Quotations.Patterns
open Js.IR
open Js.IR.Types

module H = HighLang
module Q = Js.QuoteLang.Compile
module L = StructLayout
module V = Js.Value.JsTypes

// PropertyGet of a static numeric property reads it *during lowering*. A
// wrapper or an inner worker cannot fake caller-thread execution here.
type ThreadProbe =
    static member Id = Environment.CurrentManagedThreadId

let private caller _ =
    let expected = int64 Environment.CurrentManagedThreadId
    let probe = <@ ThreadProbe.Id @> :> Expr
    match Q.compileGcQuotation probe, Q.compileStmtWithCtxOnCompilerStack "thread" Q.emptyCtx probe with
    | H.Lit(H.LInt a), (H.Return [H.Lit(H.LInt b)], _) when a = expected && b = expected -> ()
    | _ -> failwith "expression or statement compilation changed threads"

let private lets depth =
    let vars = Array.init depth (fun _ -> Var("shadow", typeof<int64>))
    let mutable input = Expr.Var vars.[depth - 1]
    for i = depth - 1 downto 0 do input <- Expr.Let(vars.[i], Expr.Value(int64 i), input)
    let mutable node = Q.compileGcQuotation input
    let mutable last = ValueNone
    for i = 0 to depth - 1 do
        match node with
        | H.Let([v], H.Lit(H.LInt n), rest) when n = int64 i && v.Kind = ValueSome ValueKind.Int && last <> ValueSome v ->
            last <- ValueSome v
            node <- rest
        | _ -> failwithf "incorrect quoted let at %d" i
    match node with
    | H.Var v when last = ValueSome v -> ()
    | _ -> failwith "quoted variable did not resolve to innermost binding"

let private statements depth =
    let v = Var("slot", typeof<int64>, true)
    let mutable input = Expr.Var v
    for i = depth downto 1 do input <- Expr.Sequential(Expr.VarSet(v, Expr.Value(int64 i)), input)
    let stmt, _ = Q.compileStmtWithCtxOnCompilerStack "sequence" Q.emptyCtx (Expr.Let(v, Expr.Value 0L, input))
    match stmt with
    | H.Let([slot], H.Lit(H.LInt 0L), sequence) ->
        let mutable node = sequence
        for i = 1 to depth do
            match node with
            | H.Seq(H.Seq(H.Set(dst, H.Lit(H.LInt n)), H.Lit(H.LInt 0L)), rest) when slot = dst && n = int64 i -> node <- rest
            | _ -> failwithf "misordered or returning sequence prefix %d" i
        match node with
        | H.Return [H.Var result] when result = slot -> ()
        | _ -> failwith "missing terminal return"
    | _ -> failwith "missing mutable local"

let private operands depth =
    let subtract =
        match <@ fun (x: int64) -> x - 7L @> :> Expr with
        | Lambda(_, Call(None, methodInfo, _)) -> methodInfo
        | _ -> failwith "missing subtraction template"
    let mutable input = Expr.Value 91L
    for i = depth downto 1 do input <- Expr.Call(subtract, [Expr.Value(int64 i); input])
    let mutable node = Q.compileGcQuotation input
    for i = 1 to depth do
        match node with
        | H.Op(ISub W64, [H.Lit(H.LInt n); rest]) when n = int64 i -> node <- rest
        | _ -> failwithf "wrong quotation operand order at %d" i
    match node with H.Lit(H.LInt 91L) -> () | _ -> failwith "missing subtraction base"

let private applications depth =
    let f = Var("invoke", typeof<int64 -> int64>)
    let mutable input = Expr.Value 31L
    for _ = 1 to depth do input <- Expr.Application(Expr.Var f, input)
    let ctx = { Q.emptyCtx with LocalFuncs = Set.singleton f.Name; FuncFreeVars = Map.ofList [f.Name, ["extra"]] }
    let mutable node = match Q.compileStmtWithCtxOnCompilerStack "applications" ctx input with H.Return [v], _ -> v | _ -> failwith "missing application return"
    for _ = 1 to depth do
        match node with
        | H.PlainClosureCall(H.Var head, [rest; H.Var extra]) when head = Ident.gen f.Name && extra = Ident.gen "extra" -> node <- rest
        | _ -> failwith "missing appended capture or wrong local-function identity"
    match node with H.Lit(H.LInt 31L) -> () | _ -> failwith "wrong application terminal"

let private curried _ =
    let x, y, z = Var("x", typeof<int64>), Var("x", typeof<int64>), Var("z", typeof<int64>)
    // Applying the first argument creates a Let. The second application crosses
    // it, replacing x in the body and in its argument. The third crosses y but
    // no longer crosses x: the *external* third argument must still be free.
    let fn = Expr.Lambda(x, Expr.Lambda(y, Expr.Lambda(z, Expr.NewTuple [Expr.Var x; Expr.Var y; Expr.Var z])))
    let input = List.fold (fun h arg -> Expr.Application(h, arg)) fn [Expr.Value 9L; Expr.Var x; Expr.Var x]
    match Q.compileGcQuotation input with
    | H.Let([last], H.Var externalVar, H.Let([tuple], H.SemanticBuiltin(b, [H.Lit(H.LInt 9L); H.Lit(H.LInt 9L); H.Var useLast]), H.Var ret))
        when b.Name = "NewRecord" && tuple = ret && tuple.Kind = ValueSome ValueKind.Ref && externalVar = Ident.gen x.Name && last = useLast -> ()
    | _ -> failwith "curried substitution crossed the wrong application or binder"

// Put the sole substituted occurrence underneath a deep chain of binders.
// Expr.Let checks the *value*, not the body, so building this fixture is
// linear. Rebuilding changed quotation parents instead would repeatedly ask
// FSharp.Core to type-check the entire remaining body.
let private literalBelowBinders depth =
    let literal, argument = Var("literal", typeof<int64>), Var("argument", typeof<int64>)
    let mutable body = Expr.IfThenElse(Expr.Value true, Expr.Var literal, Expr.Value -3L)
    for i = depth downto 1 do body <- Expr.Let(Var("local", typeof<int64>), Expr.Value(int64 i), body)
    let fn = Expr.Let(literal, Expr.Value 43L, Expr.Lambda(argument, body))
    let input = Expr.NewTuple [Expr.Application(fn, Expr.Value 0L); Expr.Value 5L]
    let terminal, _ = Q.compileStmtWithCtxOnCompilerStack "literal-below-binders" Q.emptyCtx input
    let mutable cursor =
        match terminal with
        | H.Return [H.Let([r], H.SemanticBuiltin(_, [H.Let([_], H.Lit(H.LInt 0L), tail); H.Lit(H.LInt 5L)]), H.Var ret)] when ret = r -> tail
        | _ -> failwith "wrong applied argument, tuple fields or return"
    for i = 1 to depth do
        match cursor with
        | H.Let([_], H.Lit(H.LInt n), rest) when n = int64 i -> cursor <- rest
        | _ -> failwithf "missing literal scope at binder %d" i
    match cursor with
    | H.IfRawBool(H.Lit(H.LInt 1L), H.Lit(H.LInt 43L), H.Lit(H.LInt -3L)) -> ()
    | _ -> failwith "wrong substituted leaf"

let private helperResultType depth =
    let param, helper = Var("parameter", typeof<int64>), Var("helper", typeof<int64 -> int64>)
    let mutable body = Expr.Var param
    // The FSharp.Core Application factory itself derives each lambda's full
    // type recursively. Keep that construction bounded; the input-depth spine
    // outside these alternating, constant-result-type leaves consists of Lets.
    for i = 12 downto 1 do
        body <- Expr.Application(Expr.Lambda(Var("applied", typeof<int64>), body), Expr.Value(-int64 i))
    for i = depth downto 1 do body <- Expr.Let(Var("scope", typeof<int64>), Expr.Value(int64 i), body)
    let input = Expr.Let(helper, Expr.Lambda(param, body), Expr.Application(Expr.Var helper, Expr.Value 3L))
    match Q.compileGcQuotation input with
    | H.LetRec([label, pars, None, compiled], H.PlainClosureCall(H.Var target, [H.Lit(H.LInt 3L)]))
        when target = label && label.Kind = ValueSome ValueKind.Int ->
        let mutable cursor = compiled
        let consume expected =
            match cursor with
            | H.Let([_], H.Lit(H.LInt n), rest) when n = expected -> cursor <- rest
            | _ -> failwithf "wrong helper binding %d" expected
        for i = 1 to depth do consume (int64 i)
        for i = 1 to 12 do consume (-int64 i)
        match cursor with H.Var x when pars.Args = [x] -> () | _ -> failwith "helper result is not the parameter"
    | _ -> failwith "lost local helper or declared result kind"

let private helpers _ =
    let f, g = Var("f", typeof<int64 -> int64>), Var("g", typeof<int64 -> int64>)
    let x, y = Var("x", typeof<int64>), Var("x", typeof<int64>)
    let call callee arg = Expr.Application(Expr.Var callee, arg)
    let recGroup = Expr.LetRecursive([f, Expr.Lambda(x, call g (Expr.Var x)); g, Expr.Lambda(y, call f (Expr.Var y))], call f (Expr.Value 23L))
    match Q.compileGcQuotation recGroup with
    | H.LetRec([fid, fp, None, H.PlainClosureCall(H.Var gCall, [H.Var xArg]); gid, gp, None, H.PlainClosureCall(H.Var fCall, [H.Var yArg])], H.PlainClosureCall(H.Var main, [H.Lit(H.LInt 23L)]))
        when fid = fCall && fid = main && gid = gCall && fp.Args = [xArg] && gp.Args = [yArg] && xArg <> yArg && fid.Kind = ValueSome ValueKind.Int -> ()
    | _ -> failwith "recursive helper labels, params or direct calls changed"
    let root = Var("root", typeof<Js.QuoteLang.JsHeap.Value>)
    let capture = Var("capture", typeof<int64 -> Js.QuoteLang.JsHeap.Value>)
    let quoted = Expr.Lambda(root, Expr.Let(capture, Expr.Lambda(x, Expr.Var root), Expr.Var capture))
    match Q.compileGcQuotation quoted with
    | H.Lambda(pars, None, H.LetRec([func, _, None, H.Var captured], H.Var returned))
        when pars.Args = [captured] && captured.Kind = ValueSome ValueKind.Value && func = returned -> ()
    | _ -> failwith "helper did not capture the enclosing traced binder"
    let raw = Var("raw", typeof<int64>)
    let escapes = Expr.Let(raw, Expr.Value 42L, Expr.LetRecursive([f, Expr.Lambda(x, call g (Expr.Var x)); g, Expr.Lambda(y, Expr.Var raw)], Expr.Var f))
    let previous = Environment.GetEnvironmentVariable "QL_RAW_CAPTURE_REPORT"
    let before = Q.rawCaptureFindings.Count
    try
        Environment.SetEnvironmentVariable("QL_RAW_CAPTURE_REPORT", null)
        let error = try Q.compileGcQuotation escapes |> ignore; "" with ex -> ex.Message
        if not (error.StartsWith("QuoteLang raw capture in 'quotelang-gc': escaping closure 'f' captures 'raw' : Int64,")) then
            failwithf "wrong transitive raw-capture diagnostic: %s" error
        Environment.SetEnvironmentVariable("QL_RAW_CAPTURE_REPORT", "1")
        Q.compileGcQuotation escapes |> ignore
        if Q.rawCaptureFindings.Count <> before + 1 || Q.rawCaptureFindings.[before] <> error then
            failwith "capture report differs from rejection or also reported the non-escaping sibling"
    finally
        Q.rawCaptureFindings.RemoveRange(before, Q.rawCaptureFindings.Count - before)
        Environment.SetEnvironmentVariable("QL_RAW_CAPTURE_REPORT", previous)

let private registrations depth =
    let fn, register, nameLiteral =
        match <@ fun (f: Js.QuoteLang.JsHeap.Value -> Js.QuoteLang.JsHeap.Value) ->
                    Js.QuoteLang.JsHeap.functionValue f (Js.QuoteLang.JsHeap.nameLiteral "key") @> :> Expr with
        | Lambda(f, Call(None, api, [_; Call(None, name, _)])) -> f, api, name
        | _ -> failwith "missing function registration template"
    let self = Var("receiver", typeof<Js.QuoteLang.JsHeap.Value>)
    let key, arg = Var("key", typeof<string>), Var("unit", typeof<unit>)
    let registration = Expr.Call(register, [Expr.Var fn; Expr.Call(nameLiteral, [Expr.Var key])])
    let apply = Expr.Application(Expr.Let(key, Expr.Value "key", Expr.Lambda(arg, registration)), Expr.Value((), typeof<unit>))
    let definition = Expr.Lambda(self, Expr.Var self)
    let wrap body =
        let mutable result = body
        for i = depth downto 1 do result <- Expr.Let(Var("local", typeof<int64>), Expr.Value(int64 i), result)
        Expr.Let(fn, definition, result)
    let previous = LowerToLowIR.preseedFunctionNames
    try
        match Q.compileGcQuotation (wrap apply) with
        | H.LetRec([id, pars, None, H.Var used], main) when pars.This = Some used && pars.Args.IsEmpty && used.Kind = ValueSome ValueKind.Value ->
            let mutable cursor = main
            for i = 1 to depth do
                match cursor with
                | H.Let([_], H.Lit(H.LInt n), rest) when n = int64 i -> cursor <- rest
                | _ -> failwithf "missing registration prefix %d" i
            match cursor with
            | H.Let([_], H.Lit(H.LInt 0L), H.Var registered) when id = registered -> ()
            | _ -> failwith "wrong callable value, name literal or applied argument"
        | _ -> failwith "lost JS receiver convention"
        let invalid = wrap (Expr.NewTuple [apply; Expr.Var fn])
        let error = try Q.compileGcQuotation invalid |> ignore; "" with ex -> ex.Message
        if not (error.Contains("cannot also be used as an F# function value")) then failwith "missing callable-convention error"
    finally
        LowerToLowIR.preseedFunctionNames <- previous

let private matches depth =
    let js, heap =
        match (<@ fun v -> V.jsVal v = V.Null @> :> Expr), (<@ fun v p -> V.heapVal v = V.Number p @> :> Expr) with
        | Lambda(_, jc), Lambda(_, Lambda(_, hc)) -> jc, hc
        | _ -> failwith "missing discriminator template"
    for isHeap, cond in [false, js; true, heap] do
        let mutable input = Expr.Value -7L
        for i = depth downto 1 do input <- Expr.IfThenElse(cond, Expr.Value(int64 i), input)
        let mutable node = Q.compileTypedQuotationOnCompilerStack "discriminator" input
        for i = 1 to depth do
            match isHeap, node with
            | false, H.IfRawBool(H.Op(ICmp(W64, Eq), [H.Op(IAnd W64, _); H.Lit(H.LInt tag)]), H.Lit(H.LInt n), rest)
                when tag = Tag.Null && n = int64 i -> node <- rest
            | true, H.IfRawBool(H.Op(ICmp(W64, Eq), [H.Load(W8, _, H.Var target); H.Lit(H.LInt tag)]), H.Let([bound], H.Var assigned, H.Lit(H.LInt n)), rest)
                when tag = HeapTag.Number && target = assigned && bound <> target && n = int64 i -> node <- rest
            | _ -> failwithf "incorrect discriminator arm %d" i
        match node with H.Lit(H.LInt -7L) -> () | _ -> failwith "incorrect match default"

let private named depth =
    let vars = Array.init depth (fun i -> Var(string i, typeof<int64>))
    let free = Var("outside", typeof<int64>)
    let body = Expr.NewTuple [Expr.Var free; Expr.Var vars.[depth - 1]]
    let mutable lambdas = body
    for i = depth - 1 downto 0 do lambdas <- Expr.Lambda(vars.[i], lambdas)
    let parameters, inner = NamedFunctions.extractLambdaParams lambdas
    parameters |> List.iteri (fun i v -> if v <> vars.[i] then failwith "reversed curried parameters")
    if parameters.Length <> depth || not (obj.ReferenceEquals(inner, body)) then failwith "wrong lambda body or arity"
    // Unknown constructs (including NewTuple) intentionally contribute no free variables.
    if not (NamedFunctions.freeVars lambdas).IsEmpty then failwith "unknown quotation no longer opaque"
    let mutable lets = Expr.Var free
    for i = depth - 1 downto 0 do lets <- Expr.Let(vars.[i], Expr.Value(int64 i), lets)
    if NamedFunctions.freeVars lets <> Set.singleton free then failwith "wrong named-function free-variable set"

type LayoutChild = { Byte: byte; [<L.TaggedValue>] Word: int64 }
type LayoutParent = { Byte: byte; Left: LayoutChild; Items: LayoutChild array; Right: LayoutChild }
type LayoutCycle = { Children: LayoutCycle array }

let private layouts depth =
    let mutable array = L.FixedArray(L.Prim L.Int16, 3)
    for _ = 1 to depth do array <- L.FixedArray(array, 1)
    let layout = L.computeLayout "fixed" ["prefix", L.Prim L.Int8, ValueKind.Int; "array", array, ValueKind.Int; "tail", L.Prim L.Int64, ValueKind.Int]
    if layout.Size <> 16 || layout.Alignment <> 8 || L.fieldOffset layout "array" <> 2 || L.fieldOffset layout "tail" <> 8 then failwith "wrong nested fixed-array layout"
    let parent = L.getStructLayout typeof<LayoutParent>
    match parent.Fields with
    | [_; left; items; right] ->
        match left.Type, items.Type, right.Type with
        | L.Struct a, L.Array(L.Struct b), L.Struct c when obj.ReferenceEquals(a,b) && obj.ReferenceEquals(b,c) && obj.ReferenceEquals(a, L.getStructLayout typeof<LayoutChild>) ->
            if a.Fields.[1].Kind <> ValueKind.Value || a.Fields.[1].Offset <> 8 || a.Size <> 16 || left.Offset <> 8 || items.Offset <> 24 || right.Offset <> 32 || parent.Size <> 48 then
                failwith "wrong nested reflected layout or tagged field"
        | _ -> failwith "reflected field metadata not shared"
    | _ -> failwith "wrong reflected field order"
    let err = try L.getStructLayout typeof<LayoutCycle> |> ignore; "" with ex -> ex.Message
    if not (err.StartsWith("Recursive type has no finite reflected layout:")) then failwith "missing reflection cycle diagnostic"

let private anonymousFunctions depth =
    let parameters = Array.init depth (fun _ -> Var("arg", typeof<int64>))
    let mutable input = Expr.Var parameters.[depth - 1]
    for i = depth - 1 downto 0 do input <- Expr.Lambda(parameters.[i], input)
    let mutable node = Q.compileGcQuotation input
    let mutable last = ValueNone
    for _ = 1 to depth do
        match node with
        | H.Lambda({ This = None; Args = [p] }, None, rest) when p.Kind = ValueSome ValueKind.Int && last <> ValueSome p ->
            last <- ValueSome p
            node <- rest
        | _ -> failwith "wrong nested lambda shape"
    match node with H.Var ret when last = ValueSome ret -> () | _ -> failwith "wrong curried result binder"
    let outer, inner = Var("outer", typeof<int64>), Var("inner", typeof<int64>)
    let bad = Expr.Lambda(outer, Expr.Lambda(inner, Expr.Var outer))
    let previous = Environment.GetEnvironmentVariable "QL_RAW_CAPTURE_REPORT"
    try
        Environment.SetEnvironmentVariable("QL_RAW_CAPTURE_REPORT", null)
        let err = try Q.compileGcQuotation bad |> ignore; "" with ex -> ex.Message
        if not (err.StartsWith("QuoteLang raw capture: anonymous closure (fun inner -> ...) captures 'outer' : Int64,")) then
            failwith "wrong escaping suffix or raw capture"
    finally
        Environment.SetEnvironmentVariable("QL_RAW_CAPTURE_REPORT", previous)

// Source order is the opposite of the direction in which the one raw capture
// must propagate. Only the first function escapes.
let private transitiveCaptures depth =
    let functions = Array.init depth (fun i -> Var("helper" + string i, typeof<int64 -> int64>))
    let raw = Var("payload", typeof<int64>)
    let bindings =
        functions |> Array.mapi (fun i f ->
            let p = Var("arg", typeof<int64>)
            let body = if i + 1 = depth then Expr.Var raw else Expr.Application(Expr.Var functions.[i+1], Expr.Var p)
            f, Expr.Lambda(p, body)) |> Array.toList
    let input = Expr.Let(raw, Expr.Value 37L, Expr.LetRecursive(bindings, Expr.Var functions.[0]))
    let previous = Environment.GetEnvironmentVariable "QL_RAW_CAPTURE_REPORT"
    try
        Environment.SetEnvironmentVariable("QL_RAW_CAPTURE_REPORT", null)
        let message = try Q.compileGcQuotation input |> ignore; "" with ex -> ex.Message
        if not (message.StartsWith("QuoteLang raw capture in 'quotelang-gc': escaping closure 'helper0' captures 'payload' : Int64,")) then
            failwith "forward helper dependencies lost their terminal capture"
    finally
        Environment.SetEnvironmentVariable("QL_RAW_CAPTURE_REPORT", previous)

// A field of type Prev[] keeps each real CLI struct a fixed size. The chain
// stresses reflection rather than a CLR limit on recursively embedded values
// or the depth of a single constructed generic type.
let private reflectedLayouts depth =
    let assembly = Reflection.Emit.AssemblyBuilder.DefineDynamicAssembly(Reflection.AssemblyName("QuoteLayoutDepth"), Reflection.Emit.AssemblyBuilderAccess.RunAndCollect)
    let types = assembly.DefineDynamicModule("layouts")
    let attr = Reflection.TypeAttributes.Public ||| Reflection.TypeAttributes.Sealed ||| Reflection.TypeAttributes.SequentialLayout
    let mutable previous = typeof<int64>
    for i = 1 to depth do
        let t = types.DefineType("Level" + string i, attr, typeof<ValueType>)
        t.DefineField("Child", previous.MakeArrayType(), Reflection.FieldAttributes.Public) |> ignore
        t.DefineField("Byte", typeof<byte>, Reflection.FieldAttributes.Public) |> ignore
        previous <- t.CreateTypeInfo().AsType()
    let mutable layout = L.typeToLayout previous
    for i = depth downto 1 do
        match layout with
        | L.Struct { Name = name; Size = 16; Alignment = 8; Fields = [child; last] } when name = "Level" + string i ->
            match child.Type, last.Type with
            | L.Array next, L.Prim L.Int8 when child.Offset = 0 && last.Offset = 8 -> layout <- next
            | _ -> failwithf "wrong metadata fields at %d" i
        | _ -> failwithf "wrong nested reflected layout at %d" i
    match layout with L.Prim L.Int64 -> () | _ -> failwith "missing reflected leaf"

// Each retained subtraction needs both the large inherited scope and the
// inner prefix as it stood at *that* binder, not the final prefix. Include an
// identical Var across the two scopes (the earlier substitution wins), and a
// repeatedly rebound inner Var (the latest crossing wins in its own prefix).
let private balancedScopes depth =
    let subtract =
        match <@ fun (x: int64) -> x - 1L @> :> Expr with
        | Lambda(_, Call(None, mi, _)) -> mi
        | _ -> failwith "missing subtraction template"
    let outer = Array.init depth (fun i -> Var("outer" + string i, typeof<int64>))
    let shared = Var("shared", typeof<int64>)
    let inner = Array.init depth (fun i ->
        if i % 11 = 0 then outer.[i]
        elif i % 7 = 0 then shared
        else Var("inner" + string i, typeof<int64>))
    let retained = Array.init depth (fun i -> Var("keep" + string i, typeof<int64>))
    let left i = 100L + int64 i
    let right i = -100L - int64 i
    let parameter () = Var("parameter", typeof<int64>)
    let mutable fn = Expr.Lambda(parameter(), Expr.Var retained.[depth - 1])
    for i = depth - 1 downto 0 do
        let value = Expr.Call(subtract, [Expr.Var outer.[i]; Expr.Var inner.[i]])
        fn <- Expr.Let(inner.[i], Expr.Value(right i), Expr.Let(retained.[i], value, fn))
    fn <- Expr.Lambda(parameter(), Expr.Application(fn, Expr.Value 29L))
    for i = depth - 1 downto 0 do fn <- Expr.Let(outer.[i], Expr.Value(left i), fn)
    let mutable result =
        match Q.compileGcQuotation (Expr.Application(fn, Expr.Value 17L)) with
        | H.Let([_], H.Lit(H.LInt 17L), body) -> body
        | _ -> failwith "lost the outer application"
    let mutable last = ValueNone
    for i = 0 to depth - 1 do
        let expectedRight = if i % 11 = 0 then left i else right i
        match result with
        | H.Let([id], H.Op(ISub W64, [H.Lit(H.LInt a); H.Lit(H.LInt b)]), rest)
            when a = left i && b = expectedRight && id.Kind = ValueSome ValueKind.Int ->
            last <- ValueSome id
            result <- rest
        | _ -> failwithf "wrong retained expression or literal precedence at %d" i
    match result with
    | H.Let([_], H.Lit(H.LInt 29L), H.Var ret) when last = ValueSome ret -> ()
    | _ -> failwith "inner application lost its last retained binding"

let cases : (string * (int -> unit)) list =
    [ "quote-caller", caller; "quote-lets", lets; "quote-statements", statements
      "quote-operands", operands; "quote-applications", applications; "quote-curried", curried
      "quote-helpers", helpers; "quote-matches", matches; "quote-named", named; "quote-layouts", layouts
      "quote-literal-binders", literalBelowBinders; "quote-helper-result", helperResultType
      "quote-registrations", registrations; "quote-reflected-layouts", reflectedLayouts
      "quote-transitive-captures", transitiveCaptures; "quote-anonymous", anonymousFunctions
      "quote-balanced-scopes", balancedScopes ]
