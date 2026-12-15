/// Standalone HL boundary cases; never compare or format an input-sized IR tree.
module TestCps.HighLowerStackChecks

open System
open System.IO
open Js.IR
open Js.IR.Types
open Js.IR.Ident
module H = HighLang
module C = Core
module Lower = HLToCore

let private expect msg value = if not value then failwith msg
let private compile e = (Lower.convert { H.Main = e }).Main
let private branch i = H.IfRawBool(H.Const(int64 i), H.Const(int64 i + 100L), H.Const(-int64 i))

// Check both assigned exits. The result/continuation must occur only once, and
// is not allowed in either arm. Return the continuation, never its printed form.
let private readBinding i (name: Ident) term =
    match term with
    | C.TSeq([C.SLet(n, C.EUndefined)], C.TSeqTerm(C.TIfRawBool(C.ELit c,
                C.TSeq([C.SSet(a, C.ELit t)], C.THalt C.EUndefined),
                C.TSeq([C.SSet(b, C.ELit f)], C.THalt C.EUndefined)), rest)) ->
        expect "wrong branch result, assignment target or source order"
            (n = name && n.Kind = name.Kind && a = n && b = n && c = int64 i && t = c + 100L && f = -c)
        rest
    | _ -> failwithf "lost or duplicated conditional binding %d" i

let private controlLets depth =
    let x = withKind ValueKind.Int (src "shadow")
    let mutable input = H.Var x
    for i = depth downto 1 do input <- H.Let([x], branch i, input)
    let mutable term = compile input
    for i = 1 to depth do term <- readBinding i (renamed x x.Name (i + 1)) term
    match term with
    | C.THalt(C.EVar n) -> expect "lost innermost conditional binding" (n.Ns = depth + 1 && n.Kind = x.Kind)
    | _ -> failwith "missing conditional-let continuation"

let private liftedArgs depth =
    let xs = List.init depth (fun i -> branch (i + 1))
    let mutable term = compile (H.JsNewArray xs)
    let temp i = gen ("_cf_" + string i)
    for i = 1 to depth do term <- readBinding i (temp i) term
    match term with
    | C.THalt(C.EJsNewArray args) ->
        let mutable i = 1
        for a in args do
            match a with
            | C.EVar n when n = temp i -> i <- i + 1
            | _ -> failwithf "incorrect lifted operand at %d" i
        expect "lost lifted operands" (i = depth + 1)
    | _ -> failwith "missing lifted result"

let private scopesAndEffects _ =
    let x = withKind ValueKind.Int (src "x")
    let inner = H.Let([x], H.Set(x, H.Const 22L), H.Var x)
    let input = H.Let([x], H.Const 11L, H.Op(ISub W64, [inner; H.Var x]))
    let g = Lower.FreshGen()
    let ss, result = Lower.exprOf g input
    match ss, result with
    | [C.SLet(a, C.ELit 11L); C.SSet(target, C.ELit 22L); C.SLet(b, C.EVar source)],
      C.EPrim(ISub W64, [C.EVar left; C.EVar right]) ->
        expect "wrong operand, binding kind, saved scope or RHS declaration order"
            (a.Ns = 2 && b.Ns = 3 && a = target && a = source && a = right && b = left
             && a.Kind = x.Kind && b.Kind = x.Kind && g.ScopeDepth = 0 && g.Lookup x = x)
    | _ -> failwith "wrong pure expression statement prefix"
    // A property-store used for effects must not create the value-position
    // temporary, nor re-evaluate a nonliteral RHS as SDo on fall-through.
    let setter = H.JsPropSet(H.Var x, "p", H.RuntimeCall(H.Var x, []))
    match Lower.stmtsOf g setter with
    | [C.SJsPropSet(C.EVar o, "p", C.ERuntimeCall(C.EVar f, []))] when o = x && f = x -> ()
    | _ -> failwith "discarded store duplicated or misplaced its RHS"
    match Lower.convertTermLoop g setter with
    | C.TSeq([C.SJsPropSet(_, "p", C.ERuntimeCall _)], C.TContinue(0, [])) -> ()
    | _ -> failwith "loop body lost its fall-through or duplicated the assigned value"
    let saved = Lower.packBuiltinLowering
    let caller = Environment.CurrentManagedThreadId
    let mutable called = false
    try
        Lower.packBuiltinLowering <- fun _ _ ->
            expect "HLToCore scheduled compilation on a worker" (caller = Environment.CurrentManagedThreadId)
            called <- true
            Some(C.ELit 102L)
        match compile H.AllocPtr with
        | C.THalt(C.ELit 102L) when called -> ()
        | _ -> failwith "pack lowering callback did not execute"
    finally Lower.packBuiltinLowering <- saved

let private catches depth =
    let x = withKind ValueKind.Value (src "caught")
    let handlers = List.init depth (fun i -> (i + 13, [x], H.Var x))
    let term = compile (H.Try(H.Throw(depth + 12, [H.Const 91L]), handlers, Some(H.Const -1L)))
    match term with
    | C.TSeq(pre, C.TTry(C.TThrow(tag, [C.ELit 91L]), exnVar,
                          C.TSeq([C.SLet(tagVar, C.ESemanticBuiltin(getTag, []))], chain))) ->
        expect "wrong protected body, exception kind or missing tag fetch"
            (tag = depth + 12 && exnVar.Kind = ValueSome ValueKind.Value && tagVar.Kind = ValueSome ValueKind.Int
             && getTag.Name = "get_exn_tag" && List.length pre = depth)
        let mutable cur = chain
        let mutable i = 0
        for def in pre do
            match def, cur with
            | C.SLet(bound, C.EUndefined),
              C.TIfRawBool(C.EPrim(ICmp(W64, Eq), [C.EVar tagRef; C.ELit tagValue]),
                C.TSeq([C.SSet(assigned, C.ESemanticBuiltin(getPayload, [C.ELit 0L]))], C.THalt(C.EVar v)), next) ->
                expect "wrong catch order, arm, payload source, or escaping binding"
                    (bound.Ns = i + 2 && bound.Kind = x.Kind && bound = assigned && bound = v && tagRef = tagVar
                     && tagValue = int64 i + 13L && getPayload.Name = "get_exn_payload")
                cur <- next
                i <- i + 1
            | _ -> failwithf "wrong catch test or predefinition at index %d" i
        match cur with C.THalt(C.ELit -1L) -> () | _ -> failwith "lost catch-all"
    | _ -> failwith "incorrect tag-dispatch boundary"

let private uniquify depth =
    let x = withKind ValueKind.Value (src "x")
    let start = H.Try(H.Let([x], H.Const 1L, H.Var x), [9, [x], H.Var x], Some(H.Var x))
    let mutable input = start
    for i = depth downto 1 do input <- H.Let([x], H.Const(int64 i), H.Seq(H.Var x, input))
    let mutable cur = (HLUniquify.convert { H.Main = input }).Main
    for i = 1 to depth do
        match cur with
        | H.Let([n], H.Lit(H.LInt value), H.Seq(H.Var ref, b)) ->
            expect "wrong HL assignment order/kind on spine" (n.Ns = i && n.Kind = x.Kind && n = ref && value = int64 i)
            cur <- b
        | _ -> failwith "changed HL sequence association"
    match cur with
    | H.Try(H.Let([inner], _, H.Var r), [9, [caught], H.Var h], Some(H.Var outer)) ->
        expect "HL catch freshening must precede body without leaking to catch-all"
            (caught.Ns = depth + 1 && h = caught && inner.Ns = depth + 2 && r = inner && outer.Ns = depth)
    | _ -> failwith "lost HL scopes"

// Verify every streamed character without retaining the depth-sized output.
type private PatternWriter(repeated: string, count: int, terminal: string) =
    inherit TextWriter()
    let mutable pos = 0
    let split = repeated.Length * count
    override _.Encoding = Text.Encoding.UTF8
    override _.Write(c: char) =
        let correct = if pos < split then repeated.[pos % repeated.Length] else terminal.[pos - split]
        if c <> correct then failwithf "diagnostic mismatch at character %d" pos
        pos <- pos + 1
    member _.Finish() = expect "truncated diagnostic" (pos = split + terminal.Length)

let private diagnostics depth =
    let x = src "x"
    let mutable hl = H.Const 7L
    let mutable core = C.THalt(C.ELit 7L)
    for _ = 1 to depth do
        hl <- H.Seq(H.Var x, hl)
        core <- C.TSeqTerm(C.THalt(C.EVar x), core)
    use highText = new PatternWriter("x;\n", depth, "7")
    H.writePretty highText hl
    highText.Finish()
    use coreText = new PatternWriter("halt x\n", depth, "halt 7")
    C.writePrettyTerm coreText "" core
    coreText.Finish()
    expect "literal indentation differs from the nested HighLang printer"
        (H.prettyPrint (H.Block(H.Lit(H.LString "a\nb"))) = "block {\n  \"a\n  b\"\n}")
    let handler = C.prettyTerm ">" (C.TTry(C.THalt C.ENull, x, C.THalt C.EUndefined))
    expect "Core lost line indentation in a handler" (handler = ">try {\n>  halt null\n>} catch (x) {\n>  halt undefined\n>}")
    let mutable operand = H.Set(x, H.Const 1L)
    for _ = 1 to depth do operand <- H.Op(IAdd W64, [H.Const 0L; operand])
    expect "isSimple skipped nested mutation" (not (Lower.isSimple operand))
    expect "modifiedVars skipped nested operand" (H.modifiedVars operand = Set.singleton x)
    expect "domain census skipped nested operands"
        (H.collectSemanticDomains operand = Set.ofList [SemanticDomains.MachineSemantics; SemanticDomains.SourceNeutralSemantics])

let private nestedOperands depth =
    let mutable operand = H.Const -9L
    for i = depth downto 1 do operand <- H.Op(ISub W64, [H.Const(int64 i); operand])
    expect "lost nested simple classification" (Lower.isSimple operand)
    let ss, result = Lower.exprOf (Lower.FreshGen()) operand
    expect "pure operands acquired effects" (List.isEmpty ss)
    let mutable current = result
    for i = 1 to depth do
        match current with
        | C.EPrim(ISub W64, [C.ELit n; next]) when n = int64 i -> current <- next
        | _ -> failwithf "reordered nested operand %d" i
    match current with C.ELit -9L -> () | _ -> failwith "lost nested operand terminal"

let private haltExits depth =
    // The left arm of TSeqTerm and the insides of a TBlock must not be
    // visited. Only the block fall-through is passed to the continuation.
    let skipped = C.THalt(C.ELit -2L)
    let block = C.TBlock skipped
    let mutable input = block
    for i = depth downto 1 do
        input <- C.TIfRawBool(C.ELit(int64 i), C.THalt(C.ELit(int64 i)), C.TSeqTerm(skipped, input))
    let mutable count = 0
    let replace v =
        count <- count + 1
        match v with
        | C.ELit n when int64 count = n -> C.TReturn [v]
        | C.EUndefined when count = depth + 1 -> C.TReturn []
        | _ -> failwith "visited hidden halt or changed callback order"
    let mutable output = Lower.replaceHalt replace input
    expect "lost halt-replacement callback" (count = depth + 1)
    for i = 1 to depth do
        match output with
        | C.TIfRawBool(C.ELit n, C.TReturn [C.ELit v], C.TSeqTerm(left, b))
              when n = int64 i && v = n && obj.ReferenceEquals(left, skipped) -> output <- b
        | _ -> failwithf "wrong halt-replacement branch %d" i
    match output with
    | C.TSeqTerm(b, C.TReturn []) when obj.ReferenceEquals(b, block) -> ()
    | _ -> failwith "entered self-contained block"

let cases : (string * (int -> unit)) list =
    [ "high-conditional-lets", controlLets
      "high-lifted-arguments", liftedArgs
      "high-scope-effects", scopesAndEffects
      "high-catch-chain", catches
      "high-uniquify", uniquify
      "high-nested-operands", nestedOperands
      "high-halt-exits", haltExits
      "high-diagnostics", diagnostics ]
