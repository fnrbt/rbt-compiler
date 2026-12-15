/// Run one case per process: stack exhaustion must not kill the rest of the runner.
module TestCps.CompilerStackTests

open System
open System.Collections.Generic
open System.Diagnostics
open Js.IR
module H = HighLang
module C = Core

// Use the same source name at every binding. The reference must denote the
// innermost binder, not just a variable with the right spelling.
let private highLets depth =
    let x = Ident.src "x"
    let mutable input = H.Var x
    for i = depth downto 1 do
        input <- H.Let([x], H.Const(int64 i), input)
    let mutable term = (HLToCore.convert { H.Module.Main = input }).Main
    let mutable last = ValueNone
    let names = HashSet<Ident.Ident>()
    let mutable expected = 1
    let mutable finished = false
    while not finished do
        match term with
        | C.TSeq(statements, tail) ->
            for statement in statements do
                match statement with
                | C.SLet(v, C.ELit n) when n = int64 expected && names.Add v ->
                    expected <- expected + 1
                    last <- ValueSome v
                | _ -> failwithf "wrong binding or order at %d" expected
            term <- tail
        | C.THalt(C.EVar v) when expected = depth + 1 && last = ValueSome v -> finished <- true
        | _ -> failwithf "incorrect terminal binding after %d declarations" (expected - 1)

// Follow the selected branch and observe the exact store sequence, independently
// of how lowering groups TSeq/TSeqTerm. A missing, reordered or repeated prefix fails.
let private highSequence left controls depth =
    let store i = H.Store(Types.W64, H.Const 8L, H.Const(int64 i))
    let step i =
        if controls then H.IfRawBool(H.Const(int64 (i % 2)), (if i % 2 = 0 then store -1 else store i),
                                     (if i % 2 = 0 then store i else store -1))
        else store i
    let mutable input = H.Const 7L
    if left then
        let mutable prefix = step 1
        for i = 2 to depth do prefix <- H.Seq(prefix, step i)
        input <- H.Seq(prefix, input)
    else
        for i = depth downto 1 do input <- H.Seq(step i, input)
    let work = Stack<C.Term>()
    work.Push((HLToCore.convert { H.Module.Main = input }).Main)
    let mutable next = 1
    let mutable returned = false
    while work.Count > 0 do
        match work.Pop() with
        | C.TSeq(items, tail) ->
            for stmt in items do
                match stmt with
                | C.SStore(Types.W64, C.ELit 8L, C.ELit v) when v = int64 next -> next <- next + 1
                | _ -> failwithf "unexpected effect; expected store %d" next
            work.Push tail
        | C.TSeqTerm(a,b) -> work.Push b; work.Push a
        | C.TIfRawBool(C.ELit n, a,b) -> work.Push(if n <> 0L then a else b)
        | C.THalt(C.ELit 7L) when work.Count = 0 -> returned <- true
        | C.THalt _ when work.Count > 0 -> ()
        | _ -> failwithf "unexpected control path before store %d" next
    if next <> depth + 1 || not returned then failwith "wrong effect count or final result"

let private asmSequence depth =
    let mutable items = []
    for i = depth downto 1 do
        items <- Js.Asm.StructuredAsm.Instr(BitConverter.GetBytes i) :: Js.Asm.StructuredAsm.Nil :: items
    let work = Stack<Js.Asm.StructuredAsm.S>()
    work.Push(Js.Asm.StructuredAsm.seqList items)
    let mutable expected = 1
    while work.Count <> 0 do
        match work.Pop() with
        | Js.Asm.StructuredAsm.Seq(a,b) -> work.Push b; work.Push a
        | Js.Asm.StructuredAsm.Instr bytes when BitConverter.ToInt32(bytes, 0) = expected -> expected <- expected + 1
        | _ -> failwithf "wrong instruction at %d" expected
    if expected <> depth + 1 then failwith "missing instructions"

let private cases =
    ["high-lets", highLets; "high-left-seq", highSequence true false
     "high-right-seq", highSequence false false; "high-control-seq", highSequence false true
     "asm-seq", asmSequence]
    @ CompilerPassDepthCases.cases
    @ LinearStackChecks.cases
    @ HighLowerStackChecks.cases @ OptimizerStackChecks.cases
    @ JsSyntaxStackChecks.cases
    @ FSharpHighStackChecks.cases
    @ NativeStackChecks.cases
    @ JsTierStackChecks.cases @ ParserStackChecks.cases
    @ QuoteStackChecks.cases
    @ ParserNestedStackChecks.cases

let runCase name depth =
    if depth <= 0 then invalidArg "depth" "expected a positive depth"
    match List.tryFind (fst >> (=) name) cases with
    | None -> invalidArg "name" ("unknown stack case: " + name)
    | Some (_, run) -> run depth; printfn "PASS compiler stack: %s depth=%d" name depth

let runIsolated depth =
    if depth <= 0 then invalidArg "depth" "expected a positive depth"
    let failures = ResizeArray<string>()
    for name, _ in cases do
        let start = ProcessStartInfo(Environment.ProcessPath, UseShellExecute = false)
        // Framework-dependent `dotnet Test.dll` and the apphost both work.
        if IO.Path.GetFileNameWithoutExtension(Environment.ProcessPath) = "dotnet" then
            start.ArgumentList.Add(Reflection.Assembly.GetEntryAssembly().Location)
        for arg in ["--compiler-stack-case"; name; string depth] do start.ArgumentList.Add arg
        use child = Process.Start start
        if not (child.WaitForExit(120000)) then
            child.Kill(true)
            child.WaitForExit()
            eprintfn "TIMEOUT compiler stack: %s depth=%d" name depth
            failures.Add name
        elif child.ExitCode <> 0 then
            eprintfn "FAIL compiler stack: %s depth=%d exit=%d" name depth child.ExitCode
            failures.Add name
    if failures.Count <> 0 then
        failwithf "%d compiler stack cases failed at depth %d: %s" failures.Count depth (String.concat ", " failures)
