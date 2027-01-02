/// Program code of a `--no-heap` shared library: only the functions its native entries reach, with no
/// runtime, heap or initialiser and no writable state of its own. Any number of threads may enter, or
/// reenter, at once.
///
/// `verify` is an allow-list: a LowIR construct this file does not know is an error, never assumed safe.
/// `compile` then checks what code generation produced.
///
/// Such code never writes the runtime context, and reads it in one place: code generation reloads the
/// allocation pointer (R12) from it after a call that leaves the compiler's code, here a `win64:`
/// function. A library with such calls needs `SharedExports.ZeroContext` entries.
module Js.Native.SharedNoHeap

open System
open System.Collections.Generic
open Js.IR
open Js.IR.Types
open Js.IR.LowIR
open Js.Asm.AotObject

module TL = Rbt.Compiler.FSharpFrontend.TypedLower

let private machineBuiltins = HashSet<string>(Js.MachineBackend.Intrinsics.names, StringComparer.Ordinal)

/// Intrinsics emitted as plain instructions. The others (sin, pow, ...) call the compiler host's libm.
let private isInline = function
    | MemBarrier
    | FloatSqrt | FloatFromInt | FloatAdd | FloatSub | FloatMul | FloatDiv | FloatToInt | FloatCmp
    | FloatCeil | FloatFloor | FloatTrunc | FloatNearest | FloatMin | FloatMax
    | Float32Add | Float32Sub | Float32Mul | Float32Div | Float32Sqrt
    | Float32FromInt | Float32ToInt | Float32Cmp
    | Float32Ceil | Float32Floor | Float32Trunc | Float32Nearest | Float32Min | Float32Max
    | Float32ToFloat64 | Float64ToFloat32
    | IClz _ | ICtz _ | IPopcnt _ | IRotl _ | IRotr _ -> true
    | _ -> false

/// What one binding gives a register, as far as `win64:` call targets are concerned.
[<RequireQualifiedAccess>]
type private Binding =
    | Win64 of arity: int
    | Copy of int
    | Other

/// The functions `f` calls, and why it needs a heap or runtime (empty when it does not).
let private inspect (callbacks: Set<string>) (f: FunDef) =
    let calls = ResizeArray<string>()
    let problems = ResizeArray<string>()
    let bindings = Dictionary<int, ResizeArray<Binding>>()
    let indirect = ResizeArray<struct (Atom * int)>()
    let bind (v: VReg) binding =
        match bindings.TryGetValue v.Id with
        | true, known -> known.Add binding
        | _ -> bindings.Add(v.Id, ResizeArray [ binding ])
    let builtin name =
        if not (machineBuiltins.Contains name) then
            problems.Add(
                if name = "AllocBytes" || name = "AllocPtr" || isHeapRecordConstructorName name then
                    sprintf "allocates on the heap (%s)" name
                else sprintf "needs the heap runtime (%s)" name)
    for p in f.Params do bind p Binding.Other
    let work = Stack<Expr>()
    work.Push f.Body
    while work.Count > 0 do
        let node = work.Pop()
        match node with
        | LetPrim(v, LowIntrinsic(SymbolAddress name), _, _) when (TL.tryWin64Call name).IsSome ->
            bind v (Binding.Win64(fst (TL.tryWin64Call name).Value))
        | LetAtom(v, Vreg source, _) -> bind v (Binding.Copy source.Id)
        | MultiLabel blocks -> for _, ps, _ in blocks do for p in ps do bind p Binding.Other
        | _ -> exprBinder node |> ValueOption.iter (fun v -> bind v Binding.Other)
        match node with
        | LetPrim(_, prim, _, _) ->
            match prim with
            | LowOp _ -> ()
            | LowIntrinsic(SymbolAddress name) ->
                if not (callbacks.Contains name || (TL.tryWin64Call name).IsSome) then
                    problems.Add(sprintf "uses static or heap runtime data (%s)" name)
            | LowIntrinsic op -> if not (isInline op) then problems.Add(sprintf "calls the math library (%A)" op)
            | LowBuiltin name -> builtin name
            | LowSemanticBuiltin b -> builtin b.Name
            | LowJsOp op -> problems.Add(sprintf "needs the heap runtime (%A)" op)
        | Call(_, target, _, _)
        | TailCall(target, _) -> calls.Add target
        | CallIndirect(_, target, args, _) -> indirect.Add(struct (target, args.Length))
        | LetAtom _ | LetLoad _ | Store _ | LetPtrAdd _ | LetStackAlloc _
        | CaseTaggedBool _ | CaseRawBool _ | Switch _ | Return _
        | Label _ | Goto _ | GotoArgs _ | MultiLabel _ -> ()
        | LetHeapRecord(_, record, _, _) -> problems.Add(sprintf "allocates on the heap (%s)" record.Ctor)
        | LetAllocPtr _ | SetAllocPtr _ | LetJsNewArray _ -> problems.Add "allocates on the heap"
        | LetHeapLoad _ | HeapStore _ | LetICGet _ | LetICSet _ -> problems.Add "accesses a heap object"
        | Throw _ | ThrowWithUnwind _ | TailJump _ | PushCatch _ | PushCatchFrame _ | PopCatch _ ->
            problems.Add "raises or handles an exception, which needs the heap runtime"
        | LetFuncAddr(_, name, _) -> problems.Add(sprintf "uses a function value, which needs the heap (%s)" name)
        | CallDirect _ | JsCall _ | JsCallIndirect _ ->
            problems.Add "calls through a function value, which needs the heap runtime"
        | LetArgCount _ | LetArgsBase _ | Loop _ -> problems.Add "uses a construct --no-heap does not support"
        iterExprSteps work.Push node
    // An indirect call must reach a `win64:` bridge of the same arity on every path.
    let rec isWin64 (visiting: Set<int>) arity id =
        not (visiting.Contains id)
        && (match bindings.TryGetValue id with
            | true, known ->
                known |> Seq.forall (function
                    | Binding.Win64 n -> n = arity
                    | Binding.Copy source -> isWin64 (visiting.Add id) arity source
                    | Binding.Other -> false)
            | _ -> false)
    for struct (target, arity) in indirect do
        match target with
        | Vreg v when isWin64 Set.empty arity v.Id -> ()
        | _ -> problems.Add "calls through a function value, which needs the heap runtime"
    List.ofSeq calls, problems |> Seq.distinct |> List.ofSeq

/// Check every function the entries reach. Returns their names.
let private verify (low: Program) (callbacks: Set<string>) (specs: TL.NativeExportSpec list) : HashSet<string> =
    let functions = Dictionary<string, FunDef>(StringComparer.Ordinal)
    for f in low.Functions do functions[f.Name] <- f
    let seen = HashSet<string>(StringComparer.Ordinal)
    let queue = Queue<struct (string * string list)>()
    let errors = ResizeArray<string>()
    for spec in specs do
        if seen.Add spec.InternalLabel then queue.Enqueue(struct (spec.InternalLabel, [ spec.InternalLabel ]))
    while queue.Count > 0 do
        // The path is innermost first; breadth-first order makes it a shortest one.
        let struct (name, path) = queue.Dequeue()
        let calls, problems =
            match functions.TryGetValue name with
            | true, f when f.ThisParam || f.EnvParam -> [], [ "is a closure, which needs the heap" ]
            | true, f -> inspect callbacks f
            | _ -> [], [ "is not a compiled function" ]
        for problem in problems do
            errors.Add(sprintf "  %s %s (via %s)" name problem (String.concat " -> " (List.rev path)))
        for callee in calls do
            if seen.Add callee then queue.Enqueue(struct (callee, callee :: path))
    if errors.Count > 0 then
        failwithf "--no-heap: %d use(s) of the heap or its runtime:\n%s" errors.Count (String.concat "\n" errors)
    seen

/// Remove `<main>`, which loads the heap registers from a context. Code generation always emits it,
/// first, and nothing refers to it. The remaining code moves as one block, so its internal branches
/// stay correct.
let private dropMain (m: AotModule) : AotModule =
    let main, rest = m.Symbols |> Array.partition (fun s -> s.Name = AotFrontDoor.EntrySymbol)
    match main with
    | [| main |] when main.Offset = 0 && rest |> Array.forall (fun s -> s.Offset >= main.Size)
                      && m.Relocations |> Array.forall (fun r -> r.Offset >= main.Size && r.Symbol <> main.Name) ->
        { m with
            Text = m.Text[main.Size ..]
            Symbols = rest |> Array.map (fun s -> { s with Offset = s.Offset - main.Size })
            Relocations =
                m.Relocations |> Array.map (fun r ->
                    { r with
                        Offset = r.Offset - main.Size
                        Site = { r.Site with Pos = r.Site.Pos - main.Size } })
            GcTable = [||] }
    | _ -> failwith "--no-heap: unexpected code layout: the module entry is not a separate leading block"

/// The library's program module. Its only undefined symbols are private callback adapters and `win64:`
/// bridges.
let compile (opts: AotFrontDoor.Options) (low: Program) (specs: TL.NativeExportSpec list) : AotModule =
    if not (TL.noAllocSysVExports ()).IsEmpty then
        failwith "--no-heap: [<NoAllocSysV>] entries are not exported from a shared library; use [<NativeExport(name, \"sysv\")>]"
    let callbacks =
        specs |> List.filter (fun spec -> not spec.Public) |> List.map (fun spec -> spec.ExportName) |> Set.ofList
    let reachable = verify low callbacks specs
    let aot = AotFrontDoor.aotOptions opts
    // Static stack maps: no root frames, which code generation would link into the context around calls.
    let gc = { aot.Target.Gc with SafepointMode = CompileTarget.StaticStackMapTable }
    let m =
        LowCodeGen.compileProgramToAotModule
            BuiltinRegistry.empty
            { low with Main = Return(Lit 0L) }
            false
            { aot with
                Target = { aot.Target with Gc = gc }
                ExportedSymbols = specs |> List.map (fun spec -> spec.InternalLabel) |> Set.ofList }
    // Code generation adds shared helpers for collection and unwinding when code needs them.
    for s in m.Symbols do
        if s.Name <> AotFrontDoor.EntrySymbol && not (reachable.Contains s.Name) then
            failwithf "--no-heap: code generation needed the heap runtime helper '%s'" s.Name
    let undefined = AotFrontDoor.undefinedSymbols m
    match undefined |> List.filter (fun s -> not (callbacks.Contains s || (TL.tryWin64Call s).IsSome)) with
    | [] -> ()
    | missing -> failwithf "--no-heap: undefined symbols: %s" (String.concat ", " missing)
    // Only calls out of the compiler's code are safepoints here, and only they read the context.
    if not (undefined |> List.exists (fun s -> (TL.tryWin64Call s).IsSome)) then
        match m.GcTable |> Array.tryFind (fun f -> f.Safepoints.Length > 0) with
        | Some f -> failwithf "--no-heap: code generation put a heap safepoint in '%s'" f.Name
        | None -> ()
    dropMain m
