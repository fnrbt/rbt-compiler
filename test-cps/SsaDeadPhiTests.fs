module TestCps.SsaDeadPhiTests

open Js.IR.CfgIR
open Js.IR.Ident
open Js.IR.CFG
open Js.IR.Dominators
open Js.IR.SSA
open Js.IR.SemanticDomains

module HL = Js.IR.HighLang

let private coreBlock id stmts term =
    { CoreBlock.Id = id; Stmts = stmts; Term = term }

let private construct name params' entry blocks =
    let cfg =
        buildCFG name params' Js.IR.Ident.FunConv.plain entry blocks
        |> pruneUnreachable
        |> computePreds
    let dom = computeDominators cfg |> computeDomFrontiers cfg
    constructSSA cfg dom

let private block id (ssa: SSACFG) =
    Map.find id ssa.Blocks

let private hasPhiFor originalVar block =
    block.Phis |> List.exists (fun phi -> phi.Var = originalVar)

let private blockHasSemanticBuiltin domain name block =
    block.Stmts
    |> List.exists (function
        | SSemanticBuiltin(_, { Domain = domain'; Name = name' }, _) -> domain' = domain && name' = name
        | _ -> false)

let private blockHasLegacyBuiltin name block =
    block.Stmts
    |> List.exists (function
        | SBuiltin(_, name', _) -> name' = name
        | _ -> false)

let private expect label condition =
    if condition then
        printfn "  PASS: %s" label
        0
    else
        printfn "  FAIL: %s" label
        1

let private testDeadLoopLocalPhi () =
    let tmp = src "tmp"
    let ssa =
        construct
            (src "dead_phi_loop")
            []
            0
            [
                coreBlock 0 [] (TGoto 1)
                coreBlock 1 [] (TIfTaggedBool(ABool true, 2, 3))
                coreBlock 2 [SLet([tmp], EAtom(AInt 1L))] (TGoto 1)
                coreBlock 3 [] (THalt(AInt 0L))
            ]

    let header = block 1 ssa
    expect "dead loop-local temp phi is pruned" (not (hasPhiFor tmp header))

let private testLiveLoopCarriedPhi () =
    let x = src "x"
    let ssa =
        construct
            (src "live_phi_loop")
            []
            0
            [
                coreBlock 0 [SLet([x], EAtom(AInt 1L))] (TGoto 1)
                coreBlock 1 [] (TIfRawBool(AVar x, 2, 3))
                coreBlock 2 [SSet(x, AInt 0L)] (TGoto 1)
                coreBlock 3 [] (THalt(AVar x))
            ]

    let header = block 1 ssa
    expect "live loop-carried mutable phi is kept" (hasPhiFor x header)

let private testEnvLoadsThroughPhi () =
    let x, unused, cond = src "chosen", src "unused", src "cond"
    let cfg =
        buildCFG (src "choose_capture") [closureEnv; cond] { FunConv.plain with HasEnv = true } 0
            [ coreBlock 0 [SLet([unused], EEnvGet 2)] (TIfRawBool(AVar cond, 1, 2))
              coreBlock 1 [SLet([x], EEnvGet 0)] (TGoto 3)
              coreBlock 2 [SLet([x], EEnvGet 1)] (TGoto 3)
              coreBlock 3 [] (TReturn(AVar x)) ]
        |> computePreds
    let ssa = constructSSA cfg (computeDominators cfg |> computeDomFrontiers cfg)
    let join = block 3 ssa
    let incoming slot bid =
        match (block bid ssa).Stmts, join.Phis with
        | [SLet([v], EEnvGet n)], [phi] ->
            n = slot && Map.find bid phi.Args = AVar v && join.Term = TReturn(AVar phi.Result)
        | _ -> false
    expect "only closure slots feeding the returned phi survive"
        ((block 0 ssa).Stmts.IsEmpty && incoming 0 1 && incoming 1 2)

let private testLargeJoinReadBeforeWrite () =
    let x, y, cond = src "x", src "y", src "condition"
    let leaves = 10001
    let join = 2 * leaves
    // Reachable, shallow tree: both values reach the join via many preds.
    // Its write to x must not kill the incoming value used just before it.
    let blocks =
        [ for i in 1 .. join - 1 do
              let defs =
                  if i = 2 || i = 3 then [SSet(x, AInt(int64 i))]
                  else []
              yield coreBlock i defs (if i < leaves then TIfRawBool(AVar cond, 2*i, 2*i+1) else TGoto join)
          yield coreBlock join [SLet([y], EAtom(AVar x)); SSet(x, AInt 0L)] (THalt(AVar y)) ]
    let result = construct (src "large_live_join") [cond] 1 blocks |> block join
    let incoming =
        result.Phis |> List.find (fun p -> p.Var = x) |> _.Args
    let values = incoming |> Seq.map (fun pair -> pair.Value) |> Set.ofSeq
    expect "large live join retains both reaching definitions before overwrite"
        (incoming.Count = leaves && values.Count = 2 && not (values.Contains AUndefined))

let private testCfgAndSsaRejectLegacyBuiltins () =
    let result = src "result"
    let input = src "input"
    let name = "method_str_slice"
    let cfgRejectsLegacy =
        try
            construct
                (src "ssa_builtin_reject")
                [input]
                0
                [
                    coreBlock 0 [SBuiltin(result, name, [AVar input; AInt 0L; AInt 1L])] (THalt(AVar result))
                ]
            |> ignore
            false
        with _ ->
            true
    let explicit =
        construct
            (src "ssa_builtin_explicit")
            [input]
            0
            [
                coreBlock 0 [SSemanticBuiltin(result, { Domain = JavaScriptSemantics; Name = name }, [AVar input; AInt 0L; AInt 1L])] (THalt(AVar result))
            ]

    let entry = block 0 explicit
    expect
        "CFG/SSA reject legacy CFG builtins and preserve explicit semantic builtin domains"
        (cfgRejectsLegacy
         && blockHasSemanticBuiltin JavaScriptSemantics name entry
         && not (blockHasLegacyBuiltin name entry))

// Repro: n independently live variables crossing an n-block no-join chain.
// The output has n names and n uses, but no phis: a per-variable predecessor
// walk would do n*n work without emitting anything. The sibling also checks
// that a deep dominator-tree walk restores the entry environment.
let private testNoJoinScaling () =
    [256; 512; 1024; 2048]
    |> List.sumBy (fun n ->
        let vars = Array.init n (fun i -> src (sprintf "chain_%d" i))
        let entryStmts =
            vars |> Array.mapi (fun i v -> SLet([v], EAtom(AInt(int64 i)))) |> Array.toList
        let mid = n / 2
        let blocks =
            [ for i in 0 .. n do
                if i = 0 then
                    yield coreBlock i entryStmts (TIfRawBool(ABool true, 1, n))
                elif i = n then
                    yield coreBlock i [] (THalt(AVar vars.[0]))
                elif i = n - 1 then
                    yield coreBlock i [] (TThrow(0, vars |> Array.map AVar |> Array.toList))
                else
                    let stmts = if i = mid then [SSet(vars.[0], AInt 999L)] else []
                    yield coreBlock i stmts (TGoto(i + 1)) ]
        let cfg = buildCFG (src "ssa_no_join") [] Js.IR.Ident.FunConv.plain 0 blocks |> computePreds
        let table (entries: ('k * 'v) list) =
            let d = System.Collections.Generic.Dictionary<'k, 'v>()
            for k, v in entries do d.[k] <- v
            d
        let dom =
            { IDom = table ([for i in 1 .. n - 1 -> i, i - 1] @ [n, 0])
              DomFrontier = table []
              DomChildren =
                  table ([0, [1; n]] @ [for i in 1 .. n - 2 -> i, [i + 1]])
              DomPreorder = [0 .. n]
              DomIn = table []
              DomOut = table [] }
        let startBytes = System.GC.GetAllocatedBytesForCurrentThread()
        let timer = System.Diagnostics.Stopwatch.StartNew()
        let ssa = constructSSA cfg dom
        timer.Stop()
        let allocated = System.GC.GetAllocatedBytesForCurrentThread() - startBytes
        printfn "  SSA no-join blocks=%d vars=%d phi=0 edges=%d time=%.2fms allocated=%dB"
            (n + 1) n n timer.Elapsed.TotalMilliseconds allocated
        let entryNames =
            (block 0 ssa).Stmts
            |> List.map (function SLet([v], _) -> AVar v | _ -> failwith "entry definition lost")
            |> List.toArray
        let updated =
            (block mid ssa).Stmts
            |> List.head
            |> function SLet([v], _) -> AVar v | _ -> failwith "mid-chain assignment lost"
        let terminal =
            match (block (n - 1) ssa).Term with
            | TThrow(0, values) -> values |> List.toArray
            | _ -> [||]
        let right =
            match (block n ssa).Term with
            | THalt value -> value
            | _ -> AUndefined
        let correct =
            ssa.Blocks.Count = n + 1
            && (ssa.Blocks |> Seq.forall (fun kv -> kv.Value.Phis.IsEmpty))
            && terminal.Length = n
            && terminal.[0] = updated
            && (Array.forall2 (=) terminal.[1..] entryNames.[1..])
            && right = entryNames.[0]
        expect (sprintf "no-join %d vars, deep rename and sibling restoration" n) correct)

// Repro: n phis at an n-way join. n*n edge arguments are genuine output,
// unlike the no-join case above; verify both incoming value families.
let private testFanInScaling () =
    [64; 128; 256]
    |> List.sumBy (fun n ->
        let vars = Array.init n (fun i -> src (sprintf "fan_%d" i))
        let cond = src "fan_condition"
        let join = 2 * n - 1
        let definitions value =
            vars |> Array.map (fun v -> SSet(v, AInt value)) |> Array.toList
        let blocks =
            [ yield coreBlock 0 [] (TIfRawBool(AVar cond, 1, 2))
              for i in 1 .. join - 1 do
                  let stmts =
                      if i = 1 then definitions 1L
                      elif i = 2 then definitions 2L
                      else []
                  let term =
                      if i < n - 1 then TIfRawBool(AVar cond, 2*i+1, 2*i+2)
                      else TGoto join
                  yield coreBlock i stmts term
              yield coreBlock join [] (TThrow(0, vars |> Array.map AVar |> Array.toList)) ]
        let cfg = buildCFG (src "ssa_fan_in") [cond] Js.IR.Ident.FunConv.plain 0 blocks
                  |> pruneUnreachable |> computePreds
        let dom = computeDominators cfg |> computeDomFrontiers cfg
        let startBytes = System.GC.GetAllocatedBytesForCurrentThread()
        let timer = System.Diagnostics.Stopwatch.StartNew()
        let ssa = constructSSA cfg dom
        timer.Stop()
        let allocated = System.GC.GetAllocatedBytesForCurrentThread() - startBytes
        let joined = block join ssa
        let phiArgs = joined.Phis |> List.sumBy (fun p -> p.Args.Count)
        printfn "  SSA fan-in blocks=%d vars=%d phis=%d phi-edges=%d time=%.2fms allocated=%dB"
            (join + 1) n joined.Phis.Length phiArgs timer.Elapsed.TotalMilliseconds allocated
        let results = joined.Phis |> List.map (fun p -> AVar p.Result) |> Set.ofList
        let payload =
            match joined.Term with
            | TThrow(0, values) -> Set.ofList values
            | _ -> Set.empty
        let correct =
            joined.Phis.Length = n
            && phiArgs = n * n
            && (joined.Phis |> List.forall (fun p ->
                p.Args.Count = n
                && (p.Args |> Seq.map (fun kv -> kv.Value) |> Set.ofSeq).Count = 2))
            && payload = results
        expect (sprintf "fan-in %d phis and %d live edge values" n (n*n)) correct)

// n phis have only two incoming edges apiece, but all n values are read after
// a shared n-block tail. A per-variable backward walk is quadratic although
// only O(n) CFG/SSA objects and edge arguments exist.
let private testSharedTailScaling () =
    [128; 256; 512]
    |> List.sumBy (fun n ->
        [false; true] |> List.sumBy (fun overwrite ->
            let vars = Array.init n (fun i -> src (sprintf "tail_%d" i))
            let cond = src "tail_condition"
            let definitions value =
                vars |> Array.map (fun v -> SSet(v, AInt value)) |> Array.toList
            let last = n + 2
            let kill = 3 + n / 2
            let blocks =
                [ for i in 0 .. last do
                    if i = 0 then
                        yield coreBlock i [] (TIfRawBool(AVar cond, 1, 2))
                    elif i = 1 || i = 2 then
                        yield coreBlock i (definitions (int64 i)) (TGoto 3)
                    else
                        let stmts = if overwrite && i = kill then definitions 99L else []
                        let term =
                            if i = last then TThrow(0, vars |> Array.map AVar |> Array.toList)
                            else TGoto(i + 1)
                        yield coreBlock i stmts term ]
            let cfg = buildCFG (src "ssa_shared_tail") [cond] Js.IR.Ident.FunConv.plain 0 blocks
                      |> computePreds
            let dom = computeDominators cfg |> computeDomFrontiers cfg
            let startBytes = System.GC.GetAllocatedBytesForCurrentThread()
            let timer = System.Diagnostics.Stopwatch.StartNew()
            let ssa = constructSSA cfg dom
            timer.Stop()
            let allocated = System.GC.GetAllocatedBytesForCurrentThread() - startBytes
            let joined = block 3 ssa
            let phiArgs = joined.Phis |> List.sumBy (fun p -> p.Args.Count)
            printfn "  SSA shared-tail blocks=%d vars=%d overwrite=%b phis=%d phi-edges=%d time=%.2fms allocated=%dB"
                ssa.Blocks.Count n overwrite joined.Phis.Length phiArgs timer.Elapsed.TotalMilliseconds allocated
            let payload =
                match (block last ssa).Term with
                | TThrow(0, values) -> Set.ofList values
                | _ -> Set.empty
            let correct =
                if overwrite then
                    let killed =
                        (block kill ssa).Stmts
                        |> List.map (function SLet([v], _) -> AVar v | _ -> failwith "kill lost")
                        |> Set.ofList
                    joined.Phis.IsEmpty && payload = killed
                else
                    joined.Phis.Length = n
                    && phiArgs = 2*n
                    && (joined.Phis |> List.forall (fun p ->
                        (p.Args |> Seq.map (fun kv -> kv.Value) |> Set.ofSeq).Count = 2))
                    && payload = (joined.Phis |> List.map (fun p -> AVar p.Result) |> Set.ofList)
            expect (sprintf "shared tail n=%d overwrite=%b" n overwrite) correct))

// Compare observable operands, not whether the renamer kept a copy.
let private resolveCopies (ssa: SSACFG) =
    let definitions = System.Collections.Generic.Dictionary<Var, Atom>()
    for KeyValue(_, block) in ssa.Blocks do
        for stmt in block.Stmts do
            match stmt with
            | SLet([v], EAtom a) -> definitions.Add(v, a)
            | _ -> ()
    let rec resolve = function
        | AVar v as a ->
            match definitions.TryGetValue v with
            | true, source -> resolve source
            | _ -> a
        | a -> a
    resolve

let private testExceptionJoinUseBeforeKill () =
    let x, y = src "exception_x", src "exception_y"
    [true; false] |> List.sumBy (fun readFirst ->
        let read = SLet([y], EAtom(AVar x))
        let write = SSet(x, AInt 4L)
        let stmts = if readFirst then [read; write] else [write; read]
        let original =
            buildCFG (src "ssa_exception_phi") [] Js.IR.Ident.FunConv.plain 0
                [ coreBlock 0 [SLet([x], EAtom(AInt 1L))] (TGoto 1)
                  coreBlock 1 [SSet(x, AInt 2L)] (TGoto 2)
                  coreBlock 2 [SSet(x, AInt 3L)] (TGoto 3)
                  coreBlock 3 stmts (THalt(AVar y)) ]
        let exnBlock = { original.Blocks.[1] with ExnSucc = Some 3 }
        let cfg = { original with Blocks = Map.add 1 exnBlock original.Blocks } |> computePreds
        let dom = computeDominators cfg |> computeDomFrontiers cfg
        let ssa = constructSSA cfg dom
        let joined = block 3 ssa
        let phi = joined.Phis |> List.tryFind (fun p -> p.Var = x)
        let correct =
            let resolve = resolveCopies ssa
            match readFirst, joined.Term, phi with
            | true, THalt a, Some p ->
                resolve a = AVar p.Result
                && Map.map (fun _ -> resolve) p.Args = Map.ofList [1, AInt 2L; 2, AInt 3L]
            | false, THalt a, None -> resolve a = AInt 4L
            | _ -> false
        expect (sprintf "exception edge read-before-kill=%b" readFirst) correct)

// Each variable is read at a different point in the shared tail. Half are
// read before their overwrite, the rest after it: their live-in footprints
// differ, and only the former need either join's phi.
let private testNestedJoinScaling sizes =
    sizes
    |> List.sumBy (fun n ->
        let vars = Array.init n (fun i -> src (sprintf "nested_%d" i))
        let reads = Array.init n (fun i -> src (sprintf "nested_read_%d" i))
        let cond = src "nested_condition"
        let definitions value =
            vars |> Array.map (fun v -> SSet(v, AInt value)) |> Array.toList
        let last = n + 7
        let blocks =
            [ for i in 0 .. last do
                let stmts, term =
                    match i with
                    | 0 -> definitions 0L, TIfRawBool(AVar cond, 1, 4)
                    | 1 -> [], TIfRawBool(AVar cond, 2, 3)
                    | 2 -> definitions 1L, TGoto 5
                    | 3 -> definitions 2L, TGoto 5
                    | 4 -> [], TGoto 6
                    | 5 -> [], TGoto 6
                    | _ when i = last ->
                        [], TThrow(0, reads |> Array.map AVar |> Array.toList)
                    | _ when i >= 7 ->
                        let j = i - 7
                        let read = SLet([reads.[j]], EAtom(AVar vars.[j]))
                        let kill = SSet(vars.[j], AInt 99L)
                        (if j % 2 = 0 then [read; kill] else [kill; read]), TGoto(i + 1)
                    | _ -> [], TGoto(i + 1)
                yield coreBlock i stmts term ]
        let cfg = buildCFG (src "ssa_nested_join") [cond] Js.IR.Ident.FunConv.plain 0 blocks
                  |> computePreds
        let dom = computeDominators cfg |> computeDomFrontiers cfg
        let startBytes = System.GC.GetAllocatedBytesForCurrentThread()
        let timer = System.Diagnostics.Stopwatch.StartNew()
        let ssa = constructSSA cfg dom
        timer.Stop()
        let allocated = System.GC.GetAllocatedBytesForCurrentThread() - startBytes
        let inner = block 5 ssa
        let outer = block 6 ssa
        let phiArgs = [inner; outer] |> List.sumBy (fun b -> b.Phis |> List.sumBy (fun p -> p.Args.Count))
        printfn "  SSA nested-join blocks=%d vars=%d phis=%d phi-edges=%d time=%.2fms allocated=%dB"
            ssa.Blocks.Count n (inner.Phis.Length + outer.Phis.Length) phiArgs timer.Elapsed.TotalMilliseconds allocated
        let innerPhis = inner.Phis |> List.map (fun p -> p.Var, p) |> Map.ofList
        let outerPhis = outer.Phis |> List.map (fun p -> p.Var, p) |> Map.ofList
        let resolve = resolveCopies ssa
        let expected =
            [ for j in 0 .. n - 1 ->
                if j % 2 = 0 then AVar outerPhis.[vars.[j]].Result else AInt 99L ]
        let payload =
            match (block last ssa).Term with
            | TThrow(0, values) -> values
            | _ -> []
        let correct =
            inner.Phis.Length = (n + 1) / 2 && outer.Phis.Length = (n + 1) / 2
            && phiArgs = 4 * ((n + 1) / 2)
            && (vars |> Array.mapi (fun j v ->
                match Map.tryFind v innerPhis, Map.tryFind v outerPhis with
                | Some innerPhi, Some outerPhi when j % 2 = 0 ->
                    innerPhi.Args.Count = 2 && outerPhi.Args.Count = 2
                    && (innerPhi.Args |> Seq.map (fun kv -> kv.Value) |> Set.ofSeq).Count = 2
                    && (outerPhi.Args |> Seq.exists (fun kv -> kv.Value = AVar innerPhi.Result))
                | None, None when j % 2 = 1 -> true
                | _ -> false) |> Array.forall id)
            && List.map resolve payload = expected
        expect (sprintf "nested join n=%d distinct reads and kills" n) correct)

let runAll () =
    printfn ""
    printfn "=========================================="
    printfn "  SSA Dead Phi Tests"
    printfn "=========================================="
    if System.Environment.GetEnvironmentVariable("SSA_NESTED_SCALING") = "1" then
        testNestedJoinScaling [128; 256; 512; 1024]
    else
        [ testDeadLoopLocalPhi
          testLiveLoopCarriedPhi
          testEnvLoadsThroughPhi
          testLargeJoinReadBeforeWrite
          testCfgAndSsaRejectLegacyBuiltins
          testNoJoinScaling
          testFanInScaling
          testSharedTailScaling
          testExceptionJoinUseBeforeKill
          (fun () -> testNestedJoinScaling [32; 64]) ]
        |> List.sumBy (fun test -> test ())
