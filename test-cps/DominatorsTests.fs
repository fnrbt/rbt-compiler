module TestCps.DominatorsTests

open Js.IR.CfgIR
open Js.IR.Ident
open Js.IR.CFG
open Js.IR.Dominators

let private expect label condition =
    if condition then
        printfn "  PASS: %s" label
        0
    else
        printfn "  FAIL: %s" label
        1

let private coreBlock id stmts term =
    { CoreBlock.Id = id; Stmts = stmts; Term = term }

let private makeCfg entry (blocks: CoreBlock list) (exnEdges: (BlockId * BlockId) list) : FunCFG =
    let baseCfg = buildCFG (src "dom_test") [] FunConv.plain entry blocks
    let withExn =
        exnEdges
        |> List.fold (fun (cfg: FunCFG) (srcId, handlerId) ->
            { cfg with
                Blocks =
                    cfg.Blocks
                    |> Map.change srcId (Option.map (fun b -> { b with ExnSucc = Some handlerId })) }) baseCfg
    computePreds withExn

/// Independent textbook reference solver (fixed-point Dominator sets + definition of DF)
/// to cross-check every field of DomInfo produced by Js.IR.Dominators.
let private referenceOracle (cfg: FunCFG) =
    let succsOf bid =
        match Map.tryFind bid cfg.Blocks with
        | None -> []
        | Some b ->
            match b.ExnSucc with
            | Some h -> b.Succs @ [h]
            | None -> b.Succs

    // Reachable set from entry
    let reachable = System.Collections.Generic.HashSet<BlockId>()
    let work = System.Collections.Generic.Stack<BlockId>()
    work.Push(cfg.Entry)
    while work.Count > 0 do
        let b = work.Pop()
        if reachable.Add(b) then
            for s in succsOf b do
                if Map.containsKey s cfg.Blocks then work.Push(s)
    let reachSet = reachable |> Set.ofSeq

    // Reachable predecessors for each reachable block
    let reachPreds =
        reachSet
        |> Seq.map (fun b ->
            let ps =
                reachSet
                |> Seq.filter (fun p -> succsOf p |> List.contains b)
                |> Set.ofSeq
            b, ps)
        |> Map.ofSeq

    // Textbook iterative dominator sets: Dom[entry] = {entry}, Dom[b] = {b} U ∩_{p in preds(b)} Dom[p]
    let mutable domSets =
        reachSet
        |> Seq.map (fun b -> b, (if b = cfg.Entry then Set.singleton cfg.Entry else reachSet))
        |> Map.ofSeq

    let mutable changed = true
    while changed do
        changed <- false
        for b in reachSet do
            if b <> cfg.Entry then
                let ps = Map.find b reachPreds
                let inter =
                    ps
                    |> Seq.map (fun p -> Map.find p domSets)
                    |> Seq.reduce Set.intersect
                let next = Set.add b inter
                if next <> Map.find b domSets then
                    domSets <- Map.add b next domSets
                    changed <- true

    // Immediate dominator: unique strict dominator dominated by all other strict dominators
    let idom =
        reachSet
        |> Seq.choose (fun b ->
            if b = cfg.Entry then None
            else
                let strictDoms = Set.remove b (Map.find b domSets)
                let imm =
                    strictDoms
                    |> Seq.find (fun d ->
                        let dDoms = Map.find d domSets
                        Set.isSubset strictDoms dDoms)
                Some (b, imm))
        |> Map.ofSeq

    // DomChildren in ascending BlockId order (blocks with children only)
    let children =
        idom
        |> Map.toSeq
        |> Seq.groupBy snd
        |> Seq.map (fun (parent, pairs) -> parent, pairs |> Seq.map fst |> Seq.sort |> Seq.toList)
        |> Map.ofSeq

    let preorder = domTreePreorder cfg.Entry children

    // Dominance frontier by textbook definition on reachable subgraph:
    // y in DF(x) iff exists reachable p in preds(y) such that x dom p and not (x sdom y)
    let domFrontier =
        cfg.Blocks
        |> Map.map (fun x _ ->
            if not (Set.contains x reachSet) then Set.empty
            else
                reachSet
                |> Seq.filter (fun y ->
                    let yDoms = Map.find y domSets
                    let xSdomY = Set.contains x yDoms && x <> y
                    if xSdomY then false
                    else
                        Map.find y reachPreds
                        |> Set.exists (fun p -> Set.contains x (Map.find p domSets)))
                |> Set.ofSeq)

    reachSet, domSets, idom, children, preorder, domFrontier

let private dictToMap (d: System.Collections.Generic.Dictionary<'K, 'V>) : Map<'K, 'V> =
    d |> Seq.map (fun kv -> kv.Key, kv.Value) |> Map.ofSeq

let private verifyParity (label: string) (cfg: FunCFG) (expectedIdom: (BlockId * BlockId) list) (expectedDf: (BlockId * BlockId list) list) =
    let dom = computeDominators cfg
    let dom2 = computeDomFrontiers cfg dom
    let domRecomputed = computeDomFrontiers cfg { dom with DomFrontier = System.Collections.Generic.Dictionary() }

    let reachSet, domSets, refIdom, refChildren, refPreorder, refDf = referenceOracle cfg

    let actualIdom = dictToMap dom.IDom
    let actualChildren = dictToMap dom.DomChildren
    let actualDf = dictToMap dom.DomFrontier
    let actualDf2 = dictToMap dom2.DomFrontier
    let actualDfRecomp = dictToMap domRecomputed.DomFrontier

    let idomMatch = actualIdom = refIdom && actualIdom = Map.ofList expectedIdom
    let childrenMatch = actualChildren = refChildren
    let preorderMatch = dom.DomPreorder = refPreorder
    let dfMatch =
        actualDf = refDf
        && actualDf2 = refDf
        && actualDfRecomp = refDf
        && (expectedDf |> List.forall (fun (b, expected) -> Map.tryFind b actualDf = Some (Set.ofList expected)))

    // Exhaustive all-pairs dominates check (including unreachable blocks)
    let allBlocks = cfg.Blocks |> Map.toList |> List.map fst
    let dominatesMatch =
        allBlocks |> List.forall (fun a ->
            allBlocks |> List.forall (fun b ->
                let expected =
                    if a = b then true
                    elif Set.contains a reachSet && Set.contains b reachSet then
                        Set.contains a (Map.find b domSets)
                    else false
                let actual = dominates dom cfg.Entry a b
                actual = expected))

    // Verify DomIn/DomOut strictly partition parent intervals for all dom-tree children
    let intervalMatch =
        reachSet |> Set.forall (fun b ->
            let bIn = dom.DomIn.[b]
            let bOut = dom.DomOut.[b]
            let kids =
                match dom.DomChildren.TryGetValue(b) with
                | true, ks -> ks
                | false, _ -> []
            bIn < bOut
            && kids |> List.forall (fun c ->
                let cIn = dom.DomIn.[c]
                let cOut = dom.DomOut.[c]
                bIn < cIn && cIn < cOut && cOut <= bOut))

    // Verify reversePostorder contains exact reachable set starting at entry
    let rpo = reversePostorder cfg
    let rpoMatch =
        (not rpo.IsEmpty)
        && List.head rpo = cfg.Entry
        && rpo.Length = Set.count reachSet
        && Set.ofList rpo = reachSet

    let ok = idomMatch && childrenMatch && preorderMatch && dfMatch && dominatesMatch && intervalMatch && rpoMatch
    if not ok then
        printfn "    DEBUG [%s]: idom=%b children=%b preorder=%b df=%b dominates=%b interval=%b rpo=%b"
            label idomMatch childrenMatch preorderMatch dfMatch dominatesMatch intervalMatch rpoMatch
        printfn "      actualIdom=%A refIdom=%A" actualIdom refIdom
        printfn "      actualChildren=%A refChildren=%A" actualChildren refChildren
        printfn "      actualPreorder=%A refPreorder=%A" dom.DomPreorder refPreorder
        printfn "      actualDf=%A refDf=%A" actualDf refDf
    expect label ok

let private testDiamond () =
    // Sparse block IDs and reversed successor order (20 before 10) to verify
    // ascending DomChildren/DomPreorder ordering and compact CfgView mapping.
    let cfg =
        makeCfg 5
            [ coreBlock 5 [] (TIfRawBool(ABool true, 20, 10))
              coreBlock 10 [] (TGoto 30)
              coreBlock 20 [] (TGoto 30)
              coreBlock 30 [] (THalt(AInt 0L)) ]
            []
    let f1 =
        verifyParity "diamond CFG (sparse IDs, reversed succ order)" cfg
            [ 10, 5; 20, 5; 30, 5 ]
            [ 5, []; 10, [30]; 20, [30]; 30, [] ]
    let dom = computeDominators cfg
    let f2 =
        expect "diamond DomChildren and DomPreorder stay in ascending BlockId order"
            (dom.DomChildren.[5] = [10; 20; 30] && dom.DomPreorder = [5; 10; 20; 30] && not (dom.DomChildren.ContainsKey 10))
    f1 + f2

let private testSimpleLoop () =
    // 0 -> 1 -> (2, 3), 2 -> 1, 3 -> Halt
    let cfg =
        makeCfg 0
            [ coreBlock 0 [] (TGoto 1)
              coreBlock 1 [] (TIfRawBool(ABool true, 2, 3))
              coreBlock 2 [] (TGoto 1)
              coreBlock 3 [] (THalt(AInt 0L)) ]
            []
    verifyParity "simple loop CFG" cfg
        [ 1, 0; 2, 1; 3, 1 ]
        [ 0, []; 1, [1]; 2, [1]; 3, [] ]

let private testNestedLoop () =
    // 0 -> 1 (outer header)
    // 1 -> (2, 6)
    // 2 (inner header) -> (3, 4)
    // 3 (inner body) -> (2, 6)   // inner backedge + multi-level break to outer exit 6
    // 4 (outer latch) -> 1
    // 6 (outer exit) -> Halt
    let cfg =
        makeCfg 0
            [ coreBlock 0 [] (TGoto 1)
              coreBlock 1 [] (TIfRawBool(ABool true, 2, 6))
              coreBlock 2 [] (TIfRawBool(ABool true, 3, 4))
              coreBlock 3 [] (TIfRawBool(ABool true, 2, 6))
              coreBlock 4 [] (TGoto 1)
              coreBlock 6 [] (THalt(AInt 0L)) ]
            []
    verifyParity "nested loop CFG with multi-level exit" cfg
        [ 1, 0; 2, 1; 3, 2; 4, 2; 6, 1 ]
        [ 0, []; 1, [1]; 2, [1; 2; 6]; 3, [2; 6]; 4, [1]; 6, [] ]

let private testExceptionEdges () =
    // 0 -> 1 (exn -> 4)
    // 1 -> (2, 3) (exn -> 4)
    // 2 -> 5 (exn -> 4)
    // 3 -> 5
    // 4 (catch handler) -> 5
    // 5 (join) -> Halt
    let cfg =
        makeCfg 0
            [ coreBlock 0 [] (TGoto 1)
              coreBlock 1 [] (TIfRawBool(ABool true, 2, 3))
              coreBlock 2 [] (TGoto 5)
              coreBlock 3 [] (TGoto 5)
              coreBlock 4 [] (TGoto 5)
              coreBlock 5 [] (THalt(AInt 0L)) ]
            [ 0, 4; 1, 4; 2, 4 ]
    verifyParity "exception-edge CFG (shared catch handler + normal join)" cfg
        [ 1, 0; 2, 1; 3, 1; 4, 0; 5, 0 ]
        [ 0, []; 1, [4; 5]; 2, [4; 5]; 3, [5]; 4, [5]; 5, [] ]

let private testUnreachableBlocks () =
    // Reachable diamond: 0 -> (1, 2) -> 3
    // Unreachable cycle: 10 -> 11 -> 10, and unreachable block 11 also edges into reachable join 3
    // Isolated unreachable block: 12
    let cfg =
        makeCfg 0
            [ coreBlock 0 [] (TIfRawBool(ABool true, 1, 2))
              coreBlock 1 [] (TGoto 3)
              coreBlock 2 [] (TGoto 3)
              coreBlock 3 [] (THalt(AInt 0L))
              coreBlock 10 [] (TGoto 11)
              coreBlock 11 [] (TIfRawBool(ABool true, 10, 3))
              coreBlock 12 [] (THalt(AInt 1L)) ]
            []
    let f1 =
        verifyParity "CFG with unreachable cycle and dead edge to reachable join" cfg
            [ 1, 0; 2, 0; 3, 0 ]
            [ 0, []; 1, [3]; 2, [3]; 3, []; 10, []; 11, []; 12, [] ]
    let dom = computeDominators cfg
    let f2 =
        expect "unreachable blocks absent from IDom/DomIn/DomOut/DomPreorder"
            (not (dom.IDom.ContainsKey 10)
             && not (dom.DomIn.ContainsKey 11)
             && not (dom.DomOut.ContainsKey 12)
             && not (List.contains 10 dom.DomPreorder)
             && not (dominates dom 0 0 10)
             && dominates dom 0 10 10)
    f1 + f2

let private testIrreducible () =
    // Classic 2-entry irreducible loop:
    // 0 -> (1, 2)
    // 1 -> (2, 3)
    // 2 -> (1, 4)
    // 3 -> 5
    // 4 -> 5
    // 5 -> Halt
    let cfg =
        makeCfg 0
            [ coreBlock 0 [] (TIfRawBool(ABool true, 1, 2))
              coreBlock 1 [] (TIfRawBool(ABool true, 2, 3))
              coreBlock 2 [] (TIfRawBool(ABool true, 1, 4))
              coreBlock 3 [] (TGoto 5)
              coreBlock 4 [] (TGoto 5)
              coreBlock 5 [] (THalt(AInt 0L)) ]
            []
    verifyParity "irreducible 2-entry loop CFG" cfg
        [ 1, 0; 2, 0; 3, 1; 4, 2; 5, 0 ]
        [ 0, []; 1, [2; 5]; 2, [1; 5]; 3, [5]; 4, [5]; 5, [] ]

let runAll () =
    printfn "\n  Dominators Parity Tests"
    testDiamond ()
    + testSimpleLoop ()
    + testNestedLoop ()
    + testExceptionEdges ()
    + testUnreachableBlocks ()
    + testIrreducible ()
