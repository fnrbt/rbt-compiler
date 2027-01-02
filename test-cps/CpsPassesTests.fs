module TestCps.CpsPassesTests

open Js.IR.Types
open Js.IR.Ident
open Js.IR.CpsConvert
open Js.IR.CpsPasses
open Js.IR.CpsOptimize

let private intId (name: string) = genStated name ValueKind.Int
let private refId (name: string) = genStated name ValueKind.Ref
let private rawAddrId (name: string) = genStated name ValueKind.RawAddr

let private prog (pars: Ident list) (body: CpsExpr) : CpsProgram =
    { Functions =
        [ { Name = gen "f"
            Params = pars
            Conv = FunConv.plain
            Body = body } ]
      Main = CpsHalt (CpsConst 0L) }

let private checkVerify (label: string) (p: CpsProgram) =
    match verifyCpsProgram false p with
    | Ok () -> ()
    | Error errs ->
        failwithf "%s: verifyCpsProgram failed:\n%s" label (String.concat "\n" (errs |> List.truncate 8))

let private countPrim (pred: CpsPrim -> bool) (e: CpsExpr) : int =
    let mutable n = 0
    let stack = System.Collections.Generic.Stack<CpsExpr>()
    stack.Push e
    while stack.Count > 0 do
        match stack.Pop() with
        | CpsLetPrim (_, p, _, b) ->
            if pred p then n <- n + 1
            stack.Push b
        | CpsLetVal (_, _, b) | CpsLetLoad (_, _, _, _, b) | CpsStore (_, _, _, b)
        | CpsLetAllocBox (_, _, b) | CpsLetLoadBox (_, _, b) | CpsStoreBox (_, _, b)
        | CpsLetMakeClosure (_, _, _, b) | CpsLetEnvGet (_, _, b)
        | CpsLetJsPropGet (_, _, _, b) | CpsJsPropSet (_, _, _, b)
        | CpsLetJsPropGetDyn (_, _, _, b) | CpsJsPropSetDyn (_, _, _, b)
        | CpsLetJsNewArray (_, _, b) | CpsLetFuncAddr (_, _, b) | CpsLetICGet (_, _, _, _, b)
        | CpsPushCatch (_, b) | CpsPopCatch b | CpsGuard (_, _, _, b) -> stack.Push b
        | CpsLetCont (_, _, _, cb, b) -> stack.Push b; stack.Push cb
        | CpsIfRawBool (_, t, f) | CpsIfTaggedBool (_, t, f) -> stack.Push f; stack.Push t
        | CpsTry (b, cs, ca) ->
            stack.Push b
            for (_, _, cb) in cs do stack.Push cb
            match ca with Some x -> stack.Push x | None -> ()
        | CpsLetRec (fs, b) ->
            stack.Push b
            for f in fs do stack.Push f.Body
        | CpsAppCont _ | CpsAppFun _ | CpsAppFunIndirect _ | CpsAppJsFun _
        | CpsAppJsFunIndirect _ | CpsAppJsClosure _ | CpsAppInternalClosure _
        | CpsThrow _ | CpsTransfer _ | CpsHalt _ -> ()
    n

let private countLoads (e: CpsExpr) : int =
    let mutable n = 0
    let stack = System.Collections.Generic.Stack<CpsExpr>()
    stack.Push e
    while stack.Count > 0 do
        match stack.Pop() with
        | CpsLetLoad (_, _, _, _, b) -> n <- n + 1; stack.Push b
        | CpsLetVal (_, _, b) | CpsLetPrim (_, _, _, b) | CpsStore (_, _, _, b)
        | CpsLetAllocBox (_, _, b) | CpsLetLoadBox (_, _, b) | CpsStoreBox (_, _, b)
        | CpsLetMakeClosure (_, _, _, b) | CpsLetEnvGet (_, _, b)
        | CpsLetJsPropGet (_, _, _, b) | CpsJsPropSet (_, _, _, b)
        | CpsLetJsPropGetDyn (_, _, _, b) | CpsJsPropSetDyn (_, _, _, b)
        | CpsLetJsNewArray (_, _, b) | CpsLetFuncAddr (_, _, b) | CpsLetICGet (_, _, _, _, b)
        | CpsPushCatch (_, b) | CpsPopCatch b | CpsGuard (_, _, _, b) -> stack.Push b
        | CpsLetCont (_, _, _, cb, b) -> stack.Push b; stack.Push cb
        | CpsIfRawBool (_, t, f) | CpsIfTaggedBool (_, t, f) -> stack.Push f; stack.Push t
        | CpsTry (b, cs, ca) ->
            stack.Push b
            for (_, _, cb) in cs do stack.Push cb
            match ca with Some x -> stack.Push x | None -> ()
        | CpsLetRec (fs, b) ->
            stack.Push b
            for f in fs do stack.Push f.Body
        | _ -> ()
    n

let private testScopedGvn () =
    let a = intId "a"
    let b = intId "b"
    let ptr = refId "ptr"
    let cond = intId "cond"
    let s1 = intId "s1"
    let s2 = intId "s2"
    let l1 = intId "l1"
    let l2 = intId "l2"
    let l3 = intId "l3"
    let k = gen "k"
    let r = intId "r"
    let body =
        CpsLetPrim(s1, CpsOp (IAdd W64), [CpsVar a; CpsVar b],
        CpsLetLoad(l1, W64, LoadKind.stated ValueKind.Int, CpsVar ptr,
        CpsLetCont(k, [], OneShot,
            // Pure op `b + a` commutes with `s1` and survives store; load `l2` invalidated inside contBody.
            CpsStore(W64, CpsVar ptr, CpsConst 99L,
            CpsLetPrim(s2, CpsOp (IAdd W64), [CpsVar b; CpsVar a],
            CpsLetLoad(l2, W64, LoadKind.stated ValueKind.Int, CpsVar ptr,
            CpsLetLoad(l3, W64, LoadKind.stated ValueKind.Int, CpsVar ptr,
            CpsLetPrim(r, CpsOp (IAdd W64), [CpsVar s2; CpsVar l3],
            CpsHalt (CpsVar r)))))),
            CpsIfRawBool(CpsVar cond, CpsAppCont(k, []), CpsHalt (CpsVar l1)))))
    let p = prog [a; b; ptr; cond] body
    let p', stats = sccpGvnPass p
    checkVerify "scopedGvn" p'
    if stats.GvnHits <> 1L then failwithf "expected 1 pure GVN hit (commuted a+b), got %d" stats.GvnHits
    if stats.MemForwarded <> 2L then failwithf "expected 2 store-to-load forwards (l2,l3->99L, not l2->l1 across store/cont), got fwd=%d memGvn=%d" stats.MemForwarded stats.MemGvnHits
    let fBody = p'.Functions.Head.Body
    if countLoads fBody <> 1 then failwithf "expected 1 load remaining (only l1), got %d" (countLoads fBody)

let private testConstFoldAndIdentities () =
    let x = intId "x"
    let t1 = intId "t1"
    let t2 = intId "t2"
    let t3 = intId "t3"
    let t4 = intId "t4"
    let c = intId "c"
    let body =
        CpsLetPrim(t1, CpsOp (IAdd W32), [CpsConst 0x7FFFFFFFL; CpsConst 1L],
        CpsLetPrim(t2, CpsOp (ISub W64), [CpsVar x; CpsVar x],
        CpsLetPrim(t3, CpsOp (IXor W64), [CpsVar x; CpsConst 0L],
        CpsLetPrim(t4, CpsOp (IAdd W64), [CpsVar t2; CpsVar t3],
        CpsLetPrim(c, CpsOp (ICmp (W32, Lt)), [CpsVar t1; CpsConst 0L],
        CpsIfRawBool(CpsVar c, CpsHalt (CpsVar t4), CpsHalt (CpsConst 999L)))))))
    let p = prog [x] body
    let p', stats = sccpGvnPass p
    checkVerify "constFold" p'
    if stats.ConstantsFolded < 2L then failwithf "expected >=2 constants folded, got %d" stats.ConstantsFolded
    if stats.ExprsSimplified < 2L then failwithf "expected >=2 identities simplified, got %d" stats.ExprsSimplified
    if stats.BranchesFolded <> 1L then failwithf "expected 1 branch folded, got %d" stats.BranchesFolded
    match p'.Functions.Head.Body with
    | CpsLetVal (_, CpsConst -2147483648L, _) -> ()
    | other -> failwithf "expected sign-extended W32 MinValue, got %A" other

let private testLexicalBce () =
    let i = intId "i"
    let len = intId "len"
    let c0 = intId "c0"
    let c1 = intId "c1"
    let c2 = intId "c2"
    let c3 = intId "c3"
    let body =
        CpsLetPrim(c0, CpsOp (ICmp (W64, Ge)), [CpsVar i; CpsConst 0L],
        CpsIfRawBool(CpsVar c0,
            CpsLetPrim(c1, CpsOp (ICmp (W64, Lt)), [CpsVar i; CpsVar len],
            CpsIfRawBool(CpsVar c1,
                CpsLetPrim(c2, CpsOp (ICmpU (W64, Lt)), [CpsVar i; CpsVar len],
                CpsLetPrim(c3, CpsOp (ICmp (W64, Ge)), [CpsVar i; CpsConst 0L],
                CpsIfRawBool(CpsVar c2,
                    CpsIfRawBool(CpsVar c3, CpsHalt (CpsConst 1L), CpsHalt (CpsConst 2L)),
                    CpsHalt (CpsConst 3L)))),
                CpsHalt (CpsConst 4L))),
            CpsHalt (CpsConst 5L)))
    let p = prog [i; len] body
    let p', stats = sccpGvnPass p
    checkVerify "lexicalBce" p'
    if stats.BceFolded <> 2L then failwithf "expected 2 BCE checks folded (ICmpU Lt + ICmp Ge from signed 0<=i<len), got %d" stats.BceFolded
    if stats.BranchesFolded <> 2L then failwithf "expected 2 branches folded after BCE+alias, got %d" stats.BranchesFolded
    let remainingCmps = countPrim (function CpsOp (ICmp _ | ICmpU _) -> true | _ -> false) p'.Functions.Head.Body
    if remainingCmps <> 2 then failwithf "expected only outer 2 guards (c0, c1) remaining, got %d" remainingCmps

let private testLexicalLicm () =
    let a = intId "a"
    let b = intId "b"
    let ptr = refId "ptr"
    let n = intId "n"
    let loopK = gen "loop"
    let i = intId "i"
    let acc = intId "acc"
    let inv = intId "inv"
    let ld = intId "ld"
    let cond = intId "cond"
    let acc' = intId "acc2"
    let i' = intId "i2"
    let body =
        CpsLetCont(loopK, [i; acc], OneShot,
            CpsLetPrim(inv, CpsOp (IAdd W64), [CpsVar a; CpsVar b],
            CpsLetLoad(ld, W64, LoadKind.stated ValueKind.Int, CpsVar ptr,
            CpsLetPrim(cond, CpsOp (ICmp (W64, Lt)), [CpsVar i; CpsVar n],
            CpsIfRawBool(CpsVar cond,
                CpsLetPrim(acc', CpsOp (IAdd W64), [CpsVar acc; CpsVar inv],
                CpsLetPrim(i', CpsOp (IAdd W64), [CpsVar i; CpsConst 1L],
                CpsAppCont(loopK, [CpsVar i'; CpsVar acc']))),
                CpsHalt (CpsVar ld))))),
            CpsAppCont(loopK, [CpsConst 0L; CpsConst 0L]))
    let p = prog [a; b; ptr; n] body
    let p', stats = licmPass p
    checkVerify "licm-basic" p'
    if stats.Hoisted <> 2L then failwithf "expected 2 hoisted bindings (inv + ld), got %d" stats.Hoisted
    // Verify hoisted bindings sit above `CpsLetCont loop`.
    match p'.Functions.Head.Body with
    | CpsLetPrim (v1, _, _, CpsLetLoad (v2, _, _, _, CpsLetCont (k, _, _, _, _)))
        when v1 = inv && v2 = ld && k = loopK -> ()
    | other -> failwithf "expected inv & ld hoisted above loop, got %A" other

let private testLicmSafety () =
    let a = intId "a"
    let b = intId "b"
    let pRef = refId "pRef"
    let loopK = gen "loop"
    let i = intId "i"
    let divV = intId "divV"
    let ra = rawAddrId "ra"
    let ld = intId "ld"
    let i' = intId "i2"
    let c = intId "c"
    // Loop with store (blocks load hoist), IDiv (may-trap, not total), and conditional entry.
    let body =
        CpsLetCont(loopK, [i], OneShot,
            CpsLetPrim(divV, CpsOp (IDiv W64), [CpsVar a; CpsVar b],
            CpsLetLoad(ld, W64, LoadKind.stated ValueKind.Int, CpsVar pRef,
            CpsStore(W64, CpsVar pRef, CpsVar divV,
            CpsLetPrim(i', CpsOp (IAdd W64), [CpsVar i; CpsConst 1L],
            CpsAppCont(loopK, [CpsVar i']))))),
            CpsLetPrim(c, CpsOp (ICmp (W64, Gt)), [CpsVar a; CpsConst 0L],
            CpsIfRawBool(CpsVar c, CpsAppCont(loopK, [CpsConst 0L]), CpsHalt (CpsConst 0L))))
    ignore ra
    let p = prog [a; b; pRef] body
    let p', stats = licmPass p
    checkVerify "licm-safety" p'
    if stats.Hoisted <> 0L then failwithf "expected 0 hoisted (IDiv not total, store blocks load, not unconditional entry), got %d" stats.Hoisted

    // RawAddr must NOT hoist across a call/alloc inside loop.
    let k2 = gen "loop2"
    let j = intId "j"
    let j' = intId "j2"
    let ra2 = rawAddrId "ra2"
    let dummy = intId "dummy"
    let body2 =
        CpsLetCont(k2, [j], OneShot,
            CpsLetPrim(ra2, CpsOp (IAdd W64), [CpsVar a; CpsConst 8L],
            CpsLetAllocBox(dummy, CpsConst 0L,
            CpsLetPrim(j', CpsOp (IAdd W64), [CpsVar j; CpsConst 1L],
            CpsAppCont(k2, [CpsVar j'])))),
            CpsAppCont(k2, [CpsConst 0L]))
    let p2 = prog [a] body2
    let p2', stats2 = licmPass p2
    checkVerify "licm-rawaddr" p2'
    if stats2.Hoisted <> 0L then failwithf "expected 0 hoisted (RawAddr across alloc), got %d" stats2.Hoisted

let private testSyntacticLsr () =
    let n = intId "n"
    let loopK = gen "loop"
    let i = intId "i"
    let acc = intId "acc"
    let off = intId "off"
    let cond = intId "cond"
    let acc' = intId "acc2"
    let i' = intId "i2"
    let body =
        CpsLetCont(loopK, [i; acc], OneShot,
            CpsLetPrim(cond, CpsOp (ICmp (W64, Lt)), [CpsVar i; CpsVar n],
            CpsIfRawBool(CpsVar cond,
                CpsLetPrim(off, CpsOp (IMul W64), [CpsVar i; CpsConst 8L],
                CpsLetPrim(acc', CpsOp (IAdd W64), [CpsVar acc; CpsVar off],
                CpsLetPrim(i', CpsOp (IAdd W64), [CpsVar i; CpsConst 1L],
                CpsAppCont(loopK, [CpsVar i'; CpsVar acc'])))),
                CpsHalt (CpsVar acc))),
            CpsAppCont(loopK, [CpsConst 0L; CpsConst 0L]))
    let p = prog [n] body
    let p', stats = lsrPass p
    checkVerify "lsr" p'
    if stats.Reduced <> 1L then failwithf "expected 1 LSR reduction, got %d" stats.Reduced
    match p'.Functions.Head.Body with
    | CpsLetCont (_, pars, _, contBody, CpsAppCont (_, initArgs)) ->
        if pars.Length <> 3 || initArgs.Length <> 3 then
            failwithf "expected 3 params/initArgs after LSR, got %d/%d" pars.Length initArgs.Length
        if initArgs.[2] <> CpsConst 0L then
            failwithf "expected LSR init offset 0, got %A" initArgs.[2]
        let muls = countPrim (function CpsOp (IMul _) -> true | _ -> false) contBody
        if muls <> 0 then failwithf "expected 0 IMul in loop body after LSR, got %d" muls
    | other -> failwithf "unexpected LSR output: %A" other

let private testColdBranchSink () =
    let a = intId "a"
    let b = intId "b"
    let cond = intId "cond"
    let cold = intId "cold"
    let body =
        CpsLetPrim(cold, CpsOp (IAdd W64), [CpsVar a; CpsVar b],
        CpsIfRawBool(CpsVar cond, CpsHalt (CpsVar a), CpsHalt (CpsVar cold)))
    let p = prog [a; b; cond] body
    let p', stats = sinkPass p
    checkVerify "sink" p'
    if stats.Sunk <> 1L then failwithf "expected 1 sunk binding, got %d" stats.Sunk
    match p'.Functions.Head.Body with
    | CpsIfRawBool (_, CpsHalt _, CpsLetPrim (v, _, _, CpsHalt _)) when v = cold -> ()
    | other -> failwithf "expected cold binding sunk into else branch, got %A" other

let private testStackSafety () =
    let x = intId "x"
    let mutable acc = x
    let mutable body = CpsHalt (CpsVar acc)
    let depth = 5000
    let vars = Array.init depth (fun i -> intId ("s_" + string i))
    let mutable cur = CpsHalt (CpsVar vars.[depth - 1])
    for i = depth - 1 downto 1 do
        cur <- CpsLetPrim(vars.[i], CpsOp (IAdd W64), [CpsVar vars.[i - 1]; CpsConst 1L], cur)
    cur <- CpsLetPrim(vars.[0], CpsOp (IAdd W64), [CpsVar x; CpsConst 1L], cur)
    let p = prog [x] cur
    let p1, _ = sccpGvnPass p
    let p2, _ = licmPass p1
    let p3, _ = lsrPass p2
    let p4, _ = sinkPass p3
    ignore p4
    ignore body
    ignore acc

let private testRawBoolNonZeroTruthy () =
    let depth = intId "depth"
    let d1 = intId "d1"
    let body =
        CpsIfRawBool(CpsVar depth,
            CpsLetPrim(d1, CpsOp (ISub W64), [CpsVar depth; CpsConst 1L], CpsHalt (CpsVar d1)),
            CpsHalt (CpsConst 0L))
    let p = prog [depth] body
    let p', stats = sccpGvnPass p
    checkVerify "rawBoolNonZeroTruthy" p'
    if stats.ConstantsFolded <> 0L then
        failwithf "must not assume non-zero raw bool equals 1L (folded %d consts)" stats.ConstantsFolded
    match p'.Functions.Head.Body with
    | CpsIfRawBool (CpsVar c, CpsLetPrim (v, CpsOp (ISub W64), [CpsVar x; CpsConst 1L], CpsHalt _), _)
        when c = depth && v = d1 && x = depth -> ()
    | other -> failwithf "expected ISub W64 on depth preserved, got %A" other

let runAll () : int =
    let tests =
        [ "scopedGvn", testScopedGvn
          "constFoldAndIdentities", testConstFoldAndIdentities
          "lexicalBce", testLexicalBce
          "rawBoolNonZeroTruthy", testRawBoolNonZeroTruthy
          "lexicalLicm", testLexicalLicm
          "licmSafety", testLicmSafety
          "syntacticLsr", testSyntacticLsr
          "coldBranchSink", testColdBranchSink
          "stackSafety5000", testStackSafety ]
    let mutable failures = 0
    for (name, fn) in tests do
        try
            fn ()
            printfn "  PASS CpsPasses.%s" name
        with ex ->
            failures <- failures + 1
            printfn "  FAIL CpsPasses.%s: %s" name ex.Message
    failures
