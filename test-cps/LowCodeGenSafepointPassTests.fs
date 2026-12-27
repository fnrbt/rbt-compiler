module TestCps.LowCodeGenSafepointPassTests

// The LowIR safepoint pass of compiler/CodeGen/LowCodeGen.fs that rematerialises raw
// heap addresses across safepoints (with the heap base read through the context
// recognised as the heap base). The collector moves every object: an address held
// across a collection must be rebuilt from a reference. Which registers are roots is
// decided by their stated kinds alone; LowCodeGenGcBitmapTests checks the stack maps.

open Js.IR.LowIR
open Js.IR.Types
open Js.Runtime.Context
open TestRegs

let private smi (n: int64) = (n <<< 3) ||| 1L

let private require condition message =
    if not condition then failwith message

let private registry () =
    Js.Program.ensureJitInitialized() |> ignore
    Js.Compile.Compile.getBuiltinRegistry()

/// Names of the primitive operations of a straight-line body, in order.
let rec private opNames (expr: Expr) : string list =
    match expr with
    | LetPrim(_, LowBuiltin name, _, b) -> name :: opNames b
    | LetPrim(_, LowOp (IAdd _), _, b) -> "add" :: opNames b
    | LetPrim(_, LowOp (ISub _), _, b) -> "sub" :: opNames b
    | LetPrim(_, _, _, b) -> "prim" :: opNames b
    | LetAllocPtr(_, b) -> "AllocPtr" :: opNames b
    | LetLoad(_, _, _, b) -> "load" :: opNames b
    | LetAtom(_, _, b) -> opNames b
    | Store(_, _, _, b) -> "store" :: opNames b
    | Call(_, name, _, b) -> ("call " + name) :: opNames b
    | Return _ -> [ "return" ]
    | _ -> [ "?" ]

let private rematMain (main: Expr) : Expr =
    (Js.IR.LowCodeGen.rematerializeAddressesForTesting (registry ()) { Functions = []; Main = main }).Main

let private ctxHeapBaseAddr () =
    let ctx = Js.IR.LowCodeGen.getRuntimeContextAddress ()
    require (ctx <> 0L) "the engine did not tell the backend where the runtime context is"
    ctx + ContextOffsets.HeapBase

/// Run `f` with the backend not knowing the context address (the state before the fix).
let private withoutContextAddress (f: unit -> 'a) : 'a =
    let saved = Js.IR.LowCodeGen.getRuntimeContextAddress ()
    Js.IR.LowCodeGen.setRuntimeContextAddress 0L
    try f () finally Js.IR.LowCodeGen.setRuntimeContextAddress saved

let private pass name = printfn "  [safepoint-pass] %-58s ok" name

// ---- rematerialisation ------------------------------------------------------

let private testObjectAddressAcrossAllocation () =
    // a = address of the object r; <allocation: may collect>; load [a]
    let main =
        LetJsNewArray(r 0, [Lit (smi 1L)],
            LetPrim(ra 1, LowBuiltin "heap_abs_from_ref", [Vreg (r 0)],
                LetAllocPtr(ra 2,
                    LetLoad(r 3, W32, Vreg (ra 1),
                        Return(Vreg (r 3))))))
    match rematMain main with
    | LetJsNewArray(_, _, rest) ->
        let ops = opNames rest
        require (ops = [ "heap_abs_from_ref"; "gc_addr_to_ref"; "AllocPtr"; "gc_ref_to_addr"; "load"; "return" ])
            (sprintf "object address: expected ref/rebuild around the allocation, got %A" ops)
        // The SAME vreg is rebound after the safepoint (uses through loops see it).
        let rec rebound e =
            match e with
            | LetPrim(v, LowBuiltin "gc_ref_to_addr", [Vreg _; Vreg old], _) -> v.Id = 1 && old.Id = 1
            | LetPrim(_, _, _, b) | LetAllocPtr(_, b) -> rebound b
            | _ -> false
        require (rebound rest) "object address: the address vreg is not rebound in place"
    | other -> failwithf "object address: unexpected shape %A" other
    pass "object address is rebuilt after an allocation"

let private testInteriorAddressAcrossAllocation () =
    // d = a + 8 (interior of a); <allocation>; load [d]
    let main =
        LetJsNewArray(r 0, [Lit (smi 1L)],
            LetPrim(ra 1, LowBuiltin "heap_abs_from_ref", [Vreg (r 0)],
                LetPrim(ra 2, LowOp (IAdd W64), [Vreg (ra 1); Lit 8L],
                    LetAllocPtr(ra 3,
                        LetLoad(r 4, W32, Vreg (ra 2),
                            Return(Vreg (r 4)))))))
    match rematMain main with
    | LetJsNewArray(_, _, rest) ->
        let ops = opNames rest
        // off = d - a ; r = ref(a) ; <safepoint> ; a = addr(r) ; d = a + off
        require (ops = [ "heap_abs_from_ref"; "add"; "sub"; "gc_addr_to_ref"; "AllocPtr"; "gc_ref_to_addr"; "add"; "load"; "return" ])
            (sprintf "interior address: got %A" ops)
    | other -> failwithf "interior address: unexpected shape %A" other
    pass "interior address is rebuilt as base + offset"

let private testAddressNotLiveIsUntouched () =
    let main =
        LetJsNewArray(r 0, [Lit (smi 1L)],
            LetPrim(ra 1, LowBuiltin "heap_abs_from_ref", [Vreg (r 0)],
                LetLoad(r 2, W32, Vreg (ra 1),
                    LetAllocPtr(ra 3,
                        Return(Vreg (r 2))))))
    require (rematMain main = main) "an address that is dead at the safepoint must not be touched"
    pass "address dead at the safepoint: no code added"

let private testUnknownBaseIsReported () =
    // heapBase + (ref + 8): an address whose object is not known.
    let main =
        LetJsNewArray(r 0, [Lit (smi 1L)],
            LetPrim(ra 1, LowBuiltin "HeapBase", [],
                LetPrim(ri 2, LowOp (IAdd W64), [Vreg (r 0); Lit 8L],
                    LetPrim(ra 3, LowOp (IAdd W64), [Vreg (ra 1); Vreg (ri 2)],
                        LetAllocPtr(ra 4,
                            LetLoad(r 5, W32, Vreg (ra 3),
                                Return(Vreg (r 5))))))))
    let before = Js.IR.LowCodeGen.rawHeapPointerFindings.Count
    rematMain main |> ignore
    let findings = Js.IR.LowCodeGen.rawHeapPointerFindings
    require (findings.Count = before + 1) "an address with no known base live across a safepoint must be a lint finding"
    let last = findings.[findings.Count - 1]
    require (last.Live |> List.exists (fun (v, _) -> v.Id = 3)) (sprintf "the finding must name v3, got %A" last.Live)
    pass "address with unknown base is a lint finding"

let private testContextLoadedHeapBaseIsTheHeapBase () =
    // The older runtime builtins: hb = load64 [ctx + HeapBase]; a = ref + hb.
    let body hbAddr =
        LetJsNewArray(r 0, [Lit (smi 1L)],
            LetLoad(ra 1, W64, Lit hbAddr,
                LetPrim(ra 2, LowOp (IAdd W64), [Vreg (r 0); Vreg (ra 1)],
                    LetAllocPtr(ra 3,
                        LetLoad(r 4, W32, Vreg (ra 2),
                            Return(Vreg (r 4)))))))
    let main = body (ctxHeapBaseAddr ())
    let ops = match rematMain main with LetJsNewArray(_, _, rest) -> opNames rest | _ -> []
    require (ops = [ "load"; "add"; "gc_addr_to_ref"; "AllocPtr"; "gc_ref_to_addr"; "load"; "return" ])
        (sprintf "context-loaded heap base: got %A" ops)
    // Without the context address the same code is an unknown integer (the old behaviour).
    let untouched = withoutContextAddress (fun () -> rematMain main = main)
    require untouched "without the context address the load must not be recognised"
    // Through a computed address too: ctx literal + field offset.
    let ctx = Js.IR.LowCodeGen.getRuntimeContextAddress ()
    let viaSum =
        LetJsNewArray(r 0, [Lit (smi 1L)],
            LetAtom(ra 5, Lit ctx,
                LetPrim(ra 6, LowOp (IAdd W64), [Vreg (ra 5); Lit ContextOffsets.HeapBase],
                    LetLoad(ra 1, W64, Vreg (ra 6),
                        LetPrim(ra 2, LowOp (IAdd W64), [Vreg (r 0); Vreg (ra 1)],
                            LetAllocPtr(ra 3,
                                LetLoad(r 4, W32, Vreg (ra 2),
                                    Return(Vreg (r 4)))))))))
    let ops2 = match rematMain viaSum with LetJsNewArray(_, _, rest) -> opNames rest | _ -> []
    require (List.contains "gc_addr_to_ref" ops2) (sprintf "heap base through a computed context address: got %A" ops2)
    pass "heap base read through the context is the heap base"

let private testPollCoverage () =
    let fn name body =
        { Name = name; Params = [r 0]; ThisParam = false; EnvParam = false
          DirectCallAbi = true; Body = body }
    let forward target = Call(r 1, target, [Vreg (r 0)], Return(Vreg (r 1)))
    let poll n tail = LetPrim(ri n, LowBuiltin "__rbt_preempt_poll", [], tail)
    let loop = Label("again", CaseRawBool(Lit 0L, Goto "again", Return(Vreg (r 0))))
    let functions =
        [ fn "outer" (forward "thunk")
          fn "thunk" (forward "worker")
          fn "worker" loop
          fn "leaf" (Return(Vreg (r 0)))
          fn "toLeaf" (forward "leaf")
          fn "excluded" loop
          fn "toExcluded" (forward "excluded")
          fn "external" (forward "unknown")
          fn "left" (forward "right")
          fn "right" (forward "left")
          fn "explicit" (poll 1 (Label("again", poll 2 (Goto "again"))))
          fn "duplicate" (poll 1 (poll 2 (Return(Vreg (ri 2))))) ]
    let program = insertPreemptPolls ((=) "excluded") { Functions = functions; Main = Return(Lit 0L) }
    let body name = (program.Functions |> List.find (fun f -> f.Name = name)).Body
    let roots name = Js.IR.LowCodeGen.computeAllocSafepointRootsForTesting (body name)
    for name in ["thunk"; "leaf"; "excluded"] do
        require ((roots name).Length = 0) (name + ": unexpected entry poll")
    for name in ["outer"; "toLeaf"; "toExcluded"; "external"; "left"; "right"] do
        match body name with
        | LetPrim(_, LowBuiltin "__rbt_preempt_poll", [], Call _) -> ()
        | _ -> failwithf "%s: missing entry check" name
    let worker = roots "worker"
    require (worker.Length = 2 && Array.forall (Array.contains (r 0)) worker)
        "worker entry and loop checks must both trace the argument"
    require ((roots "explicit").Length = 2) "entry and back-edge already have explicit checks"
    match body "duplicate" with
    | LetPrim(_, LowBuiltin "__rbt_preempt_poll", [], LetAtom(v, Lit 0L, Return(Vreg result)))
        when v = result -> ()
    | _ -> failwith "coalesced check lost its live result"
    pass "entry checks, bounded forwarding, live roots and back-edges"

// ---- executed: the address really is rebuilt --------------------------------------

let private testAddressSurvivesARealCollection () =
    let jit = Js.Program.ensureJitInitialized()
    // arr = [41]; a = address of arr; force a collection; read arr[0] through a.
    let main =
        LetJsNewArray(r 0, [Lit (smi 41L)],
            LetPrim(ra 1, LowBuiltin "heap_abs_from_ref", [Vreg (r 0)],
                LetPrim(ra 2, LowOp (IAdd W64), [Vreg (ra 1); Lit 8L],
                    LetAllocPtr(ra 100,
                        LetPrim(ra 101, LowBuiltin "CtxPtr", [],
                            LetPtrAdd(ra 102, Vreg (ra 101), Lit ContextOffsets.AllocEnd,
                                Store(W64, Vreg (ra 102), Vreg (ra 100),
                                    LetAllocPtr(ra 3,
                                        LetLoad(r 4, W32, Vreg (ra 2),
                                            Return(Vreg (r 4)))))))))))
    let func, _ = Js.Compile.Compile.compileLowProgramForTesting jit { Functions = []; Main = main }
    let poisonBefore = Js.Runtime.Builtins.setGcPoison true
    try
        let gcBefore = Js.Runtime.Builtins.gcMinorCount()
        let result = Js.Compile.Compile.runWithHeapNamed "safepoint-pass-address-survives" func
        require (Js.Runtime.Builtins.gcMinorCount() > gcBefore) "the allocation was meant to collect"
        require ((result &&& 0xFFFFFFFFL) = smi 41L)
            (sprintf "an interior address read after a collection: expected 0x%X, got 0x%X" (smi 41L) result)
    finally
        Js.Runtime.Builtins.setGcPoison poisonBefore |> ignore
    pass "interior address is valid after a real collection (poisoned)"

let runAll () =
    printfn ""
    printfn "=============================================="
    printfn "      LOWIR SAFEPOINT PASS TEST SUITE"
    printfn "=============================================="
    let tests =
        [ "object address", testObjectAddressAcrossAllocation
          "interior address", testInteriorAddressAcrossAllocation
          "dead address", testAddressNotLiveIsUntouched
          "unknown base", testUnknownBaseIsReported
          "context heap base", testContextLoadedHeapBaseIsTheHeapBase
          "preemption coverage", testPollCoverage
          "real collection", testAddressSurvivesARealCollection ]
    let mutable failures = 0
    for (name, test) in tests do
        try test ()
        with ex ->
            failures <- failures + 1
            printfn "  [safepoint-pass] FAIL %s: %s" name ex.Message
    printfn "  safepoint passes: %d tests, %d FAIL" tests.Length failures
    failures
