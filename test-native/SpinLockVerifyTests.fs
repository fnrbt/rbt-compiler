/// Compile-time spinlock safety tests:
/// 1. `[<InlineIfLambda>]` / `let inline` combinator force-inlining & beta-reduction in
///    `TypedLower` (zero closure allocation, zero indirect call, passes `[<NoAlloc>]` and
///    `noAllocUnderSpinLock`, fails closed on non-inlinable dynamic closures).
/// 2. Region-aware `IrVerify.noAllocUnderSpinLockPass` CFG dataflow verification over LowIR
///    (allocations, hidden struct tuples, transitive callees, `[<SpinLockForbid>]`, indirect
///    calls, unbalanced branches/exits/loops/underflow, tail-call release, `--verify-spinlocks`).
module TestNative.SpinLockVerifyTests

open System
open System.IO
open System.Runtime.InteropServices
open Js.IR
open Js.IR.Types
open Js.IR.LowIR
open Js.Native

let private commonPrelude =
    String.concat "\n"
      [ "module SL"
        "type CompilerIntrinsicAttribute(name: string) ="
        "    inherit System.Attribute()"
        "type NoAllocAttribute() ="
        "    inherit System.Attribute()"
        "type SpinLockAcquireAttribute() ="
        "    inherit System.Attribute()"
        "type SpinLockReleaseAttribute() ="
        "    inherit System.Attribute()"
        "type SpinLockForbidAttribute() ="
        "    inherit System.Attribute()"
        "[<CompilerIntrinsic(\"ptr_read64\")>]"
        "let ptrRead64 (addr: int64) : int64 = 0L"
        "[<CompilerIntrinsic(\"ptr_write64\")>]"
        "let ptrWrite64 (addr: int64) (value: int64) : unit = ()"
        "[<NoAlloc; SpinLockAcquire>]"
        "let spinLockK (lk: int64) : unit ="
        "    ptrWrite64 lk (ptrRead64 lk + 1L)"
        "[<NoAlloc; SpinLockRelease>]"
        "let spinUnlockK (lk: int64) : unit ="
        "    ptrWrite64 lk (ptrRead64 lk - 1L)"
        "[<SpinLockForbid>]"
        "let rec yieldProc (n: int) : unit ="
        "    if n > 100 then yieldProc (n - 1) else ()"
        "let inline withSpinLock (lk: int64) ([<InlineIfLambda>] body: unit -> 'a) : 'a ="
        "    spinLockK lk"
        "    let r = body ()"
        "    spinUnlockK lk"
        "    r"
        "" ]

let private writeCase (dir: string) (name: string) (body: string) =
    let path = Path.Combine(dir, name)
    File.WriteAllText(path, commonPrelude + body + "\n")
    path

let private countLowIrNodes (pred: Expr -> bool) (expr: Expr) : int =
    let mutable n = 0
    let work = Collections.Generic.Stack<Expr>()
    work.Push expr
    while work.Count > 0 do
        let cur = work.Pop()
        if pred cur then n <- n + 1
        iterExprSteps work.Push cur
    n

let private expectCompileError (label: string) (requiredSubstrings: string list) (run: unit -> unit) : int =
    try
        run ()
        printfn "  FAIL: %s: expected compile failure, but succeeded" label
        1
    with ex ->
        let msg = ex.Message
        let missing = requiredSubstrings |> List.filter (fun s -> not (msg.Contains(s, StringComparison.Ordinal)))
        if missing.IsEmpty then
            printfn "  PASS: %s (rejected as expected)" label
            0
        else
            printfn "  FAIL: %s: error missing [%s]; got: %s"
                label (String.concat ", " missing) (msg.Replace("\n", " | "))
            1

let private runWithHostBuf (bytes: int) (f: int64 -> int) : int =
    let mem = NativeMemory.AllocZeroed(unativeint bytes)
    try
        let addr = int64 (NativeInterop.NativePtr.toNativeInt (NativeInterop.NativePtr.ofVoidPtr<byte> mem))
        f addr
    finally
        NativeMemory.Free mem

/// 1. [<NoAlloc>] function calling `inline` + `[<InlineIfLambda>]` `withSpinLock`:
///    zero closure allocation, zero indirect call, passes `verifyNoAlloc` + `verifySpinLocks`,
///    and executes natively with 0 heap bytes allocated!
let private testNoAllocWithSpinLock (dir: string) : int =
    let src =
        String.concat "\n"
          [ "[<NoAlloc>]"
            "let updateUnderLock (lk: int64) (buf: int64) (delta: int64) : int64 ="
            "    let mutable acc = 0L"
            "    withSpinLock lk (fun () ->"
            "        let cur = ptrRead64 buf"
            "        let next = cur + delta"
            "        ptrWrite64 buf next"
            "        acc <- next * 2L)"
            "    acc"
            "let main (buf: int64) : int64 ="
            "    let lk = buf"
            "    let data = buf + 8L"
            "    ptrWrite64 data 20L"
            "    let r = updateUnderLock lk data 5L"
            "    let lockBalance = ptrRead64 lk"
            "    r + lockBalance * 1000L" ]
    let path = writeCase dir "noalloc_with_spinlock.fs" src
    let mutable failures = 0
    try
        let lowered = AotFrontDoor.lowerSources (AotFrontDoor.defaultOptions [ path ] "main")
        let targetFn =
            lowered.Program.Functions
            |> List.tryFind (fun f -> f.Name.StartsWith "SL_updateUnderLock")
        let lambdaFns =
            lowered.Program.Functions
            |> List.filter (fun f -> f.Name.StartsWith "__typed_lambda")
        match targetFn with
        | None ->
            printfn "  FAIL: [<NoAlloc>] withSpinLock: SL_updateUnderLock missing from LowIR"
            failures <- failures + 1
        | Some fn ->
            let heapRecs = countLowIrNodes (function LetHeapRecord _ -> true | _ -> false) fn.Body
            let indirects = countLowIrNodes (function CallIndirect _ | JsCallIndirect _ -> true | _ -> false) fn.Body
            if heapRecs = 0 && indirects = 0 && lambdaFns.IsEmpty then
                printfn "  PASS: [<NoAlloc>] withSpinLock: zero LetHeapRecord, zero CallIndirect, zero __typed_lambda"
            else
                printfn "  FAIL: [<NoAlloc>] withSpinLock: heapRecs=%d indirects=%d lambdas=%d"
                    heapRecs indirects lambdaFns.Length
                failures <- failures + 1
        failures <- failures + runWithHostBuf 64 (fun buf ->
            let metrics = AotFrontDoor.runNativeWithMetrics (AotFrontDoor.defaultOptions [ path ] "main") [ buf ] 1 3
            if metrics.Result = 50L && metrics.HeapBytesAllocated = 0L then
                printfn "  PASS: [<NoAlloc>] withSpinLock native run: result=%d HeapBytesAllocated=%d"
                    metrics.Result metrics.HeapBytesAllocated
                0
            else
                printfn "  FAIL: [<NoAlloc>] withSpinLock native run: expected result=50 alloc=0, got result=%d alloc=%d"
                    metrics.Result metrics.HeapBytesAllocated
                1)
    with ex ->
        printfn "  FAIL: [<NoAlloc>] withSpinLock crashed: %s" ex.Message
        failures <- failures + 1
    failures

/// 2. The exact `evans` `epTryReadWords` fix pattern: raw memory reads inside `withSpinLock`,
///    and `struct (status, a, b)` allocated AFTER `withSpinLock` releases the lock.
let private testStructTupleAfterSpinLock (dir: string) : int =
    let src =
        String.concat "\n"
          [ "let epTryReadWords (lk: int64) (buf: int64) ="
            "    let mutable status = 0"
            "    let mutable a = 0L"
            "    let mutable b = 0L"
            "    withSpinLock lk (fun () ->"
            "        status <- 1"
            "        a <- ptrRead64 buf"
            "        b <- ptrRead64 (buf + 8L))"
            "    struct (status, a, b)"
            "let main (buf: int64) : int64 ="
            "    let lk = buf"
            "    let data = buf + 8L"
            "    ptrWrite64 data 100L"
            "    ptrWrite64 (data + 8L) 23L"
            "    let struct (st, a, b) = epTryReadWords lk data"
            "    int64 st * 1000L + a + b + ptrRead64 lk * 100000L" ]
    let path = writeCase dir "struct_after_spinlock.fs" src
    try
        let lowered = AotFrontDoor.lowerSources (AotFrontDoor.defaultOptions [ path ] "main")
        let lambdaFns = lowered.Program.Functions |> List.filter (fun f -> f.Name.StartsWith "__typed_lambda")
        if not lambdaFns.IsEmpty then
            printfn "  FAIL: struct-after-spinlock: unexpected materialised lambda(s): %A" (lambdaFns |> List.map (fun f -> f.Name))
            1
        else
            runWithHostBuf 64 (fun buf ->
                let r = AotFrontDoor.runNative (AotFrontDoor.defaultOptions [ path ] "main") [ buf ]
                if r = 1123L then
                    printfn "  PASS: struct (status, a, b) after withSpinLock compiles cleanly (0 lambdas) and returns %d" r
                    0
                else
                    printfn "  FAIL: struct-after-spinlock: expected 1123, got %d" r
                    1)
    with ex ->
        printfn "  FAIL: struct-after-spinlock failed: %s" ex.Message
        1

/// 3. Combinator composition & F# idioms under [<NoAlloc>]:
///    - pipe `|>` and `<|`
///    - let-bound local lambda
///    - nested `withSpinLock lk1 (fun () -> withSpinLock lk2 (fun () -> ...))`
///    - nested combinator `withTwoLocks` forwarding `[<InlineIfLambda>]` to `withSpinLock`
let private testCombinatorIdiomsUnderNoAlloc (dir: string) : int =
    let src =
        String.concat "\n"
          [ "let inline withTwoLocks (lk1: int64) (lk2: int64) ([<InlineIfLambda>] body: unit -> 'a) : 'a ="
            "    withSpinLock lk1 (fun () -> withSpinLock lk2 body)"
            "[<NoAlloc>]"
            "let runIdioms (lk1: int64) (lk2: int64) (buf: int64) : int64 ="
            "    let mutable sum = 0L"
            "    let localWork () = sum <- sum + ptrRead64 buf"
            "    withSpinLock lk1 localWork"
            "    let p1 = (fun () -> ptrRead64 buf + 10L) |> withSpinLock lk1"
            "    let p2 = withSpinLock lk1 <| fun () -> ptrRead64 buf + 20L"
            "    let nested = withTwoLocks lk1 lk2 (fun () -> ptrRead64 buf + 3L)"
            "    sum + p1 + p2 + nested"
            "let main (buf: int64) : int64 ="
            "    let lk1 = buf"
            "    let lk2 = buf + 8L"
            "    let data = buf + 16L"
            "    ptrWrite64 data 7L"
            "    let r = runIdioms lk1 lk2 data"
            "    r + (ptrRead64 lk1 + ptrRead64 lk2) * 1000L" ]
    let path = writeCase dir "combinator_idioms.fs" src
    try
        let lowered = AotFrontDoor.lowerSources (AotFrontDoor.defaultOptions [ path ] "main")
        let lambdas = lowered.Program.Functions |> List.filter (fun f -> f.Name.StartsWith "__typed_lambda")
        if not lambdas.IsEmpty then
            printfn "  FAIL: combinator idioms: materialised lambda(s): %A" (lambdas |> List.map (fun f -> f.Name))
            1
        else
            runWithHostBuf 64 (fun buf ->
                let metrics = AotFrontDoor.runNativeWithMetrics (AotFrontDoor.defaultOptions [ path ] "main") [ buf ] 1 2
                // sum = 7; p1 = 17; p2 = 27; nested = 10 -> 61; lock balances both 0
                if metrics.Result = 61L && metrics.HeapBytesAllocated = 0L then
                    printfn "  PASS: combinator idioms (local lambda, |>, <|, nested withTwoLocks) under [<NoAlloc>]: result=%d alloc=%d"
                        metrics.Result metrics.HeapBytesAllocated
                    0
                else
                    printfn "  FAIL: combinator idioms: expected result=61 alloc=0, got result=%d alloc=%d"
                        metrics.Result metrics.HeapBytesAllocated
                    1)
    with ex ->
        printfn "  FAIL: combinator idioms failed: %s" ex.Message
        1

/// 4. Negative tests: allocations inside withSpinLock MUST FAIL compilation.
let private testAllocViolationsInsideSpinLock (dir: string) : int =
    let mutable failures = 0

    // 4a. Hidden struct (1, a, b) tuple allocation inside withSpinLock (the exact evans hang!)
    let pStruct = writeCase dir "bad_struct_tuple.fs" (String.concat "\n" [
        "let mutable lastTuple : struct (int * int64 * int64) = struct (0, 0L, 0L)"
        "let rec badStruct (lk: int64) (buf: int64) (n: int) ="
        "    if n > 100 then badStruct lk buf (n - 1)"
        "    else"
        "        withSpinLock lk (fun () ->"
        "            let a = ptrRead64 buf"
        "            let b = ptrRead64 (buf + 8L)"
        "            let t = struct (1, a, b)"
        "            lastTuple <- t"
        "            t)"
        "let main (buf: int64) : int64 ="
        "    let struct (s, a, b) = badStruct buf (buf + 8L) (int (ptrRead64 buf))"
        "    int64 s + a + b"
    ])
    failures <- failures + expectCompileError "hidden struct (1, a, b) inside withSpinLock"
        [ "[noAllocUnderSpinLock]"; "SL_badStruct"; "while holding spinlock" ]
        (fun () -> AotFrontDoor.lowerSources (AotFrontDoor.defaultOptions [ pStruct ] "main") |> ignore)

    // 4b. Option `Some x` inside withSpinLock
    let pOption = writeCase dir "bad_option.fs" (String.concat "\n" [
        "let mutable lastOpt : int64 option = None"
        "let rec badOption (lk: int64) (x: int64) (n: int) ="
        "    if n > 100 then badOption lk x (n - 1)"
        "    else"
        "        withSpinLock lk (fun () ->"
        "            let o = Some x"
        "            lastOpt <- o"
        "            o)"
        "let main (buf: int64) : int64 ="
        "    match badOption buf (ptrRead64 buf) (int (ptrRead64 buf)) with Some v -> v | None -> 0L"
    ])
    failures <- failures + expectCompileError "Some x inside withSpinLock"
        [ "[noAllocUnderSpinLock]"; "SL_badOption"; "while holding spinlock" ]
        (fun () -> AotFrontDoor.lowerSources (AotFrontDoor.defaultOptions [ pOption ] "main") |> ignore)

    // 4c. Record `{ A = 1; B = x }` inside withSpinLock
    let pRecord = writeCase dir "bad_record.fs" (String.concat "\n" [
        "type Pair = { A: int; B: int64 }"
        "let mutable lastPair : Pair = { A = 0; B = 0L }"
        "let rec badRecord (lk: int64) (x: int64) (n: int) ="
        "    if n > 100 then badRecord lk x (n - 1)"
        "    else"
        "        withSpinLock lk (fun () ->"
        "            let p = { A = 1; B = x }"
        "            lastPair <- p"
        "            p)"
        "let main (buf: int64) : int64 ="
        "    let p = badRecord buf (ptrRead64 buf) (int (ptrRead64 buf))"
        "    int64 p.A + p.B"
    ])
    failures <- failures + expectCompileError "record { A = 1; B = x } inside withSpinLock"
        [ "[noAllocUnderSpinLock]"; "SL_badRecord"; "while holding spinlock" ]
        (fun () -> AotFrontDoor.lowerSources (AotFrontDoor.defaultOptions [ pRecord ] "main") |> ignore)

    // 4d. Array allocation inside withSpinLock
    let pArray = writeCase dir "bad_array.fs" (String.concat "\n" [
        "let mutable sink : int[] = [||]"
        "let rec badArray (lk: int64) (n: int) : int ="
        "    if n > 100 then badArray lk (n - 1)"
        "    else"
        "        withSpinLock lk (fun () ->"
        "            let a : int[] = Array.zeroCreate (n + 1)"
        "            sink <- a"
        "            a.Length)"
        "let main (buf: int64) : int64 = int64 (badArray buf (int (ptrRead64 buf)))"
    ])
    failures <- failures + expectCompileError "Array.zeroCreate inside withSpinLock"
        [ "[noAllocUnderSpinLock]"; "SL_badArray"; "while holding spinlock" ]
        (fun () -> AotFrontDoor.lowerSources (AotFrontDoor.defaultOptions [ pArray ] "main") |> ignore)

    // 4e. Transitive allocation through helper chain inside withSpinLock
    let pTrans = writeCase dir "bad_transitive.fs" (String.concat "\n" [
        "let mutable hold : int option = None"
        "let rec allocLeaf (n: int) : int ="
        "    if n > 100 then allocLeaf (n - 1)"
        "    else"
        "        hold <- Some n"
        "        n + 1"
        "let rec midHelper (n: int) : int ="
        "    if n > 200 then midHelper (n - 1) else allocLeaf n"
        "let rec badTransitive (lk: int64) (n: int) : int ="
        "    if n > 300 then badTransitive lk (n - 1)"
        "    else withSpinLock lk (fun () -> midHelper n)"
        "let main (buf: int64) : int64 = int64 (allocLeaf (int (ptrRead64 buf)) + badTransitive buf (int (ptrRead64 buf)))"
    ])
    failures <- failures + expectCompileError "transitive allocating helper inside withSpinLock"
        [ "[noAllocUnderSpinLock]"; "SL_badTransitive"; "SL_midHelper"; "SL_allocLeaf"; "while holding spinlock" ]
        (fun () -> AotFrontDoor.lowerSources (AotFrontDoor.defaultOptions [ pTrans ] "main") |> ignore)

    // 4f. Dynamic non-inlinable closure passed to withSpinLock (fails closed in [<NoAlloc>] & spinlock!)
    let pDyn = writeCase dir "bad_dynamic_closure.fs" (String.concat "\n" [
        "let rec badDynamic (lk: int64) (cond: int) (buf: int64) : int64 ="
        "    if cond > 100 then badDynamic lk (cond - 1) buf"
        "    else"
        "        let fn = if cond > 0 then (fun () -> ptrRead64 buf) else (fun () -> ptrRead64 (buf + 8L))"
        "        withSpinLock lk fn"
        "let main (buf: int64) : int64 = badDynamic buf (int (ptrRead64 buf)) (buf + 8L)"
    ])
    failures <- failures + expectCompileError "non-inlinable dynamic closure inside withSpinLock"
        [ "[noAllocUnderSpinLock]"; "SL_badDynamic"; "while holding spinlock" ]
        (fun () -> AotFrontDoor.lowerSources (AotFrontDoor.defaultOptions [ pDyn ] "main") |> ignore)

    let pDynNoAlloc = writeCase dir "bad_dynamic_noalloc.fs" (String.concat "\n" [
        "[<NoAlloc>]"
        "let badDynamicNoAlloc (lk: int64) (cond: int) (buf: int64) : int64 ="
        "    let fn = if cond > 0 then (fun () -> ptrRead64 buf) else (fun () -> ptrRead64 (buf + 8L))"
        "    withSpinLock lk fn"
        "let main (buf: int64) : int64 = badDynamicNoAlloc buf (int (ptrRead64 buf)) (buf + 8L)"
    ])
    failures <- failures + expectCompileError "non-inlinable dynamic closure in [<NoAlloc>] withSpinLock"
        [ "[<NoAlloc>]"; "SL_badDynamicNoAlloc" ]
        (fun () -> AotFrontDoor.lowerSources (AotFrontDoor.defaultOptions [ pDynNoAlloc ] "main") |> ignore)

    failures

/// 5. [<SpinLockForbid>] direct and transitive violations inside withSpinLock.
let private testForbidViolations (dir: string) : int =
    let mutable failures = 0

    let pDirect = writeCase dir "bad_forbid_direct.fs" (String.concat "\n" [
        "let rec badYield (lk: int64) (n: int) : int64 ="
        "    if n > 100 then badYield lk (n - 1)"
        "    else withSpinLock lk (fun () -> yieldProc n; 1L)"
        "let main (buf: int64) : int64 = badYield buf (int (ptrRead64 buf))"
    ])
    failures <- failures + expectCompileError "direct [<SpinLockForbid>] call inside withSpinLock"
        [ "[noAllocUnderSpinLock]"; "[<SpinLockForbid>]"; "SL_yieldProc" ]
        (fun () -> AotFrontDoor.lowerSources (AotFrontDoor.defaultOptions [ pDirect ] "main") |> ignore)

    let pTrans = writeCase dir "bad_forbid_trans.fs" (String.concat "\n" [
        "let rec waitWrapper (n: int) : unit ="
        "    if n > 100 then waitWrapper (n - 1) else yieldProc n"
        "let rec badYieldTrans (lk: int64) (n: int) : int64 ="
        "    if n > 200 then badYieldTrans lk (n - 1)"
        "    else withSpinLock lk (fun () -> waitWrapper n; 1L)"
        "let main (buf: int64) : int64 = badYieldTrans buf (int (ptrRead64 buf))"
    ])
    failures <- failures + expectCompileError "transitive [<SpinLockForbid>] call inside withSpinLock"
        [ "[noAllocUnderSpinLock]"; "[<SpinLockForbid>]"; "SL_waitWrapper"; "SL_yieldProc" ]
        (fun () -> AotFrontDoor.lowerSources (AotFrontDoor.defaultOptions [ pTrans ] "main") |> ignore)

    failures

/// 6. Unbalanced lock/unlock CFG verification (branch mismatch, exit leak, underflow, loop leak,
///    plus valid loop-under-lock, valid lock-per-iteration, and valid tail-call release).
let private testBalanceAndCfgCases (dir: string) : int =
    let mutable failures = 0

    // 6a. Unbalanced if branch (forgot unlock on else branch)
    let pBranch = writeCase dir "bad_branch_unbalanced.fs" (String.concat "\n" [
        "let rec badBranch (lk: int64) (cond: int) : int64 ="
        "    if cond > 100 then badBranch lk (cond - 1)"
        "    else"
        "        spinLockK lk"
        "        let r ="
        "            if cond > 0 then"
        "                spinUnlockK lk"
        "                1L"
        "            else"
        "                2L"
        "        r"
        "let main (buf: int64) : int64 = badBranch buf (int (ptrRead64 buf))"
    ])
    failures <- failures + expectCompileError "unbalanced if branch (missing unlock on else)"
        [ "[noAllocUnderSpinLock]"; "SL_badBranch" ]
        (fun () -> AotFrontDoor.lowerSources (AotFrontDoor.defaultOptions [ pBranch ] "main") |> ignore)

    // 6b. Missing unlock at function exit
    let pLeak = writeCase dir "bad_exit_leak.fs" (String.concat "\n" [
        "let badLeak (lk: int64) (buf: int64) : int64 ="
        "    spinLockK lk"
        "    ptrRead64 buf"
        "let main (buf: int64) : int64 = badLeak buf (buf + 8L)"
    ])
    failures <- failures + expectCompileError "unbalanced function exit (lockDepth=1)"
        [ "[noAllocUnderSpinLock]"; "unbalanced spinlock"; "lockDepth=1" ]
        (fun () -> AotFrontDoor.lowerSources (AotFrontDoor.defaultOptions [ pLeak ] "main") |> ignore)

    // 6c. Double unlock (underflow)
    let pUnderflow = writeCase dir "bad_underflow.fs" (String.concat "\n" [
        "let badDoubleUnlock (lk: int64) : int64 ="
        "    spinLockK lk"
        "    spinUnlockK lk"
        "    spinUnlockK lk"
        "    0L"
        "let main (buf: int64) : int64 = badDoubleUnlock buf"
    ])
    failures <- failures + expectCompileError "double unlock (lockDepth underflow)"
        [ "[noAllocUnderSpinLock]"; "without matching acquire" ]
        (fun () -> AotFrontDoor.lowerSources (AotFrontDoor.defaultOptions [ pUnderflow ] "main") |> ignore)

    // 6d. Acquire inside loop without releasing inside loop
    let pLoopLeak = writeCase dir "bad_loop_leak.fs" (String.concat "\n" [
        "let badLoop (lk: int64) (n: int) : int64 ="
        "    let mutable i = 0"
        "    while i < n do"
        "        spinLockK lk"
        "        i <- i + 1"
        "    0L"
        "let main (buf: int64) : int64 = badLoop buf 3"
    ])
    failures <- failures + expectCompileError "unbalanced loop acquire without release"
        [ "[noAllocUnderSpinLock]"; "mismatch" ]
        (fun () -> AotFrontDoor.lowerSources (AotFrontDoor.defaultOptions [ pLoopLeak ] "main") |> ignore)

    // 6e. Valid: loop inside lock, lock/unlock per loop iteration, and tail-call spinUnlockK
    let pValidCfg = writeCase dir "valid_cfg_patterns.fs" (String.concat "\n" [
        "let tailRelease (lk: int64) (buf: int64) : unit ="
        "    spinLockK lk"
        "    ptrWrite64 buf (ptrRead64 buf + 1L)"
        "    spinUnlockK lk"
        "let loopUnderLock (lk: int64) (buf: int64) (n: int) : int64 ="
        "    withSpinLock lk (fun () ->"
        "        let mutable i = 0"
        "        let mutable acc = 0L"
        "        while i < n do"
        "            acc <- acc + ptrRead64 buf"
        "            i <- i + 1"
        "        acc)"
        "let lockPerIter (lk: int64) (buf: int64) (n: int) : int64 ="
        "    let mutable i = 0"
        "    let mutable acc = 0L"
        "    while i < n do"
        "        acc <- acc + withSpinLock lk (fun () -> ptrRead64 buf)"
        "        i <- i + 1"
        "    acc"
        "let main (buf: int64) : int64 ="
        "    let lk = buf"
        "    let data = buf + 8L"
        "    ptrWrite64 data 4L"
        "    tailRelease lk data"
        "    let a = loopUnderLock lk data 3"
        "    let b = lockPerIter lk data 2"
        "    a + b + ptrRead64 lk * 1000L"
    ])
    try
        AotFrontDoor.lowerSources (AotFrontDoor.defaultOptions [ pValidCfg ] "main") |> ignore
        failures <- failures + runWithHostBuf 64 (fun buf ->
            let r = AotFrontDoor.runNative (AotFrontDoor.defaultOptions [ pValidCfg ] "main") [ buf ]
            // data becomes 5; a = 15; b = 10 -> 25
            if r = 25L then
                printfn "  PASS: valid CFG patterns (tail-call release, loop under lock, lock per iter): result=%d" r
                0
            else
                printfn "  FAIL: valid CFG patterns: expected 25, got %d" r
                1)
    with ex ->
        printfn "  FAIL: valid CFG patterns rejected unexpectedly: %s" ex.Message
        failures <- failures + 1

    failures

/// 7. `--verify-spinlocks` convention mode (no attributes on spinLockK/spinUnlockK/yieldProc).
let private testVerifySpinLocksFlag (dir: string) : int =
    let mutable failures = 0
    let unattributedBad =
        String.concat "\n"
          [ "module Unattr"
            "let mutable locked = 0"
            "let mutable saved : struct (int * int64) = struct (0, 0L)"
            "let spinLockK (lk: int64) : unit = locked <- locked + 1"
            "let spinUnlockK (lk: int64) : unit = locked <- locked - 1"
            "let rec badUnattr (lk: int64) (x: int64) ="
            "    if x > 100L then badUnattr lk (x - 1L)"
            "    else"
            "        spinLockK lk"
            "        let t = struct (1, x)"
            "        saved <- t"
            "        spinUnlockK lk"
            "        t"
            "let main (x: int64) : int64 ="
            "    let struct (a, b) = badUnattr 0L x"
            "    int64 a + b" ]
    let path = Path.Combine(dir, "unattributed_spinlock.fs")
    File.WriteAllText(path, unattributedBad)

    // Without --verify-spinlocks (and without attributes): zero overhead, compiles cleanly.
    try
        AotFrontDoor.lowerSources (AotFrontDoor.defaultOptions [ path ] "main") |> ignore
        printfn "  PASS: unattributed spinLockK skipped when VerifySpinLocks=false (zero false positives)"
    with ex ->
        printfn "  FAIL: unattributed spinLockK failed when VerifySpinLocks=false: %s" ex.Message
        failures <- failures + 1

    // With --verify-spinlocks: catches the hidden struct tuple under spinLockK!
    let optsFlag = { AotFrontDoor.defaultOptions [ path ] "main" with VerifySpinLocks = true }
    failures <- failures + expectCompileError "--verify-spinlocks catches unattributed spinLockK struct alloc"
        [ "[noAllocUnderSpinLock]"; "Unattr_badUnattr"; "while holding spinlock" ]
        (fun () -> AotFrontDoor.lowerSources optsFlag |> ignore)

    failures

/// 8. Direct LowIR unit tests for `IrVerify.noAllocUnderSpinLockPass` (Switch, ThrowWithUnwind,
///    PushCatch releasing lock, TailCall leak vs TailCall release).
let private testDirectLowIrPass () : int =
    let mutable failures = 0
    let policy : IrVerify.SpinLockPolicy =
        { IsAcquire = fun s -> s = "acq"
          IsRelease = fun s -> s = "rel"
          IsForbid = fun s -> s = "forbid" }
    let pass = IrVerify.noAllocUnderSpinLockPass "test-sl" BuiltinRegistry.empty policy
    let v0 = VReg.stated 0 ValueKind.Int
    let v1 = VReg.stated 1 ValueKind.Int
    let mkFn name body : FunDef =
        { Name = name; Params = [ v0 ]; ThisParam = false; EnvParam = false; DirectCallAbi = true; Body = body }
    let acqDef = mkFn "acq" (Return(Lit 0L))
    let relDef = mkFn "rel" (Return(Lit 0L))
    let forbidDef = mkFn "forbid" (Return(Lit 0L))

    // 8a. ThrowWithUnwind while holding spinlock -> rejected
    let throwProg : Program =
        { Functions = [
            acqDef; relDef; forbidDef
            mkFn "throwsLocked" (Call(v1, "acq", [], ThrowWithUnwind(Lit 0L, Lit 1L))) ]
          Main = Return(Lit 0L) }
    let d1 = pass.Verify throwProg
    if d1 |> List.exists (fun d -> d.Function = "throwsLocked" && d.Message.Contains "ThrowWithUnwind") then
        printfn "  PASS: direct LowIR: ThrowWithUnwind while holding spinlock rejected"
    else
        printfn "  FAIL: direct LowIR: ThrowWithUnwind not rejected: %A" d1
        failures <- failures + 1

    // 8b. PushCatch where both normal path and catch handler release the lock -> accepted!
    let catchCleanProg : Program =
        { Functions = [
            acqDef; relDef; forbidDef
            mkFn "catchClean" (
                Call(v1, "acq", [],
                    MultiLabel [
                        "entry", [], PushCatch("handler", PopCatch(Call(v1, "rel", [], Return(Lit 0L))))
                        "handler", [], Call(v1, "rel", [], Return(Lit 1L))
                    ])) ]
          Main = Return(Lit 0L) }
    let d2 = pass.Verify catchCleanProg
    if d2.IsEmpty then
        printfn "  PASS: direct LowIR: PushCatch with matching release on both normal and handler paths accepted"
    else
        printfn "  FAIL: direct LowIR: PushCatch clean case rejected: %A" d2
        failures <- failures + 1

    // 8c. Switch where one arm forgets to release -> rejected!
    let switchBadProg : Program =
        { Functions = [
            acqDef; relDef; forbidDef
            mkFn "switchBad" (
                Call(v1, "acq", [],
                    Switch(W64, Vreg v0,
                        [ 0L, Call(v1, "rel", [], Return(Lit 0L))
                          1L, Return(Lit 1L) ],
                        Call(v1, "rel", [], Return(Lit 2L))))) ]
          Main = Return(Lit 0L) }
    let d3 = pass.Verify switchBadProg
    if d3 |> List.exists (fun d -> d.Function = "switchBad" && d.Message.Contains "unbalanced") then
        printfn "  PASS: direct LowIR: Switch arm leaking lock rejected"
    else
        printfn "  FAIL: direct LowIR: Switch leak not rejected: %A" d3
        failures <- failures + 1

    // 8d. TailCall to non-release function while holding lock -> rejected!
    let tailLeakProg : Program =
        { Functions = [
            acqDef; relDef; forbidDef
            mkFn "cleanHelper" (Return(Lit 0L))
            mkFn "tailLeak" (Call(v1, "acq", [], TailCall("cleanHelper", []))) ]
          Main = Return(Lit 0L) }
    let d4 = pass.Verify tailLeakProg
    if d4 |> List.exists (fun d -> d.Function = "tailLeak" && d.Message.Contains "tail call") then
        printfn "  PASS: direct LowIR: TailCall exiting with held lock rejected"
    else
        printfn "  FAIL: direct LowIR: TailCall leak not rejected: %A" d4
        failures <- failures + 1

    failures

let runAll () : int =
    printfn "\n  SpinLock compile-time verification ([<InlineIfLambda>] + IrVerify.noAllocUnderSpinLock)"
    let dir = Path.Combine(AppContext.BaseDirectory, sprintf "spinlock-verify-cases-%d" Environment.ProcessId)
    Directory.CreateDirectory dir |> ignore
    try
        let mutable failures = 0
        failures <- failures + testNoAllocWithSpinLock dir
        failures <- failures + testStructTupleAfterSpinLock dir
        failures <- failures + testCombinatorIdiomsUnderNoAlloc dir
        failures <- failures + testAllocViolationsInsideSpinLock dir
        failures <- failures + testForbidViolations dir
        failures <- failures + testBalanceAndCfgCases dir
        failures <- failures + testVerifySpinLocksFlag dir
        failures <- failures + testDirectLowIrPass ()
        failures
    finally
        try Directory.Delete(dir, true) with _ -> ()
