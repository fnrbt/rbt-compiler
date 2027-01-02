/// Wave 31C End-to-End Verification Ladder (Stages 1-5) & Progressive Benchmark Suite (Levels 1-5)
///
/// Demonstrates and verifies the full symmetric continuation tiering pipeline on real JS:
///   Stage 1: Direct JsIR -> [CFG -> Dom -> SSA -> CpsEmit] -> unspecialized JS-semantic CPS
///   Stage 2: Individual speculation passes rewriting JS IR nodes -> guarded generic CPS
///   Stage 3: Wave 31A CpsPasses collapsing/hoisting guards & loads out of loops
///   Stage 4: Live JS VM tier-up (call + OSR), deopt, representation adjustment, catch & GC safety
///   Stage 5: Deopt disarming, invalidation, re-tier-up without oscillation, and MaxDeopts cap
///   Bench  : Progressive Levels 1-5 comparing BaselineV4 vs CPS-tier with full IR/deopt telemetry
module TestCps.JsTierEndToEndTests

#nowarn "9"

open System
open System.Diagnostics
open System.Runtime.InteropServices
open Js.IR
open Js.IR.Types
open Js.IR.Ident
open Js.IR.CpsConvert
open Js.IR.TierTransferCore
module JIR = Js.Compile.JsIR
module B4 = Js.Compile.BaselineV4
module Engine = Js.Compile.Compile
module Spec = Js.Compile.JsCpsSpeculate
module Lower = Js.Compile.JsIrToCps

let mutable private passed = 0
let mutable private failed = 0

let private assertTrue (label: string) (cond: bool) (detail: string) =
    if cond then
        passed <- passed + 1
    else
        failed <- failed + 1
        printfn "  FAIL: %s — %s" label detail

let private assertEq (label: string) (expected: 'T) (actual: 'T) =
    if expected = actual then
        passed <- passed + 1
    else
        failed <- failed + 1
        printfn "  FAIL: %s — expected=%A actual=%A" label expected actual

let private withEnv (vars: (string * string option) list) (f: unit -> 'T) : 'T =
    let saved = vars |> List.map (fun (k, _) -> k, Environment.GetEnvironmentVariable k)
    try
        for k, v in vars do
            Environment.SetEnvironmentVariable(k, Option.toObj v)
        f ()
    finally
        for k, old in saved do
            Environment.SetEnvironmentVariable(k, old)

let private parseAndLowerFunc (source: string) (targetName: string) : JIR.FuncDef =
    let ast = Js.Lang.Parser.parse source
    let prog = Js.Compile.JsAstToJsIR.compileProgram ast
    let rec findInStmts (stmts: JIR.Stmt list) =
        stmts |> List.tryPick (function
            | JIR.SFunctionDecl(n, fn) when n = targetName -> Some fn
            | JIR.SFunctionDecl(_, fn) -> findInStmts fn.Body
            | JIR.SBlock ss | JIR.SLabel(_, ss) -> findInStmts ss
            | JIR.SIf(_, t, eOpt) ->
                findInStmts t |> Option.orElseWith (fun () -> eOpt |> Option.bind findInStmts)
            | JIR.SLoop(_, _, initOpt, _, _, body) ->
                (initOpt |> Option.bind (fun s -> findInStmts [s])) |> Option.orElseWith (fun () -> findInStmts body)
            | _ -> None)
    match findInStmts prog.Body with
    | Some fn -> fn
    | None -> failwithf "Function '%s' not found in source" targetName

let private ensureVerified (label: string) (prog: CpsProgram) =
    match CpsOptimize.verifyCpsProgram true prog with
    | Ok () -> passed <- passed + 1
    | Error errs ->
        failed <- failed + 1
        printfn "  FAIL: %s verifyCpsProgram: %s" label (String.concat "; " errs)

let private runJsSource (_label: string) (source: string) : string =
    Js.Program.runPageScriptToString source

let private formatCounts (c: Spec.CpsNodeCounts) =
    sprintf "jsOps=%d ic=%d prop=%d dyn=%d calls=%d tIf=%d rIf=%d ops=%d loads=%d g=%d loopG=%d loopL=%d"
        c.JsOps c.IcGets c.PropGets c.DynPropGets c.JsClosureCalls c.TaggedIfs c.RawIfs c.GenericOps c.Loads c.Guards c.LoopGuards c.LoopLoads

let private rewritePropGetsToICs (propHash: int64) (icDataAddr: int64) (prog: CpsProgram) : CpsProgram =
    let rec rw (e: CpsExpr) : CpsExpr =
        match e with
        | CpsLetJsPropGet(dst, obj, _name, rest) ->
            CpsLetICGet(dst, obj, propHash, icDataAddr, rw rest)
        | CpsLetVal(v, rhs, b) -> CpsLetVal(v, rhs, rw b)
        | CpsLetPrim(v, p, args, b) -> CpsLetPrim(v, p, args, rw b)
        | CpsLetLoad(v, w, k, ptr, b) -> CpsLetLoad(v, w, k, ptr, rw b)
        | CpsStore(w, ptr, v, b) -> CpsStore(w, ptr, v, rw b)
        | CpsLetAllocBox(v, i, b) -> CpsLetAllocBox(v, i, rw b)
        | CpsLetLoadBox(v, bx, b) -> CpsLetLoadBox(v, bx, rw b)
        | CpsStoreBox(bx, v, b) -> CpsStoreBox(bx, v, rw b)
        | CpsLetMakeClosure(v, fn, caps, b) -> CpsLetMakeClosure(v, fn, caps, rw b)
        | CpsLetEnvGet(v, s, b) -> CpsLetEnvGet(v, s, rw b)
        | CpsJsPropSet(o, p, v, b) -> CpsJsPropSet(o, p, v, rw b)
        | CpsLetJsPropGetDyn(v, o, k, b) -> CpsLetJsPropGetDyn(v, o, k, rw b)
        | CpsJsPropSetDyn(o, k, v, b) -> CpsJsPropSetDyn(o, k, v, rw b)
        | CpsLetJsNewArray(v, es, b) -> CpsLetJsNewArray(v, es, rw b)
        | CpsLetFuncAddr(v, fn, b) -> CpsLetFuncAddr(v, fn, rw b)
        | CpsLetICGet(v, o, h, a, b) -> CpsLetICGet(v, o, h, a, rw b)
        | CpsPushCatch(h, b) -> CpsPushCatch(h, rw b)
        | CpsPopCatch b -> CpsPopCatch(rw b)
        | CpsGuard(c, sid, la, b) -> CpsGuard(c, sid, la, rw b)
        | CpsLetCont(n, ps, k, cb, b) -> CpsLetCont(n, ps, k, rw cb, rw b)
        | CpsIfTaggedBool(c, t, f) -> CpsIfTaggedBool(c, rw t, rw f)
        | CpsIfRawBool(c, t, f) -> CpsIfRawBool(c, rw t, rw f)
        | CpsTry(b, cs, ca) ->
            CpsTry(rw b, cs |> List.map (fun (t, ps, h) -> t, ps, rw h), ca |> Option.map rw)
        | CpsLetRec(fs, b) ->
            CpsLetRec(fs |> List.map (fun f -> { f with Body = rw f.Body }), rw b)
        | other -> other
    { prog with Functions = prog.Functions |> List.map (fun f -> { f with Body = rw f.Body }) }

let private allocFakeMonoIC (shapeId: uint32) (byteOffset: int) : nativeint =
    let p = Marshal.AllocHGlobal 32
    Marshal.WriteInt32(p + 0n, 1)            // entryCount = 1
    Marshal.WriteInt32(p + 4n, 1)            // state = mono (1)
    Marshal.WriteInt32(p + 8n, int shapeId)  // entry 0 shapeId
    Marshal.WriteInt32(p + 12n, 0)           // pad
    Marshal.WriteInt32(p + 16n, byteOffset)  // entry 0 byteOffset
    Marshal.WriteInt32(p + 20n, 0)           // entry 0 protoOffset = 0 (own data)
    p

let private collectClosureCalls (prog: CpsProgram) : Ident list =
    let res = ResizeArray<Ident>()
    let st = Collections.Generic.Stack<CpsExpr>()
    for f in prog.Functions do st.Push f.Body
    while st.Count > 0 do
        match st.Pop() with
        | CpsLetCont(_, [resVar], OneShot, cb, CpsAppJsClosure(_, _, _)) ->
            res.Add resVar
            st.Push cb
        | CpsLetCont(_, _, _, cb, b) -> st.Push b; st.Push cb
        | CpsLetVal(_, _, b) | CpsLetPrim(_, _, _, b) | CpsLetLoad(_, _, _, _, b)
        | CpsStore(_, _, _, b) | CpsLetAllocBox(_, _, b) | CpsLetLoadBox(_, _, b)
        | CpsStoreBox(_, _, b) | CpsLetMakeClosure(_, _, _, b) | CpsLetEnvGet(_, _, b)
        | CpsLetJsPropGet(_, _, _, b) | CpsJsPropSet(_, _, _, b)
        | CpsLetJsPropGetDyn(_, _, _, b) | CpsJsPropSetDyn(_, _, _, b)
        | CpsLetJsNewArray(_, _, b) | CpsLetFuncAddr(_, _, b) | CpsLetICGet(_, _, _, _, b)
        | CpsPushCatch(_, b) | CpsPopCatch b | CpsGuard(_, _, _, b) -> st.Push b
        | CpsIfRawBool(_, t, f) | CpsIfTaggedBool(_, t, f) -> st.Push f; st.Push t
        | CpsTry(b, cs, ca) ->
            ca |> Option.iter st.Push
            for _, _, h in cs do st.Push h
            st.Push b
        | CpsLetRec(fs, b) ->
            st.Push b
            for f in fs do st.Push f.Body
        | _ -> ()
    List.ofSeq res

// ============================================================================
// Stage 1: Direct JsIR -> nested-label unspecialized JS-semantic CPS
// ============================================================================

let private stage1_JsIrToCpsLowering () =
    printfn "[Stage 1] Direct JsIR -> [CFG -> Dom -> SSA -> CpsEmit] -> JS-semantic CPS"
    let src = """
        function sumProps(o) { return o.a + o.b; }
        function sumLoop(n) { var s = 0; for (var i = 0; i < n; i = i + 1) { s = s + i; } return s; }
        function sumArr(a) { var s = 0; for (var i = 0; i < a.length; i = i + 1) { s = s + a[i]; } return s; }
        function add(x, y) { return x + y; }
        function callHelper(n) { var s = 0; for (var i = 0; i < n; i = i + 1) { s = add(s, i); } return s; }
    """
    for name in [ "sumProps"; "sumLoop"; "sumArr"; "callHelper" ] do
        let fn = parseAndLowerFunc src name
        match Lower.tryLowerFunctionToCps (Set.ofList [ "add" ]) Map.empty Map.empty fn with
        | Error why ->
            assertTrue (sprintf "stage1.%s.lower" name) false why
        | Ok lowered ->
            ensureVerified (sprintf "stage1.%s" name) lowered.Program
            let c = Spec.countCpsNodes lowered.Program
            printfn "    %-10s: %s" name (formatCounts c)
            assertTrue (sprintf "stage1.%s.hasJsOps" name) (c.JsOps > 0) (sprintf "JsOps=%d" c.JsOps)
            match name with
            | "sumProps" ->
                assertTrue "stage1.sumProps.hasPropOrIc" (c.PropGets + c.IcGets >= 2) (sprintf "prop=%d ic=%d" c.PropGets c.IcGets)
            | "sumArr" ->
                assertTrue "stage1.sumArr.hasDynPropGet" (c.DynPropGets >= 1) (sprintf "dyn=%d" c.DynPropGets)
                assertTrue "stage1.sumArr.hasLoopHeader" (lowered.LoopHeaders.Count >= 1) "missing loop header"
            | "callHelper" ->
                assertTrue "stage1.callHelper.hasClosureCall" (c.JsClosureCalls >= 1) (sprintf "calls=%d" c.JsClosureCalls)
            | _ -> ()

// ============================================================================
// Stage 2: Speculation passes rewrite JS IR nodes -> guarded generic CPS
// ============================================================================

let private stage2_SpeculationJsToGeneric () =
    printfn "[Stage 2] Speculation passes: JS IR nodes -> guarded generic CPS"
    Spec.clearFeedbackForTesting ()
    let icPtr = allocFakeMonoIC 0x1200u 8
    try
        // 2A: speculateProps
        let srcProps = "function sumProps(o) { return o.a + o.b; }"
        let fnProps = parseAndLowerFunc srcProps "sumProps"
        let loweredProps =
            match Lower.tryLowerFunctionToCps Set.empty Map.empty Map.empty fnProps with
            | Ok l -> l
            | Error e -> failwith e
        let seededProps = rewritePropGetsToICs 0x1234L (int64 icPtr) loweredProps.Program
        let statsP = Spec.emptyStats ()
        let afterP = Spec.speculateProps 9001 seededProps statsP
        ensureVerified "stage2.speculateProps" afterP
        let cP = Spec.countCpsNodes afterP
        printfn "    speculateProps   : %s (props=%d sites=%d)" (formatCounts cP) statsP.PropsSpecialized statsP.SitesRegistered
        assertEq "stage2.props.icZero" 0 cP.IcGets
        assertTrue "stage2.props.guards" (cP.Guards >= 2) (sprintf "guards=%d" cP.Guards)
        assertTrue "stage2.props.loads" (cP.Loads >= 2) (sprintf "loads=%d" cP.Loads)
        assertTrue "stage2.props.stats" (statsP.PropsSpecialized >= 2 && statsP.SitesRegistered >= 2) "stats too low"

        // 2B: speculateNumbers
        let srcNum = "function sumLoop(n) { var s = 0; for (var i = 0; i < n; i = i + 1) { s = s + i; } return s; }"
        let fnNum = parseAndLowerFunc srcNum "sumLoop"
        let loweredNum =
            match Lower.tryLowerFunctionToCps Set.empty Map.empty Map.empty fnNum with
            | Ok l -> l
            | Error e -> failwith e
        let statsN = Spec.emptyStats ()
        let afterN = Spec.speculateNumbers 9002 loweredNum.Program statsN
        ensureVerified "stage2.speculateNumbers" afterN
        let cN = Spec.countCpsNodes afterN
        printfn "    speculateNumbers : %s (nums=%d sites=%d)" (formatCounts cN) statsN.NumbersSpecialized statsN.SitesRegistered
        assertEq "stage2.nums.jsOpsZero" 0 cN.JsOps
        assertTrue "stage2.nums.genericOps" (cN.GenericOps >= 3) (sprintf "ops=%d" cN.GenericOps)
        assertTrue "stage2.nums.rawIf" (cN.RawIfs >= 1) (sprintf "rawIf=%d" cN.RawIfs)

        // 2C: speculateArrays
        let srcArr = "function sumArr(a) { var s = 0; for (var i = 0; i < a.length; i = i + 1) { s = s + a[i]; } return s; }"
        let fnArr = parseAndLowerFunc srcArr "sumArr"
        let loweredArr =
            match Lower.tryLowerFunctionToCps Set.empty Map.empty Map.empty fnArr with
            | Ok l -> l
            | Error e -> failwith e
        let statsA = Spec.emptyStats ()
        let afterA = Spec.speculateArrays 9003 loweredArr.Program statsA
        ensureVerified "stage2.speculateArrays" afterA
        let cA = Spec.countCpsNodes afterA
        printfn "    speculateArrays  : %s (arrays=%d sites=%d)" (formatCounts cA) statsA.ArraysSpecialized statsA.SitesRegistered
        assertEq "stage2.arrays.dynZero" 0 cA.DynPropGets
        assertTrue "stage2.arrays.guards" (cA.Guards >= 6) (sprintf "guards=%d" cA.Guards)
        assertTrue "stage2.arrays.loads" (cA.Loads >= 2) (sprintf "loads=%d" cA.Loads)

        // 2D: speculateInline
        let srcInl = "function add(x, y) { return x + y; } function callHelper(n) { var s = 0; for (var i = 0; i < n; i = i + 1) { s = add(s, i); } return s; }"
        let addDef = parseAndLowerFunc srcInl "add"
        let callerDef = parseAndLowerFunc srcInl "callHelper"
        let loweredInl =
            match Lower.tryLowerFunctionToCps (Set.ofList [ "add" ]) Map.empty Map.empty callerDef with
            | Ok l -> l
            | Error e -> failwith e
        let callVars = collectClosureCalls loweredInl.Program
        assertTrue "stage2.inline.foundCall" (callVars.Length >= 1) "no call var found"
        let fb = callVars |> List.map (fun v -> v, (77, addDef)) |> Map.ofList
        let lowerCallee d =
            Lower.tryLowerFunctionToCps Set.empty Map.empty Map.empty d
            |> Result.map (fun l -> l.Program.Functions.Head)
        let statsI = Spec.emptyStats ()
        let afterI = Spec.speculateInline 9004 fb lowerCallee loweredInl.Program statsI
        ensureVerified "stage2.speculateInline" afterI
        let cI = Spec.countCpsNodes afterI
        printfn "    speculateInline  : %s (inlined=%d sites=%d)" (formatCounts cI) statsI.InlinedCalls statsI.SitesRegistered
        assertEq "stage2.inline.callsZero" 0 cI.JsClosureCalls
        assertTrue "stage2.inline.guards" (cI.Guards >= 2) (sprintf "guards=%d" cI.Guards)
    finally
        Marshal.FreeHGlobal icPtr

// ============================================================================
// Stage 3: Wave 31A CpsPasses optimize away redundant guards, hoist, BCE, LSR
// ============================================================================

let private stage3_CpsPassesOptimizeAway () =
    printfn "[Stage 3] CpsOptimize (sccpGvnPass + licmPass + lsrPass + sinkPass) eliminates overhead"
    Spec.clearFeedbackForTesting ()
    let icA = allocFakeMonoIC 0x1200u 8
    let icB = allocFakeMonoIC 0x1200u 12
    try
        // 3A: Property loop — invariant shape guards & loads hoisted out of loop
        let srcProps = "function propLoop(o, n) { var s = 0; for (var i = 0; i < n; i = i + 1) { s = s + o.a + o.b; } return s; }"
        let fnProps = parseAndLowerFunc srcProps "propLoop"
        let loweredProps =
            match Lower.tryLowerFunctionToCps Set.empty Map.empty Map.empty fnProps with
            | Ok l -> l
            | Error e -> failwith e
        let mutable icFlip = 0
        let rec seedAB (e: CpsExpr) =
            match e with
            | CpsLetJsPropGet(dst, obj, prop, rest) ->
                let addr = if prop = "a" then int64 icA else int64 icB
                icFlip <- icFlip + 1
                CpsLetICGet(dst, obj, int64 icFlip, addr, seedAB rest)
            | CpsLetVal(v, r, b) -> CpsLetVal(v, r, seedAB b)
            | CpsLetPrim(v, p, a, b) -> CpsLetPrim(v, p, a, seedAB b)
            | CpsLetCont(n, ps, k, cb, b) -> CpsLetCont(n, ps, k, seedAB cb, seedAB b)
            | CpsIfTaggedBool(c, t, f) -> CpsIfTaggedBool(c, seedAB t, seedAB f)
            | other -> other
        let seeded = { loweredProps.Program with Functions = loweredProps.Program.Functions |> List.map (fun f -> { f with Body = seedAB f.Body }) }
        let specP, _ = Spec.speculateProgram 9010 Map.empty (fun _ -> Error "none") seeded
        let cP0 = Spec.countCpsNodes specP
        let optP = CpsOptimize.optimizeProgram specP
        ensureVerified "stage3.propLoop" optP
        let cP1 = Spec.countCpsNodes optP
        printfn "    propLoop pre-opt : %s" (formatCounts cP0)
        printfn "    propLoop post-opt: %s" (formatCounts cP1)
        assertEq "stage3.propLoop.jsOpsZero" 0 cP1.JsOps
        assertTrue "stage3.propLoop.guardsReduced" (cP1.LoopGuards < cP0.LoopGuards) (sprintf "loopG %d -> %d" cP0.LoopGuards cP1.LoopGuards)

        // 3B: Array loop — dense array guards/loads reduced inside loop
        let srcArr = "function arrLoop(a) { var s = 0; for (var i = 0; i < a.length; i = i + 1) { s = s + a[i]; } return s; }"
        let fnArr = parseAndLowerFunc srcArr "arrLoop"
        let loweredArr =
            match Lower.tryLowerFunctionToCps Set.empty Map.empty Map.empty fnArr with
            | Ok l -> l
            | Error e -> failwith e
        let specA, _ = Spec.speculateProgram 9011 Map.empty (fun _ -> Error "none") loweredArr.Program
        let cA0 = Spec.countCpsNodes specA
        let optA = CpsOptimize.optimizeProgram specA
        ensureVerified "stage3.arrLoop" optA
        let cA1 = Spec.countCpsNodes optA
        printfn "    arrLoop  pre-opt : %s" (formatCounts cA0)
        printfn "    arrLoop  post-opt: %s" (formatCounts cA1)
        assertEq "stage3.arrLoop.dynZero" 0 cA1.DynPropGets
        assertEq "stage3.arrLoop.jsOpsZero" 0 cA1.JsOps
        assertTrue "stage3.arrLoop.guardsReduced" (cA1.LoopGuards <= cA0.LoopGuards) (sprintf "loopG %d -> %d" cA0.LoopGuards cA1.LoopGuards)

        // 3C: Inlined helper loop — 0 calls, 0 CpsJsOp
        let srcInl = "function add(x, y) { return x + y; } function inlLoop(n) { var s = 0; for (var i = 0; i < n; i = i + 1) { s = add(s, i); } return s; }"
        let addDef = parseAndLowerFunc srcInl "add"
        let fnInl = parseAndLowerFunc srcInl "inlLoop"
        let loweredInl =
            match Lower.tryLowerFunctionToCps (Set.ofList [ "add" ]) Map.empty Map.empty fnInl with
            | Ok l -> l
            | Error e -> failwith e
        let fb = collectClosureCalls loweredInl.Program |> List.map (fun v -> v, (77, addDef)) |> Map.ofList
        let lowerCallee d =
            Lower.tryLowerFunctionToCps Set.empty Map.empty Map.empty d
            |> Result.map (fun l -> l.Program.Functions.Head)
        let specI, _ = Spec.speculateProgram 9012 fb lowerCallee loweredInl.Program
        let optI = CpsOptimize.optimizeProgram specI
        ensureVerified "stage3.inlLoop" optI
        let cI1 = Spec.countCpsNodes optI
        printfn "    inlLoop  post-opt: %s" (formatCounts cI1)
        assertEq "stage3.inlLoop.callsZero" 0 cI1.JsClosureCalls
        assertEq "stage3.inlLoop.jsOpsZero" 0 cI1.JsOps
    finally
        Marshal.FreeHGlobal icA
        Marshal.FreeHGlobal icB

// ============================================================================
// Stage 4: Live JS VM tier-up, deopt, adjustment, catch & GC stress
// ============================================================================

let private withLiveCpsTier (callThresh: string) (backedgeThresh: string) (f: unit -> unit) =
    withEnv [
        "JS_BASELINE_V4", Some "1"
        "JS_HOT_TIER", Some "1"
        "JS_CPS_TIER", Some "1"
        "JS_HOT_CALL", Some callThresh
        "JS_HOT_BACKEDGE", Some backedgeThresh
        "JS_HOT_TIER_SYNC", Some "1"
    ] (fun () ->
        Engine.useBaselineJIT <- true
        Spec.clearFeedbackForTesting ()
        B4.invalidatePageTiers ()
        try f ()
        finally
            B4.invalidatePageTiers ()
            Spec.clearFeedbackForTesting ())

let private stage4_LiveJsTierUpDeoptAdjust () =
    printfn "[Stage 4] Live JS VM tier-up, deopt, representation adjustment, catch & GC"
    // 4A: Call tier-up + shape change + extra prop + getter (zero double side effects)
    withLiveCpsTier "6" "0" (fun () ->
        let src = """
            var calls = 0;
            function f(o) { return o.a + o.b; }
            var o1 = { a: 3, b: 11 };
            var sum = 0;
            for (var i = 0; i < 20; i++) sum += f(o1);
            var o2 = { b: 11, a: 3 };
            var r2 = f(o2);
            var o3 = { a: 3, b: 11, c: 99 };
            var r3 = f(o3);
            var o4 = { get a() { calls++; return 7; }, b: 11 };
            var r4 = f(o4);
            sum + ':' + r2 + ':' + r3 + ':' + r4 + ':' + calls;
        """
        let actual = runJsSource "stage4A" src
        printfn "    4A shape/getter deopt: %s" actual
        assertEq "stage4A.result" "280:14:14:18:1" actual)

    // 4B: OSR backedge tier-up + mid-loop >29-bit Smi overflow & string type flip (zero replay)
    withLiveCpsTier "0" "16" (fun () ->
        let srcOverflow = """
            function runOverflow() {
                var s = 268435440;
                var steps = 0;
                for (var i = 0; i < 60; i++) {
                    steps = steps + 1;
                    s = s + 1;
                }
                return s + ':' + steps;
            }
            runOverflow();
        """
        let rOv = runJsSource "stage4B_overflow" srcOverflow
        printfn "    4B Smi overflow deopt: %s" rOv
        assertEq "stage4B.overflow" "268435500:60" rOv

        let srcFlip = """
            function runFlip() {
                var acc = 0;
                var steps = 0;
                for (var i = 0; i < 60; i++) {
                    steps = steps + 1;
                    if (i === 40) acc = 'x';
                    acc = acc + 1;
                }
                return acc + ':' + steps;
            }
            runFlip();
        """
        let rFl = runJsSource "stage4B_flip" srcFlip
        printfn "    4B type flip deopt   : %s" rFl
        assertEq "stage4B.flip" "x11111111111111111111:60" rFl)

    // 4C: Dense array -> holey array & array-like object
    withLiveCpsTier "6" "0" (fun () ->
        let src = """
            function sumArr(a) {
                var s = 0;
                for (var i = 0; i < a.length; i++) s += (a[i] || 0);
                return s;
            }
            var dense = [2, 3, 5, 7];
            var r1 = 0;
            for (var k = 0; k < 12; k++) r1 = sumArr(dense);
            var holey = [2, , 5, 7];
            var r2 = sumArr(holey);
            var arrLike = { 0: 2, 1: 3, 2: 5, 3: 7, length: 4 };
            var r3 = sumArr(arrLike);
            r1 + ':' + r2 + ':' + r3;
        """
        let actual = runJsSource "stage4C" src
        printfn "    4C array deopt       : %s" actual
        assertEq "stage4C.result" "17:14:17" actual)

    // 4D: Inlined callee flip mid-loop
    withLiveCpsTier "6" "0" (fun () ->
        let src = """
            function add1(s, i) { return s + i + 1; }
            function mul2(s, i) { return s + i * 2; }
            function run(fn, n) {
                var s = 0;
                for (var i = 0; i < n; i++) s = fn(s, i);
                return s;
            }
            var r1 = 0;
            for (var k = 0; k < 12; k++) r1 = run(add1, 10);
            var r2 = run(mul2, 10);
            r1 + ':' + r2;
        """
        let actual = runJsSource "stage4D" src
        printfn "    4D callee flip deopt : %s" actual
        assertEq "stage4D.result" "55:90" actual)

    // 4E: Exception across deopt + GC stress
    withLiveCpsTier "6" "0" (fun () ->
        let srcCatch = """
            function inner(o, fail) {
                var v = o.a + o.b;
                if (fail) throw 'boom-' + v;
                return v;
            }
            var o1 = { a: 3, b: 11 };
            var o2 = { b: 11, a: 3 };
            for (var i = 0; i < 12; i++) inner(o1, false);
            var caught = 'none';
            try { inner(o2, true); } catch (e) { caught = e; }
            var gcSum = 0;
            for (var j = 0; j < 200; j++) {
                var tmp = { x: j, y: j + 1, z: [j, j + 2] };
                gcSum += inner(j === 150 ? o2 : o1, false) + (tmp.x === j ? 0 : 9999);
            }
            caught + ':' + gcSum;
        """
        let actual = runJsSource "stage4E" srcCatch
        printfn "    4E catch + GC stress : %s" actual
        assertEq "stage4E.result" "boom-14:2800" actual)

    // 4F: Profiling-guided BaselineV4 feedback (Float64, String-skip, Holey-array-skip)
    withLiveCpsTier "6" "0" (fun () ->
        let srcFloat = """
            function fstep(x) {
                var s = x;
                for (var i = 0; i < 20; i++) s = s * 1.25 + 0.5;
                return Math.round(s * 100) / 100;
            }
            var r = 0;
            for (var k = 0; k < 12; k++) r = fstep(1.0);
            r;
        """
        let rF = runJsSource "stage4F_float" srcFloat
        printfn "    4F float64 feedback  : %s" rF
        assertEq "stage4F.float" "258.21" rF

        let srcStr = """
            function sconcat(a, b) { return a + b; }
            var r = '';
            for (var k = 0; k < 12; k++) r = sconcat('h', 'i');
            r;
        """
        let rS = runJsSource "stage4F_str" srcStr
        printfn "    4F string-skip fb    : %s" rS
        assertEq "stage4F.str" "hi" rS

        let srcHole = """
            function sumHoley(a) {
                var s = 0;
                for (var i = 0; i < a.length; i++) s += (a[i] || 0);
                return s;
            }
            var h = [2, , 5, 7];
            var r = 0;
            for (var k = 0; k < 12; k++) r = sumHoley(h);
            r;
        """
        let rH = runJsSource "stage4F_hole" srcHole
        printfn "    4F holey-skip fb     : %s" rH
        assertEq "stage4F.holey" "14" rH)

    // 4G: Wave 31E (branch | 0 parity, large-sum PhiInt32+PhiFloat64, 3-shape poly IC + 4th miss,
    //     guarded prop/array stores with GC card barrier, UTF-16 string .length/.charCodeAt + deopt)
    withLiveCpsTier "4" "0" (fun () ->
        let srcBranch = """
            function br(n) {
                var s = 0;
                for (var i = 0; i < n; i++) {
                    if ((i & 7) < 3) s = (s + i) | 0;
                    else s = (s - i) | 0;
                }
                return s;
            }
            var ans = 0;
            for (var k = 0; k < 8; k++) ans = br(200000);
            ans;
        """
        let rBr = runJsSource "stage4G_branch" srcBranch
        printfn "    4G branch | 0 parity : %s" rBr
        assertEq "stage4G.branch" "-705382704" rBr

        let srcLargeSum = """
            function flarge() {
                var s = 0;
                for (var i = 0; i < 30000; i++) s += i;
                return s;
            }
            var ans = 0;
            for (var k = 0; k < 8; k++) ans = flarge();
            ans;
        """
        let rLs = runJsSource "stage4G_large_sum" srcLargeSum
        printfn "    4G large-sum phi     : %s" rLs
        assertEq "stage4G.largeSum" "449985000" rLs

        let srcPoly = """
            function polyRead(o) { return o.a + o.b; }
            var o1 = { a: 2, b: 5 };
            var o2 = { b: 5, a: 2 };
            var o3 = { c: 9, a: 2, b: 5 };
            var o4 = { d: 1, b: 5, c: 9, a: 2 };
            var s = 0;
            for (var i = 0; i < 30; i++) {
                s += polyRead(i % 3 === 0 ? o1 : (i % 3 === 1 ? o2 : o3));
            }
            for (var j = 0; j < 5; j++) s += polyRead(o4);
            s;
        """
        let rPoly = runJsSource "stage4G_poly" srcPoly
        printfn "    4G poly3 + 4th deopt : %s" rPoly
        assertEq "stage4G.poly" "245" rPoly

        let srcStoreGc = """
            function storeStep(o, a, i, v) {
                o.x = v;
                a[i & 15] = v;
            }
            var box = { x: 0 };
            var arr = [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0];
            for (var i = 0; i < 500; i++) {
                storeStep(box, arr, i, { v: i });
                var junk = { j1: i, j2: [i, i + 1, i + 2], j3: { q: i } };
                if (junk.j1 < 0) box.x = junk;
            }
            var tot = box.x.v;
            for (var j = 0; j < 16; j++) tot += arr[j].v;
            tot;
        """
        let rGc = runJsSource "stage4G_store_gc" srcStoreGc
        printfn "    4G store + GC barrier: %s" rGc
        assertEq "stage4G.storeGc" "8363" rGc

        let srcStr = """
            function sumCodes(s) {
                var acc = 0;
                for (var i = 0; i < s.length; i++) acc += s.charCodeAt(i);
                return acc;
            }
            var r1 = 0;
            for (var k = 0; k < 12; k++) r1 = sumCodes('hello world');
            var rOob = isNaN('abc'.charCodeAt(99));
            var fake = { length: 3, charCodeAt: function(i) { return i + 10; } };
            var rNon = sumCodes(fake);
            r1 + ':' + rOob + ':' + rNon;
        """
        let rStr = runJsSource "stage4G_string" srcStr
        printfn "    4G string + deopt    : %s" rStr
        assertEq "stage4G.string" "1116:true:33" rStr)

// ============================================================================
// Stage 5: Deopt disarming, invalidation, re-tier-up stability, MaxDeopts cap
// ============================================================================

let private stage5_ReTierUpAndStability () =
    printfn "[Stage 5] Re-tier-up convergence, disarming & MaxDeopts stability"
    Spec.clearFeedbackForTesting ()
    let invalidated = ResizeArray<int * bool>()
    let prevCb = Spec.onDeoptInvalidate
    Spec.onDeoptInvalidate <- Some (fun fid allow -> invalidated.Add(fid, allow))
    try
        let fid = 4242
        let a1 = Spec.PropShape 0x1000L
        let a2 = Spec.NumberSpec 1
        let a3 = Spec.ArrayDense 2
        let a4 = Spec.InlineCallee 3
        assertTrue "stage5.d1" (Spec.recordDeopt fid a1) "1st deopt should allow re-tier"
        assertTrue "stage5.disarmed1" (Spec.isDisarmed fid a1) "a1 should be disarmed"
        assertTrue "stage5.notDisarmed2" (not (Spec.isDisarmed fid a2)) "a2 must stay armed"
        assertTrue "stage5.d2" (Spec.recordDeopt fid a2) "2nd deopt should allow re-tier"
        assertTrue "stage5.d3" (Spec.recordDeopt fid a3) "3rd deopt should allow re-tier"
        assertTrue "stage5.d4_cap" (not (Spec.recordDeopt fid a4)) "4th deopt must hit MaxDeopts cap"
        assertEq "stage5.invalidatedCount" 4 invalidated.Count
        assertEq "stage5.lastAllow" false (snd invalidated.[3])
    finally
        Spec.onDeoptInvalidate <- prevCb

    // Live JS stability check: warm -> deopt once -> run mixed shapes -> zero oscillation
    withLiveCpsTier "6" "0" (fun () ->
        let src = """
            function mix(o) { return o.a + o.b; }
            var o1 = { a: 5, b: 9 };
            var o2 = { b: 9, a: 5 };
            var s = 0;
            for (var i = 0; i < 16; i++) s += mix(o1);
            for (var j = 0; j < 40; j++) s += mix((j & 1) === 0 ? o2 : o1);
            s;
        """
        let actual = runJsSource "stage5_live" src
        printfn "    5 live mixed-shape   : result=%s" actual
        assertEq "stage5.liveResult" "784" actual)

// ============================================================================
// Progressive Benchmark Demonstration (Levels 1-5: baseline vs CPS tier)
// ============================================================================

type private BenchCase = {
    Name: string
    Description: string
    CallThresh: string
    BackedgeThresh: string
    Source: string
    Expected: string
}

let private runTimed (label: string) (useCps: bool) (callT: string) (backT: string) (src: string) : string * int64 * int =
    let envVars =
        if useCps then
            [ "JS_BASELINE_V4", Some "1"
              "JS_HOT_TIER", Some "1"
              "JS_CPS_TIER", Some "1"
              "JS_HOT_CALL", Some callT
              "JS_HOT_BACKEDGE", Some backT
              "JS_HOT_TIER_SYNC", Some "1" ]
        else
            [ "JS_BASELINE_V4", Some "1"
              "JS_HOT_TIER", Some "0"
              "JS_CPS_TIER", Some "0" ]
    withEnv envVars (fun () ->
        Engine.useBaselineJIT <- true
        Spec.clearFeedbackForTesting ()
        B4.invalidatePageTiers ()
        try
            let sw = Stopwatch.StartNew()
            let res = runJsSource label src
            sw.Stop()
            let fbCount = if useCps then Spec.getFeedback 1 |> fun fb -> fb.DeoptCount else 0
            res, sw.ElapsedMilliseconds, fbCount
        finally
            B4.invalidatePageTiers ()
            Spec.clearFeedbackForTesting ())

let runBenchmarks () : int =
    Js.Runtime.FSharpRuntimeBuiltins.install ()
    Js.IR.Backend.ensureInstalled ()
    printfn "=== Wave 31C Progressive JS Benchmark Ladder (Levels 1-5) ==="
    let cases = [
        { Name = "L1_smi_branch"
          Description = "Tight Smi arithmetic + branch loop (OSR + lexical Γ + CpsIfRawBool)"
          CallThresh = "4"
          BackedgeThresh = "0"
          Source = """
            function l1(n) {
                var s = 0;
                for (var i = 0; i < n; i++) {
                    if ((i & 7) < 3) s = (s + i) | 0;
                    else s = (s - i) | 0;
                }
                return s;
            }
            var r = 0;
            for (var k = 0; k < 20; k++) r = l1(150000);
            r;
          """
          Expected = "-2812500000" }
        { Name = "L2_prop_hoist"
          Description = "Monomorphic o.a + o.b loop (IC->shape guard, GVN, LICM)"
          CallThresh = "4"
          BackedgeThresh = "0"
          Source = """
            function l2(o, n) {
                var s = 0;
                for (var i = 0; i < n; i++) {
                    s = (s + o.a + o.b) | 0;
                }
                return s;
            }
            var obj = { a: 3, b: 11 };
            var r = 0;
            for (var k = 0; k < 20; k++) r = l2(obj, 150000);
            r;
          """
          Expected = "2100000" }
        { Name = "L3_array_dot"
          Description = "Dense array dot product (array guards, LICM, lexical BCE, LSR)"
          CallThresh = "4"
          BackedgeThresh = "0"
          Source = """
            function l3(a, b, reps) {
                var s = 0;
                var len = a.length;
                for (var r = 0; r < reps; r++) {
                    for (var i = 0; i < len; i++) {
                        s = (s + a[i] * b[i]) | 0;
                    }
                }
                return s;
            }
            var x = [2, 3, 5, 7, 11, 13, 17, 19];
            var y = [1, 2, 3, 4, 5, 6, 7, 8];
            var ans = 0;
            for (var k = 0; k < 12; k++) ans = l3(x, y, 25000);
            ans;
          """
          Expected = "10950000" }
        { Name = "L4_inlined_vec2"
          Description = "Monomorphic closure dot2(p, q) inlined inside loop (β-red + props + nums)"
          CallThresh = "4"
          BackedgeThresh = "0"
          Source = """
            function dot2(p, q) { return p.x * q.x + p.y * q.y; }
            function l4(p, q, n) {
                var s = 0;
                for (var i = 0; i < n; i++) s = (s + dot2(p, q)) | 0;
                return s;
            }
            var v1 = { x: 3, y: 4 };
            var v2 = { x: 5, y: 6 };
            var ans = 0;
            for (var k = 0; k < 12; k++) ans = l4(v1, v2, 100000);
            ans;
          """
          Expected = "3900000" }
        { Name = "L4B_float64_loop"
          Description = "Profiling-guided Float64 loop (TypeBitFloat -> FloatAdd/FloatMul, 0 deopts)"
          CallThresh = "4"
          BackedgeThresh = "0"
          Source = """
            function l4b(x, n) {
                var s = x;
                for (var i = 0; i < n; i++) {
                    s = s * 0.99999 + 0.0001;
                }
                return Math.round(s * 1000) / 1000;
            }
            var ans = 0;
            for (var k = 0; k < 12; k++) ans = l4b(1.5, 50000);
            ans;
          """
          Expected = "4.242" }
        { Name = "L5A_shape_flip"
          Description = "Phase 1 {a,b} -> Phase 2 {b,a} deopt -> disarm PropShape -> re-tier stable"
          CallThresh = "4"
          BackedgeThresh = "0"
          Source = """
            function l5a(o, n) {
                var s = 0;
                for (var i = 0; i < n; i++) s = (s + o.a + o.b) | 0;
                return s;
            }
            var o1 = { a: 3, b: 11 };
            var o2 = { b: 11, a: 3 };
            var s = 0;
            for (var k = 0; k < 12; k++) s = l5a(k < 6 ? o1 : o2, 80000);
            s;
          """
          Expected = "1120000" }
        { Name = "L5B_smi_overflow"
          Description = "Mid-loop >29-bit Smi overflow -> BoxJsInt deopt -> re-tier stable"
          CallThresh = "0"
          BackedgeThresh = "16"
          Source = """
            function l5b(n) {
                var s = 268435400;
                for (var i = 0; i < n; i++) s = s + 1;
                return s;
            }
            l5b(200);
          """
          Expected = "268435600" }
        { Name = "L6_poly_prop"
          Description = "3-shape polymorphic own-data property read loop"
          CallThresh = "4"
          BackedgeThresh = "0"
          Source = """
            function l6(o1, o2, o3, n) {
                var s = 0;
                for (var i = 0; i < n; i++) {
                    var o = (i % 3 === 0) ? o1 : (i % 3 === 1 ? o2 : o3);
                    s = (s + o.a + o.b) | 0;
                }
                return s;
            }
            var o1 = { a: 3, b: 11 };
            var o2 = { b: 11, a: 3 };
            var o3 = { c: 9, a: 3, b: 11 };
            var ans = 0;
            for (var k = 0; k < 12; k++) ans = l6(o1, o2, o3, 120000);
            ans;
          """
          Expected = "1680000" }
        { Name = "L7_prop_array_store"
          Description = "Guarded own-property overwrite + dense array store loop (barrier elided for Smis)"
          CallThresh = "4"
          BackedgeThresh = "0"
          Source = """
            function l7(o, a, n) {
                var s = 0;
                for (var i = 0; i < n; i++) {
                    var j = i & 7;
                    o.x = i & 255;
                    a[j] = o.x;
                    s = (s + a[j]) | 0;
                }
                return s;
            }
            var obj = { x: 0 };
            var arr = [0, 0, 0, 0, 0, 0, 0, 0];
            var ans = 0;
            for (var k = 0; k < 12; k++) ans = l7(obj, arr, 200000);
            ans;
          """
          Expected = "25493856" }
        { Name = "L8_redundant_guards"
          Description = "Repeated property & array reads exercising dominated guard elimination + range analysis"
          CallThresh = "4"
          BackedgeThresh = "0"
          Source = """
            function l8(o, a, n) {
                var s = 0;
                for (var i = 0; i < n; i++) {
                    var j = i & 7;
                    s = (s + o.a + o.b + o.a + a[j] + a[j]) | 0;
                }
                return s;
            }
            var obj = { a: 3, b: 11 };
            var arr = [2, 3, 5, 7, 11, 13, 17, 19];
            var ans = 0;
            for (var k = 0; k < 12; k++) ans = l8(obj, arr, 150000);
            ans;
          """
          Expected = "5437500" }
        { Name = "L9_string_scan"
          Description = "Guarded UTF-16 string .length + .charCodeAt(i) checksum loop"
          CallThresh = "4"
          BackedgeThresh = "0"
          Source = """
            function l9(str, reps) {
                var s = 0;
                for (var r = 0; r < reps; r++) {
                    for (var i = 0; i < str.length; i++) {
                        s = (s + str.charCodeAt(i)) | 0;
                    }
                }
                return s;
            }
            var txt = 'the quick brown fox jumps over the lazy dog 0123456789';
            var ans = 0;
            for (var k = 0; k < 12; k++) ans = l9(txt, 4000);
            ans;
          """
          Expected = "18584000" }
    ]
    let mutable failures = 0
    for c in cases do
        printfn "\n--- %s: %s ---" c.Name c.Description
        let baseRes, baseMs, _ = runTimed (c.Name + "_base") false c.CallThresh c.BackedgeThresh c.Source
        let cpsRes, cpsMs, _ = runTimed (c.Name + "_cps") true c.CallThresh c.BackedgeThresh c.Source
        if baseRes <> cpsRes then
            printfn "  FAIL MISMATCH: baseline=%s cps=%s" baseRes cpsRes
            failures <- failures + 1
        else
            let ratio = if cpsMs > 0L then float baseMs / float cpsMs else float baseMs
            printfn "  result=%s | baseline=%dms | cps-tier=%dms | speedup=%.2fx" cpsRes baseMs cpsMs ratio
    printfn "\n=== Progressive Benchmark Complete (%d failures) ===" failures
    if failures = 0 then 0 else 1

let runAll () : int =
    passed <- 0
    failed <- 0
    printfn "=== JsTierEndToEndTests (Wave 31C 5-Stage Ladder) ==="
    let runStage name fn =
        try fn ()
        with ex ->
            failed <- failed + 1
            printfn "  FAIL: %s crashed: %s" name (ex.ToString())
    runStage "Stage1" stage1_JsIrToCpsLowering
    runStage "Stage2" stage2_SpeculationJsToGeneric
    runStage "Stage3" stage3_CpsPassesOptimizeAway
    runStage "Stage4" stage4_LiveJsTierUpDeoptAdjust
    runStage "Stage5" stage5_ReTierUpAndStability
    printfn "JsTierEndToEndTests: %d passed, %d failed" passed failed
    if failed = 0 then 0 else 1
