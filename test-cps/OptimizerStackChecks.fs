module TestCps.OptimizerStackChecks

open System
open Js.IR.Types
open Js.IR.LowIR
open Js.IR.LowIROptimize
open TestRegs

let private withSettings settings run =
    let saved = settings |> List.map (fun (key, _) -> key, Environment.GetEnvironmentVariable key)
    try
        for key, value in settings do Environment.SetEnvironmentVariable(key, value)
        run ()
    finally
        for key, value in saved do Environment.SetEnvironmentVariable(key, value)

let private directFunction name pars body =
    { Name = name; Params = pars; ThisParam = false; EnvParam = false; DirectCallAbi = true; Body = body }

let private inlineProgram closedWorld program =
    let contract = { ProgramOptimizationContract.openWorld with WholeProgram = closedWorld }
    withSettings ["JS_LOWIR_INLINE_DIRECT", "1"; "JS_LOWIR_INLINE_SIMPLE_DIRECT", (if closedWorld then "0" else "1")] (fun () ->
        optimizeProgramWithContractAndStats contract program)

// The return counts too: 23 live additions fit, 24 do not. Use an opaque
// input so the final optimizer cannot constant-fold the cloned instructions.
let private admission closedWorld depth =
    let callee nodes name =
        let mutable body = Return(Vreg (ri (nodes - 1)))
        for i = nodes - 1 downto 1 do
            body <- LetPrim(ri i, LowOp(IAdd W64), [Vreg (ri (i - 1)); Lit(int64 i)], body)
        directFunction name [ri 0] body
    let input =
        { Functions = [callee 24 "fits"; callee 25 "tooLarge"]
          Main = Call(ri 0, "readInput", [Lit(int64 depth)],
                    Call(ri 1, "fits", [Vreg (ri 0)],
                        Call(ri 2, "tooLarge", [Vreg (ri 1)], Return(Vreg (ri 2))))) }
    let output, stats = inlineProgram closedWorld input
    if stats.DirectCallsInlined <> 1L || stats.DirectFunctionsRemoved <> 1L then
        failwithf "expected one boundary inline and removal, got %d and %d" stats.DirectCallsInlined stats.DirectFunctionsRemoved
    let checkAdds count arg body =
        let mutable prev = arg
        let mutable current = body
        for i = 1 to count do
            match current with
            | LetPrim(v, LowOp(IAdd W64), [Vreg p; Lit n], tail)
                when p = prev && n = int64 i && v.Kind = ValueKind.Int ->
                prev <- v
                current <- tail
            | _ -> failwithf "missing addition %d of %d" i count
        prev, current
    match output.Main, output.Functions with
    | Call(inputReg, "readInput", [Lit marker], callerBody), [large]
        when marker = int64 depth && large.Name = "tooLarge" ->
        let x, callerTail = checkAdds 23 inputReg callerBody
        let y, calleeTail = checkAdds 24 (ri 0) large.Body
        match callerTail, calleeTail with
        | Call(result, "tooLarge", [Vreg arg], Return(Vreg ret)), Return(Vreg largeRet)
            when arg = x && ret = result && largeRet = y -> ()
        | _ -> failwith "boundary call, argument or return was lost"
    | _ -> failwith "wrong boundary callee survived or input effect changed"

// In a single arm, the original call's continuation is rewritten first.
// Across two arms, the whole then arm gets fresh registers before the else arm.
let private siblingOrder depth =
    let add = directFunction "plusOne" [ri 0] (LetPrim(ri 1, LowOp(IAdd W64), [Vreg (ri 0); Lit 1L], Return(Vreg (ri 1))))
    let invoke dest arg tail = Call(ri dest, "plusOne", [Vreg (ri arg)], tail)
    let mutable body = invoke 3 0 (invoke 4 3 (Return(Vreg (ri 4))))
    for _ = 1 to depth do
        body <- CaseRawBool(Vreg (ri 1), body, invoke 5 2 (Return(Vreg (ri 5))))
    let caller = directFunction "caller" [ri 0; ri 1; ri 2] body
    let output, stats = inlineProgram true {
        Functions = [add; caller]
        Main = Call(ri 0, "caller", [Lit 13L; Lit 1L; Lit 19L], Return(Vreg (ri 0))) }
    if stats.DirectCallsInlined <> int64 depth + 2L then failwith "wrong number of sibling inlines"
    let mutable current =
        match output.Functions with
        | [f] when f.Name = "caller" -> f.Body
        | _ -> failwith "wrong caller after inlining"
    for level = depth downto 1 do
        match current with
        | CaseRawBool(Vreg cond, thn, LetPrim(v, LowOp(IAdd W64), [Vreg arg; Lit 1L], Return(Vreg ret)))
            when cond = ri 1 && arg = ri 2 && v.Id = 7 + level && v.Kind = ValueKind.Int && ret = v -> current <- thn
        | _ -> failwithf "wrong else arm or fresh register at level %d" level
    match current with
    | LetPrim(a, LowOp(IAdd W64), [Vreg p; Lit 1L], LetPrim(b, LowOp(IAdd W64), [Vreg src; Lit 1L], Return(Vreg ret)))
        when p = ri 0 && a = ri 7 && b = ri 6 && src = a && ret = b && a.Kind = ValueKind.Int && b.Kind = ValueKind.Int -> ()
    | _ -> failwith "continuation did not receive the first fresh register"

// The two programs differ only in where the increment is assigned. The then
// arm always jumps under p < limit; the else arm must get both the definition
// and the guard set from before the branch. Unguarded p+1 can wrap negative.
let private rangeScope depth =
    let p, remainder, next, cmp = ri 2, ri 3, ri 4, ri 5
    let check guarded =
        let jump = GotoArgs("join", [Vreg next])
        let increment tail = LetPrim(next, LowOp(IAdd W32), [Vreg p; Lit 1L], tail)
        let zero tail = LetAtom(next, Lit 0L, tail)
        let outer, inner = if guarded then zero, increment else increment, zero
        let mutable body = outer (LetPrim(cmp, LowOp(ICmp(W32, Lt)), [Vreg p; Vreg (ri 0)],
                                    CaseRawBool(Vreg cmp, inner jump, jump)))
        for _ = 1 to depth do
            body <- CaseRawBool(Vreg (ri 1), body, Return(Vreg remainder))
        let loop = MultiLabel ["entry", [], GotoArgs("join", [Lit 0L]);
                               "join", [p], LetPrim(remainder, LowOp(IRem W32), [Vreg p; Lit 8L], body)]
        let f = directFunction "induction" [ri 0; ri 1] loop
        let output, _ = optimizeProgramWithStats { Functions = [f]; Main = Call(ri 0, f.Name, [Lit 41L; Lit 0L], Return(Vreg (ri 0))) }
        match output.Functions with
        | [{ Body = MultiLabel [ _; ("join", [param], LetPrim(v, LowOp op, [Vreg arg; Lit divisorOrMask], _)) ] }]
            when param = p && arg = p && v = remainder &&
                 (if guarded then op = IAnd W32 && divisorOrMask = 7L else op = IRem W32 && divisorOrMask = 8L) -> ()
        | _ -> failwithf "wrong signed remainder range proof (guarded increment: %b)" guarded
    withSettings ["JS_LOWIR_OPT_CSE", "1"; "JS_LOWIR_INLINE_DIRECT", "0"] (fun () -> check true; check false)

let cases : (string * (int -> unit)) list =
    [ "low-inline-budget-open", admission false
      "low-inline-budget-closed", admission true
      "low-inline-fresh-order", siblingOrder
      "low-range-branch-scope", rangeScope ]
